module
public import OpposingTemporalRoot

@[expose] public section

/-!
The canonical smooth critical branch and the derivative of its critical
value. Differentiation of the critical value cancels the derivatives of
both coordinates by the two critical equations.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem smooth.along (hf : smooth φ) {g : ℝ → ℝ} {w u : ℝ} (hg : HasDerivAt g u w) :
    HasDerivAt (fun t => φ (g t) t) (du φ (g w) w*u + dw φ (g w) w) w := by
  have he := ((hf.differentiable (by simp)) (g w,w)).hasFDerivAt.comp_hasDerivAt (f:=fun t => (g t,t)) w
    (HasDerivAt.prodMk hg (hasDerivAt_id' w))
  have hx : du φ (g w) w = Stationary.grad (Function.uncurry φ) true (g w,w) :=
    congrFun hf.du_eq (g w,w)
  have hy : dw φ (g w) w = Stationary.grad (Function.uncurry φ) false (g w,w) :=
    congrFun hf.dw_eq (g w,w)
  have hv : ((u,1):Plane) = u • axis true + axis false := by
    ext <;> simp [axis]
  rw [hv,map_add,map_smul,smul_eq_mul,mul_comm u] at he
  rw [hx,hy]
  exact he

namespace Model

def z (h : Model μ ρ α γ φ) : ℝ → ℝ → ℝ := Classical.choose h.root
def t (h : Model μ ρ α γ φ) (x w : ℝ) := energyCoord α γ ρ (h.z x w) w
def q (h : Model μ ρ α γ φ) (x w : ℝ) :=
  -γ (h.z x w)*ρ^2 + dw φ (h.t x w) w

theorem smoothZ (h : Model μ ρ α γ φ) : smooth h.z := (Classical.choose_spec h.root).1

theorem smoothT (h : Model μ ρ α γ φ) : smooth h.t :=
  h.energy_smooth.comp (h.smoothZ.prodMk contDiff_snd)

theorem smoothQ (h : Model μ ρ α γ φ) : smooth h.q :=
  ((h.smoothC.comp h.smoothZ).neg.mul contDiff_const).add
    (h.smoothF.right.comp (h.smoothT.prodMk contDiff_snd))

theorem solves (h : Model μ ρ α γ φ) (w : ℝ) :
    system α γ φ ρ w (fun x => h.z x w) (fun x => h.t x w) (fun x => h.q x w) := by
  refine ⟨fun x => ?_,fun x => ?_,fun _ => rfl⟩
  · change 1 - deriv α (h.z x w)*energyCoord α γ ρ (h.z x w) w - deriv γ (h.z x w)*ρ^2*w = 0
    rw [h.energy_identity]
    ring
  · exact sub_eq_zero.mp (((Classical.choose_spec h.root).2 x w).1)

theorem unique (h : Model μ ρ α γ φ) (x w z' t' : ℝ)
    (h₁ : 1-deriv α z'*t' - deriv γ z'*ρ^2*w = 0)
    (h₂ : -α z' + du φ t' w = x) : z' = h.z x w ∧ t' = h.t x w := by
  have ht : t' = energyCoord α γ ρ z' w := by
    apply mul_left_cancel₀ (h.nz z')
    rw [h.energy_identity]
    linarith only [h₁]
  have hz : z' = h.z x w := by
    apply ((Classical.choose_spec h.root).2 x w).2 z'
    rw [scalarEquation,← ht,h₂,sub_self]
  exact ⟨hz,ht.trans (by rw [hz]; rfl)⟩

theorem value_deriv (h : Model μ ρ α γ φ) (x w : ℝ) :
    HasDerivAt (value α γ φ ρ h.z h.t x) (h.q x w) w := by
  have hz := (h.smoothZ.slice x w).2
  have ht := (h.smoothT.slice x w).2
  have ha := ((h.smoothA.differentiable (by simp)) (h.z x w)).hasDerivAt.comp w hz
  have hc := ((h.smoothC.differentiable (by simp)) (h.z x w)).hasDerivAt.comp w hz
  have hf := h.smoothF.along ht
  have he := (((hz.sub (ha.fun_mul ht)).sub
    ((hc.mul_const (ρ^2)).fun_mul (hasDerivAt_id' w))).add hf).sub (ht.const_mul x)
  have h₁ := (h.solves w).1 x
  have h₂ := (h.solves w).2.1 x
  convert he using 1
  · rfl
  simp only [Function.comp_apply,q]
  linear_combination -dw h.z x w * h₁ - dw h.t x w * h₂

theorem value_jet (h : Model μ ρ α γ φ) (a b x : ℝ) :
    phaseJet a b (value α γ φ ρ h.z h.t x) (h.q x) (dw h.q x) (dw (dw h.q) x) :=
  ⟨fun w _ => h.value_deriv x w,fun w _ => (h.smoothQ.slice x w).2,
    fun w _ => (h.smoothQ.right.slice x w).2,
    fun w _ => (h.smoothQ.right.right.slice x w).2.continuousAt.continuousWithinAt⟩

end Model
end Flandrin.OpposingTemporal.Stationary
