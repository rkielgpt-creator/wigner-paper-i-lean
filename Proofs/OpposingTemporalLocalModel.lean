module
public import OpposingTemporalLocalData

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

namespace Data

variable (h : Data q ρ α γ φ ε η)
include h

theorem global_field :
    Control univ (fun i => Function.uncurry (q.fieldExt (φ i))) :=
  h.field.trunc q.planeMap

theorem smoothF (i : ι) : smooth (q.fieldExt (φ i)) := h.global_field.smooth_all i

theorem field_bound (i : ι) (w t : ℝ) :
    |du (q.fieldExt (φ i)) t w| ≤ q.cost*ε ∧
    |du (du (q.fieldExt (φ i))) t w| ≤ q.cost*ε :=
  let hn := Plane_at (h.smoothF i) ((h.field.trunc_two q.planeMap h.phase_nn (h.phase i)).point (t,w))
  ⟨hn.1,hn.2.1⟩

theorem field_mixed (g : Scaled q ρ φ η T) (i : ι) (w t : ℝ) :
    |du (dw (q.fieldExt (φ i))) t w| ≤ q.cost*T*ρ i^2 := by
  rw [mul_assoc]
  exact (Plane_at (h.smoothF i) ((h.field.trunc_two q.planeMap
    (mul_nonneg g.nonneg (sq_nonneg _)) (g.phase i)).point (t,w))).2.2

theorem slope (i : ι) (z : ℝ) : μ ≤ deriv (q.timeExt (α i)) z := by
  unfold Setup.timeExt
  rw [h.alpha.der_ext]
  exact h.slopeA i _ (q.timeMap.image z)

theorem curve (i : ι) (z : ℝ) {t w : ℝ} (ht : |t| ≤ q.extent) (hw : |w| ≤ q.extent) :
    |curvature (q.timeExt (α i)) (q.timeExt (γ i)) (ρ i) z t w| ≤ q.M η := by
  have hm := q.timeMap.image z
  have hd := q.timeMap.slope z
  refine small_curvature (η:=q.height*η) ?_ ?_ ht hw
  · unfold Setup.timeExt
    rw [h.alpha.der_ext_twice,abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hd (abs_nonneg (deriv (deriv (α i)) (q.timeMap.map z)))
    have h2 := mul_le_mul_of_nonneg_left (h.curveA i _ hm) (zero_le_one.trans q.height_one)
    have h3 := mul_le_mul_of_nonneg_right q.height_one (sq_nonneg (ρ i))
    change _ ≤ _ * q.height at h1
    linarith
  · unfold Setup.timeExt
    rw [h.gamma.der_ext_twice,abs_mul,mul_comm]
    exact (mul_le_mul hd (h.curveC i _ hm) (abs_nonneg _) (zero_le_one.trans q.height_one)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem model (i : ι) :
    Model μ (ρ i) (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) := by
  refine ⟨q.lower,h.alpha.ext_smooth q.timeMap i,h.gamma.ext_smooth q.timeMap i,
    h.smoothF i,h.slope i,?_,?_⟩
  · intro z
    unfold Setup.timeExt
    rw [h.gamma.der_ext]
    exact h.slopeC i _ (q.timeMap.image z)
  · intro z w
    let t := energyCoord (q.timeExt (α i)) (q.timeExt (γ i)) (ρ i) z w
    rw [abs_mul]
    by_cases hx : (t,w) ∈ fieldBox a b c d r
    · exact (mul_le_mul (h.curve i z (q.t_abs hx.1) (q.w_abs hx.2))
        (h.field_bound i w t).2 (abs_nonneg _) (q.M_nn h.curve_nn)).trans h.small
    · have hz : JetTwo {(t,w)} (Function.uncurry (q.fieldExt (φ i))) 0 := by
        intro n _ y hy
        rw [Set.mem_singleton_iff.mp hy]
        change ‖iteratedFDeriv ℝ n (truncate q.planeMap (Function.uncurry (φ i))) (t,w)‖ ≤ 0
        rw [q.planeMap.jet_zero _ hx,norm_zero]
      have hb := (Plane_at (h.smoothF i) hz).2.1
      rw [le_antisymm hb (abs_nonneg _),mul_zero]
      positivity

theorem position (i : ι) (z : ℝ) {w : ℝ} (hw : w ∈ [[a,b]]) :
    |energyCoord (q.timeExt (α i)) (q.timeExt (γ i)) (ρ i) z w| ≤ q.extent := by
  have hA := zero_le_one.trans q.one
  have hC : |deriv (q.timeExt (γ i)) z| ≤ A := by
    unfold Setup.timeExt
    rw [h.gamma.der_ext]
    exact h.boundC i _ (q.timeMap.image z)
  have h1 : |deriv (q.timeExt (γ i)) z * ρ i^2| ≤ A := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (ρ i))]
    exact (mul_le_mul hC (pow_le_one₀ (h.pos i).le (h.le i)) (sq_nonneg _) hA).trans_eq (mul_one _)
  have h2 := mul_le_mul h1 (q.input_abs hw) (abs_nonneg _) hA
  unfold energyCoord
  rw [abs_div,abs_of_pos (q.lower.trans_le (h.slope i z))]
  refine le_trans (b:=(1+A*q.width)/μ) ?_ ((le_max_left _ _).trans (le_max_right _ _))
  apply div_le_div₀ (by have := q.width_nn; positivity) _ q.lower (h.slope i z)
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_mul]
  exact add_le_add le_rfl h2

end Data

end Flandrin.OpposingTemporal.Stationary.Local
