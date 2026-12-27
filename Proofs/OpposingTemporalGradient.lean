module
public import OpposingTemporalJets

@[expose] public section

/-!
The scaled gradient and the exponential derivative in the field identity
come directly from derivatives of the physical phase. The component values
are absorbed in the weight and the derivatives cost no powers of √L.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff

def grad (P : Plane → ℝ) (i : Bool) (z : Plane) : ℝ := fderiv ℝ P z (axis i)
def pulled (r : ℝ) (y : Plane) (g : Plane → ℝ) (z : Plane) := r * g (affine r y z)
def slope (P : Plane → ℝ) (r : ℝ) (y : Plane) (i : Bool) := pulled r y (grad P i)
def scaleWeight (P : Plane → ℝ) (r : ℝ) (y : Plane) :=
  weight (slope P r y true) (slope P r y false)

variable {S : Set Plane} {B L r : ℝ} {n : ℕ} {P : Plane → ℝ} {y : Plane}
    {g : Plane → ℝ} {W : Plane → ℝ}

theorem component_pulled (r : ℝ) (y : Plane) (g : Plane → ℝ) :
    component (pulled r y g) = dilate r y r (component g) := by
  funext z
  simp [component,pulled,dilate]

theorem slope_sym (hB : 1 ≤ B) (hr : 1 ≤ r) (i : Bool)
    (hg : Jet S 1 n B (component (grad P i))) (y : Plane) :
    Sym (affine r y ⁻¹' S) (scaleWeight P r y) 1 B n (component (slope P r y i)) := by
  have hw : ∀ z ∈ affine r y ⁻¹' S, 1 ≤ scaleWeight P r y z :=
    fun z _ => weight.one_le _ _ _
  have hB' := zero_le_one.trans hB
  have hr' := lt_of_lt_of_le zero_lt_one hr
  induction n with
  | zero =>
    rw [slope,component_pulled]
    refine Sym.zero_iff.mpr ⟨continuous_const.mul (hg.cont.comp (affine_continuous r y)),
      fun z hz => ?_⟩
    rw [← component_pulled,zpow_one]
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (hw z hz)) hB)
    simp only [component,Complex.norm_real,Real.norm_eq_abs]
    cases i <;> unfold scaleWeight weight slope <;> linarith [abs_nonneg (pulled r y (grad P true) z),
      abs_nonneg (pulled r y (grad P false) z)]
  | succ n ih =>
    refine Sym.succ_iff.mpr ⟨ih hg.restrict,?_,fun j => ?_⟩
    · rw [slope,component_pulled]
      exact dilate.diff hg.diff _ _ _
    · rw [slope,component_pulled,dir_dilate hg.diff,div_self hr'.ne']
      have h := (hg.derivative j).scaled (by positivity) zero_le_one hr hr' zero_le_one y hw
      rw [mul_one,one_mul] at h
      exact h.mono hw (by norm_num) hB' le_rfl

theorem grad_wave (hP : Differentiable ℝ P) (i : Bool) (z : Plane) :
    dir i (wave ∘ P) z = Complex.I * grad P i z * wave (P z) := by
  have hf := Complex.ofRealCLM.hasFDerivAt.comp z (hP z).hasFDerivAt
  have hg := (hf.mul_const Complex.I).cexp
  unfold dir
  have he : fderiv ℝ (wave ∘ P) z = _ := hg.fderiv
  rw [he]
  simp [grad,wave]
  ring

theorem scaledPhase.diff (hP : Differentiable ℝ P) (L : ℝ) (y : Plane) (ψ : ℝ) :
    Differentiable ℝ (scaledPhase L y ψ P) :=
  ((hP.comp (fun z => (affine_derivative (√L) y z).differentiableAt)).sub_const ψ).const_mul L

theorem wave_diff (hP : Differentiable ℝ P) : Differentiable ℝ (wave ∘ P) :=
  ((Complex.ofRealCLM.differentiable.comp hP).mul_const Complex.I).cexp

theorem scaledPhase.grad_eq (hL : 0 < L) (hP : Differentiable ℝ P) (y : Plane) (ψ : ℝ)
    (i : Bool) (z : Plane) :
    grad (scaledPhase L y ψ P) i z = slope P (√L) y i z := by
  have h := ((hP _).hasFDerivAt.comp z (affine_derivative (√L) y z)).sub_const ψ
  have he : fderiv ℝ (scaledPhase L y ψ P) z = _ := fderiv_const_mul h.differentiableAt L
  unfold grad
  rw [he,h.fderiv]
  simp [slope,pulled,grad]
  have hr := Real.sqrt_pos.mpr hL
  field_simp
  rw [Real.sq_sqrt hL.le]

def regular (S : Set Plane) (B : ℝ) (n : ℕ) (P : Plane → ℝ) :=
  Differentiable ℝ P ∧ ∀ i, Jet S 1 n B (component (grad P i))

theorem scaled_bound {f : Scalar} {C K ψ : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hP : regular S B n P)
    (hg : ∀ z ∈ affine (√L) y ⁻¹' S, 1 + ‖z‖ ≤ K * scaleWeight P (√L) y z)
    (hf : Sym (affine (√L) y ⁻¹' S) (scaleWeight P (√L) y) (n-4) C n f)
    (hs : HasCompactSupport f) (ht : tsupport f ⊆ affine (√L) y ⁻¹' S) :
    ‖∫ z, wave (scaledPhase L y ψ P z) * f z‖ ≤ stationaryCost K B n * C := by
  have hr := Real.one_le_sqrt.mpr hL
  have h₀ := lt_of_lt_of_le zero_lt_one hL
  have hp := scaledPhase.diff hP.1 L y ψ
  have hh (i : Bool) (z : Plane) := grad_wave hp i z
  simp only [scaledPhase.grad_eq h₀ hP.1] at hh
  exact stationary_bound hK (zero_le_one.trans hB) hC (slope_sym hB hr true (hP.2 _) y)
    (slope_sym hB hr false (hP.2 _) y) hg (wave_diff hp) (fun _ => norm_wave _)
    (hh true) (hh false) hf hs ht

end Flandrin.OpposingTemporal.Stationary
