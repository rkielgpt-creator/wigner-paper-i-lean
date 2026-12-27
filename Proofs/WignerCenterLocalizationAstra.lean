module
public import WignerCenterAverageAstra
public import OpposingShellMultiplier
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section
/-! Continuous localization for the high central strip. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real OpposingCutoff OpposingCutoff.Small
open scoped ComplexConjugate
variable {r : ℝ}

def taper (r : ℝ) (x : Four) := Real.exp (-r*‖x‖^2)

def tapSymbol (hr : 0 < r) : OpposingShell.Symbol Four where
  value x := (taper r x : ℂ)
  measurable := by unfold taper; fun_prop
  bound x := by
    unfold taper
    rw [Complex.norm_of_nonneg (exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sq_nonneg _)

def moved (z : Four) : C(Four,Four) := ⟨fun x => x+z,by fun_prop⟩

theorem moved_preserving (z : Four) : MeasurePreserving (moved z) :=
  measurePreserving_add_right volume z

def localData (hr : 0 < r) (f : H4) (z : Four) : H4 :=
  (tapSymbol hr).position volume (Lp.compMeasurePreserving (moved z) (moved_preserving z) f)

theorem localData_ae (hr : 0 < r) (f : H4) (z : Four) :
    ∀ᵐ x ∂volume, localData hr f z x = (taper r x : ℂ) * f (x+z) := by
  filter_upwards [(tapSymbol hr).ae_action
    (Lp.compMeasurePreserving (moved z) (moved_preserving z) f),
    Lp.coeFn_compMeasurePreserving f (moved_preserving z)] with x hx hx'
  rw [hx'] at hx
  exact hx

theorem localData_continuous (hr : 0 < r) (f : H4) : Continuous (localData hr f) := by
  have hm : Continuous moved := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.add continuous_fst
  exact ((tapSymbol hr).position volume).continuous.comp
    ((continuous_const (y:=f)).compMeasurePreservingLp hm moved_preserving (by norm_num))

theorem taper_pos (r : ℝ) (x : Four) : 0 < taper r x := Real.exp_pos _

theorem taper_sq (r : ℝ) (x : Four) : taper r x ^ 2 = taper (2*r) x := by
  unfold taper; rw [sq,← Real.exp_add]; congr 1; ring

theorem taper_int (hr : 0 < r) : Integrable (taper r) := by
  have h := (gaussian_integrable hr 0 (0 : Four)).norm
  simp only [norm_gaussian] at h
  exact h

theorem taper_mass (hr : 0 < r) : (∫ x : Four, taper r x) = π^2/r^2 := by
  simpa only [taper,norm_gaussian] using gaussian_mass four_dim hr 0 (0 : Four)

theorem H4_norm (f : H4) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  rw [← ltwo_sq, ltwo_eq (Lp.memLp f), Lp.toLp_coeFn]

theorem localData_norm (hr : 0 < r) (f : H4) (z : Four) :
    (∫ x : Four, taper (2*r) x * ‖f (x+z)‖^2) = ‖localData hr f z‖^2 := by
  rw [← H4_norm]
  apply integral_congr_ae
  filter_upwards [localData_ae hr f z] with x hx
  rw [hx,norm_mul,Complex.norm_of_nonneg (taper_pos _ _).le,mul_pow,taper_sq]

theorem localData_mass (hr : 0 < r) (f : H4) :
    Integrable (fun z => ‖localData hr f z‖^2) ∧
    (∫ z, ‖localData hr f z‖^2) = π^2/(2*r)^2 * ‖f‖^2 := by
  let A (z x : Four) := taper (2*r) x * ‖f (x+z)‖^2
  have ht := taper_int (show 0 < 2*r by positivity)
  have hm : Measurable (Function.uncurry A) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold Function.uncurry A taper; fun_prop
  have hI (x : Four) : (∫ z, A z x) = taper (2*r) x * ‖f‖^2 := by
    unfold A
    rw [integral_const_mul, integral_add_left_eq_self (fun t => ‖f t‖^2), H4_norm]
  have hi : Integrable (Function.uncurry A) (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_,?_⟩
    · refine ae_of_all _ fun x => ?_
      have hf := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
      exact ((measurePreserving_add_left volume x).integrable_comp_of_integrable hf).const_mul (taper (2*r) x)
    · have ha (z x : Four) : 0 ≤ A z x := mul_nonneg (taper_pos _ _).le (sq_nonneg _)
      simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (ha _ _),hI]
      exact ht.mul_const _
  constructor
  · simpa only [Function.uncurry,A,localData_norm hr] using hi.integral_prod_left
  · simp_rw [← localData_norm hr]
    change (∫ z, ∫ x, A z x) = _
    rw [integral_integral_swap hi]
    simp_rw [hI]
    rw [integral_mul_const,taper_mass (by positivity)]

end Flandrin.OpposingCenter.Pure
