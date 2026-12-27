module
public import WignerCenterExchangeAstra

@[expose] public section
/-! The original four-dimensional shear operator in the low central
strip. Its weak matrix coefficients are normalized superpositions of
the Gaussian packets, with the correct inverse-square prefactor. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real OpposingCutoff OpposingCutoff.Small InverseCutoff OpposingGlobal
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

theorem pref_bound {b τ : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (σ : ℝ) :
    ‖pref b σ τ‖ ≤ (τ^2)⁻¹ := by
  have h₁ : τ ≤ ‖frequency σ τ‖ := by
    have h : (frequency σ τ).im = τ := by simp [frequency]
    exact h.ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have h₂ : 1 ≤ 4*π*b := one_le_mul_of_one_le_of_one_le (by linarith [two_le_pi]) hb
  unfold pref
  rw [zpow_neg,zpow_ofNat,norm_inv,norm_pow,norm_mul,norm_mul,norm_mul,
    Complex.norm_of_nonneg pi_pos.le,Complex.norm_of_nonneg (zero_le_one.trans hb)]
  norm_num
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hτ.le
    (h₁.trans (le_mul_of_one_le_left (norm_nonneg _) h₂)) 2)

theorem polar_integrable_weight {k : ℝ} (hk : 0 < k) (d : ℝ) :
    Integrable (polarWeight k d) (volume : Measure Aux) := by
  have hm : Measurable (polarWeight k d) := by
    unfold polarWeight fourierWeight
    fun_prop
  exact (polar_integrable hk |d|).mono' hm.aestronglyMeasurable
    (ae_of_all _ (polar_bound hk le_rfl))

def output (b k σ h τ : ℝ) (z : Aux) : H4 :=
  vec (k*σ) (outPhase b σ τ h τ) (outLinear b k σ (params b σ τ h τ) z)
def input (b k σ h τ : ℝ) (z : Aux) : H4 :=
  vec (k*σ/τ^2) (inPhase b σ τ h τ) (inLinear b k σ τ (params b σ τ h τ) z)

def lowFactor (b k σ τ : ℝ) : ℂ := pref b σ τ / ((k*σ * (k*σ/τ^2):ℝ):ℂ)

theorem lowFactor_bound {b k σ τ : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hk : 0 < k) : ‖lowFactor b k σ τ‖ ≤ ((k*σ)^2)⁻¹ := by
  rw [lowFactor,norm_div,Complex.norm_of_nonneg (by positivity : 0 ≤ k*σ * (k*σ/τ^2))]
  refine (div_le_div_of_nonneg_right (pref_bound hb hτ σ) (by positivity)).trans_eq ?_
  field_simp

theorem physical_low_resolve {ε σ τ h k : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hk₀ : 0 < k) (hk : k ≤ 1/32) (hrem : 0 ≤ remB (shearB ε) k (params (shearB ε) σ τ h τ))
    (f g : PhysicalH 4) :
    let b := shearB ε
    inner ℂ g (globalShearFamily 4 ε hσ (τ,time b σ τ h) f) =
    lowFactor b k σ τ * ∫ z : Aux, polarWeight k (errC b (params b σ τ h τ)/2) z *
      (inner ℂ (input b k σ h τ z) (cartesianView 4 f) *
       inner ℂ (cartesianView 4 g) (output b k σ h τ z)) := by
  intro b
  have hb : 0 < b := zero_lt_one.trans_le (shearB_one_le ε)
  let p := params b σ τ h τ
  let r := k*σ
  let s := k*σ/τ^2
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hu : Continuous (outLinear b k σ p) := by unfold outLinear; fun_prop
  have hv : Continuous (inLinear b k σ τ p) := by unfold inLinear; fun_prop
  unfold input output
  rw [form_physical, ← packetPair_exchange hr hs (cartesianView 4 f) (cartesianView 4 g)
    _ _ (polar_integrable_weight hk₀ (errC b p/2)) hu hv]
  have he : (fun x y : Four => ∫ z : Aux, polarWeight k (errC b p/2) z *
      (packet r (outPhase b σ τ h τ) (outLinear b k σ p z) x *
      conj (packet s (inPhase b σ τ h τ) (inLinear b k σ τ p z) y))) =
      fun x y => ((r*s:ℝ):ℂ) * core b σ τ (time b σ τ h) x y := by
    funext x y
    exact low_packet_kernel hb hσ hτ hk₀ hk hrem x y
  rw [he,form_smul,← mul_assoc,lowFactor,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (show r*s ≠ 0 from (mul_pos hr hs).ne'))]

end Flandrin.OpposingCenter.Pure
