module
public import OpposingLowResidualMajor

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {a b c d e M T d₀ B C q A W L D : ℝ} {H : VAmplitude}
variable {j : ℕ} {χ ψE : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

theorem stripMajor_integrable (e : ℝ) (hq : 0 < q) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (m : ℝ × ℝ → ℂ) (v f : Data ℝ) :
    Integrable (stripMajor e q A W v f D L) (lowJointMeasure m) ∧
      (∫ x, stripMajor e q A W v f D L x ∂lowJointMeasure m) ≤
        (6*q*W*D)*((L*‖v‖)*(A*‖f‖)) := by
  obtain ⟨hm,ht,hv⟩ := timeStrip_volume e hq hW
  let P := (timeStrip e q W).indicator (fun _ => D)
  have hi : Integrable P volume := (integrable_indicator_iff hm).mpr (integrableOn_const ht)
  obtain ⟨hv',hb⟩ := tinyMajor_integral hL v
  obtain ⟨hf,hb'⟩ := tinyMajor_integral hA f
  refine ⟨(hi.integrableOn (s:=Function.support m)).mul_prod
    ((hv'.integrableOn (s:=Ioi (0:ℝ))).mul_prod (hf.integrableOn (s:=Ioi (0:ℝ)))),?_⟩
  have ht' : (∫ x in Function.support m, P x) ≤ 6*q*W*D := by
    refine (setIntegral_le_integral hi
      (ae_of_all _ (indicator_nonneg (fun _ _ => hD)))).trans_eq ?_
    unfold P
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,hv]
  unfold stripMajor lowJointMeasure
  rw [integral_prod_mul ((timeStrip e q W).indicator (fun _ => D))
    (fun y : ℝ × ℝ => tinyMajor L v y.1 * tinyMajor A f y.2),
    integral_prod_mul (tinyMajor L v) (tinyMajor A f)]
  have h₁ := setIntegral_le_integral (s:=Ioi (0:ℝ)) hv' (ae_of_all _ (tinyMajor_nonneg L v))
  have h₂ := setIntegral_le_integral (s:=Ioi (0:ℝ)) hf (ae_of_all _ (tinyMajor_nonneg A f))
  have h₃ : 0 ≤ ∫ x, tinyMajor L v x ∂positiveVolume := integral_nonneg (tinyMajor_nonneg _ _)
  have h₄ : 0 ≤ ∫ x, tinyMajor A f x ∂positiveVolume := integral_nonneg (tinyMajor_nonneg _ _)
  exact mul_le_mul ht' (mul_le_mul (h₁.trans hb) (h₂.trans hb') h₄ (by positivity))
    (mul_nonneg h₃ h₄) (by positivity)

def stripResidual (e M s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (i : ℤ) (v f : Data ℝ)
    (A W : ℝ) :=
  ∫ x, stripPart e (dyadic i) A W (residualDensity e M s T j χ m ℓ ψE H J i v f) x
    ∂lowJointMeasure m

theorem residual_strip_cost {r : ℝ} (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (hE : Continuous ψE) (hT : 0 < T) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ J : Finset Triple,
      (∀ p ∈ J, dyadic p.2.2 ≤ 1) → ∀ (i : ℤ) (m : ℝ × ℝ → ℂ),
      LowMask (paperB e) (dyadic i) d₀ m → ∀ s A W : ℝ, 0 ≤ A → 0 ≤ W →
      ∀ (ℓ : ℕ) (v f : Data ℝ), ‖stripResidual e M s T j χ m ℓ ψE H J i v f A W‖ ≤
        C * (M*A*W / dyadic i) * (‖v‖*‖f‖) := by
  obtain ⟨B,hB,hb⟩ := lowWeight_bound hj hχ hs
  obtain ⟨C,hC,hc⟩ := residualWeight_bound hp hh hE
  let L := max ((2*T)^2) d
  have hL : 0 ≤ L := (sq_nonneg _).trans (le_max_left _ _)
  refine ⟨6*B*Real.pi^2*C*L,by positivity,?_⟩
  intro M hM J hJ i m hm s A W hA hW ℓ v f
  have hr := zero_lt_one.trans_le hM
  have hq := dyadic_pos i
  obtain ⟨hi,h⟩ := stripMajor_integrable e hq hA hW
    (show 0 ≤ B*(dyadic i^2)⁻¹*Real.pi^2*C by positivity) (mul_nonneg hL hr.le) m v f
  refine (norm_integral_le_of_norm_le hi ?_).trans (h.trans_eq ?_)
  · unfold lowJointMeasure positiveVolume
    rw [Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem ((measurableSet_support hm.measurable).prod
      (measurableSet_Ioi.prod measurableSet_Ioi))] with x hx
    exact residualDensity_major hr hT hh hm hB (hb M hM _ hm.bound) hC
      (hc e M s T hr J hJ i) A W ℓ v f hx.1 hx.2.1 hx.2.2
  field_simp

end Flandrin.OpposingTemporal.Stationary.Low
