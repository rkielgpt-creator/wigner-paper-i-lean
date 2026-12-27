module
public import SupportLevels
public import OvalPeriod
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! OUR-ADAPTATION, Ryan Kielhorn's Wigner Lean team. The one-dimensional
substitution in exponential.tex 280-284, using Account 5's segment integrals. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter

/-- Integrate on the image of a monotone branch. No surjectivity onto
the full trimming interval is required. -/
theorem support_substitution {s : Set ℝ} {u d f g : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    (hs : MeasurableSet s) (hu : ∀ t ∈ s, HasDerivWithinAt u (d t) s t)
    (hinj : InjOn u s) (hi : MapsTo u s I) (hc : 0 < c) (hd : ∀ t ∈ s, c ≤ |d t|)
    (hg : IntegrableOn g I) (hgp : ∀ v, 0 ≤ g v)
    (hf : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (hb : ∀ t, 0 < f t → t ∈ s ∧ f t ≤ g (u t)) :
    Integrable f ∧ c * (∫ t, f t) ≤ ∫ v in I, g v := by
  have hsub : u '' s ⊆ I := hi.image_subset
  have hj := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hu hinj g).mp
    (hg.mono_set hsub)
  have hle (t : ℝ) (ht : t ∈ s) : c * f t ≤ |d t| • g (u t) := by
    rw [smul_eq_mul]
    have hft : f t ≤ g (u t) := by
      rcases (hp t).eq_or_lt with h|h
      · rw [← h]; exact hgp _
      · exact (hb t h).2
    exact mul_le_mul (hd t ht) hft (hp t) (abs_nonneg _)
  have hcf : IntegrableOn (fun t => c * f t) s := by
    apply Integrable.mono' hj (hf.const_mul c).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (hp _))]
    exact hle t ht
  have hzero (t : ℝ) (ht : t ∉ s) : f t = 0 :=
    le_antisymm (le_of_not_gt fun h => ht (hb _ h).1) (hp t)
  have hfi : IntegrableOn f s := by
    have ht := hcf.const_mul c⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using ht
  refine ⟨(integrableOn_iff_integrable_of_support_subset (s := s) (f := f)
    (fun t ht => by by_contra h; exact ht (hzero t h))).mp hfi, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
  refine (setIntegral_mono_on hcf hj hs hle).trans ?_
  rw [← integral_image_eq_integral_abs_deriv_smul hs hu hinj g]
  exact setIntegral_mono_set hg (Eventually.of_forall hgp) (Eventually.of_forall hsub)

theorem support_model_integral {η A B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) :
    let g := fun v : ℝ => A + B * (√|v|)⁻¹
    IntegrableOn g (Ioc 0 (2*η)) ∧
      (∫ v in Ioc 0 (2*η), g v) ≤ 2*η*A + B*(4*√(2*η)) := by
  have ht : 0 ≤ 2*η := by positivity
  have hc : IntegrableOn (fun _ : ℝ => A) (Ioc 0 (2*η)) := integrable_const _
  have hi : IntegrableOn (fun v : ℝ => (√|v|)⁻¹) (Ioc 0 (2*η)) := by
    simpa using (intervalIntegrable_inv_sqrt_abs_sub 0 0 (2*η)).1
  have hb := integral_inv_sqrt_abs_sub_le 0 ht
  rw [intervalIntegral.integral_of_le ht] at hb
  simp only [sub_zero] at hb
  refine ⟨hc.add (hi.const_mul B), ?_⟩
  rw [integral_add hc (hi.const_mul B), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc, sub_zero, max_eq_left ht, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hB)

theorem support_budget {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (A B : ℝ) :
    (2*ρ/π) * ovalBudget ρ η A B = 2*η*A + B*(4*√(2*η)) := by
  have hp := Real.pi_pos
  have hc : 0 < 2*ρ/π := by positivity
  have he : √(π*η/ρ) = √(2*η) / √(2*ρ/π) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ 2*η)]
    congr 1
    field_simp
  unfold ovalBudget
  rw [he, mul_add]
  congr 1
  · field_simp
  · have ht := Real.sqrt_pos.mpr hc
    field_simp
    rw [Real.sq_sqrt hc.le]
    field_simp

end Wigner.Fock

/-!
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's exponential.tex 267-285. We use the support derivative and a real
change of variables. The conclusion uses Account 5's exact ovalBudget.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set

theorem support_loss {K : Set ℂ} {z : ℂ} {θ σ ρ η A B : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hstrict : StrictConvex ℝ K)
    (hρ : 0 < ρ) (hz : ρ ≤ Metric.infDist z K) (hθ : ρ ≤ ovalGap K z θ)
    (hσ : σ = 1 ∨ σ = -1) (hη : 0 < η) (hthin : 4*η ≤ ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ t, 0 ≤ f t)
    (hb : ∀ t, 0 < f t → t ∈ Icc 0 (π/2) ∧
      let u := ovalGap K z (θ + σ*t)
      0 < u ∧ u < 2*η ∧ f t ≤ A + B * (√u)⁻¹) :
    Integrable f ∧ (∫ t, f t) ≤ ovalBudget ρ η A B := by
  let u := fun t => ovalGap K z (θ + σ*t)
  let d := fun t => deriv (ovalGap K z) (θ + σ*t) * σ
  let s := Icc 0 (π/2) ∩ u ⁻¹' Ioo 0 (2*η)
  let g := fun v : ℝ => A + B * (√|v|)⁻¹
  have hd (t : ℝ) : HasDerivAt u (d t) t := by
    have h := (ovalGap_hasDerivAt hK hne hstrict z (θ+σ*t)).differentiableAt.hasDerivAt
    have ha : HasDerivAt (fun x => θ+σ*x) σ t := by
      simpa using (((hasDerivAt_id' t).const_mul σ).const_add θ)
    exact h.comp t ha
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hs : MeasurableSet s := measurableSet_Icc.inter (hu.measurable measurableSet_Ioo)
  have hi : InjOn u s := by
    apply (ovalGap_cap_strictAnti hK hne hstrict z θ hσ).injOn.mono
    intro t ht
    have h : u t ∈ Ioo 0 (2*η) := ht.2
    exact ⟨ht.1,h.1,h.2.trans_le (by linarith)⟩
  have hmap : MapsTo u s (Ioc 0 (2*η)) := fun _ ht => Ioo_subset_Ioc_self ht.2
  have hπ : 3 ≤ π := by
    have h := Real.sin_le (show 0 ≤ π/6 by positivity)
    rw [Real.sin_pi_div_six] at h
    linarith
  have hj (t : ℝ) (ht : t ∈ s) : 2*ρ/π ≤ |d t| := by
    have h : u t ∈ Ioo 0 (2*η) := ht.2
    unfold d
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl|rfl <;> simp, mul_one]
    refine le_trans ?_ (ovalGap_transverse_sqrt hK hne hstrict hρ hz h.1 h.2)
    have ha : 2*ρ/π ≤ 2*ρ/3 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ
    have hx : (2*ρ/3)^2 ≤ ρ^2 - 4*η^2 := by
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*η) hthin 2, sq_nonneg ρ]
    exact ha.trans ((Real.le_sqrt (by positivity) ((sq_nonneg _).trans hx)).mpr hx)
  have hm := support_model_integral (A := A) hη hB
  have hc : 0 < 2*ρ/π := by positivity
  obtain ⟨hfi,hb'⟩ := support_substitution (f := f) (g := g) hs
    (fun t _ => (hd t).hasDerivWithinAt) hi hmap hc hj hm.1
    (fun v => by unfold g; positivity) hf hp (by
      intro t ht
      obtain ⟨hi',hu',hv,hw⟩ := hb t ht
      refine ⟨⟨hi',hu',hv⟩,?_⟩
      change f t ≤ A+B*(√|u t|)⁻¹
      rw [abs_of_pos (show 0 < u t from hu')]
      exact hw)
  exact ⟨hfi,le_of_mul_le_mul_left (hb'.trans (hm.2.trans_eq
    (support_budget hρ hη A B).symm)) hc⟩

#print axioms support_loss
end Wigner.Fock
