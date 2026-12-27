module
public import CarrierParts
public import CarrierGaussianDisk
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Lemma 3.4. The Gaussian transform of the truncated first moment is
controlled by the modulated primitives. The statement allows an arbitrary
positive transform parameter, since scaling has already been absorbed into
the height function. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter

variable {σ M L B : ℝ} {f : ℝ → ℝ}

private theorem momentG_prod (hf : Continuous f) (hσ : 0 < σ) (hL : 0 < L)
    (z : ℂ) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => gaussianFactor L z p.2 * (momentG σ (f p.2) p.1 : ℂ))
      ((volume.restrict (Ioc (-a) a)).prod volume) := by
  have hg : Integrable (gaussianFactor L z) := by
    simpa using gaussian_bounded_integrable hL
      (h:=fun _ => 1) (B:=1) aestronglyMeasurable_const (by simp) z
  have hj : Continuous (fun p : ℝ × ℝ => (f p.2,p.1)) :=
    (hf.comp continuous_snd).prodMk continuous_fst
  have hc := Complex.continuous_ofReal.comp ((momentG_continuous hσ).comp hj)
  have hc' : Continuous (fun p : ℝ × ℝ => (momentG σ (f p.2) p.1 : ℂ)) := hc
  refine (hg.comp_snd (volume.restrict (Ioc (-a) a))).mul_bdd (c:=√π)
    hc'.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact momentG_bound hσ _ _

/-- Exact integration by parts after Gaussian transformation. The integral
in the modulation variable is over the same interval as the first moment. -/
theorem gaussianH_heightMoment_parts (hf : Continuous f) (hσ : 0 < σ)
    (hM : 0 ≤ M) (hL : 0 < L) (z : ℂ) :
    let F := fun l => gaussianH (fun y => (momentG σ (f y) l : ℂ)) L z
    (√π : ℂ) * gaussianH (fun y => (heightMoment σ M (f y) : ℂ)) L z =
      (∫ l in Ioc (-(M/2)) (M/2), F l) - ((M/2:ℝ):ℂ) * F (M/2) -
        ((M/2:ℝ):ℂ) * F (-(M/2)) := by
  let a := M/2
  let G := fun l y => gaussianFactor L z y * (momentG σ (f y) l : ℂ)
  have hg (l) : Integrable (G l) := by
    have hj : Continuous (fun y => (f y, l)) := hf.prodMk continuous_const
    have hc := Complex.continuous_ofReal.comp ((momentG_continuous hσ).comp hj)
    have hc' : Continuous (fun y => (momentG σ (f y) l : ℂ)) := hc
    refine gaussian_bounded_integrable hL hc'.aestronglyMeasurable (B:=√π) ?_ z
    intro y
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact momentG_bound hσ _ _
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc (-a) a)).prod volume) :=
    momentG_prod hf hσ hL z a
  have hs : Integrable (fun y => ∫ l in Ioc (-a) a, G l y) := hi.integral_prod_right
  have hs' : Integrable (fun y => (∫ l in Ioc (-a) a, G l y) - (a:ℂ)*G a y) :=
    hs.sub ((hg a).const_mul (a:ℂ))
  have he : (√π : ℂ) * (∫ y, gaussianFactor L z y * (heightMoment σ M (f y) : ℂ)) =
      (∫ l in Ioc (-a) a, ∫ y, G l y) -
        (a:ℂ) * (∫ y, G a y) - (a:ℂ) * (∫ y, G (-a) y) := by
    rw [integral_integral_swap (f:=G) hi,← integral_const_mul,
      ← integral_const_mul,← integral_const_mul,
      ← integral_sub hs ((hg a).const_mul (a:ℂ)),
      ← integral_sub hs' ((hg (-a)).const_mul (a:ℂ))]
    apply integral_congr_ae
    filter_upwards with y
    have hpart := congrArg Complex.ofReal (heightMoment_parts hσ hM (f y))
    simp only [Complex.ofReal_mul,Complex.ofReal_sub] at hpart
    unfold G a
    rw [integral_const_mul,integral_complex_ofReal,mul_left_comm,hpart]
    ring
  let b : ℂ := (√(L/π) : ℝ)
  change (√π : ℂ) * (b * (∫ y, gaussianFactor L z y * (heightMoment σ M (f y) : ℂ))) =
    (∫ l in Ioc (-a) a, b * (∫ y, G l y)) -
      (a:ℂ) * (b * (∫ y, G a y)) - (a:ℂ) * (b * (∫ y, G (-a) y))
  rw [mul_left_comm,he,integral_const_mul]
  ring

/-- A uniform bound on the modulated primitives yields the factor 2M,
including both endpoints. In the application one takes B = exp (-c L). -/
theorem gaussianH_heightMoment_bound (hf : Continuous f) (hσ : 0 < σ)
    (hM : 0 ≤ M) (hL : 0 < L) (_hB : 0 ≤ B) (z : ℂ)
    (hb : ∀ l : ℝ, |l| ≤ M/2 →
      ‖gaussianH (fun y => (momentG σ (f y) l : ℂ)) L z‖ ≤ √π * B) :
    ‖gaussianH (fun y => (heightMoment σ M (f y) : ℂ)) L z‖ ≤ 2*M*B := by
  let F := fun l => gaussianH (fun y => (momentG σ (f y) l : ℂ)) L z
  let a := M/2
  have ha : 0 ≤ a := div_nonneg hM (by norm_num)
  have haa : -a ≤ a := neg_le_self ha
  have hI : ‖∫ l in Ioc (-a) a, F l‖ ≤ √π * B * M := by
    have h : ∀ l ∈ uIoc (-a) a, ‖F l‖ ≤ √π * B := by
      rw [uIoc_of_le haa]
      exact fun l hl => hb l (abs_le.mpr ⟨hl.1.le,hl.2⟩)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
    rwa [intervalIntegral.integral_of_le haa,show a- -a = M by unfold a; ring,
      abs_of_nonneg hM] at hi
  have hE (l : ℝ) (hl : |l| ≤ a) : ‖(a:ℂ) * F l‖ ≤ a * (√π * B) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hb l hl) ha
  have hp := hE a (abs_of_nonneg ha).le
  have hn := hE (-a) (by rw [abs_neg,abs_of_nonneg ha])
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr pi_pos)
  have hs : ‖(√π : ℂ)‖ = √π := by rw [Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  rw [← hs,← norm_mul,gaussianH_heightMoment_parts hf hσ hM hL z,hs]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hI hp)) hn).trans_eq ?_)
  unfold a
  ring

#print axioms gaussianH_heightMoment_parts
#print axioms gaussianH_heightMoment_bound
end Wigner.NegativeCorrection
