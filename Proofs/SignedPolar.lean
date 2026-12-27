module
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.CircleAverage

@[expose] public section

/-!
Signed polar coordinates for the Radon filter. The positive and negative
radial integrals each recover the plane integral. All Jacobian factors are
integrable before applying Fubini.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology

private def polarWeight (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (|p.1| : ℝ) * f (circleMap 0 p.1 p.2)

private theorem positive_polar {f : ℂ → ℂ} (hc : Continuous f) (hi : Integrable f) :
    Integrable (polarWeight f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) ∧
    (∫ t in Ioo (-π) π, ∫ r in Ioi 0, polarWeight f (r,t)) = ∫ z, f z := by
  have he (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap, Complex.exp_mul_I]
  have hj : IntegrableOn (polarWeight f) polarCoord.target := by
    have h : Continuous (polarWeight f) := by unfold polarWeight circleMap; fun_prop
    refine ⟨h.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    have hm := (hasFiniteIntegral_iff_norm _).1 hi.hasFiniteIntegral
    rw [← Complex.lintegral_comp_polarCoord_symm] at hm
    refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_) hm
    intro p hp
    have hp' : 0 ≤ p.1 := le_of_lt hp.1
    simp [polarWeight, he, abs_of_nonneg hp', ENNReal.ofReal_mul hp']
  have h : (∫ p in polarCoord.target, polarWeight f p) = ∫ z, f z := by
    rw [← Complex.integral_comp_polarCoord_symm]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    simp [polarWeight, he, abs_of_nonneg (le_of_lt (show 0 < p.1 from hp.1)), Complex.real_smul]
  unfold IntegrableOn at hj
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at hj h
  exact ⟨hj, (integral_prod_symm _ hj).symm.trans h⟩

private theorem signed_split {g : ℝ → ℂ} (hp : IntegrableOn g (Ioi 0))
    (hn : IntegrableOn (fun r => g (-r)) (Ioi 0)) :
    Integrable g ∧
    (∫ r, g r) = (∫ r in Ioi 0, g r) + ∫ r in Ioi (0:ℝ), g (-r) := by
  have hn' : IntegrableOn g (Iic 0) := by
    have m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
    simp only [neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hn
  have hi := integrableOn_union.mpr ⟨hn', hp⟩
  rw [Iic_union_Ioi, integrableOn_univ] at hi
  refine ⟨hi, ?_⟩
  rw [integral_comp_neg_Ioi _ g, neg_zero, ← compl_Ioi, integral_add_compl measurableSet_Ioi hi]

theorem signed_polar {f : ℂ → ℂ} (hc : Continuous f) (hi : Integrable f) :
    (∀ᵐ t ∂volume.restrict (Ioo (-π) π),
      Integrable (fun r : ℝ => (|r| : ℝ) * f (circleMap 0 r t))) ∧
    IntegrableOn (fun t => ∫ r : ℝ, (|r| : ℝ) * f (circleMap 0 r t)) (Ioo (-π) π) ∧
    (∫ t in Ioo (-π) π, ∫ r : ℝ, (|r| : ℝ) * f (circleMap 0 r t)) = 2 * ∫ z, f z := by
  obtain ⟨hp, ep⟩ := positive_polar hc hi
  obtain ⟨hn, en⟩ := positive_polar (f := fun z => f (-z)) (hc.comp continuous_neg) hi.comp_neg
  let g := fun t r => polarWeight f (r,t)
  have he (t r : ℝ) : g t (-r) = polarWeight (fun z => f (-z)) (r,t) := by
    simp [g, polarWeight, circleMap]
  have hs : ∀ᵐ t ∂volume.restrict (Ioo (-π) π), Integrable (g t) ∧
      (∫ r, g t r) = (∫ r in Ioi 0, polarWeight f (r,t)) +
        ∫ r in Ioi 0, polarWeight (fun z => f (-z)) (r,t) := by
    filter_upwards [hp.prod_left_ae, hn.prod_left_ae] with t ht ht'
    simp_rw [← he] at ht' ⊢
    exact signed_split ht ht'
  have ha := hp.integral_prod_right
  have hb := hn.integral_prod_right
  have eq := hs.mono fun _ h => h.2
  refine ⟨hs.mono fun _ h => h.1, (ha.add hb).congr (hs.mono fun _ h => h.2.symm), ?_⟩
  refine (integral_congr_ae eq).trans ?_
  rw [ integral_add ha hb, ep, en, integral_neg_eq_self, two_mul]

#print axioms signed_polar
end Wigner.Fock
