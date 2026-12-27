module
public import PaperOneTrapassoGraphKernelPairing
public import PaperOneTrapassoMultiplierLimit
public import SchwartzSubgraph
public import WignerMoments
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Literal physical graph-cutoff principal-value pairing

Independent proof of the precise graph-pairing assertion of S. Ivan
Trapasso, arXiv:2612.40076v1, Proposition 3.2, transported to h=1
physical momentum, e^{-ipt}. The finite-cutoff calculation uses the
actual Schwartz midpoint Fourier inversion and justified product Fubini.
Removing the upper cutoff uses both actual physical kernel and scalar
multiplier dominated convergence. Removing the lower cutoff uses the
uniform scalar multiplier bound and the actual Dirichlet value π/2.
The resulting strict-subgraph form minus half the full-plane pairing
is the principal-value kernel pairing. The graph operator norm bound
(Proposition 3.5) stays separate and is NOT asserted.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Filter Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap ComplexConjugate Interval Topology ENNReal

local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- The exact physical Wigner wave is integrable on product Lebesgue
phase space, by the already established original complex-plane proof. -/
theorem actualWigner_product_integrable_dot (u v : 𝓢(ℝ,ℂ)) :
    Integrable (fun z : ℝ×ℝ => wigner 1 u v z.1 z.2) μ₂ := by
  have hm : MeasurePreserving Complex.measurableEquivRealProd.symm μ₂
      (volume : Measure ℂ) := by
    rw [← Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have h := hm.integrable_comp_of_integrable (wigner_plane_integrable one_pos u v)
  simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using h

/-- A single midpoint: the ordinary double cutoff kernel pairing is the
Wigner slice integrated against the exact finite scalar Fourier multiplier.
Fubini is justified on the finite truncated offset measure times the
integrable Wigner momentum slice. -/
theorem actualMidpointGraphPairing_fourier_dot (f : ℝ→ℝ) (m : ℝ)
    {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H) (u v : 𝓢(ℝ,ℂ)) :
    (∫ t in {t : ℝ | ε < |t| ∧ |t| < H},
        (Complex.exp (((t*f m:ℝ):ℂ)*Complex.I)/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) *
          (u (m-t/2)*conj (v (m+t/2)))) =
      ∫ p : ℝ, physicalTruncatedHilbertMultiplierDot ε H (p-f m)*wigner 1 u v m p := by
  let S : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < H}
  let ν := (volume : Measure ℝ).restrict S
  let C : ℝ := (2*Real.pi*ε)⁻¹
  let W : ℝ→ℂ := wigner 1 u v m
  let L (t p : ℝ) : ℂ := physicalHilbertFourierTermDot (p-f m) t * W p
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable).inter
      (measurableSet_lt (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable measurable_const)
  have hsFinite : (volume : Measure ℝ) S ≠ ∞ := by
    have hsub : S ⊆ Ioo (-H) H := fun t ht => abs_lt.mp ht.2
    exact (lt_of_le_of_lt (measure_mono hsub) (by simp [Real.volume_Ioo])).ne
  have hW : Integrable W volume := wigner_momentum_integrable one_pos u v m
  have hConst : Integrable (fun _t : ℝ => C) ν := integrableOn_const hsFinite
  have hTermNorm (t p : ℝ) (ht : t ∈ S) :
      ‖physicalHilbertFourierTermDot (p-f m) t‖ ≤ C := by
    have hn : t≠0 := by
      intro h
      have hh := ht.1
      rw [h,abs_zero] at hh
      linarith
    have hd : ‖2*(Real.pi:ℂ)*Complex.I*(t:ℂ)‖ = 2*Real.pi*|t| := by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [physicalHilbertFourierTerm_exp_dot _ _ hn,norm_div,
      Complex.norm_exp_ofReal_mul_I,hd]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left ht.1.le (by positivity))).trans_eq (one_div _)
  have hF : Integrable (Function.uncurry L) (ν.prod volume) := by
    apply (hConst.mul_prod hW.norm).mono'
    · have hM : Measurable (fun z : ℝ×ℝ => physicalHilbertFourierTermDot (z.2-f m) z.1) := by
        unfold physicalHilbertFourierTermDot
        fun_prop
      exact hM.aestronglyMeasurable.mul
        (hW.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    · have htAE : ∀ᵐ z : ℝ×ℝ ∂ν.prod volume, z.1 ∈ S :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hS)
      filter_upwards [htAE] with z hz
      change ‖physicalHilbertFourierTermDot (z.2-f m) z.1 * W z.2‖ ≤ C*‖W z.2‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hTermNorm _ _ hz) (norm_nonneg _)
  have hPhase (t p : ℝ) (ht : t∈S) :
      (Complex.exp (((t*f m:ℝ):ℂ)*Complex.I)/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) *
          Complex.exp (((-(p*t):ℝ):ℂ)*Complex.I) =
        physicalHilbertFourierTermDot (p-f m) t := by
    have hn : t≠0 := by intro hz;have hh := ht.1;rw [hz,abs_zero] at hh;linarith
    rw [physicalHilbertFourierTerm_exp_dot _ _ hn,div_mul_eq_mul_div,← Complex.exp_add]
    have he : (((t*f m:ℝ):ℂ)*Complex.I) + (((-(p*t):ℝ):ℂ)*Complex.I) =
        (((-((p-f m)*t):ℝ):ℂ)*Complex.I) := by push_cast;ring
    rw [he]
  have hL (p : ℝ) : (∫ t in S, physicalHilbertFourierTermDot (p-f m) t) =
      physicalTruncatedHilbertMultiplierDot ε H (p-f m) := by
    calc
      _ = ∫ t in S, Complex.exp (((-((p-f m)*t):ℝ):ℂ)*Complex.I) /
          (2*(Real.pi:ℂ)*Complex.I*(t:ℂ)) := by
            apply setIntegral_congr_fun hS
            intro t ht
            apply physicalHilbertFourierTerm_exp_dot
            intro hz
            have hh := ht.1
            rw [hz,abs_zero] at hh
            linarith
      _ = _ := physicalTruncatedHilbertMultiplier_integral_dot _ hε hEH
  calc
    _ = ∫ t in S, ∫ p : ℝ, L t p := by
      apply setIntegral_congr_fun hS
      intro t ht
      change (Complex.exp (((t*f m:ℝ):ℂ)*Complex.I)/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ)))*
        (u (m-t/2)*conj (v (m+t/2))) = ∫ p : ℝ,L t p
      rw [← actualWigner_midpoint_inverse_dot u v m t,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      change _ * (_ * W p) = physicalHilbertFourierTermDot (p-f m) t * W p
      rw [← mul_assoc,hPhase t p ht]
    _ = ∫ p : ℝ, ∫ t in S, L t p := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      unfold L
      rw [integral_mul_const,hL]

/-- Finite-cutoff Fourier identity on the actual physical graph-pairing
integral, without a compact-midpoint or finite-area assumption. -/
theorem physicalGraphPairingFinite_fourier_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H) (u v : 𝓢(ℝ,ℂ)) :
    physicalGraphPairingFiniteDot f ε H u v =
      ∫ z : ℝ×ℝ,
        physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)*wigner 1 u v z.1 z.2 ∂μ₂ := by
  let W : ℝ×ℝ→ℂ := fun z => wigner 1 u v z.1 z.2
  let G : ℝ×ℝ→ℂ := fun z =>
    physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)*W z
  have hW : Integrable W μ₂ := actualWigner_product_integrable_dot u v
  have hM : Measurable (fun z : ℝ×ℝ =>
      physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)) :=
    (physicalTruncatedHilbertMultiplier_measurable_dot hε hEH).comp
      (measurable_snd.sub (hf.measurable.comp measurable_fst))
  have hG : Integrable G μ₂ := by
    apply (hW.norm.const_mul (6/Real.pi)).mono'
      (hM.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    filter_upwards with z
    change ‖physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)*W z‖ ≤ (6/Real.pi)*‖W z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (physicalTruncatedHilbertMultiplier_norm_le_dot _ hε hEH) (norm_nonneg _)
  rw [physicalGraphPairingFinite_midpoint_dot f hf hε H u v]
  simp_rw [actualMidpointGraphPairing_fourier_dot f _ hε hEH u v]
  exact (integral_prod G hG).symm

/-- Upper truncation removal on the Fourier side, matched to the
already-established actual upper-truncation DCT of the physical kernel. -/
theorem physicalGraphPairing_fourier_dot (f : ℝ→ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0<ε) (u v : 𝓢(ℝ,ℂ)) :
    physicalGraphPairingDot f ε u v =
      ∫ z : ℝ×ℝ,
        physicalInfiniteHilbertMultiplierDot ε (z.2-f z.1)*wigner 1 u v z.1 z.2 ∂μ₂ := by
  have hW := actualWigner_product_integrable_dot u v
  have hD : Tendsto (fun H =>
      ∫ z : ℝ×ℝ, physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)*wigner 1 u v z.1 z.2 ∂μ₂)
      atTop (𝓝 (∫ z : ℝ×ℝ,physicalInfiniteHilbertMultiplierDot ε (z.2-f z.1)*
          wigner 1 u v z.1 z.2 ∂μ₂)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ×ℝ => (6/Real.pi)*‖wigner 1 u v z.1 z.2‖)
    · filter_upwards [eventually_ge_atTop ε] with H hH
      have hM := (physicalTruncatedHilbertMultiplier_measurable_dot hε hH).comp
        (measurable_snd.sub (hf.measurable.comp measurable_fst))
      exact hM.aestronglyMeasurable.mul hW.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop ε] with H hH
      exact Filter.Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (physicalTruncatedHilbertMultiplier_norm_le_dot _ hε hH) (norm_nonneg _)
    · exact hW.norm.const_mul _
    · exact Filter.Eventually.of_forall fun z =>
        (physicalTruncatedHilbertMultiplier_tendsto_upper_dot ε (z.2-f z.1) hε).mul_const _
  have hActual := physicalGraphPairingFinite_tendsto_upper_dot f hf hε u v
  have hSame : (fun H => physicalGraphPairingFiniteDot f ε H u v) =ᶠ[atTop]
      (fun H => ∫ z : ℝ×ℝ, physicalTruncatedHilbertMultiplierDot ε H (z.2-f z.1)*
        wigner 1 u v z.1 z.2 ∂μ₂) := by
    filter_upwards [eventually_ge_atTop ε] with H hH
    exact physicalGraphPairingFinite_fourier_dot f hf hε hH u v
  exact tendsto_nhds_unique (hActual.congr' hSame) hD

/-- Remove the positive lower truncation in the actual kernel pairing.
This is a full filter limit, not just a selected sequence. -/
theorem physicalGraphPairing_tendsto_step_dot (f : ℝ→ℝ) (hf : Continuous f)
    (u v : 𝓢(ℝ,ℂ)) :
    Tendsto (fun ε => physicalGraphPairingDot f ε u v) (𝓝[>] 0)
      (𝓝 (∫ z : ℝ×ℝ, physicalGraphStepMultiplierDot (z.2-f z.1)*
        wigner 1 u v z.1 z.2 ∂μ₂)) := by
  have hW := actualWigner_product_integrable_dot u v
  have hD : Tendsto (fun ε =>
      ∫ z : ℝ×ℝ, physicalInfiniteHilbertMultiplierDot ε (z.2-f z.1)*wigner 1 u v z.1 z.2 ∂μ₂)
      (𝓝[>] 0) (𝓝 (∫ z : ℝ×ℝ, physicalGraphStepMultiplierDot (z.2-f z.1)*
        wigner 1 u v z.1 z.2 ∂μ₂)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ×ℝ => (6/Real.pi)*‖wigner 1 u v z.1 z.2‖)
    · exact Filter.Eventually.of_forall fun ε =>
        ((physicalInfiniteHilbertMultiplier_measurable_dot ε).comp
          (measurable_snd.sub (hf.measurable.comp measurable_fst))).aestronglyMeasurable.mul
          hW.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Filter.Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (physicalInfiniteHilbertMultiplier_norm_le_dot _ _ hε) (norm_nonneg _)
    · exact hW.norm.const_mul _
    · exact Filter.Eventually.of_forall fun z =>
        (physicalInfiniteHilbertMultiplier_tendsto_zero_dot (z.2-f z.1)).mul_const _
  refine hD.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (physicalGraphPairing_fourier_dot f hf hε u v).symm

/-- The graph itself has zero planar Lebesgue measure, by singleton
vertical fibers; no boundary area premise is supplied. -/
theorem actualGraph_boundary_null_dot (f : ℝ→ℝ) (hf : Continuous f) :
    μ₂ {z : ℝ×ℝ | z.2=f z.1} = 0 := by
  have hm : MeasurableSet {z : ℝ×ℝ | z.2=f z.1} :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  apply Measure.measure_prod_null_of_ae_null hm
  exact Filter.Eventually.of_forall fun q => by
    have he : Prod.mk q ⁻¹' {z : ℝ×ℝ | z.2=f z.1} = {f q} := by
      ext p
      rfl
    change (volume : Measure ℝ) (Prod.mk q ⁻¹' {z : ℝ×ℝ | z.2=f z.1}) = 0
    rw [he,measure_singleton]

/-- The actual sign multiplier equals the strict subgraph indicator
minus half the full mass, after ignoring the null graph. -/
theorem physicalGraphStep_integral_dot (f : ℝ→ℝ) (hf : Continuous f)
    (u v : 𝓢(ℝ,ℂ)) :
    (∫ z : ℝ×ℝ, physicalGraphStepMultiplierDot (z.2-f z.1)*
        wigner 1 u v z.1 z.2 ∂μ₂) =
      subgraphForm f u v - (1/2:ℂ)*inner ℂ (v.toLp 2 (volume : Measure ℝ))
        (u.toLp 2 (volume : Measure ℝ)) := by
  let S : Set (ℝ×ℝ) := {z | z.2<f z.1}
  let W : ℝ×ℝ→ℂ := fun z => wigner 1 u v z.1 z.2
  have hS : MeasurableSet S := (isOpen_lt continuous_snd (hf.comp continuous_fst)).measurableSet
  have hW : Integrable W μ₂ := actualWigner_product_integrable_dot u v
  have hN : ∀ᵐ z : ℝ×ℝ ∂μ₂, z.2≠f z.1 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using actualGraph_boundary_null_dot f hf
  have hEq : (fun z : ℝ×ℝ => physicalGraphStepMultiplierDot (z.2-f z.1)*W z) =ᵐ[μ₂]
      (fun z => S.indicator W z-(1/2:ℂ)*W z) := by
    filter_upwards [hN] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · have hlt : z.2-f z.1<0 := sub_neg.mpr h
      simp [physicalGraphStepMultiplierDot,not_lt_of_ge hlt.le,hlt,S,h,Set.indicator]
      ring
    · have hgt : 0<z.2-f z.1 := sub_pos.mpr h
      simp [physicalGraphStepMultiplierDot,hgt,S,not_lt_of_ge h.le,Set.indicator]
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e μ₂ (volume : Measure ℂ) := by
    rw [← Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  let Wc : ℂ→ℂ := fun z => wigner 1 u v z.re z.im
  have hFull : (∫ z, W z ∂μ₂) =
      inner ℂ (v.toLp 2 (volume : Measure ℝ)) (u.toLp 2 (volume : Measure ℝ)) := by
    calc
      _ = ∫ z : ℂ, Wc z := he.integral_comp' Wc
      _ = _ := wigner_total one_pos u v
  have hStrict : (∫ z in S, W z ∂μ₂) = subgraphForm f u v := by
    let Sc : Set ℂ := {z | z.im<f z.re}
    have hSc : MeasurableSet Sc := (isOpen_lt Complex.continuous_im (hf.comp Complex.continuous_re)).measurableSet
    rw [subgraphForm_apply]
    simp_rw [wignerLp_schwartz]
    change (∫ z in S, W z ∂μ₂) = ∫ z in Sc, Wc z
    rw [← integral_indicator hS,← integral_indicator hSc]
    convert he.integral_comp' (Sc.indicator Wc) using 2
    funext z
    by_cases hz : z.2<f z.1 <;>
      simp [Set.indicator,S,Sc,W,Wc,e,Complex.measurableEquivRealProd_symm_apply,hz]
  change (∫ z, physicalGraphStepMultiplierDot (z.2-f z.1)*W z ∂μ₂) = _
  rw [integral_congr_ae hEq,integral_sub (hW.indicator hS) (hW.const_mul (1/2:ℂ)),
    integral_indicator hS,integral_const_mul,hStrict,hFull]

/-- **Actual graph principal-value formula**, Trapasso Prop. 3.2 in the
original h=1 Wigner convention, for every continuous physical graph.
The graph cutoff below the graph minus half the identity equals the
true limit of the literal physical Hilbert kernel pairings as epsilon
decreases to zero. There is no uniform operator estimate in this result. -/
theorem physicalGraph_propositionThreeTwo_dot (f : ℝ→ℝ) (hf : Continuous f)
    (u v : 𝓢(ℝ,ℂ)) :
    Tendsto (fun ε => physicalGraphPairingDot f ε u v) (𝓝[>] 0)
      (𝓝 (subgraphForm f u v - (1/2:ℂ)*inner ℂ
        (v.toLp 2 (volume : Measure ℝ)) (u.toLp 2 (volume : Measure ℝ)))) := by
  have h := physicalGraphPairing_tendsto_step_dot f hf u v
  rw [physicalGraphStep_integral_dot f hf u v] at h
  exact h

#print axioms actualWigner_product_integrable_dot
#print axioms actualMidpointGraphPairing_fourier_dot
#print axioms physicalGraphPairingFinite_fourier_dot
#print axioms physicalGraphPairing_fourier_dot
#print axioms physicalGraphPairing_tendsto_step_dot
#print axioms actualGraph_boundary_null_dot
#print axioms physicalGraphStep_integral_dot
#print axioms physicalGraph_propositionThreeTwo_dot
end Wigner.PaperOneTrapasso
