module
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PaperOneTrapassoL2Energy

@[expose] public section

/-!
# Extension of a sharp convolution pairing bound from Schwartz to L²

For the actual kernel k(x-y) with measurable integrable k, Schur gives
a possibly nonuniform bound by its L¹ norm. That bound is used ONLY to
pass to the actual L² limit; the desired uniform constant comes from
the separate sharp estimate on Schwartz test pairs. In particular this
does not identify a variable-truncation Hilbert transform with a
fixed one.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory Filter
open scoped SchwartzMap ComplexConjugate Topology

def convolutionSchurPairDot (k u v : ℝ→ℂ) : ℂ :=
  schurPairDot volume volume (fun z : ℝ×ℝ => k (z.1-z.2)) u v

/- Crude but genuine continuity control for any fixed integrable
convolution kernel. The row and column bounds are its actual L¹ norm,
by measure-preserving subtraction in the appropriate variable. -/
set_option maxHeartbeats 2000000 in
theorem convolution_schur_bound_dot (k u v : ℝ→ℂ)
    (hk : Measurable k) (hkI : Integrable k)
    (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun z : ℝ×ℝ => conj (v z.1)*k (z.1-z.2)*u z.2)
      ((volume : Measure ℝ).prod volume) ∧
    ‖convolutionSchurPairDot k u v‖ ≤
      (∫ t,‖k t‖)*(‖hv.toLp v‖*‖hu.toLp u‖) := by
  let K : ℝ×ℝ→ℂ := fun z => k (z.1-z.2)
  let C : ℝ := ∫ t,‖k t‖
  have hC : 0≤C := integral_nonneg fun _ => norm_nonneg _
  have hK : Measurable K := hk.comp (measurable_fst.sub measurable_snd)
  have hR (x : ℝ) : (∫ y,‖K (x,y)‖)=C :=
    (volume.measurePreserving_sub_left x).integral_comp
      (measurableEmbedding_subLeft x) (fun t => ‖k t‖)
  have hS (y : ℝ) : (∫ x,‖K (x,y)‖)=C := by
    simpa only [K,C,sub_eq_add_neg] using
      (measurePreserving_add_right volume (-y)).integral_comp
        (measurableEmbedding_addRight (-y)) (fun t=>‖k t‖)
  have hRI (x : ℝ) : Integrable (fun y => ‖K (x,y)‖) :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hkI.norm
  have hSI (y : ℝ) : Integrable (fun x => ‖K (x,y)‖) := by
    simpa only [K,sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_right volume (-y)).integrable_comp_of_integrable hkI.norm
  have hh := schur_pair_bound_dot volume volume K u v hK huM hvM
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv)
    hC hC hRI hSI (fun x => (hR x).le) (fun y => (hS y).le)
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  simp only [Real.sqrt_mul hC,l2_energy_toLp_dot hv,l2_energy_toLp_dot hu]
  calc
    _ = (Real.sqrt C)^2*(‖hv.toLp v‖*‖hu.toLp u‖) := by ring
    _ = _ := by rw [Real.sq_sqrt hC]

/-- Quantitative variation of the actual integral, using its
absolute integrability. No independent abstract sesquilinear form
or artificial convolution operator is introduced. -/
theorem convolution_schur_difference_dot (k u u' v v' : ℝ→ℂ)
    (hk : Measurable k) (hkI : Integrable k)
    (huM : Measurable u) (hu'M : Measurable u') (hvM : Measurable v) (hv'M : Measurable v')
    (hu : MemLp u 2 volume) (hu' : MemLp u' 2 volume)
    (hv : MemLp v 2 volume) (hv' : MemLp v' 2 volume) :
    ‖convolutionSchurPairDot k u' v'-convolutionSchurPairDot k u v‖ ≤
      (∫ t,‖k t‖)*(‖hv'.toLp v'‖*‖hu'.toLp u'-hu.toLp u‖+
        ‖hv'.toLp v'-hv.toLp v‖*‖hu.toLp u‖) := by
  have h₁ := convolution_schur_bound_dot k u' v' hk hkI hu'M hv'M hu' hv'
  have h₂ := convolution_schur_bound_dot k u v hk hkI huM hvM hu hv
  have h₃ := convolution_schur_bound_dot k (u'-u) v' hk hkI (hu'M.sub huM) hv'M
    (hu'.sub hu) hv'
  have h₄ := convolution_schur_bound_dot k u (v'-v) hk hkI huM (hv'M.sub hvM)
    hu (hv'.sub hv)
  have hEq : convolutionSchurPairDot k u' v'-convolutionSchurPairDot k u v =
      convolutionSchurPairDot k (u'-u) v'+convolutionSchurPairDot k u (v'-v) := by
    unfold convolutionSchurPairDot schurPairDot
    rw [← integral_sub h₁.1 h₂.1,← integral_add h₃.1 h₄.1]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.sub_apply,map_sub]
    ring
  rw [hEq]
  calc
    _ ≤ ‖convolutionSchurPairDot k (u'-u) v'‖+‖convolutionSchurPairDot k u (v'-v)‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      have h := add_le_add h₃.2 h₄.2
      rw [MemLp.toLp_sub hu' hu,MemLp.toLp_sub hv' hv] at h
      calc
        _ ≤ _ := h
        _ = _ := by ring

/-- Actual sequences of Schwartz vectors realizing an arbitrary L²
function in the exact ambient Hilbert space. -/
theorem schwartz_l2_sequence_dot {u : ℝ→ℂ} (hu : MemLp u 2 volume) :
    ∃ U : ℕ→𝓢(ℝ,ℂ),
      Tendsto (fun n => (U n).toLp 2 (volume : Measure ℝ)) atTop (𝓝 (hu.toLp u)) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp (hd (hu.toLp u))
  choose U hU using hw
  refine ⟨U,?_⟩
  have hEq : (fun n => (U n).toLp 2 (volume : Measure ℝ))=w :=
    funext fun n => by simpa only [SchwartzMap.toLpCLM_apply] using hU n
  rw [hEq]
  exact hlim

/-- Upgrade an actual sharp Schwartz bound to the same bound on
arbitrary measurable L² test representatives. Both tests are
approximated by Schwartz functions, and the true Schur continuity
estimate controls the difference, with no exchange of a varying
truncation or an assumed sharp bound for a new class. -/
theorem convolution_schur_sharp_extension_dot (k : ℝ→ℂ) (hk : Measurable k)
    (hkI : Integrable k) (C : ℝ)
    (hSharp : ∀ U V : 𝓢(ℝ,ℂ),
      ‖convolutionSchurPairDot k U V‖ ≤
        C*(‖V.toLp 2 (volume : Measure ℝ)‖*‖U.toLp 2 (volume : Measure ℝ)‖))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ‖convolutionSchurPairDot k u v‖≤C*(‖hv.toLp v‖*‖hu.toLp u‖) := by
  obtain ⟨U,hU⟩ := schwartz_l2_sequence_dot hu
  obtain ⟨V,hV⟩ := schwartz_l2_sequence_dot hv
  let L : ℝ := ∫ t,‖k t‖
  have hUd := tendsto_iff_norm_sub_tendsto_zero.mp hU
  have hVd := tendsto_iff_norm_sub_tendsto_zero.mp hV
  have hDiff (n : ℕ) :
      ‖convolutionSchurPairDot k (U n) (V n)-convolutionSchurPairDot k u v‖≤
        L*(‖(V n).toLp 2 (volume : Measure ℝ)‖*
            ‖(U n).toLp 2 (volume : Measure ℝ)-hu.toLp u‖+
          ‖(V n).toLp 2 (volume : Measure ℝ)-hv.toLp v‖*‖hu.toLp u‖) := by
    have h := convolution_schur_difference_dot k u (U n) v (V n) hk hkI
      huM (U n).continuous.measurable hvM (V n).continuous.measurable
      hu ((U n).memLp 2 two_ne_zero volume) hv ((V n).memLp 2 two_ne_zero volume)
    simpa only [← SchwartzMap.toLp_of_ne_zero (U n) two_ne_zero,
      ← SchwartzMap.toLp_of_ne_zero (V n) two_ne_zero] using h
  have hLim : Tendsto (fun n =>
      L*(‖(V n).toLp 2 (volume : Measure ℝ)‖*
          ‖(U n).toLp 2 (volume : Measure ℝ)-hu.toLp u‖+
        ‖(V n).toLp 2 (volume : Measure ℝ)-hv.toLp v‖*‖hu.toLp u‖)) atTop (𝓝 0) := by
    have hConstL : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    have hConstU : Tendsto (fun _ : ℕ => ‖hu.toLp u‖) atTop (𝓝 ‖hu.toLp u‖) :=
      tendsto_const_nhds
    have hT := hConstL.mul ((hV.norm.mul hUd).add (hVd.mul hConstU))
    simpa only [mul_zero,zero_mul,add_zero] using hT
  have hPair : Tendsto (fun n => convolutionSchurPairDot k (U n) (V n)) atTop
      (𝓝 (convolutionSchurPairDot k u v)) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hDiff hLim)
  exact le_of_tendsto_of_tendsto' hPair.norm
    (tendsto_const_nhds.mul (hV.norm.mul hU.norm)) (fun n => hSharp (U n) (V n))

#print axioms convolution_schur_bound_dot
#print axioms convolution_schur_difference_dot
#print axioms schwartz_l2_sequence_dot
#print axioms convolution_schur_sharp_extension_dot
end Wigner.PaperOneTrapasso
