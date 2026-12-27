module
public import EndpointRestricted
public import EndpointWindow
public import CarrierSmoothMixture
public import CarrierMixedPayment
public import CarrierCombine
public import RidgeOperator

@[expose] public section

/-!
# The localized Gaussian mixture

Multiplication by χ is a bounded operator on physical L². Apply it inside
the Bochner integral for the heat kernel. This represents each member
of the moving basis by clipped packets with an L¹ bound independent of
the width, with no regularity requirement on the coefficients.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Oval
open scoped SchwartzMap

variable {I D S : Set ℝ} {f : ℝ → ℝ}

theorem endpointClip_toLp (χ : EndpointTestsDot I) (hχ : ∀ t, ‖χ.val t‖ ≤ 1)
    (u : 𝓢(ℝ,ℂ)) :
    (endpointClip χ u).val.toLp 2 (volume : Measure ℝ) =
      positionMultiplier χ.val.continuous.measurable hχ (u.toLp 2 volume) := by
  let g := u.toLp 2 (volume : Measure ℝ)
  have hm : MemLp (fun q => χ.val q * g q) 2 (volume : Measure ℝ) := by
    apply (Lp.memLp g).of_le_mul (c := 1)
      (χ.val.continuous.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable)
    filter_upwards with q
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hχ q) (norm_nonneg _)
  change _ = hm.toLp _
  apply Lp.ext
  filter_upwards [(endpointClip χ u).val.coeFn_toLp two_ne_zero volume,hm.coeFn_toLp,
    u.coeFn_toLp two_ne_zero volume] with q h1 h2 h3
  change g q = u q at h3
  rw [h1,endpointClip_apply,h2,h3]

def endpointPacket (χ : EndpointTestsDot I) (σ x m : ℝ) : EndpointTestsDot I :=
  endpointClip χ (modPacket σ x m)

theorem endpointPacket_continuous (χ : EndpointTestsDot I) (hχ : ∀ t, ‖χ.val t‖ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (m : ℝ) :
    Continuous (fun y => (endpointPacket χ σ y m).val.toLp 2 (volume : Measure ℝ)) := by
  simp only [endpointPacket,endpointClip_toLp χ hχ]
  exact (positionMultiplier χ.val.continuous.measurable hχ).continuous.comp
    (modPacket_toLp_continuous hσ m)

theorem endpointClip_mixture (χ : EndpointTestsDot I) (hχ : ∀ t, ‖χ.val t‖ ≤ 1)
    (hS : IsCompact S) {σ : ℝ} (hσ : 0 < σ) (e : 𝓢(ℝ,ℂ)) (he : ∀ y ∉ S, e y = 0) :
    (endpointClip χ (smoothCarrier σ e)).val.toLp 2 (volume : Measure ℝ) =
      (√σ:ℂ)⁻¹ • ∫ y in S,
        (mixtureConstant * e y) • (endpointPacket χ σ y 0).val.toLp 2 (volume : Measure ℝ) := by
  let T := positionMultiplier χ.val.continuous.measurable hχ
  have hmix : (smoothCarrier σ e).toLp 2 (volume : Measure ℝ) =
      (√σ:ℂ)⁻¹ • ∫ y in S,
        (mixtureConstant * e y) • (modPacket σ y 0).toLp 2 (volume : Measure ℝ) := by
    rw [smoothCarrier_toLp,← integral_smul]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with y
      rw [translatedKernel_packet hσ,smul_smul,smul_smul,smul_smul]
      congr 1
      ring
    · intro y hy
      rw [he _ hy,mul_zero,zero_smul,smul_zero]
  have hi : IntegrableOn (fun y => (mixtureConstant * e y) •
      (modPacket σ y 0).toLp 2 (volume : Measure ℝ)) S :=
    ((e.continuous.const_mul _).smul (modPacket_toLp_continuous hσ 0)).continuousOn.integrableOn_compact hS
  rw [endpointClip_toLp χ hχ,hmix,map_smul,← T.integral_comp_comm hi]
  simp only [T,endpointPacket,endpointClip_toLp χ hχ,map_smul]

theorem endpoint_combine_packet_mixtures {n : ℕ} (hS : IsCompact S) (C : ℝ) (hC : 0 ≤ C)
    (d : Fin n → ℝ → ℂ) (hd : ∀ i, Continuous (d i)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (s : Fin n → 𝓢(ℝ, ℂ)) (φ : ℝ → WaveSpace) (ρ : ℂ),
    Continuous φ → (∀ j, (s j).toLp 2 (volume : Measure ℝ) =
      ρ • ∫ y in S, d j y • φ y) →
    ∀ b : Fin n → ℂ, (∀ j, ‖b j‖ ≤ C) →
    ∃ w : ℝ → ℂ, Continuous w ∧ (∫ y in S, ‖w y‖) ≤ W ∧
      (∑ j, b j • s j).toLp 2 (volume : Measure ℝ) =
        ρ • ∫ y in S, w y • φ y := by
  let D (y : ℝ) := ∑ j, C * ‖d j y‖
  have hD : Continuous D := continuous_finsetSum _ fun j _ => (hd j).norm.const_mul C
  refine ⟨∫ y in S, D y, integral_nonneg (fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg hC (norm_nonneg _)), ?_⟩
  intro s φ ρ hφ hs b hb
  let w (y : ℝ) := ∑ j, b j * d j y
  have hw : Continuous w := continuous_finsetSum _ fun j _ => (hd j).const_mul _
  refine ⟨w, hw, ?_, ?_⟩
  · refine integral_mono (hw.norm.continuousOn.integrableOn_compact hS) (hD.continuousOn.integrableOn_compact hS) fun y =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
  · change SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) _ = _
    rw [map_sum]
    simp_rw [map_smul, SchwartzMap.toLpCLM_apply, hs, w, Finset.sum_smul]
    rw [integral_finsetSum, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm, ← integral_smul]
      simp_rw [mul_smul]
    · exact fun j _ => (((hd j).const_mul _).smul hφ).continuousOn.integrableOn_compact hS

/-- Normalized negative basis in the actual restricted test space, with
one fixed compact mixing set and a single cutoff. -/
theorem endpoint_moving_mixture {k : ℕ} (a : ℝ) {L : ℝ} (hL : 0 < L)
    (hk : IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k) :
    let J := Ioo (a-L) (a+L)
    ∃ (n : ℕ) (S : Set ℝ) (η W : ℝ) (χ : EndpointTestsDot J),
      n ≤ k ∧ IndexLE (endpointRestrictedFormDot D f J) n ∧
      IsCompact S ∧ S ⊆ J ∧ 0 < η ∧ η < L/10 ∧
      (∀ y ∈ S, |y-a| ≤ L-4*η) ∧ (∀ t, |t-a| ≤ L-η/2 → χ.val t = 1) ∧
      (∀ t, ‖χ.val t‖ ≤ 1) ∧ 0 ≤ W ∧
      ∀ᶠ M : ℝ in atTop, ∃ (v : Fin n → EndpointTestsDot J) (w : Fin n → ℝ → ℂ),
        (∀ i j, endpointRestrictedFormDot D f J (v i) (v j) = if i = j then -1 else 0) ∧
        (∀ i, Continuous (w i)) ∧ (∀ i, (∫ y in S, ‖w i y‖) ≤ W) ∧
        ∀ i, (v i).val.toLp 2 (volume : Measure ℝ) =
          (↑(M^(1/4:ℝ)) : ℂ) • ∫ y in S, w i y •
            (endpointPacket χ (√(1/M)) y 0).val.toLp 2 (volume : Measure ℝ) := by
  intro J
  obtain ⟨n,hn,hi,e,S,C,hS,hSI,he,hC,hm⟩ := endpoint_moving_basis J hk
  obtain ⟨η,hη,hη',hgap⟩ := endpoint_margin hL hS hSI
  obtain ⟨χ,hχ,hχ'⟩ := endpoint_cutoff hη hη' a
  have hfix (t : ℝ) (ht : t ∈ S) : χ.val t = 1 := hχ t ((hgap t ht).trans (by linarith))
  obtain ⟨W,hW,hcombine⟩ := endpoint_combine_packet_mixtures hS C hC.le
    (fun i y => mixtureConstant * (e i).val y) (fun i => (e i).val.continuous.const_mul _)
  refine ⟨n,S,η,W,χ,hn,hi,hS,hSI,hη,hη',hgap,hχ,hχ',hW,?_⟩
  filter_upwards [(carrier_width_tendsto one_pos).eventually (hm χ hfix),
    eventually_gt_atTop (0:ℝ)] with M h hM
  obtain ⟨b,hb,hnorm⟩ := h
  let σ := √(1/M)
  have hσ : 0 < σ := by unfold σ; positivity
  let s (i : Fin n) := endpointClip χ (smoothCarrier σ (e i).val)
  let v (i : Fin n) := ∑ j, b i j • s j
  have hs := hcombine (fun i => (s i).val) (fun y => (endpointPacket χ σ y 0).val.toLp 2 volume)
    (√σ:ℂ)⁻¹ (endpointPacket_continuous χ hχ' hσ 0)
    (fun i => endpointClip_mixture χ hχ' hS hσ _ (he i))
  choose w hw hw' heq using fun i => hs (b i) (hb i)
  refine ⟨v,w,hnorm,hw,hw',fun i => ?_⟩
  have hsc : (√σ:ℂ)⁻¹ = ↑(M^(1/4:ℝ)) := by
    unfold σ
    rw [modPacket_mixture_scale one_pos hM,div_one]
  rw [← hsc]
  simpa only [v, Submodule.coe_sum,Submodule.coe_smul_of_tower] using heq i

#print axioms endpointClip_toLp
#print axioms endpointPacket_continuous
#print axioms endpointClip_mixture
#print axioms endpoint_moving_mixture
end Wigner.NegativeCorrection
