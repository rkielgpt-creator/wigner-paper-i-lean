module
public import CarrierFiniteSupport
public import CarrierSmoothing
public import NegativeCorrection
public import UnboundedComplement
public import WignerEndpointProperRegionDot
public import WignerDecay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Joint continuity on a proper domain. Adapted from CarrierFormContinuous.
Adapt the moment estimates of WignerDecay to a neighborhood of the two
test functions. The resulting integrable bound works for every region. -/
noncomputable section
set_option maxHeartbeats 800000
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped ComplexConjugate SchwartzMap

private theorem endpoint_local_power {ι : Type*} {l : Filter ι}
    (D : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) (hd : Continuous D)
    (w : ℝ → ℝ → ℝ)
    (step : ∀ (f g : 𝓢(ℝ, ℂ)) (q p : ℝ), |w q p| * ‖wigner 1 f g q p‖ ≤
      (1/2:ℝ) * (‖wigner 1 (D f) g q p‖ + ‖wigner 1 f (D g) q p‖))
    {F G : ι → 𝓢(ℝ, ℂ)} {f g : 𝓢(ℝ, ℂ)}
    (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) (m : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ q p : ℝ, |w q p|^m * ‖wigner 1 (F i) (G i) q p‖ ≤ C := by
  induction m generalizing F G f g with
  | zero =>
    let N := fun u : 𝓢(ℝ, ℂ) => ‖u.toLp 2 (volume : Measure ℝ)‖
    have hn : Continuous N := SchwartzMap.continuous_toLp.norm
    have ht := (((hn.tendsto f).comp hf).const_mul ((π*1)⁻¹)).mul ((hn.tendsto g).comp hg)
    refine ⟨(π*1)⁻¹ * N f * N g + 1, ?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _))] with i hi
    intro q p
    have hh := wignerLp_bound (h := 1) one_pos ((F i).toLp 2) ((G i).toLp 2) (coordinate q p)
    rw [wignerLp_schwartz] at hh
    rw [pow_zero,one_mul]
    apply le_trans _ hi.le
    simpa [coordinate, N, Function.comp_def] using hh
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih ((hd.tendsto f).comp hf) hg
    obtain ⟨b,hb⟩ := ih hf ((hd.tendsto g).comp hg)
    refine ⟨1/2*(a+b), ?_⟩
    filter_upwards [ha,hb] with i hu hv
    intro q p
    rw [pow_succ,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (step _ _ q p) (by positivity)).trans
    rw [mul_left_comm, mul_add (|w q p|^m)]
    exact mul_le_mul_of_nonneg_left (add_le_add (hu q p) (hv q p)) (by norm_num)

private theorem endpoint_pos_step (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    |q| * ‖wigner 1 f g q p‖ ≤
      (1/2:ℝ) * (‖wigner 1 (timesPosition f) g q p‖ + ‖wigner 1 f (timesPosition g) q p‖) := by
  have h := norm_add_le (wigner 1 (timesPosition f) g q p) (wigner 1 f (timesPosition g) q p)
  rw [wigner_position one_pos, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith

private theorem endpoint_mom_step (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    |p| * ‖wigner 1 f g q p‖ ≤
      (1/2:ℝ) * (‖wigner 1 (waveDerivative f) g q p‖ + ‖wigner 1 f (waveDerivative g) q p‖) := by
  have h := norm_sub_le (wigner 1 (waveDerivative f) g q p) (wigner 1 f (waveDerivative g) q p)
  rw [wigner_momentum one_pos, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < π*1 by positivity)] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ (1:ℝ)/2 by norm_num))
  apply le_of_eq
  have := pi_pos
  field_simp

variable {ι : Type*} {l : Filter ι} {F G : ι → 𝓢(ℝ,ℂ)} {f g : 𝓢(ℝ, ℂ)}

private theorem endpoint_local_dom (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) :
    ∃ b : ℂ → ℝ, Integrable b ∧ ∀ᶠ i in l, ∀ z : ℂ,
      ‖wignerLp 1 ((F i).toLp 2) ((G i).toLp 2) z‖ ≤ b z := by
  have hp : Continuous timesPosition :=
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)).continuous
  have hd : Continuous waveDerivative := (SchwartzMap.derivCLM ℂ ℂ).continuous
  obtain ⟨a,ha⟩ := endpoint_local_power timesPosition hp (fun x _ => x) endpoint_pos_step hf hg 0
  obtain ⟨b,hb⟩ := endpoint_local_power timesPosition hp (fun x _ => x) endpoint_pos_step hf hg 4
  obtain ⟨c,hc⟩ := endpoint_local_power waveDerivative hd (fun _ y => y) endpoint_mom_step hf hg 4
  have hi := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (3*(a+b+c))
  rw [← Measure.volume_eq_prod] at hi
  refine ⟨_, Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hi, ?_⟩
  filter_upwards [ha,hb,hc] with i h0 h1 h2
  intro z
  simp only [Function.comp_apply, wignerLp_schwartz]
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),mul_comm]
  have hw : (1+z.re^2)*(1+z.im^2) ≤ 3*(1+|z.re|^4+|z.im|^4) := by
    rw [show (4:ℕ) = 2*2 by norm_num, pow_mul (|_|), pow_mul (|_|), sq_abs, sq_abs]
    nlinarith only [sq_nonneg (1-z.re^2),sq_nonneg (1-z.im^2),sq_nonneg (z.re^2-z.im^2)]
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [mul_assoc,add_mul,add_mul,one_mul]
  have h₀ := h0 z.re z.im
  rw [pow_zero,one_mul] at h₀
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ (h1 z.re z.im)) (h2 z.re z.im)) (by norm_num)

private theorem endpoint_local_pointwise (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) (z : ℂ) :
    Tendsto (fun i => wignerLp 1 ((F i).toLp 2) ((G i).toLp 2) z) l
      (𝓝 (wignerLp 1 (f.toLp 2) (g.toLp 2) z)) := by
  have hl : Continuous (fun u : 𝓢(ℝ, ℂ) => u.toLp 2 (volume : Measure ℝ)) :=
    SchwartzMap.continuous_toLp
  have hu := (wignerLp_uniform one_pos ((hl.tendsto f).comp hf)
    ((hl.tendsto g).comp hg)).tendsto_at z
  simpa only [Function.comp_apply] using hu

private theorem endpoint_integrated [l.IsCountablyGenerated] (A : Set ℂ)
    (U : ι → ℂ → ℂ) (V : ℂ → ℂ) (hc : ∀ i, Continuous (U i))
    (hdom : ∃ b : ℂ → ℝ, Integrable b ∧ ∀ᶠ i in l, ∀ z, ‖U i z‖ ≤ b z)
    (ht : ∀ z, Tendsto (fun i => U i z) l (𝓝 (V z))) :
    Tendsto (fun i => ∫ z in A, U i z) l (𝓝 (∫ z in A, V z)) := by
  obtain ⟨b,hb,hbd⟩ := hdom
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun i => (hc i).aestronglyMeasurable)
    ?_ (hb.integrableOn (s := A)) (ae_of_all _ ht)
  exact hbd.mono fun i hi => ae_of_all _ hi

private theorem endpoint_local_integral [l.IsCountablyGenerated] (h : Set ℂ)
    (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => endpointRegionFormDot h (F i) (G i)) l (𝓝 (endpointRegionFormDot h f g)) := by
  have hc (i : ι) := wignerLp_continuous (h := (1:ℝ)) zero_lt_one
    ((F i).toLp 2 (volume : Measure ℝ)) ((G i).toLp 2 (volume : Measure ℝ))
  have hit := endpoint_integrated (l:=l) h
    (fun i : ι => wignerLp (1:ℝ) ((F i).toLp 2 (volume : Measure ℝ))
      ((G i).toLp 2 (volume : Measure ℝ)))
    (wignerLp (1:ℝ) (f.toLp 2 (volume : Measure ℝ)) (g.toLp 2 (volume : Measure ℝ)))
    hc (endpoint_local_dom hf hg) (endpoint_local_pointwise hf hg)
  exact hit

theorem endpointRegionFormDot_continuous (h : Set ℂ) :
    Continuous (fun t : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) => endpointRegionFormDot h t.1 t.2) :=
  continuous_iff_continuousAt.mpr (fun t =>
    endpoint_local_integral h (continuous_fst.tendsto t) (continuous_snd.tendsto t))

#print axioms endpointRegionFormDot_continuous

theorem endpointRestrictedForm_continuous (D : Set ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    Continuous (fun t : EndpointTestsDot I × EndpointTestsDot I =>
      endpointRestrictedFormDot D f I t.1 t.2) := by
  let P : EndpointTestsDot I × EndpointTestsDot I → 𝓢(ℝ,ℂ) × 𝓢(ℝ,ℂ) :=
    fun t => (t.1.val,t.2.val)
  have hp : Continuous P := by
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  change Continuous (fun t : EndpointTestsDot I × EndpointTestsDot I =>
    endpointRegionFormDot (endpointProperRegionDot D f) (P t).1 (P t).2)
  exact (endpointRegionFormDot_continuous (endpointProperRegionDot D f)).comp hp

theorem endpointProperForm_eq_complement (D : Set ℝ) (f : ℝ → ℝ) :
    endpointProperFormDot D f =
      complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im} := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact (complementRegionForm_restricted D f u v).symm

theorem endpointRestrictedForm_index {D : Set ℝ} {f : ℝ → ℝ} (I : Set ℝ) {k : ℕ}
    (hk : IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k) :
    IndexLE (endpointRestrictedFormDot D f I) k := by
  rw [← endpointProperForm_eq_complement] at hk
  let T := (endpointSupportedSchwartzDot I).subtype
  intro v hv hneg
  apply hk (T ∘ v) (hv.map' T (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  intro x hx hx0
  rw [Set.range_comp,Submodule.span_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact hneg _ hy (fun hy0 => hx0 (by rw [hy0,map_zero]))

#print axioms endpointRestrictedForm_continuous
#print axioms endpointProperForm_eq_complement
#print axioms endpointRestrictedForm_index
end Wigner.NegativeCorrection
end

/-!
# Moving basis in a fixed compact support window

The starting vectors are selected in the restricted space before any
cutoff is fixed. Their supports lie in one compact subset S, even for
the empty basis. Every compactly supported Schwartz multiplier equal
to one on S gives the required approximating family.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Filter Topology
open scoped SchwartzMap

variable {I D : Set ℝ} {f : ℝ → ℝ}

def endpointClip (χ : EndpointTestsDot I) (u : 𝓢(ℝ,ℂ)) : EndpointTestsDot I :=
  ⟨SchwartzMap.smulLeftCLM ℂ (⇑χ.val) u,by
    obtain ⟨S,hS,hSI,hχ⟩ := χ.property
    refine ⟨S,hS,hSI,fun t ht => ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.val.hasTemperateGrowth,hχ t ht,zero_smul]⟩

theorem endpointClip_apply (χ : EndpointTestsDot I) (u : 𝓢(ℝ,ℂ)) (x : ℝ) :
    (endpointClip χ u).val x = χ.val x * u x :=
  SchwartzMap.smulLeftCLM_apply_apply χ.val.hasTemperateGrowth u x

theorem endpointClip_smooth_tendsto (χ e : EndpointTestsDot I)
    {S : Set ℝ} (he : ∀ t ∉ S, e.val t = 0) (hχ : ∀ t ∈ S, χ.val t = 1) :
    Tendsto (fun σ : ℝ => endpointClip χ (smoothCarrier σ e.val)) (𝓝[>] 0) (𝓝 e) := by
  have heq : SchwartzMap.smulLeftCLM ℂ (⇑χ.val) e.val = e.val := by
    apply SchwartzMap.ext
    intro t
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.val.hasTemperateGrowth]
    by_cases ht : t ∈ S
    · rw [hχ _ ht,one_smul]
    · rw [he _ ht,smul_zero]
  apply tendsto_subtype_rng.mpr
  have hh := ((SchwartzMap.smulLeftCLM ℂ (⇑χ.val)).continuous.tendsto e.val).comp
    (tendsto_smoothCarrier e.val)
  rw [heq] at hh
  exact hh

theorem endpoint_basis_support {n : ℕ} (e : Fin n → EndpointTestsDot I) :
    ∃ S : Set ℝ, IsCompact S ∧ S ⊆ I ∧ ∀ i, ∀ t ∉ S, (e i).val t = 0 := by
  have he (i : Fin n) : ∃ S : Set ℝ, IsCompact S ∧ S ⊆ I ∧ ∀ t ∉ S, (e i).val t = 0 := (e i).property
  choose T hc hs ht using he
  refine ⟨⋃ i, T i, isCompact_iUnion hc, iUnion_subset hs,fun i t h => ?_⟩
  exact ht i t (fun hi => h (mem_iUnion.mpr ⟨i,hi⟩))

theorem endpoint_moving_basis (I : Set ℝ) {k : ℕ}
    (hk : IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k) :
    ∃ n : ℕ, n ≤ k ∧ IndexLE (endpointRestrictedFormDot D f I) n ∧
      ∃ (e : Fin n → EndpointTestsDot I) (S : Set ℝ) (C : ℝ),
        IsCompact S ∧ S ⊆ I ∧ (∀ i, ∀ t ∉ S, (e i).val t = 0) ∧ 0 < C ∧
        ∀ χ : EndpointTestsDot I, (∀ t ∈ S, χ.val t = 1) →
          ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ a : Fin n → Fin n → ℂ,
            (∀ i j, ‖a i j‖ ≤ C) ∧ ∀ i j,
            endpointRestrictedFormDot D f I
              (∑ r, a i r • endpointClip χ (smoothCarrier σ (e r).val))
              (∑ r, a j r • endpointClip χ (smoothCarrier σ (e r).val)) =
              if i = j then -1 else 0 := by
  obtain ⟨n,hn,hi,e,C,hC,h⟩ := moving_negative_basis_finite (endpointRestrictedForm_index I hk)
    (endpointRestrictedForm_hermitian_dot D f I) (endpointRestrictedForm_continuous D f I)
  obtain ⟨S,hS,hSI,he⟩ := endpoint_basis_support e
  refine ⟨n,hn,hi,e,S,C,hS,hSI,he,hC,fun χ hχ => ?_⟩
  exact h (fun σ u => endpointClip χ (smoothCarrier σ u.val))
    (fun i => endpointClip_smooth_tendsto χ (e i) (he i) hχ)

#print axioms endpointClip_apply
#print axioms endpointClip_smooth_tendsto
#print axioms endpoint_basis_support
#print axioms endpoint_moving_basis
end Wigner.NegativeCorrection

namespace Wigner.NegativeCorrection
open MeasureTheory Wigner.Fock Filter Topology
open scoped SchwartzMap

private theorem endpoint_integrated_norm {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : ι → ℂ → ℂ) (V : ℂ → ℂ) (hc : ∀ i, Continuous (U i))
    (hdom : ∃ b : ℂ → ℝ, Integrable b ∧ ∀ᶠ i in l, ∀ z, ‖U i z‖ ≤ b z)
    (ht : ∀ z, Tendsto (fun i => U i z) l (𝓝 (V z))) :
    Tendsto (fun i => ∫ z : ℂ, ‖U i z‖) l (𝓝 (∫ z : ℂ, ‖V z‖)) := by
  obtain ⟨b,hb,hbd⟩ := hdom
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun i => (hc i).norm.aestronglyMeasurable)
    ?_ hb (ae_of_all _ fun z => (ht z).norm)
  exact hbd.mono fun i hi => ae_of_all _ fun z => by rw [norm_norm]; exact hi z

set_option maxHeartbeats 2200000 in
/-- The same local domination controls the full L¹ mass, allowing Fubini
on each compact family of localized Gaussian packets. -/
theorem endpoint_wigner_mass_continuous
    (p : SchwartzMap ℝ ℂ) :
    Continuous (fun u : SchwartzMap ℝ ℂ => ∫ z : ℂ,
      ‖Wigner.Fock.wignerLp 1 (u.toLp 2) (p.toLp 2) z‖) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have h1 : Tendsto (fun v : 𝓢(ℝ,ℂ) => v) (𝓝 u) (𝓝 u) := tendsto_id
  have h2 : Tendsto (fun _ : 𝓢(ℝ,ℂ) => p) (𝓝 u) (𝓝 p) := tendsto_const_nhds
  have hc (i : 𝓢(ℝ,ℂ)) := wignerLp_continuous (h := (1:ℝ)) zero_lt_one
    (i.toLp 2 (volume : Measure ℝ)) (p.toLp 2 (volume : Measure ℝ))
  have hit := endpoint_integrated_norm (l:=𝓝 u)
    (fun i : 𝓢(ℝ,ℂ) => wignerLp (1:ℝ) (i.toLp 2 (volume : Measure ℝ))
      (p.toLp 2 (volume : Measure ℝ)))
    (wignerLp (1:ℝ) (u.toLp 2 (volume : Measure ℝ)) (p.toLp 2 (volume : Measure ℝ)))
    hc (endpoint_local_dom h1 h2) (endpoint_local_pointwise h1 h2)
  exact hit

#print axioms endpoint_wigner_mass_continuous
end Wigner.NegativeCorrection
