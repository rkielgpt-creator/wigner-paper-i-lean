module
public import SchwartzSubgraph
public import WignerDecay
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Joint continuity of the complementary Schwartz form.
Adapt the moment estimates of WignerDecay to a neighborhood of the two
test functions. The resulting integrable bound works for every subgraph. -/
noncomputable section
set_option maxHeartbeats 330000
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped ComplexConjugate SchwartzMap

private theorem local_power {ι : Type*} {l : Filter ι}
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

private theorem pos_step (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
    |q| * ‖wigner 1 f g q p‖ ≤
      (1/2:ℝ) * (‖wigner 1 (timesPosition f) g q p‖ + ‖wigner 1 f (timesPosition g) q p‖) := by
  have h := norm_add_le (wigner 1 (timesPosition f) g q p) (wigner 1 f (timesPosition g) q p)
  rw [wigner_position one_pos, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith

private theorem mom_step (f g : 𝓢(ℝ, ℂ)) (q p : ℝ) :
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

private theorem local_dom (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) :
    ∃ b : ℂ → ℝ, Integrable b ∧ ∀ᶠ i in l, ∀ z : ℂ,
      ‖wignerLp 1 ((F i).toLp 2) ((G i).toLp 2) z‖ ≤ b z := by
  have hp : Continuous timesPosition :=
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)).continuous
  have hd : Continuous waveDerivative := (SchwartzMap.derivCLM ℂ ℂ).continuous
  obtain ⟨a,ha⟩ := local_power timesPosition hp (fun x _ => x) pos_step hf hg 0
  obtain ⟨b,hb⟩ := local_power timesPosition hp (fun x _ => x) pos_step hf hg 4
  obtain ⟨c,hc⟩ := local_power waveDerivative hd (fun _ y => y) mom_step hf hg 4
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

private theorem local_pointwise (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) (z : ℂ) :
    Tendsto (fun i => wignerLp 1 ((F i).toLp 2) ((G i).toLp 2) z) l
      (𝓝 (wignerLp 1 (f.toLp 2) (g.toLp 2) z)) := by
  have hl : Continuous (fun u : 𝓢(ℝ, ℂ) => u.toLp 2 (volume : Measure ℝ)) :=
    SchwartzMap.continuous_toLp
  have hu := (wignerLp_uniform one_pos ((hl.tendsto f).comp hf)
    ((hl.tendsto g).comp hg)).tendsto_at z
  simpa only [Function.comp_apply] using hu

private theorem integrated [l.IsCountablyGenerated] (A : Set ℂ)
    (U : ι → ℂ → ℂ) (V : ℂ → ℂ) (hc : ∀ i, Continuous (U i))
    (hdom : ∃ b : ℂ → ℝ, Integrable b ∧ ∀ᶠ i in l, ∀ z, ‖U i z‖ ≤ b z)
    (ht : ∀ z, Tendsto (fun i => U i z) l (𝓝 (V z))) :
    Tendsto (fun i => ∫ z in A, U i z) l (𝓝 (∫ z in A, V z)) := by
  obtain ⟨b,hb,hbd⟩ := hdom
  refine tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun i => (hc i).aestronglyMeasurable)
    ?_ (hb.integrableOn (s := A)) (ae_of_all _ ht)
  exact hbd.mono fun i hi => ae_of_all _ hi

private theorem local_integral [l.IsCountablyGenerated] (h : ℝ → ℝ)
    (hf : Tendsto F l (𝓝 f)) (hg : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => subgraphForm h (F i) (G i)) l (𝓝 (subgraphForm h f g)) := by
  have hc (i : ι) := wignerLp_continuous (h := (1:ℝ)) zero_lt_one
    ((F i).toLp 2 (volume : Measure ℝ)) ((G i).toLp 2 (volume : Measure ℝ))
  have hit := integrated (l:=l) {z : ℂ | z.im < h z.re}
    (fun i : ι => wignerLp (1:ℝ) ((F i).toLp 2 (volume : Measure ℝ))
      ((G i).toLp 2 (volume : Measure ℝ)))
    (wignerLp (1:ℝ) (f.toLp 2 (volume : Measure ℝ)) (g.toLp 2 (volume : Measure ℝ)))
    hc (local_dom hf hg) (local_pointwise hf hg)
  simpa only [subgraphForm_apply] using hit

theorem subgraphForm_continuous (h : ℝ → ℝ) :
    Continuous (fun t : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) => subgraphForm h t.1 t.2) :=
  continuous_iff_continuousAt.mpr (fun t =>
    local_integral h (continuous_fst.tendsto t) (continuous_snd.tendsto t))

#print axioms subgraphForm_continuous
end Wigner.NegativeCorrection
