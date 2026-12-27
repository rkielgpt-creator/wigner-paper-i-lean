module
public import ChordZeros

@[expose] public section

/-!
# Joint holomorphic dependence of the planar chord factor

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex` lines
117-120 at 917b7d15a144a88635255775a3778744661b182d (`bp:continuation`).

Translate the graph of a moving zero to the line y = 0. Divide the local
series term by term, then use continuity on each slice to identify the
values on the graph. Applying this twice handles both endpoints.
-/

open Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace Wigner.Strip.Chord

private abbrev Pair := ℂ × ℂ
private abbrev Coeff (n : ℕ) := Pair [×n]→L[ℂ] ℂ

/-- Split off the first argument of a multilinear map into its two components. -/
private lemma first_coord {n : ℕ} (p : Coeff (n + 1)) (x : Pair) :
    p (fun _ => x) =
      x.1 * p.curryLeft (1, 0) (fun _ => x) +
      x.2 * p.curryLeft (0, 1) (fun _ => x) := by
  have hx : x.1 • ((1, 0) : Pair) + x.2 • ((0, 1) : Pair) = x := by
    ext <;> simp
  calc
    _ = p.curryLeft x (fun _ => x) := by
      rw [ContinuousMultilinearMap.curryLeft_apply]
      exact congrArg p (Fin.cons_self_tail (fun _ => x)).symm
    _ = _ := by
      nth_rw 1 [← hx]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]

/-- Divide the difference between the diagonal and its restriction to y = 0.
An exponential bound suffices to retain a positive radius. -/
private lemma divide_coeff (n : ℕ) (p : Coeff (n + 1)) :
    ∃ q : Coeff n, ‖q‖ ≤ 2 ^ n * ‖p‖ ∧ ∀ x : Pair,
      p (fun _ => x) - p (fun _ => (x.1, 0)) = x.2 * q (fun _ => x) := by
  have hnorm {m : ℕ} (f : Coeff (m + 1)) (v : Pair) (hv : ‖v‖ = 1) :
      ‖f.curryLeft v‖ ≤ ‖f‖ := by
    simpa only [ContinuousMultilinearMap.curryLeft_norm, hv, mul_one] using
      f.curryLeft.le_opNorm v
  induction n with
  | zero =>
    refine ⟨p.curryLeft (0, 1), by simpa using hnorm p (0, 1) (by simp [Prod.norm_def]), ?_⟩
    intro x
    have he : (fun _ : Fin 0 => x) = (fun _ : Fin 0 => ((x.1, 0) : Pair)) :=
      funext fun i => Fin.elim0 i
    rw [first_coord p x, first_coord p (x.1, 0), he]
    simp
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := ih (p.curryLeft (1, 0))
    let π₁ := ContinuousLinearMap.fst ℂ ℂ ℂ
    refine ⟨p.curryLeft (0, 1) + (π₁.smulRight q).uncurryLeft, ?_, ?_⟩
    · have hπ : ‖π₁‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simp [π₁, Prod.norm_def]
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.uncurryLeft_norm, ContinuousLinearMap.norm_smulRight_apply]
      have h₁ := hnorm p (1, 0) (by simp [Prod.norm_def])
      have h₂ := hnorm p (0, 1) (by simp [Prod.norm_def])
      have h₃ := mul_le_of_le_one_left (norm_nonneg q) hπ
      have h₄ := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
      have h₅ := le_mul_of_one_le_left (norm_nonneg p)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))
      rw [pow_succ]
      linarith
    · intro x
      rw [first_coord p x, first_coord p (x.1, 0), add_apply,
        ContinuousLinearMap.uncurryLeft_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul]
      change _ + _ - (x.1 * _ + (0 : ℂ) * _) = _ * (_ + x.1 * q (fun _ => x))
      rw [zero_mul, add_zero]
      linear_combination x.1 * he x

/-- Local analytic division along a straight line, before identifying the
quotient with the prescribed function on each slice. -/
private lemma divide_series {f : Pair → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : Pair → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ x in 𝓝 (0 : Pair), f x - f (x.1, 0) = x.2 * g x := by
  obtain ⟨p, hp⟩ := hf
  choose q hq he using fun n => divide_coeff n (p (n + 1))
  let Q : FormalMultilinearSeries ℂ Pair ℂ := q
  have hQ : 0 < Q.radius := by
    have hp' : 0 < p.shift.radius := by rw [p.radius_shift]; exact hp.radius_pos
    obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp'
    obtain ⟨C, _, hC⟩ := p.shift.norm_mul_pow_le_of_lt_radius hs'
    have hs₀ := ENNReal.coe_pos.mp hs
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < s / 2 by positivity))
      (Q.le_radius_of_bound C ?_)
    intro n
    specialize hC n
    simp only [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_norm] at hC
    refine (mul_le_mul_of_nonneg_right (hq n)
      (by positivity : 0 ≤ (↑(s / 2 : ℝ≥0) : ℝ) ^ n)).trans ?_
    rw [NNReal.coe_div, NNReal.coe_ofNat, div_pow]
    convert hC using 1
    field_simp
  refine ⟨Q.sum, (Q.hasFPowerSeriesOnBall hQ).analyticAt, ?_⟩
  have ht : Tendsto (fun x : Pair => (x.1, (0 : ℂ))) (𝓝 0) (𝓝 (0 : Pair)) :=
    (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [hp.eventually_hasSum, ht.eventually hp.eventually_hasSum,
    Metric.eball_mem_nhds (0 : Pair) hQ] with x hx hx' hxQ
  have hdiff := (hasSum_nat_add_iff' 1).mpr (hx.sub hx')
  have hzero : (fun _ : Fin 0 => x) = (fun _ : Fin 0 => ((x.1, 0) : Pair)) :=
    funext fun i => Fin.elim0 i
  simp only [zero_add, Finset.sum_range_one, hzero, sub_self, sub_zero] at hdiff
  exact hdiff.unique <| ((Q.hasSum hxQ).mul_left x.2).congr_fun fun n => he n x

/-- Straighten the analytic graph through the base point. -/
private lemma divide_graph {a : ℂ → ℂ} {F : Pair → ℂ} {p : Pair}
    (hF : AnalyticAt ℂ F p) (ha : AnalyticAt ℂ a p.1)
    (hzero : ∀ᶠ t in 𝓝 p.1, F (t, a t) = 0) :
    ∃ G : Pair → ℂ, AnalyticAt ℂ G p ∧
      ∀ᶠ x in 𝓝 p, F x = (x.2 - a x.1) * G x := by
  have hw : AnalyticAt ℂ (fun x : Pair => x.2 - a x.1) p :=
    analyticAt_snd.fun_sub (ha.comp analyticAt_fst)
  by_cases he : p.2 = a p.1
  · let T : Pair → Pair := fun x => (p.1 + x.1, x.2 + a (p.1 + x.1))
    let S : Pair → Pair := fun x => (x.1 - p.1, x.2 - a x.1)
    have hT : AnalyticAt ℂ T 0 := by
      have hfst : AnalyticAt ℂ (fun x : Pair => p.1 + x.1) 0 :=
        analyticAt_const.fun_add analyticAt_fst
      exact hfst.prod (analyticAt_snd.fun_add (ha.comp_of_eq hfst (by simp)))
    have hS : AnalyticAt ℂ S p :=
      (analyticAt_fst.fun_sub analyticAt_const).prod hw
    have hT0 : T 0 = p := by simp [T, ← he]
    have hSp : S p = 0 := by simp [S, he]
    obtain ⟨g, hg, hs⟩ := divide_series (hF.comp_of_eq hT hT0)
    have hSt : Tendsto S (𝓝 p) (𝓝 0) := hSp ▸ hS.continuousAt.tendsto
    refine ⟨g ∘ S, hg.comp_of_eq hS hSp, ?_⟩
    filter_upwards [hSt.eventually hs, continuousAt_fst.tendsto.eventually hzero] with x hx h₀
    simpa [Function.comp_apply, S, T, h₀] using hx
  · have hn : p.2 - a p.1 ≠ 0 := sub_ne_zero.mpr he
    refine ⟨_, hF.fun_div hw hn, ?_⟩
    filter_upwards [hw.continuousAt.eventually_ne hn] with x hx
    exact (mul_div_cancel₀ _ hx).symm

/-- Joint analytic division by a moving linear factor. Slice continuity
uniquely determines the missing values on the graph. -/
private lemma analytic_divide {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {a : ℂ → ℂ} {F G : Pair → ℂ} (hF : AnalyticOnNhd ℂ F (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U)
    (hFG : ∀ t ∈ U, ∀ z : ℂ, F (t, z) = (z - a t) * G (t, z))
    (hG : ∀ t ∈ U, ∀ z ∈ V, ContinuousAt (fun w => G (t, w)) z) :
    AnalyticOnNhd ℂ G (U ×ˢ V) := by
  intro p hp
  have hzero : ∀ᶠ t in 𝓝 p.1, F (t, a t) = 0 := by
    filter_upwards [hU.mem_nhds hp.1] with t ht
    rw [hFG t ht, sub_self, zero_mul]
  obtain ⟨g, hg, he⟩ := divide_graph (hF p hp) (ha p.1 hp.1) hzero
  apply hg.congr
  filter_upwards [(hU.prod hV).mem_nhds hp, he.eventually_nhds, hg.eventually_analyticAt]
    with x hx hex hgx
  have hs : Tendsto (fun w => (x.1, w)) (𝓝[≠] x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq (hgx.continuousAt.tendsto.comp hs)
    ((hG _ hx.1 _ hx.2).tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hn : ∀ᶠ w in 𝓝[≠] x.2, w ≠ a x.1 := by
    by_cases hz : x.2 = a x.1
    · rw [← hz]
      exact self_mem_nhdsWithin
    · exact eventually_nhdsWithin_of_eventually_nhds (continuousAt_id.eventually_ne hz)
  filter_upwards [hs.eventually hex, hn] with w hw hnw
  exact mul_left_cancel₀ (sub_ne_zero.mpr hnw) (hw.symm.trans (hFG _ hx.1 w))

private lemma sq_mem_slit {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
  by_cases hi : z.im = 0
  · left
    simpa only [hi, zero_mul, sub_zero] using mul_pos hz hz
  · right
    rw [mul_comm z.im, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hz.ne' hi)

/-- The normalized factor is jointly holomorphic in direction and
abscissa, including on the graphs of the two moving endpoints. -/
theorem analytic_factor {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {D : ℂ → ℂ → ℂ} {a b : ℂ → ℂ} {η : ℝ}
    (hD : AnalyticOnNhd ℂ (Function.uncurry D) (U ×ˢ V))
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U)
    (hc : ∀ t ∈ U, Continuation (D t) (a t) (b t) V η) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => factor (D p.1) (a p.1) (b p.1) p.2) (U ×ˢ V) := by
  let Q : Pair → ℂ := fun p => quotient (D p.1) (a p.1) (b p.1) p.2
  let G : Pair → ℂ := fun p => (p.2 - b p.1) * Q p
  have hQ : ∀ t ∈ U, ∀ z ∈ V, ContinuousAt (fun w => Q (t, w)) z := by
    intro t ht z hz
    have hs := ((hc t ht).analytic z hz).fun_pow 2
    simpa only [factor_sq] using hs.continuousAt
  have hG : AnalyticOnNhd ℂ G (U ×ˢ V) := by
    refine analytic_divide hU hV hD.fun_neg ha ?_ ?_
    · intro t ht z
      change -D t z = (z - a t) * ((z - b t) * quotient (D t) (a t) (b t) z)
      rw [(hc t ht).identity z, factor_sq, weight]
      ring
    · intro t ht z hz
      have hsub : ContinuousAt (fun w => w - b t) z :=
        continuousAt_id.sub (continuousAt_const (y := b t))
      exact hsub.mul (hQ t ht z hz)
  have hqa : AnalyticOnNhd ℂ Q (U ×ˢ V) :=
    analytic_divide hU hV (G := Q) hG hb (fun _ _ _ => rfl) hQ
  intro p hp
  have hslit : Q p ∈ Complex.slitPlane := by
    unfold Q
    rw [← factor_sq]
    exact sq_mem_slit ((hc _ hp.1).positive p.2 (subset_closure hp.2))
  exact (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ hslit).comp
    (hqa p hp)

#print axioms analytic_factor

end Wigner.Strip.Chord
