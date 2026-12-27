module
public import InteriorRamp
public import ChordMass

@[expose] public section

/-!
Local uniform endpoint control of the physical Abel complement.
For one analytic projection chart, compactness gives a common bound on
all regular factors. The estimate holds on intervals crossing either
endpoint, uniformly as the regularization parameter decreases to zero.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Metric Wigner.Fock
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b t : ℝ} {K : Set ℂ}

/-- A closed rectangle extending to both sides of the real segment lies in
the chart. The four bounds in the short-interval estimate hold throughout. -/
theorem chord_factor_bounds (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b) :
    ∃ δ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ Icc (a - δ) (b + δ), ∀ s ∈ Icc 0 δ,
      let z := (x : ℂ) + s * Complex.I
      z ∈ V ∧ ‖interiorF g a b z‖ ≤ M ∧ ‖g z‖ ≤ M ∧
        ‖deriv g z‖ ≤ M ∧ ‖segmentRoot a b z‖ ≤ M := by
  let P (p : ℝ × ℝ) := (p.1 : ℂ) + p.2 * Complex.I
  have hP : Continuous P := by unfold P; fun_prop
  let E := Icc a b ×ˢ ({0} : Set ℝ)
  have he : IsCompact E := isCompact_Icc.prod isCompact_singleton
  have heV : E ⊆ P ⁻¹' V := by
    rintro ⟨x,s⟩ ⟨hx, hs⟩
    change s = 0 at hs
    have hx' : x ∈ [[a,b]] := by rw [uIcc_of_le hab.le]; exact hx
    simpa [P, hs] using real_segment_mem hV ha hb hx'
  obtain ⟨δ, hd, hδ⟩ := he.exists_cthickening_subset_open (ho.preimage hP) heV
  let T := P '' cthickening δ E
  have hT : IsCompact T := he.cthickening.image hP
  have hTV : T ⊆ V := image_subset_iff.mpr hδ
  have hc : ContinuousOn (interiorF g a b) V :=
    continuousOn_const.sub (halfHilbert_slice hV ho ha hb hg).deriv.continuousOn
  have hR : Continuous (fun z => ‖segmentRoot a b z‖) := by
    simp_rw [norm_segmentRoot]
    fun_prop
  let B (z : ℂ) := ‖interiorF g a b z‖ + ‖g z‖ + ‖deriv g z‖ + ‖segmentRoot a b z‖
  have hB : ContinuousOn B V :=
    ((hc.norm.add hg.continuousOn.norm).add hg.deriv.continuousOn.norm).add hR.continuousOn
  obtain ⟨M,hM⟩ := hT.bddAbove_image (hB.mono hTV)
  refine ⟨δ, hd, max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx s hs
  have hmem : (x : ℂ) + s * Complex.I ∈ T := by
    refine ⟨(x,s), ?_, rfl⟩
    let y := projIcc a b hab.le x
    refine mem_cthickening_of_dist_le _ (y.val, 0) δ E ⟨y.property, rfl⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_of_nonneg hs.1, max_le_iff]
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, hs.2⟩
    · have hle : y.val ≤ x + δ := by
        rw [show y.val = _ from coe_projIcc a b hab.le x]
        exact max_le (by linarith [hx.1]) ((min_le_right _ _).trans (by linarith))
      linarith
    · have hle : x - δ ≤ y.val := by
        rw [show y.val = _ from coe_projIcc a b hab.le x]
        exact le_trans (le_min (by linarith [hx.2]) (by linarith)) (le_max_right _ _)
      linarith
  have hu := (hM (mem_image_of_mem B hmem)).trans (le_max_left M 1)
  unfold B at hu
  let z := (x : ℂ) + s * Complex.I
  refine ⟨hTV hmem, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hu, norm_nonneg (interiorF g a b z), norm_nonneg (g z),
      norm_nonneg (deriv g z), norm_nonneg (segmentRoot a b z)]

#print axioms chord_factor_bounds

/-- The constants are chosen before both the height and the subinterval.
There are no pointwise size hypotheses on the analytic factor. -/
theorem chordRamp_local_bound (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)) :
    ∃ δ > (0 : ℝ), ∃ M > (0 : ℝ), ∀ s ∈ Ioc 0 δ, ∀ l r : ℝ,
      a - δ ≤ l → l ≤ r → r ≤ b + δ →
      IntervalIntegrable (fun x => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x) volume l r ∧
      (∫ x in l..r, ‖1 - (2 : ℂ)⁻¹ * chordRamp s K t x‖) ≤
        (r - l) * (M + M * M) + M * (r - l + 4 * Real.sqrt (b - a) * Real.sqrt (r - l)) := by
  obtain ⟨δ, hd, M, hM, h⟩ := chord_factor_bounds hV ho hg ha hb hab
  refine ⟨δ, hd, M, hM, ?_⟩
  intro s hs l r hl hlr hu
  have hpath (x : ℝ) (hx : x ∈ Icc l r) :=
    h x (Icc_subset_Icc hl hu hx) s (Ioc_subset_Icc_self hs)
  have hp (x : ℝ) (hx : x ∈ Icc l r) := (hpath x hx).1
  have hi := intervalIntegrable_normalized_deriv hV ho hg ha hb hab hlr hs.1 hp
  have he := chordRamp_eq_normalized hV hg ha hb hab hr hL hs.1
  have hramp : IntervalIntegrable (fun x => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x) volume l r := by
    simp_rw [he]
    rw [intervalIntegrable_iff]
    exact (Complex.ofRealCLM.comp Complex.reCLM).integrable_comp hi.def'
  refine ⟨hramp, ?_⟩
  refine le_trans (intervalIntegral.integral_mono_on hlr hramp.norm hi.norm ?_)
    (integral_norm_normalized_deriv_le hV ho hg ha hb hab hlr hs.1 hp
      (fun x hx => (hpath x hx).2.1) (fun x hx => (hpath x hx).2.2.1)
      (fun x hx => (hpath x hx).2.2.2.1) (fun x hx => (hpath x hx).2.2.2.2))
  intro x _
  rw [he x, Complex.norm_real, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

#print axioms chordRamp_local_bound

/-- Local nonconcentration of the regularized complement at every point
of the closed projection, uniformly in the center and the height. -/
theorem chordRamp_local_small (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u)) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ s ∈ Ioc 0 δ, ∀ x ∈ Icc a b, ∀ d ∈ Ioo 0 η,
      (∫ u in (x - d)..(x + d), ‖1 - (2 : ℂ)⁻¹ * chordRamp s K t u‖) < ε := by
  obtain ⟨δ, hd, M, _, h⟩ := chordRamp_local_bound hV ho hg ha hb hab hr hL
  refine ⟨δ, hd, ?_⟩
  intro ε hε
  let B (d : ℝ) := (2 * d) * (M + M * M) +
    M * (2 * d + 4 * Real.sqrt (b - a) * Real.sqrt (2 * d))
  have hc : Continuous B := by unfold B; fun_prop
  have hb0 : B 0 < ε := by simpa [B] using hε
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hb0))
  refine ⟨min δ η, lt_min hd hη, ?_⟩
  intro s hs x hx d hD
  have hdδ := hD.2.trans_le (min_le_left _ _)
  have hdη := hD.2.trans_le (min_le_right _ _)
  have hsmall : B d < ε := hsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hD.1]
    exact hdη)
  apply lt_of_le_of_lt (h s hs (x - d) (x + d)
    (by linarith [hx.1]) (by linarith [hD.1]) (by linarith [hx.2])).2
  rw [show x + d - (x - d) = 2 * d by ring]
  exact hsmall

#print axioms chordRamp_local_small

end Wigner.Strip.Interior
