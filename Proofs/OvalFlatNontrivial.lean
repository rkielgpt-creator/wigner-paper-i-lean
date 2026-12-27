module
public import OvalFlatSupport
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! Nontriviality of analytic support graphs on a compact convex body. -/
noncomputable section
namespace Wigner.Oval
open Real Filter Set Topology Wigner.Fock

variable {K : Set ℂ} {P : ℂ} {t : ℝ} {f : ℝ → ℝ}

private theorem rotated_support_shift (P : ℂ) (t x : ℝ) (z : ℂ) :
    P + planeRotation t (x:ℂ) + planeRotation t z =
    P + planeRotation t (x + z) := by rw [map_add,add_assoc]

private theorem support_line_segment (hc : Convex ℝ K) (hP : P ∈ K)
    {x : ℝ} (hx : P + planeRotation t (x:ℂ) ∈ K) :
    ∀ y ∈ Icc 0 x, P + planeRotation t (y:ℂ) ∈ K := by
  intro y hy
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := Icc_subset_segment hy
  have h1 : P + planeRotation t (coordinate 0 0) ∈ K := by simpa [coordinate] using hP
  have h2 : P + planeRotation t (coordinate x 0) ∈ K := by simpa [coordinate] using hx
  have hm := hc h1 h2 ha hb hs
  rw [planeRotation_combo _ _ _ _ _ _ hs] at hm
  simpa [coordinate,smul_eq_mul] using hm

private theorem support_line_max (hK : IsCompact K)
    {x : ℝ} (hx : P + planeRotation t (x:ℂ) ∈ K) :
    ∃ m : ℝ, x ≤ m ∧ P + planeRotation t (m:ℂ) ∈ K ∧
      ∀ u : ℝ, P + planeRotation t (u:ℂ) ∈ K → u ≤ m := by
  let q := fun z => (planeRotation t).symm (z - P)
  let S := K ∩ {z | (q z).im = 0}
  have hs : IsCompact S :=
    hK.inter_right (isClosed_eq (show Continuous (fun z => (q z).im) by unfold q; fun_prop)
      continuous_const)
  have he (u : ℝ) : q (P + planeRotation t (u:ℂ)) = (u:ℂ) := by simp [q]
  have hm (u : ℝ) (hu : P + planeRotation t (u:ℂ) ∈ K) :
      P + planeRotation t (u:ℂ) ∈ S := ⟨hu,by simp [he]⟩
  obtain ⟨Q,hQ,hmax⟩ := hs.exists_isMaxOn ⟨_,hm x hx⟩
    (show Continuous (fun z => (q z).re) by unfold q; fun_prop).continuousOn
  have hb (u : ℝ) (hu : P + planeRotation t (u:ℂ) ∈ K) : u ≤ (q Q).re := by
    simpa only [mem_ofPred_eq,he,Complex.ofReal_re] using hmax (hm u hu)
  refine ⟨(q Q).re,hb x hx,?_,hb⟩
  have hy : (q Q).im = 0 := hQ.2
  have hw : ((q Q).re : ℂ) = q Q := Complex.ext rfl (by simp [hy])
  rw [hw]
  simpa [q] using hQ.1

private theorem analytic_zero_of_left (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ y : ℝ in 𝓝[<] 0, f y = 0) :
    ∀ᶠ y : ℝ in 𝓝 0, f y = 0 := by
  refine ha.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h => ?_
  obtain ⟨y,hy,hn⟩ := (he.and (h.filter_mono (nhdsLT_le_nhdsNE 0))).exists
  exact hn hy

/-- The far endpoint of a hypothetical support segment has an analytic
graph in the same oriented frame. Vanishing to its left would continue
strictly past this endpoint. -/
theorem HasRegularAnalyticArcs.no_positive_support_segment (harc : HasRegularAnalyticArcs K)
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hP : P ∈ K)
    (hs : ∀ z : ℂ, P + planeRotation t z ∈ K → 0 ≤ z.im)
    (hi' : ∀ z : ℂ, P + planeRotation t z ∈ interior K → 0 < z.im)
    {x : ℝ} (hx : 0 < x) : P + planeRotation t (x:ℂ) ∉ K := by
  intro h
  obtain ⟨m,hm,hM,hmax⟩ := support_line_max hK h
  have hm' := hx.trans_le hm
  let Q := P + planeRotation t (m:ℂ)
  have hsQ : ∀ z : ℂ, Q + planeRotation t z ∈ K → 0 ≤ z.im := by
    intro z hz
    unfold Q at hz
    rw [rotated_support_shift] at hz
    simpa using hs _ hz
  have hiQ : ∀ z : ℂ, Q + planeRotation t z ∈ interior K → 0 < z.im := by
    intro z hz
    unfold Q at hz
    rw [rotated_support_shift] at hz
    simpa using hi' _ hz
  obtain ⟨f,ha,_,hn,_,he⟩ := harc.support_epigraph hK.isClosed hc hi hM hsQ hiQ
  have he' : ∀ᶠ y : ℝ in 𝓝 0, P + planeRotation t ((m + y : ℝ):ℂ) ∈ K ↔ f y ≤ 0 := by
    have hlim : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [hlim.eventually he] with y hy
    simpa only [rotated_support_shift,Complex.ofReal_add,Complex.ofReal_re,Complex.ofReal_im] using hy
  have hz : ∀ᶠ y : ℝ in 𝓝 0, f y = 0 := by
    apply analytic_zero_of_left ha
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds,
      he'.filter_mono nhdsWithin_le_nhds,
      (lt_mem_nhds (neg_lt_zero.mpr hm')).filter_mono nhdsWithin_le_nhds] with y hy hny hey hmy
    have hy' : y < 0 := hy
    exact le_antisymm (hey.mp (support_line_segment hc hP hM _ ⟨by linarith,by linarith⟩)) hny
  have hcontr : ∀ᶠ y : ℝ in 𝓝[>] 0, False := by
    filter_upwards [self_mem_nhdsWithin,hz.filter_mono nhdsWithin_le_nhds,
      he'.filter_mono nhdsWithin_le_nhds] with y hy hzy hey
    exact (not_le_of_gt (lt_add_of_pos_right m hy)) (hmax _ (hey.mpr hzy.le))
  exact hcontr.exists.choose_spec

/-- The support graph supplied by a regular analytic frontier is a
nonnegative, nonzero germ. Its rotated epigraph agrees with the body. -/
theorem HasRegularAnalyticArcs.nontrivial_epigraph (harc : HasRegularAnalyticArcs K)
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hP : P ∈ frontier K) :
    ∃ (t : ℝ) (f : ℝ → ℝ), AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, 0 ≤ f x) ∧ (¬ ∀ᶠ x in 𝓝 0, f x = 0) ∧
      (∀ᶠ x in 𝓝 0, P + planeRotation t (coordinate x (f x)) ∈ frontier K) ∧
      ∀ᶠ z : ℂ in 𝓝 0, P + planeRotation t z ∈ K ↔ f z.re ≤ z.im := by
  obtain ⟨t,hs,hi'⟩ := exists_inward_support_rotation hc hi hP
  have hP' := hK.isClosed.frontier_subset hP
  obtain ⟨f,ha,h0,hn,hg,he⟩ := harc.support_epigraph hK.isClosed hc hi hP' hs hi'
  refine ⟨t,f,ha,h0,hn,?_,hg,he⟩
  intro h
  have hcontr : ∀ᶠ y : ℝ in 𝓝[>] 0, False := by
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
      hg.filter_mono nhdsWithin_le_nhds] with y hy hfy hgy
    apply harc.no_positive_support_segment hK hc hi hP' hs hi' (show 0 < y from hy)
    simpa [coordinate,hfy] using hK.isClosed.frontier_subset hgy
  exact hcontr.exists.choose_spec

#print axioms HasRegularAnalyticArcs.no_positive_support_segment
#print axioms HasRegularAnalyticArcs.nontrivial_epigraph
end Wigner.Oval
