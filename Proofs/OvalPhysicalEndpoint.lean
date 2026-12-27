module
public import OvalStrictSlice

@[expose] public section

/-! Passing to the support line. If the neighbouring positive-depth
sections have lengths tending to zero, the limit line contains no
interior point. Strict convexity then gives uniqueness and the exterior
half-space. These arguments need no choice of a moving global maximizer. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock

variable {K : Set ℂ} {s x δ y : ℝ}

private theorem ray_mix (s x y z u : ℝ) {a b : ℝ} (h : a+b=1) :
    a • ray s x y + b • ray s z u = ray s (a*x + b*z) (a*y+b*u) := by
  have hb : b = 1-a := by linarith
  rw [hb]
  simp only [ray,coordinate,Complex.real_smul]
  push_cast
  ring

private theorem no_interior_of_collapse {L : ℝ → ℂ}
    (hc : IsClosed K) (hk : StrictConvex ℝ K)
    (hs : ∀ᶠ d in 𝓝[>] (0:ℝ), FrontierChord K s (x-δ*d) (L d))
    (hL : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 0)) (y : ℝ) :
    ray s x y ∉ interior K := by
  intro hy
  have hz : ∀ᶠ z in 𝓝[>] y, ray s x z ∈ interior K := by
    have h : ContinuousAt (ray s x) y := by unfold ray coordinate; fun_prop
    exact (h.eventually (isOpen_interior.eventually_mem hy)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hlt⟩ := (hz.and eventually_mem_nhdsWithin).exists
  have hi (u : ℝ) (hu : ray s x u ∈ interior K) :
      ∀ᶠ d in 𝓝[>] (0:ℝ), ray s (x-δ*d) u ∈ K := by
    have ht : Tendsto (fun d => ray s (x-δ*d) u) (𝓝 (0:ℝ)) (𝓝 (ray s x u)) := by
      have h : ContinuousAt (fun d => ray s (x-δ*d) u) 0 := by unfold ray coordinate; fun_prop
      simpa using h.tendsto
    exact (ht.eventually (mem_interior_iff_mem_nhds.mp hu)).filter_mono nhdsWithin_le_nhds
  have h : z-y ≤ (0:ℂ).re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hL)
    filter_upwards [hs,hi y hy,hi z hz] with d hd hy' hz'
    obtain ⟨a,b,hab,ha,hb,he⟩ := hd.pair
    have hy₁ := (ray_mem_iff_of_frontier hc hk ha hb hab).mp hy'
    have hz₁ := (ray_mem_iff_of_frontier hc hk ha hb hab).mp hz'
    rw [Function.comp_apply,← he,Complex.ofReal_re]
    exact sub_le_sub hz₁.2 hy₁.1
  exact (sub_pos.mpr hlt).not_ge h

/-- The level is attained once. All negative inward depths are empty. -/
structure EndLine (K : Set ℂ) (s x δ : ℝ) : Prop where
  point : ∃! y, ray s x y ∈ K
  exterior : ∀ d < 0, ∀ y, ray s (x-δ*d) y ∉ K

theorem endLine_of_collapse {L : ℝ → ℂ} (hc : IsClosed K) (hk : StrictConvex ℝ K)
    (hδ : δ ≠ 0) (hy : ray s x y ∈ K)
    (hs : ∀ᶠ d in 𝓝[>] (0:ℝ), FrontierChord K s (x-δ*d) (L d))
    (hL : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 0)) :
    EndLine K s x δ := by
  have hn := no_interior_of_collapse hc hk hs hL
  constructor
  · refine ⟨y, hy, ?_⟩
    intro z hz
    by_contra he
    have hne : ray s x z ≠ ray s x y := by
      intro h
      have h' : planeChart s (x,z) = planeChart s (x,y) := by
        rw [planeChart_apply,planeChart_apply]
        exact h
      exact he (congrArg Prod.snd ((planeChart s).injective h'))
    have half : (0:ℝ) < 1/2 := by norm_num
    have heq : (1:ℝ)/2 + 1/2 = 1 := by norm_num
    have hi := hk hz hy hne half half heq
    rw [ray_mix _ _ _ _ _ heq,show (1:ℝ)/2*x + 1/2*x = x by ring] at hi
    exact hn _ hi
  · intro d hd z hz
    obtain ⟨u,hu,hu'⟩ := (hs.and eventually_mem_nhdsWithin).exists
    obtain ⟨v,_,_,hv,_,_⟩ := hu.pair
    have hpos : 0 < u := hu'
    have hne : ray s (x-δ*d) z ≠ ray s (x-δ*u) v := by
      intro he
      have h := congrArg (lineProjection s) he
      rw [lineProjection_ray,lineProjection_ray] at h
      exact (hd.trans hpos).ne (mul_left_cancel₀ hδ (sub_right_injective h))
    have hden : 0 < u-d := by linarith
    have ha := div_pos hpos hden
    have hb := div_pos (neg_pos.mpr hd) hden
    have he : u/(u-d) + -d/(u-d) = 1 := by field_simp; ring
    have hx : u/(u-d) * (x-δ*d) + -d/(u-d) * (x-δ*u) = x := by field_simp; ring
    have hi := hk hz (hc.frontier_subset hv) hne ha hb he
    rw [ray_mix _ _ _ _ _ he,hx] at hi
    exact hn _ hi

theorem EndLine.zero (h : EndLine K s x δ) : chordSlice K s x = 0 := by
  obtain ⟨u,_,hu⟩ := h.point
  apply integral_eq_zero_of_ae
  filter_upwards [volume.ae_ne u] with v hv
  exact Set.indicator_of_notMem (fun hm => hv (hu v hm)) _

theorem EndLine.outside (h : EndLine K s x δ) {d : ℝ} (hd : d < 0) :
    chordSlice K s (x-δ*d) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with v
  exact Set.indicator_of_notMem (h.exterior d hd v) _

theorem EndLine.projection {a b : ℝ} (h₁ : EndLine K s a (-1)) (h₂ : EndLine K s b 1)
    (hk : Convex ℝ K) : lineProjection s '' K = Icc a b := by
  ext u
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨⟨q,p⟩,rfl⟩ := (planeChart s).surjective z
    rw [planeChart_apply] at hz ⊢
    rw [lineProjection_ray]
    constructor
    · by_contra! h
      apply h₁.exterior (q-a) (sub_neg.mpr h) p
      rwa [show a - (-1)*(q-a) = q by ring]
    · by_contra! h
      apply h₂.exterior (b-q) (sub_neg.mpr h) p
      rwa [show b - 1*(b-q) = q by ring]
  · intro hu
    obtain ⟨y,hy,_⟩ := h₁.point
    obtain ⟨z,hz,_⟩ := h₂.point
    obtain ⟨r,t,hr,ht,he,rfl⟩ := Icc_subset_segment hu
    refine ⟨_,hk hy hz hr ht he,?_⟩
    rw [ray_mix _ _ _ _ _ he,lineProjection_ray,smul_eq_mul,smul_eq_mul]

/-- Local factorization for the project's actual indicator chord.
The depth can also be zero or negative. -/
structure PhysicalEndpoint (K : Set ℂ) (δ : ℝ) (X W : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (t : ℝ) : Prop where
  support : ∀ᶠ s : ℝ in 𝓝 t, EndLine K s (X s).re δ
  chord : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0),
    chordSlice K p.1 ((X p.1).re - δ*p.2) =
      2 * ((√(p.2*((W p.1).re-p.2)) : ℝ) : ℂ) * G p.1 p.2
  positive : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), 0 < p.2 →
    (G p.1 p.2).im = 0 ∧ 0 < (G p.1 p.2).re

variable {P : PlaneArc} {σ : ℂ} {t r κ w : ℝ}
variable {c W : ℂ → ℂ} {U G : ℂ → ℂ → ℂ}

theorem RealChord.physical (h : RealChord P σ c W U G t κ w)
    (hc : StationaryBranch P.normal c t r)
    (hG : LocalChord (inwardDepth P.normal σ c) (translated P.transverse c) U G W t κ w)
    (hr : P.RealTrace r) (hb : ∀ᶠ u : ℝ in 𝓝 r, P.point u ∈ frontier K)
    (hB : ReflectsPair (branchParam c U) t 0) (hW : ReflectsAt W t)
    (hclosed : IsClosed K) (hk : StrictConvex ℝ K) (hσ : σ.re ≠ 0) :
    PhysicalEndpoint K σ.re (supportValue P.normal c) W G t := by
  have hf := h.frontierChord hc hG hr hb hB hW
  have ht : Tendsto (fun s => (s,(0:ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have h0 := ht.eventually h.points
  have htrace := ht.eventually ((realBranch_tendsto hc hG.inverse).eventually hb)
  have hw : ∀ᶠ s : ℝ in 𝓝 t, 0 < (W s).re := h0.mono (fun _ hs => (hs le_rfl).2.1)
  have hg : ∀ᶠ s : ℝ in 𝓝 t, ContinuousAt (fun d : ℝ => G s d) 0 := by
    have h' : Tendsto (fun s : ℝ => ((s:ℂ),(0:ℂ))) (𝓝 t) (𝓝 ((t:ℂ),0)) :=
      Complex.continuous_ofReal.continuousAt.prodMk_nhds continuousAt_const
    filter_upwards [h'.eventually hG.joint.eventually_analyticAt] with s hs
    have h'' : AnalyticAt ℂ (G s) ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact hs.curry_right
    exact h''.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have he : ∀ᶠ s : ℝ in 𝓝 t, EndLine K s (supportValue P.normal c s).re σ.re := by
    have hf' := hf
    rw [nhds_prod_eq] at hf'
    filter_upwards [h0,htrace,hg,hf'.curry] with s hs hq ha hf₁
    have H : ray s (supportValue P.normal c s).re
        (P.transverseR s (realBranch c U s 0)) ∈ K := by
      have he := (hs le_rfl).2.2.1
      simp only [Real.sqrt_zero,mul_zero,sub_zero] at he
      rw [← he,PlaneArc.ray_normal_transverse]
      exact hclosed.frontier_subset hq
    let L (d : ℝ) := 2 * ((√(d*((W s).re-d)) : ℝ) : ℂ) * G s d
    apply endLine_of_collapse (L := L) hclosed hk hσ H
    · filter_upwards [hf₁.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with d hd hp
      exact hd hp
    · have hL : ContinuousAt L 0 := by
        have hC : Continuous (fun d : ℝ => ((√(d*((W s).re-d)):ℝ):ℂ)) :=
          Complex.continuous_ofReal.comp (by fun_prop)
        exact (continuousAt_const.mul hC.continuousAt).mul ha
      simpa [L] using hL.continuousWithinAt (s := Ioi 0) |>.tendsto
  refine ⟨he,?_,?_⟩
  · filter_upwards [hf,continuousAt_fst.eventually he,continuousAt_fst.eventually hw] with p hp hs hi
    rcases lt_trichotomy p.2 0 with hd | hd | hd
    · rw [hs.outside hd,Real.sqrt_eq_zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hd.le (sub_nonneg.mpr (hd.trans hi).le))]
      simp
    · rw [hd]
      simp [hs.zero]
    · exact (hp hd).integral hclosed hk
  · filter_upwards [hf,h.points] with p hp hq
    intro hd
    obtain ⟨hg,hw',_,_,_⟩ := hq hd.le
    obtain ⟨a,b,_,_,_,hh⟩ := (hp hd).pair
    have hne : 0 < √(p.2*((W p.1).re-p.2)) := Real.sqrt_pos.mpr (mul_pos hd (sub_pos.mpr hw'))
    have hi := congrArg Complex.im hh
    simp [Complex.mul_im,Complex.mul_re] at hi
    exact ⟨by grind,hg⟩

#print axioms endLine_of_collapse
#print axioms EndLine.zero
#print axioms EndLine.projection
#print axioms RealChord.physical
end Wigner.Oval
