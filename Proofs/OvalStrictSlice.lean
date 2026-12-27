module
public import OvalRealChord
public import RadonFilter
public import Mathlib.Analysis.Convex.Strict

@[expose] public section

/-! Strict convexity identifies the full section from two distinct
frontier points. The resulting integral is the project's physical
indicator chord, evaluated at the angle and projection level. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock

variable {K : Set ℂ} {s x a b u : ℝ}

private theorem ray_affine (s x y z : ℝ) {a b : ℝ} (h : a+b=1) :
    a • ray s x y + b • ray s x z = ray s x (a • y + b • z) := by
  have hb : b = 1-a := by linarith
  rw [hb]
  simp only [ray,coordinate,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

private theorem ray_ne (s x : ℝ) (h : a < b) : ray s x a ≠ ray s x b := by
  intro he
  have he' : planeChart s (x,a) = planeChart s (x,b) := by
    rw [planeChart_apply,planeChart_apply]
    exact he
  exact h.ne (congrArg Prod.snd ((planeChart s).injective he'))

private theorem no_frontier_between (hk : StrictConvex ℝ K)
    (ha : ray s x a ∈ K) (hb : ray s x b ∈ K) (hu : u ∈ Ioo a b) :
    ray s x u ∉ frontier K := by
  intro hf
  apply hf.2
  apply hk.openSegment_subset ha hb (ray_ne s x (hu.1.trans hu.2))
  obtain ⟨r,t,hr,ht,he,rfl⟩ := Ioo_subset_openSegment hu
  exact ⟨r,t,hr,ht,he,ray_affine s x a b he⟩

theorem ray_mem_iff_of_frontier (hc : IsClosed K) (hk : StrictConvex ℝ K)
    (ha : ray s x a ∈ frontier K) (hb : ray s x b ∈ frontier K) (hab : a < b) :
    ray s x u ∈ K ↔ u ∈ Icc a b := by
  have ha' := hc.frontier_subset ha
  have hb' := hc.frontier_subset hb
  constructor
  · intro hu
    exact ⟨le_of_not_gt (fun h => no_frontier_between hk hu hb' ⟨h,hab⟩ ha),
      le_of_not_gt (fun h => no_frontier_between hk ha' hu ⟨hab,h⟩ hb)⟩
  · intro hu
    obtain ⟨r,t,hr,ht,he,rfl⟩ := Icc_subset_segment hu
    rw [← ray_affine s x a b he]
    exact hk.convex ha' hb' hr ht he

theorem chordSlice_of_frontier (hc : IsClosed K) (hk : StrictConvex ℝ K)
    (ha : ray s x a ∈ frontier K) (hb : ray s x b ∈ frontier K) (hab : a < b) :
    chordSlice K s x = ((b-a : ℝ) : ℂ) := by
  have he : (fun u => K.indicator (fun _ => (1:ℂ)) (ray s x u)) =
      (Icc a b).indicator (fun _ => (1:ℂ)) := by
    funext u
    simp only [Set.indicator,ray_mem_iff_of_frontier hc hk ha hb hab]
  unfold chordSlice radonSlice
  rw [he,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab.le),Complex.real_smul,mul_one]

/-- The original real boundary arc as a planar point. -/
def PlaneArc.point (P : PlaneArc) (u : ℝ) :=
  coordinate (P.x u).re (P.y u).re

theorem PlaneArc.ray_normal_transverse (P : PlaneArc) (s r : ℝ) :
    ray s (P.normalR s r) (P.transverseR s r) = P.point r := by
  apply Complex.ext
  · simp only [ray, point, coordinate, normalR, transverseR, Complex.mul_re, Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      circleMap_zero_re,circleMap_zero_im]
    linear_combination (P.x r).re * Real.cos_sq_add_sin_sq s
  · simp only [ray, point, coordinate, normalR, transverseR, Complex.mul_re, Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      circleMap_zero_re,circleMap_zero_im]
    linear_combination (P.y r).re * Real.cos_sq_add_sin_sq s

variable {P : PlaneArc} {σ : ℂ} {t r κ w : ℝ}
variable {c W : ℂ → ℂ} {U G : ℂ → ℂ → ℂ}

theorem realBranch_tendsto (hc : StationaryBranch P.normal c t r)
    (hu : DepthInverse (inwardDepth P.normal σ c) U t) :
    Tendsto (fun p : ℝ × ℝ => realBranch c U p.1 p.2) (𝓝 (t,0)) (𝓝 r) := by
  have ht : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (𝓝 (t,0)) (𝓝 ((t:ℂ),0)) := by
    have h : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,0) := by fun_prop
    simpa using h.tendsto
  have ha : ContinuousAt (fun p : ℂ × ℂ => (c p.1 + U p.1 p.2).re) ((t:ℂ),0) :=
    Complex.continuous_re.continuousAt.comp
      ((hc.joint.continuousAt.comp (f := fun p : ℂ × ℂ => p.1) (x := ((t:ℂ),0)) continuousAt_fst).add hu.joint.continuousAt)
  simpa only [hc.base,hu.zero,add_zero,Complex.ofReal_re] using! (ha.tendsto.comp ht)

open scoped ComplexConjugate

private theorem PlaneArc.transverse_of_real {u : ℝ}
    (hx : (P.x u).im = 0) (hy : (P.y u).im = 0) :
    (P.transverseR s u : ℂ) = P.transverse s u := by
  rw [PlaneArc.transverseR,PlaneArc.transverse]
  have he := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hx)
  have hf := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hy)
  push_cast
  rw [he,hf]

/-- Positive-depth data in the original line chart. -/
structure FrontierChord (K : Set ℂ) (s x : ℝ) (v : ℂ) : Prop where
  pair : ∃ a b, a < b ∧ ray s x a ∈ frontier K ∧ ray s x b ∈ frontier K ∧
    ((b-a:ℝ):ℂ) = v

theorem FrontierChord.integral {v : ℂ} (h : FrontierChord K s x v)
    (hc : IsClosed K) (hk : StrictConvex ℝ K) : chordSlice K s x = v := by
  obtain ⟨_,_,hab,ha,hb,he⟩ := h.pair
  exact (chordSlice_of_frontier hc hk ha hb hab).trans he

private theorem trace_at_branch
    (hc : StationaryBranch P.normal c t r)
    (hu : DepthInverse (inwardDepth P.normal σ c) U t)
    (hr : P.RealTrace r) (hb : ∀ᶠ u : ℝ in 𝓝 r, P.point u ∈ frontier K)
    (hB : ReflectsPair (branchParam c U) t 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t,0),
      P.point (realBranch c U q.1 q.2) ∈ frontier K ∧
      (P.transverseR q.1 (realBranch c U q.1 q.2) : ℂ) =
        P.transverse q.1 (branchParam c U q.1 q.2) := by
  have ht : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (𝓝 (t,0)) (𝓝 ((t:ℂ),0)) := by
    have h : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,0) := by fun_prop
    simpa using h.tendsto
  have hu' := realBranch_tendsto hc hu
  filter_upwards [hu'.eventually hr,hu'.eventually hb,ht.eventually hB] with p hp hq he
  change branchParam c U (conj (p.1:ℂ)) (conj (p.2:ℂ)) = conj (branchParam c U p.1 p.2) at he
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at he
  have h' : (realBranch c U p.1 p.2 : ℂ) = branchParam c U p.1 p.2 :=
    Complex.conj_eq_iff_re.mp he.symm
  exact ⟨hq,(PlaneArc.transverse_of_real hp.1 hp.2).trans (congrArg (P.transverse p.1) h')⟩

theorem RealChord.frontierChord
    (h : RealChord P σ c W U G t κ w)
    (hc : StationaryBranch P.normal c t r)
    (hG : LocalChord (inwardDepth P.normal σ c) (translated P.transverse c) U G W t κ w)
    (hr : P.RealTrace r) (hb : ∀ᶠ u : ℝ in 𝓝 r, P.point u ∈ frontier K)
    (hB : ReflectsPair (branchParam c U) t 0) (hW : ReflectsAt W t) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), 0 < p.2 →
      FrontierChord K p.1 ((supportValue P.normal c p.1).re - σ.re*p.2)
        (2 * ((√(p.2*((W p.1).re-p.2)) : ℝ) : ℂ) * G p.1 p.2) := by
  have ha := trace_at_branch hc hG.inverse hr hb hB
  have hm : Tendsto (fun p : ℝ × ℝ => (p.1,√p.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have h' : ContinuousAt (fun p : ℝ × ℝ => (p.1,√p.2)) (t,0) := by fun_prop
    simpa using h'.tendsto
  have hn : Tendsto (fun p : ℝ × ℝ => (p.1,-√p.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have h' : ContinuousAt (fun p : ℝ × ℝ => (p.1,-√p.2)) (t,0) := by fun_prop
    simpa using h'.tendsto
  have hT : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),((√p.2:ℝ):ℂ))) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have h' : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),((√p.2:ℝ):ℂ))) (t,0) := by fun_prop
    simpa using h'.tendsto
  have hwR : ∀ᶠ s : ℝ in 𝓝 t, ((W s).re : ℂ) = W s := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hW] with s he
    rw [Complex.conj_ofReal] at he
    exact Complex.conj_eq_iff_re.mp he.symm
  filter_upwards [h.points,h.ordered,hm.eventually ha,hn.eventually ha,
    hT.eventually hG.chord,continuousAt_fst.eventually hwR] with p hp ho hp' hn' he hw
  intro hd
  obtain ⟨_,hw',h₁,h₂,_⟩ := hp hd.le
  refine ⟨_,_,ho hd,?_,?_,?_⟩
  · rw [← h₂,PlaneArc.ray_normal_transverse]
    exact hn'.1
  · rw [← h₁,PlaneArc.ray_normal_transverse]
    exact hp'.1
  · change P.transverse p.1 (branchParam c U p.1 (√p.2)) -
        P.transverse p.1 (branchParam c U p.1 (-((√p.2:ℝ):ℂ))) =
        2 * ((√p.2:ℝ):ℂ) * localRoot (W p.1 - ((√p.2:ℝ):ℂ)^2) *
          G p.1 (((√p.2:ℝ):ℂ)^2) at he
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd.le,← hw,← Complex.ofReal_sub,
      localRoot_real (sub_nonneg.mpr hw'.le)] at he
    rw [Complex.ofReal_sub,hp'.2,hn'.2,Complex.ofReal_neg,he,Real.sqrt_mul hd.le,Complex.ofReal_mul,
      mul_assoc (2:ℂ) ((√p.2:ℝ):ℂ)]

#print axioms chordSlice_of_frontier
#print axioms FrontierChord.integral
#print axioms RealChord.frontierChord
end Wigner.Oval
