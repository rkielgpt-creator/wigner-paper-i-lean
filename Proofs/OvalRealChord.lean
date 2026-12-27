module
public import OvalRealGerm

@[expose] public section

/-! Real boundary points at small nonnegative depth. Both points are
evaluated on the original real plane arc. The normal projections coincide,
and the transverse separation has a positive real analytic factor. -/

noncomputable section
namespace Wigner.Oval
open Real Filter Topology
open scoped ComplexConjugate

def PlaneArc.normalR (P : PlaneArc) (s u : ℝ) :=
  cos s * (P.x u).re + sin s * (P.y u).re

def PlaneArc.transverseR (P : PlaneArc) (s u : ℝ) :=
  cos s * (P.y u).re - sin s * (P.x u).re

theorem PlaneArc.normalR_eq (P : PlaneArc) (s u : ℝ) :
    P.normalR s u = (P.normal s u).re := by
  simp [normalR,normal,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem PlaneArc.transverseR_eq (P : PlaneArc) (s u : ℝ) :
    P.transverseR s u = (P.transverse s u).re := by
  simp [transverseR,transverse,← Complex.ofReal_cos,← Complex.ofReal_sin]

def realBranch (c : ℂ → ℂ) (U : ℂ → ℂ → ℂ) (s v : ℝ) :=
  (branchParam c U s v).re

def realFactor (G : ℂ → ℂ → ℂ) (s d : ℝ) := (G s d).re

variable {P Q : PlaneArc} {σ : ℂ} {t r κ b w : ℝ}
variable {c W : ℂ → ℂ} {U G : ℂ → ℂ → ℂ}

theorem realFactor_joint (hg : AnalyticAt ℂ (Function.uncurry G) (t,0)) :
    AnalyticAt ℝ (Function.uncurry (realFactor G)) (t,0) := by
  have h : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,0) :=
    ((Complex.ofRealCLM.analyticAt _).fun_comp analyticAt_fst).prod
      ((Complex.ofRealCLM.analyticAt _).fun_comp analyticAt_snd)
  have h' : AnalyticAt ℂ (Function.uncurry G) ((t:ℂ),((0:ℝ):ℂ)) := by
    rw [Complex.ofReal_zero]; exact hg
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => G p.1 p.2) (t,0) :=
    (h'.restrictScalars (𝕜 := ℝ)).fun_comp (f := fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) h
  exact (Complex.reCLM.analyticAt _).fun_comp hc

/-- Real endpoint identity in the original Cartesian coordinates. The
two local boundary parameters are not assumed to exhaust a convex slice. -/
structure RealChord (P : PlaneArc) (σ : ℂ) (c W : ℂ → ℂ) (U G : ℂ → ℂ → ℂ)
    (t κ w : ℝ) : Prop where
  joint : AnalyticAt ℝ (Function.uncurry (realFactor G)) (t,0)
  endpoint : realFactor G t 0 = √(2/(κ*w))
  points : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), 0 ≤ p.2 →
    let plus := realBranch c U p.1 (√p.2)
    let minus := realBranch c U p.1 (-√p.2)
    let level := (supportValue P.normal c p.1).re - σ.re*p.2
    0 < realFactor G p.1 p.2 ∧ p.2 < (W p.1).re ∧
    P.normalR p.1 plus = level ∧ P.normalR p.1 minus = level ∧
    P.transverseR p.1 plus - P.transverseR p.1 minus =
      2 * √(p.2*((W p.1).re-p.2)) * realFactor G p.1 p.2

private theorem realBranch_eq {s v : ℝ}
    (h : branchParam c U (conj (s:ℂ)) (conj (v:ℂ)) = conj (branchParam c U s v)) :
    (realBranch c U s v : ℂ) = branchParam c U s v := by
  rw [Complex.conj_ofReal,Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_re.mp h.symm

private theorem normal_branch {s v : ℝ}
    (hr : (realBranch c U s v : ℂ) = branchParam c U s v)
    (hp : P.normal s (branchParam c U s v) = supportValue P.normal c s - σ*(v:ℂ)^2) :
    P.normalR s (realBranch c U s v) = (supportValue P.normal c s).re - σ.re*v^2 := by
  rw [PlaneArc.normalR_eq,hr,hp,← Complex.ofReal_pow]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem PlaneArc.Contact.realChord (hj : P.Contact σ t r κ b) (hr : P.RealTrace r)
    (hs : conj σ = σ) (hs2 : σ^2 = 1) (hc : StationaryBranch P.normal c t r)
    (hW : AnalyticAt ℂ W t) (hWr : ReflectsAt W t) (hw : 0 < w) (hW0 : W t = w)
    (h : LocalChord (inwardDepth P.normal σ c) (translated P.transverse c) U G W t κ w) :
    RealChord P σ c W U G t κ w := by
  have hE : realFactor G t 0 = √(2/(κ*w)) := by
    rw [realFactor,Complex.ofReal_zero,h.endpoint,Complex.ofReal_re]
  have hA : AnalyticAt ℝ (Function.uncurry (realFactor G)) (t,0) := realFactor_joint h.joint
  refine ⟨hA,hE,?_⟩
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), 0 < realFactor G p.1 p.2 := by
    have hk := hj.curvature
    exact continuousAt_const.eventually_lt hA.continuousAt (by
      change 0 < realFactor G t 0; rw [hE]; positivity)
  have hwpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), p.2 < (W p.1).re := by
    have hd : ContinuousAt (fun p : ℝ × ℝ => (W p.1).re) (t,0) :=
      Complex.continuous_re.continuousAt.comp
        (hW.continuousAt.comp (f := fun p : ℝ × ℝ => (p.1:ℂ)) (by fun_prop))
    exact continuousAt_snd.eventually_lt hd (by simpa [hW0])
  have hm : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),((√p.2:ℝ):ℂ))) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have h' : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),((√p.2:ℝ):ℂ))) (t,0) := by fun_prop
    simpa using h'.tendsto
  have hn : Tendsto (fun p : ℝ × ℝ => ((p.1:ℂ),((-√p.2:ℝ):ℂ))) (𝓝 (t,0)) (𝓝 (t,0)) := by
    have h' : ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),((-√p.2:ℝ):ℂ))) (t,0) := by fun_prop
    simpa using h'.tendsto
  have hB := hj.projectionJet.branch_reflects hc h.inverse (Complex.conj_ofReal t)
    (Complex.conj_ofReal r) hs (hj.normal_reflects hr)
  have hwR : ∀ᶠ s : ℝ in 𝓝 t, ((W s).re : ℂ) = W s := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hWr] with s he
    rw [Complex.conj_ofReal] at he
    exact Complex.conj_eq_iff_re.mp he.symm
  filter_upwards [hpos,hwpos,hm.eventually hB,hn.eventually hB,hm.eventually (h.projection hs2),
    hn.eventually (h.projection hs2),hm.eventually h.chord,continuousAt_fst.eventually hwR]
    with p hp hw' hr₁ hr₂ h₁ h₂ he hreal
  intro hd
  have hrp := realBranch_eq (s := p.1) (v := √p.2) hr₁
  have hrm := realBranch_eq (s := p.1) (v := -√p.2) hr₂
  refine ⟨hp,hw',?_,?_,?_⟩
  · simpa only [Real.sq_sqrt hd] using normal_branch hrp h₁
  · simpa only [neg_sq,Real.sq_sqrt hd] using normal_branch hrm h₂
  · change P.transverse p.1 (branchParam c U p.1 (√p.2)) -
        P.transverse p.1 (branchParam c U p.1 (-((√p.2:ℝ):ℂ))) =
        2 * ((√p.2:ℝ):ℂ) * localRoot (W p.1 - ((√p.2:ℝ):ℂ)^2) *
          G p.1 (((√p.2:ℝ):ℂ)^2) at he
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd,← hreal,← Complex.ofReal_sub,
      localRoot_real (sub_nonneg.mpr hw'.le)] at he
    rw [transverseR_eq,transverseR_eq,hrp,hrm,Complex.ofReal_neg,← Complex.sub_re,he,
      Real.sqrt_mul hd, realFactor]
    simp [Complex.mul_re, mul_assoc]

theorem RealChord.ordered (h : RealChord P σ c W U G t κ w) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t,0), 0 < p.2 →
      P.transverseR p.1 (realBranch c U p.1 (-√p.2)) <
      P.transverseR p.1 (realBranch c U p.1 (√p.2)) := by
  filter_upwards [h.points] with p hp
  intro hd
  obtain ⟨hG,hW,_,_,he⟩ := hp hd.le
  apply sub_pos.mp
  rw [he]
  have : 0 < (W p.1).re - p.2 := sub_pos.mpr hW
  positivity

/-- Both endpoints, with the same moving projection width and real
analytic factors for the two pairs of real boundary points. -/
theorem exists_realBoundaryPair {q l d : ℝ}
    (hP : P.Contact 1 t r κ b) (hQ : Q.Contact (-1) t q l d)
    (hR : P.RealTrace r) (hS : Q.RealTrace q)
    (hw : 0 < w) (hgap : P.normal t r - Q.normal t q = w) :
    ∃ c e U G V H,
      StationaryBranch P.normal c t r ∧ StationaryBranch Q.normal e t q ∧
      AnalyticAt ℂ (projectedWidth P Q c e) t ∧ projectedWidth P Q c e t = w ∧
      LocalChord (inwardDepth P.normal 1 c) (translated P.transverse c)
        U G (projectedWidth P Q c e) t κ w ∧
      LocalChord (inwardDepth Q.normal (-1) e) (translated Q.transverse e)
        V H (projectedWidth P Q c e) t l w ∧
      RealChord P 1 c (projectedWidth P Q c e) U G t κ w ∧
      RealChord Q (-1) e (projectedWidth P Q c e) V H t l w := by
  obtain ⟨c,e,U,G,V,H,hc,he,hW,h0,hG,hH⟩ := exists_boundaryPair hP hQ hw hgap
  have hW' : ReflectsAt (projectedWidth P Q c e) t := by
    have hp := hc.value_reflects (Complex.conj_ofReal t) (Complex.conj_ofReal r)
      (hP.normal_reflects hR)
    have hq := he.value_reflects (Complex.conj_ofReal t) (Complex.conj_ofReal q)
      (hQ.normal_reflects hS)
    filter_upwards [hp,hq] with s hs hs'
    rw [projectedWidth,projectedWidth,hs,hs',map_sub]
  exact ⟨c,e,U,G,V,H,hc,he,hW,h0,hG,hH,
    hP.realChord hR (by simp) (by simp) hc hW hW' hw h0 hG,
    hQ.realChord hS (by simp) (by simp) he hW hW' hw h0 hH⟩

#print axioms PlaneArc.Contact.realChord
#print axioms RealChord.ordered
#print axioms exists_realBoundaryPair
end Wigner.Oval
