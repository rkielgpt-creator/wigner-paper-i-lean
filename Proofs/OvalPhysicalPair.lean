module
public import OvalPhysicalEndpoint

@[expose] public section

/-! Endpoint germs in the original projection coordinate. Both endpoints
come from the same closed strictly convex body. No projection formula,
moving support selection, moving width or inverse chart is assumed. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock
open scoped ComplexConjugate

/-- Local complex chart in the line coordinate, centred on one endpoint X. -/
structure EndpointGerm (K : Set ℂ) (A B X : ℂ → ℂ) (g : ℂ → ℂ → ℂ)
    (t κ w : ℝ) : Prop where
  joint : AnalyticAt ℂ (Function.uncurry g) (t,X t)
  coefficient : g t (X t) = ((√(2/(κ*w)) : ℝ) : ℂ)
  chord : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,(X t).re),
    chordSlice K p.1 p.2 =
      2 * ((√((p.2-(A p.1).re)*((B p.1).re-p.2)) : ℝ) : ℂ) * g p.1 p.2
  positive : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,(X t).re), p.2 ∈ Ioo (A p.1).re (B p.1).re →
    (g p.1 p.2).im = 0 ∧ 0 < (g p.1 p.2).re

variable {K : Set ℂ} {A B X : ℂ → ℂ} {G g : ℂ → ℂ → ℂ}
variable {t κ w δ : ℝ}

theorem EndpointGerm.indicator (h : EndpointGerm K A B X g t κ w)
    (ho : ∀ᶠ s : ℝ in 𝓝 t, (A s).re < (B s).re) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t,(X t).re),
      chordSlice K p.1 p.2 = (Ioc (A p.1).re (B p.1).re).indicator (fun u : ℝ =>
        2 * ((√((u-(A p.1).re)*((B p.1).re-u)) : ℝ) : ℂ) * g p.1 u) p.2 := by
  filter_upwards [h.chord,continuousAt_fst.eventually ho] with p hp hq
  rw [hp]
  by_cases hm : p.2 ∈ Ioc (A p.1).re (B p.1).re
  · rw [Set.indicator_of_mem hm]
  rw [Set.indicator_of_notMem hm]
  have hn : (p.2-(A p.1).re)*((B p.1).re-p.2) ≤ 0 := by
    rcases le_or_gt p.2 (A p.1).re with hx | hx
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr (hx.trans hq.le))
    · have hy : (B p.1).re < p.2 := lt_of_not_ge (fun hy => hm ⟨hx,hy⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (sub_nonpos.mpr hy.le)
  simp [Real.sqrt_eq_zero_of_nonpos hn]

def lineFactor (X : ℂ → ℂ) (δ : ℝ) (G : ℂ → ℂ → ℂ) (s x : ℂ) :=
  G s (δ * (X s - x))

theorem PhysicalEndpoint.germ (h : PhysicalEndpoint K δ X (fun s => B s - A s) G t)
    (hx : AnalyticAt ℂ X t) (hr : ReflectsAt X t)
    (hg : AnalyticAt ℂ (Function.uncurry G) (t,0))
    (he : G t 0 = ((√(2/(κ*w)) : ℝ) : ℂ))
    (hδ2 : δ^2 = 1)
    (hd : ∀ s x : ℝ, δ * ((X s).re-x) = (B s).re-x ∨ δ * ((X s).re-x) = x-(A s).re) :
    EndpointGerm K A B X (lineFactor X δ G) t κ w := by
  have hz : AnalyticAt ℂ (Function.uncurry G) ((t:ℂ),(δ:ℂ)*(X t-X t)) := by
    simpa only [sub_self,mul_zero] using hg
  refine ⟨?_,?_,?_,?_⟩
  · have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => X q.1) ((t:ℂ),X t) :=
      hx.fun_comp (f := Prod.fst) (x := ((t:ℂ),X t)) analyticAt_fst
    exact hz.fun_comp (f := fun q : ℂ × ℂ => (q.1,(δ:ℂ)*(X q.1-q.2)))
      (analyticAt_fst.prod (analyticAt_const.fun_mul (ha.fun_sub analyticAt_snd)))
  · rw [lineFactor,sub_self,mul_zero,he]
  all_goals
    let d (p : ℝ × ℝ) := δ*((X p.1).re-p.2)
    have ht : Tendsto (fun p : ℝ × ℝ => (p.1,d p)) (𝓝 (t,(X t).re)) (𝓝 (t,0)) := by
      have hc : ContinuousAt (fun p : ℝ × ℝ => (X p.1).re) (t,(X t).re) :=
        (hx.re_ofReal.continuousAt.comp (f := Prod.fst) (x := (t,(X t).re)) continuousAt_fst)
      have hc' : ContinuousAt (fun p : ℝ × ℝ => (p.1,d p)) (t,(X t).re) :=
        continuousAt_fst.prodMk (continuousAt_const.mul (hc.sub continuousAt_snd))
      simpa only [d,sub_self,mul_zero] using hc'.tendsto
    have hreal : ∀ᶠ s : ℝ in 𝓝 t, ((X s).re : ℂ) = X s := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually hr] with s hs
      rw [Complex.conj_ofReal] at hs
      exact Complex.conj_eq_iff_re.mp hs.symm
  · filter_upwards [ht.eventually h.chord,continuousAt_fst.eventually hreal] with p hp hs
    change chordSlice K p.1 ((X p.1).re-δ*d p) =
      2 * ((√(d p * ((B p.1 - A p.1).re-d p)) : ℝ) : ℂ) * G p.1 (d p) at hp
    have he' : (X p.1).re - δ*d p = p.2 := by
      unfold d
      rw [← mul_assoc,← sq,hδ2,one_mul,sub_sub_cancel]
    rw [lineFactor,← hs,← Complex.ofReal_sub,← Complex.ofReal_mul]
    change chordSlice K p.1 p.2 = _ * G p.1 (d p)
    rw [Complex.sub_re] at hp
    have hq : d p * ((B p.1).re-(A p.1).re-d p) =
        (p.2-(A p.1).re)*((B p.1).re-p.2) := by
      unfold d
      rcases hd p.1 p.2 with hδ | hδ <;> rw [hδ] <;> ring
    rwa [he',hq] at hp
  · filter_upwards [ht.eventually h.positive,continuousAt_fst.eventually hreal] with p hp hs
    intro hm
    have hpos : 0 < d p := by
      unfold d
      rcases hd p.1 p.2 with hδ | hδ
      · rw [hδ]; exact sub_pos.mpr hm.2
      · rw [hδ]; exact sub_pos.mpr hm.1
    rw [lineFactor,← hs,← Complex.ofReal_sub,← Complex.ofReal_mul]
    exact hp hpos

/-- Joint endpoint germs in the physical line coordinate. The gap and
two signed curvature determinants are data at a single angle. The
frontier condition is required only along the two local arc traces. -/
theorem exists_physicalEndpointGerms {P Q : PlaneArc} {r q k l b d : ℝ}
    (hclosed : IsClosed K) (hk : StrictConvex ℝ K)
    (hP : P.Contact 1 t r k b) (hQ : Q.Contact (-1) t q l d)
    (hR : P.RealTrace r) (hS : Q.RealTrace q)
    (hF : ∀ᶠ u : ℝ in 𝓝 r, P.point u ∈ frontier K)
    (hJ : ∀ᶠ u : ℝ in 𝓝 q, Q.point u ∈ frontier K)
    (hw : 0 < w) (hgap : P.normal t r - Q.normal t q = w) :
    ∃ (A B : ℂ → ℂ) (g h : ℂ → ℂ → ℂ), AnalyticAt ℂ A t ∧ AnalyticAt ℂ B t ∧
      A t = Q.normal t q ∧ B t = P.normal t r ∧ B t - A t = w ∧
      (∀ᶠ s : ℝ in 𝓝 t, (A s).im = 0 ∧ (B s).im = 0 ∧ (A s).re < (B s).re ∧
        lineProjection s '' K = Icc (A s).re (B s).re) ∧
      EndpointGerm K A B A g t l w ∧ EndpointGerm K A B B h t k w := by
  obtain ⟨c,e,U,G,V,H,hc,he,_,h0,hG,hH,hG',hH'⟩ :=
    exists_realBoundaryPair hP hQ hR hS hw hgap
  have hp := hP.normal_reflects hR
  have hq := hQ.normal_reflects hS
  have ht := Complex.conj_ofReal t
  have hr := Complex.conj_ofReal r
  have hu := Complex.conj_ofReal q
  have hB := hc.value_reflects ht hr hp
  have hA := he.value_reflects ht hu hq
  have hW : ReflectsAt (projectedWidth P Q c e) t := by
    filter_upwards [hB,hA] with s hs hs'
    rw [projectedWidth,projectedWidth,hs,hs',map_sub]
  have hUC := hP.projectionJet.branch_reflects hc hG.inverse ht hr (by simp) hp
  have hVC := hQ.projectionJet.branch_reflects he hH.inverse ht hu (by simp) hq
  let B := supportValue P.normal c
  let A := supportValue Q.normal e
  have htop : PhysicalEndpoint K 1 B (fun s => B s - A s) G t := by
    simpa only [Complex.one_re] using!
      hG'.physical hc hG hR hF hUC hW hclosed hk (by simp)
  have hlow : PhysicalEndpoint K (-1) A (fun s => B s - A s) H t := by
    simpa only [Complex.neg_re,Complex.one_re] using!
      hH'.physical he hH hS hJ hVC hW hclosed hk (by simp)
  refine ⟨A,B,lineFactor A (-1) H,lineFactor B 1 G,he.value,hc.value,
    congrArg (Q.normal t) he.base,congrArg (P.normal t) hc.base,h0,?_,?_,?_⟩
  · have hpos : ∀ᶠ s : ℝ in 𝓝 t, (A s).re < (B s).re := by
      apply he.value.re_ofReal.continuousAt.eventually_lt hc.value.re_ofReal.continuousAt
      have hh : (B t).re - (A t).re = w := by
        rw [← Complex.sub_re, show B t - A t = w from h0,Complex.ofReal_re]
      exact sub_pos.mp (hh.symm ▸ hw)
    filter_upwards [hpos,htop.support,hlow.support,
      Complex.continuous_ofReal.continuousAt.eventually hA,
      Complex.continuous_ofReal.continuousAt.eventually hB] with s hs ht' hl' ha hb
    rw [Complex.conj_ofReal] at ha hb
    exact ⟨Complex.conj_eq_iff_im.mp ha.symm,Complex.conj_eq_iff_im.mp hb.symm,
      hs,hl'.projection ht' hk.convex⟩
  · exact hlow.germ he.value hA hH.joint hH.endpoint (by norm_num)
      (fun _ _ => Or.inr (by ring))
  · exact htop.germ hc.value hB hG.joint hG.endpoint (by norm_num)
      (fun _ _ => Or.inl (one_mul _))

#print axioms EndpointGerm.indicator
#print axioms PhysicalEndpoint.germ
#print axioms exists_physicalEndpointGerms
end Wigner.Oval
