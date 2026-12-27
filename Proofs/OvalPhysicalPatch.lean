module
public import OvalPhysicalInterior
public import OvalChartGluing

@[expose] public section

/-! From physical chord germs in the line coordinate to holomorphic
patches in the fixed coordinate q. At either end the patched value is
the curvature coefficient, although the raw quotient is only used in
the open interval. -/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric Wigner.Fock

def normalizedPhysicalLevel (l u : ℝ → ℝ) (t q : ℝ) :=
  l t + (q+1)*(u t-l t)/2

def normalizedPhysicalFactor (K : Set ℂ) (l u : ℝ → ℝ) (t q : ℝ) :=
  let x := normalizedPhysicalLevel l u t q
  chordSlice K t x / (2 * ((√((x-l t)*(u t-x)) : ℝ) : ℂ))

variable {K : Set ℂ} {l u : ℝ → ℝ} {t q x : ℝ}

theorem normalizedPhysicalFactor_periodic (K : Set ℂ)
    (hl : Function.Periodic l (2*π)) (hu : Function.Periodic u (2*π)) :
    Function.Periodic (normalizedPhysicalFactor K l u) (2*π) := by
  have hc (s : ℝ) : circleMap 0 1 (s+2*π) = circleMap 0 1 s := by
    apply Complex.ext <;> simp only [circleMap_zero_re,circleMap_zero_im,
      Real.cos_add_two_pi,Real.sin_add_two_pi]
  intro s
  funext v
  simp only [normalizedPhysicalFactor,normalizedPhysicalLevel,hl s,hu s,chordSlice,
    radonSlice,ray,hc s]

theorem normalizedPhysicalLevel_lower (l u : ℝ → ℝ) (t : ℝ) :
    normalizedPhysicalLevel l u t (-1) = l t := by simp [normalizedPhysicalLevel]

theorem normalizedPhysicalLevel_upper (l u : ℝ → ℝ) (t : ℝ) :
    normalizedPhysicalLevel l u t 1 = u t := by unfold normalizedPhysicalLevel; ring

theorem normalizedPhysicalLevel_mem (ho : l t < u t) (hq : q ∈ Ioo (-1:ℝ) 1) :
    normalizedPhysicalLevel l u t q ∈ Ioo (l t) (u t) := by
  have hw := sub_pos.mpr ho
  unfold normalizedPhysicalLevel
  constructor
  · linarith [mul_pos (show 0 < q + 1 by linarith [hq.1]) hw]
  · linarith [mul_pos (sub_pos.mpr hq.2) hw]

/-- Shrink a holomorphic germ, testing agreement only on the real open
segment. The real-part projection lets the same radius work for both
the complex analyticity neighbourhood and the real agreement set. -/
theorem exists_normalizedChordPatch {C : ℝ → ℝ → ℂ} {f : ℂ × ℂ → ℂ}
    (hq : q ∈ Icc (-1:ℝ) 1) (hf : AnalyticAt ℂ f (t,q))
    (he : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,q), p.2 ∈ Ioo (-1:ℝ) 1 → f (p.1,p.2) = C p.1 p.2) :
    ∃ i : NormalizedChordPatch C, i.angle = t ∧ i.position = q ∧ i.value = f := by
  have hc : Tendsto (fun p : ℂ × ℂ => (p.1.re,p.2.re)) (𝓝 ((t:ℂ),(q:ℂ))) (𝓝 (t,q)) :=
    (show ContinuousAt (fun p : ℂ × ℂ => (p.1.re,p.2.re)) ((t:ℂ),(q:ℂ)) by fun_prop).tendsto
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and (hc.eventually he))
  rw [← ball_prod_same] at h
  have hA : AnalyticOnNhd ℂ f (ball (t:ℂ) r ×ˢ ball (q:ℂ) r) := fun _ hp => (h hp).1
  have ha : ∀ (s v : ℝ), v ∈ Ioo (-1:ℝ) 1 →
      ((s:ℂ),(v:ℂ)) ∈ ball (t:ℂ) r ×ˢ ball (q:ℂ) r → f (s,v) = C s v := by
    intro s v hv hp
    exact (h hp).2 hv
  exact ⟨⟨t,q,hq,r,r,hr,hr,f,hA,ha⟩,rfl,rfl,rfl⟩

/-- A centred chart and its prescribed value in the closed real family. -/
def PhysicalPatchValue (K : Set ℂ) (l u : ℝ → ℝ) (t q : ℝ) (v : ℂ) : Prop :=
  ∃ i : NormalizedChordPatch (normalizedPhysicalFactor K l u),
    i.angle = t ∧ i.position = q ∧ i.value (t,q) = v

theorem PhysicalPatchValue.glued {v : ℂ} (h : PhysicalPatchValue K l u t q v) :
    ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion (normalizedPhysicalFactor K l u) ∧
      gluedChordFactor (normalizedPhysicalFactor K l u) (t,q) = v := by
  obtain ⟨i,ht,hq,he⟩ := h
  have hi : ((t:ℂ),(q:ℂ)) ∈ i.domain := by
    rw [NormalizedChordPatch.domain,ht,hq]
    exact ⟨mem_ball_self i.angle_pos,mem_ball_self i.position_pos⟩
  exact ⟨mem_iUnion.mpr ⟨i,hi⟩,(i.glued_agrees hi).trans he⟩

variable {A B X : ℂ → ℂ} {g h : ℂ → ℂ → ℂ} {k m w : ℝ}

theorem physicalPatch_of_germ
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, A s = ↑(l s) ∧ B s = ↑(u s) ∧ l s < u s)
    (hq : q ∈ Icc (-1:ℝ) 1) (hx : x = normalizedPhysicalLevel l u t q)
    (hg : AnalyticAt ℂ (Function.uncurry g) (t,x))
    (hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), chordSlice K p.1 p.2 =
      2 * ((√((p.2-(A p.1).re)*((B p.1).re-p.2)) : ℝ) : ℂ) * g p.1 p.2) :
    PhysicalPatchValue K l u t q (g t x) := by
  let Z (p : ℂ × ℂ) := A p.1 + (p.2+1)*(B p.1-A p.1)/2
  have hZ : AnalyticAt ℂ Z (t,q) := by
    have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => A p.1) (t,q) :=
      hA.fun_comp (f := Prod.fst) (x := ((t:ℂ),(q:ℂ))) analyticAt_fst
    have hb : AnalyticAt ℂ (fun p : ℂ × ℂ => B p.1) (t,q) :=
      hB.fun_comp (f := Prod.fst) (x := ((t:ℂ),(q:ℂ))) analyticAt_fst
    exact ha.fun_add (((analyticAt_snd.fun_add analyticAt_const).fun_mul
      (hb.fun_sub ha)).fun_div analyticAt_const (by norm_num))
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,q),
      Z (p.1,p.2) = (normalizedPhysicalLevel l u p.1 p.2 : ℂ) := by
    filter_upwards [continuousAt_fst.eventually hr] with p hp
    dsimp [Z,normalizedPhysicalLevel]
    rw [hp.1,hp.2.1]
    push_cast
    rfl
  have h0 : Z (t,q) = (x:ℂ) := by rw [hx]; exact he.self_of_nhds
  let f (p : ℂ × ℂ) := g p.1 (Z p)
  have hf : AnalyticAt ℂ f (t,q) := by
    have hg' : AnalyticAt ℂ (Function.uncurry g) (t,Z (t,q)) := by rw [h0]; exact hg
    exact hg'.fun_comp (f := fun p : ℂ × ℂ => (p.1,Z p)) (analyticAt_fst.prod hZ)
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1,(Z (p.1,p.2)).re)) (𝓝 (t,q)) (𝓝 (t,x)) := by
    have hz : ContinuousAt (fun p : ℝ × ℝ => (Z (p.1,p.2)).re) (t,q) :=
      Complex.continuous_re.continuousAt.comp
        (hZ.continuousAt.comp (x := (t,q)) (f := fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (by fun_prop))
    simpa only [h0,Complex.ofReal_re] using (continuousAt_fst.prodMk hz).tendsto
  have hreal : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,q), p.2 ∈ Ioo (-1:ℝ) 1 →
      f (p.1,p.2) = normalizedPhysicalFactor K l u p.1 p.2 := by
    filter_upwards [he,continuousAt_fst.eventually hr,ht.eventually hc] with p hp hs hch
    intro hm
    let y := normalizedPhysicalLevel l u p.1 p.2
    have hy : y ∈ Ioo (l p.1) (u p.1) := normalizedPhysicalLevel_mem hs.2.2 hm
    have hpos := Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    have hn : 2 * ((√((y-l p.1)*(u p.1-y)) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
    rw [hp,Complex.ofReal_re,hs.1,hs.2.1,Complex.ofReal_re,Complex.ofReal_re] at hch
    change g p.1 (Z (p.1,p.2)) = chordSlice K p.1 y / (2 * ((√((y-l p.1)*(u p.1-y)) : ℝ) : ℂ))
    rw [hp,eq_div_iff hn,mul_comm]
    exact hch.symm
  obtain ⟨i,hi,hj,hv⟩ := exists_normalizedChordPatch hq hf hreal
  refine ⟨i,hi,hj,?_⟩
  rw [hv]
  exact congrArg (g t) h0

theorem EndpointGerm.normalizedPatch (h : EndpointGerm K A B X g t k w)
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, A s = ↑(l s) ∧ B s = ↑(u s) ∧ l s < u s)
    (hq : q ∈ Icc (-1:ℝ) 1) (hx : X t = ↑(normalizedPhysicalLevel l u t q)) :
    PhysicalPatchValue K l u t q ((√(2/(k*w)) : ℝ) : ℂ) := by
  have he : (X t).re = normalizedPhysicalLevel l u t q := by rw [hx,Complex.ofReal_re]
  have hc : ((X t).re : ℂ) = X t := by rw [hx,Complex.ofReal_re]
  have hg : AnalyticAt ℂ (Function.uncurry g) (t,(X t).re) := by rw [hc]; exact h.joint
  rw [← h.coefficient,← hc]
  exact physicalPatch_of_germ hA hB hr hq he hg h.chord

theorem InteriorGerm.normalizedPatch (h : InteriorGerm K A B g t x)
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, A s = ↑(l s) ∧ B s = ↑(u s) ∧ l s < u s)
    (hq : q ∈ Icc (-1:ℝ) 1) (hx : x = normalizedPhysicalLevel l u t q) :
    PhysicalPatchValue K l u t q (g t x) :=
  physicalPatch_of_germ hA hB hr hq hx h.joint h.chord

/-- Every real normalized line over the given angle lies in the union
of patches. The glued factor is positive there, including both endpoints. -/
theorem normalizedPhysicalCover
    (hA : AnalyticAt ℂ A t) (hB : AnalyticAt ℂ B t)
    (hr : ∀ᶠ s : ℝ in 𝓝 t, A s = ↑(l s) ∧ B s = ↑(u s) ∧ l s < u s)
    (ha : EndpointGerm K A B A g t k w) (hb : EndpointGerm K A B B h t m w)
    (hk : 0 < k) (hm : 0 < m) (hw : 0 < w)
    (hi : ∀ x ∈ Ioo (l t) (u t), ∃ G, InteriorGerm K A B G t x) :
    ∀ q ∈ Icc (-1:ℝ) 1, ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion (normalizedPhysicalFactor K l u) ∧
      (gluedChordFactor (normalizedPhysicalFactor K l u) (t,q)).im = 0 ∧
      0 < (gluedChordFactor (normalizedPhysicalFactor K l u) (t,q)).re := by
  intro q hq
  suffices ∃ v : ℂ, PhysicalPatchValue K l u t q v ∧ v.im = 0 ∧ 0 < v.re by
    obtain ⟨v,hv,hv₀,hv₁⟩ := this
    rw [hv.glued.2]
    exact ⟨hv.glued.1,hv₀,hv₁⟩
  obtain ⟨hl,hu,ho⟩ := hr.self_of_nhds
  rcases eq_or_lt_of_le hq.1 with he | hl'
  · subst q
    refine ⟨_,ha.normalizedPatch hA hB hr hq (by rw [normalizedPhysicalLevel_lower,hl]),?_,?_⟩
    · exact Complex.ofReal_im _
    · rw [Complex.ofReal_re]; positivity
  rcases eq_or_lt_of_le hq.2 with he | hu'
  · subst q
    refine ⟨_,hb.normalizedPatch hA hB hr hq (by rw [normalizedPhysicalLevel_upper,hu]),?_,?_⟩
    · exact Complex.ofReal_im _
    · rw [Complex.ofReal_re]; positivity
  obtain ⟨G,hG⟩ := hi _ (normalizedPhysicalLevel_mem ho ⟨hl',hu'⟩)
  exact ⟨_,hG.normalizedPatch hA hB hr hq rfl,hG.positive.self_of_nhds⟩

#print axioms normalizedPhysicalFactor_periodic
#print axioms physicalPatch_of_germ
#print axioms EndpointGerm.normalizedPatch
#print axioms InteriorGerm.normalizedPatch
#print axioms normalizedPhysicalCover
end Wigner.Oval
