module
public import SupplementGraphStreetMask
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-! Local comparison of left Haar and right Haar without a modular
character smoothness premise. All comparison constants come from
actual compact windows. Fubini of an indicator of a product event on
a rectangle uses left invariance in one variable and right invariance
in the other. Inversion pushes left Haar to right Haar; it is not
asserted to preserve the original left Haar measure. -/
noncomputable section
namespace Flandrin.Graph
open MeasureTheory MeasureTheory.Measure Set Filter Wigner.SupplementPV
open scoped ENNReal Topology Pointwise

section Indicator
variable {G : Type*} [MeasurableSpace G]

/-- A measure-preserving translation, restricted to a window containing
the entire preimage of the measurable target set. -/
theorem generalStreet_indicator_preimage_dot (μ : Measure G)
    (T : G → G) (hT : MeasurePreserving T μ μ)
    (S V : Set G) (hS : MeasurableSet S) (hsub : T ⁻¹' S ⊆ V) :
    (∫⁻ y in V, S.indicator (fun _ => (1:ℝ≥0∞)) (T y) ∂μ) = μ S := by
  let C := T ⁻¹' S
  have hC : MeasurableSet C := hT.measurable hS
  have he : (fun y => S.indicator (fun _ => (1:ℝ≥0∞)) (T y)) =
      C.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext y
    by_cases hy : T y ∈ S <;> simp [C,hy]
  rw [he,lintegral_indicator_const hC 1,one_mul,Measure.restrict_apply hC,
    Set.inter_eq_left.mpr hsub,← Measure.map_apply hT.measurable hS,hT.map_eq]

theorem generalStreet_indicator_restrict_le_dot (μ : Measure G)
    (T : G → G) (hT : MeasurePreserving T μ μ)
    (S V : Set G) (hS : MeasurableSet S) :
    (∫⁻ y in V, S.indicator (fun _ => (1:ℝ≥0∞)) (T y) ∂μ) ≤ μ S := by
  calc
    _ ≤ ∫⁻ y, S.indicator (fun _ => (1:ℝ≥0∞)) (T y) ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      simpa only [Measure.restrict_univ] using
        generalStreet_indicator_preimage_dot μ T hT S Set.univ hS (Set.subset_univ _)

end Indicator

section Compare
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  (μ ν : Measure G) [SFinite μ] [SFinite ν]
  [IsMulLeftInvariant μ] [IsMulRightInvariant ν]

/-- Fubini for a single event on a rectangle. It suffices to have an
a.e. measurable preimage there, even without joint measurability on the group. -/
private theorem generalStreet_left_event_le_right_dot (S K U V : Set G)
    (hS : MeasurableSet S) (hSK : S ⊆ K) (hU : MeasurableSet U)
    (hνU0 : ν U ≠ 0) (hνUfin : ν U ≠ ∞)
    (hcover : ∀ x ∈ U, ∀ z ∈ K, x⁻¹*z ∈ V)
    (hF : AEMeasurable (fun p : G × G =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 * p.2)) ((ν.restrict U).prod (μ.restrict V))) :
    μ S ≤ (μ V/ν U)*ν S := by
  let F := fun x y : G => S.indicator (fun _ => (1:ℝ≥0∞)) (x*y)
  have hrow (x : G) (hx : x ∈ U) : (∫⁻ y in V,F x y ∂μ)=μ S := by
    apply generalStreet_indicator_preimage_dot μ (fun y=>x*y)
      (measurePreserving_mul_left μ x) S V hS
    intro y hy
    have hz : x*y ∈ K := hSK hy
    simpa only [inv_mul_cancel_left] using hcover x hx (x*y) hz
  have hcol (y : G) : (∫⁻ x in U,F x y ∂ν)≤ν S :=
    generalStreet_indicator_restrict_le_dot ν (fun x=>x*y) (measurePreserving_mul_right ν y) S U hS
  have hmul : μ S*ν U ≤ ν S*μ V := by
    calc
      _ = ∫⁻ x in U, μ S ∂ν := by simp [lintegral_const]
      _ = ∫⁻ x in U,∫⁻ y in V,F x y ∂μ ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hU] with x hx
        exact (hrow x hx).symm
      _ = ∫⁻ y in V,∫⁻ x in U,F x y ∂ν ∂μ :=
        lintegral_lintegral_swap (μ:=ν.restrict U) (ν:=μ.restrict V) hF
      _ ≤ ∫⁻ y in V,ν S ∂μ := lintegral_mono fun y => hcol y
      _ = _ := by simp [lintegral_const]
  apply (ENNReal.mul_le_mul_iff_left hνU0 hνUfin).mp
  calc
    μ S*ν U ≤ ν S*μ V := hmul
    _ = ((μ V/ν U)*ν S)*ν U := by
      rw [mul_comm (μ V/ν U) (ν S),mul_assoc,ENNReal.div_mul_cancel hνU0 hνUfin]

end Compare

section JointCompare
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  (μ ν : Measure G) [SFinite μ] [SFinite ν]
  [IsMulLeftInvariant μ] [IsMulRightInvariant ν]

/-- If V contains x⁻¹K for x∈U, comparison on the *actual* compact
window K follows from a finite positive right-Haar volume of U.
The abstract lemma needs only joint measurability and the indicated
containment, so no Lie dimension or modular character enters. -/
theorem generalStreet_leftRestrict_le_right_dot (K U V : Set G)
    (hK : MeasurableSet K) (hU : MeasurableSet U) (_hV : MeasurableSet V)
    (hνU0 : ν U ≠ 0) (hνUfin : ν U ≠ ∞)
    (hcover : ∀ x ∈ U, ∀ z ∈ K, x⁻¹*z ∈ V) :
    μ.restrict K ≤ (μ V/ν U) • ν.restrict K := by
  apply Measure.le_iff.2
  intro t ht
  let S := t ∩ K
  have hS : MeasurableSet S := ht.inter hK
  let F := fun x y : G => S.indicator (fun _ => (1:ℝ≥0∞)) (x*y)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hS).comp measurable_mul
  simp only [smul_apply,Measure.restrict_apply ht,smul_eq_mul]
  exact generalStreet_left_event_le_right_dot μ ν S K U V hS inter_subset_right
    hU hνU0 hνUfin hcover hF.aemeasurable

/-- The converse comparison, using a left-Haar positive window V
and the containment K y⁻¹⊆U. -/
theorem generalStreet_rightRestrict_le_left_dot (K U V : Set G)
    (hK : MeasurableSet K) (_hU : MeasurableSet U) (hV : MeasurableSet V)
    (hμV0 : μ V ≠ 0) (hμVfin : μ V ≠ ∞)
    (hcover : ∀ y ∈ V, ∀ z ∈ K, z*y⁻¹ ∈ U) :
    ν.restrict K ≤ (ν U/μ V) • μ.restrict K := by
  apply Measure.le_iff.2
  intro t ht
  let S := t ∩ K
  have hS : MeasurableSet S := ht.inter hK
  let F := fun x y : G => S.indicator (fun _ => (1:ℝ≥0∞)) (x*y)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hS).comp measurable_mul
  have hcol (y : G) (hy : y ∈ V) : (∫⁻ x in U,F x y ∂ν)=ν S := by
    apply generalStreet_indicator_preimage_dot ν (fun x=>x*y)
      (measurePreserving_mul_right ν y) S U hS
    intro x hx
    have hz : x*y ∈ K := hx.2
    simpa only [mul_inv_cancel_right] using hcover y hy (x*y) hz
  have hrow (x : G) : (∫⁻ y in V,F x y ∂μ)≤μ S :=
    generalStreet_indicator_restrict_le_dot μ (fun y=>x*y) (measurePreserving_mul_left μ x) S V hS
  have hmul : ν S*μ V ≤ μ S*ν U := by
    calc
      _ = ∫⁻ y in V, ν S ∂μ := by simp [lintegral_const]
      _ = ∫⁻ y in V,∫⁻ x in U,F x y ∂ν ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hV] with y hy
        exact (hcol y hy).symm
      _ = ∫⁻ x in U,∫⁻ y in V,F x y ∂μ ∂ν :=
        (lintegral_lintegral_swap (μ:=ν.restrict U) (ν:=μ.restrict V) hF.aemeasurable).symm
      _ ≤ ∫⁻ x in U,μ S ∂ν := lintegral_mono fun x => hrow x
      _ = _ := by simp [lintegral_const]
  simp only [smul_apply,Measure.restrict_apply ht,smul_eq_mul]
  change ν S≤(ν U/μ V)*μ S
  apply (ENNReal.mul_le_mul_iff_left hμV0 hμVfin).mp
  calc
    ν S*μ V ≤ μ S*ν U := hmul
    _ = ((ν U/μ V)*μ S)*μ V := by
      rw [mul_comm (ν U/μ V) (μ S),mul_assoc,ENNReal.div_mul_cancel hμV0 hμVfin]

end JointCompare

section Haar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [SigmaFinite μ]

omit [T2Space G] [LocallyCompactSpace G] [SigmaFinite μ] in
/-- Inverse-pushforward Haar is finite on actual compact sets. It
is right invariant by Mathlib's existing inverse-measure instance. -/
theorem generalStreet_inv_finiteCompact_dot {K : Set G} (hK : IsCompact K) :
    μ.inv K < ∞ := by
  rw [Measure.inv_apply]
  exact hK.inv.measure_lt_top

omit [T2Space G] [LocallyCompactSpace G] [SigmaFinite μ] in
/-- Actual local two-sided comparison on any compact window, with
finite constants. It does not require a continuous modular character. -/
theorem generalStreet_inv_finiteOnCompacts_dot : IsFiniteMeasureOnCompacts μ.inv :=
  ⟨fun _ hK => generalStreet_inv_finiteCompact_dot μ hK⟩

omit [IsHaarMeasure μ] in
/-- On a compact rectangle, a continuous test of multiplication has a
product-measurable representative. The compact cutoff avoids a countability
hypothesis on the topology of G. -/
private theorem generalStreet_levelSet_aemeasurable_dot (ν : Measure G) [SFinite ν]
    {U V : Set G} (hUc : IsCompact U) (hVc : IsCompact V)
    {f : G → ℝ} (hf : Continuous f) :
    AEMeasurable (fun p : G × G => (f ⁻¹' {1}).indicator
      (fun _ => (1 : ℝ≥0∞)) (p.1 * p.2)) ((ν.restrict U).prod (μ.restrict V)) := by
  obtain ⟨χ, hχ, -, hχc, -⟩ :=
    exists_continuous_one_zero_of_isCompact (hUc.prod hVc) isClosed_empty (disjoint_empty _)
  let F : G × G → ℝ := (χ : G × G → ℝ) * (fun p => f (p.1 * p.2))
  have hFc : HasCompactSupport F := hχc.mul_right
  have hFm : Measurable F := hFc.measurable_of_prod (by unfold F; fun_prop)
  have hA : Measurable ((F ⁻¹' {1}).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hFm (measurableSet_singleton _))
  rw [Measure.prod_restrict]
  refine hA.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (hUc.measurableSet.prod hVc.measurableSet)] with p hp
  have he : χ p = 1 := hχ hp
  simp [Set.indicator, F, he]

/-- Approximate each event inside the compact window from within by a
continuous level set. Haar uniqueness identifies its mass with that for
a regular Haar measure scaled to agree on relatively compact sets. -/
private theorem generalStreet_haar_inv_local_le_dot (K : Set G) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ s ⊆ K, MeasurableSet s → μ s ≤ c * μ.inv s := by
  obtain ⟨A,hA,hAn⟩ := exists_compact_mem_nhds (1:G)
  have hAp : μ A ≠ 0 :=
    (measure_pos_of_nonempty_interior μ ⟨1,mem_interior_iff_mem_nhds.mpr hAn⟩).ne'
  let U := A⁻¹
  have hUc : IsCompact U := hA.inv
  have hUeq : μ.inv U = μ A := by
    rw [Measure.inv_apply]
    simp [U]
  have hUp : μ.inv U ≠ 0 := by rwa [hUeq]
  have hUf : μ.inv U ≠ ∞ := (generalStreet_inv_finiteCompact_dot μ hUc).ne
  let V := (fun z : G×G => z.1⁻¹*z.2) '' (U ×ˢ K)
  have hVc : IsCompact V := (hUc.prod hK).image (by fun_prop)
  let c := μ V/μ.inv U
  refine ⟨c, ENNReal.div_ne_top hVc.measure_lt_top.ne hUp, ?_⟩
  intro s hsK hs
  let ρ := haarScalarFactor μ (haar : Measure G) • (haar : Measure G)
  have he (t : Set G) (ht : t ⊆ K) : μ t = ρ t :=
    measure_isMulInvariant_eq_smul_of_isCompact_closure μ haar (hK.closure_of_subset ht)
  have hρs : ρ s ≠ ∞ := ((measure_mono hsK).trans_lt hK.measure_lt_top).ne
  rw [he s hsK]
  apply le_of_forall_lt
  intro r hr
  obtain ⟨-, hf, ⟨f, f_cont, -, rfl⟩, hrf⟩ :
      ∃ t ⊆ s, (∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ t = f ⁻¹' {1}) ∧ r < ρ t :=
    innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_group ⟨hs, hρs⟩ r hr
  calc
    r < ρ (f ⁻¹' {1}) := hrf
    _ = μ (f ⁻¹' {1}) := (he _ (hf.trans hsK)).symm
    _ ≤ c * μ.inv (f ⁻¹' {1}) :=
      generalStreet_left_event_le_right_dot μ μ.inv _ K U V
        (f_cont.measurable (measurableSet_singleton _)) (hf.trans hsK)
        hUc.measurableSet hUp hUf (fun x hx z hz => ⟨(x,z),⟨hx,hz⟩,rfl⟩)
        (generalStreet_levelSet_aemeasurable_dot μ μ.inv hUc hVc f_cont)
    _ ≤ c * μ.inv s := mul_le_mul_right (measure_mono hf) c

/-- Actual local two-sided comparison on a compact window. -/
theorem generalStreet_haar_inv_local_compare_dot (K : Set G) (hK : IsCompact K) :
    ∃ c d : ℝ≥0∞, c ≠ ∞ ∧ d ≠ ∞ ∧
      μ.restrict K ≤ c • μ.inv.restrict K ∧ μ.inv.restrict K ≤ d • μ.restrict K := by
  obtain ⟨c, hc, hleft⟩ := generalStreet_haar_inv_local_le_dot μ K hK
  obtain ⟨d, hd, hright⟩ := generalStreet_haar_inv_local_le_dot μ K⁻¹ hK.inv
  refine ⟨c, d, hc, hd, ?_, ?_⟩
  · apply Measure.le_iff.2
    intro t ht
    simp only [smul_apply, Measure.restrict_apply ht, smul_eq_mul]
    exact hleft _ inter_subset_right (ht.inter hK.measurableSet)
  · apply Measure.le_iff.2
    intro t ht
    simp only [smul_apply, Measure.restrict_apply ht, smul_eq_mul]
    simpa only [Measure.inv_apply, inv_inv] using
      hright _ (Set.inv_subset_inv.mpr inter_subset_right) (ht.inter hK.measurableSet).inv

end Haar

section Window
variable {G E P : Type*} [MeasurableSpace G] [MeasurableSpace E] [MeasurableSpace P]
  [Mul G] [Add E]
  {μ ν : Measure G} {η : Measure E} [SFinite η]
  {τ : Measure P} {S T : Set G} {B D : Set E} {g : P → G} {ξ : P → E}
  {K : P → ℂ} {L : ℝ}

/-- The exact raw StreetEstimate transfers between locally comparable
measures only on its output/input windows. The translating map and
unmodulated weight are unchanged; central measure remains η. -/
theorem generalStreetEstimate_compare_measures_dot
    {c d : ℝ≥0∞} (hc : c ≠ ∞) (hd : d ≠ ∞)
    (hOut : μ.restrict S ≤ c • ν.restrict S) (hIn : ν.restrict T ≤ d • μ.restrict T)
    (h : StreetEstimate ν η S T B D τ g ξ K L) :
    StreetEstimate μ η S T B D τ g ξ K (Real.sqrt ((c*d).toReal*L^2)) := by
  intro F hFm hSupp hMass
  have hout : (μ.restrict S).prod (η.restrict B) ≤ c • ((ν.restrict S).prod (η.restrict B)) := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono hOut le_rfl
  have hin : (ν.restrict T).prod (η.restrict D) ≤ d • ((μ.restrict T).prod (η.restrict D)) := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono hIn le_rfl
  have hInput : localL2MassDot ((ν.restrict T).prod (η.restrict D)) F ≤
      d*localL2MassDot ((μ.restrict T).prod (η.restrict D)) F := by
    change (∫⁻ x,ENNReal.ofReal (‖F x‖^2) ∂(ν.restrict T).prod (η.restrict D)) ≤ _
    simpa only [localL2MassDot,lintegral_smul_measure,smul_eq_mul] using (lintegral_mono' hin le_rfl :
      (∫⁻ x,ENNReal.ofReal (‖F x‖^2) ∂(ν.restrict T).prod (η.restrict D)) ≤
        ∫⁻ x,ENNReal.ofReal (‖F x‖^2) ∂(d • ((μ.restrict T).prod (η.restrict D))))
  have hMass' : localL2MassDot ((ν.restrict T).prod (η.restrict D)) F ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hd hMass) hInput
  have hRight := h F hFm hSupp hMass'
  let W := streetShift τ g ξ K F
  have hOutput : localL2MassDot ((μ.restrict S).prod (η.restrict B)) W ≤
      c*localL2MassDot ((ν.restrict S).prod (η.restrict B)) W := by
    change (∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂(μ.restrict S).prod (η.restrict B)) ≤ _
    simpa only [localL2MassDot,lintegral_smul_measure,smul_eq_mul] using (lintegral_mono' hout le_rfl :
      (∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂(μ.restrict S).prod (η.restrict B)) ≤
        ∫⁻ x,ENNReal.ofReal (‖W x‖^2) ∂(c • ((ν.restrict S).prod (η.restrict B))))
  change localL2MassDot ((μ.restrict S).prod (η.restrict B)) W ≤ _
  calc
    _ ≤ c*localL2MassDot ((ν.restrict S).prod (η.restrict B)) W := hOutput
    _ ≤ c*(ENNReal.ofReal (L^2)*localL2MassDot ((ν.restrict T).prod (η.restrict D)) F) :=
      mul_le_mul_right hRight c
    _ ≤ c*(ENNReal.ofReal (L^2)*(d*localL2MassDot ((μ.restrict T).prod (η.restrict D)) F)) :=
      mul_le_mul_right (mul_le_mul_right hInput _) _
    _ = _ := by
      rw [Real.sq_sqrt (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top hc hd)]
      ac_rfl

end Window

#print axioms generalStreet_indicator_preimage_dot
#print axioms generalStreet_indicator_restrict_le_dot
#print axioms generalStreet_leftRestrict_le_right_dot
#print axioms generalStreet_rightRestrict_le_left_dot
#print axioms generalStreet_inv_finiteCompact_dot
#print axioms generalStreet_inv_finiteOnCompacts_dot
#print axioms generalStreet_haar_inv_local_compare_dot
#print axioms generalStreetEstimate_compare_measures_dot
end Flandrin.Graph

