module
public import WignerSupplementGeneralStreetPositiveReservedMomentDot
public import WignerSteinStreetActualReserveReindexDot

@[expose] public section

/-! Literal one-fine-coordinate cancellation in a reserved outer
positive-word block, leaving the entire inner ordered word untouched.
The parameter reindex is the author's already native measure-
preserving Fin4 reindex; only the physical group element is generalized.
The smoothing premise is a bounded-continuous test difference for the
inner word, compared with the fine coordinate zero. It is not a scalar
operator-norm assumption. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory MeasureTheory.Measure Complex Set Metric
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
attribute [local instance] realPlaneHaar

local instance generalStreetReserveOtherHaarDot :
    IsAddHaarMeasure (volume : Measure ReservedOtherParamDot) := reserveOtherHaar

section Weights

def generalStreetFlipProfileDot (flip : Bool) (f : ℝ→ℂ) : ℝ→ℂ :=
  if flip then fun t => conj (f t) else f

theorem generalStreetFlipProfile_good_dot {A : ℝ} {f : ℝ→ℂ}
    (h : ScalarCancellationProfileDot 3 A f) (flip : Bool) :
    ScalarCancellationProfileDot 3 A (generalStreetFlipProfileDot flip f) := by
  cases flip
  · exact h
  · exact h.conj

theorem generalStreetBlockWeight_eq_native_dot (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ)
    (i j : MaskIndex) (flip : Bool) (p : GeneralStreetBlockParamDot) :
    generalStreetBlockWeightDot r ψ χ i j flip p =
      blockAmplitudeDot (generalStreetFlipProfileDot flip (ψ i))
        (generalStreetFlipProfileDot flip (χ i)) (generalStreetFlipProfileDot flip (ψ j))
        (generalStreetFlipProfileDot flip (χ j)) p := by
  cases flip <;>
    simp [generalStreetBlockWeightDot,generalStreetSignedWeightDot,maskWeight,shiftCharacterDot,
      generalStreetFlipProfileDot,blockAmplitudeDot,actualAtomWeightDot,map_mul,
      mul_comm,mul_left_comm,mul_assoc]

theorem generalStreetBlockMeasure_eq_volume_dot :
    generalStreetBlockMeasureDot = (volume : Measure GeneralStreetBlockParamDot) := by
  simp only [generalStreetBlockMeasureDot,generalStreetAtomMeasureDot,← Measure.volume_eq_prod]
  rfl

theorem generalStreetInnerMeasure_eq_volume_dot (N : ℕ) :
    Measure.pi (fun _ : Fin N=>generalStreetBlockMeasureDot) =
      (volume : Measure (Fin N→GeneralStreetBlockParamDot)) := by
  simp only [generalStreetBlockMeasure_eq_volume_dot]
  rfl

end Weights

section GroupWord

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem generalStreetOrderedGroup_continuous_dot {P : Type*} [TopologicalSpace P]
    (n : ℕ) (W : Fin n→P→GeneralStreetSpaceDot G)
    (hW : ∀ k, Continuous (W k)) :
    Continuous (fun p : Fin n→P => generalStreetOrderedGroupDot n (fun k=>W k (p k))) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hTail := ih (fun k=>W k.succ) (fun k=>hW k.succ)
    have hProj : Continuous (fun p : Fin (n+1)→P=>fun k : Fin n=>p k.succ) :=
      continuous_pi (fun k=>continuous_apply k.succ)
    have h0 := (hW 0).comp (show Continuous (fun p : Fin (n+1) → P => p 0) from continuous_apply 0)
    have ht := hTail.comp hProj
    exact (h0.fst.mul ht.fst).prodMk (h0.snd.add ht.snd)

variable (g : ℝ×ℝ→G) (hg : Continuous g) (r : ℝ) (i j : MaskIndex) (flip : Bool)

/-- Exact three frozen factors from the first four-factor block. -/
def generalStreetReserveSuffixDot (p : Fin 3→ℝ×ℝ) : GeneralStreetSpaceDot G :=
  generalStreetOrderedGroupDot 3
    (fun k=>generalStreetBlockGroupFamilyDot g r i j flip k.succ (p k))

/-- The reserved atom uses the true group inverse when the sign is
negative, with the inactive parameter held fixed. -/
def generalStreetReserveAtomDot (axis : Bool) (other t : ℝ) : GeneralStreetSpaceDot G :=
  generalStreetSignedGroupDot g r (!flip) i (reserveFinePairDot axis other t)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem generalStreetBlock_reindex_group_dot (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ) :
    generalStreetBlockWordDot g r i j flip (reserveFineReindexDot axis (z,t)) =
      generalStreetGroupMulDot (generalStreetReserveAtomDot g r i flip axis z.2 t)
        (generalStreetReserveSuffixDot g r i j flip z.1) := by
  rw [reserveFineReindex_apply_dot]
  unfold generalStreetBlockWordDot generalStreetReserveAtomDot generalStreetReserveSuffixDot
  change generalStreetGroupMulDot
    (generalStreetBlockGroupFamilyDot g r i j flip 0 ((show BlockParam from Fin.cons (reserveFinePairDot axis z.2 t) z.1) 0))
    (generalStreetOrderedGroupDot 3 (fun k=>generalStreetBlockGroupFamilyDot g r i j flip k.succ
      ((show BlockParam from Fin.cons (reserveFinePairDot axis z.2 t) z.1) k.succ)))=_
  simp only [Fin.cons_zero,Fin.cons_succ,generalStreetBlockGroupFamilyDot,Matrix.cons_val_zero]

include hg in
theorem generalStreetBlockGroupFamily_continuous_dot (k : Fin 4) :
    Continuous (generalStreetBlockGroupFamilyDot g r i j flip k) := by
  fin_cases k
  · exact generalStreetSignedGroup_continuous_dot g hg r (!flip) i
  · exact generalStreetSignedGroup_continuous_dot g hg r flip j
  · exact generalStreetSignedGroup_continuous_dot g hg r (!flip) j
  · exact generalStreetSignedGroup_continuous_dot g hg r flip i

include hg in
theorem generalStreetBlockWord_continuous_dot : Continuous (generalStreetBlockWordDot g r i j flip) :=
  generalStreetOrderedGroup_continuous_dot 4 (generalStreetBlockGroupFamilyDot g r i j flip)
    (generalStreetBlockGroupFamily_continuous_dot g hg r i j flip)

include hg in
theorem generalStreetInnerWord_continuous_dot (N : ℕ) :
    Continuous (generalStreetInnerWordDot g r i j flip N) :=
  generalStreetOrderedGroup_continuous_dot N (fun _=>generalStreetBlockWordDot g r i j flip)
    (fun _=>generalStreetBlockWord_continuous_dot g hg r i j flip)

include hg in
theorem generalStreetReserveSuffix_continuous_dot : Continuous (generalStreetReserveSuffixDot g r i j flip) :=
  generalStreetOrderedGroup_continuous_dot 3
    (fun k=>generalStreetBlockGroupFamilyDot g r i j flip k.succ)
    (fun k=>generalStreetBlockGroupFamily_continuous_dot g hg r i j flip k.succ)

include hg in
theorem generalStreetReserveAtom_continuous_dot (axis : Bool) :
    Continuous (fun p : ℝ×ℝ => generalStreetReserveAtomDot g r i flip axis p.1 p.2) := by
  have h := generalStreetSignedGroup_continuous_dot g hg r (!flip) i
  cases axis
  · exact h.comp continuous_swap
  · exact h

end GroupWord

section Coefficients
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ→G) (hg : Continuous g) (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) {A : ℝ}
  (i j : MaskIndex) (hψi : LocalBump (ψ i) A) (hχi : LocalBump (χ i) A)
  (hψj : LocalBump (ψ j) A) (hχj : LocalBump (χ j) A) (flip : Bool) (N : ℕ)

/-- Actual inner repeated word with the outside fine parameter and
all seven other independent reserve parameters fixed. -/
def generalStreetReserveInnerCoeffDot (axis : Bool) (f : GeneralStreetSpaceDot G→ℂ)
    (z : ReservedOtherParamDot) (t : ℝ) : ℂ :=
  ∫ q : Fin N→GeneralStreetBlockParamDot,
    generalStreetInnerWeightDot r ψ χ i j flip N q *
      f (generalStreetGroupMulDot (generalStreetReserveAtomDot g r i flip axis z.2 t)
        (generalStreetGroupMulDot (generalStreetReserveSuffixDot g r i j flip z.1)
          (generalStreetInnerWordDot g r i j flip N q)))

include ν hψi hχi hψj hχj hg in
theorem generalStreetInnerWeight_integrable_dot :
    Integrable (generalStreetInnerWeightDot r ψ χ i j flip N) volume := by
  rw [←generalStreetInnerMeasure_eq_volume_dot]
  rw [← funext (generalStreetInnerKernel_weight_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip N)]
  exact (generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N).integrable_weight

include ν hψi hχi hψj hχj hg in
theorem generalStreetBlockWeight_integrable_dot :
    Integrable (generalStreetBlockWeightDot r ψ χ i j flip) volume := by
  rw [←generalStreetBlockMeasure_eq_volume_dot]
  rw [← funext (generalStreetBlockKernel_weight_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip)]
  exact (generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip).integrable_weight

include ν hψi hχi hψj hχj hg in
theorem generalStreetReserveInnerCoeff_continuous_dot (axis : Bool)
    {f : GeneralStreetSpaceDot G→ℂ} (hf : Continuous f) {M : ℝ} (hfB : ∀ a, ‖f a‖≤M) :
    Continuous (fun zt : ReservedOtherParamDot×ℝ =>
      generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f zt.1 zt.2) := by
  let a := generalStreetInnerWeightDot r ψ χ i j flip N
  let F := fun (zt : ReservedOtherParamDot×ℝ) (q : Fin N→GeneralStreetBlockParamDot) =>
    f (generalStreetGroupMulDot (generalStreetReserveAtomDot g r i flip axis zt.1.2 zt.2)
      (generalStreetGroupMulDot (generalStreetReserveSuffixDot g r i j flip zt.1.1)
        (generalStreetInnerWordDot g r i j flip N q)))
  have hI := generalStreetInnerWeight_integrable_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip N
  have hMul : Continuous (fun p : GeneralStreetSpaceDot G×GeneralStreetSpaceDot G =>
      generalStreetGroupMulDot p.1 p.2) := by unfold generalStreetGroupMulDot; fun_prop
  have hF (zt : ReservedOtherParamDot×ℝ) : Continuous (F zt) :=
    hf.comp (hMul.comp (continuous_const.prodMk
      (hMul.comp (continuous_const.prodMk (generalStreetInnerWord_continuous_dot g hg r i j flip N)))))
  have hFP (q : Fin N→GeneralStreetBlockParamDot) : Continuous (fun zt => F zt q) := by
    have h0 := (generalStreetReserveAtom_continuous_dot g hg r i flip axis).comp
      (show Continuous (fun zt : ReservedOtherParamDot × ℝ => (zt.1.2, zt.2)) from
        continuous_fst.snd.prodMk continuous_snd)
    have h1 := (generalStreetReserveSuffix_continuous_dot g hg r i j flip).comp
      (show Continuous (fun zt : ReservedOtherParamDot × ℝ => zt.1.1) from continuous_fst.fst)
    exact hf.comp (hMul.comp (h0.prodMk (hMul.comp (h1.prodMk continuous_const))))
  apply continuous_of_dominated (bound:=fun q=>M*‖a q‖)
  · intro zt
    exact hI.aestronglyMeasurable.mul (hF zt).aestronglyMeasurable
  · intro zt
    filter_upwards with q
    change ‖a q*F zt q‖ ≤ M*‖a q‖
    rw [norm_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hfB _) (norm_nonneg _)
  · exact hI.norm.const_mul M
  · filter_upwards with q
    exact continuous_const.mul (hFP q)

def generalStreetReserveMomentDot (axis : Bool) (f : GeneralStreetSpaceDot G→ℂ) : ℂ :=
  ∫ z : ReservedOtherParamDot,
    reserveOtherAmplitudeDot axis (generalStreetFlipProfileDot flip (ψ i))
      (generalStreetFlipProfileDot flip (χ i)) (generalStreetFlipProfileDot flip (ψ j))
      (generalStreetFlipProfileDot flip (χ j)) z *
    (∫ t, reserveFineWeightDot axis (generalStreetFlipProfileDot flip (ψ i))
      (generalStreetFlipProfileDot flip (χ i)) t *
      generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z t)

include ν hψi hχi hψj hχj hg in
theorem generalStreetReserveMoment_eq_word_dot (axis : Bool)
    {f : GeneralStreetSpaceDot G→ℂ} (hf : Continuous f) {M : ℝ} (hfB : ∀ a,‖f a‖≤M) :
    generalStreetReserveMomentDot g r ψ χ i j flip N axis f =
      ∫ pq : GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot),
        (generalStreetBlockWeightDot r ψ χ i j flip pq.1 *
          generalStreetInnerWeightDot r ψ χ i j flip N pq.2) *
        f (generalStreetGroupMulDot (generalStreetBlockWordDot g r i j flip pq.1)
          (generalStreetInnerWordDot g r i j flip N pq.2)) := by
  let F := fun pq : GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot) =>
    (generalStreetBlockWeightDot r ψ χ i j flip pq.1 *
      generalStreetInnerWeightDot r ψ χ i j flip N pq.2) *
    f (generalStreetGroupMulDot (generalStreetBlockWordDot g r i j flip pq.1)
      (generalStreetInnerWordDot g r i j flip N pq.2))
  let E : ((ReservedOtherParamDot×ℝ)×(Fin N→GeneralStreetBlockParamDot)) ≃ᵐ
      GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot) :=
    (reserveFineReindexDot axis).prodCongr (MeasurableEquiv.refl (Fin N→GeneralStreetBlockParamDot))
  have hE : MeasurePreserving E :=
    (reserveFineReindex_measurePreserving_dot axis).prod (MeasurePreserving.id volume)
  have hb := generalStreetBlockWeight_integrable_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip
  have hw := generalStreetInnerWeight_integrable_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip N
  have hMul : Continuous (fun p : GeneralStreetSpaceDot G×GeneralStreetSpaceDot G =>
      generalStreetGroupMulDot p.1 p.2) := by unfold generalStreetGroupMulDot; fun_prop
  have hW : Continuous (fun pq : GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot) =>
      f (generalStreetGroupMulDot (generalStreetBlockWordDot g r i j flip pq.1)
        (generalStreetInnerWordDot g r i j flip N pq.2))) :=
    hf.comp (hMul.comp (((generalStreetBlockWord_continuous_dot g hg r i j flip).comp continuous_fst).prodMk
      ((generalStreetInnerWord_continuous_dot g hg r i j flip N).comp continuous_snd)))
  have hI : Integrable F volume :=
    (hb.mul_prod hw).mul_bdd hW.aestronglyMeasurable (ae_of_all _ (fun _=>hfB _))
  have hJ : Integrable (fun ztq=>F (E ztq)) volume :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hI
  have hFubini : (∫ pq,F pq) =
      ∫ z : ReservedOtherParamDot,∫ t : ℝ,∫ q : Fin N→GeneralStreetBlockParamDot,
        F (reserveFineReindexDot axis (z,t),q) := by
    calc
      _ = ∫ ztq,F (E ztq) := (hE.integral_comp' F).symm
      _ = ∫ zt : ReservedOtherParamDot×ℝ,∫ q : Fin N→GeneralStreetBlockParamDot,F (E (zt,q)) :=
        integral_prod _ hJ
      _ = _ := integral_prod _ hJ.integral_prod_left
  change _ = ∫ pq,F pq
  rw [hFubini]
  have hInner (z : ReservedOtherParamDot) (t : ℝ) :
      (∫ q : Fin N→GeneralStreetBlockParamDot,F (reserveFineReindexDot axis (z,t),q)) =
      reserveOtherAmplitudeDot axis (generalStreetFlipProfileDot flip (ψ i))
        (generalStreetFlipProfileDot flip (χ i)) (generalStreetFlipProfileDot flip (ψ j))
        (generalStreetFlipProfileDot flip (χ j)) z *
      (reserveFineWeightDot axis (generalStreetFlipProfileDot flip (ψ i))
        (generalStreetFlipProfileDot flip (χ i)) t *
        generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z t) := by
    unfold generalStreetReserveInnerCoeffDot
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [F,generalStreetBlockWeight_eq_native_dot,reserveFine_block_weight_dot,
      generalStreetBlock_reindex_group_dot,generalStreetGroup_assoc_dot]
    ring
  simp_rw [hInner,integral_const_mul]
  rfl

end Coefficients

section FineCancellation
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ→G) (hg : Continuous g) (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) {A : ℝ}
  (i j : MaskIndex) (hψi : LocalBump (ψ i) A) (hχi : LocalBump (χ i) A)
  (hψj : LocalBump (ψ j) A) (hχj : LocalBump (χ j) A) (flip : Bool) (N : ℕ)

/-- Actual smooth cancelling profile of the first signed atom,
with the sign determined by the alternation and the fine axis. -/
theorem generalStreetFineWeight_good_dot (axis : Bool) {D : ℝ}
    (h1 : ScalarCancellationProfileDot 3 D (ψ i)) (h2 : ScalarCancellationProfileDot 3 D (χ i)) :
    ScalarCancellationProfileDot 3 D (reserveFineWeightDot axis
      (generalStreetFlipProfileDot flip (ψ i)) (generalStreetFlipProfileDot flip (χ i))) := by
  cases axis
  · exact (generalStreetFlipProfile_good_dot h1 flip).conj
  · exact (generalStreetFlipProfile_good_dot h2 flip).conj

include ν hg hψi hχi hψj hχj in
/-- The only analytic bound used here is the literal inner test
difference for the reserved fine variable, with all outside parameters
fixed on the actual radius-three support. The actual whole moment
then costs just one cancelled profile mass and seven absolute masses. -/
theorem generalStreetReserveMoment_bound_dot (axis : Bool)
    (hA : 1≤A)
    (sψi : ScalarCancellationProfileDot 3 A (ψ i)) (sχi : ScalarCancellationProfileDot 3 A (χ i))
    (sψj : ScalarCancellationProfileDot 3 A (ψ j)) (sχj : ScalarCancellationProfileDot 3 A (χ j))
    {f : GeneralStreetSpaceDot G→ℂ} (hf : Continuous f) {M L : ℝ}
    (hM : 0≤M) (hL : 0≤L) (hfB : ∀ a,‖f a‖≤M)
    (hSmooth : ∀ z∈closedBall (0:ReservedOtherParamDot) 3, ∀ t∈closedBall (0:ℝ) 3,
      ‖generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z t -
        generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z 0‖ ≤ L*M) :
    ‖generalStreetReserveMomentDot g r ψ χ i j flip N axis f‖ ≤
      L*M*(6*A)*A^7*(volume (closedBall (0:ReservedOtherParamDot) 3)).toReal := by
  let a := reserveOtherAmplitudeDot axis (generalStreetFlipProfileDot flip (ψ i))
    (generalStreetFlipProfileDot flip (χ i)) (generalStreetFlipProfileDot flip (ψ j))
    (generalStreetFlipProfileDot flip (χ j))
  let b := reserveFineWeightDot axis (generalStreetFlipProfileDot flip (ψ i))
    (generalStreetFlipProfileDot flip (χ i))
  let H := generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f
  have hbi := generalStreetFineWeight_good_dot ψ χ i flip axis sψi sχi
  have h1 := generalStreetFlipProfile_good_dot sψi flip
  have h2 := generalStreetFlipProfile_good_dot sχi flip
  have h3 := generalStreetFlipProfile_good_dot sψj flip
  have h4 := generalStreetFlipProfile_good_dot sχj flip
  have ha : Continuous a := reserveOtherAmplitude_continuous_dot h1 h2 h3 h4 axis
  have hs := reserveOtherAmplitude_support_dot h1 h2 h3 h4 axis
  have hsa : HasCompactSupport a :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hmass := compact_amplitude_mass_dot (isCompact_closedBall (0:ReservedOtherParamDot) 3)
    measurableSet_closedBall ha hs (pow_nonneg (by linarith : 0≤A) 7)
    (fun z _=>reserveOtherAmplitude_bound_dot h1 h2 h3 h4 hA axis z)
  have hcont := generalStreetReserveInnerCoeff_continuous_dot ν g hg r ψ χ i j
    hψi hχi hψj hχj flip N axis hf hfB
  let K := L*M*(6*A)
  have hK : 0≤K := by dsimp [K]; positivity
  have hCancel (z : ReservedOtherParamDot) (hz : z∈closedBall (0:ReservedOtherParamDot) 3) :
      ‖∫ t,b t*H z t‖≤K := by
    have hc : Continuous (H z) := hcont.comp (continuous_const.prodMk continuous_id)
    have hB := compact_profile_cancellation_bound_dot hbi hc (mul_nonneg hL hM)
      (hSmooth z hz)
    exact hB.trans (mul_le_mul_of_nonneg_left
      (by simpa only [show 2*(3:ℝ)=6 by norm_num] using
        hbi.mass_bound (by norm_num) (by linarith)) (mul_nonneg hL hM))
  have hI : Integrable (fun z : ReservedOtherParamDot=>K*‖a z‖) volume :=
    (ha.norm.integrable_of_hasCompactSupport hsa.norm).const_mul K
  change ‖∫ z,a z*(∫ t,b t*H z t)‖≤_
  calc
    _ ≤ ∫ z : ReservedOtherParamDot,K*‖a z‖ := by
      apply norm_integral_le_of_norm_le hI
      filter_upwards with z
      rw [norm_mul,mul_comm K]
      by_cases hz : z∈closedBall (0:ReservedOtherParamDot) 3
      · exact mul_le_mul_of_nonneg_left (hCancel z hz) (norm_nonneg _)
      · have ha0 : a z=0 :=
          image_eq_zero_of_notMem_tsupport (fun he=>hz (hs he))
        simp [ha0]
    _ = K*(∫ z,‖a z‖) := integral_const_mul K _
    _ ≤ K*(A^7*(volume (closedBall (0:ReservedOtherParamDot) 3)).toReal) :=
      mul_le_mul_of_nonneg_left hmass hK
    _ = _ := by dsimp [K]; ring

/-- Actual positive-word operator norm from the genuine inner
bounded-continuous test difference. The full scalar matrix
coefficient is tested, not a coordinate approximation to it. -/
theorem generalStreetPositiveWord_from_reserve_difference_dot (axis : Bool)
    (hA : 1≤A)
    (sψi : ScalarCancellationProfileDot 3 A (ψ i)) (sχi : ScalarCancellationProfileDot 3 A (χ i))
    (sψj : ScalarCancellationProfileDot 3 A (ψ j)) (sχj : ScalarCancellationProfileDot 3 A (χ j))
    {L : ℝ} (hL : 0≤L)
    (hSmooth : ∀ (f : GeneralStreetSpaceDot G→ℂ) M, Continuous f → 0≤M →
      (∀ a,‖f a‖≤M) →
      ∀ z∈closedBall (0:ReservedOtherParamDot) 3, ∀ t∈closedBall (0:ℝ) 3,
        ‖generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z t -
          generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z 0‖≤L*M) :
    let T := generalStreetAtomDot ν g hg r ψ χ i hψi hχi
    let U := generalStreetAtomDot ν g hg r ψ χ j hψj hχj
    let P := generalAOSignedPairDot flip T U
    ‖(P*star P)^(N+1)‖ ≤ L*(6*A)*A^7*(volume (closedBall (0:ReservedOtherParamDot) 3)).toReal := by
  dsimp only
  apply operator_norm_of_all_inner_bound_dot _ (by positivity)
  intro v x
  let f := generalStreetCoefficientDot ν v x
  let M := ‖v‖*‖x‖
  have hM : 0≤M := by dsimp [M]; positivity
  have hf := generalStreetCoefficient_continuous_dot ν v x
  have hfB := generalStreetCoefficient_bound_dot ν v x
  have hEq := generalStreetPositive_reserved_moment_dot ν g hg r ψ χ i j
    hψi hχi hψj hχj flip N v x
  rw [hEq]
  rw [generalStreetInnerMeasure_eq_volume_dot,generalStreetBlockMeasure_eq_volume_dot,
    ←Measure.volume_eq_prod]
  rw [←generalStreetReserveMoment_eq_word_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip N axis hf hfB]
  exact (generalStreetReserveMoment_bound_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip N
    axis hA sψi sχi sψj sχj hf hM hL hfB (hSmooth f M hf hM hfB)).trans_eq (by dsimp [M]; ring)

end FineCancellation

#print axioms generalStreetFlipProfile_good_dot
#print axioms generalStreetBlockWeight_eq_native_dot
#print axioms generalStreetBlockMeasure_eq_volume_dot
#print axioms generalStreetInnerMeasure_eq_volume_dot
#print axioms generalStreetOrderedGroup_continuous_dot
#print axioms generalStreetBlock_reindex_group_dot
#print axioms generalStreetBlockGroupFamily_continuous_dot
#print axioms generalStreetBlockWord_continuous_dot
#print axioms generalStreetInnerWord_continuous_dot
#print axioms generalStreetReserveSuffix_continuous_dot
#print axioms generalStreetReserveAtom_continuous_dot
#print axioms generalStreetInnerWeight_integrable_dot
#print axioms generalStreetBlockWeight_integrable_dot
#print axioms generalStreetReserveInnerCoeff_continuous_dot
#print axioms generalStreetReserveMoment_eq_word_dot
#print axioms generalStreetFineWeight_good_dot
#print axioms generalStreetReserveMoment_bound_dot
#print axioms generalStreetPositiveWord_from_reserve_difference_dot
end Wigner.SupplementPV
