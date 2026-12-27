module
public import WignerSupplementOneParameterActualFlatSignedAmplitudeDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open MeasureTheory MeasureTheory.Measure Set Metric Filter Complex WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal BigOperators ComplexConjugate

section Group
variable {G : Type*} [Group G]

/-- Actual first fine reserve letter, in the very same scaling
and sign as the physical reserve motion. -/
def oneParamActualLiteralReserveAtomDot (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (t : ℝ) : G :=
  oneParamSignedLineFactorDot g (!flip,ρ*(τ*t))

def oneParamActualLiteralReserveSuffixDot (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (z : Fin 3→ℝ) : G :=
  oneParamSignedLineWordDot g (oneParamCoordinateWordTimesDot
    (oneParamCanonicalWordIndicesDot (oneParamIntrinsicReserveSuffixSignsDot flip))
    (oneParamIntrinsicReserveSuffixTimesDot τ ρ z))

theorem oneParamActualLiteralReserveSuffix_canonical_dot
    (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (z : Fin 3→ℝ) :
    oneParamActualLiteralReserveSuffixDot g τ ρ flip z=
      oneParamCanonicalPhysicalWordDot g (oneParamIntrinsicReserveSuffixSignsDot flip)
        (fun i=>oneParamIntrinsicReserveBlockRateDot τ ρ i.succ) z := by
  simp only [oneParamActualLiteralReserveSuffixDot,oneParamCanonicalPhysicalWordDot,
    oneParamIntrinsicReserveSuffixTimesDot,oneParamCoordinateWordTimesDot,
    oneParamCanonicalWordIndicesDot,List.map_ofFn,oneParamCanonicalScaleMap_apply_dot]

/-- Split the actual first reserve block into its first fine
letter and its three unchanged literal subsequent letters. -/
theorem oneParamActualLiteralReserveBlockWord_split_dot
    (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (z : Fin 3→ℝ) (t : ℝ) :
    oneParamActualLiteralReserveBlockWordDot g τ ρ flip (Fin.cons t z)=
      oneParamActualLiteralReserveAtomDot g τ ρ flip t*
        oneParamActualLiteralReserveSuffixDot g τ ρ flip z := by
  rw [oneParamActualLiteralReserveBlockWordDot,oneParamCanonicalPhysicalWord_prod_dot,
    List.ofFn_succ,List.prod_cons,oneParamActualLiteralReserveSuffix_canonical_dot,
    oneParamCanonicalPhysicalWord_prod_dot]
  simp only [Fin.cons_zero,Fin.cons_succ,oneParamIntrinsicReserveSuffixSignsDot]
  have hSign : oneParamIntrinsicReserveBlockSignDot flip (0:Fin 4)= !flip := by
    simp [oneParamIntrinsicReserveBlockSignDot]
  have hRate : oneParamIntrinsicReserveBlockRateDot τ ρ (0:Fin 4)=τ*ρ := by
    simp [oneParamIntrinsicReserveBlockRateDot]
  rw [hSign,hRate,oneParamActualLiteralReserveAtomDot,show τ*ρ*t=ρ*(τ*t) by ring]

/-- The true relative reserve translation, conjugated by exactly
the three fixed subsequent letters, turns the zero-argument
first letter into its actual time-s letter. All later inner
factors keep their original order. -/
theorem oneParamActualLiteralReserveMotion_test_dot
    (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (z : Fin 3→ℝ) (t s : ℝ) (W : G) :
    (oneParamActualLiteralReserveAtomDot g τ ρ flip 0*
      oneParamActualLiteralReserveSuffixDot g τ ρ flip z)*
      (oneParamActualLiteralReserveMotionDot g τ ρ flip z t s*W)=
      (oneParamActualLiteralReserveAtomDot g τ ρ flip (s*t)*
        oneParamActualLiteralReserveSuffixDot g τ ρ flip z)*W := by
  unfold oneParamActualLiteralReserveMotionDot oneParamActualReserveMotionDot
    oneParamActualLiteralReserveAtomDot oneParamActualLiteralReserveSuffixDot
  simp only [mul_zero]
  rw [show s*(τ*t)=τ*(s*t) by ring]
  group

end Group

section Coeff
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (g : ℝ→G) (hg : Continuous g) (τ ρ : ℝ)
  (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ)
include hg

theorem oneParamActualLiteralReserveAtom_continuous_dot :
    Continuous (oneParamActualLiteralReserveAtomDot g τ ρ flip) := by
  have h := oneParamSignedScaledFactor_continuous_dot g hg (!flip) (ρ*τ)
  simpa only [oneParamActualLiteralReserveAtomDot,mul_assoc] using! h

theorem oneParamActualLiteralReserveSuffix_continuous_dot :
    Continuous (oneParamActualLiteralReserveSuffixDot g τ ρ flip) := by
  have hEq : oneParamActualLiteralReserveSuffixDot g τ ρ flip=
      oneParamCanonicalPhysicalWordDot g (oneParamIntrinsicReserveSuffixSignsDot flip)
        (fun i=>oneParamIntrinsicReserveBlockRateDot τ ρ i.succ) :=
    funext (oneParamActualLiteralReserveSuffix_canonical_dot g τ ρ flip)
  rw [hEq]
  exact oneParamCanonicalPhysicalWord_continuous_dot g hg _ _

theorem oneParamActualLiteralReserveBlockWord_continuous_dot :
    Continuous (oneParamActualLiteralReserveBlockWordDot g τ ρ flip) :=
  oneParamCanonicalPhysicalWord_continuous_dot g hg _ _

theorem oneParamActualLiteralInnerWord_continuous_dot :
    Continuous (oneParamActualLiteralInnerWordDot g n τ ρ flip) :=
  oneParamCanonicalPhysicalWord_continuous_dot g hg _ _

/-- The literal inner coefficient as a function of the first fine
parameter and the other three fixed real reserve parameters. -/
def oneParamReserveInnerCoeffDot (f : G→ℂ) (z : Fin 3→ℝ) (t : ℝ) : ℂ :=
  ∫ x : Fin (n*4)→ℝ,oneParamReserveInnerWeightDot ψ χ flip n x *
    f ((oneParamActualLiteralReserveAtomDot g τ ρ flip t*
      oneParamActualLiteralReserveSuffixDot g τ ρ flip z)*oneParamActualLiteralInnerWordDot g n τ ρ flip x)

theorem oneParamReserveInnerCoeff_continuous_dot
    (hI : Integrable (oneParamReserveInnerWeightDot ψ χ flip n) volume)
    {f : G→ℂ} (hf : Continuous f) {L : ℝ} (hfB : ∀ a,‖f a‖≤L) :
    Continuous (fun zt : (Fin 3→ℝ)×ℝ=>oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f zt.1 zt.2) := by
  let a := oneParamReserveInnerWeightDot ψ χ flip n
  let F := fun (zt : (Fin 3→ℝ)×ℝ) (x : Fin (n*4)→ℝ)=>
    f ((oneParamActualLiteralReserveAtomDot g τ ρ flip zt.2*
      oneParamActualLiteralReserveSuffixDot g τ ρ flip zt.1)*oneParamActualLiteralInnerWordDot g n τ ρ flip x)
  have hF (zt : (Fin 3→ℝ)×ℝ) : Continuous (F zt) :=
    hf.comp (continuous_const.mul (oneParamActualLiteralInnerWord_continuous_dot g hg τ ρ flip n))
  have hFP (x : Fin (n*4)→ℝ) : Continuous (fun zt=>F zt x) := by
    have hA : Continuous (fun zt : (Fin 3→ℝ)×ℝ=>oneParamActualLiteralReserveAtomDot g τ ρ flip zt.2) :=
      (oneParamActualLiteralReserveAtom_continuous_dot g hg τ ρ flip).comp continuous_snd
    have hB : Continuous (fun zt : (Fin 3→ℝ)×ℝ=>oneParamActualLiteralReserveSuffixDot g τ ρ flip zt.1) :=
      (oneParamActualLiteralReserveSuffix_continuous_dot g hg τ ρ flip).comp continuous_fst
    exact hf.comp ((hA.mul hB).mul continuous_const)
  apply continuous_of_dominated (bound:=fun q=>L*‖a q‖)
  · intro zt
    exact hI.aestronglyMeasurable.mul (hF zt).aestronglyMeasurable
  · intro zt
    filter_upwards with q
    change ‖a q*F zt q‖≤L*‖a q‖
    rw [norm_mul,mul_comm L]
    exact mul_le_mul_of_nonneg_left (hfB _) (norm_nonneg _)
  · exact hI.norm.const_mul L
  · filter_upwards with q
    exact continuous_const.mul (hFP q)

omit hg
/-- Reexpress the actual coefficient at physical time s using
the very same normalized moving geometry. The shifted test is
left translated by the fixed initial reserve product and has
the same bound and continuity. -/
theorem oneParamReserveInnerCoeff_motion_dot 
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : ℝ→G) (τ ρ : ℝ) (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ) (f : G→ℂ)
    (z : Fin 3→ℝ) (t s : ℝ) :
    oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z (s*t)=
      ∫ x : Fin (n*4)→ℝ,oneParamReserveInnerWeightDot ψ χ flip n x *
        f ((oneParamActualLiteralReserveAtomDot g τ ρ flip 0*
          oneParamActualLiteralReserveSuffixDot g τ ρ flip z)*
          (oneParamActualLiteralReserveMotionDot g τ ρ flip z t s*
            oneParamActualLiteralInnerWordDot g n τ ρ flip x)) := by
  unfold oneParamReserveInnerCoeffDot
  apply integral_congr_ae
  filter_upwards with x
  rw [oneParamActualLiteralReserveMotion_test_dot]

def oneParamReserveMomentDot (f : G→ℂ) : ℂ :=
  ∫ z : Fin 3→ℝ,oneParamReserveSuffixWeightDot ψ χ flip z*
    (∫ t : ℝ,oneParamSignedScalarProfileDot (!flip) ψ t *
      oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z t)

include hg
/-- Only the first coordinate of the actual four-letter reserve
block is split off. The measure-preserving Fin successor
equivalence has no Jacobian, and the flat inner coordinates are
not reindexed. Genuine integrability justifies both Fubini
steps and swapping the two outside integrations. -/
theorem oneParamReserveMoment_eq_word_dot {A : ℝ} (hA : 1≤A)
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    {f : G→ℂ} (hf : Continuous f) {L : ℝ} (hfB : ∀ a,‖f a‖≤L) :
    oneParamReserveMomentDot g τ ρ ψ χ flip n f=
      ∫ pq : (Fin 4→ℝ)×(Fin (n*4)→ℝ),
        (oneParamReserveBlockWeightDot ψ χ flip pq.1*oneParamReserveInnerWeightDot ψ χ flip n pq.2) *
          f (oneParamActualLiteralReserveBlockWordDot g τ ρ flip pq.1*
            oneParamActualLiteralInnerWordDot g n τ ρ flip pq.2)
        ∂((volume : Measure (Fin 4→ℝ)).prod (volume : Measure (Fin (n*4)→ℝ))) := by
  let F := fun pq : (Fin 4→ℝ)×(Fin (n*4)→ℝ)=>
    (oneParamReserveBlockWeightDot ψ χ flip pq.1*oneParamReserveInnerWeightDot ψ χ flip n pq.2) *
      f (oneParamActualLiteralReserveBlockWordDot g τ ρ flip pq.1*
        oneParamActualLiteralInnerWordDot g n τ ρ flip pq.2)
  let e : ℝ×(Fin 3→ℝ)≃ᵐ(Fin 4→ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>ℝ) 0).symm
  let E : ((ℝ×(Fin 3→ℝ))×(Fin (n*4)→ℝ))≃ᵐ((Fin 4→ℝ)×(Fin (n*4)→ℝ)) :=
    e.prodCongr (MeasurableEquiv.refl _)
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) 0).symm
  have hE : MeasurePreserving E := he.prod (MeasurePreserving.id volume)
  have heCons (t : ℝ) (z : Fin 3→ℝ) : e (t,z)=Fin.cons t z := by
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk]
    rfl
  have hBlock : Integrable (oneParamReserveBlockWeightDot ψ χ flip) volume := by
    exact oneParamProductProfile_integrable_dot
      (fun b=>oneParamSignedScalarProfileDot (oneParamIntrinsicReserveBlockSignDot flip b)
        (oneParamReserveBlockProfileDot ψ χ b))
      (fun b=>oneParamSignedScalarProfile_good_dot (oneParamReserveBlockProfile_good_dot hψ hχ b) _)
  have hInner := (oneParamReserveInnerWeight_actual_budget_dot hA hψ hχ flip n).2.2.2.2.2
  have hW : Continuous (fun pq : (Fin 4→ℝ)×(Fin (n*4)→ℝ)=>
      f (oneParamActualLiteralReserveBlockWordDot g τ ρ flip pq.1*
        oneParamActualLiteralInnerWordDot g n τ ρ flip pq.2)) :=
    hf.comp (((oneParamActualLiteralReserveBlockWord_continuous_dot g hg τ ρ flip).comp continuous_fst).mul
      ((oneParamActualLiteralInnerWord_continuous_dot g hg τ ρ flip n).comp continuous_snd))
  have hI : Integrable F volume :=
    (hBlock.mul_prod hInner).mul_bdd hW.aestronglyMeasurable (ae_of_all _ (fun _=>hfB _))
  have hJ : Integrable (fun tq=>F (E tq)) volume :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hI
  have hFubini : (∫ pq,F pq)=
      ∫ z : Fin 3→ℝ,∫ t : ℝ,∫ x : Fin (n*4)→ℝ,F (e (t,z),x) := by
    calc
      _=∫ tq,F (E tq) := (hE.integral_comp' F).symm
      _=∫ tz : ℝ×(Fin 3→ℝ),∫ x : Fin (n*4)→ℝ,F (E (tz,x)) := integral_prod _ hJ
      _=∫ t : ℝ,∫ z : Fin 3→ℝ,∫ x : Fin (n*4)→ℝ,F (e (t,z),x) :=
        integral_prod _ hJ.integral_prod_left
      _=_ := integral_integral_swap hJ.integral_prod_left
  change oneParamReserveMomentDot g τ ρ ψ χ flip n f=∫ pq,F pq
  rw [hFubini]
  have hSplit (z : Fin 3→ℝ) (t : ℝ) :
      (∫ x : Fin (n*4)→ℝ,F (e (t,z),x))=
      oneParamReserveSuffixWeightDot ψ χ flip z*
        (oneParamSignedScalarProfileDot (!flip) ψ t*
          oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z t) := by
    unfold oneParamReserveInnerCoeffDot
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [F,heCons,oneParamReserveBlockWeight_split_dot,oneParamActualLiteralReserveBlockWord_split_dot]
    ring
  unfold oneParamReserveMomentDot
  simp_rw [hSplit,integral_const_mul]

end Coeff

#check oneParamActualLiteralReserveAtomDot
#print axioms oneParamActualLiteralReserveAtomDot
#check oneParamActualLiteralReserveSuffixDot
#print axioms oneParamActualLiteralReserveSuffixDot
#check oneParamActualLiteralReserveSuffix_canonical_dot
#print axioms oneParamActualLiteralReserveSuffix_canonical_dot
#check oneParamActualLiteralReserveBlockWord_split_dot
#print axioms oneParamActualLiteralReserveBlockWord_split_dot
#check oneParamActualLiteralReserveMotion_test_dot
#print axioms oneParamActualLiteralReserveMotion_test_dot
#check oneParamActualLiteralReserveAtom_continuous_dot
#print axioms oneParamActualLiteralReserveAtom_continuous_dot
#check oneParamActualLiteralReserveSuffix_continuous_dot
#print axioms oneParamActualLiteralReserveSuffix_continuous_dot
#check oneParamActualLiteralReserveBlockWord_continuous_dot
#print axioms oneParamActualLiteralReserveBlockWord_continuous_dot
#check oneParamActualLiteralInnerWord_continuous_dot
#print axioms oneParamActualLiteralInnerWord_continuous_dot
#check oneParamReserveInnerCoeffDot
#print axioms oneParamReserveInnerCoeffDot
#check oneParamReserveInnerCoeff_continuous_dot
#print axioms oneParamReserveInnerCoeff_continuous_dot
#check oneParamReserveInnerCoeff_motion_dot
#print axioms oneParamReserveInnerCoeff_motion_dot
#check oneParamReserveMomentDot
#print axioms oneParamReserveMomentDot
#check oneParamReserveMoment_eq_word_dot
#print axioms oneParamReserveMoment_eq_word_dot

end Wigner.Supplement51.Parametric
