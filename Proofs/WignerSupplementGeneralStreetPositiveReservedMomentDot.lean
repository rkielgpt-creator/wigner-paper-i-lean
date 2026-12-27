module
public import WignerSupplementGeneralStreetFineWordReceiverDot
public import WignerSteinStreetActualBlockKernelDot

@[expose] public section

/-! Actual general right-Haar signed four-factor positive word,
with the first block reserved and an arbitrary number of untouched
independent four-factor blocks. Inversion means group inversion
and additive central negation, never parameter reflection. The
positive operator power is identified with the literal scalar word
moment by native ordered vectorwise Fubini. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory MeasureTheory.Measure Complex Set
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators

section Group
variable {G : Type*} [Group G]

def generalStreetGroupOneDot : GeneralStreetSpaceDot G := (1,0)
def generalStreetGroupMulDot (a b : GeneralStreetSpaceDot G) : GeneralStreetSpaceDot G :=
  (a.1*b.1,a.2+b.2)
def generalStreetGroupInvDot (a : GeneralStreetSpaceDot G) : GeneralStreetSpaceDot G :=
  (a.1⁻¹,-a.2)

theorem generalStreetGroup_assoc_dot (a b c : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot (generalStreetGroupMulDot a b) c =
      generalStreetGroupMulDot a (generalStreetGroupMulDot b c) := by
  simp [generalStreetGroupMulDot,mul_assoc,add_assoc]

theorem generalStreetGroup_mulOne_dot (a : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot a generalStreetGroupOneDot = a := by
  simp [generalStreetGroupMulDot,generalStreetGroupOneDot]

theorem generalStreetGroup_oneMul_dot (a : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot generalStreetGroupOneDot a = a := by
  simp [generalStreetGroupMulDot,generalStreetGroupOneDot]

theorem generalStreetGroup_mulInv_dot (a : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot a (generalStreetGroupInvDot a) = generalStreetGroupOneDot := by
  simp [generalStreetGroupMulDot,generalStreetGroupInvDot,generalStreetGroupOneDot]

theorem generalStreetGroup_invMul_dot (a : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot (generalStreetGroupInvDot a) a = generalStreetGroupOneDot := by
  simp [generalStreetGroupMulDot,generalStreetGroupInvDot,generalStreetGroupOneDot]

def generalStreetOrderedGroupDot : (n : ℕ) → (Fin n → GeneralStreetSpaceDot G) →
    GeneralStreetSpaceDot G :=
  Nat.rec (motive:=fun n=>(Fin n→GeneralStreetSpaceDot G)→GeneralStreetSpaceDot G)
    (fun _ => generalStreetGroupOneDot)
    (fun _ rec a => generalStreetGroupMulDot (a 0) (rec (fun i=>a i.succ)))

end Group

section RightAction
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]

section
omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsFiniteMeasureOnCompacts ν]

theorem generalStreetRightAction_apply_dot (a : GeneralStreetSpaceDot G) (x : GeneralStreetL2Dot ν) :
    generalStreetRightActionDot ν a x =
      Lp.compMeasurePreserving (generalStreetTranslateDot a) (generalStreetTranslate_preserves_dot ν a) x :=
  rfl

theorem generalStreetRightAction_inner_dot (a : GeneralStreetSpaceDot G)
    (x y : GeneralStreetL2Dot ν) :
    ⟪generalStreetRightActionDot ν a x,generalStreetRightActionDot ν a y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (generalStreetTranslateDot a)
    (generalStreetTranslate_preserves_dot ν a)).inner_map_map x y

theorem generalStreetRightAction_one_dot (x : GeneralStreetL2Dot ν) :
    generalStreetRightActionDot ν generalStreetGroupOneDot x = x := by
  have he : generalStreetTranslateDot (generalStreetGroupOneDot : GeneralStreetSpaceDot G)=id := by
    funext z
    simp [generalStreetTranslateDot,generalStreetGroupOneDot]
  simpa only [generalStreetRightAction_apply_dot,he] using Lp.compMeasurePreserving_id_apply x

theorem generalStreetRightAction_mul_dot (a b : GeneralStreetSpaceDot G) (x : GeneralStreetL2Dot ν) :
    generalStreetRightActionDot ν (generalStreetGroupMulDot a b) x =
      generalStreetRightActionDot ν a (generalStreetRightActionDot ν b x) := by
  have he : generalStreetTranslateDot (generalStreetGroupMulDot a b) =
      generalStreetTranslateDot b ∘ generalStreetTranslateDot a := by
    funext z
    simp [generalStreetTranslateDot,generalStreetGroupMulDot,mul_assoc,add_assoc]
  simpa only [generalStreetRightAction_apply_dot,he] using
    Lp.compMeasurePreserving_comp_apply x
      (generalStreetTranslate_preserves_dot ν b) (generalStreetTranslate_preserves_dot ν a)

theorem generalStreetRightAction_adjoint_dot (a : GeneralStreetSpaceDot G) :
    (generalStreetRightActionDot ν a).adjoint =
      generalStreetRightActionDot ν (generalStreetGroupInvDot a) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  have he : generalStreetRightActionDot ν a
      (generalStreetRightActionDot ν (generalStreetGroupInvDot a) f)=f := by
    rw [←generalStreetRightAction_mul_dot,generalStreetGroup_mulInv_dot,generalStreetRightAction_one_dot]
  calc
    _ = ⟪generalStreetRightActionDot ν a (generalStreetRightActionDot ν (generalStreetGroupInvDot a) f),
      generalStreetRightActionDot ν a x⟫_ℂ := congrArg (fun v=>⟪v,generalStreetRightActionDot ν a x⟫_ℂ) he.symm
    _ = _ := generalStreetRightAction_inner_dot ν a _ _

end

/-- The scalar test used in all literal word integrals is the true
right regular L² matrix coefficient. It is continuous and bounded
by the product of vector norms, without smooth-vector assumptions. -/
def generalStreetCoefficientDot (v x : GeneralStreetL2Dot ν)
    (a : GeneralStreetSpaceDot G) : ℂ := ⟪v,generalStreetRightActionDot ν a x⟫_ℂ

theorem generalStreetCoefficient_continuous_dot (v x : GeneralStreetL2Dot ν) :
    Continuous (generalStreetCoefficientDot ν v x) :=
  continuous_const.inner (generalStreetRightAction_continuous_dot ν x)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsFiniteMeasureOnCompacts ν] in
theorem generalStreetCoefficient_bound_dot (v x : GeneralStreetL2Dot ν)
    (a : GeneralStreetSpaceDot G) :
    ‖generalStreetCoefficientDot ν v x a‖ ≤ ‖v‖*‖x‖ := by
  unfold generalStreetCoefficientDot
  apply (norm_inner_le_norm _ _).trans
  rw [show ‖generalStreetRightActionDot ν a x‖=‖x‖ from
    rawRightAction_norm_dot (generalStreetRightMeasureDot ν) generalStreetTranslateDot
      (generalStreetTranslate_preserves_dot ν) a x]

end RightAction

section SignedAtom
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]
  (g : ℝ×ℝ → G) (hg : Continuous g) (r : ℝ) (ψ χ : MaskIndex → ℝ→ℂ) {A : ℝ}

def generalStreetSignedGroupDot (inverse : Bool) (i : MaskIndex) (p : ℝ×ℝ) :
    GeneralStreetSpaceDot G :=
  if inverse then generalStreetGroupInvDot (generalStreetAtomGroupDot g r i p)
  else generalStreetAtomGroupDot g r i p

def generalStreetSignedWeightDot (inverse : Bool) (i : MaskIndex) (p : ℝ×ℝ) : ℂ :=
  if inverse then conj (maskWeight ψ χ 0 0 r i p) else maskWeight ψ χ 0 0 r i p

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
include hg in
theorem generalStreetSignedGroup_continuous_dot (inverse : Bool) (i : MaskIndex) :
    Continuous (generalStreetSignedGroupDot g r inverse i) := by
  have h := generalStreetAtomGroup_continuous_dot g hg r i
  cases inverse
  · exact h
  · exact h.fst.inv.prodMk h.snd.neg

def generalStreetSignedKernelDot (inverse : Bool) (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) :
    VectorKernelDot (volume.prod volume : Measure (ℝ×ℝ)) (GeneralStreetL2Dot ν) where
  weight := generalStreetSignedWeightDot r ψ χ inverse i
  action p := generalStreetRightActionDot ν (generalStreetSignedGroupDot g r inverse i p)
  integrable_weight := by
    cases inverse
    · exact maskWeight_integrable hψ hχ 0 0 r
    · exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (maskWeight_integrable hψ hχ 0 0 r)
  stronglyMeasurable_apply x := ((generalStreetRightAction_continuous_dot ν x).comp
    (generalStreetSignedGroup_continuous_dot g hg r inverse i)).aestronglyMeasurable
  contractive p x := (rawRightAction_norm_dot (generalStreetRightMeasureDot ν) generalStreetTranslateDot
    (generalStreetTranslate_preserves_dot ν) (generalStreetSignedGroupDot g r inverse i p) x).le

theorem generalStreetSignedKernel_continuous_dot (inverse : Bool) (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) (x : GeneralStreetL2Dot ν) :
    Continuous (fun p => (generalStreetSignedKernelDot ν g hg r ψ χ inverse i hψ hχ).action p x) :=
  (generalStreetRightAction_continuous_dot ν x).comp
    (generalStreetSignedGroup_continuous_dot g hg r inverse i)

theorem generalStreetSignedKernel_integrated_dot (inverse : Bool) (i : MaskIndex)
    (hψ : LocalBump (ψ i) A) (hχ : LocalBump (χ i) A) :
    integratedKernelDot (generalStreetSignedKernelDot ν g hg r ψ χ inverse i hψ hχ) =
      if inverse then (generalStreetAtomDot ν g hg r ψ χ i hψ hχ).adjoint
      else generalStreetAtomDot ν g hg r ψ χ i hψ hχ := by
  cases inverse
  · rfl
  · let K := generalStreetAtomKernelDot ν g hg r ψ χ i hψ hχ
    let L := generalStreetSignedKernelDot ν g hg r ψ χ true i hψ hχ
    have hAdj (p : ℝ×ℝ) : (K.action p).adjoint = L.action p :=
      generalStreetRightAction_adjoint_dot ν (generalStreetAtomGroupDot g r i p)
    have hM (x : GeneralStreetL2Dot ν) : AEStronglyMeasurable
        (fun p=>(K.action p).adjoint x) (volume.prod volume) := by
      simp only [hAdj]
      exact L.stronglyMeasurable_apply x
    have hC (p : ℝ×ℝ) (x : GeneralStreetL2Dot ν) : ‖(K.action p).adjoint x‖≤‖x‖ := by
      rw [hAdj]
      exact L.contractive p x
    change integratedKernelDot L=(integratedKernelDot K).adjoint
    rw [integratedKernel_adjoint_dot K hM hC]
    apply ContinuousLinearMap.ext
    intro x
    rw [integratedKernel_apply_dot,integratedKernel_apply_dot]
    apply integral_congr_ae
    filter_upwards with p
    change conj (K.weight p) • L.action p x = conj (K.weight p) • (K.action p).adjoint x
    rw [hAdj]

end SignedAtom

section Words
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [SigmaFinite ν] [IsMulRightInvariant ν] [IsFiniteMeasureOnCompacts ν]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [IsFiniteMeasureOnCompacts ν] in
theorem generalStreetOrderedKernel_action_dot {P : Type*} [MeasurableSpace P]
    [TopologicalSpace P] [BorelSpace P] [SecondCountableTopology P] {τ : Measure P}
    (n : ℕ) (K : Fin n→VectorKernelDot τ (GeneralStreetL2Dot ν))
    (G : Fin n→P→GeneralStreetSpaceDot G)
    (hG : ∀ i p,(K i).action p=generalStreetRightActionDot ν (G i p))
    (p : Fin n→P) (x : GeneralStreetL2Dot ν) :
    orderedKernelActionDot n K p x = generalStreetRightActionDot ν
      (generalStreetOrderedGroupDot n (fun i => G i (p i))) x := by
  induction n generalizing x with
  | zero => simp [orderedKernelActionDot,generalStreetOrderedGroupDot,generalStreetRightAction_one_dot]
  | succ n ih =>
    change (K 0).action (p 0)
      (orderedKernelActionDot n (fun i=>K i.succ) (fun i=>p i.succ) x)=_
    rw [hG,ih (fun i=>K i.succ) (fun i=>G i.succ) (fun i p=>hG _ _) (fun i=>p i.succ),
      ←generalStreetRightAction_mul_dot]
    rfl

abbrev GeneralStreetAtomParamDot := ℝ×ℝ
abbrev GeneralStreetBlockParamDot := Fin 4→GeneralStreetAtomParamDot

abbrev generalStreetAtomMeasureDot : Measure GeneralStreetAtomParamDot := volume.prod volume
abbrev generalStreetBlockMeasureDot : Measure GeneralStreetBlockParamDot :=
  Measure.pi (fun _ : Fin 4 => generalStreetAtomMeasureDot)

variable (g : ℝ×ℝ→G) (hg : Continuous g) (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) {A : ℝ}
  (i j : MaskIndex) (hψi : LocalBump (ψ i) A) (hχi : LocalBump (χ i) A)
  (hψj : LocalBump (ψ j) A) (hχj : LocalBump (χ j) A) (flip : Bool)

def generalStreetBlockFamilyDot : Fin 4→
    VectorKernelDot generalStreetAtomMeasureDot (GeneralStreetL2Dot ν) :=
  ![generalStreetSignedKernelDot ν g hg r ψ χ (!flip) i hψi hχi,
    generalStreetSignedKernelDot ν g hg r ψ χ flip j hψj hχj,
    generalStreetSignedKernelDot ν g hg r ψ χ (!flip) j hψj hχj,
    generalStreetSignedKernelDot ν g hg r ψ χ flip i hψi hχi]

def generalStreetBlockGroupFamilyDot : Fin 4→GeneralStreetAtomParamDot→GeneralStreetSpaceDot G :=
  ![generalStreetSignedGroupDot g r (!flip) i,generalStreetSignedGroupDot g r flip j,
    generalStreetSignedGroupDot g r (!flip) j,generalStreetSignedGroupDot g r flip i]

theorem generalStreetBlockFamily_continuous_dot (k : Fin 4) (x : GeneralStreetL2Dot ν) :
    Continuous (fun p=>(generalStreetBlockFamilyDot ν g hg r ψ χ i j hψi hχi hψj hχj flip k).action p x) := by
  fin_cases k
  · exact generalStreetSignedKernel_continuous_dot ν g hg r ψ χ (!flip) i hψi hχi x
  · exact generalStreetSignedKernel_continuous_dot ν g hg r ψ χ flip j hψj hχj x
  · exact generalStreetSignedKernel_continuous_dot ν g hg r ψ χ (!flip) j hψj hχj x
  · exact generalStreetSignedKernel_continuous_dot ν g hg r ψ χ flip i hψi hχi x

theorem generalStreetBlockFamily_action_dot (k : Fin 4) (p : GeneralStreetAtomParamDot) :
    (generalStreetBlockFamilyDot ν g hg r ψ χ i j hψi hχi hψj hχj flip k).action p =
      generalStreetRightActionDot ν (generalStreetBlockGroupFamilyDot g r i j flip k p) := by
  fin_cases k <;> rfl

def generalStreetBlockWordDot (p : GeneralStreetBlockParamDot) : GeneralStreetSpaceDot G :=
  generalStreetOrderedGroupDot 4 (fun k => generalStreetBlockGroupFamilyDot g r i j flip k (p k))

def generalStreetBlockKernelDot : VectorKernelDot generalStreetBlockMeasureDot (GeneralStreetL2Dot ν) :=
  orderedVectorKernelDot 4 (generalStreetBlockFamilyDot ν g hg r ψ χ i j hψi hχi hψj hχj flip)
    (generalStreetBlockFamily_continuous_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip)

def generalStreetBlockWeightDot (p : GeneralStreetBlockParamDot) : ℂ :=
  generalStreetSignedWeightDot r ψ χ (!flip) i (p 0)*generalStreetSignedWeightDot r ψ χ flip j (p 1)*
    generalStreetSignedWeightDot r ψ χ (!flip) j (p 2)*generalStreetSignedWeightDot r ψ χ flip i (p 3)

theorem generalStreetBlockKernel_weight_dot (p : GeneralStreetBlockParamDot) :
    (generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip).weight p =
      generalStreetBlockWeightDot r ψ χ i j flip p := by
  simp [generalStreetBlockKernelDot,orderedVectorKernelDot,Fin.prod_univ_four,
    generalStreetBlockFamilyDot,generalStreetBlockWeightDot,generalStreetSignedKernelDot,mul_assoc]

theorem generalStreetBlockKernel_action_dot (p : GeneralStreetBlockParamDot) (x : GeneralStreetL2Dot ν) :
    (generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip).action p x =
      generalStreetRightActionDot ν (generalStreetBlockWordDot g r i j flip p) x :=
  generalStreetOrderedKernel_action_dot ν 4
    (generalStreetBlockFamilyDot ν g hg r ψ χ i j hψi hχi hψj hχj flip)
    (generalStreetBlockGroupFamilyDot g r i j flip)
    (generalStreetBlockFamily_action_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip) p x

theorem generalStreetBlockKernel_continuous_dot (x : GeneralStreetL2Dot ν) :
    Continuous (fun p=>(generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip).action p x) :=
  orderedKernelAction_continuous_dot 4 _
    (generalStreetBlockFamily_continuous_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip) x

theorem generalStreetBlockKernel_integrated_dot :
    let T := generalStreetAtomDot ν g hg r ψ χ i hψi hχi
    let U := generalStreetAtomDot ν g hg r ψ χ j hψj hχj
    let P := generalAOSignedPairDot flip T U
    integratedKernelDot (generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip) =
      P*star P := by
  dsimp only
  rw [generalStreetBlockKernelDot,integratedOrderedKernel_eq_dot]
  simp only [orderedIntegratedKernelDot,generalStreetBlockFamilyDot]
  change integratedKernelDot (generalStreetSignedKernelDot ν g hg r ψ χ (!flip) i hψi hχi) *
    (integratedKernelDot (generalStreetSignedKernelDot ν g hg r ψ χ flip j hψj hχj) *
      (integratedKernelDot (generalStreetSignedKernelDot ν g hg r ψ χ (!flip) j hψj hχj) *
        integratedKernelDot (generalStreetSignedKernelDot ν g hg r ψ χ flip i hψi hχi))) = _
  simp only [generalStreetSignedKernel_integrated_dot]
  cases flip <;> simp [generalAOSignedPairDot,star_mul,ContinuousLinearMap.star_eq_adjoint,mul_assoc]

/-- Genuine independent repeated smoothing blocks. N may be any
natural number; the eventual positive word uses N+1 with one reserve. -/
def generalStreetInnerKernelDot (N : ℕ) :
    VectorKernelDot (Measure.pi (fun _ : Fin N=>generalStreetBlockMeasureDot))
      (GeneralStreetL2Dot ν) :=
  orderedVectorKernelDot N
    (fun _=>generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip)
    (fun _=>generalStreetBlockKernel_continuous_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip)

def generalStreetInnerWordDot (N : ℕ) (p : Fin N→GeneralStreetBlockParamDot) :
    GeneralStreetSpaceDot G :=
  generalStreetOrderedGroupDot N (fun k=>generalStreetBlockWordDot g r i j flip (p k))

def generalStreetInnerWeightDot (N : ℕ) (p : Fin N→GeneralStreetBlockParamDot) : ℂ :=
  ∏ k, generalStreetBlockWeightDot r ψ χ i j flip (p k)

theorem generalStreetInnerKernel_weight_dot (N : ℕ) (p : Fin N→GeneralStreetBlockParamDot) :
    (generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N).weight p =
      generalStreetInnerWeightDot r ψ χ i j flip N p := by
  simp only [generalStreetInnerKernelDot,orderedVectorKernelDot,generalStreetInnerWeightDot,
    generalStreetBlockKernel_weight_dot]

theorem generalStreetInnerKernel_action_dot (N : ℕ) (p : Fin N→GeneralStreetBlockParamDot)
    (x : GeneralStreetL2Dot ν) :
    (generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N).action p x =
      generalStreetRightActionDot ν (generalStreetInnerWordDot g r i j flip N p) x := by
  exact generalStreetOrderedKernel_action_dot ν N
    (fun _=>generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip)
    (fun _=>generalStreetBlockWordDot g r i j flip)
    (fun _ q => ContinuousLinearMap.ext (fun x=>generalStreetBlockKernel_action_dot ν g hg r ψ χ
      i j hψi hχi hψj hχj flip q x)) p x

theorem generalStreetInnerKernel_continuous_dot (N : ℕ) (x : GeneralStreetL2Dot ν) :
    Continuous (fun p=>(generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N).action p x) :=
  orderedKernelAction_continuous_dot N _
    (fun _=>generalStreetBlockKernel_continuous_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip) x

/-- Exact positive operator moment, with literal first block and
unmodified independent inner word. The product measure is explicit,
and the order of multiplication is the right translation order. -/
theorem generalStreetPositive_reserved_moment_dot (N : ℕ) (v x : GeneralStreetL2Dot ν) :
    let T := generalStreetAtomDot ν g hg r ψ χ i hψi hχi
    let U := generalStreetAtomDot ν g hg r ψ χ j hψj hχj
    let P := generalAOSignedPairDot flip T U
    ⟪v,((P*star P)^(N+1)) x⟫_ℂ =
      ∫ pq : GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot),
        (generalStreetBlockWeightDot r ψ χ i j flip pq.1 *
          generalStreetInnerWeightDot r ψ χ i j flip N pq.2) *
          generalStreetCoefficientDot ν v x (generalStreetGroupMulDot
            (generalStreetBlockWordDot g r i j flip pq.1)
            (generalStreetInnerWordDot g r i j flip N pq.2))
        ∂(generalStreetBlockMeasureDot.prod (Measure.pi (fun _ : Fin N=>generalStreetBlockMeasureDot))) := by
  dsimp only
  let B := generalStreetBlockKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip
  let W := generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N
  have hStrong (y : GeneralStreetL2Dot ν) : AEStronglyMeasurable
      (fun pq : GeneralStreetBlockParamDot×(Fin N→GeneralStreetBlockParamDot) =>
        B.action pq.1 (W.action pq.2 y))
      (generalStreetBlockMeasureDot.prod (Measure.pi (fun _ : Fin N=>generalStreetBlockMeasureDot))) :=
    ((contractiveFamily_continuous_eval_dot B.action
      (generalStreetBlockKernel_continuous_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip) B.contractive).comp
      (continuous_fst.prodMk ((generalStreetInnerKernel_continuous_dot ν g hg r ψ χ
        i j hψi hχi hψj hχj flip N y).comp continuous_snd))).aestronglyMeasurable
  have hB := generalStreetBlockKernel_integrated_dot ν g hg r ψ χ i j hψi hχi hψj hχj flip
  have hW : integratedKernelDot W=(integratedKernelDot B)^N := by
    change integratedKernelDot (generalStreetInnerKernelDot ν g hg r ψ χ i j hψi hχi hψj hχj flip N)=_
    rw [generalStreetInnerKernelDot,integratedOrderedKernel_eq_dot,orderedIntegratedKernel_const_dot]
  rw [←hB,show (integratedKernelDot B)^(N+1)=
      integratedKernelDot B*integratedKernelDot W by rw [hW,pow_succ']]
  change ⟪v,integratedKernelDot B (integratedKernelDot W x)⟫_ℂ=_
  rw [integratedKernel_prod_inner_dot B W hStrong]
  apply integral_congr_ae
  filter_upwards with pq
  change (B.weight pq.1*W.weight pq.2)*⟪v,B.action pq.1 (W.action pq.2 x)⟫_ℂ=_
  rw [generalStreetBlockKernel_weight_dot,generalStreetInnerKernel_weight_dot,
    generalStreetBlockKernel_action_dot,generalStreetInnerKernel_action_dot,
    ←generalStreetRightAction_mul_dot]
  rfl

end Words

#print axioms generalStreetGroup_assoc_dot
#print axioms generalStreetGroup_mulOne_dot
#print axioms generalStreetGroup_oneMul_dot
#print axioms generalStreetGroup_mulInv_dot
#print axioms generalStreetGroup_invMul_dot
#print axioms generalStreetRightAction_apply_dot
#print axioms generalStreetRightAction_inner_dot
#print axioms generalStreetRightAction_one_dot
#print axioms generalStreetRightAction_mul_dot
#print axioms generalStreetRightAction_adjoint_dot
#print axioms generalStreetCoefficient_continuous_dot
#print axioms generalStreetCoefficient_bound_dot
#print axioms generalStreetSignedGroup_continuous_dot
#print axioms generalStreetSignedKernel_continuous_dot
#print axioms generalStreetSignedKernel_integrated_dot
#print axioms generalStreetOrderedKernel_action_dot
#print axioms generalStreetBlockFamily_continuous_dot
#print axioms generalStreetBlockFamily_action_dot
#print axioms generalStreetBlockKernel_weight_dot
#print axioms generalStreetBlockKernel_action_dot
#print axioms generalStreetBlockKernel_continuous_dot
#print axioms generalStreetBlockKernel_integrated_dot
#print axioms generalStreetInnerKernel_weight_dot
#print axioms generalStreetInnerKernel_action_dot
#print axioms generalStreetInnerKernel_continuous_dot
#print axioms generalStreetPositive_reserved_moment_dot
end Wigner.SupplementPV
