module
public import WignerSupplementOneParameterStrongUnitarySignedAtomDot
public import WignerSupplementGeneralFineAxisCotlarReceiverDot
public import WignerSteinStreetActualBlockKernelDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open MeasureTheory Filter Set Matrix Complex WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators

section Ordered
variable {H G P : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace P]
  [TopologicalSpace P] [BorelSpace P] [SecondCountableTopology P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure P}

/-- Native ordered integrated Hilbert kernel is precisely the
chronological product of its integrated atoms. -/
theorem oneParamOrderedIntegratedKernel_list_prod_dot
    {H P : Type*} [MeasurableSpace P]
    [TopologicalSpace P] [BorelSpace P] [SecondCountableTopology P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure P}
    (n : ℕ) (K : Fin n→VectorKernelDot μ H) :
    orderedIntegratedKernelDot n K=(List.ofFn fun i=>integratedKernelDot (K i)).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change integratedKernelDot (K 0)*orderedIntegratedKernelDot n (fun i=>K i.succ)=
      integratedKernelDot (K 0)*(List.ofFn fun i=>integratedKernelDot (K i.succ)).prod
    rw [ih]

/-- The actual ordered vector action is the action of the true
ordered group product. -/
theorem oneParamOrderedKernelAction_list_prod_dot
    {H G P : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace P]
    [TopologicalSpace P] [BorelSpace P] [SecondCountableTopology P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure P}
    (U : OneParamStrongUnitaryActionDot G H)
    (n : ℕ) (K : Fin n→VectorKernelDot μ H) (a : Fin n→P→G)
    (hA : ∀ i p,(K i).action p=U.act (a i p)) (p : Fin n→P) (x : H) :
    orderedKernelActionDot n K p x=
      U.act (List.ofFn (fun i=>a i (p i))).prod x := by
  induction n generalizing x with
  | zero => simp [orderedKernelActionDot,U.one]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    change (K 0).action (p 0)
      (orderedKernelActionDot n (fun i=>K i.succ) (fun i=>p i.succ) x)=_
    rw [hA,ih (fun i=>K i.succ) (fun i=>a i.succ)
      (fun i p=>hA i.succ p) (fun i=>p i.succ),←U.mul]

end Ordered

/-- The previously constructed canonical signed physical word is
exactly the ordered list of its literal signed group elements. -/
theorem oneParamCanonicalPhysicalWord_prod_dot {G : Type*} [Group G] {M : ℕ}
    (g : ℝ→G) (b : Fin M→Bool) (d x : Fin M→ℝ) :
    oneParamCanonicalPhysicalWordDot g b d x=
      (List.ofFn fun i=>oneParamSignedLineFactorDot g (b i,d i*x i)).prod := by
  have h := oneParamIntrinsicSignedWord_map_prod_eq_dot g
    (List.ofFn (fun i : Fin M=>i)) (fun i=>(b i,d i*x i))
  simp only [List.map_ofFn,Function.comp_def] at h
  simpa only [oneParamCanonicalPhysicalWordDot,oneParamCoordinateWordTimesDot,
    oneParamCanonicalWordIndicesDot,List.map_ofFn,oneParamCanonicalScaleMap_apply_dot] using! h.symm

/-- Fine profile occupies first and last slots. The middle two
are the other, coarser profile. Both sign patterns are kept. -/
def oneParamReserveBlockProfileDot (ψ χ : ℝ→ℂ) (b : Fin 4) : ℝ→ℂ :=
  if b=0 ∨ b=3 then ψ else χ

theorem oneParamReserveBlockProfile_integrable_dot {ψ χ : ℝ→ℂ}
    (hψ : Integrable ψ volume) (hχ : Integrable χ volume) (b : Fin 4) :
    Integrable (oneParamReserveBlockProfileDot ψ χ b) volume := by
  unfold oneParamReserveBlockProfileDot
  split
  · exact hψ
  · exact hχ

theorem oneParamReserveBlockProfile_good_dot {A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    (b : Fin 4) :
    ScalarCancellationProfileDot 3 A (oneParamReserveBlockProfileDot ψ χ b) := by
  unfold oneParamReserveBlockProfileDot
  split
  · exact hψ
  · exact hχ

def oneParamReserveBlockWeightDot (ψ χ : ℝ→ℂ) (flip : Bool) (p : Fin 4→ℝ) : ℂ :=
  ∏ b : Fin 4,oneParamSignedScalarProfileDot (oneParamIntrinsicReserveBlockSignDot flip b)
    (oneParamReserveBlockProfileDot ψ χ b) (p b)

def oneParamReserveInnerWeightDot (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ) (p : Fin (n*4)→ℝ) : ℂ :=
  ∏ k : Fin (n*4),oneParamSignedScalarProfileDot (oneParamIntrinsicReserveSignsDot n flip k)
    (oneParamReserveBlockProfileDot ψ χ
      ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k).2) (p k)

/-- One literal four-slot physical block (true positive means
the original curve, false means its actual group inverse). -/
def oneParamActualLiteralReserveBlockWordDot {G : Type*} [Group G]
    (g : ℝ→G) (τ ρ : ℝ) (flip : Bool) (p : Fin 4→ℝ) : G :=
  oneParamCanonicalPhysicalWordDot g (oneParamIntrinsicReserveBlockSignDot flip)
    (oneParamIntrinsicReserveBlockRateDot τ ρ) p

section Kernel
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : OneParamStrongUnitaryActionDot G H) (g : ℝ→G) (hg : Continuous g)
  (τ ρ : ℝ) (ψ χ : ℝ→ℂ) (hψ : Integrable ψ volume) (hχ : Integrable χ volume)
  (flip : Bool)

def oneParamReserveBlockKernelFamilyDot (b : Fin 4) : VectorKernelDot (volume : Measure ℝ) H :=
  oneParamSignedUnitaryAtomKernelDot U g hg (oneParamIntrinsicReserveBlockSignDot flip b)
    (oneParamIntrinsicReserveBlockRateDot τ ρ b) (oneParamReserveBlockProfileDot ψ χ b)
    (oneParamReserveBlockProfile_integrable_dot hψ hχ b)

theorem oneParamReserveBlockKernelFamily_continuous_dot (b : Fin 4) (x : H) :
    Continuous (fun t=>(oneParamReserveBlockKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip b).action t x) :=
  oneParamSignedUnitaryAtomKernel_continuous_dot U g hg _ _ _ _ x

def oneParamReserveBlockKernelDot : VectorKernelDot (volume : Measure (Fin 4→ℝ)) H :=
  orderedVectorKernelDot 4 (oneParamReserveBlockKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip)
    (oneParamReserveBlockKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip)

theorem oneParamReserveBlockKernel_weight_dot (p : Fin 4→ℝ) :
    (oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip).weight p=
      oneParamReserveBlockWeightDot ψ χ flip p :=
  rfl

theorem oneParamReserveBlockKernel_action_dot (p : Fin 4→ℝ) (x : H) :
    (oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip).action p x=
      U.act (oneParamActualLiteralReserveBlockWordDot g τ ρ flip p) x := by
  rw [oneParamActualLiteralReserveBlockWordDot,oneParamCanonicalPhysicalWord_prod_dot]
  exact oneParamOrderedKernelAction_list_prod_dot U 4
    (oneParamReserveBlockKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip)
    (fun b t=>oneParamSignedLineFactorDot g
      (oneParamIntrinsicReserveBlockSignDot flip b,oneParamIntrinsicReserveBlockRateDot τ ρ b*t))
    (fun _ _=>rfl) p x

theorem oneParamReserveBlockKernel_continuous_dot (x : H) :
    Continuous (fun p=>(oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip).action p x) :=
  orderedKernelAction_continuous_dot 4 _
    (oneParamReserveBlockKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip) x

/-- Both exact alternating positive words. The intrinsic sign
uses true=positive; the generic Cotlar pair uses the opposite
flip label, hence the explicit !flip here. -/
theorem oneParamReserveBlockKernel_integrated_dot :
    let T := oneParamUnitaryAtomDot U g hg (τ*ρ) ψ hψ
    let S := oneParamUnitaryAtomDot U g hg τ χ hχ
    let P := generalAOSignedPairDot (!flip) T S
    integratedKernelDot (oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip)=P*star P := by
  dsimp only
  rw [oneParamReserveBlockKernelDot,integratedOrderedKernel_eq_dot,
    oneParamOrderedIntegratedKernel_list_prod_dot]
  cases flip <;>
    simp [List.ofFn_succ,oneParamReserveBlockKernelFamilyDot,oneParamIntrinsicReserveBlockSignDot,
      oneParamIntrinsicReserveBlockRateDot,oneParamReserveBlockProfileDot,
      oneParamSignedUnitaryAtom_integrated_dot,generalAOSignedPairDot,star_mul,
      ContinuousLinearMap.star_eq_adjoint,mul_assoc]

/-- Flat actual independent inner word with exactly n*4 real
coordinates, the same coordinates as the normalized Gram and
moving endpoint. No change of measure or parameter order is
needed for the inner word. -/
def oneParamReserveInnerKernelFamilyDot (n : ℕ) (k : Fin (n*4)) :
    VectorKernelDot (volume : Measure ℝ) H :=
  oneParamReserveBlockKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip
    ((finProdFinEquiv : Fin n×Fin 4≃Fin (n*4)).symm k).2

theorem oneParamReserveInnerKernelFamily_continuous_dot (n : ℕ) (k : Fin (n*4)) (x : H) :
    Continuous (fun t=>(oneParamReserveInnerKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip n k).action t x) :=
  oneParamReserveBlockKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip _ x

def oneParamReserveInnerKernelDot (n : ℕ) : VectorKernelDot (volume : Measure (Fin (n*4)→ℝ)) H :=
  orderedVectorKernelDot (n*4) (oneParamReserveInnerKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip n)
    (oneParamReserveInnerKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip n)

theorem oneParamReserveInnerKernel_weight_dot (n : ℕ) (p : Fin (n*4)→ℝ) :
    (oneParamReserveInnerKernelDot U g hg τ ρ ψ χ hψ hχ flip n).weight p=
      oneParamReserveInnerWeightDot ψ χ flip n p :=
  rfl

theorem oneParamReserveInnerKernel_action_dot (n : ℕ) (p : Fin (n*4)→ℝ) (x : H) :
    (oneParamReserveInnerKernelDot U g hg τ ρ ψ χ hψ hχ flip n).action p x=
      U.act (oneParamActualLiteralInnerWordDot g n τ ρ flip p) x := by
  rw [oneParamActualLiteralInnerWordDot,oneParamCanonicalPhysicalWord_prod_dot]
  exact oneParamOrderedKernelAction_list_prod_dot U (n*4)
    (oneParamReserveInnerKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip n)
    (fun k t=>oneParamSignedLineFactorDot g
      (oneParamIntrinsicReserveSignsDot n flip k,oneParamIntrinsicReserveRatesDot n τ ρ k*t))
    (fun _ _=>rfl) p x

theorem oneParamReserveInnerKernel_continuous_dot (n : ℕ) (x : H) :
    Continuous (fun p=>(oneParamReserveInnerKernelDot U g hg τ ρ ψ χ hψ hχ flip n).action p x) :=
  orderedKernelAction_continuous_dot (n*4) _
    (oneParamReserveInnerKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip n) x

/-- The complete flat chronological inner word integrates to the
literal n-th power of the actual integrated positive block. The
existing Fin product equivalence is used only for the ordered list
product identity, not to replace the actual integration coordinates. -/
theorem oneParamReserveInnerKernel_integrated_dot (n : ℕ) :
    integratedKernelDot (oneParamReserveInnerKernelDot U g hg τ ρ ψ χ hψ hχ flip n)=
      (integratedKernelDot (oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip))^n := by
  let B := oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip
  let K := oneParamReserveBlockKernelFamilyDot U g hg τ ρ ψ χ hψ hχ flip
  have hB : (List.ofFn fun i=>integratedKernelDot (K i)).prod=integratedKernelDot B := by
    calc
      _=orderedIntegratedKernelDot 4 K := (oneParamOrderedIntegratedKernel_list_prod_dot 4 K).symm
      _=integratedKernelDot B := (integratedOrderedKernel_eq_dot 4 K
        (oneParamReserveBlockKernelFamily_continuous_dot U g hg τ ρ ψ χ hψ hχ flip)).symm
  rw [oneParamReserveInnerKernelDot,integratedOrderedKernel_eq_dot,
    oneParamOrderedIntegratedKernel_list_prod_dot,oneParamIntrinsicReserve_ofFn_mul_dot,List.prod_flatten]
  simp only [List.map_ofFn,oneParamReserveInnerKernelFamilyDot,Equiv.symm_apply_apply]
  change (List.ofFn fun _ : Fin n=>(List.ofFn fun i=>integratedKernelDot (K i)).prod).prod=_
  simp only [hB]
  rw [←oneParamOrderedIntegratedKernel_list_prod_dot n (fun _=>B),orderedIntegratedKernel_const_dot]

/-- Exact actual scalar matrix coefficient of the repeated
positive word with one reserve block and n flat untouched blocks.
The product measure is the literal independent real parameter
measure, and the signs and noncommutative order are exact. -/
theorem oneParamPositive_reserved_moment_dot (n : ℕ) (v x : H) :
    let T := oneParamUnitaryAtomDot U g hg (τ*ρ) ψ hψ
    let S := oneParamUnitaryAtomDot U g hg τ χ hχ
    let P := generalAOSignedPairDot (!flip) T S
    ⟪v,((P*star P)^(n+1)) x⟫_ℂ=
      ∫ pq : (Fin 4→ℝ)×(Fin (n*4)→ℝ),
        (oneParamReserveBlockWeightDot ψ χ flip pq.1*oneParamReserveInnerWeightDot ψ χ flip n pq.2) *
          U.coefficient v x (oneParamActualLiteralReserveBlockWordDot g τ ρ flip pq.1*
            oneParamActualLiteralInnerWordDot g n τ ρ flip pq.2)
        ∂((volume : Measure (Fin 4→ℝ)).prod (volume : Measure (Fin (n*4)→ℝ))) := by
  dsimp only
  let B := oneParamReserveBlockKernelDot U g hg τ ρ ψ χ hψ hχ flip
  let W := oneParamReserveInnerKernelDot U g hg τ ρ ψ χ hψ hχ flip n
  have hStrong (y : H) : AEStronglyMeasurable
      (fun pq : (Fin 4→ℝ)×(Fin (n*4)→ℝ)=>B.action pq.1 (W.action pq.2 y))
      ((volume : Measure (Fin 4→ℝ)).prod (volume : Measure (Fin (n*4)→ℝ))) :=
    ((contractiveFamily_continuous_eval_dot B.action
      (oneParamReserveBlockKernel_continuous_dot U g hg τ ρ ψ χ hψ hχ flip) B.contractive).comp
      (continuous_fst.prodMk ((oneParamReserveInnerKernel_continuous_dot U g hg
        τ ρ ψ χ hψ hχ flip n y).comp continuous_snd))).aestronglyMeasurable
  have hB := oneParamReserveBlockKernel_integrated_dot U g hg τ ρ ψ χ hψ hχ flip
  have hW : integratedKernelDot W=(integratedKernelDot B)^n :=
    oneParamReserveInnerKernel_integrated_dot U g hg τ ρ ψ χ hψ hχ flip n
  rw [←hB,show (integratedKernelDot B)^(n+1)=
      integratedKernelDot B*integratedKernelDot W by rw [hW,pow_succ']]
  change ⟪v,integratedKernelDot B (integratedKernelDot W x)⟫_ℂ=_
  rw [integratedKernel_prod_inner_dot B W hStrong]
  apply integral_congr_ae
  filter_upwards with pq
  change (B.weight pq.1*W.weight pq.2)*⟪v,B.action pq.1 (W.action pq.2 x)⟫_ℂ=
    (oneParamReserveBlockWeightDot ψ χ flip pq.1*oneParamReserveInnerWeightDot ψ χ flip n pq.2)*
      ⟪v,U.act (oneParamActualLiteralReserveBlockWordDot g τ ρ flip pq.1*
        oneParamActualLiteralInnerWordDot g n τ ρ flip pq.2) x⟫_ℂ
  rw [oneParamReserveBlockKernel_weight_dot,oneParamReserveInnerKernel_weight_dot,
    oneParamReserveBlockKernel_action_dot,oneParamReserveInnerKernel_action_dot,←U.mul]

end Kernel

#check oneParamOrderedIntegratedKernel_list_prod_dot
#print axioms oneParamOrderedIntegratedKernel_list_prod_dot
#check oneParamOrderedKernelAction_list_prod_dot
#print axioms oneParamOrderedKernelAction_list_prod_dot
#check oneParamCanonicalPhysicalWord_prod_dot
#print axioms oneParamCanonicalPhysicalWord_prod_dot
#check oneParamReserveBlockProfileDot
#print axioms oneParamReserveBlockProfileDot
#check oneParamReserveBlockProfile_integrable_dot
#print axioms oneParamReserveBlockProfile_integrable_dot
#check oneParamReserveBlockProfile_good_dot
#print axioms oneParamReserveBlockProfile_good_dot
#check oneParamReserveBlockWeightDot
#print axioms oneParamReserveBlockWeightDot
#check oneParamReserveInnerWeightDot
#print axioms oneParamReserveInnerWeightDot
#check oneParamActualLiteralReserveBlockWordDot
#print axioms oneParamActualLiteralReserveBlockWordDot
#check oneParamReserveBlockKernelFamilyDot
#print axioms oneParamReserveBlockKernelFamilyDot
#check oneParamReserveBlockKernelFamily_continuous_dot
#print axioms oneParamReserveBlockKernelFamily_continuous_dot
#check oneParamReserveBlockKernelDot
#print axioms oneParamReserveBlockKernelDot
#check oneParamReserveBlockKernel_weight_dot
#print axioms oneParamReserveBlockKernel_weight_dot
#check oneParamReserveBlockKernel_action_dot
#print axioms oneParamReserveBlockKernel_action_dot
#check oneParamReserveBlockKernel_continuous_dot
#print axioms oneParamReserveBlockKernel_continuous_dot
#check oneParamReserveBlockKernel_integrated_dot
#print axioms oneParamReserveBlockKernel_integrated_dot
#check oneParamReserveInnerKernelFamilyDot
#print axioms oneParamReserveInnerKernelFamilyDot
#check oneParamReserveInnerKernelFamily_continuous_dot
#print axioms oneParamReserveInnerKernelFamily_continuous_dot
#check oneParamReserveInnerKernelDot
#print axioms oneParamReserveInnerKernelDot
#check oneParamReserveInnerKernel_weight_dot
#print axioms oneParamReserveInnerKernel_weight_dot
#check oneParamReserveInnerKernel_action_dot
#print axioms oneParamReserveInnerKernel_action_dot
#check oneParamReserveInnerKernel_continuous_dot
#print axioms oneParamReserveInnerKernel_continuous_dot
#check oneParamReserveInnerKernel_integrated_dot
#print axioms oneParamReserveInnerKernel_integrated_dot
#check oneParamPositive_reserved_moment_dot
#print axioms oneParamPositive_reserved_moment_dot

end Wigner.Supplement51.Parametric
