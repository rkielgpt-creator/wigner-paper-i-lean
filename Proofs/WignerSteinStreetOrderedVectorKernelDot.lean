module
public import WignerSteinStreetVectorKernelDot
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
/-! Arbitrary finite ordered Hilbert-operator words with independent
parameter coordinates. The Pi product measure is the actual measure
of the word parameters. Splitting off its first coordinate uses the
standard measure-preserving Fin successor equivalence. This is a
generic finite Fubini statement, not an analytic AO estimate. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Filter Complex
open scoped ENNReal InnerProductSpace

variable {P H : Type*} [MeasurableSpace P] [TopologicalSpace P]
  [BorelSpace P] [SecondCountableTopology P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure P}

def orderedKernelActionDot : (n : ℕ)→(Fin n→VectorKernelDot μ H)→
    (Fin n→P)→H→L[ℂ]H :=
  Nat.rec (motive:=fun n=>(Fin n→VectorKernelDot μ H)→(Fin n→P)→H→L[ℂ]H)
    (fun _ _=>ContinuousLinearMap.id ℂ H)
    (fun n rec K p=>((K 0).action (p 0)).comp
      (rec (fun i=>K i.succ) (fun i=>p i.succ)))

def orderedIntegratedKernelDot : (n : ℕ)→(Fin n→VectorKernelDot μ H)→H→L[ℂ]H :=
  Nat.rec (motive:=fun n=>(Fin n→VectorKernelDot μ H)→H→L[ℂ]H)
    (fun _=>ContinuousLinearMap.id ℂ H)
    (fun n rec K=>(integratedKernelDot (K 0)).comp (rec (fun i=>K i.succ)))

theorem orderedKernelAction_contractive_dot (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (p : Fin n→P) (x : H) :
    ‖orderedKernelActionDot n K p x‖≤‖x‖ := by
  induction n generalizing x with
  | zero => simp [orderedKernelActionDot]
  | succ n ih =>
    exact ((K 0).contractive _ _).trans (ih (fun i=>K i.succ) (fun i=>p i.succ) x)

theorem orderedKernelAction_continuous_dot (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (hC : ∀ i x,Continuous (fun p=>(K i).action p x))
    (x : H) : Continuous (fun p : Fin n→P=>orderedKernelActionDot n K p x) := by
  induction n generalizing x with
  | zero => exact continuous_const
  | succ n ih =>
    have hTail := ih (fun i=>K i.succ) (fun i x=>hC i.succ x) x
    have hProj : Continuous (fun p : Fin (n+1)→P=>fun i : Fin n=>p i.succ) :=
      continuous_pi (fun i=>continuous_apply i.succ)
    exact (contractiveFamily_continuous_eval_dot (K 0).action (hC 0) (K 0).contractive).comp
      ((continuous_apply 0).prodMk (hTail.comp hProj))

def orderedVectorKernelDot [SigmaFinite μ] (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (hC : ∀ i x,Continuous (fun p=>(K i).action p x)) :
    VectorKernelDot (Measure.pi (fun _ : Fin n=>μ)) H where
  weight p:=∏ i,(K i).weight (p i)
  action:=orderedKernelActionDot n K
  integrable_weight:=Integrable.fin_nat_prod (fun i=>(K i).integrable_weight)
  stronglyMeasurable_apply x:=(orderedKernelAction_continuous_dot n K hC x).aestronglyMeasurable
  contractive:=orderedKernelAction_contractive_dot n K

set_option backward.isDefEq.respectTransparency false in
theorem integratedOrderedKernel_apply_dot [SigmaFinite μ] (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (hC : ∀ i x,Continuous (fun p=>(K i).action p x))
    (x : H) :
    (∫ p : Fin n→P,(∏ i,(K i).weight (p i)) • orderedKernelActionDot n K p x
       ∂Measure.pi (fun _ : Fin n=>μ)) = orderedIntegratedKernelDot n K x := by
  induction n generalizing x with
  | zero =>
    simp [orderedKernelActionDot,orderedIntegratedKernelDot,measureReal_def,Measure.pi_empty_univ]
  | succ n ih =>
    let Ktail := fun i : Fin n=>K i.succ
    let T:=orderedVectorKernelDot n Ktail (fun i x=>hC i.succ x)
    have hStrong (x : H) : AEStronglyMeasurable
        (fun p : P×(Fin n→P)=>(K 0).action p.1 (T.action p.2 x))
        (μ.prod (Measure.pi (fun _ : Fin n=>μ))) := by
      have ht : Continuous (fun p : Fin n→P=>T.action p x) :=
        orderedKernelAction_continuous_dot n Ktail (fun i x=>hC i.succ x) x
      exact ((contractiveFamily_continuous_eval_dot (K 0).action
        (hC 0) (K 0).contractive).comp
        (continuous_fst.prodMk (ht.comp continuous_snd))).aestronglyMeasurable
    let J:=vectorKernelProdDot (K 0) T hStrong
    calc
      _=∫ p : P×(Fin n→P),J.weight p • J.action p x
          ∂μ.prod (Measure.pi (fun _ : Fin n=>μ)) := by
        rw [←((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0).symm).integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero]
        simp only [J,vectorKernelProdDot,T,orderedVectorKernelDot,orderedKernelActionDot,
          cast_eq,Ktail,Equiv.coe_fn_mk,Fin.cons_succ,Fin.cons_zero,
          ContinuousLinearMap.comp_apply]
      _=integratedKernelDot J x := rfl
      _=integratedKernelDot (K 0) (integratedKernelDot T x) := by
        rw [show J=vectorKernelProdDot (K 0) T hStrong by rfl,integratedKernel_prod_dot,
          ContinuousLinearMap.comp_apply]
      _=integratedKernelDot (K 0) (orderedIntegratedKernelDot n Ktail x) := by
        congr 1
        rw [integratedKernel_apply_dot]
        exact ih Ktail (fun i x=>hC i.succ x) x
      _=_ := rfl

theorem integratedOrderedKernel_eq_dot [SigmaFinite μ] (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (hC : ∀ i x,Continuous (fun p=>(K i).action p x)) :
    integratedKernelDot (orderedVectorKernelDot n K hC)=orderedIntegratedKernelDot n K := by
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedKernel_apply_dot]
  exact integratedOrderedKernel_apply_dot n K hC x

theorem integratedOrderedKernel_inner_dot [SigmaFinite μ] (n : ℕ)
    (K : Fin n→VectorKernelDot μ H) (hC : ∀ i x,Continuous (fun p=>(K i).action p x))
    (v x : H) :
    ⟪v,orderedIntegratedKernelDot n K x⟫_ℂ=
      ∫ p : Fin n→P,(∏ i,(K i).weight (p i)) *
        ⟪v,orderedKernelActionDot n K p x⟫_ℂ ∂Measure.pi (fun _ : Fin n=>μ) := by
  rw [←integratedOrderedKernel_eq_dot n K hC,integratedKernel_inner_dot]
  rfl

#print axioms orderedKernelAction_contractive_dot
#print axioms orderedKernelAction_continuous_dot
#print axioms orderedVectorKernelDot
#print axioms integratedOrderedKernel_apply_dot
#print axioms integratedOrderedKernel_eq_dot
#print axioms integratedOrderedKernel_inner_dot
end WignerPaperISteinStreet
