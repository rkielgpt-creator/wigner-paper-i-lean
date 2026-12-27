module
public import WignerSupplementUniformActualCoordinateODEDot

@[expose] public section

/-! True normalized adjoint exponentials. In an invariant Lie
subspace, an actual continuous-linear coordinate map intertwining
the commutator with a normalized operator identifies actual
matrix exponential conjugation with the exponential of that
normalized operator. This uses actual analytic linear ODE
uniqueness, not a formal BCH identity or ambient norm of the
frame inverse. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem paperAnalyticConstantLinearODE_unique_dot (f g : ℝ → E) (L : E →L[ℝ] E)
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (hf' : ∀ t, HasDerivAt f (L (f t)) t) (hg' : ∀ t, HasDerivAt g (L (g t)) t)
    (h₀ : f 0=g 0) : f=g := by
  let u := fun t => f t-g t
  have hU : AnalyticAt ℝ u 0 := (hf 0 (mem_univ _)).sub (hg 0 (mem_univ _))
  have hu₀ : u 0 ∈ (⊥ : Submodule ℝ E) := by
    rw [Submodule.mem_bot]
    exact sub_eq_zero.mpr h₀
  have hL (x : E) (hx : x∈(⊥ : Submodule ℝ E)) : L x∈(⊥ : Submodule ℝ E) := by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  have hODE : deriv u =ᶠ[𝓝 0] (fun t=>L (u t)) :=
    Eventually.of_forall fun t => by
      change deriv (f-g) t = L (f t-g t)
      rw [map_sub]
      exact ((hf' t).sub (hg' t)).deriv
  have h := analyticLinearODE_eventually_mem_dot u L ⊥ isClosed_singleton hU hu₀ hL hODE
  have he : f =ᶠ[𝓝 0] g := h.mono fun t ht => by
    rw [Submodule.mem_bot] at ht
    exact sub_eq_zero.mp ht
  exact hf.eq_of_eventuallyEq hg he

#print axioms paperAnalyticConstantLinearODE_unique_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Filter Set NormedSpace
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Actual normalized exponential conjugation formula. The
ambient commutator and the chosen normalized operator are
intertwined only on the actual Lie subspace G, where the
matrix exponential conjugation curve truly takes its values. -/
theorem paperNormalizedExpConjugation_dot {d : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (C : Mat d →L[ℝ] E) (K : E →L[ℝ] E)
    (z v : Mat d) (hz : z∈G) (hv : v∈G)
    (hInt : ∀ w∈G, C (z*w-w*z)=K (C w)) (t : ℝ) :
    C ((exp (t•z))⁻¹*v*exp (t•z)) = (exp (t•(-K))) (C v) := by
  let f := fun s : ℝ => C (paperExpConjCurveDot z v s)
  let g := fun s : ℝ => (exp (s•(-K))) (C v)
  have hf : AnalyticOnNhd ℝ f Set.univ :=
    fun s _ => (C.analyticAt _).comp (paperExpConjCurve_analytic_dot z v s)
  let J : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (C v)
  have hg : AnalyticOnNhd ℝ g Set.univ := by
    intro s _
    have hA : AnalyticAt ℝ (fun u : ℝ => exp (u•(-K))) s :=
      (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp (analyticAt_id.smul analyticAt_const)
    exact (J.analyticAt _).comp hA
  have hf' (s : ℝ) : HasDerivAt f ((-K) (f s)) s := by
    have h := C.hasFDerivAt.comp_hasDerivAt s (paperExpConjCurve_hasDerivAt_dot z v s)
    have he : C (-(paperMatrixAdDot d z (paperExpConjCurveDot z v s))) =
        (-K) (f s) := by
      change C (-(paperMatrixAdDot d z (paperExpConjCurveDot z v s))) = -(K (f s))
      rw [map_neg,paperMatrixAd_apply_dot,
        hInt _ (paperExpConjCurve_mem_lieSubalgebra_dot G z v hz hv s)]
    exact he ▸ (show HasDerivAt f (C (-(paperMatrixAdDot d z (paperExpConjCurveDot z v s)))) s from h)
  have hg' (s : ℝ) : HasDerivAt g ((-K) (g s)) s := by
    have h := J.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_smul_const' (𝕂:=ℝ) (-K) s)
    exact h
  have h₀ : f 0=g 0 := by
    simp [f,g,paperExpConjCurveDot]
  have h := paperAnalyticConstantLinearODE_unique_dot f g (-K) hf hg hf' hg' h₀
  rw [show (exp (t•z))⁻¹ = exp (t•(-z)) from by
    rw [Matrix.nonsing_inv_eq_ringInverse,smul_neg]
    exact Ring.inverse_exp (t • z)]
  exact congrFun h t

/-- Actual rightmost-first operator composition for the left
adjoint of an ordered exponential product. Primitive list
recursor retains exact order and has no generated recursive
function equation compilation. -/
def paperNormalizedAdjointWordDot {I : Type*} (K : I → E →L[ℝ] E)
    (a : I → ℝ) (s : List I) : E →L[ℝ] E :=
  List.rec 1 (fun i _ tail => tail * exp (a i • (-K i))) s

@[simp] theorem paperNormalizedAdjointWord_nil_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Type*} (K : I → E →L[ℝ] E) (a : I → ℝ) :
    paperNormalizedAdjointWordDot K a []=1 := rfl

@[simp] theorem paperNormalizedAdjointWord_cons_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Type*} (K : I → E →L[ℝ] E) (a : I → ℝ)
    (i : I) (s : List I) : paperNormalizedAdjointWordDot K a (i::s) =
      paperNormalizedAdjointWordDot K a s * exp (a i • (-K i)) := rfl

/-- Exact normalized formula for actual conjugation by every
ordered exponential word, not a guessed operator product. -/
theorem paperNormalizedAdjointWord_eq_actual_dot {d : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (C : Mat d →L[ℝ] E)
    (s : List I) (z : I → Mat d) (K : I → E →L[ℝ] E) (a : I → ℝ)
    (hz : ∀ i∈s,z i∈G)
    (hInt : ∀ i∈s, ∀ w∈G, C (z i*w-w*z i)=K i (C w)) (v : Mat d) (hv : v∈G) :
    C ((paperBasisExpProductDot s z a)⁻¹*v*paperBasisExpProductDot s z a) =
      paperNormalizedAdjointWordDot K a s (C v) := by
  induction s generalizing v with
  | nil => simp [paperBasisExpProductDot,paperNormalizedAdjointWordDot]
  | cons i s ih =>
    let H := exp (a i • z i)
    let T := paperBasisExpProductDot s z a
    have hzi := hz i (by simp)
    have hHv : H⁻¹*v*H ∈ G := paperExp_inverse_conj_mem_lieSubalgebra_dot G (z i) v hzi hv (a i)
    have hHead : C (H⁻¹*v*H) = exp (a i • (-K i)) (C v) :=
      paperNormalizedExpConjugation_dot G C (K i) (z i) v hzi hv (hInt i (by simp)) (a i)
    have hTail := ih (fun j hj => hz j (List.mem_cons_of_mem _ hj))
      (fun j hj => hInt j (List.mem_cons_of_mem _ hj)) (H⁻¹*v*H) hHv
    change C ((H*T)⁻¹*v*(H*T)) =
      (paperNormalizedAdjointWordDot K a s * exp (a i • (-K i))) (C v)
    rw [Matrix.mul_inv_rev]
    have he : (T⁻¹*H⁻¹)*v*(H*T) = T⁻¹*(H⁻¹*v*H)*T := by noncomm_ring
    rw [he,hTail,hHead]
    rfl

#print axioms paperNormalizedExpConjugation_dot
#print axioms paperNormalizedAdjointWord_eq_actual_dot
end Flandrin.Graph
