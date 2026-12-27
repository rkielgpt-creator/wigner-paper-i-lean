module
public import OpposingShellSchurAnalysis
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ContinuousLinearMap

def complement (F : E →L[ℂ] E) := ContinuousLinearMap.id ℂ E - F

def escape (P F P' : E →L[ℂ] E) := P.comp (F.comp (complement P'))

theorem restore_position {A P P' : E →L[ℂ] E} (F : E →L[ℂ] E)
    (hA : A.comp P = A) (hP : P.comp P' = P) :
    A.comp (complement F) =
      (A.comp (complement F)).comp P' - A.comp (escape P F P') := by
  have ha (x : E) : A (P x) = A x := DFunLike.congr_fun hA x
  have hp (x : E) : P (P' x) = P x := DFunLike.congr_fun hP x
  have ha' (x : E) : A (P' x) = A x := by rw [← ha (P' x),hp,ha]
  apply ContinuousLinearMap.ext
  intro x
  change A (x - F x) = A (P' x - F (P' x)) - A (P (F (x - P' x)))
  simp only [ha, map_sub, ha']
  abel

variable [CompleteSpace E]
variable {A B P P' F : ℤ → E →L[ℂ] E} {C D ε M N : ℝ}

/-- The adjacent and off-position errors are estimated in their
original order. Neither position cutoff is moved past F. -/
theorem restored_error (s : Finset ℤ)
    (hb : Bessel (fun q => adjoint (B q)) D) (hP' : Bessel P' C)
    (hε : Bessel (fun q => escape (P q) (F q) (P' q)) ε)
    (hA : ∀ q ∈ s, (A q).comp (P q) = A q)
    (hP : ∀ q ∈ s, (P q).comp (P' q) = P q)
    (hM : 0 ≤ M) (hm : ∀ q ∈ s, ‖(A q).comp (complement (F q))‖ ≤ M)
    (hN : 0 ≤ N) (hn : ∀ q ∈ s, ‖A q‖ ≤ N) :
    ‖∑ q ∈ s, (B q).comp ((A q).comp (complement (F q)))‖ ≤ D*M*C + D*N*ε := by
  have he : (∑ q ∈ s, (B q).comp ((A q).comp (complement (F q)))) =
      (∑ q ∈ s, (B q).comp (((A q).comp (complement (F q))).comp (P' q))) -
        ∑ q ∈ s, (B q).comp ((A q).comp (escape (P q) (F q) (P' q))) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl ?_
    intro q hq
    have hr := restore_position (F q) (hA q hq) (hP q hq)
    calc
      _ = (B q).comp ((((A q).comp (complement (F q))).comp (P' q)) -
          (A q).comp (escape (P q) (F q) (P' q))) := congrArg (fun T : E →L[ℂ] E => (B q).comp T) hr
      _ = _ := ContinuousLinearMap.comp_sub _ _ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add
    (blocks hP' hb s (H:=fun q => (A q).comp (complement (F q))) hM hm)
    (blocks hε hb s hN hn))

end Flandrin.OpposingShell
