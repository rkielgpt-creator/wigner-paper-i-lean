module
public import WignerOpposingTubeLowNonresonantDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! # Parameter-dependent detuning derivative core
The exact five generic derivative and mixed-jet proofs are isolated
from the optional scalar-reference identity. Final signed g integration
uses the author's native first IBP theorem directly. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set Filter
open scoped ContDiff BigOperators

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual g derivative in a parameter-dependent amplitude. -/
def paramGDerivDot (f : E × ℝ → ℂ) (p : E × ℝ) : ℂ :=
  fderiv ℝ f p (0,1)

/-- Repeated adjoint differentiation in the g direction. -/
def paramIBPAuxDot (r A : E × ℝ → ℂ) : ℕ → E × ℝ → ℂ :=
  Nat.rec (motive := fun _ => E × ℝ → ℂ) A
    (fun _ f => paramGDerivDot (fun p => r p * f p))

theorem paramGDeriv_smooth_dot {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (paramGDerivDot f) := by
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem paramIBPAux_smooth_dot {r A : E × ℝ → ℂ}
    (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A) (n : ℕ) :
    ContDiff ℝ ∞ (paramIBPAuxDot r A n) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact paramGDeriv_smooth_dot (hr.mul ih)

theorem paramGDeriv_slice_dot {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (e : E) (g : ℝ) :
    paramGDerivDot f (e,g) = deriv (fun t : ℝ => f (e,t)) g := by
  have hl : HasDerivAt (fun t : ℝ => (e,t)) (0,1) g :=
    (hasDerivAt_const g e).prodMk (hasDerivAt_id' g)
  have h := ((contDiff_infty_iff_fderiv.mp hf).1 (e,g)).hasFDerivAt.comp_hasDerivAt_of_eq g hl rfl
  exact h.deriv.symm

/-- One differentiation in the g direction costs just one full
Fréchet jet. This holds for every mixed jet in every parameter. -/
theorem paramGDeriv_jet_le_dot {f : E × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (p : E × ℝ) :
    ‖iteratedFDeriv ℝ k (paramGDerivDot f) p‖ ≤
      ‖iteratedFDeriv ℝ (k+1) f p‖ := by
  have h := norm_iteratedFDeriv_clm_apply_const
    (f:=fderiv ℝ f) (c:=((0:E),(1:ℝ))) (x:=p) (n:=k)
    (contDiff_infty_iff_fderiv.mp hf).2.contDiffAt
    (by simp : (k:ℕ∞ω) ≤ ∞)
  have hv : ‖((0:E),(1:ℝ))‖=1 := by simp [Prod.norm_def]
  rw [hv,one_mul,norm_iteratedFDeriv_fderiv] at h
  exact h

/-- Uniform mixed jets of the transformed amplitude. In particular a
subsequent estimate requiring U,W,z derivatives of order k may use
n integrations in g with original full jets through n+k only. -/
theorem paramIBPAux_mixed_jet_bound_dot {r A : E × ℝ → ℂ}
    (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (N : ℕ) (p : E × ℝ)
    (hR : ∀ j : ℕ, j≤N → ‖iteratedFDeriv ℝ j r p‖≤B)
    (hJ : ∀ j : ℕ, j≤N → ‖iteratedFDeriv ℝ j A p‖≤C)
    (n k : ℕ) (hNk : n+k≤N) :
    ‖iteratedFDeriv ℝ k (paramIBPAuxDot r A n) p‖ ≤ C*(B*2^N)^n := by
  induction n generalizing k with
  | zero => simpa [paramIBPAuxDot] using hJ k (by omega)
  | succ n ih =>
    let F := paramIBPAuxDot r A n
    have hF := paramIBPAux_smooth_dot hr hA n
    have hK : k+1≤N := by omega
    change ‖iteratedFDeriv ℝ k (paramGDerivDot (fun y => r y*F y)) p‖≤_
    calc
      _ ≤ ‖iteratedFDeriv ℝ (k+1) (fun y => r y*F y) p‖ :=
        paramGDeriv_jet_le_dot (hr.mul hF) k p
      _ ≤ ∑ i ∈ Finset.range (k+2), ((k+1).choose i:ℝ) *
          ‖iteratedFDeriv ℝ i r p‖ * ‖iteratedFDeriv ℝ (k+1-i) F p‖ :=
        norm_iteratedFDeriv_mul_le hr hF p (by simp : ((k+1:ℕ):ℕ∞ω)≤∞)
      _ ≤ ∑ i ∈ Finset.range (k+2), ((k+1).choose i:ℝ) *
          (B*(C*(B*2^N)^n)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i≤k+1 := by rw [Finset.mem_range] at hi; omega
        have hr' := hR i (hi'.trans hK)
        have hF' := ih (k+1-i) (by omega)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hr' hF' (norm_nonneg _) hB) (Nat.cast_nonneg _)
      _ = (2:ℝ)^(k+1)*(B*(C*(B*2^N)^n)) := by
        rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
        norm_num
      _ ≤ (2:ℝ)^N*(B*(C*(B*2^N)^n)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hK) (by positivity)
      _ = C*(B*2^N)^(n+1) := by rw [pow_succ]; ring


end
#print axioms paramGDeriv_smooth_dot
#print axioms paramIBPAux_smooth_dot
#print axioms paramGDeriv_slice_dot
#print axioms paramGDeriv_jet_le_dot
#print axioms paramIBPAux_mixed_jet_bound_dot
end Wigner.Opposing.Tube
