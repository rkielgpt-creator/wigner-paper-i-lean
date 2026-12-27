module
public import WignerSupplementActualNormalizedBasisAdjointDot

@[expose] public section

/-! Uniform finite derivatives of the genuine normalized
adjoint equation on the actual common chart. All constants
are uniform over independently varying scales and admissible
frames. The order-zero bound comes from the compact normalized
exponential word, and higher orders from the literal ODE and
Leibniz, not a uniform ambient inverse-frame estimate. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology ContDiff BigOperators

/-- Every derivative order has a common bound for a family of
actual homogeneous linear differential equations A'=BA.
The family parameter need not be continuous. -/
theorem paperUniformLinearODE_all_derivatives_dot {P R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (A B : P→ℝ→R) (I : Set ℝ) (hI : IsOpen I)
    (hA : ∀ p t, t∈I → ContDiffAt ℝ ∞ (A p) t)
    (hB : ∀ p t, t∈I → ContDiffAt ℝ ∞ (B p) t)
    (hODE : ∀ p t, t∈I → deriv (A p) t=B p t*A p t)
    (hA₀ : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I → ‖A p t‖≤M)
    (hBJ : ∀ n : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
      ‖iteratedDeriv n (B p) t‖≤M) :
    ∀ n : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
      ‖iteratedDeriv n (A p) t‖≤M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨M,hM,h⟩ := hA₀
      exact ⟨M,hM,fun p t ht => by simpa only [iteratedDeriv_zero] using h p t ht⟩
    | succ n =>
      have hAJ (k : Fin (n+1)) : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
          ‖iteratedDeriv (k:ℕ) (A p) t‖≤M := ih k k.isLt
      choose MA hMA hA' using hAJ
      choose MB hMB hB' using hBJ
      let C := ∑ i : Fin (n+1), MA i
      let D := ∑ i : Fin (n+1), MB (i:ℕ)
      have hC : 0≤C := Finset.sum_nonneg fun i _ => hMA i
      have hD : 0≤D := Finset.sum_nonneg fun i _ => hMB i
      have hAC (k : ℕ) (hk : k<n+1) (p : P) (t : ℝ) (ht : t∈I) :
          ‖iteratedDeriv k (A p) t‖≤C :=
        (hA' ⟨k,hk⟩ p t ht).trans (Finset.single_le_sum (fun i _ => hMA i) (Finset.mem_univ (⟨k,hk⟩ : Fin (n+1))))
      have hBD (k : ℕ) (hk : k<n+1) (p : P) (t : ℝ) (ht : t∈I) :
          ‖iteratedDeriv k (B p) t‖≤D :=
        (hB' k p t ht).trans (Finset.single_le_sum (fun (i : Fin (n+1)) _ => hMB (i:ℕ))
          (Finset.mem_univ (⟨k,hk⟩ : Fin (n+1))))
      refine ⟨∑ i∈Finset.range (n+1), (n.choose i:ℝ)*D*C,
        Finset.sum_nonneg (fun i _ => by positivity),?_⟩
      intro p t ht
      have hEq : deriv (A p) =ᶠ[𝓝 t] (fun s => B p s*A p s) :=
        Filter.Eventually.mono (hI.mem_nhds ht) fun s hs => hODE p s hs
      rw [iteratedDeriv_succ',hEq.iteratedDeriv_eq n,
        iteratedDeriv_fun_mul ((hB p t ht).of_le (by simp)) ((hA p t ht).of_le (by simp))]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i<n+1 := Finset.mem_range.mp hi
      rw [mul_assoc,←nsmul_eq_mul]
      calc
        _ ≤ (n.choose i:ℝ)*‖iteratedDeriv i (B p) t * iteratedDeriv (n-i) (A p) t‖ :=
          norm_nsmul_le
        _ ≤ (n.choose i:ℝ)*(D*C) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact (norm_mul_le _ _).trans (mul_le_mul (hBD i hi' p t ht)
            (hAC (n-i) (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_self _)) p t ht)
            (norm_nonneg _) hD)
        _ = _ := by ring

#print axioms paperUniformLinearODE_all_derivatives_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Filter Set Matrix
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Actual family of true matrix curves in genuine bases:
every derivative of the normalized adjoint is bounded
uniformly if the actual normalized ordinary left velocities
have their true uniform bounds. The chart realization is
actual and remains a separate input supplied by source27. -/
theorem paperUniformActualBasisAdjoint_derivatives_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ z : G,q (z:Mat d)=z)
    (Z : P→ℝ→Mat d) (I : Set ℝ) (hI : IsOpen I)
    (C a : ℝ) (hC : 0≤C) (ha : 0≤a)
    (hbr : ∀ p i j l, |(b p).equivFun ⁅b p i,b p j⁆ l|≤C)
    (hLocal : ∀ p t, t∈I →
      AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t) ∧ paperMatrixLeftBodyDot (Z p) t∈G)
    (hVel : ∀ n : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
        ‖iteratedDeriv n (fun s => paperBasisAmbientCoordinateDot G (b p) q
          (paperMatrixLeftBodyDot (Z p) s)) t‖≤M)
    (hRealize : ∀ p, ∃ c : ℝ→(Fin m→ℝ), ∀ t∈I, ‖c t‖≤a ∧
      Z p t=paperBasisExpProductDot (List.finRange m) (fun i => (b p i:Mat d)) (c t)) :
    ∀ n : ℕ, ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
      ‖iteratedDeriv n (paperActualBasisAdjointDot G (b p) q (Z p)) t‖≤M := by
  let K := fun p => paperBasisAdOperatorDot (b p)
  let J := fun p => paperNormalizedBracketCLMDot (K p)
  let ℓ := fun p t => paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)
  let A := fun p => paperActualBasisAdjointDot G (b p) q (Z p)
  let B := fun p t => -(J p (ℓ p t))
  let D := (m:ℝ)*C
  have hD : 0≤D := by dsimp [D]; positivity
  have hK (p : P) (i : Fin m) : ‖K p i‖≤D :=
    by simpa only [K,D,Fintype.card_fin] using paperBasisAdOperator_norm_le_dot (b p) C hC (hbr p) i
  have hJ (p : P) : ‖J p‖≤(m:ℝ)*D := paperNormalizedBracketCLM_norm_le_dot (K p) D hD (hK p)
  have hℓ (p : P) (t : ℝ) (ht : t∈I) : AnalyticAt ℝ (ℓ p) t :=
    ((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) t (hLocal p t ht).1 (hLocal p t ht).2.1)
  have hAa (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (A p) t :=
    (paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) t
      (hLocal p t ht).1 (hLocal p t ht).2.1).contDiffAt
  have hBa (p : P) (t : ℝ) (ht : t∈I) : ContDiffAt ℝ ∞ (B p) t :=
    (((J p).analyticAt _).comp (hℓ p t ht)).neg.contDiffAt
  obtain ⟨M,hM,hU⟩ := paperNormalizedAdjointWord_uniform_norm_dot (m:=m) D a hD ha
  have hA₀ : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I → ‖A p t‖≤M := by
    refine ⟨M,hM,?_⟩
    intro p t ht
    obtain ⟨c,hc⟩ := hRealize p
    have he := paperActualBasisAdjoint_eq_word_dot G (b p) q hq (Z p) t (c t) (hc t ht).2
    change ‖paperActualBasisAdjointDot G (b p) q (Z p) t‖≤M
    rw [he.1]
    exact hU (K p) (hK p) (c t) (hc t ht).1
  have hODE (p : P) (t : ℝ) (ht : t∈I) : deriv (A p) t=B p t*A p t := by
    obtain ⟨c,hc⟩ := hRealize p
    have he := paperActualBasisAdjoint_eq_word_dot G (b p) q hq (Z p) t (c t) (hc t ht).2
    have hl := hLocal p t ht
    have h := paperActualBasisAdjoint_deriv_dot G (b p) q hq (Z p) t hl.1 hl.2.1 hl.2.2 he.2
    change deriv (A p) t = -(J p (ℓ p t)) * A p t
    exact h
  have hBJ (n : ℕ) : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
      ‖iteratedDeriv n (B p) t‖≤M := by
    obtain ⟨V,hV,hVJ⟩ := hVel n
    refine ⟨(m*D)*V,by positivity,?_⟩
    intro p t ht
    simp only [B,iteratedDeriv_fun_neg,norm_neg,
      paperIteratedDeriv_clm_comp_dot (J p) n (ℓ p) t (hℓ p t ht).contDiffAt]
    exact ((J p).le_opNorm _).trans (mul_le_mul (hJ p) (hVJ p t ht) (norm_nonneg _) (by positivity))
  exact paperUniformLinearODE_all_derivatives_dot A B I hI hAa hBa hODE hA₀ hBJ

#print axioms paperUniformActualBasisAdjoint_derivatives_dot
end Flandrin.Graph
