module
public import WignerSupplementActualPureUniformGeometricDot

@[expose] public section

/-! True geometric coefficient growth for the normalized
actual adjoint and its normalized inverse, from the literal
actual differential equation and product identity. This gives
uniform analytic radii (not just separate C∞ bounds) and is
independent of ambient inverse-frame conditioning. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Ring
open scoped Topology ContDiff BigOperators

/-- Actual formal recurrence only after it has been proved
from genuine normalized analytic fields. A geometric radial
coefficient bound implies geometric adjoint coefficients
without dividing by any ambient determinant. -/
theorem paperAdjointCoeff_geometric_of_actualRecurrence_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : P→E→L[ℝ] (E→L[ℝ] E)) (L : P→ℝ→E) (A : P→ℝ→(E→L[ℝ] E))
    (H C K : ℝ) (hH : 0≤H) (_hC : 0≤C) (hK : 1≤K)
    (hJ : ∀ p, ‖J p‖≤H)
    (hL : ∀ p n,‖ordinaryTaylorCoeffDot (L p) n‖≤C*K^n)
    (hRec : ∀ p,FormalRadialAdjointDot (forgetContinuousBracketDot (J p))
      (ordinaryTaylorCoeffDot (L p)) (fun n=>(ordinaryTaylorCoeffDot (A p) n).toLinearMap)) :
    paperUniformTaylorGeomBoundDot A := by
  let R := max K (max 1 (H*C*K))
  have hR : 1≤R := (le_max_left 1 _).trans (le_max_right K _)
  have hKR : K≤R := le_max_left _ _
  have hCR : H*C*K≤R := (le_max_right 1 _).trans (le_max_right K _)
  refine ⟨1,R,zero_le_one,hR,?_⟩
  intro p n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      have he : ordinaryTaylorCoeffDot (A p) 0=ContinuousLinearMap.id ℝ E := by
        ext v
        exact (hRec p).adjoint_zero v
      rw [he,pow_zero,one_mul]
      exact ContinuousLinearMap.norm_id_le
    · have hn' : 0<n := Nat.pos_of_ne_zero hn
      have he : ordinaryTaylorCoeffDot (A p) n =
          (n:ℝ)⁻¹ • -(∑ k∈Finset.range n,J p (ordinaryTaylorCoeffDot (L p) (k+1)) *
            ordinaryTaylorCoeffDot (A p) (n-(k+1))) := by
        ext v
        simpa only [FunLike.coe_smul,Pi.smul_apply,FunLike.coe_neg,Pi.neg_apply,
          FunLike.coe_sum,Finset.sum_apply,ContinuousLinearMap.coe_coe,
          forgetContinuousBracket_apply_dot] using! (hRec p).recurrence n hn' v
      have hsum : ‖∑ k∈Finset.range n,J p (ordinaryTaylorCoeffDot (L p) (k+1)) *
          ordinaryTaylorCoeffDot (A p) (n-(k+1))‖≤(n:ℝ)*R^n := by
        calc
          _ ≤ ∑ k∈Finset.range n,‖J p (ordinaryTaylorCoeffDot (L p) (k+1)) *
              ordinaryTaylorCoeffDot (A p) (n-(k+1))‖ := norm_sum_le _ _
          _ ≤ ∑ _∈Finset.range n,R^n := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : k<n := Finset.mem_range.mp hk
            have hlt : n-(k+1)<n := by omega
            have hJk : ‖J p (ordinaryTaylorCoeffDot (L p) (k+1))‖≤R^(k+1) := by
              calc
                _ ≤ H*(C*K^(k+1)) := ((J p).le_opNorm _).trans
                  (mul_le_mul (hJ p) (hL p (k+1)) (norm_nonneg _) hH)
                _ = (H*C*K)*K^k := by rw [pow_succ]; ring
                _ ≤ R*R^k := mul_le_mul hCR (pow_le_pow_left₀ (zero_le_one.trans hK) hKR _)
                  (pow_nonneg (zero_le_one.trans hK) _) (zero_le_one.trans hR)
                _ = _ := by rw [pow_succ,mul_comm]
            have hAk := ih (n-(k+1)) hlt
            calc
              _ ≤ R^(k+1)*(1*R^(n-(k+1))) :=
                (norm_mul_le _ _).trans (mul_le_mul hJk hAk (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
              _ = R^n := by rw [one_mul,←pow_add,Nat.add_sub_of_le (Nat.succ_le_of_lt hk')]
          _ = _ := by simp [nsmul_eq_mul]
      rw [he,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹),one_mul]
      calc
        _ ≤ (n:ℝ)⁻¹*((n:ℝ)*R^n) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),one_mul]

/-- Exact finite geometric sum needed by the inverse
coefficient recurrence. -/
theorem paperGeometricInverseSum_dot (H : ℝ) (n : ℕ) :
    (∑ k∈Finset.range n,H^(k+1)*(2*H)^(n-(k+1)))=(2*H)^n-H^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hSplit : (∑ k∈Finset.range n,H^(k+1+1)*(2*H)^(n+1-(k+1+1))) =
        H*(∑ k∈Finset.range n,H^(k+1)*(2*H)^(n-(k+1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show n+1-(k+1+1)=n-(k+1) by omega,pow_succ]
      ring
    rw [hSplit,ih]
    simp only [zero_add,Nat.add_sub_cancel,pow_succ]
    ring

/-- Actual inverse analytic coefficient growth, derived by
the actual product A·A^-1=1 near zero and actual Taylor
coefficient convolution. No arbitrary formal inverse is
substituted for the actual function. -/
theorem paperActualInverse_uniform_geometric_dot {P R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R]
    (A : P→ℝ→R) (hA : ∀ p,AnalyticAt ℝ (A p) 0) (h₀ : ∀ p,A p 0=1)
    (hOne : ‖(1:R)‖≤1) (hGeom : paperUniformTaylorGeomBoundDot A) :
    paperUniformTaylorGeomBoundDot (fun p t=>Ring.inverse (A p t)) := by
  obtain ⟨C,K,hC,hK,h⟩ := hGeom
  let H := max 1 C * K
  have hH : 1≤H := by
    dsimp only [H]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hK
  have hA' (p : P) (k : ℕ) (hk : 1≤k) : ‖ordinaryTaylorCoeffDot (A p) k‖≤H^k := by
    have hCk : C≤(max 1 C)^k := by
      have hh : max 1 C≤(max 1 C)^k := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 C) hk
      exact (le_max_right _ _).trans hh
    calc
      _ ≤ C*K^k := h p k
      _ ≤ (max 1 C)^k*K^k := mul_le_mul_of_nonneg_right hCk (pow_nonneg (zero_le_one.trans hK) _)
      _ = H^k := by simp only [H,mul_pow]
  let B := fun p t=>Ring.inverse (A p t)
  have hB (p : P) : AnalyticAt ℝ (B p) 0 := by
    have hi : AnalyticAt ℝ Ring.inverse (A p 0) := by
      rw [h₀ p]
      simpa only [Units.val_one] using (analyticAt_inverse (𝕜:=ℝ) (1:Rˣ))
    exact hi.comp (hA p)
  refine ⟨1,2*H,zero_le_one,by linarith,?_⟩
  intro p n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      simp only [ordinaryTaylorCoeff_zero_dot,h₀,Ring.inverse_one,pow_zero,one_mul]
      exact hOne
    · have hn' : 0<n := Nat.pos_of_ne_zero hn
      have he : (fun t=>A p t*B p t) =ᶠ[𝓝 0] (fun _=>1) := by
        have hu : ∀ᶠ t in 𝓝 0,IsUnit (A p t) :=
          (hA p).continuousAt.eventually (Units.isOpen.eventually_mem
            (show IsUnit (A p 0) by rw [h₀]; exact isUnit_one))
        exact hu.mono fun t ht=>Ring.mul_inverse_cancel _ ht
      have hEq := ordinaryTaylorCoeff_congr_dot he n
      rw [ordinaryTaylorCoeff_mul_dot (A p) (B p) n (hA p).contDiffAt (hB p).contDiffAt,
        ordinaryTaylorCoeff_const_dot,ite_eq_right hn] at hEq
      rw [Finset.sum_range_succ'] at hEq
      simp only [Nat.sub_zero,ordinaryTaylorCoeff_zero_dot,h₀ p,one_mul] at hEq
      have hSolve : ordinaryTaylorCoeffDot (B p) n=
          -(∑ k∈Finset.range n,ordinaryTaylorCoeffDot (A p) (k+1) *
            ordinaryTaylorCoeffDot (B p) (n-(k+1))) := by
        let V := ∑ k∈Finset.range n,ordinaryTaylorCoeffDot (A p) (k+1) *
          ordinaryTaylorCoeffDot (B p) (n-(k+1))
        have hEq' : V+ordinaryTaylorCoeffDot (B p) n=0 := hEq
        calc
          _ = (V+ordinaryTaylorCoeffDot (B p) n)-V := by abel
          _ = -V := by rw [hEq',zero_sub]
      rw [hSolve,norm_neg,one_mul]
      have hSum : ‖∑ k∈Finset.range n,ordinaryTaylorCoeffDot (A p) (k+1) *
            ordinaryTaylorCoeffDot (B p) (n-(k+1))‖ ≤
          ∑ k∈Finset.range n,H^(k+1)*(2*H)^(n-(k+1)) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hnlt : n-(k+1)<n := by omega
        exact (norm_mul_le _ _).trans (mul_le_mul (hA' p (k+1) (by omega))
          (by simpa only [one_mul] using ih (n-(k+1)) hnlt) (norm_nonneg _) (by positivity))
      exact hSum.trans (by rw [paperGeometricInverseSum_dot]; exact sub_le_self _ (by positivity))

#print axioms paperAdjointCoeff_geometric_of_actualRecurrence_dot
#print axioms paperGeometricInverseSum_dot
#print axioms paperActualInverse_uniform_geometric_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

theorem paperActualBasisPureData_adjoint_geometric_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : P→ℝ→Mat d) (I : Set ℝ) (hI : IsOpen I)
    (h₀ : (0:ℝ)∈I) (hData : PaperActualBasisPureDataDot G b q Z I)
    (C : ℝ) (hC : 0≤C) (hBr : ∀ p i j l, |(b p).equivFun ⁅b p i,b p j⁆ l|≤C)
    (hRad : paperUniformTaylorGeomBoundDot (fun p=>paperActualBasisRadialDot G (b p) q (Z p))) :
    paperUniformTaylorGeomBoundDot (fun p=>paperActualBasisAdjointDot G (b p) q (Z p)) ∧
    paperUniformTaylorGeomBoundDot (fun p t=>Ring.inverse (paperActualBasisAdjointDot G (b p) q (Z p) t)) := by
  obtain ⟨C₀,K,hC₀,hK,h⟩ := hRad
  let J := fun p=>paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (b p))
  let L := fun p=>paperActualBasisRadialDot G (b p) q (Z p)
  let A := fun p=>paperActualBasisAdjointDot G (b p) q (Z p)
  have hJ (p : P) : ‖J p‖≤m*(m*C) :=
    paperNormalizedBracketCLM_norm_le_dot (paperBasisAdOperatorDot (b p)) (m*C) (by positivity)
      (by simpa only [Fintype.card_fin] using paperBasisAdOperator_norm_le_dot (b p) C hC (hBr p))
  have hA := paperAdjointCoeff_geometric_of_actualRecurrence_dot J L A (m*(m*C)) C₀ K
    (by positivity) hC₀ hK hJ h
    (fun p=>paperActualBasisPureData_formalAdjoint_dot G b q hq Z I hI h₀ hData p)
  refine ⟨hA,?_⟩
  exact paperActualInverse_uniform_geometric_dot A
    (fun p=>paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) 0
      (hData.localData p 0 h₀).1 (hData.localData p 0 h₀).2.1)
    (fun p=>paperActualBasisAdjoint_zero_dot G (b p) q hq _ (hData.origin p))
    ContinuousLinearMap.norm_id_le hA

#print axioms paperActualBasisPureData_adjoint_geometric_dot
end Flandrin.Graph
