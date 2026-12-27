module
public import PaperOneTrapassoGapRank

@[expose] public section

/-!
# Actual finite near-family harmonic decay and scalar normalization

The true near family count is at most 5Ns/t; its actual curvature
weight sum is consequently at most 600 (Ns/t)^(1/4). This module
also verifies the exact scalar normalization of the Schur row
constant resulting from 3N active large cells, the pointwise
oscillatory 18/(N²s) estimate and the geometric-mean integration
width 3 sqrt(Nts).
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators

theorem fourthRoot_one_dot : fourthRootDot 1=1 := by simp [fourthRootDot]

theorem fourthRoot_five_le_two_dot : fourthRootDot 5≤2 := by
  have h := fourthRoot_monotone_dot (show (5:ℝ)≤16 by norm_num)
  have h16 : fourthRootDot 16=2 := by
    rw [fourthRootDot, show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4),show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  rwa [h16] at h

theorem longGap_near_sum_bound_dot {ι : Type*} (T : Finset ι) (c : ι→ℝ)
    {a s t N : ℝ} (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 1≤N)
    (hD : (↑T : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)))
    (hOrder : ∀ j∈T,a+s≤c j ∨ c j+t≤a ∨ (a=c j ∧ a+s=c j+t))
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : ∀ j∈T,1<4*t^2*(∫ q in cellNonupleDot (c j) (c j+t),κ q)) :
    (∑ j∈nearLongSmallCellsDot T c a s t N,
      longGapReciprocalDot a (a+s) (c j) (c j+t) t κ)≤
      600*fourthRootDot (N*(s/t)) := by
  let A := nearLongSmallCellsDot T c a s t N
  let F := fourthRootDot (N*(s/t))
  have hsub : A⊆T := Finset.filter_subset _ _
  have hAD : (↑A : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)) :=
    fun i hi j hj hne=>hD (hsub hi) (hsub hj) hne
  have hSum := longGap_reciprocal_sum_dot A c (show a<a+s by linarith) ht hAD
    (fun j hj=>hOrder j (hsub hj)) κ hκ hκ0 (fun j hj=>hBad j (hsub hj))
  have hCard := nearLongSmallCells_count_dot T c hs ht hts hN hD (a:=a)
  have hCard' : (A.card:ℝ)≤5*(N*(s/t)) := by
    simpa only [A,mul_assoc] using hCard
  have hq : 1≤s/t := (le_div_iff₀ ht).2 (by simpa only [one_mul] using hts)
  have hQ : 1≤N*(s/t) := by
    calc
      (1:ℝ) = 1*1 := (one_mul 1).symm
      _ ≤ N*(s/t) := mul_le_mul hN hq (by norm_num) (by linarith)
  have hF1 : 1≤F := by
    simpa only [F,fourthRoot_one_dot] using fourthRoot_monotone_dot hQ
  have hRootCard : fourthRootDot (A.card:ℝ)≤2*F := by
    calc
      _ ≤ fourthRootDot (5*(N*(s/t))) := fourthRoot_monotone_dot hCard'
      _ = fourthRootDot 5*F :=
        fourthRoot_mul_dot (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right fourthRoot_five_le_two_dot (fourthRoot_nonneg_dot _)
  change (∑ j∈A,longGapReciprocalDot a (a+s) (c j) (c j+t) t κ)≤600*F
  linarith [hSum,hRootCard,hF1]

/-- Exact relation between the geometric-mean width and the
fourth root of the real scale ratio. -/
theorem longScale_sqrt_fourthRoot_dot {s t N : ℝ}
    (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    Real.sqrt (N*t*s)*(fourthRootDot (N*(s/t)))^2=N*s := by
  have hF2 : (fourthRootDot (N*(s/t)))^2=Real.sqrt (N*(s/t)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  rw [hF2,← Real.sqrt_mul (by positivity : 0≤N*t*s)]
  have hEq : (N*t*s)*(N*(s/t))=(N*s)^2 := by
    field_simp [ne_of_gt ht]
  rw [hEq,Real.sqrt_sq (by positivity : 0≤N*s)]

theorem longScale_row_constant_dot {s t N : ℝ}
    (hs : 0<s) (ht : 0<t) (hN : 0<N) :
    (3*N)*((18/(N^2*s))*(3*Real.sqrt (N*t*s))*
       (600*fourthRootDot (N*(s/t))))=
      97200/fourthRootDot (N*(s/t)) := by
  let F := fourthRootDot (N*(s/t))
  have hF0 : 0<F := by
    unfold F fourthRootDot
    positivity
  have hId : Real.sqrt (N*t*s)*F^2=N*s := longScale_sqrt_fourthRoot_dot hs ht hN
  change (3*N)*((18/(N^2*s))*(3*Real.sqrt (N*t*s))*(600*F))=97200/F
  apply (eq_div_iff hF0.ne').2
  calc
    _ = 97200*(Real.sqrt (N*t*s)*F^2)/(N*s) := by
      field_simp [ne_of_gt hs,ne_of_gt hN]
      ring
    _ = _ := by rw [hId]; field_simp [ne_of_gt hs,ne_of_gt hN]

#print axioms fourthRoot_one_dot
#print axioms fourthRoot_five_le_two_dot
#print axioms longGap_near_sum_bound_dot
#print axioms longScale_sqrt_fourthRoot_dot
#print axioms longScale_row_constant_dot
end Wigner.PaperOneTrapasso
