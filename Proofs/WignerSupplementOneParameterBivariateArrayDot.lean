module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology NNReal ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One monomial of total degree n, evaluated in the first i slots on the
first coordinate and in the remaining slots on the second coordinate.
No multinomial factor is needed, since each coefficient occurs once. -/
def oneParamBivMonomialDot (n i : ℕ) (a : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) E :=
  ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun k => if k.1 < i then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight a

theorem oneParamBivMonomial_norm_dot (n i : ℕ) (a : E) :
    ‖oneParamBivMonomialDot n i a‖ ≤ ‖a‖ := by
  unfold oneParamBivMonomialDot
  rw [ContinuousMultilinearMap.norm_smulRight]
  have hnorm :
      ‖(ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
        (fun k => if k.1 < i then ContinuousLinearMap.fst ℝ ℝ ℝ
          else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 := by
    calc
      _ ≤ ‖ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ‖ *
          ∏ k : Fin n, ‖if k.1 < i then ContinuousLinearMap.fst ℝ ℝ ℝ
            else ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 := by
        rw [ContinuousMultilinearMap.norm_mkPiAlgebra,one_mul]
        apply Finset.prod_le_one₀
        · intro k _
          exact norm_nonneg _
        · intro k _
          by_cases hk : k.1 < i
          · simpa only [ite_eq_left hk] using ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
          · simpa only [ite_eq_right hk] using ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg a)

theorem oneParamBivMonomial_diag_dot (n i j : ℕ) (h : i+j=n)
    (a : E) (z : ℝ × ℝ) :
    oneParamBivMonomialDot n i a (fun _ => z) = (z.1^i*z.2^j) • a := by
  subst n
  unfold oneParamBivMonomialDot
  rw [ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_add]
  have hleft (k : Fin i) : (Fin.castAdd j k).1 < i := k.2
  have hright (k : Fin j) : ¬ (Fin.natAdd i k).1 < i := by
    change ¬ i+k.1 < i
    omega
  simp only [hleft,hright,ite_true,ite_false,Finset.prod_const]
  change (z.1^(Finset.univ : Finset (Fin i)).card*z.2^(Finset.univ : Finset (Fin j)).card) • a =
    (z.1^i*z.2^j) • a
  simp only [Finset.card_univ,Fintype.card_fin]

def oneParamBivSeriesDot (a : ℕ → ℕ → E) :
    FormalMultilinearSeries ℝ (ℝ × ℝ) E :=
  fun n => ∑ k ∈ Finset.antidiagonal n, oneParamBivMonomialDot n k.1 (a k.1 k.2)

theorem oneParamBivSeries_diag_dot (a : ℕ → ℕ → E) (n : ℕ) (z : ℝ × ℝ) :
    oneParamBivSeriesDot a n (fun _ => z) =
      ∑ k ∈ Finset.antidiagonal n, (z.1^k.1*z.2^k.2) • a k.1 k.2 := by
  change (ContinuousMultilinearMap.applyAddHom (fun _ : Fin n => z))
    (∑ k ∈ Finset.antidiagonal n, oneParamBivMonomialDot n k.1 (a k.1 k.2)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact oneParamBivMonomial_diag_dot n k.1 k.2 (Finset.mem_antidiagonal.mp hk) _ _

theorem oneParamBivSeries_norm_dot (a : ℕ → ℕ → E) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 1 ≤ K)
    (ha : ∀ i j, ‖a i j‖ ≤ C*K^(i+j)) (n : ℕ) :
    ‖oneParamBivSeriesDot a n‖ ≤ C*(2*K)^n := by
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
  calc
    _ ≤ ∑ k ∈ Finset.antidiagonal n, ‖oneParamBivMonomialDot n k.1 (a k.1 k.2)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.antidiagonal n, C*K^n := by
      apply Finset.sum_le_sum
      intro k hk
      exact (oneParamBivMonomial_norm_dot n k.1 (a k.1 k.2)).trans
        (by simpa only [Finset.mem_antidiagonal.mp hk] using ha k.1 k.2)
    _ = ((n:ℝ)+1)*(C*K^n) := by simp
    _ ≤ (2:ℝ)^n*(C*K^n) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = C*(2*K)^n := by rw [mul_pow]; ring

/-- An arbitrary geometric coefficient array defines an absolutely
convergent double power series on a common square. -/
theorem oneParamBivArray_abs_dot (a : ℕ → ℕ → E) (C K x y : ℝ)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (ha : ∀ i j, ‖a i j‖ ≤ C*K^(i+j))
    (hx : K*|x| ≤ 1/2) (hy : K*|y| ≤ 1/2) :
    Summable (fun k : ℕ × ℕ => ‖(x^k.1*y^k.2) • a k.1 k.2‖) := by
  let G := fun n : ℕ => (1/2:ℝ)^n
  have hG₀ (n : ℕ) : 0 ≤ G n := by dsimp [G]; positivity
  have hG : Summable G := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hGG : Summable (fun k : ℕ × ℕ => G k.1*G k.2) := hG.mul_of_nonneg hG hG₀ hG₀
  apply (hGG.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
  calc
    _ ≤ (|x|^k.1*|y|^k.2)*(C*K^(k.1+k.2)) :=
      mul_le_mul_of_nonneg_left (ha k.1 k.2) (by positivity)
    _ = C*((K*|x|)^k.1*(K*|y|)^k.2) := by rw [pow_add,mul_pow,mul_pow]; ring
    _ ≤ C*(G k.1*G k.2) := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) (pow_le_pow_left₀ (by positivity) hy _)
        (by positivity) (hG₀ _)) hC

def oneParamBivArrayEvalDot (a : ℕ → ℕ → E) (x y : ℝ) : E :=
  ∑' k : ℕ × ℕ, (x^k.1*y^k.2) • a k.1 k.2

section Complete
variable [CompleteSpace E]

/-- The convergent double series defines an actual analytic function,
using homogeneous continuous multilinear maps and a positive radius.
This is the analytic, rather than solely formal or smooth, receiver
for a shifted coefficient array. -/
theorem oneParamBivArray_analytic_dot (a : ℕ → ℕ → E) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (ha : ∀ i j, ‖a i j‖ ≤ C*K^(i+j)) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => oneParamBivArrayEvalDot a z.1 z.2) 0 := by
  let r : ℝ≥0 := ⟨1/(2*K),by positivity⟩
  have hr : 0 < r := by change 0 < 1/(2*K); positivity
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK).ne'
  have hkr : (2*K)*(r:ℝ)=1 := by
    change (2*K)*(1/(2*K))=1
    field_simp [hK0]
  let p := oneParamBivSeriesDot a
  have hrad : (r:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    calc
      _ ≤ (C*(2*K)^n)*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (oneParamBivSeries_norm_dot a C K hC hK ha n) (by positivity)
      _ = C := by rw [mul_assoc,← mul_pow,hkr,one_pow,mul_one]
  refine ⟨p,(r:ℝ≥0∞),⟨hrad,by exact_mod_cast hr,?_⟩⟩
  intro z hz
  rw [zero_add]
  have hzn : (↑‖z‖₊:ℝ≥0∞) < (r:ℝ≥0∞) := mem_eball_zero_iff.mp hz
  have hzr : ‖z‖ < (r:ℝ) := by exact_mod_cast hzn
  have hz₁ : |z.1| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact le_max_left _ _
  have hz₂ : |z.2| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs,Prod.norm_def]
    exact le_max_right _ _
  have hkr' : K*(r:ℝ)=1/2 := by
    calc
      _ = ((2*K)*(r:ℝ))/2 := by ring
      _ = _ := by rw [hkr]
  have hx : K*|z.1| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hz₁.trans hzr.le) (zero_le_one.trans hK)).trans_eq hkr'
  have hy : K*|z.2| ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (hz₂.trans hzr.le) (zero_le_one.trans hK)).trans_eq hkr'
  let A := fun k : ℕ × ℕ => (z.1^k.1*z.2^k.2) • a k.1 k.2
  have hSum : HasSum A (oneParamBivArrayEvalDot a z.1 z.2) :=
    (oneParamBivArray_abs_dot a C K z.1 z.2 hC hK ha hx hy).of_norm.hasSum
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hSigma : HasSum (fun w : Σ n : ℕ, Finset.antidiagonal n => A (e w))
      (oneParamBivArrayEvalDot a z.1 z.2) := e.hasSum_iff.mpr hSum
  have hFiber (n : ℕ) : HasSum (fun k : Finset.antidiagonal n => A (e ⟨n,k⟩))
      (p n (fun _ => z)) := by
    change HasSum (fun k : Finset.antidiagonal n => A k.1)
      (oneParamBivSeriesDot a n (fun _ => z))
    rw [oneParamBivSeries_diag_dot]
    change HasSum (fun k : Finset.antidiagonal n => A k.1)
      (∑ k ∈ Finset.antidiagonal n, A k)
    rw [← Finset.sum_coe_sort]
    exact hasSum_fintype _
  exact hSigma.sigma hFiber

end Complete

#check oneParamBivMonomialDot
#print axioms oneParamBivMonomialDot
#check oneParamBivMonomial_norm_dot
#print axioms oneParamBivMonomial_norm_dot
#check oneParamBivMonomial_diag_dot
#print axioms oneParamBivMonomial_diag_dot
#check oneParamBivSeriesDot
#print axioms oneParamBivSeriesDot
#check oneParamBivSeries_diag_dot
#print axioms oneParamBivSeries_diag_dot
#check oneParamBivSeries_norm_dot
#print axioms oneParamBivSeries_norm_dot
#check oneParamBivArray_abs_dot
#print axioms oneParamBivArray_abs_dot
#check oneParamBivArrayEvalDot
#print axioms oneParamBivArrayEvalDot
#check oneParamBivArray_analytic_dot
#print axioms oneParamBivArray_analytic_dot

end Wigner.Supplement51.Parametric
