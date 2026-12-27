module
public import WignerSupplementActualMatrixSymmetricRadialDot
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! Actual analytic coefficient growth, in ordinary rather than
factorial-rescaled Taylor coefficients. The symmetric body has
a finite convolution of one-variable analytic coefficients, so
its bivariate coefficients have a common geometric majorant.
This is the analytic input to the separately developed finite
degree-restricted coordinate/frame tail theorem. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Finset Filter
open scoped ContDiff Topology BigOperators ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem ordinaryTaylorCoeff_analytic_geometric_dot (f : ℝ → E)
    (hf : AnalyticAt ℝ f 0) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ n : ℕ, ‖ordinaryTaylorCoeffDot f n‖ ≤ C*K^n := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨s,hs,hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.radius_pos
  have hs' : 0 < s := by exact_mod_cast hs
  obtain ⟨B,hB,hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs' hsr
  let C := max 1 B
  let K := max 1 ((s:ℝ)⁻¹)
  refine ⟨C,K,le_max_left _ _,le_max_left _ _,?_⟩
  intro n
  have he : ordinaryTaylorCoeffDot f n = p n (fun _ => (1:ℝ)) := by
    have h := hp.factorial_smul (1:ℝ) n
    change n.factorial • p n (fun _ => (1:ℝ)) = iteratedDeriv n f 0 at h
    unfold ordinaryTaylorCoeffDot
    rw [←h,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_smul]
  rw [he]
  calc
    _ ≤ ‖p n‖ * ∏ j : Fin n, ‖(1:ℝ)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖p n‖ := by simp
    _ ≤ B / (s:ℝ)^n := hbound n
    _ = B*((s:ℝ)⁻¹)^n := by rw [div_eq_mul_inv,inv_pow]
    _ ≤ C*K^n := mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
      (le_trans zero_le_one (le_max_left _ _))

theorem paper_three_plus_le_geometric_dot (n : ℕ) : n+3 ≤ 3*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      n+1+3 ≤ 2*(n+3) := by omega
      _ ≤ 2*(3*2^n) := Nat.mul_le_mul_left 2 ih
      _ = 3*2^(n+1) := by rw [pow_succ]; ring

/-- The genuine bivariate convolution grows at most geometrically;
the number j+1 of terms can be absorbed into a factor 2^j. -/
theorem symmetricRadialBodyCoeff_geometric_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (LX LY : ℕ → E) (AX AY : ℕ → E →L[ℝ] E)
    (C K : ℝ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hLX : ∀ n, ‖LX n‖ ≤ C*K^n) (hLY : ∀ n, ‖LY n‖ ≤ C*K^n)
    (hAX : ∀ n, ‖AX n‖ ≤ C*K^n) (hAY : ∀ n, ‖AY n‖ ≤ C*K^n)
    (i j : ℕ) :
    ‖symmetricRadialBodyCoeffDot LX LY
      (fun n => (AX n).toLinearMap) (fun n => (AY n).toLinearMap) i j‖ ≤
        3*C^3*(2*K)^(i+j) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let D := C^3*K^(i+j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hTerm (k : ℕ) (hk : k ≤ j) : ‖AY k (AX i (LY (j-k)))‖ ≤ D := by
    calc
      _ ≤ ‖AY k‖*(‖AX i‖*‖LY (j-k)‖) :=
        ((AY k).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((AX i).le_opNorm _) (norm_nonneg _))
      _ ≤ (C*K^k)*((C*K^i)*(C*K^(j-k))) :=
        mul_le_mul (hAY k) (mul_le_mul (hAX i) (hLY (j-k)) (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = C^3*(K^i*K^(j-k)*K^k) := by ring
      _ = D := by
        rw [←pow_add,←pow_add]
        have he : i+(j-k)+k=i+j := by omega
        simp only [he,D]
  have hSum : ‖∑ k ∈ range (j+1), AY k (AX i (LY (j-k)))‖ ≤ ((j+1:ℕ):ℝ)*D := by
    calc
      _ ≤ ∑ k ∈ range (j+1), ‖AY k (AX i (LY (j-k)))‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range (j+1), D := Finset.sum_le_sum fun k hk =>
        hTerm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = _ := by simp [nsmul_eq_mul]
  have hC2 : C^2 ≤ C^3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
  have hC1 : C ≤ C^3 := by nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr hC),hC2]
  have hSecond : ‖AY j (LX i)‖ ≤ D := by
    calc
      _ ≤ ‖AY j‖*‖LX i‖ := (AY j).le_opNorm _
      _ ≤ (C*K^j)*(C*K^i) := mul_le_mul (hAY j) (hLX i) (norm_nonneg _) (by positivity)
      _ = C^2*K^(i+j) := by rw [pow_add]; ring
      _ ≤ D := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hLast : ‖if i = 0 then LY j else 0‖ ≤ D := by
    by_cases hi : i = 0
    · subst i
      simp only [ite_true,D,zero_add]
      exact (hLY j).trans (mul_le_mul_of_nonneg_right hC1 (by positivity))
    · simp only [hi,ite_false,norm_zero]
      exact hD
  have hThree : (j:ℝ)+3 ≤ 3*(2:ℝ)^j := by
    exact_mod_cast paper_three_plus_le_geometric_dot j
  have hPow : (2:ℝ)^j ≤ (2:ℝ)^(i+j) := by
    rw [pow_add]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  unfold symmetricRadialBodyCoeffDot
  change ‖(∑ k ∈ range (j+1), AY k (AX i (LY (j-k)))) + AY j (LX i) +
      (if i = 0 then LY j else 0)‖ ≤ _
  calc
    _ ≤ ‖∑ k ∈ range (j+1), AY k (AX i (LY (j-k)))‖ + ‖AY j (LX i)‖ +
        ‖if i = 0 then LY j else 0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((j+1:ℕ):ℝ)*D+D+D := add_le_add (add_le_add hSum hSecond) hLast
    _ = ((j:ℝ)+3)*D := by push_cast; ring
    _ ≤ (3*(2:ℝ)^(i+j))*D :=
      mul_le_mul_of_nonneg_right (hThree.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))) hD
    _ = _ := by dsimp [D]; rw [mul_pow]; ring

theorem ordinaryBivariate_actualBody_geometric_dot
    (LX LY : ℝ → E) (AX AY : ℝ → E →L[ℝ] E)
    (hLX : AnalyticAt ℝ LX 0) (hLY : AnalyticAt ℝ LY 0)
    (hAX : AnalyticAt ℝ AX 0) (hAY : AnalyticAt ℝ AY 0) :
    ∃ M R : ℝ, 1 ≤ M ∧ 1 ≤ R ∧ ∀ i j : ℕ,
      ‖ordinaryBivariateTaylorCoeffDot (actualSymmetricRadialBodyDot LX LY AX AY) i j‖ ≤
        M*R^(i+j) := by
  obtain ⟨Cx,Kx,hCx,hKx,hx⟩ := ordinaryTaylorCoeff_analytic_geometric_dot LX hLX
  obtain ⟨Cy,Ky,hCy,hKy,hy⟩ := ordinaryTaylorCoeff_analytic_geometric_dot LY hLY
  obtain ⟨Ca,Ka,hCa,hKa,ha⟩ := ordinaryTaylorCoeff_analytic_geometric_dot AX hAX
  obtain ⟨Cb,Kb,hCb,hKb,hb⟩ := ordinaryTaylorCoeff_analytic_geometric_dot AY hAY
  let C := max (max Cx Cy) (max Ca Cb)
  let K := max (max Kx Ky) (max Ka Kb)
  have hC : 1 ≤ C := hCx.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK : 1 ≤ K := hKx.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hmono {D S : ℝ} (hD : 1 ≤ D) (hS : 1 ≤ S) (hDC : D ≤ C) (hSK : S ≤ K)
      (n : ℕ) : D*S^n ≤ C*K^n :=
    mul_le_mul hDC (pow_le_pow_left₀ (zero_le_one.trans hS) hSK _)
      (by positivity) (zero_le_one.trans hC)
  have hx' (n : ℕ) := (hx n).trans (hmono hCx hKx
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) n)
  have hy' (n : ℕ) := (hy n).trans (hmono hCy hKy
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) n)
  have ha' (n : ℕ) := (ha n).trans (hmono hCa hKa
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) n)
  have hb' (n : ℕ) := (hb n).trans (hmono hCb hKb
    ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) n)
  have hC3 : 1 ≤ C^3 := one_le_pow₀ hC
  refine ⟨3*C^3,2*K,by linarith,hK.trans (by linarith),?_⟩
  intro i j
  rw [actualSymmetricRadialBody_coeff_dot LX LY AX AY hLX.contDiffAt hLY.contDiffAt
    hAX.contDiffAt hAY.contDiffAt i j]
  exact symmetricRadialBodyCoeff_geometric_dot _ _ _ _ C K hC hK hx' hy' ha' hb' i j

#print axioms ordinaryTaylorCoeff_analytic_geometric_dot
#print axioms symmetricRadialBodyCoeff_geometric_dot
#print axioms ordinaryBivariate_actualBody_geometric_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot
open scoped Matrix.Norms.Operator

/-- Actual geometric growth of the literal mixed matrix body
coefficients. This uses the actual local analytic identity proved
in the previous module; no independent generic Taylor bound is
assumed on the physical comparison surface. -/
theorem paperActualSymmetricMatrixBody_geometric_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    ∃ C K : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ ∀ i j : ℕ,
      ‖ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) i j‖ ≤ C*K^(i+j) := by
  obtain ⟨C,K,hC,hK,h⟩ := ordinaryBivariate_actualBody_geometric_dot
    (paperMatrixRadialBodyDot X) (paperMatrixRadialBodyDot Y)
    (paperMatrixAdjointDot X) (paperMatrixAdjointDot Y)
    (paperMatrixRadialBody_analytic_dot X hX hX₀) (paperMatrixRadialBody_analytic_dot Y hY hY₀)
    (paperMatrixAdjoint_analytic_dot X hX hX₀) (paperMatrixAdjoint_analytic_dot Y hY hY₀)
  refine ⟨C,K,hC,hK,?_⟩
  intro i j
  rw [paperOrdinaryBivariateTaylorCoeff_congr_dot
    (paperActualSymmetricMatrixBody_eventually_eq_dot X Y hX hY hX₀ hY₀) i j]
  exact h i j

#print axioms paperActualSymmetricMatrixBody_geometric_dot
end Flandrin.Graph
