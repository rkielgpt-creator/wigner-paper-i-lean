module
public import WignerSupplementActualAnalyticCoefficientGrowthDot
public import WignerSupplementBivariateTaylorConvergenceDot
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

/-! Actual absolutely convergent mixed Taylor expansion, not just
a formal bivariate coefficient array. A genuine analytic germ and
a geometric coefficient bound yield one common square and the
unconditional sum on ℕ × ℕ. The actual symmetric matrix radial
body supplies both inputs. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter
open scoped Topology NNReal ENNReal BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem ordinaryBivariateTaylor_hasSum_abs_dot (f : ℝ → ℝ → E)
    (hf : AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2) 0)
    (C K : ℝ) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hcoef : ∀ i j : ℕ, ‖ordinaryBivariateTaylorCoeffDot f i j‖ ≤ C*K^(i+j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ →
      Summable (fun k : ℕ × ℕ => ‖(x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2‖) ∧
      HasSum (fun k : ℕ × ℕ => (x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2)
        (f x y) := by
  obtain ⟨s,hs,hsum⟩ := ordinaryBivariateTaylor_iterated_hasSum_dot f hf
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let ρ := min ((s:ℝ)/2) (1/(2*K))
  have hρ : 0 < ρ := by dsimp [ρ]; exact lt_min (by positivity) (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro x y hx hy
  have hρs : ρ < (s:ℝ) := (min_le_left _ _).trans_lt (by linarith)
  have hx_s : ‖x‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖x‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hx.trans_lt hρs
  have hy_s : ‖y‖₊ < s := by
    apply NNReal.coe_lt_coe.mp
    change ‖y‖ < (s:ℝ)
    rw [Real.norm_eq_abs]
    exact hy.trans_lt hρs
  obtain ⟨hOuter,hInner⟩ := hsum x y hx_s hy_s
  have hkx : K*|x| ≤ (1/2:ℝ) := by
    calc
      _ ≤ K*(1/(2*K)) := mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hK'.le
      _ = _ := by field_simp [hK'.ne']
  have hky : K*|y| ≤ (1/2:ℝ) := by
    calc
      _ ≤ K*(1/(2*K)) := mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) hK'.le
      _ = _ := by field_simp [hK'.ne']
  let G := fun n : ℕ => (1/2:ℝ)^n
  have hG₀ (n : ℕ) : 0 ≤ G n := by dsimp [G]; positivity
  have hG : Summable G := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hGG : Summable (fun k : ℕ × ℕ => G k.1*G k.2) := hG.mul_of_nonneg hG hG₀ hG₀
  let a := fun k : ℕ × ℕ => (x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot f k.1 k.2
  have ha (k : ℕ × ℕ) : ‖a k‖ ≤ C*(G k.1*G k.2) := by
    dsimp only [a]
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    calc
      _ ≤ (|x|^k.1*|y|^k.2)*(C*K^(k.1+k.2)) :=
        mul_le_mul_of_nonneg_left (hcoef k.1 k.2) (by positivity)
      _ = C*((K*|x|)^k.1*(K*|y|)^k.2) := by rw [pow_add,mul_pow,mul_pow]; ring
      _ ≤ C*(G k.1*G k.2) := mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hkx _) (pow_le_pow_left₀ (by positivity) hky _)
          (by positivity) (hG₀ _)) hC₀
  have habs : Summable (fun k => ‖a k‖) := (hGG.mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) ha
  have hFiber (i : ℕ) : HasSum (fun j => a (i,j)) (x^i • ordinaryTaylorCoeffDot (fun t => f t y) i) := by
    simpa only [a,smul_smul] using (hInner i).const_smul (x^i)
  have hA := habs.of_norm.hasSum
  have hA' := hA.prod_fiberwise hFiber
  have he := hA'.unique hOuter
  rw [he] at hA
  exact ⟨habs,hA⟩

/-- Actual analytic two-variable symmetric-body formula, using
continuous evaluation, not a formal sequence of coefficients. -/
theorem actualSymmetricRadialBody_analytic_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (LX LY : ℝ → E) (AX AY : ℝ → E →L[ℝ] E)
    (hLX : AnalyticAt ℝ LX 0) (hLY : AnalyticAt ℝ LY 0)
    (hAX : AnalyticAt ℝ AX 0) (hAY : AnalyticAt ℝ AY 0) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => actualSymmetricRadialBodyDot LX LY AX AY z.1 z.2) 0 := by
  let : IsBoundedSMul (E →L[ℝ] E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v => A.le_opNorm v)
  let : IsScalarTower ℝ (E →L[ℝ] E) E := ⟨fun _ _ _ => rfl⟩
  have hx : AnalyticAt ℝ (fun z : ℝ×ℝ => LX z.1) 0 :=
    hLX.compContinuousLinearMap (u:=ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hy : AnalyticAt ℝ (fun z : ℝ×ℝ => LY z.2) 0 :=
    hLY.compContinuousLinearMap (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha : AnalyticAt ℝ (fun z : ℝ×ℝ => AX z.1) 0 :=
    hAX.compContinuousLinearMap (u:=ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hb : AnalyticAt ℝ (fun z : ℝ×ℝ => AY z.2) 0 :=
    hAY.compContinuousLinearMap (u:=ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact ((hb.smul (ha.smul hy)).add (hb.smul hx)).add hy

#print axioms ordinaryBivariateTaylor_hasSum_abs_dot
#print axioms actualSymmetricRadialBody_analytic_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot
open scoped Matrix.Norms.Operator

/-- The literal actual matrix radial body equals its ordinary
bigraded Taylor series on a common positive square. -/
theorem paperActualSymmetricMatrixBody_hasSum_abs_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ →
      Summable (fun k : ℕ × ℕ =>
        ‖(x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) k.1 k.2‖) ∧
      HasSum (fun k : ℕ × ℕ =>
        (x^k.1*y^k.2) • ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y) k.1 k.2)
        (paperActualSymmetricMatrixBodyDot X Y x y) := by
  have h := actualSymmetricRadialBody_analytic_dot
    (paperMatrixRadialBodyDot X) (paperMatrixRadialBodyDot Y)
    (paperMatrixAdjointDot X) (paperMatrixAdjointDot Y)
    (paperMatrixRadialBody_analytic_dot X hX hX₀) (paperMatrixRadialBody_analytic_dot Y hY hY₀)
    (paperMatrixAdjoint_analytic_dot X hX hX₀) (paperMatrixAdjoint_analytic_dot Y hY hY₀)
  have h' : AnalyticAt ℝ (fun z : ℝ×ℝ => paperActualSymmetricMatrixBodyDot X Y z.1 z.2) 0 :=
    h.congr (paperActualSymmetricMatrixBody_eventually_eq_dot X Y hX hY hX₀ hY₀).symm
  obtain ⟨C,K,hC,hK,hcoef⟩ := paperActualSymmetricMatrixBody_geometric_dot X Y hX hY hX₀ hY₀
  exact ordinaryBivariateTaylor_hasSum_abs_dot _ h' C K hC hK hcoef

#print axioms paperActualSymmetricMatrixBody_hasSum_abs_dot
end Flandrin.Graph
