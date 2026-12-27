module
public import WignerSupplementActualAnalyticCoefficientGrowthDot
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Uniform absolute derivative-weighted coefficient sum once
the finite-degree coordinate-tail bound is available. The chosen
radius is independent of the differentiation orders. This is
only the analytic-tail arithmetic, not a singular-Radon bound
or a nondegenerate word determinant statement. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Finset MeasureTheory

/-- The one-axis coefficient majorant after the bounded reference
frame and finite-degree tail factors have been extracted. -/
def analyticScaledTailMajorDot (D m : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)^m * L^n * (1/(2*L))^(n-D)

theorem analyticScaledTailMajor_nonneg_dot (D m : ℕ) (L : ℝ) (hL : 0 < L) (n : ℕ) :
    0 ≤ analyticScaledTailMajorDot D m L n := by
  unfold analyticScaledTailMajorDot
  positivity

theorem analyticScaledTailMajor_summable_dot (D m : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    Summable (analyticScaledTailMajorDot D m L) := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hS : Summable (fun n : ℕ => (n:ℝ)^m*(1/2:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)
  have hShift := (summable_nat_add_iff 1).mpr hS
  have hS' : Summable (fun n : ℕ => ((n:ℝ)+1)^m*(1/2:ℝ)^n) := by
    convert hShift.mul_left (2:ℝ) using 1
    funext n
    push_cast
    rw [pow_succ]
    ring
  have hMajor := hS'.mul_left (L^D*((D:ℝ)+1)^m)
  apply (summable_nat_add_iff D).mp
  apply hMajor.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (analyticScaledTailMajor_nonneg_dot D m L hL' _)]
  unfold analyticScaledTailMajorDot
  have he : ((n:ℝ)+(D:ℝ)+1)^m ≤ (((D:ℝ)+1)*((n:ℝ)+1))^m := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ (D:ℝ) by positivity)]
  have hhalf : L*(1/(2*L)) = (1/2:ℝ) := by field_simp [hL'.ne']
  calc
    _ = L^D * (((n:ℝ)+(D:ℝ)+1)^m * (1/2:ℝ)^n) := by
      rw [Nat.add_sub_cancel, pow_add, ← hhalf, mul_pow]
      push_cast
      ring
    _ ≤ (L^D*((D:ℝ)+1)^m) * (((n:ℝ)+1)^m*(1/2:ℝ)^n) := by
      rw [mul_pow] at he
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1/2:ℝ)^n))
        (by positivity : 0 ≤ L^D)).trans_eq (by ring)

/-- Bounds the finite sum of every derivative-weighted absolutely
summable normalized two-variable Taylor expansion satisfying
the analytic/frame coefficient tail. The local radius is chosen
once, before the two arbitrary derivative orders p,q. -/
theorem uniform_scaled_derivative_weighted_sum_dot
    (D₁ D₂ : ℕ) (K T C : ℝ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ p q : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ δ η : ℝ, 0 < δ → δ ≤ ρ → 0 < η → η ≤ ρ →
      ∀ a : ℕ × ℕ → ℝ,
        (∀ i j : ℕ, |a (i,j)| ≤ C*K^(i+j)*δ^(i-D₁)*η^(j-D₂)) →
      ∀ s : Finset (ℕ × ℕ),
        (∑ k ∈ s, ((k.1:ℝ)+1)^p * ((k.2:ℝ)+1)^q * T^(k.1+k.2) * |a k|) ≤ M := by
  let L := K*T
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hK hT
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let ρ := 1/(2*L)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
    linarith
  refine ⟨ρ,hρ,hρ',?_⟩
  intro p q
  let X := analyticScaledTailMajorDot D₁ p L
  let Y := analyticScaledTailMajorDot D₂ q L
  have hX : ∀ n, 0 ≤ X n := analyticScaledTailMajor_nonneg_dot D₁ p L hL'
  have hY : ∀ n, 0 ≤ Y n := analyticScaledTailMajor_nonneg_dot D₂ q L hL'
  have hsX : Summable X := analyticScaledTailMajor_summable_dot D₁ p L hL
  have hsY : Summable Y := analyticScaledTailMajor_summable_dot D₂ q L hL
  let Mx := ∑' i, X i
  let My := ∑' j, Y j
  refine ⟨C*(Mx*My),mul_nonneg hC (mul_nonneg (tsum_nonneg hX) (tsum_nonneg hY)),?_⟩
  intro δ η hδ hδρ hη hηρ a ha s
  have hTerm (k : ℕ × ℕ) :
      ((k.1:ℝ)+1)^p * ((k.2:ℝ)+1)^q * T^(k.1+k.2) * |a k| ≤ C*(X k.1*Y k.2) := by
    have hd := pow_le_pow_left₀ hδ.le hδρ (k.1-D₁)
    have he := pow_le_pow_left₀ hη.le hηρ (k.2-D₂)
    have ht : 0 ≤ ((k.1:ℝ)+1)^p * ((k.2:ℝ)+1)^q * T^(k.1+k.2) := by positivity
    calc
      _ ≤ (((k.1:ℝ)+1)^p * ((k.2:ℝ)+1)^q * T^(k.1+k.2)) *
          (C*K^(k.1+k.2)*δ^(k.1-D₁)*η^(k.2-D₂)) :=
        mul_le_mul_of_nonneg_left (ha k.1 k.2) ht
      _ ≤ (((k.1:ℝ)+1)^p * ((k.2:ℝ)+1)^q * T^(k.1+k.2)) *
          (C*K^(k.1+k.2)*ρ^(k.1-D₁)*ρ^(k.2-D₂)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
            he (by positivity) (by positivity)) ht
      _ = _ := by
        dsimp only [X,Y,analyticScaledTailMajorDot,ρ,L]
        simp only [mul_pow,pow_add]
        ring
  calc
    _ ≤ ∑ k ∈ s, C*(X k.1*Y k.2) := Finset.sum_le_sum fun k _ => hTerm k
    _ = C*(∑ k ∈ s, X k.1*Y k.2) := by rw [Finset.mul_sum]
    _ ≤ C*(Mx*My) := by
      have hsXY : Summable (fun k : ℕ × ℕ => X k.1*Y k.2) :=
        hsX.mul_of_nonneg hsY hX hY
      have hXY : (∑' k : ℕ × ℕ, X k.1*Y k.2) = Mx*My := by
        calc
          _ = ∑' i, ∑' j, X i*Y j := hsXY.tsum_prod
          _ = ∑' i, X i*My := by
            congr 1
            funext i
            exact hsY.tsum_mul_left _
          _ = Mx*My := hsX.tsum_mul_right _
      exact mul_le_mul_of_nonneg_left
        ((hsXY.sum_le_tsum s (fun k _ => mul_nonneg (hX k.1) (hY k.2))).trans_eq hXY) hC

#print axioms analyticScaledTailMajor_nonneg_dot
#print axioms analyticScaledTailMajor_summable_dot
#print axioms uniform_scaled_derivative_weighted_sum_dot
end Wigner.SupplementPV.AnalyticWordControlDot
