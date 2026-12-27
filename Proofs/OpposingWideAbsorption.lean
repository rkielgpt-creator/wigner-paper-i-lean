module
public import OpposingWideExponent

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open scoped Real ContDiff

def gaussianCost (c A : ℝ) (N : ℕ) :=
  (N.factorial:ℝ)^2 * A^N * (2/c)^N * Real.exp (c/2)

theorem slice_cexp {N : ℕ} {c M Q t : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hM : 1 ≤ M) (hc : 0 < c) (hc' : c ≤ 2) (hQ : 0 ≤ Q)
    (hre : (f t).re ≤ -c*Q) (hjet : ∀ j ≤ N, ‖iteratedDeriv j f t‖ ≤ M*(1+Q))
    {n : ℕ} (hn : n ≤ N) :
    ‖iteratedDeriv n (fun x => Complex.exp (f x)) t‖ ≤
      gaussianCost c M N * Real.exp (-(c/2)*Q) := by
  have hjet' : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f t‖ ≤ M*(1+Q) := by
    intro j _ hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hjet j (hj.trans hn)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (gaussian_jet_absorption isOpen_univ hf.contDiffOn (mem_univ t) n
    hM hc hQ hre hjet').trans ?_
  have hm := zero_lt_one.trans_le hM
  have h₁ : 1 ≤ 2/c := (one_le_div hc).mpr hc'
  have hh : (n.factorial:ℝ) ≤ (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hn
  unfold gaussianCost
  gcongr

def weight (x : Four) : ℝ := ((1+‖x‖^2)^3)⁻¹

theorem weight_pos (x : Four) : 0 < weight x := by unfold weight; positivity

def decayCost (c : ℝ) : ℝ := 8^6*((Nat.factorial 6:ℝ)*(2/c)^6*Real.exp (c/2))

theorem gaussian_weight {c K k q Q : ℝ} (hc : 0 < c) (hK : 0 < K) (hk : |k| ≤ 3)
    (hq : 0 < q) (hq' : q ≤ 1) (X Y : Four)
    (he : Q = energy K k (farP q (coord X) (coord Y)) (coord Y)) :
    Real.exp (-c*Q) ≤ decayCost c * (2+K)^12 * weight X * weight Y := by
  have ht := position_control hK hk hq hq' X Y
  dsimp only at ht
  rw [← he] at ht
  have hQ : 0 ≤ Q := he.symm ▸ energy_nonneg _ _ _ _
  have hh := polynomial_gaussian_absorption 6 hc hQ
  have hh' := hh.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ)))
  unfold weight
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  have hm := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 8^6*(2+K)^12 by positivity)
  unfold decayCost
  linarith only [hm]

theorem absorb_slice {c Q C q K k t : ℝ} {N n : ℕ} (X Y : Four)
    (hc : 0 < c) (hc' : c ≤ 2) (hC : 1 ≤ C)
    (hK : 0 < K) (hk : |k| ≤ 3) (hq : 0 < q) (hq' : q ≤ 1)
    (he : Q = energy K k (farP q (coord X) (coord Y)) (coord Y))
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hre : (f t).re ≤ -c*Q)
    (hjet : ∀ j ≤ N, ‖iteratedDeriv j f t‖ ≤ C*(2+K)^3*(1+Q)) (hn : n ≤ N) :
    ‖iteratedDeriv n (fun x => Complex.exp (f x)) t‖ ≤
      (gaussianCost c C N * decayCost (c/2)) * (2+K)^(3*N+12) * weight X * weight Y := by
  have hQ : 0 ≤ Q := he.symm ▸ energy_nonneg _ _ _ _
  have hM := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (n:=3) (by linarith : 1 ≤ 2+K))
  have hx : 0 ≤ gaussianCost c (C*(2+K)^3) N := by unfold gaussianCost; positivity
  refine (slice_cexp hf hM hc hc' hQ hre hjet hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (gaussian_weight (half_pos hc) hK hk hq hq' X Y he) hx).trans_eq ?_
  unfold gaussianCost
  rw [pow_add,pow_mul,mul_pow]
  ring

#print axioms slice_cexp
#print axioms weight_pos
#print axioms gaussian_weight
#print axioms absorb_slice
end Wigner.Opposing.Tube.Wide
