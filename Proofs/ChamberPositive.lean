module
public import Chamber
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section

namespace Flandrin
open MeasureTheory
noncomputable section

/-- A real exponential sum with distinct exponents that vanishes at as many ordered
nodes as there are exponents has all coefficients zero. Divide by the first
exponential and apply Rolle's theorem in each gap between consecutive nodes. -/
theorem exp_sum_unique {n : ℕ} (r c x : Fin n → ℝ) (hr : Function.Injective r)
    (hx : StrictMono x) (he : ∀ j, ∑ i, c i * Real.exp (r i * x j) = 0) :
    ∀ i, c i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let b (i : Fin n) := r i.succ - r 0
    let d (i : Fin n) := c i.succ * b i
    let F (t : ℝ) := c 0 + ∑ i : Fin n, c i.succ * Real.exp (b i * t)
    let G (t : ℝ) := ∑ i : Fin n, d i * Real.exp (b i * t)
    have hF (j : Fin (n + 1)) : F (x j) = 0 := by
      have h := congrArg (fun z : ℝ => z / Real.exp (r 0 * x j)) (he j)
      rw [Finset.sum_div, Fin.sum_univ_succ] at h
      simpa only [F, b, sub_mul, Real.exp_sub, mul_div_assoc, div_self (Real.exp_ne_zero _),
        mul_one, zero_div] using h
    have hderiv (t : ℝ) : HasDerivAt F (G t) t := by
      unfold F G
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro i _
      have hi : HasDerivAt (fun s : ℝ => b i * s) (b i) t := by
        simpa using (hasDerivAt_id' t).const_mul (b i)
      rw [show d i * Real.exp (b i * t) = c i.succ * (Real.exp (b i * t) * b i) by
        dsimp [d]; ring]
      exact hi.exp.const_mul _
    have hcont : Continuous F := continuous_iff_continuousAt.mpr fun t =>
      (hderiv t).continuousAt
    have gap (i : Fin n) : ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), G y = 0 :=
      exists_hasDerivAt_eq_zero (hx Fin.castSucc_lt_succ) hcont.continuousOn
        ((hF i.castSucc).trans (hF i.succ).symm) (fun t _ => hderiv t)
    choose y hy hyG using gap
    have hym : StrictMono y := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := hij
      exact (hy i).2.trans_le ((hx.monotone hle).trans (hy j).1.le)
    have hb : Function.Injective b := by
      intro i j hij
      exact Fin.succ_injective n (hr (sub_left_inj.mp hij))
    have hd := ih b d y hb hym hyG
    have hs (i : Fin n) : c i.succ = 0 :=
      (mul_eq_zero.mp (hd i)).resolve_right (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))
    exact Fin.cases (by simpa [F, hs] using hF 0) hs

/-- Distinct real rates give a nonsingular exponential matrix at any strictly
ordered real nodes, including the empty matrix. -/
theorem eAlt_det_ne_zero {n : ℕ} (a x : Fin n → ℝ) (ha : Function.Injective a)
    (hx : StrictMono x) : (eAlt a x).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  apply hv
  funext i
  refine exp_sum_unique (fun k => -a k) v x (fun _ _ h => ha (neg_injective h)) hx ?_ i
  intro j
  simpa [Matrix.vecMul, dotProduct, eAlt, neg_mul] using congrFun hker j

/-- The normalized determinant is strictly positive at every point of the ordered
chamber whenever its normalizer is nonzero. The row order can be arbitrary. -/
theorem eAlt_density_pos {n : ℕ} (a x : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (hx : StrictMono x)
    (hZ : (∫ y in chamber n, (eAlt a y).det ∂orthant n) ≠ 0) :
    0 < (eAlt a x).det / (∫ y in chamber n, (eAlt a y).det ∂orthant n) := by
  rw [div_pos_iff, ← mul_pos_iff]
  refine lt_of_le_of_ne ?_ (mul_ne_zero (eAlt_det_ne_zero a x hd hx) hZ).symm
  rw [← integral_const_mul]
  exact setIntegral_nonneg (measurable_chamber n) fun y hy =>
    real_exp_chamber a x y (fun i => (ha i).le) hx hy

#print axioms exp_sum_unique
#print axioms eAlt_det_ne_zero
#print axioms eAlt_density_pos

end
end Flandrin
