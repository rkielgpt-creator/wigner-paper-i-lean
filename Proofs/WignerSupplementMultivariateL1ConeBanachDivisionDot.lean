module
public import WignerSupplementMultivariateRealL1MonomialDot
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Abel

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators ENNReal NNReal Classical

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- A disjoint labelled mask decomposition: different labels cannot use the
same coefficient. The sum of the actual component ℓ¹ norms is bounded by the
norm of the original coefficient array. -/
theorem paperRealL1LabelMasks_norm_budget_dot {I J : Type*} [Fintype I]
    (label : J → Option I) (x : PaperRealL1Dot J) :
    (∑ i : I, ‖paperRealL1MaskDot (fun j => label j = some i) x‖) ≤ ‖x‖ := by
  classical
  let z (i : I) := paperRealL1MaskDot (fun j => label j = some i) x
  have hle (j : J) : (∑ i : I, |z i j|) ≤ |x j| := by
    cases h : label j with
    | none =>
        simp [z, paperRealL1Mask_apply_dot, h, abs_nonneg]
    | some i =>
        rw [Finset.sum_eq_single i]
        · simp [z, paperRealL1Mask_apply_dot, h]
        · intro k _ hk
          simp [z, paperRealL1Mask_apply_dot, h, hk.symm]
        · simp
  have hS : Summable (fun j => ∑ i : I, |z i j|) :=
    (paperRealL1_abs_summable_dot x).of_nonneg_of_le
      (fun j => Finset.sum_nonneg (fun i _ => abs_nonneg (z i j))) hle
  change (∑ i : I, ‖z i‖) ≤ ‖x‖
  calc
    (∑ i : I, ‖z i‖) = ∑ i : I, ∑' j, |z i j| := by
      simp only [paperRealL1_norm_tsum_dot]
    _ = ∑' j, ∑ i : I, |z i j| :=
      (Summable.tsum_finsetSum (fun i _ => paperRealL1_abs_summable_dot (z i))).symm
    _ ≤ ∑' j, |x j| := hS.tsum_le_tsum hle (paperRealL1_abs_summable_dot x)
    _ = ‖x‖ := (paperRealL1_norm_tsum_dot x).symm

theorem paperRealL1LabelMasks_decompose_dot {I J : Type*} [Fintype I]
    (label : J → Option I) (x : PaperRealL1Dot J) :
    (∑ i : I, paperRealL1MaskDot (fun j => label j = some i) x) +
      paperRealL1MaskDot (fun j => label j = none) x = x := by
  classical
  apply lp.ext
  funext j
  change (lp.evalCLM ℝ (fun _ : J => ℝ) 1 j)
    ((∑ i : I, paperRealL1MaskDot (fun k => label k = some i) x) +
      paperRealL1MaskDot (fun k => label k = none) x) = x j
  rw [map_add, map_sum]
  change (∑ i : I, paperRealL1MaskDot (fun k => label k = some i) x j) +
    paperRealL1MaskDot (fun k => label k = none) x j = x j
  simp only [paperRealL1Mask_apply_dot]
  cases h : label j with
  | none => simp
  | some i =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk.symm]
      · simp

theorem paperRealL1Mask_norm_le_dot {J : Type*}
    (P : J → Prop) (x : PaperRealL1Dot J) :
    ‖paperRealL1MaskDot P x‖ ≤ ‖x‖ := by
  classical
  rw [paperRealL1_norm_tsum_dot, paperRealL1_norm_tsum_dot x]
  exact (paperRealL1_abs_summable_dot (paperRealL1MaskDot P x)).tsum_le_tsum
    (fun j => by rw [paperRealL1Mask_apply_dot]; split_ifs <;> simp [abs_nonneg])
    (paperRealL1_abs_summable_dot x)

noncomputable def paperRealL1MaskCLMDot {J : Type*} (P : J → Prop) :
    PaperRealL1Dot J →L[ℝ] PaperRealL1Dot J :=
  (show PaperRealL1Dot J →ₗ[ℝ] PaperRealL1Dot J from
    { toFun := paperRealL1MaskDot P
      map_add' := paperRealL1PullMask_add_dot id Function.injective_id P
      map_smul' := paperRealL1PullMask_smul_dot id Function.injective_id P }).mkContinuous 1
    (fun x => by rw [one_mul]; exact paperRealL1Mask_norm_le_dot P x)

/-- Choice of one leading monomial cone per term. If no leading monomial
divides the term, the label is deliberately absent (a remainder position). -/
noncomputable def paperMultiConeLabelDot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) : Option F := by
  classical
  exact if h : ∃ p : F, paperMultiTermDividesDot p.1 k then
    some (Classical.choose h) else none

theorem paperMultiConeLabel_some_divides_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) (p : F)
    (h : paperMultiConeLabelDot F k = some p) :
    paperMultiTermDividesDot p.1 k := by
  classical
  by_cases he : ∃ q : F, paperMultiTermDividesDot q.1 k
  · rw [paperMultiConeLabelDot, dite_eq_left he] at h
    exact (Option.some.inj h) ▸ Classical.choose_spec he
  · simp [paperMultiConeLabelDot, he] at h

theorem paperMultiConeLabel_none_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) :
    paperMultiConeLabelDot F k = none ↔
      ¬ (∃ p : F, paperMultiTermDividesDot p.1 k) := by
  classical
  by_cases h : ∃ p : F, paperMultiTermDividesDot p.1 k
  · simp [paperMultiConeLabelDot, h]
  · simp [paperMultiConeLabelDot, h]

theorem paperMultiConeLabel_some_range_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (p : F) (k : PaperMultiTermDot n m)
    (h : paperMultiConeLabelDot F k = some p) :
    k ∈ Set.range (fun u : PaperMultiExponentDot n => paperMultiShiftTermDot u p.1) :=
  (paperMultiDivides_iff_shift_dot p.1 k).mp (paperMultiConeLabel_some_divides_dot F k p h)

/-- The coefficient array of the quotient for one leading monomial,
including its leading weight offset in the ℓ¹ coordinate convention. -/
noncomputable def paperMultiConeQuotientDot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (p : F)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    PaperRealL1Dot (PaperMultiExponentDot n) :=
  paperRealL1PullMaskDot (fun u => paperMultiShiftTermDot u p.1)
    (paperMultiShift_injective_dot p.1) (fun k => paperMultiConeLabelDot F k = some p) x

noncomputable def paperMultiComplementDot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    PaperRealL1Dot (PaperMultiTermDot n m) :=
  paperRealL1MaskDot (fun k => paperMultiConeLabelDot F k = none) x

theorem paperMultiConeQuotient_add_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (p : F)
    (x y : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiConeQuotientDot F p (x+y) =
      paperMultiConeQuotientDot F p x + paperMultiConeQuotientDot F p y :=
  paperRealL1PullMask_add_dot _ _ _ x y

theorem paperMultiConeQuotient_smul_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (p : F) (c : ℝ)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiConeQuotientDot F p (c • x) = c • paperMultiConeQuotientDot F p x :=
  paperRealL1PullMask_smul_dot _ _ _ c x

theorem paperMultiConeQuotient_support_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m)) (p : F)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) (u : PaperMultiExponentDot n)
    (h : paperMultiConeLabelDot F (paperMultiShiftTermDot u p.1) ≠ some p) :
    paperMultiConeQuotientDot F p x u = 0 := by
  rw [paperMultiConeQuotientDot, paperRealL1PullMask_apply_dot, ite_eq_right h]

theorem paperMultiComplement_support_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m)
    (h : ∃ p : F, paperMultiTermDividesDot p.1 k) :
    paperMultiComplementDot F x k = 0 := by
  have hn : paperMultiConeLabelDot F k ≠ none :=
    fun he => (paperMultiConeLabel_none_dot F k).mp he h
  rw [paperMultiComplementDot, paperRealL1Mask_apply_dot, ite_eq_right hn]

theorem paperMultiConeQuotients_norm_budget_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    (∑ p : F, ‖paperMultiConeQuotientDot F p x‖) ≤ ‖x‖ := by
  classical
  calc
    (∑ p : F, ‖paperMultiConeQuotientDot F p x‖) =
        ∑ p : F, ‖paperRealL1MaskDot (fun k => paperMultiConeLabelDot F k = some p) x‖ := by
      apply Finset.sum_congr rfl
      intro p _
      exact paperRealL1PullMask_norm_eq_dot _ _ _
        (fun k hk => paperMultiConeLabel_some_range_dot F p k hk) x
    _ ≤ ‖x‖ := paperRealL1LabelMasks_norm_budget_dot (paperMultiConeLabelDot F) x

theorem paperMultiConeQuotients_decompose_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    (∑ p : F, paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1)
      (paperMultiConeQuotientDot F p x)) + paperMultiComplementDot F x = x := by
  classical
  calc
    (∑ p : F, paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1)
        (paperMultiConeQuotientDot F p x)) + paperMultiComplementDot F x =
        (∑ p : F, paperRealL1MaskDot (fun k => paperMultiConeLabelDot F k = some p) x) +
          paperMultiComplementDot F x := by
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      exact paperRealL1Push_pullMask_dot _ _ _
        (fun k hk => paperMultiConeLabel_some_range_dot F p k hk) x
    _ = x := paperRealL1LabelMasks_decompose_dot (paperMultiConeLabelDot F) x

/-- The perturbation of the monomial split by all actual normalized tails. -/
noncomputable def paperMultiTailPerturbDot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (b : F → PaperRealL1Dot (PaperMultiTermDot n m))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    PaperRealL1Dot (PaperMultiTermDot n m) :=
  ∑ p : F, paperMultiL1ConvolutionDot (paperMultiConeQuotientDot F p x) (b p)

theorem paperMultiTailPerturb_norm_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (b : F → PaperRealL1Dot (PaperMultiTermDot n m))
    (hb : ∀ p, ‖b p‖ ≤ (1/2:ℝ))
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    ‖paperMultiTailPerturbDot F b x‖ ≤ (1/2:ℝ) * ‖x‖ := by
  classical
  calc
    ‖paperMultiTailPerturbDot F b x‖ ≤
        ∑ p : F, ‖paperMultiL1ConvolutionDot (paperMultiConeQuotientDot F p x) (b p)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p : F, ‖paperMultiConeQuotientDot F p x‖ * ‖b p‖ :=
      Finset.sum_le_sum (fun p _ => paperMultiL1Convolution_norm_le_dot _ _)
    _ ≤ ∑ p : F, (1/2:ℝ) * ‖paperMultiConeQuotientDot F p x‖ := by
      apply Finset.sum_le_sum
      intro p _
      rw [mul_comm ‖paperMultiConeQuotientDot F p x‖]
      exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
    _ = (1/2:ℝ) * (∑ p : F, ‖paperMultiConeQuotientDot F p x‖) := by
      rw [Finset.mul_sum]
    _ ≤ (1/2:ℝ) * ‖x‖ :=
      mul_le_mul_of_nonneg_left (paperMultiConeQuotients_norm_budget_dot F x) (by norm_num)

noncomputable def paperMultiTailPerturbCLMDot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (b : F → PaperRealL1Dot (PaperMultiTermDot n m)) (hb : ∀ p, ‖b p‖ ≤ (1/2:ℝ)) :
    PaperRealL1Dot (PaperMultiTermDot n m) →L[ℝ]
      PaperRealL1Dot (PaperMultiTermDot n m) :=
  (show PaperRealL1Dot (PaperMultiTermDot n m) →ₗ[ℝ]
      PaperRealL1Dot (PaperMultiTermDot n m) from
    { toFun := paperMultiTailPerturbDot F b
      map_add' := by
        intro x y
        simp only [paperMultiTailPerturbDot, paperMultiConeQuotient_add_dot,
          paperMultiL1Convolution_add_left_dot, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [paperMultiTailPerturbDot, paperMultiConeQuotient_smul_dot,
          paperMultiL1Convolution_smul_left_dot, Finset.smul_sum, RingHom.id_apply] }).mkContinuous (1/2)
    (paperMultiTailPerturb_norm_dot F b hb)

/-- Actual Banach fixed point for identity plus a half-size linear operator
on any complete real normed space, including the actual standard real ℓ¹s.
The inverse is continuous and linear, with norm at most two. -/
theorem paperHalfLinearPerturb_inverse_dot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : ∀ v, ‖T v‖ ≤ (1/2:ℝ)*‖v‖) :
    ∃ D : E →L[ℝ] E,
      (∀ x, D x + T (D x) = x) ∧
      (∀ v, D (v+T v) = v) ∧ (∀ x, ‖D x‖ ≤ 2*‖x‖) := by
  classical
  have hExist (x : E) : ∃ v, v+T v = x := by
    let f (v : E) : E := x-T v
    have hf : ContractingWith (1/2 : ℝ≥0) f := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro u v
      have he : f u-f v = -T (u-v) := by
        dsimp [f]
        rw [map_sub]
        abel
      simp only [dist_eq_norm, he, norm_neg]
      change ‖T (u-v)‖ ≤ (1/2:ℝ)*‖u-v‖
      exact hT _
    obtain ⟨v, hv, _, _⟩ := hf.exists_fixedPoint (0:E) (edist_ne_top _ _)
    have hv' : x-T v = v := hv
    refine ⟨v, ?_⟩
    calc
      v+T v = (x-T v)+T v := congrArg (fun y => y+T v) hv'.symm
      _ = x := sub_add_cancel x (T v)
  have hUnique (x u v : E) (hu : u+T u=x) (hv : v+T v=x) : u=v := by
    have hzero : u-v+T (u-v)=0 := by
      rw [map_sub]
      calc
        u-v+(T u-T v) = (u+T u)-(v+T v) := by abel
        _ = 0 := by rw [hu,hv,sub_self]
    have he : u-v = -T (u-v) := by
      calc
        u-v = (u-v+T (u-v))-T (u-v) := (add_sub_cancel_right _ _).symm
        _ = -T (u-v) := by rw [hzero,zero_sub]
    have hn := congrArg norm he
    rw [norm_neg] at hn
    have h := hT (u-v)
    have hz : ‖u-v‖ = 0 := by linarith [norm_nonneg (u-v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  let v (x : E) : E := Classical.choose (hExist x)
  have hv (x : E) : v x+T (v x)=x := Classical.choose_spec (hExist x)
  have hBound (x : E) : ‖v x‖ ≤ 2*‖x‖ := by
    have he : v x = x-T (v x) := by
      calc
        v x = (v x+T (v x))-T (v x) := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hv x]
    have hn : ‖v x‖ ≤ ‖x‖+‖T (v x)‖ := by
      calc
        ‖v x‖ = ‖x-T (v x)‖ := congrArg norm he
        _ ≤ ‖x‖+‖T (v x)‖ := norm_sub_le _ _
    linarith [hT (v x)]
  let Dₗ : E →ₗ[ℝ] E :=
    { toFun := v
      map_add' := by
        intro x y
        apply hUnique (x+y) _ _ (hv (x+y))
        rw [map_add]
        calc
          v x+v y+(T (v x)+T (v y)) = (v x+T (v x))+(v y+T (v y)) := by abel
          _ = _ := by rw [hv x,hv y]
      map_smul' := by
        intro c x
        apply hUnique (c • x) _ _ (hv (c • x))
        rw [map_smul, ← smul_add, hv x, RingHom.id_apply] }
  let D := Dₗ.mkContinuous 2 hBound
  refine ⟨D, hv, fun x => ?_, hBound⟩
  exact hUnique (x+T x) _ x (hv (x+T x)) rfl

/-- Real ℓ¹ division by perturbed leading monomials. Both the solution map
and remainder map are actual continuous linear maps in the standard ℓ¹ norm.
The quotient norm budget is two and the remainder has complementary support. -/
theorem paperMultiRealL1_division_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (b : F → PaperRealL1Dot (PaperMultiTermDot n m))
    (hb : ∀ p, ‖b p‖ ≤ (1/2:ℝ)) :
    ∃ D R : PaperRealL1Dot (PaperMultiTermDot n m) →L[ℝ]
        PaperRealL1Dot (PaperMultiTermDot n m),
      (∀ x,
        (∑ p : F, (paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1)
            (paperMultiConeQuotientDot F p (D x)) +
          paperMultiL1ConvolutionDot (paperMultiConeQuotientDot F p (D x)) (b p))) +
          R x = x) ∧
      (∀ x, R x = paperMultiComplementDot F (D x)) ∧
      (∀ x k, (∃ p : F, paperMultiTermDividesDot p.1 k) → R x k=0) ∧
      (∀ x, (∑ p : F, ‖paperMultiConeQuotientDot F p (D x)‖) ≤ 2*‖x‖) ∧
      (∀ x, ‖D x‖ ≤ 2*‖x‖) ∧ (∀ x, ‖R x‖ ≤ 2*‖x‖) := by
  classical
  let T := paperMultiTailPerturbCLMDot F b hb
  have hT : ∀ x, ‖T x‖ ≤ (1/2:ℝ)*‖x‖ := paperMultiTailPerturb_norm_dot F b hb
  obtain ⟨D, hD, _, hBd⟩ := paperHalfLinearPerturb_inverse_dot T hT
  let R := (paperRealL1MaskCLMDot (fun k => paperMultiConeLabelDot F k=none)).comp D
  have hR (x) : R x = paperMultiComplementDot F (D x) := rfl
  refine ⟨D, R, ?_, hR, ?_, ?_, hBd, ?_⟩
  · intro x
    rw [Finset.sum_add_distrib, hR x]
    have hs := paperMultiConeQuotients_decompose_dot F (D x)
    calc
      _ = ((∑ p : F, paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1)
          (paperMultiConeQuotientDot F p (D x))) + paperMultiComplementDot F (D x)) +
          paperMultiTailPerturbDot F b (D x) := by
        unfold paperMultiTailPerturbDot
        abel
      _ = x := by rw [hs]; exact hD x
  · intro x k hk
    rw [hR x]
    exact paperMultiComplement_support_dot F (D x) k hk
  · intro x
    exact (paperMultiConeQuotients_norm_budget_dot F (D x)).trans (hBd x)
  · intro x
    rw [hR x]
    exact (paperRealL1Mask_norm_le_dot _ (D x)).trans (hBd x)

#print axioms paperRealL1LabelMasks_norm_budget_dot
#print axioms paperRealL1LabelMasks_decompose_dot
#print axioms paperRealL1Mask_norm_le_dot
#print axioms paperMultiConeLabel_some_divides_dot
#print axioms paperMultiConeLabel_none_dot
#print axioms paperMultiConeQuotient_support_dot
#print axioms paperMultiComplement_support_dot
#print axioms paperMultiConeQuotients_norm_budget_dot
#print axioms paperMultiConeQuotients_decompose_dot
#print axioms paperMultiTailPerturb_norm_dot
#print axioms paperHalfLinearPerturb_inverse_dot
#print axioms paperMultiRealL1_division_dot

end Wigner.SupplementPV.AnalyticGerms
