module
public import WignerSupplementMultivariateConvergentWeightedTailsDot
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators ENNReal Classical

/-- Standard complete real ℓ¹, with the actual Mathlib norm and topology. -/
abbrev PaperRealL1Dot (I : Type*) := lp (fun _ : I => ℝ) 1

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

noncomputable def paperRealL1OfArrayDot {I : Type*} (f : I → ℝ)
    (hf : Summable (fun i => |f i|)) : PaperRealL1Dot I :=
  ⟨f, (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2
    (by simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hf)⟩

theorem paperRealL1_abs_summable_dot {I : Type*} (x : PaperRealL1Dot I) :
    Summable (fun i => |x i|) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    x.memℓp.summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

theorem paperRealL1_norm_tsum_dot {I : Type*} (x : PaperRealL1Dot I) :
    ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.norm_eq_abs]

theorem paperRealL1_tsum_apply_dot {I J : Type*} {f : I → PaperRealL1Dot J}
    (hf : Summable f) (j : J) :
    (∑' i, f i) j = ∑' i, f i j := by
  exact ((lp.evalCLM ℝ (fun _ : J => ℝ) 1 j).hasSum hf.hasSum).tsum_eq.symm

/-- True extension by zero along an injective coefficient-position map,
constructed using an absolutely summable series of actual Mathlib ℓ¹ basis vectors. -/
noncomputable def paperRealL1PushDot {I J : Type*} (e : I → J)
    (x : PaperRealL1Dot I) : PaperRealL1Dot J := by
  classical
  exact ∑' i, lp.single (E := fun _ : J => ℝ) (1 : ℝ≥0∞) (e i) (x i)

theorem paperRealL1Push_norm_summable_dot {I J : Type*} (e : I → J)
    (x : PaperRealL1Dot I) :
    Summable (fun i => ‖lp.single (E := fun _ : J => ℝ) (1 : ℝ≥0∞) (e i) (x i)‖) := by
  simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs] using
    paperRealL1_abs_summable_dot x

theorem paperRealL1Push_apply_at_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (x : PaperRealL1Dot I) (i : I) :
    paperRealL1PushDot e x (e i) = x i := by
  classical
  rw [paperRealL1PushDot, paperRealL1_tsum_apply_dot
    (paperRealL1Push_norm_summable_dot e x).of_norm, tsum_eq_single i]
  · exact lp.single_apply_self (E := fun _ : J => ℝ) 1 (e i) (x i)
  · intro k hk
    exact lp.single_apply_ne (E := fun _ : J => ℝ) 1 (e k) (x k) (fun h => hk (he h.symm))

theorem paperRealL1Push_apply_off_dot {I J : Type*} (e : I → J)
    (x : PaperRealL1Dot I) (j : J) (hj : j ∉ Set.range e) :
    paperRealL1PushDot e x j = 0 := by
  classical
  rw [paperRealL1PushDot, paperRealL1_tsum_apply_dot
    (paperRealL1Push_norm_summable_dot e x).of_norm]
  calc
    (∑' i, lp.single (E := fun _ : J => ℝ) (1 : ℝ≥0∞) (e i) (x i) j) = ∑' _ : I, (0:ℝ) :=
      tsum_congr (fun i =>
        lp.single_apply_ne (E := fun _ : J => ℝ) 1 (e i) (x i) (fun h => hj ⟨i, h.symm⟩))
    _ = 0 := tsum_zero

theorem paperRealL1Push_norm_le_dot {I J : Type*} (e : I → J)
    (x : PaperRealL1Dot I) : ‖paperRealL1PushDot e x‖ ≤ ‖x‖ := by
  classical
  rw [paperRealL1PushDot, paperRealL1_norm_tsum_dot x]
  calc
    ‖∑' i, lp.single (E := fun _ : J => ℝ) (1 : ℝ≥0∞) (e i) (x i)‖ ≤
        ∑' i, ‖lp.single (E := fun _ : J => ℝ) (1 : ℝ≥0∞) (e i) (x i)‖ :=
      norm_tsum_le_tsum_norm (paperRealL1Push_norm_summable_dot e x)
    _ = ∑' i, |x i| :=
      tsum_congr (fun i => (lp.norm_single (E := fun _ : J => ℝ) (by norm_num : (0:ℝ≥0∞)<1) (e i) (x i)).trans
        (Real.norm_eq_abs _))

theorem paperRealL1Push_isometric_norm_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (x : PaperRealL1Dot I) :
    ‖paperRealL1PushDot e x‖ = ‖x‖ := by
  apply le_antisymm (paperRealL1Push_norm_le_dot e x)
  rw [paperRealL1_norm_tsum_dot x, paperRealL1_norm_tsum_dot (paperRealL1PushDot e x)]
  exact (paperRealL1_abs_summable_dot x).tsum_le_tsum_of_inj e he
    (fun j _ => abs_nonneg _) (fun i => by rw [paperRealL1Push_apply_at_dot e he])
    (paperRealL1_abs_summable_dot (paperRealL1PushDot e x))

theorem paperRealL1Push_add_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (x y : PaperRealL1Dot I) :
    paperRealL1PushDot e (x+y) = paperRealL1PushDot e x + paperRealL1PushDot e y := by
  apply lp.ext
  funext j
  change paperRealL1PushDot e (x+y) j =
    paperRealL1PushDot e x j + paperRealL1PushDot e y j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    calc
      paperRealL1PushDot e (x+y) (e i) = (x+y) i := paperRealL1Push_apply_at_dot e he _ _
      _ = x i + y i := rfl
      _ = _ := by rw [paperRealL1Push_apply_at_dot e he, paperRealL1Push_apply_at_dot e he]
  · simp only [paperRealL1Push_apply_off_dot e _ _ hj, add_zero]

theorem paperRealL1Push_smul_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (c : ℝ) (x : PaperRealL1Dot I) :
    paperRealL1PushDot e (c • x) = c • paperRealL1PushDot e x := by
  apply lp.ext
  funext j
  change paperRealL1PushDot e (c • x) j = c • paperRealL1PushDot e x j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    calc
      paperRealL1PushDot e (c • x) (e i) = (c • x) i := paperRealL1Push_apply_at_dot e he _ _
      _ = c • x i := rfl
      _ = _ := by rw [paperRealL1Push_apply_at_dot e he]
  · simp only [paperRealL1Push_apply_off_dot e _ _ hj, smul_zero]

/-- Restricted pullback along an injective map. The mask is an actual
projection of coefficient positions, not a formal filtration completion. -/
noncomputable def paperRealL1PullMaskDot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop)
    (x : PaperRealL1Dot J) : PaperRealL1Dot I := by
  classical
  refine paperRealL1OfArrayDot (fun i => if P (e i) then x (e i) else 0) ?_
  have hs := (paperRealL1_abs_summable_dot x).comp_injective he
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro i
  change |if P (e i) then x (e i) else 0| ≤ |x (e i)|
  split_ifs <;> simp [abs_nonneg]

theorem paperRealL1PullMask_apply_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop) (x : PaperRealL1Dot J) (i : I) :
    paperRealL1PullMaskDot e he P x i = (if P (e i) then x (e i) else 0) := by
  classical
  rfl

theorem paperRealL1PullMask_add_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop) (x y : PaperRealL1Dot J) :
    paperRealL1PullMaskDot e he P (x+y) =
      paperRealL1PullMaskDot e he P x + paperRealL1PullMaskDot e he P y := by
  classical
  apply lp.ext
  funext i
  change paperRealL1PullMaskDot e he P (x+y) i =
    paperRealL1PullMaskDot e he P x i + paperRealL1PullMaskDot e he P y i
  simp only [paperRealL1PullMask_apply_dot]
  split_ifs
  · rfl
  · simp

theorem paperRealL1PullMask_smul_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop) (c : ℝ) (x : PaperRealL1Dot J) :
    paperRealL1PullMaskDot e he P (c • x) =
      c • paperRealL1PullMaskDot e he P x := by
  classical
  apply lp.ext
  funext i
  change paperRealL1PullMaskDot e he P (c • x) i =
    c • paperRealL1PullMaskDot e he P x i
  simp only [paperRealL1PullMask_apply_dot]
  split_ifs
  · rfl
  · exact (smul_zero _).symm

noncomputable def paperRealL1MaskDot {I : Type*} (P : I → Prop)
    (x : PaperRealL1Dot I) : PaperRealL1Dot I :=
  paperRealL1PullMaskDot id Function.injective_id P x

theorem paperRealL1Mask_apply_dot {I : Type*} (P : I → Prop)
    (x : PaperRealL1Dot I) (i : I) :
    paperRealL1MaskDot P x i = (if P i then x i else 0) := by
  classical
  exact paperRealL1PullMask_apply_dot id Function.injective_id P x i

theorem paperRealL1Push_pullMask_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop)
    (hP : ∀ j, P j → j ∈ Set.range e) (x : PaperRealL1Dot J) :
    paperRealL1PushDot e (paperRealL1PullMaskDot e he P x) = paperRealL1MaskDot P x := by
  classical
  apply lp.ext
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    rw [paperRealL1Push_apply_at_dot e he, paperRealL1PullMask_apply_dot,
      paperRealL1Mask_apply_dot]
  · have hn : ¬ P j := fun hp => hj (hP j hp)
    rw [paperRealL1Push_apply_off_dot e _ _ hj, paperRealL1Mask_apply_dot, ite_eq_right hn]

theorem paperRealL1PullMask_norm_eq_dot {I J : Type*} (e : I → J)
    (he : Function.Injective e) (P : J → Prop)
    (hP : ∀ j, P j → j ∈ Set.range e) (x : PaperRealL1Dot J) :
    ‖paperRealL1PullMaskDot e he P x‖ = ‖paperRealL1MaskDot P x‖ := by
  rw [← paperRealL1Push_pullMask_dot e he P hP x, paperRealL1Push_isometric_norm_dot e he]

theorem paperMultiTranslate_injective_dot {n m : ℕ} (u : PaperMultiExponentDot n) :
    Function.Injective (paperMultiShiftTermDot (m:=m) u) := by
  intro a b h
  have hs := congrArg Prod.snd h
  refine Prod.ext ?_ hs
  funext i
  exact Nat.add_right_cancel (congrArg (fun k : PaperMultiTermDot n m => k.1 i) h)

noncomputable def paperMultiL1TranslateDot {n m : ℕ} (u : PaperMultiExponentDot n)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    PaperRealL1Dot (PaperMultiTermDot n m) :=
  paperRealL1PushDot (paperMultiShiftTermDot u) x

theorem paperMultiL1Translate_norm_dot {n m : ℕ} (u : PaperMultiExponentDot n)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) :
    ‖paperMultiL1TranslateDot u x‖ = ‖x‖ :=
  paperRealL1Push_isometric_norm_dot _ (paperMultiTranslate_injective_dot u) x

theorem paperMultiL1Translate_apply_dot {n m : ℕ} (u : PaperMultiExponentDot n)
    (x : PaperRealL1Dot (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) :
    paperMultiL1TranslateDot u x k =
      if u ≤ k.1 then x (k.1-u,k.2) else 0 := by
  classical
  by_cases h : u ≤ k.1
  · have he : paperMultiShiftTermDot u (k.1-u,k.2) = k := by
      refine Prod.ext ?_ rfl
      funext i
      exact Nat.sub_add_cancel (h i)
    rw [ite_eq_left h]
    calc
      paperMultiL1TranslateDot u x k =
          paperMultiL1TranslateDot u x (paperMultiShiftTermDot u (k.1-u,k.2)) :=
        congrArg (fun q => paperMultiL1TranslateDot u x q) he.symm
      _ = x (k.1-u,k.2) :=
        paperRealL1Push_apply_at_dot _ (paperMultiTranslate_injective_dot u) x _
  · rw [ite_eq_right h]
    apply paperRealL1Push_apply_off_dot
    rintro ⟨p, hp⟩
    apply h
    intro i
    have hpi := congrArg (fun q : PaperMultiTermDot n m => q.1 i) hp
    change p.1 i + u i = k.1 i at hpi
    exact hpi ▸ Nat.le_add_left (u i) (p.1 i)

/-- Ordinary coefficient convolution in actual weighted ℓ¹ coordinates.
Every scalar-index term is a genuine vector translation by the exponent. -/
noncomputable def paperMultiL1ConvolutionDot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) :
    PaperRealL1Dot (PaperMultiTermDot n m) :=
  ∑' u, a u • paperMultiL1TranslateDot u b

theorem paperMultiL1Convolution_norm_summable_dot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) :
    Summable (fun u => ‖a u • paperMultiL1TranslateDot u b‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, paperMultiL1Translate_norm_dot] using
    (paperRealL1_abs_summable_dot a).mul_right ‖b‖

theorem paperMultiL1Convolution_norm_le_dot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) :
    ‖paperMultiL1ConvolutionDot a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [paperMultiL1ConvolutionDot]
  calc
    ‖∑' u, a u • paperMultiL1TranslateDot u b‖ ≤
      ∑' u, ‖a u • paperMultiL1TranslateDot u b‖ :=
        norm_tsum_le_tsum_norm (paperMultiL1Convolution_norm_summable_dot a b)
    _ = ∑' u, |a u| *‖b‖ := by
      simp only [norm_smul, Real.norm_eq_abs, paperMultiL1Translate_norm_dot]
    _ = ‖a‖*‖b‖ := by
      rw [paperRealL1_norm_tsum_dot a]
      exact (paperRealL1_abs_summable_dot a).tsum_mul_right _

theorem paperMultiL1Convolution_add_left_dot {n m : ℕ}
    (a a' : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiL1ConvolutionDot (a+a') b =
      paperMultiL1ConvolutionDot a b + paperMultiL1ConvolutionDot a' b := by
  change (∑' u, (a u+a' u) • paperMultiL1TranslateDot u b) =
    (∑' u, a u • paperMultiL1TranslateDot u b) +
      (∑' u, a' u • paperMultiL1TranslateDot u b)
  simp only [add_smul]
  exact (paperMultiL1Convolution_norm_summable_dot a b).of_norm.tsum_add
    (paperMultiL1Convolution_norm_summable_dot a' b).of_norm

theorem paperMultiL1Convolution_smul_left_dot {n m : ℕ}
    (c : ℝ) (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiL1ConvolutionDot (c • a) b =
      c • paperMultiL1ConvolutionDot a b := by
  change (∑' u, (c • a u) • paperMultiL1TranslateDot u b) =
    c • (∑' u, a u • paperMultiL1TranslateDot u b)
  simp only [smul_assoc]
  exact Summable.tsum_const_smul c (paperMultiL1Convolution_norm_summable_dot a b).of_norm

/-- The finite coordinatewise predecessor set of a multi-index. -/
noncomputable def paperMultiDownsetDot {n : ℕ}
    (k : PaperMultiExponentDot n) : Finset (PaperMultiExponentDot n) := by
  classical
  exact Fintype.piFinset (fun i => Finset.range (k i+1))

theorem paperMultiDownset_mem_dot {n : ℕ} (k u : PaperMultiExponentDot n) :
    u ∈ paperMultiDownsetDot k ↔ u ≤ k := by
  classical
  simp only [paperMultiDownsetDot, Fintype.mem_piFinset, Finset.mem_range]
  exact forall_congr' (fun i => Nat.lt_succ_iff)

theorem paperMultiL1Convolution_coeff_dot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m)) (k : PaperMultiTermDot n m) :
    paperMultiL1ConvolutionDot a b k =
      ∑ u ∈ paperMultiDownsetDot k.1, a u * b (k.1-u,k.2) := by
  classical
  rw [paperMultiL1ConvolutionDot, paperRealL1_tsum_apply_dot
    (paperMultiL1Convolution_norm_summable_dot a b).of_norm]
  change (∑' u, a u * paperMultiL1TranslateDot u b k) = _
  rw [tsum_eq_sum (s := paperMultiDownsetDot k.1)]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [paperMultiL1Translate_apply_dot, ite_eq_left ((paperMultiDownset_mem_dot _ _).mp hu)]
  · intro u hu
    rw [paperMultiL1Translate_apply_dot, ite_eq_right
      (fun h => hu ((paperMultiDownset_mem_dot _ _).mpr h)), mul_zero]

/-- Exact positive-radius unweighting of the Cauchy coefficients, with an
arbitrary leading weight shift L on the first factor and its reciprocal on
the second. This is the shift needed for the normalized leading monomial. -/
theorem paperMultiL1Convolution_weighted_coeff_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t) (L : ℕ)
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b : PaperRealL1Dot (PaperMultiTermDot n m))
    (ha : ∀ u, a u = A u * t^(L+paperMultiExponentWeightDot w u))
    (hb : ∀ k, b k = B k * t^paperMultiWeightedOrderDot w k / t^L)
    (k : PaperMultiTermDot n m) :
    paperMultiL1ConvolutionDot a b k =
      (∑ u ∈ paperMultiDownsetDot k.1, A u * B (k.1-u,k.2)) *
        t^paperMultiWeightedOrderDot w k := by
  classical
  rw [paperMultiL1Convolution_coeff_dot, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  have hle := (paperMultiDownset_mem_dot _ _).mp hu
  have he : paperMultiShiftTermDot u (k.1-u,k.2) = k := by
    refine Prod.ext ?_ rfl
    funext i
    exact Nat.sub_add_cancel (hle i)
  have hW : paperMultiWeightedOrderDot w k =
      paperMultiWeightedOrderDot w (k.1-u,k.2) + paperMultiExponentWeightDot w u := by
    calc
      paperMultiWeightedOrderDot w k =
          paperMultiWeightedOrderDot w (paperMultiShiftTermDot u (k.1-u,k.2)) :=
        congrArg (paperMultiWeightedOrderDot w) he.symm
      _ = _ := paperMultiWeightedOrder_shift_dot w u (k.1-u,k.2)
  rw [ha, hb, hW, pow_add, pow_add]
  calc
    A u * (t^L * t^paperMultiExponentWeightDot w u) *
        (B (k.1-u,k.2) * t^paperMultiWeightedOrderDot w (k.1-u,k.2) / t^L) =
        (A u * B (k.1-u,k.2) * (t^paperMultiWeightedOrderDot w (k.1-u,k.2) *
          t^paperMultiExponentWeightDot w u)) * (t^L / t^L) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [div_self (ne_of_gt (pow_pos ht L)), mul_one]

#print axioms paperRealL1_abs_summable_dot
#print axioms paperRealL1_norm_tsum_dot
#print axioms paperRealL1_tsum_apply_dot
#print axioms paperRealL1Push_apply_at_dot
#print axioms paperRealL1Push_apply_off_dot
#print axioms paperRealL1Push_isometric_norm_dot
#print axioms paperRealL1PullMask_add_dot
#print axioms paperRealL1PullMask_smul_dot
#print axioms paperRealL1Push_pullMask_dot
#print axioms paperRealL1PullMask_norm_eq_dot
#print axioms paperMultiTranslate_injective_dot
#print axioms paperMultiL1Translate_norm_dot
#print axioms paperMultiL1Translate_apply_dot
#print axioms paperMultiL1Convolution_norm_summable_dot
#print axioms paperMultiL1Convolution_norm_le_dot
#print axioms paperMultiL1Convolution_add_left_dot
#print axioms paperMultiL1Convolution_smul_left_dot
#print axioms paperMultiL1Convolution_coeff_dot
#print axioms paperMultiL1Convolution_weighted_coeff_dot

end Wigner.SupplementPV.AnalyticGerms
