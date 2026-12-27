module
public import WignerSupplementMultivariateActualL1UnweightDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators ENNReal Classical

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

/-- Actual finite Cauchy coefficient formula for an ordinary scalar array and
a vector array. The finite set is the literal coordinatewise downset. -/
noncomputable def paperMultiCauchyCoeffDot {n m : ℕ}
    (A : PaperMultiExponentDot n → ℝ) (B : PaperMultiTermDot n m → ℝ)
    (k : PaperMultiTermDot n m) : ℝ :=
  ∑ u ∈ paperMultiDownsetDot k.1, A u * B (k.1-u,k.2)

theorem paperRealL1Push_single_dot {I J : Type*}
    (e : I → J) (he : Function.Injective e) (i : I) (c : ℝ) :
    paperRealL1PushDot e (lp.single (E := fun _ : I => ℝ) (1:ℝ≥0∞) i c) =
      lp.single (E := fun _ : J => ℝ) (1:ℝ≥0∞) (e i) c := by
  classical
  apply lp.ext
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hj
    rw [paperRealL1Push_apply_at_dot e he]
    by_cases hk : k=i
    · subst k
      simp only [lp.single_apply_self]
    · rw [lp.single_apply_ne (E := fun _ : I => ℝ) 1 i c hk,
        lp.single_apply_ne (E := fun _ : J => ℝ) 1 (e i) c (fun h => hk (he h))]
  · have hn : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    rw [paperRealL1Push_apply_off_dot e _ _ hj,
      lp.single_apply_ne (E := fun _ : J => ℝ) 1 (e i) c hn]

theorem paperMultiL1Convolution_monomial_dot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n)) (l : PaperMultiTermDot n m) :
    paperMultiL1ConvolutionDot a
      (lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) l (1:ℝ)) =
      paperRealL1PushDot (fun u => paperMultiShiftTermDot u l) a := by
  classical
  unfold paperMultiL1ConvolutionDot paperRealL1PushDot
  apply tsum_congr
  intro u
  rw [paperMultiL1TranslateDot]
  apply lp.ext
  funext j
  change (a u : ℝ) • paperRealL1PushDot (paperMultiShiftTermDot (m:=m) u) _ j = _
  by_cases hj : j ∈ Set.range (paperMultiShiftTermDot (m:=m) u)
  · obtain ⟨k,rfl⟩ := hj
    rw [paperRealL1Push_apply_at_dot _ (paperMultiTranslate_injective_dot (m:=m) u)]
    by_cases hk : k=l
    · subst k
      simp only [lp.single_apply_self,smul_eq_mul,mul_one]
    · have hne : paperMultiShiftTermDot u k ≠ paperMultiShiftTermDot u l :=
        fun h => hk ((paperMultiTranslate_injective_dot (m:=m) u) h)
      simp (disch := assumption) only [lp.single_apply_ne,smul_zero]
  · have hn : j ≠ paperMultiShiftTermDot u l := fun h => hj ⟨l,h.symm⟩
    rw [paperRealL1Push_apply_off_dot _ _ _ hj]
    simp (disch := assumption) only [lp.single_apply_ne,smul_zero]

theorem paperMultiL1Convolution_add_right_dot {n m : ℕ}
    (a : PaperRealL1Dot (PaperMultiExponentDot n))
    (b c : PaperRealL1Dot (PaperMultiTermDot n m)) :
    paperMultiL1ConvolutionDot a (b+c) =
      paperMultiL1ConvolutionDot a b + paperMultiL1ConvolutionDot a c := by
  have hShift (u : PaperMultiExponentDot n) :
      paperMultiL1TranslateDot u (b+c) =
        paperMultiL1TranslateDot u b + paperMultiL1TranslateDot u c :=
    paperRealL1Push_add_dot _ (paperMultiTranslate_injective_dot u) b c
  unfold paperMultiL1ConvolutionDot
  simp only [hShift, smul_add]
  exact (paperMultiL1Convolution_norm_summable_dot a b).of_norm.tsum_add
    (paperMultiL1Convolution_norm_summable_dot a c).of_norm

theorem paperMultiNormalizedGenerator_weighted_dot {n m : ℕ}
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t)
    (g : PaperMultiTermDot n m → ℝ) (l : PaperMultiTermDot n m) (hl : g l ≠ 0)
    (hs : Summable (fun k => |paperMultiNormalizedTailDot g l k| *
      t^paperMultiWeightedOrderDot w k)) (k : PaperMultiTermDot n m) :
    (lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) l (1:ℝ) +
      paperMultiWeightedTailVectorDot w t ht g l hs) k =
      (g k / g l)*t^paperMultiWeightedOrderDot w k / t^paperMultiWeightedOrderDot w l := by
  classical
  change lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) l (1:ℝ) k +
      paperMultiWeightedTailVectorDot w t ht g l hs k = _
  rw [paperMultiWeightedTailVector_apply_dot]
  have hmono : lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) l (1:ℝ) k =
      (if k=l then (1:ℝ) else 0)*t^paperMultiWeightedOrderDot w k /
        t^paperMultiWeightedOrderDot w l := by
    by_cases h : k=l
    · subst k
      rw [lp.single_apply_self (E := fun _ : PaperMultiTermDot n m => ℝ) 1 l (1:ℝ)]
      simp [ne_of_gt (pow_pos ht (paperMultiWeightedOrderDot w l))]
    · rw [lp.single_apply_ne (E := fun _ : PaperMultiTermDot n m => ℝ) 1 l (1:ℝ) h]
      simp [h]
  rw [hmono, ← add_div, ← add_mul, ← paperMultiNormalizedTail_restore_dot g l hl]

/-- The fixed-radius Banach division with the actual convergent original
generators, not abstract tails. It produces real convergent quotient arrays
and an actual convergent remainder; the continuous remainder operator is
the SAME operator for all inputs in this particular positive-radius ℓ¹. -/
theorem paperMultiWeightedDivision_exact_convergent_coeff_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (g : F → PaperMultiTermDot n m → ℝ)
    (hLead : ∀ p : F, paperMultiLeadingDot (g p) p.1)
    (w : PaperMultiExponentDot n) (t : ℝ) (ht : 0 < t) (htone : t ≤ 1)
    (hS : ∀ p : F, Summable (fun k => |paperMultiNormalizedTailDot (g p) p.1 k| *
      t^paperMultiWeightedOrderDot w k))
    (hSmall : ∀ p : F,
      (∑' k, |paperMultiNormalizedTailDot (g p) p.1 k| *
        t^paperMultiWeightedOrderDot w k) ≤ (1/2:ℝ)*t^paperMultiWeightedOrderDot w p.1) :
    ∃ D R : PaperRealL1Dot (PaperMultiTermDot n m) →L[ℝ]
        PaperRealL1Dot (PaperMultiTermDot n m),
      (∀ x p, paperMultiConvergentScalarDot
        (paperMultiUnweightQuotientDot w t p.1 (paperMultiConeQuotientDot F p (D x)))) ∧
      (∀ x, paperMultiConvergentArrayDot (paperMultiUnweightVectorDot w t (R x))) ∧
      (∀ x k,
        (∑ p : F, paperMultiCauchyCoeffDot
          (paperMultiUnweightQuotientDot w t p.1 (paperMultiConeQuotientDot F p (D x)))
          (fun a => g p a / g p p.1) k) + paperMultiUnweightVectorDot w t (R x) k =
        paperMultiUnweightVectorDot w t x k) ∧
      (∀ x k, (∃ p : F, paperMultiTermDividesDot p.1 k) →
        paperMultiUnweightVectorDot w t (R x) k = 0) ∧
      (∀ x, ‖D x‖ ≤ 2*‖x‖) ∧ (∀ x, ‖R x‖ ≤ 2*‖x‖) := by
  classical
  let b (p : F) := paperMultiWeightedTailVectorDot w t ht (g p) p.1 (hS p)
  have hb (p : F) : ‖b p‖ ≤ (1/2:ℝ) :=
    paperMultiWeightedTailVector_half_dot w t ht (g p) p.1 (hS p) (hSmall p)
  obtain ⟨D,R,hDec,_,hComp,_,hBd,hBr⟩ := paperMultiRealL1_division_dot F b hb
  refine ⟨D,R,?_,?_,?_,?_,hBd,hBr⟩
  · intro x p
    exact paperMultiUnweightQuotient_convergent_dot w t ht htone p.1 _
  · intro x
    exact paperMultiUnweightVector_convergent_dot w t ht htone (R x)
  · intro x k
    let A (p : F) := paperMultiUnweightQuotientDot w t p.1
      (paperMultiConeQuotientDot F p (D x))
    let q (p : F) := paperMultiConeQuotientDot F p (D x)
    have hTerm (p : F) :
        paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1) (q p) k +
          paperMultiL1ConvolutionDot (q p) (b p) k =
        paperMultiCauchyCoeffDot (A p) (fun a => g p a/g p p.1) k *
          t^paperMultiWeightedOrderDot w k := by
      have hGenerator := paperMultiNormalizedGenerator_weighted_dot w t ht
        (g p) p.1 (hLead p).1 (hS p)
      have hWeighted := paperMultiL1Convolution_weighted_coeff_dot w t ht
        (paperMultiWeightedOrderDot w p.1) (A p) (fun a => g p a/g p p.1) (q p)
        (lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) p.1 (1:ℝ)+b p)
        (fun u => (paperMultiUnweightQuotient_restore_dot w t ht p.1 (q p) u).symm)
        hGenerator k
      rw [← paperMultiL1Convolution_monomial_dot (q p) p.1]
      change (paperMultiL1ConvolutionDot (q p)
        (lp.single (E := fun _ : PaperMultiTermDot n m => ℝ) (1:ℝ≥0∞) p.1 (1:ℝ)) +
        paperMultiL1ConvolutionDot (q p) (b p)) k = _
      rw [← paperMultiL1Convolution_add_right_dot]
      exact hWeighted
    have hEntry := congrArg (lp.evalCLM ℝ (fun _ : PaperMultiTermDot n m => ℝ) 1 k) (hDec x)
    simp only [map_add,map_sum] at hEntry
    change (∑ p : F, (paperRealL1PushDot (fun u => paperMultiShiftTermDot u p.1) (q p) k +
      paperMultiL1ConvolutionDot (q p) (b p) k)) + R x k = x k at hEntry
    simp only [hTerm] at hEntry
    change (∑ p : F, paperMultiCauchyCoeffDot (A p) (fun a => g p a/g p p.1) k) +
      paperMultiUnweightVectorDot w t (R x) k =
        x k / t^paperMultiWeightedOrderDot w k
    apply (eq_div_iff (ne_of_gt (pow_pos ht _))).2
    rw [add_mul, Finset.sum_mul, paperMultiUnweightVector_restore_dot w t ht]
    exact hEntry
  · intro x k hk
    simp only [paperMultiUnweightVectorDot, hComp x k hk, zero_div]

/-- A fixed common positive radius and weight can be chosen for the finite
original generators AND any prescribed convergent input. The same radius
is then valid for all degree truncations of this input, by domination. -/
theorem paperMultiOriginalLeads_common_input_radius_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (g : F → PaperMultiTermDot n m → ℝ)
    (hLead : ∀ p : F, paperMultiLeadingDot (g p) p.1)
    (hConv : ∀ p : F, paperMultiConvergentArrayDot (g p))
    (f : PaperMultiTermDot n m → ℝ) (hf : paperMultiConvergentArrayDot f) :
    ∃ (w : PaperMultiExponentDot n) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧ t ≤ 1 ∧
      Summable (fun k => |f k| *t^paperMultiWeightedOrderDot w k) ∧
      (∀ p : F, Summable (fun k => |paperMultiNormalizedTailDot (g p) p.1 k| *
        t^paperMultiWeightedOrderDot w k)) ∧
      (∀ p : F, (∑' k, |paperMultiNormalizedTailDot (g p) p.1 k| *
        t^paperMultiWeightedOrderDot w k) ≤ (1/2:ℝ)*t^paperMultiWeightedOrderDot w p.1) := by
  obtain ⟨w,t₀,hw,ht₀,ht₀one,hSep,hSmall⟩ :=
    paperMultiOriginalLeads_small_weighted_tails_dot F g hLead hConv
  obtain ⟨r,hr,hS⟩ := hf
  let t := min t₀ r
  have ht : 0 < t := lt_min ht₀ hr
  have htt₀ : t ≤ t₀ := min_le_left _ _
  have htone : t ≤ 1 := htt₀.trans ht₀one
  have hTail (p : F) := paperMultiWeightedTailSmall_shrink_dot w (g p) p.1 t₀ t
    ht₀ ht htt₀
    (fun k hk => hSep p.1 p.2 k (paperMultiNormalizedTail_support_dot (hLead p) hk))
    (hSmall p).2.1 (hSmall p).2.2
  exact ⟨w,t,hw,ht,htone,
    paperMultiWeightedConvergent_of_radius_dot w hw f ht htone (min_le_right _ _) hS,
    fun p => (hTail p).1, fun p => (hTail p).2⟩

/-- Actual convergent coefficient division by a finite selection of original
leading arrays. Quotients are convergent and remainder is supported outside
the selected leading cones; there is no assumed analytic division theorem. -/
theorem paperMultiConvergentArray_division_dot {n m : ℕ}
    (F : Finset (PaperMultiTermDot n m))
    (g : F → PaperMultiTermDot n m → ℝ)
    (hLead : ∀ p : F, paperMultiLeadingDot (g p) p.1)
    (hConv : ∀ p : F, paperMultiConvergentArrayDot (g p))
    (f : PaperMultiTermDot n m → ℝ) (hf : paperMultiConvergentArrayDot f) :
    ∃ (q : F → PaperMultiExponentDot n → ℝ) (r : PaperMultiTermDot n m → ℝ),
      (∀ p, paperMultiConvergentScalarDot (q p)) ∧ paperMultiConvergentArrayDot r ∧
      (∀ k, (∑ p : F, paperMultiCauchyCoeffDot (q p) (fun a => g p a/g p p.1) k) + r k = f k) ∧
      (∀ k, (∃ p : F, paperMultiTermDividesDot p.1 k) → r k=0) := by
  classical
  obtain ⟨w,t,_,ht,htone,hfS,hS,hSmall⟩ :=
    paperMultiOriginalLeads_common_input_radius_dot F g hLead hConv f hf
  obtain ⟨D,R,hq,hr,hDec,hComp,_,_⟩ :=
    paperMultiWeightedDivision_exact_convergent_coeff_dot F g hLead w t ht htone hS hSmall
  let x := paperMultiWeightVectorDot w t ht f hfS
  let q (p : F) := paperMultiUnweightQuotientDot w t p.1
    (paperMultiConeQuotientDot F p (D x))
  let r := paperMultiUnweightVectorDot w t (R x)
  refine ⟨q,r,hq x,hr x,?_,hComp x⟩
  intro k
  have h := hDec x k
  rw [paperMultiUnweight_weight_dot w t ht f hfS] at h
  exact h

#print axioms paperRealL1Push_single_dot
#print axioms paperMultiL1Convolution_monomial_dot
#print axioms paperMultiL1Convolution_add_right_dot
#print axioms paperMultiNormalizedGenerator_weighted_dot
#print axioms paperMultiWeightedDivision_exact_convergent_coeff_dot
#print axioms paperMultiOriginalLeads_common_input_radius_dot
#print axioms paperMultiConvergentArray_division_dot

end Wigner.SupplementPV.AnalyticGerms
