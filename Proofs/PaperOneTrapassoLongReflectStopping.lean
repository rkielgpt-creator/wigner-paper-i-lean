module
public import PaperOneTrapassoLongReflect

@[expose] public section

/-!
# Reflection of the actual smooth curvature and stopping cells

The reflected graph derivative is -γ'(-x), and its second
derivative is κ(-x), preserving nonnegative curvature. Exact
measure-preserving negation identifies the original and reflected
triple/nonuple integrals, and disjointness/order conditions
reverse on the literal half-open reflected cells. Consequently
the previously derived positive-product row estimate applies
to the actual reversed product.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory

theorem reflectedGraph_derivatives_dot (γ γ' κ : ℝ→ℝ)
    (hγ : ∀ q,HasDerivAt γ (γ' q) q)
    (hγ' : ∀ q,HasDerivAt γ' (κ q) q) :
    (∀ q,HasDerivAt (reflectedGraphDot γ) (-γ' (-q)) q) ∧
    (∀ q,HasDerivAt (fun q=> -γ' (-q)) (κ (-q)) q) := by
  constructor
  · intro q
    simpa only [reflectedGraphDot,Function.comp_def,mul_neg, mul_one] using!
      (hγ (-q)).comp q (hasDerivAt_neg' (x:=q))
  · intro q
    simpa only [Function.comp_def,mul_neg,mul_one,neg_neg,Pi.neg_apply] using!
      ((hγ' (-q)).comp q (hasDerivAt_neg' (x:=q))).neg

theorem reflectedCell_right_dot {ι : Type*} (a : ι→ℝ) (s : ℝ) (i : ι) :
    reflectedCellStartDot a s i+s= -(a i) := by
  unfold reflectedCellStartDot
  ring

theorem reflectedCell_disjoint_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {s : ℝ} (hs : 0<s)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s))) :
    (↑S : Set ι).PairwiseDisjoint
      (fun i=>Ico (reflectedCellStartDot a s i) (reflectedCellStartDot a s i+s)) := by
  intro i hi j hj hne
  have hij : a i≠a j :=
    fun h=>hne (equalCell_starts_injOn_dot S a hs hD hi hj h)
  apply Set.disjoint_left.mpr
  intro x hx hy
  change -(a i+s)≤x ∧ x< -(a i+s)+s at hx
  change -(a j+s)≤x ∧ x< -(a j+s)+s at hy
  rcases lt_or_gt_of_ne hij with ho|ho
  · have h := equalCell_before_dot S a hs hD hi hj ho
    linarith [hx.1,hy.2]
  · have h := equalCell_before_dot S a hs hD hj hi ho
    linarith [hy.1,hx.2]

theorem reflectedCell_crossOrder_dot {a c s t : ℝ}
    (h : a+s≤c ∨ c+t≤a ∨ (a=c ∧ a+s=c+t)) :
    -(a+s)+s≤ -(c+t) ∨ -(c+t)+t≤ -(a+s) ∨
      (-(a+s)= -(c+t) ∧ -(a+s)+s= -(c+t)+t) := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩)

theorem reflectedCell_triple_mass_dot (a s : ℝ) (κ : ℝ→ℝ) :
    (∫ q in cellTripleDot (-(a+s)) (-(a+s)+s),κ (-q))=
    ∫ q in cellTripleDot a (a+s),κ q := by
  have hSet : (fun q : ℝ=> -q) ⁻¹' cellTripleDot a (a+s)=
      cellTripleDot (-(a+s)) (-(a+s)+s) := by
    ext q
    change (a-((a+s)-a)≤ -q ∧ -q≤a+s+((a+s)-a)) ↔
      (-(a+s)-((-(a+s)+s)-(-(a+s)))≤q ∧
        q≤ -(a+s)+s+((-(a+s)+s)-(-(a+s))))
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  rw [← hSet]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg κ _

theorem reflectedCell_nonuple_mass_dot (a s : ℝ) (κ : ℝ→ℝ) :
    (∫ q in cellNonupleDot (-(a+s)) (-(a+s)+s),κ (-q))=
    ∫ q in cellNonupleDot a (a+s),κ q := by
  have hSet : (fun q : ℝ=> -q) ⁻¹' cellNonupleDot a (a+s)=
      cellNonupleDot (-(a+s)) (-(a+s)+s) := by
    ext q
    change (a-4*((a+s)-a)≤ -q ∧ -q≤a+s+4*((a+s)-a)) ↔
      (-(a+s)-4*((-(a+s)+s)-(-(a+s)))≤q ∧
        q≤ -(a+s)+s+4*((-(a+s)+s)-(-(a+s))))
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  rw [← hSet]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg κ _

/-- Oscillatory row estimate for the actual reverse product. All
reflected hypotheses are consequences of the supplied original
literal stopping and differentiability conditions. -/
theorem longScaleReverse_oscillatory_row_dot {ι κι : Type*} (S : Finset ι) (T : Finset κι)
    (γ γ' κ : ℝ→ℝ) (hGamma : Continuous γ) (a : ι→ℝ) (c : κι→ℝ)
    {s t N ε : ℝ} (x : ℝ) (hs : 0<s) (ht : 0<t) (hts : t≤s)
    (hN : 1≤N) (hε : 0<ε)
    (hDS : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (a i+s)))
    (hDT : (↑T : Set κι).PairwiseDisjoint (fun j=>Ico (c j) (c j+t)))
    (hOrder : ∀ i∈S,∀ j∈T,a i+s≤c j ∨ c j+t≤a i ∨ (a i=c j ∧ a i+s=c j+t))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStopS : ∀ i∈S,s^2*(∫ q in cellTripleDot (a i) (a i+s),κ q)≤1)
    (hStopT : ∀ j∈T,t^2*(∫ q in cellTripleDot (c j) (c j+t),κ q)≤1)
    (hBadT : ∀ j∈T,1<4*t^2*(∫ q in cellNonupleDot (c j) (c j+t),κ q)) :
    (∫ z,‖(longScaleReverseDataDot S T γ hGamma a c s t N ε hs ht
        (by linarith : 0<N)).K (x,z)‖)≤97200/fourthRootDot (N*(s/t)) := by
  rw [longScaleReverse_reflect_row_dot]
  have hDer := reflectedGraph_derivatives_dot γ γ' κ hγ hγ'
  apply longScaleCross_oscillatory_row_dot S T (reflectedGraphDot γ)
    (fun q=> -γ' (-q)) (fun q=>κ (-q)) (reflectedGraph_continuous_dot γ hGamma)
    (reflectedCellStartDot a s) (reflectedCellStartDot c t) (-x) hs ht hts hN hε
    (reflectedCell_disjoint_dot S a hs hDS) (reflectedCell_disjoint_dot T c ht hDT)
    (fun i hi j hj=>reflectedCell_crossOrder_dot (hOrder i hi j hj))
    hDer.1 hDer.2 (hκ.comp continuous_neg) (fun q=>hκ0 (-q))
  · intro i hi
    simpa only [reflectedCellStartDot,reflectedCell_triple_mass_dot] using hStopS i hi
  · intro j hj
    simpa only [reflectedCellStartDot,reflectedCell_triple_mass_dot] using hStopT j hj
  · intro j hj
    simpa only [reflectedCellStartDot,reflectedCell_nonuple_mass_dot] using hBadT j hj

#print axioms reflectedGraph_derivatives_dot
#print axioms reflectedCell_right_dot
#print axioms reflectedCell_disjoint_dot
#print axioms reflectedCell_crossOrder_dot
#print axioms reflectedCell_triple_mass_dot
#print axioms reflectedCell_nonuple_mass_dot
#print axioms longScaleReverse_oscillatory_row_dot
end Wigner.PaperOneTrapasso
