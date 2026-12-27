module
public import PaperOneTrapassoLongRowConstant

@[expose] public section

/-!
# Actual finite cross-scale row Schur estimate (positive long cells)

This is the oscillatory row side of Trapasso Lemma 4.8, for the
literal bounded operators on finite families of actual stopping
cells. The exact T T* composition kernel expands into its literal
cell-pair integrals. Actual support eliminates inactive/too-far
cells. Actual scalar Lemma 4.7, the output window width, curvature
gap rank and finite count give the displayed one-sided decay.
No spectral or operator norm estimate is assumed in this proof.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators ComplexConjugate

def longScaleCrossDataDot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) : FiniteRectKernelDot :=
  finiteKernelCompositionDataDot
    (positiveLongScaleDataDot S γ hγ a (fun i=>a i+s) (N*s) ε (mul_pos hN hs))
    (finiteKernelAdjointDataDot
      (positiveLongScaleDataDot T γ hγ c (fun j=>c j+t) (N*t) ε (mul_pos hN ht)))

theorem longScaleCross_value_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) (a : ι→ℝ) (c : κ→ℝ)
    (s t N ε x z : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) (hε : 0<ε) :
    (longScaleCrossDataDot S T γ hγ a c s t N ε hs ht hN).K (x,z)=
      ∑ i∈S,∑ j∈T,pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z := by
  unfold longScaleCrossDataDot positiveLongScaleDataDot
  rw [finiteKernelCompositionSum_adjoint_value_dot]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∫ y,positiveLongCellKernelDot γ (a i) (a i+s) (N*s) ε x y*
    conj (positiveLongCellKernelDot γ (c j) (c j+t) (N*t) ε z y))=_
  simpa only [add_sub_cancel_left] using
    pairLongKernel_eq_product_integral_dot γ (a i) (a i+s) (c j) (c j+t) N ε x z hε

theorem longScaleCross_pair_integrable_dot (γ : ℝ→ℝ) (hγ : Continuous γ)
    (a c s t N ε x : ℝ) (hs : 0<s) (ht : 0<t) (hN : 0<N) (hε : 0<ε) :
    Integrable (fun z=>‖pairLongKernelDot γ a (a+s) c (c+t) N ε x z‖) := by
  have hI : 0<N*(a+s-a) := by simpa only [add_sub_cancel_left] using mul_pos hN hs
  have hJ : 0<N*(c+t-c) := by simpa only [add_sub_cancel_left] using mul_pos hN ht
  let D := positiveLongCellProductDataDot γ hγ a (a+s) c (c+t) N ε hI hJ
  have he : (fun z=>‖D.K (x,z)‖)=(fun z=>‖pairLongKernelDot γ a (a+s) c (c+t) N ε x z‖) := by
    funext z
    exact congrArg norm (positiveLongCellProduct_value_dot γ hγ a (a+s) c (c+t) N ε x z hI hJ hε)
  exact he ▸ (finiteKernel_row_bound_dot D x).1

theorem longScaleCross_support_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (a : ι→ℝ) (c : κ→ℝ) {s t N ε x z : ℝ}
    (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 0<N)
    {i : ι} {j : κ} (hi : i∈S) (hj : j∈T)
    (hn : pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z≠0) :
    i∈activeLongCellsDot S a s N x ∧ j∈nearLongSmallCellsDot T c (a i) s t N := by
  have hI : 0<N*(a i+s-a i) := by simpa only [add_sub_cancel_left] using mul_pos hN hs
  have hJ : 0<N*(c j+t-c j) := by simpa only [add_sub_cancel_left] using mul_pos hN ht
  have hts' : N*(c j+t-c j)≤N*(a i+s-a i) := by
    simpa only [add_sub_cancel_left] using mul_le_mul_of_nonneg_left hts hN.le
  have h := longPairKernel_nonzero_support_dot γ hI hJ hts' hn
  refine ⟨Finset.mem_filter.mpr ⟨hi,?_⟩,Finset.mem_filter.mpr ⟨hj,?_⟩⟩
  · simpa only [add_sub_cancel_left] using h.1
  · simpa only [add_sub_cancel_left] using h.2.2

/-- Exact restricted finite sum of all nonzero pair kernels. -/
theorem longScaleCross_active_near_sum_dot {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (γ : ℝ→ℝ) (a : ι→ℝ) (c : κ→ℝ) {s t N ε x z : ℝ}
    (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 0<N) :
    (∑ i∈S,∑ j∈T,pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z)=
      ∑ i∈activeLongCellsDot S a s N x,∑ j∈nearLongSmallCellsDot T c (a i) s t N,
        pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z := by
  classical
  let A := activeLongCellsDot S a s N x
  let B : ι→Finset κ := fun i=>nearLongSmallCellsDot T c (a i) s t N
  let P : ι→κ→ℂ := fun i j=>pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z
  have hAS : A⊆S := Finset.filter_subset _ _
  have hBT (i : ι) : B i⊆T := Finset.filter_subset _ _
  have hA : (∑ i∈S,∑ j∈T,P i j)=(∑ i∈A,∑ j∈T,P i j) := by
    symm
    apply Finset.sum_subset hAS
    intro i hi hnot
    apply Finset.sum_eq_zero
    intro j hj
    by_contra hn
    exact hnot (longScaleCross_support_dot S T γ a c hs ht hts hN hi hj hn).1
  change (∑ i∈S,∑ j∈T,P i j)=(∑ i∈A,∑ j∈B i,P i j)
  rw [hA]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  apply Finset.sum_subset (hBT i)
  intro j hj hnot
  by_contra hn
  exact hnot (longScaleCross_support_dot S T γ a c hs ht hts hN (hAS hi) hj hn).2

/-- Integrated literal pair estimate, with exact multiplier
and gap weight. -/
theorem longScaleCross_pair_row_dot (γ γ' κ : ℝ→ℝ)
    {a c s t N ε x : ℝ} (hs : 0<s) (ht : 0<t) (hts : t≤s) (hN : 1≤N)
    (hε : 0<ε) (hOrder : a+s≤c ∨ c+t≤a ∨ (a=c ∧ a+s=c+t))
    (hγ : ∀ q,HasDerivAt γ (γ' q) q) (hγ' : ∀ q,HasDerivAt γ' (κ q) q)
    (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStopI : s^2*(∫ q in cellTripleDot a (a+s),κ q)≤1)
    (hStopJ : t^2*(∫ q in cellTripleDot c (c+t),κ q)≤1) :
    (∫ z,‖pairLongKernelDot γ a (a+s) c (c+t) N ε x z‖)≤
      (18/(N^2*s))*(3*Real.sqrt (N*t*s))*longGapReciprocalDot a (a+s) c (c+t) t κ := by
  have hGamma : Continuous γ := continuous_iff_continuousAt.mpr fun q=>(hγ q).continuousAt
  let G := 1+t^2*gapMassDot (pairLongGapDot a (a+s) c (c+t)) κ
  have hG : 0<G := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (longGapMass_nonneg_dot a (a+s) c (c+t) κ hκ0)))
  have hB : 0≤18/(N^2*s*G) := by positivity
  have hPoint (z : ℝ) : ‖pairLongKernelDot γ a (a+s) c (c+t) N ε x z‖≤18/(N^2*s*G) := by
    have h := pairLong_kernel_bound_dot (ε:=ε) γ γ' κ (show a<a+s by linarith)
      (show c<c+t by linarith)
      (show c+t-c≤a+s-a by simpa only [add_sub_cancel_left] using hts)
      hN hOrder hγ hγ' hκ hκ0
      (show (a+s-a)^2*(∫ q in cellTripleDot a (a+s),κ q)≤1 by
        simpa only [add_sub_cancel_left] using hStopI)
      (show (c+t-c)^2*(∫ q in cellTripleDot c (c+t),κ q)≤1 by
        simpa only [add_sub_cancel_left] using hStopJ) (x:=x) (z:=z)
    simpa only [add_sub_cancel_left,G] using h
  have hRow := longPairKernel_row_of_pointwise_dot γ hGamma
    (show a<a+s by linarith) (show c<c+t by linarith)
    (show c+t-c≤a+s-a by simpa only [add_sub_cancel_left] using hts)
    hN hε hB hPoint
  have hRow' : (∫ z,‖pairLongKernelDot γ a (a+s) c (c+t) N ε x z‖)≤
      (18/(N^2*s*G))*(3*Real.sqrt (N*t*s)) := by
    simpa only [add_sub_cancel_left,mul_assoc] using hRow
  refine hRow'.trans_eq ?_
  change (18/(N^2*s*G))*(3*Real.sqrt (N*t*s))=
    (18/(N^2*s))*(3*Real.sqrt (N*t*s))*(1/G)
  field_simp [show N≠0 by linarith,ne_of_gt hs,hG.ne'] <;> ring

/-- Literal almost-orthogonal oscillatory row estimate. The entire
finite cross-scale operator's actual composition kernel decays
with N and the ratio s/t, independently of family cardinalities. -/
theorem longScaleCross_oscillatory_row_dot {ι κι : Type*} (S : Finset ι) (T : Finset κι)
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
    (∫ z,‖(longScaleCrossDataDot S T γ hGamma a c s t N ε hs ht
        (by linarith : 0<N)).K (x,z)‖)≤97200/fourthRootDot (N*(s/t)) := by
  classical
  have hN0 : 0<N := by linarith
  let D := longScaleCrossDataDot S T γ hGamma a c s t N ε hs ht hN0
  let A := activeLongCellsDot S a s N x
  let B : ι→Finset κι := fun i=>nearLongSmallCellsDot T c (a i) s t N
  let P : ι→κι→ℝ→ℂ := fun i j z=>pairLongKernelDot γ (a i) (a i+s) (c j) (c j+t) N ε x z
  let C := (18/(N^2*s))*(3*Real.sqrt (N*t*s))
  let F := fourthRootDot (N*(s/t))
  have hC : 0≤C := by dsimp [C]; positivity
  have hF : 0≤F := fourthRoot_nonneg_dot _
  have hAS : A⊆S := Finset.filter_subset _ _
  have hBT (i : ι) : B i⊆T := Finset.filter_subset _ _
  have hPI (i : ι) (j : κι) : Integrable (fun z=>‖P i j z‖) :=
    longScaleCross_pair_integrable_dot γ hGamma (a i) (c j) s t N ε x hs ht hN0 hε
  have hMajor : Integrable (fun z=>∑ i∈A,∑ j∈B i,‖P i j z‖) :=
    integrable_finsetSum A fun i _=>integrable_finsetSum (B i) fun j _=>hPI i j
  have hPoint (z : ℝ) : ‖D.K (x,z)‖≤∑ i∈A,∑ j∈B i,‖P i j z‖ := by
    have he : D.K (x,z)=∑ i∈A,∑ j∈B i,P i j z :=
      (longScaleCross_value_dot S T γ hGamma a c s t N ε x z hs ht hN0 hε).trans
        (longScaleCross_active_near_sum_dot S T γ a c hs ht hts hN0)
    rw [he]
    exact (norm_sum_le A _).trans (Finset.sum_le_sum fun i _=>norm_sum_le (B i) _)
  have hPair (i : ι) (hi : i∈A) (j : κι) (hj : j∈B i) :
      (∫ z,‖P i j z‖)≤C*longGapReciprocalDot (a i) (a i+s) (c j) (c j+t) t κ :=
    longScaleCross_pair_row_dot γ γ' κ hs ht hts hN hε
      (hOrder i (hAS hi) j (hBT i hj)) hγ hγ' hκ hκ0
      (hStopS i (hAS hi)) (hStopT j (hBT i hj))
  have hSumB (i : ι) (hi : i∈A) :
      (∑ j∈B i,∫ z,‖P i j z‖)≤C*(600*F) := by
    calc
      _ ≤ ∑ j∈B i,C*longGapReciprocalDot (a i) (a i+s) (c j) (c j+t) t κ :=
        Finset.sum_le_sum fun j hj=>hPair i hi j hj
      _ = C*(∑ j∈B i,longGapReciprocalDot (a i) (a i+s) (c j) (c j+t) t κ) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (longGap_near_sum_bound_dot T c hs ht hts hN hDT
          (hOrder i (hAS hi)) κ hκ hκ0 hBadT) hC
  have hCard : (A.card:ℝ)≤3*N := activeLongCells_count_dot S a hs hN hDS
  change (∫ z,‖D.K (x,z)‖)≤97200/F
  calc
    _ ≤ ∫ z,∑ i∈A,∑ j∈B i,‖P i j z‖ :=
      integral_mono (finiteKernel_row_bound_dot D x).1 hMajor hPoint
    _ = ∑ i∈A,∑ j∈B i,∫ z,‖P i j z‖ := by
      rw [integral_finsetSum A (fun i _=>integrable_finsetSum (B i) fun j _=>hPI i j)]
      refine Finset.sum_congr rfl fun i _=>integral_finsetSum (B i) (fun j _=>hPI i j)
    _ ≤ ∑ i∈A,C*(600*F) := Finset.sum_le_sum hSumB
    _ = (A.card:ℝ)*(C*(600*F)) := by simp [nsmul_eq_mul]
    _ ≤ (3*N)*(C*(600*F)) := mul_le_mul_of_nonneg_right hCard
      (mul_nonneg hC (mul_nonneg (by norm_num) hF))
    _ = _ := longScale_row_constant_dot hs ht hN0

#print axioms longScaleCross_value_dot
#print axioms longScaleCross_pair_integrable_dot
#print axioms longScaleCross_support_dot
#print axioms longScaleCross_active_near_sum_dot
#print axioms longScaleCross_pair_row_dot
#print axioms longScaleCross_oscillatory_row_dot
end Wigner.PaperOneTrapasso
