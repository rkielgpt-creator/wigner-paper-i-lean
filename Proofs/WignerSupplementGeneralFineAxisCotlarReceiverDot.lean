module
public import WignerSteinStreetMaskCotlarClosureDot

@[expose] public section

/-! General finite bidegree almost-orthogonality receiver.

The earlier actual rank-five module has the particular word power 21 and
distance exponent 41. Here both the word power (chosen to be a power of
two after padding the smoothing word) and the distance exponent are
arbitrary. The input is only a small-fine-ratio positive-word estimate,
not an estimate for a dyadic array. No assumption is made that changing
the sign of the curve parameter inverts a group element. The two signed
operator orders are separate inputs. -/

noncomputable section
namespace WignerPaperISteinStreet

open scoped BigOperators

section FineGeometry

def generalAOAxisCoordDot (axis : Bool) (i : ℕ × ℕ) : ℕ :=
  if axis then i.2 else i.1

/-- The first index is at least as fine along a coordinate of maximum
separation. There is no order condition on the other coordinate. -/
def generalAOFineAxisDot (axis : Bool) (i j : ℕ × ℕ) : Prop :=
  generalAOAxisCoordDot axis j ≤ generalAOAxisCoordDot axis i ∧
  Nat.dist (generalAOAxisCoordDot axis i) (generalAOAxisCoordDot axis j) =
    maskMaxDistDot i j

theorem generalAOMaxDist_symm_dot (i j : ℕ × ℕ) :
    maskMaxDistDot i j = maskMaxDistDot j i := by
  unfold maskMaxDistDot
  rw [Nat.dist_comm i.1 j.1, Nat.dist_comm i.2 j.2]

theorem generalAOFineAxis_or_swap_dot (i j : ℕ × ℕ) :
    ∃ axis : Bool, generalAOFineAxisDot axis i j ∨ generalAOFineAxisDot axis j i := by
  have hex : ∃ axis : Bool,
      Nat.dist (generalAOAxisCoordDot axis i) (generalAOAxisCoordDot axis j) =
        maskMaxDistDot i j := by
    by_cases h : Nat.dist i.2 j.2 ≤ Nat.dist i.1 j.1
    · refine ⟨false, ?_⟩
      simp [generalAOAxisCoordDot, maskMaxDistDot, max_eq_left h]
    · refine ⟨true, ?_⟩
      simp [generalAOAxisCoordDot, maskMaxDistDot, max_eq_right (le_of_not_ge h)]
  obtain ⟨axis, hd⟩ := hex
  refine ⟨axis, ?_⟩
  by_cases h : generalAOAxisCoordDot axis j ≤ generalAOAxisCoordDot axis i
  · exact Or.inl ⟨h, hd⟩
  · refine Or.inr ⟨le_of_lt (lt_of_not_ge h), ?_⟩
    rw [Nat.dist_comm, ← generalAOMaxDist_symm_dot i j]
    exact hd

def generalAODyadicDecayDot (L : ℕ) (i j : ℕ × ℕ) : ℝ :=
  (1/2:ℝ)^(maskMaxDistDot i j / L)

theorem generalAODyadicDecay_symm_dot (L : ℕ) (i j : ℕ × ℕ) :
    generalAODyadicDecayDot L i j = generalAODyadicDecayDot L j i := by
  unfold generalAODyadicDecayDot
  rw [generalAOMaxDist_symm_dot i j]

theorem generalAODyadicDecay_pos_dot (L : ℕ) (i j : ℕ × ℕ) :
    0 < generalAODyadicDecayDot L i j := by
  unfold generalAODyadicDecayDot
  positivity

/-- The actual finer/coarser dyadic ratio along the selected axis is
no larger than the Lth power of the integer-block decay parameter. -/
theorem generalAOFineRatio_le_decay_pow_dot (L : ℕ)
    (i j : ℕ × ℕ) (axis : Bool) (hf : generalAOFineAxisDot axis i j) :
    (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis i) (generalAOAxisCoordDot axis j)) ≤
      (generalAODyadicDecayDot L i j)^L := by
  rw [hf.2, generalAODyadicDecayDot, ← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.div_mul_le_self _ _)

end FineGeometry

section FiniteGeometricRow

def generalAOCotlarBinDot (p L : ℕ) : ℕ := 2*(2*p)*L

def generalAOCotlarWeightDot (B : ℕ) (i j : ℕ × ℕ) : ℝ :=
  (1/2:ℝ)^(Nat.dist i.1 j.1/B + Nat.dist i.2 j.2/B)

theorem generalAOCotlarWeight_nonneg_dot (B : ℕ) (i j : ℕ × ℕ) :
    0 ≤ generalAOCotlarWeightDot B i j := by
  unfold generalAOCotlarWeightDot
  positivity

/-- Two-coordinate slack in the product majorant. This argument uses
only integer division, even when the positive-word exponent varies. -/
theorem generalAOBlockExponent_dot (q L d e : ℕ) (hL : 0 < L) :
    (d/(2*q*L) + e/(2*q*L))*q ≤ max d e / L := by
  apply (Nat.le_div_iff_mul_le hL).2
  have hd := Nat.div_mul_le_self d (2*q*L)
  have he := Nat.div_mul_le_self e (2*q*L)
  have hsum : d+e ≤ 2*max d e := by
    have h₁ := le_max_left d e
    have h₂ := le_max_right d e
    omega
  have h : 2*((d/(2*q*L)+e/(2*q*L))*q*L) ≤ 2*max d e := by
    calc
      _ = (d/(2*q*L))*(2*q*L) + (e/(2*q*L))*(2*q*L) := by ring
      _ ≤ d+e := Nat.add_le_add hd he
      _ ≤ _ := hsum
  omega

/-- Take a positive integral norm power and extract the unoptimized
summable Cotlar weight without real-root continuity or asymptotics. -/
theorem generalAOPow_to_weight_dot {b C : ℝ} (hb : 0 ≤ b) (hC : 1 ≤ C)
    (p L : ℕ) (hp : 0 < p) (hL : 0 < L) (i j : ℕ × ℕ)
    (h : b^p ≤ C * generalAODyadicDecayDot L i j) :
    b ≤ (C * generalAOCotlarWeightDot (generalAOCotlarBinDot p L) i j)^2 := by
  have _ := hb
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hPow : C ≤ C^(2*p) := by
    simpa only [pow_one] using pow_le_pow_right₀ hC (show 1 ≤ 2*p by omega)
  have hw : generalAODyadicDecayDot L i j ≤
      (generalAOCotlarWeightDot (generalAOCotlarBinDot p L) i j)^(2*p) := by
    unfold generalAODyadicDecayDot generalAOCotlarWeightDot generalAOCotlarBinDot maskMaxDistDot
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (generalAOBlockExponent_dot (2*p) L (Nat.dist i.1 j.1) (Nat.dist i.2 j.2) hL)
  have hh : b^p ≤ ((C * generalAOCotlarWeightDot (generalAOCotlarBinDot p L) i j)^2)^p := by
    calc
      _ ≤ C * generalAODyadicDecayDot L i j := h
      _ ≤ C^(2*p) *
          (generalAOCotlarWeightDot (generalAOCotlarBinDot p L) i j)^(2*p) :=
        mul_le_mul hPow hw (generalAODyadicDecay_pos_dot L i j).le (pow_nonneg hC0 _)
      _ = _ := by rw [← mul_pow, ← pow_mul]
  exact le_of_pow_le_pow_left₀ hp.ne' (sq_nonneg _) hh

/-- The distance bins contain at most twice their width, regardless
of holes in the finite mask. -/
theorem generalAODistanceBin_card_dot (B : ℕ) (hB : 0 < B) (i n : ℕ) (s : Finset ℕ) :
    (s.filter (fun j => Nat.dist i j/B=n)).card ≤ 2*B := by
  classical
  let S := s.filter (fun j => Nat.dist i j/B=n)
  let f : S → Bool × Fin B := fun j =>
    (decide (j.1 ≤ i), ⟨Nat.dist i j.1 % B, Nat.mod_lt _ hB⟩)
  have hf : Function.Injective f := by
    intro j k he
    have hs : decide (j.1 ≤ i) = decide (k.1 ≤ i) := congrArg Prod.fst he
    have hr : Nat.dist i j.1 % B = Nat.dist i k.1 % B :=
      congrArg (fun z : Bool × Fin B => z.2.1) he
    have hj : Nat.dist i j.1/B=n := (Finset.mem_filter.mp j.2).2
    have hk : Nat.dist i k.1/B=n := (Finset.mem_filter.mp k.2).2
    have hdist : Nat.dist i j.1 = Nat.dist i k.1 := by
      calc
        _ = B*(Nat.dist i j.1/B) + Nat.dist i j.1 % B :=
          (Nat.div_add_mod _ _).symm
        _ = B*(Nat.dist i k.1/B) + Nat.dist i k.1 % B := by rw [hj, hk, hr]
        _ = _ := Nat.div_add_mod _ _
    apply Subtype.ext
    by_cases hj' : j.1 ≤ i
    · have hk' : k.1 ≤ i := by simpa [hj'] using hs.symm
      rw [Nat.dist_eq_sub_of_le_right hj', Nat.dist_eq_sub_of_le_right hk'] at hdist
      omega
    · have hk' : ¬ k.1 ≤ i := by simpa [hj'] using hs.symm
      rw [Nat.dist_eq_sub_of_le (le_of_not_ge hj'),
        Nat.dist_eq_sub_of_le (le_of_not_ge hk')] at hdist
      omega
  simpa [S] using Fintype.card_le_of_injective f hf

theorem generalAODistanceBlock_sum_dot (B : ℕ) (hB : 0 < B) (i : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, (1/2:ℝ)^(Nat.dist i j/B) ≤ 4*(B:ℝ) := by
  classical
  let bin := fun j => Nat.dist i j/B
  let bins := s.image bin
  calc
    _ = ∑ n ∈ bins, ∑ j ∈ s.filter (fun j => bin j=n), (1/2:ℝ)^(bin j) :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image.mpr ⟨j,hj,rfl⟩)
        (fun j => (1/2:ℝ)^(bin j))).symm
    _ = ∑ n ∈ bins, (s.filter (fun j => bin j=n)).card*(1/2:ℝ)^n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show (∑ j ∈ s.filter (fun j => bin j=n), (1/2:ℝ)^(bin j)) =
          ∑ _j ∈ s.filter (fun j => bin j=n), (1/2:ℝ)^n by
            apply Finset.sum_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]]
      simp
    _ ≤ ∑ n ∈ bins, (2*(B:ℝ))*(1/2:ℝ)^n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast generalAODistanceBin_card_dot B hB i n s) (by positivity)
    _ = (2*(B:ℝ))*(∑ n ∈ bins, (1/2:ℝ)^n) := by rw [Finset.mul_sum]
    _ ≤ (2*(B:ℝ))*(∑' n : ℕ, (1/2:ℝ)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum bins
        (fun _ _ => by positivity)
    _ = 4*(B:ℝ) := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem generalAOCotlarWeight_sum_dot (B : ℕ) (hB : 0 < B)
    (i : ℕ × ℕ) (s : Finset (ℕ × ℕ)) :
    ∑ j ∈ s, generalAOCotlarWeightDot B i j ≤ (4*(B:ℝ))^2 := by
  classical
  let X := s.image Prod.fst
  let Y := s.image Prod.snd
  have hs : s ⊆ X.product Y := by
    intro j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩, Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
  calc
    _ ≤ ∑ j ∈ X.product Y, generalAOCotlarWeightDot B i j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun j _ _ => generalAOCotlarWeight_nonneg_dot B i j)
    _ = (∑ j ∈ X, (1/2:ℝ)^(Nat.dist i.1 j/B)) *
        (∑ k ∈ Y, (1/2:ℝ)^(Nat.dist i.2 k/B)) := by
      simp [Finset.sum_product, generalAOCotlarWeightDot, pow_add, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul (generalAODistanceBlock_sum_dot B hB i.1 X)
        (generalAODistanceBlock_sum_dot B hB i.2 Y) (Finset.sum_nonneg (fun _ _ => by positivity))
        (by positivity)

end FiniteGeometricRow

section PositiveWord
variable {R : Type*} [NormedRing R] [NormOneClass R] [StarRing R] [CStarRing R]

def generalAOPositivePowerDot (m : ℕ) : ℕ := 2*2^m

omit [NormOneClass R] in
/-- The positive word may be padded to a power-of-two number of
blocks. The C-star norm identity is exact for every such length. -/
theorem generalAOPairPositivePower_norm_dot (P : R) (m : ℕ) :
    ‖(P*star P)^(2^m)‖ = ‖P‖^(generalAOPositivePowerDot m) := by
  have hs : IsSelfAdjoint (P*star P) := by
    simpa only [star_star] using IsSelfAdjoint.star_mul_self (star P)
  have hN : ‖P*star P‖ = ‖P‖^2 := by
    simpa only [star_star, norm_star, pow_two] using
      (CStarRing.norm_star_mul_self (x:=star P))
  rw [hs.norm_pow_two_pow, hN, ← pow_mul, generalAOPositivePowerDot]

/-- Distinct signed alternating orders; no reflection identity
for the underlying analytic path is being used. -/
def generalAOSignedPairDot (flip : Bool) (A B : R) : R :=
  if flip then A*star B else star A*B

omit [NormOneClass R] in
theorem generalAOSignedPair_swap_norm_dot (flip : Bool) (A B : R) :
    ‖generalAOSignedPairDot flip A B‖ = ‖generalAOSignedPairDot flip B A‖ := by
  calc
    _ = ‖star (generalAOSignedPairDot flip A B)‖ := (norm_star _).symm
    _ = _ := by cases flip <;> simp [generalAOSignedPairDot, star_mul]

omit [NormOneClass R] in
theorem generalAOSignedPair_norm_bound_dot (flip : Bool) (A B : R)
    {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖generalAOSignedPairDot flip A B‖ ≤ M^2 := by
  cases flip
  · change ‖star A*B‖ ≤ M^2
    calc
      _ ≤ ‖star A‖*‖B‖ := norm_mul_le _ _
      _ ≤ _ := by rw [norm_star, pow_two]; exact mul_le_mul hA hB (norm_nonneg _) hM
  · change ‖A*star B‖ ≤ M^2
    calc
      _ ≤ ‖A‖*‖star B‖ := norm_mul_le _ _
      _ ≤ _ := by rw [norm_star, pow_two]; exact mul_le_mul hA hB (norm_nonneg _) hM

omit [NormOneClass R] in
/-- The fine-first estimates give both orientations for all
pairs by adjunction and swapping only the entire indices. -/
theorem generalAOMask_pair_power_dot {I : Type*} (ι : I → ℕ × ℕ)
    (T : I → R) (m L : ℕ) (C : ℝ)
    (hWord : ∀ i j axis flip, generalAOFineAxisDot axis (ι i) (ι j) →
      ‖(generalAOSignedPairDot flip (T i) (T j) *
        star (generalAOSignedPairDot flip (T i) (T j)))^(2^m)‖ ≤
        C * generalAODyadicDecayDot L (ι i) (ι j)) :
    ∀ i j flip, ‖generalAOSignedPairDot flip (T i) (T j)‖^(generalAOPositivePowerDot m) ≤
      C * generalAODyadicDecayDot L (ι i) (ι j) := by
  intro i j flip
  obtain ⟨axis, haxis | haxis⟩ := generalAOFineAxis_or_swap_dot (ι i) (ι j)
  · rw [← generalAOPairPositivePower_norm_dot]
    exact hWord i j axis flip haxis
  · rw [generalAOSignedPair_swap_norm_dot flip (T i) (T j),
      generalAODyadicDecay_symm_dot L (ι i) (ι j), ← generalAOPairPositivePower_norm_dot]
    exact hWord j i axis flip haxis

/-- Actual finite Cotlar--Stein consequence of the signed positive
word estimates. The finite mask need not be a rectangular product,
and none of its profiles need agree across a row or column. -/
theorem generalAOMask_from_fine_word_dot {I : Type*} [Fintype I]
    (ι : I → ℕ × ℕ) (hi : Function.Injective ι) (T : I → R)
    (m L : ℕ) (hL : 0 < L) (C : ℝ) (hC : 1 ≤ C)
    (hWord : ∀ i j axis flip, generalAOFineAxisDot axis (ι i) (ι j) →
      ‖(generalAOSignedPairDot flip (T i) (T j) *
          star (generalAOSignedPairDot flip (T i) (T j)))^(2^m)‖ ≤
        C * generalAODyadicDecayDot L (ι i) (ι j)) :
    ‖∑ i, T i‖ ≤ C * (4*(generalAOCotlarBinDot (generalAOPositivePowerDot m) L : ℝ))^2 := by
  classical
  let p := generalAOPositivePowerDot m
  let B := generalAOCotlarBinDot p L
  have hp : 0 < p := by dsimp [p, generalAOPositivePowerDot]; positivity
  have hB : 0 < B := by dsimp [B, generalAOCotlarBinDot]; positivity
  let a := fun i j => C * generalAOCotlarWeightDot B (ι i) (ι j)
  have hPair := generalAOMask_pair_power_dot ι T m L C hWord
  apply finite_cotlar_stein T a _ (by positivity)
    (fun i j => mul_nonneg (zero_le_one.trans hC) (generalAOCotlarWeight_nonneg_dot B (ι i) (ι j)))
  · intro i
    change (∑ j : I, C * generalAOCotlarWeightDot B (ι i) (ι j)) ≤ _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    rw [← Finset.sum_image (fun _ _ _ _ hij => hi hij)]
    exact generalAOCotlarWeight_sum_dot B hB (ι i) (Finset.univ.image ι)
  · intro i j
    exact generalAOPow_to_weight_dot (norm_nonneg _) hC p L hp hL _ _ (hPair i j false)
  · intro i j
    exact generalAOPow_to_weight_dot (norm_nonneg _) hC p L hp hL _ _ (hPair i j true)

/-- Final small-ratio receiver. The sole analytic premise is the
positive-word moment estimate after genuine reserved fine-profile
cancellation at ratio at most λ^L. Ratios not small enough use the
individual norm bound; they never enter the smoothing argument. -/
theorem generalAOMask_from_small_ratio_word_dot {I : Type*} [Fintype I]
    (ι : I → ℕ × ℕ) (hi : Function.Injective ι) (T : I → R)
    (m L : ℕ) (hL : 0 < L) (C M «λ₀» : ℝ) (hC : 1 ≤ C)
    (hM : 0 ≤ M) (hAtom : ∀ i, ‖T i‖ ≤ M) («hλ₀» : 0 < «λ₀»)
    (hSmall : ∀ i j axis flip, generalAOFineAxisDot axis (ι i) (ι j) →
      ∀ «λ» : ℝ, 0 < «λ» → «λ» ≤ «λ₀» →
      (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis (ι i))
        (generalAOAxisCoordDot axis (ι j))) ≤ «λ»^L →
      ‖(generalAOSignedPairDot flip (T i) (T j) *
          star (generalAOSignedPairDot flip (T i) (T j)))^(2^m)‖ ≤ C*«λ») :
    ‖∑ i, T i‖ ≤ max C ((M^2)^(generalAOPositivePowerDot m)/«λ₀») *
      (4*(generalAOCotlarBinDot (generalAOPositivePowerDot m) L : ℝ))^2 := by
  let K := max C ((M^2)^(generalAOPositivePowerDot m)/«λ₀»)
  have hK : 1 ≤ K := hC.trans (le_max_left _ _)
  apply generalAOMask_from_fine_word_dot ι hi T m L hL K hK
  intro i j axis flip hFine
  let «λ» := generalAODyadicDecayDot L (ι i) (ι j)
  have hp : 0 < «λ» := generalAODyadicDecay_pos_dot L (ι i) (ι j)
  by_cases «hλ» : «λ» ≤ «λ₀»
  · exact (hSmall i j axis flip hFine «λ» hp «hλ»
      (generalAOFineRatio_le_decay_pow_dot L (ι i) (ι j) axis hFine)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · rw [generalAOPairPositivePower_norm_dot]
    calc
      _ ≤ (M^2)^(generalAOPositivePowerDot m) :=
        pow_le_pow_left₀ (norm_nonneg _)
          (generalAOSignedPair_norm_bound_dot flip (T i) (T j) hM (hAtom i) (hAtom j)) _
      _ ≤ K*«λ₀» := (div_le_iff₀ «hλ₀»).mp (le_max_right _ _)
      _ ≤ K*«λ» := mul_le_mul_of_nonneg_left (le_of_not_ge «hλ») (zero_le_one.trans hK)

end PositiveWord

#print axioms generalAOFineAxis_or_swap_dot
#print axioms generalAOFineRatio_le_decay_pow_dot
#print axioms generalAOBlockExponent_dot
#print axioms generalAOPow_to_weight_dot
#print axioms generalAODistanceBin_card_dot
#print axioms generalAOCotlarWeight_sum_dot
#print axioms generalAOPairPositivePower_norm_dot
#print axioms generalAOMask_pair_power_dot
#print axioms generalAOMask_from_fine_word_dot
#print axioms generalAOMask_from_small_ratio_word_dot

end WignerPaperISteinStreet
