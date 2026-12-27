module
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist
public import WignerSteinStreetFiniteCotlarDot

@[expose] public section
/-! Pure finite norm-power and summability closure for the two-parameter
AO proof. No real root or optimized decay exponent is needed. Dyadic
integer block lengths 41 and 6888 are chosen so that the positive
42nd norm power bound leads to a summable product-geometric majorant.
The dyadic mask can be arbitrary and injectively indexed. -/
noncomputable section
namespace WignerPaperISteinStreet
open scoped BigOperators InnerProductSpace

section Cstar
variable {R : Type*} [NormedRing R] [NormOneClass R] [StarRing R] [CStarRing R]

theorem selfAdjoint_norm_pow21_dot {X : R} (hX : IsSelfAdjoint X) :
    ‖X^21‖=‖X‖^21 := by
  apply le_antisymm (norm_pow_le _ _)
  by_cases h0 : ‖X‖=0
  · simp [norm_eq_zero.mp h0]
  have hp : 0<‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h32 : ‖X^32‖=‖X‖^32 := hX.norm_pow_two_pow 5
  have h := calc
    ‖X‖^21 * ‖X‖^11=‖X‖^32 := by rw [←pow_add]
    _=‖X^32‖ := h32.symm
    _=‖X^21*X^11‖ := by rw [←pow_add]
    _≤‖X^21‖*‖X^11‖ := norm_mul_le _ _
    _≤‖X^21‖*‖X‖^11 :=
      mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _)
  exact le_of_mul_le_mul_right h (pow_pos hp _)

theorem pair_positive_power_norm_dot (P : R) :
    ‖(P*star P)^21‖=‖P‖^42 := by
  have hs : IsSelfAdjoint (P*star P) := by
    simpa only [star_star] using IsSelfAdjoint.star_mul_self (star P)
  have hN : ‖P*star P‖=‖P‖^2 := by
    simpa only [star_star,norm_star,pow_two] using (CStarRing.norm_star_mul_self (x:=star P))
  rw [selfAdjoint_norm_pow21_dot hs,hN,←pow_mul]

end Cstar

theorem operator_norm_of_all_inner_bound_dot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H→L[ℂ]H)
    {C : ℝ} (hC : 0≤C) (h : ∀ v x,‖⟪v,T x⟫_ℂ‖≤C*‖v‖*‖x‖) :
    ‖T‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  by_cases hx : ‖T x‖=0
  · rw [hx]; positivity
  have hp : 0<‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hh:=h (T x) x
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  have hh' : ‖T x‖*‖T x‖≤(C*‖x‖)*‖T x‖ := by nlinarith
  exact le_of_mul_le_mul_right hh' hp

def maskMaxDistDot (i j : ℕ×ℕ) : ℕ := max (Nat.dist i.1 j.1) (Nat.dist i.2 j.2)
def maskDyadicLambdaDot (i j : ℕ×ℕ) : ℝ := (1/2:ℝ)^(maskMaxDistDot i j/41)
def maskBlockWeightDot (i j : ℕ×ℕ) : ℝ :=
  (1/2:ℝ)^(Nat.dist i.1 j.1/6888+Nat.dist i.2 j.2/6888)

theorem maskBlockWeight_nonneg_dot (i j : ℕ×ℕ) : 0≤maskBlockWeightDot i j := by
  unfold maskBlockWeightDot; positivity

/-- Elementary integer exponent comparison, both coordinates included.
The positive power norm has exponent 42, while the Cotlar weight is
squared; 6888 = 2*84*41 provides the two-coordinate slack. -/
theorem maskBlock_exponent_dot (i j : ℕ×ℕ) :
    84*(Nat.dist i.1 j.1/6888+Nat.dist i.2 j.2/6888)≤maskMaxDistDot i j/41 := by
  have h1:=Nat.div_mul_le_self (Nat.dist i.1 j.1) 6888
  have h2:=Nat.div_mul_le_self (Nat.dist i.2 j.2) 6888
  have hd1:=le_max_left (Nat.dist i.1 j.1) (Nat.dist i.2 j.2)
  have hd2:=le_max_right (Nat.dist i.1 j.1) (Nat.dist i.2 j.2)
  unfold maskMaxDistDot
  omega

theorem maskPow42_to_cotlar_weight_dot {b C : ℝ} (hb : 0≤b) (hC : 1≤C)
    (i j : ℕ×ℕ) (h : b^42≤C*maskDyadicLambdaDot i j) :
    b≤(C*maskBlockWeightDot i j)^2 := by
  have hC0 : 0≤C := by linarith
  have hPow : C≤C^84 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC (show 1≤(84:ℕ) by decide)
  have hw : maskDyadicLambdaDot i j≤(maskBlockWeightDot i j)^84 := by
    unfold maskDyadicLambdaDot maskBlockWeightDot
    rw [←pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by have h:=maskBlock_exponent_dot i j; omega)
  have hh : b^42≤((C*maskBlockWeightDot i j)^2)^42 := by
    calc
      _≤C*maskDyadicLambdaDot i j := h
      _≤C^84*(maskBlockWeightDot i j)^84 :=
        mul_le_mul hPow hw (by unfold maskDyadicLambdaDot; positivity) (pow_nonneg hC0 _)
      _=_ := by rw [←mul_pow,←pow_mul]
  exact le_of_pow_le_pow_left₀ (by decide : (42:ℕ)≠0) (sq_nonneg _) hh

/-- The two-sided dyadic count is independent of any masks. Each bin
distance/6888 has at most 2·6888 distinct indices, by injection into
side × remainder. -/
theorem natDistanceBin_card_dot (i n : ℕ) (s : Finset ℕ) :
    (s.filter (fun j=>Nat.dist i j/6888=n)).card≤2*6888 := by
  classical
  let S:=s.filter (fun j=>Nat.dist i j/6888=n)
  let f : S→Bool×Fin 6888:=fun j=>
    (decide (j.1≤ i),⟨Nat.dist i j.1%6888,Nat.mod_lt _ (by decide)⟩)
  have hf : Function.Injective f := by
    intro j k he
    have hs : decide (j.1≤ i)=decide (k.1≤ i) := congrArg Prod.fst he
    have hr : Nat.dist i j.1%6888=Nat.dist i k.1%6888 :=
      congrArg (fun z : Bool×Fin 6888=>z.2.1) he
    have hj : Nat.dist i j.1/6888=n := (Finset.mem_filter.mp j.2).2
    have hk : Nat.dist i k.1/6888=n := (Finset.mem_filter.mp k.2).2
    have hdist : Nat.dist i j.1=Nat.dist i k.1 := by
      have hJ:=Nat.div_add_mod (Nat.dist i j.1) 6888
      have hK:=Nat.div_add_mod (Nat.dist i k.1) 6888
      omega
    apply Subtype.ext
    by_cases hj' : j.1≤ i
    · have hk' : k.1≤ i := by simpa [hj'] using hs.symm
      rw [Nat.dist_eq_sub_of_le_right hj',Nat.dist_eq_sub_of_le_right hk'] at hdist
      omega
    · have hk' : ¬k.1≤ i := by simpa [hj'] using hs.symm
      rw [Nat.dist_eq_sub_of_le (le_of_not_ge hj'),Nat.dist_eq_sub_of_le (le_of_not_ge hk')] at hdist
      omega
  simpa [S] using Fintype.card_le_of_injective f hf

theorem natDistanceBlock_sum_dot (i : ℕ) (s : Finset ℕ) :
    ∑ j∈s,(1/2:ℝ)^(Nat.dist i j/6888)≤4*6888 := by
  classical
  let bin:=fun j=>Nat.dist i j/6888
  let bins:=s.image bin
  calc
    _=∑ n∈bins,∑ j∈s.filter (fun j=>bin j=n),(1/2:ℝ)^(bin j) :=
      (Finset.sum_fiberwise_of_maps_to (fun j hj=>Finset.mem_image.mpr ⟨j,hj,rfl⟩)
        (fun j=>(1/2:ℝ)^(bin j))).symm
    _=∑ n∈bins,(s.filter (fun j=>bin j=n)).card*(1/2:ℝ)^n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show (∑ j∈s.filter (fun j=>bin j=n),(1/2:ℝ)^(bin j))=
          ∑ _j∈s.filter (fun j=>bin j=n),(1/2:ℝ)^n by
            apply Finset.sum_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]]
      simp
    _≤∑ n∈bins,(2*6888:ℝ)*(1/2:ℝ)^n := by
      apply Finset.sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast natDistanceBin_card_dot i n s) (by positivity)
    _=(2*6888:ℝ)*(∑ n∈bins,(1/2:ℝ)^n) := by rw [Finset.mul_sum]
    _≤(2*6888:ℝ)*(∑' n : ℕ,(1/2:ℝ)^n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum bins
        (fun _ _=>by positivity)
    _=4*6888 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem maskBlockWeight_sum_dot (i : ℕ×ℕ) (s : Finset (ℕ×ℕ)) :
    ∑ j∈s,maskBlockWeightDot i j≤(4*6888:ℝ)^2 := by
  classical
  let X:=s.image Prod.fst
  let Y:=s.image Prod.snd
  have hs : s⊆X.product Y := by
    intro j hj
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
  calc
    _≤∑ j∈X.product Y,maskBlockWeightDot i j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _=>maskBlockWeight_nonneg_dot i j)
    _=(∑ j∈X,(1/2:ℝ)^(Nat.dist i.1 j/6888))*
       (∑ k∈Y,(1/2:ℝ)^(Nat.dist i.2 k/6888)) := by
      simp [Finset.sum_product,maskBlockWeightDot,pow_add,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_comm
    _≤_ := by
      rw [pow_two]
      exact mul_le_mul (natDistanceBlock_sum_dot i.1 X)
        (natDistanceBlock_sum_dot i.2 Y) (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)

/-- The finite Cotlar--Stein bound for every injected dyadic array
after both pair orientation estimates have been established. -/
theorem maskCotlar_from_pair42_dot {R : Type*} [NormedRing R] [NormOneClass R] [StarRing R] [CStarRing R]
    {I : Type*} [Fintype I] (ι : I→ℕ×ℕ) (hi : Function.Injective ι)
    (T : I→R) (C : ℝ) (hC : 1≤C)
    (hST : ∀ i j,‖star (T i)*T j‖^42≤C*maskDyadicLambdaDot (ι i) (ι j))
    (hTS : ∀ i j,‖T i*star (T j)‖^42≤C*maskDyadicLambdaDot (ι i) (ι j)) :
    ‖∑ i,T i‖≤C*(4*6888:ℝ)^2 := by
  classical
  let a:=fun i j=>C*maskBlockWeightDot (ι i) (ι j)
  apply finite_cotlar_stein T a _ (by positivity)
    (fun i j=>mul_nonneg (by linarith) (maskBlockWeight_nonneg_dot (ι i) (ι j)))
  · intro i
    change (∑ j : I,C*maskBlockWeightDot (ι i) (ι j))≤_
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [←Finset.sum_image (fun _ _ _ _ hij=>hi hij)]
    exact maskBlockWeight_sum_dot (ι i) (Finset.univ.image ι)
  · intro i j
    exact maskPow42_to_cotlar_weight_dot (norm_nonneg _) hC _ _ (hST i j)
  · intro i j
    exact maskPow42_to_cotlar_weight_dot (norm_nonneg _) hC _ _ (hTS i j)

#print axioms selfAdjoint_norm_pow21_dot
#print axioms pair_positive_power_norm_dot
#print axioms operator_norm_of_all_inner_bound_dot
#print axioms maskBlock_exponent_dot
#print axioms maskPow42_to_cotlar_weight_dot
#print axioms natDistanceBin_card_dot
#print axioms maskBlockWeight_sum_dot
#print axioms maskCotlar_from_pair42_dot
end WignerPaperISteinStreet
