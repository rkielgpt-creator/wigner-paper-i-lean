module
public import WignerSupplementPartialShiftDot

@[expose] public section

/-! Literal ordered creation/annihilation products on multi-index
Hermite coefficients, in the Hf graph coordinates of (5.2).
The square-root coefficients and zero-boundary cases are exact.
The bound is on arbitrary ℓ² graph-coordinate vectors, hence all
finite superpositions as well as the completed graph domain.
The equality to physical quadratic Weyl differential on the Schwartz
core is a remaining separate proof, not an assumed theorem here. -/

open scoped BigOperators

namespace Wigner.SupplementPV

noncomputable section

abbrev OccupationDot (d : ℕ) := Fin d → ℕ

def ladderPredDot {d : ℕ} (create : Bool) (i : Fin d) (k : OccupationDot d) :
    OccupationDot d :=
  Function.update k i (if create then k i-1 else k i+1)

def ladderValidDot {d : ℕ} (create : Bool) (i : Fin d) (k : OccupationDot d) : Prop :=
  if create then 0 < k i else True

def ladderCoeffNatDot {d : ℕ} (create : Bool) (i : Fin d) (k : OccupationDot d) : ℕ :=
  if create then k i else k i+1

def ladderCoeffDot {d : ℕ} (create : Bool) (i : Fin d) (k : OccupationDot d) : ℝ :=
  Real.sqrt (ladderCoeffNatDot create i k)

theorem ladderPred_valid_injective_dot {d : ℕ} (create : Bool) (i : Fin d)
    {k m : OccupationDot d} (hk : ladderValidDot create i k)
    (hm : ladderValidDot create i m) (h : ladderPredDot create i k=ladderPredDot create i m) :
    k=m := by
  funext j
  have he := congrFun h j
  by_cases hj : j=i
  · subst j
    cases create
    · simp [ladderPredDot] at he
      omega
    · simp [ladderPredDot] at he
      simp [ladderValidDot] at hk hm
      omega
  · simpa [ladderPredDot,Function.update_of_ne hj] using he

theorem ladderPred_reverse_component_bound_dot {d : ℕ}
    (create : Bool) (i : Fin d) (k : OccupationDot d) (j : Fin d) :
    k j ≤ ladderPredDot create i k j + 1 := by
  by_cases hj : j=i
  · subst j
    cases create <;> simp [ladderPredDot] <;> omega
  · rw [ladderPredDot,Function.update_of_ne hj]
    omega

theorem ladderCoeffNat_pred_bound_dot {d : ℕ} (create : Bool)
    (i : Fin d) (k : OccupationDot d) :
    ladderCoeffNatDot create i k ≤ ladderPredDot create i k i + 1 := by
  cases create <;> simp [ladderCoeffNatDot,ladderPredDot]
  omega

def twoLadderValidDot {d : ℕ} (a b : Bool) (i j : Fin d) (k : OccupationDot d) : Prop :=
  ladderValidDot a i k ∧ ladderValidDot b j (ladderPredDot a i k)

def twoLadderSourceDot {d : ℕ} (a b : Bool) (i j : Fin d) (k : OccupationDot d) :
    OccupationDot d :=
  ladderPredDot b j (ladderPredDot a i k)

theorem twoLadderSource_injective_dot {d : ℕ} (a b : Bool) (i j : Fin d) :
    Function.Injective (fun k : {k:OccupationDot d // twoLadderValidDot a b i j k} =>
      twoLadderSourceDot a b i j k) := by
  intro k l h
  have hk := k.property
  have hl := l.property
  change ladderPredDot b j (ladderPredDot a i k.val) =
    ladderPredDot b j (ladderPredDot a i l.val) at h
  apply Subtype.ext
  exact ladderPred_valid_injective_dot a i hk.1 hl.1
    (ladderPred_valid_injective_dot b j hk.2 hl.2 h)

/-- Bound the literal two ladder coefficients using the energy of the
original source occupation, keeping both possible orderings and all
boundary cases. -/
theorem twoLadderCoeff_product_bound_dot {d : ℕ} (a b : Bool) (i j : Fin d)
    (k : OccupationDot d) :
    ladderCoeffDot a i k * ladderCoeffDot b j (ladderPredDot a i k) ≤
      ((∑ l, twoLadderSourceDot a b i j k l)+2:ℕ) := by
  let m := ladderPredDot a i k
  let n := twoLadderSourceDot a b i j k
  let L : ℝ := ((∑ l, n l)+2:ℕ)
  have hn (l : Fin d) : n l ≤ ∑ q,n q :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have hmi : m i ≤ n i+1 := ladderPred_reverse_component_bound_dot b j m i
  have h₁ : ladderCoeffNatDot a i k ≤ (∑ l,n l)+2 := by
    have h := ladderCoeffNat_pred_bound_dot a i k
    change ladderCoeffNatDot a i k ≤ m i+1 at h
    have hi := hn i
    omega
  have h₂ : ladderCoeffNatDot b j m ≤ (∑ l,n l)+2 := by
    have h := ladderCoeffNat_pred_bound_dot b j m
    change ladderCoeffNatDot b j m ≤ n j+1 at h
    have hj := hn j
    omega
  have h₁' : ladderCoeffDot a i k ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by unfold L; exact_mod_cast h₁)
  have h₂' : ladderCoeffDot b j m ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by unfold L; exact_mod_cast h₂)
  change ladderCoeffDot a i k * ladderCoeffDot b j m ≤ L
  calc
    _ ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul h₁' h₂' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by unfold L; positivity)

/-- Exact coefficient of the composed ladders after division by
H=2|n|+d in graph coordinates. -/
def twoLadderGraphCoeffDot {d : ℕ} (a b : Bool) (i j : Fin d)
    (k : {k : OccupationDot d // twoLadderValidDot a b i j k}) : ℂ :=
  ((ladderCoeffDot a i k * ladderCoeffDot b j (ladderPredDot a i k) /
    oscillatorWeightDot d (twoLadderSourceDot a b i j k)) : ℝ)

theorem twoLadderGraphCoeff_bound_dot {d : ℕ} (hd : 0 < d)
    (a b : Bool) (i j : Fin d)
    (k : {k : OccupationDot d // twoLadderValidDot a b i j k}) :
    ‖twoLadderGraphCoeffDot a b i j k‖ ≤ 2 := by
  let n := twoLadderSourceDot a b i j k
  have hH := oscillatorWeight_ge_one_dot d hd n
  have hHp : 0 < oscillatorWeightDot d n := by linarith
  have h := twoLadderCoeff_product_bound_dot a b i j k
  have hb : ((∑ l,n l)+2:ℕ) ≤ 2*oscillatorWeightDot d n := by
    unfold oscillatorWeightDot
    push_cast
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hs : 0 ≤ (∑ l, (n l:ℝ)) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have hz : 0 ≤ ladderCoeffDot a i k * ladderCoeffDot b j (ladderPredDot a i k) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold twoLadderGraphCoeffDot
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hz hHp.le)]
  exact (div_le_iff₀ hHp).mpr (h.trans hb)

/-- Ordered product of two actual ladder shifts on the Hf coordinate
vectors. Its operator norm is at most 2, uniformly in the indices and
dimension d≥1. -/
def twoLadderGraphOpDot {d : ℕ} (hd : 0 < d) (a b : Bool) (i j : Fin d) :
    OscillatorCoeffSpaceDot (OccupationDot d) →L[ℂ]
      OscillatorCoeffSpaceDot (OccupationDot d) :=
  partialShiftOpDot {k | twoLadderValidDot a b i j k}
    (fun k => twoLadderSourceDot a b i j k) (twoLadderSource_injective_dot a b i j)
    (twoLadderGraphCoeffDot a b i j) 2 (by norm_num) (twoLadderGraphCoeff_bound_dot hd a b i j)

theorem twoLadderGraphOp_apply_dot {d : ℕ} (hd : 0 < d) (a b : Bool) (i j : Fin d)
    (v : OscillatorCoeffSpaceDot (OccupationDot d)) (k : OccupationDot d) :
    twoLadderGraphOpDot hd a b i j v k =
      partialShiftCoeffDot {k | twoLadderValidDot a b i j k}
        (fun k => twoLadderSourceDot a b i j k) (twoLadderGraphCoeffDot a b i j) v k := rfl

theorem twoLadderGraphOp_norm_dot {d : ℕ} (hd : 0 < d) (a b : Bool) (i j : Fin d) :
    ‖twoLadderGraphOpDot hd a b i j‖ ≤ 2 :=
  partialShiftOp_norm_dot _ _ _ _ _ _ _

/-- Actual finite quadratic combination of normalized ladder pairs.
This is the analytic ladder bound B_G H⁻¹ ≤ const · ‖G‖ after the
literal physical coefficient expansion has been proved. Here we retain
the exact sum of absolute coefficient sizes, including all cross terms. -/
theorem quadraticLadderGraphOp_norm_dot {d : ℕ} (hd : 0 < d)
    {α : Type*} (s : Finset α) (c : α→ℂ)
    (a b : α→Bool) (i j : α→Fin d) :
    ‖∑ x ∈ s, c x • twoLadderGraphOpDot hd (a x) (b x) (i x) (j x)‖ ≤
      2*∑ x ∈ s, ‖c x‖ := by
  calc
    _ ≤ ∑ x ∈ s, ‖c x • twoLadderGraphOpDot hd (a x) (b x) (i x) (j x)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, ‖c x‖*2 := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (twoLadderGraphOp_norm_dot hd _ _ _ _) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

#print axioms ladderPred_valid_injective_dot
#print axioms ladderPred_reverse_component_bound_dot
#print axioms ladderCoeffNat_pred_bound_dot
#print axioms twoLadderSource_injective_dot
#print axioms twoLadderCoeff_product_bound_dot
#print axioms twoLadderGraphCoeff_bound_dot
#print axioms twoLadderGraphOp_apply_dot
#print axioms twoLadderGraphOp_norm_dot
#print axioms quadraticLadderGraphOp_norm_dot

end
end Wigner.SupplementPV

