module
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Antichain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators

/-- Ordinary finite multi-indices and vector coefficient positions. -/
abbrev PaperMultiExponentDot (n : ℕ) := Fin n → ℕ
abbrev PaperMultiTermDot (n m : ℕ) := PaperMultiExponentDot n × Fin m

def paperMultiTotalDegreeDot {n : ℕ} (a : PaperMultiExponentDot n) : ℕ :=
  ∑ i, a i

/-- Colexicographic comparison of exponents (the last unequal coordinate decides). -/
def paperMultiColexLtDot {n : ℕ} (a b : PaperMultiExponentDot n) : Prop :=
  ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, i < j → a j = b j

def paperMultiSecondaryLtDot {n m : ℕ} (a b : PaperMultiTermDot n m) : Prop :=
  paperMultiColexLtDot a.1 b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- Total degree first, then colexicographic exponent, then vector component. -/
def paperMultiInitialLtDot {n m : ℕ} (a b : PaperMultiTermDot n m) : Prop :=
  paperMultiTotalDegreeDot a.1 < paperMultiTotalDegreeDot b.1 ∨
    paperMultiTotalDegreeDot a.1 = paperMultiTotalDegreeDot b.1 ∧
      paperMultiSecondaryLtDot a b

def paperMultiShiftTermDot {n m : ℕ} (u : PaperMultiExponentDot n)
    (a : PaperMultiTermDot n m) : PaperMultiTermDot n m :=
  (a.1 + u, a.2)

/-- The divisibility cone preserves the vector component. -/
def paperMultiTermDividesDot {n m : ℕ} (a b : PaperMultiTermDot n m) : Prop :=
  a.2 = b.2 ∧ a.1 ≤ b.1

theorem paperMultiColex_trichotomy_dot {n : ℕ} (a b : PaperMultiExponentDot n) :
    paperMultiColexLtDot a b ∨ a = b ∨ paperMultiColexLtDot b a := by
  classical
  by_cases he : a = b
  · exact Or.inr (Or.inl he)
  let D : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ b i)
  have hD : D.Nonempty := by
    by_contra hn
    apply he
    funext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := D.max' hD
  have hi : i ∈ D := Finset.max'_mem D hD
  have hn : a i ≠ b i := (Finset.mem_filter.mp hi).2
  have hsame : ∀ j : Fin n, i < j → a j = b j := by
    intro j hj
    by_contra hne
    have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact (not_le_of_gt hj) (Finset.le_max' D j hjD)
  rcases lt_or_gt_of_ne hn with hab | hba
  · exact Or.inl ⟨i, hab, hsame⟩
  · exact Or.inr (Or.inr ⟨i, hba, fun j hj => (hsame j hj).symm⟩)

theorem paperMultiInitial_trichotomy_dot {n m : ℕ} (a b : PaperMultiTermDot n m) :
    paperMultiInitialLtDot a b ∨ a = b ∨ paperMultiInitialLtDot b a := by
  rcases lt_trichotomy (paperMultiTotalDegreeDot a.1)
      (paperMultiTotalDegreeDot b.1) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases paperMultiColex_trichotomy_dot a.1 b.1 with hs | he | hs
    · exact Or.inl (Or.inr ⟨h, Or.inl hs⟩)
    · rcases lt_trichotomy a.2 b.2 with ht | ht | ht
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨he, ht⟩⟩)
      · exact Or.inr (Or.inl (Prod.ext he ht))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨he.symm, ht⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl hs⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem paperMultiDegree_add_dot {n : ℕ} (a b : PaperMultiExponentDot n) :
    paperMultiTotalDegreeDot (a + b) =
      paperMultiTotalDegreeDot a + paperMultiTotalDegreeDot b := by
  simp only [paperMultiTotalDegreeDot, Pi.add_apply, Finset.sum_add_distrib]

theorem paperMultiCoord_le_degree_dot {n : ℕ}
    (a : PaperMultiExponentDot n) (i : Fin n) :
    a i ≤ paperMultiTotalDegreeDot a := by
  unfold paperMultiTotalDegreeDot
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem paperMultiInitial_shift_dot {n m : ℕ} (u : PaperMultiExponentDot n)
    {a b : PaperMultiTermDot n m} (h : paperMultiInitialLtDot a b) :
    paperMultiInitialLtDot (paperMultiShiftTermDot u a) (paperMultiShiftTermDot u b) := by
  unfold paperMultiInitialLtDot paperMultiShiftTermDot at *
  simp only [paperMultiDegree_add_dot]
  rcases h with h | ⟨hd, h⟩
  · exact Or.inl (Nat.add_lt_add_right h _)
  refine Or.inr ⟨congrArg (fun d => d + paperMultiTotalDegreeDot u) hd, ?_⟩
  rcases h with ⟨i, hi, he⟩ | ⟨he, hi⟩
  · exact Or.inl ⟨i, Nat.add_lt_add_right hi _, fun j hj =>
      congrArg (fun z => z + u j) (he j hj)⟩
  · exact Or.inr ⟨congrArg (fun a => a + u) he, hi⟩

/-- Monomial shifts are precisely the same-component coordinatewise cones. -/
theorem paperMultiDivides_iff_shift_dot {n m : ℕ} (a b : PaperMultiTermDot n m) :
    paperMultiTermDividesDot a b ↔ ∃ u : PaperMultiExponentDot n,
      paperMultiShiftTermDot u a = b := by
  constructor
  · rintro ⟨hj, hle⟩
    refine ⟨b.1 - a.1, Prod.ext ?_ hj⟩
    funext i
    exact Nat.add_sub_of_le (hle i)
  · rintro ⟨u, rfl⟩
    exact ⟨rfl, fun i => Nat.le_add_right _ _⟩

theorem paperMultiShift_injective_dot {n m : ℕ} (a : PaperMultiTermDot n m) :
    Function.Injective (fun u : PaperMultiExponentDot n => paperMultiShiftTermDot u a) := by
  intro u v h
  funext i
  have hi := congrArg (fun p : PaperMultiTermDot n m => p.1 i) h
  exact Nat.add_left_cancel hi

/-- A finite radix weight, with the last coordinate most significant. -/
def paperMultiRadixDot {n : ℕ} (B : ℕ) (a : PaperMultiExponentDot n) : ℕ :=
  ∑ i : Fin n, a i * B ^ (i : ℕ)

theorem paperMultiRadix_bound_dot {n B : ℕ} (a : PaperMultiExponentDot n)
    (ha : ∀ i, a i < B) :
    paperMultiRadixDot B a < B ^ n := by
  let b : Fin n → Fin B := fun i => ⟨a i, ha i⟩
  have h := (finFunctionFinEquiv b).isLt
  rw [finFunctionFinEquiv_apply] at h
  exact h

theorem paperMultiRadix_colex_lt_dot (B : ℕ) :
    ∀ {n : ℕ} (a b : PaperMultiExponentDot n),
      (∀ i, a i < B) → (∀ i, b i < B) →
      paperMultiColexLtDot a b → paperMultiRadixDot B a < paperMultiRadixDot B b := by
  intro n
  induction n with
  | zero =>
      intro a b ha hb h
      obtain ⟨i, _, _⟩ := h
      exact Fin.elim0 i
  | succ n ih =>
      intro a b ha hb h
      obtain ⟨i, hlt, heq⟩ := h
      let a' : PaperMultiExponentDot n := fun j => a j.castSucc
      let b' : PaperMultiExponentDot n := fun j => b j.castSucc
      have has : paperMultiRadixDot B a =
          paperMultiRadixDot B a' + a (Fin.last n) * B ^ n := by
        simp only [paperMultiRadixDot, Fin.sum_univ_castSucc,
          Fin.val_castSucc, Fin.val_last]
        rfl
      have hbs : paperMultiRadixDot B b =
          paperMultiRadixDot B b' + b (Fin.last n) * B ^ n := by
        simp only [paperMultiRadixDot, Fin.sum_univ_castSucc,
          Fin.val_castSucc, Fin.val_last]
        rfl
      have hpa : paperMultiRadixDot B a' < B ^ n :=
        paperMultiRadix_bound_dot a' (fun j => ha j.castSucc)
      rw [has, hbs]
      revert hlt heq
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hlt _
        calc
          paperMultiRadixDot B a' + a (Fin.last n) * B ^ n <
              B ^ n + a (Fin.last n) * B ^ n := Nat.add_lt_add_right hpa _
          _ = (a (Fin.last n) + 1) * B ^ n := by rw [Nat.add_mul, Nat.one_mul, add_comm]
          _ ≤ b (Fin.last n) * B ^ n := Nat.mul_le_mul_right _ hlt
          _ ≤ paperMultiRadixDot B b' + b (Fin.last n) * B ^ n := Nat.le_add_left _ _
      · intro hj hsame
        have hlast : a (Fin.last n) = b (Fin.last n) :=
          hsame _ (Fin.castSucc_lt_last j)
        have hsmall : paperMultiColexLtDot a' b' := by
          refine ⟨j, hj, fun k hk => ?_⟩
          exact hsame k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hk)
        have hlt' := ih a' b' (fun k => ha k.castSucc) (fun k => hb k.castSucc) hsmall
        rw [hlast]
        exact Nat.add_lt_add_right hlt' _

/-- Encoding the component after the finite radix exponent. -/
def paperMultiSecondaryWeightDot {n m : ℕ} (B : ℕ)
    (a : PaperMultiTermDot n m) : ℕ :=
  (m + 1) * paperMultiRadixDot B a.1 + (a.2 : ℕ)

theorem paperMultiSecondaryWeight_lt_dot {n m B : ℕ}
    {a b : PaperMultiTermDot n m}
    (ha : ∀ i, a.1 i < B) (hb : ∀ i, b.1 i < B)
    (h : paperMultiSecondaryLtDot a b) :
    paperMultiSecondaryWeightDot B a < paperMultiSecondaryWeightDot B b := by
  unfold paperMultiSecondaryWeightDot
  rcases h with h | ⟨he, hi⟩
  · have hw := paperMultiRadix_colex_lt_dot B a.1 b.1 ha hb h
    have hi : (a.2 : ℕ) < m + 1 := Nat.lt_succ_of_lt a.2.isLt
    calc
      (m + 1) * paperMultiRadixDot B a.1 + (a.2 : ℕ) <
          (m + 1) * paperMultiRadixDot B a.1 + (m + 1) := Nat.add_lt_add_left hi _
      _ = (m + 1) * (paperMultiRadixDot B a.1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (m + 1) * paperMultiRadixDot B b.1 := Nat.mul_le_mul_left _ hw
      _ ≤ (m + 1) * paperMultiRadixDot B b.1 + (b.2 : ℕ) := Nat.le_add_right _ _
  · rw [he]
    exact Nat.add_lt_add_left hi _

/-- A leading position of a nonzero vector coefficient array. The array is not
assumed to have finite support; the least total degree exists in `ℕ`. -/
def paperMultiLeadingDot {n m : ℕ} (f : PaperMultiTermDot n m → ℝ)
    (l : PaperMultiTermDot n m) : Prop :=
  f l ≠ 0 ∧ ∀ k, f k ≠ 0 → k ≠ l → paperMultiInitialLtDot l k

theorem paperMultiLeading_exists_dot {n m : ℕ} (f : PaperMultiTermDot n m → ℝ)
    (hf : ∃ k, f k ≠ 0) :
    ∃ l, paperMultiLeadingDot f l := by
  classical
  have hex : ∃ d : ℕ, ∃ k : PaperMultiTermDot n m,
      f k ≠ 0 ∧ paperMultiTotalDegreeDot k.1 = d := by
    obtain ⟨k, hk⟩ := hf
    exact ⟨_, k, hk, rfl⟩
  let D := Nat.find hex
  obtain ⟨k₀, hk₀, hd₀⟩ := Nat.find_spec hex
  let B := D + 2
  have hp : ∃ v : ℕ, ∃ k : PaperMultiTermDot n m,
      f k ≠ 0 ∧ paperMultiTotalDegreeDot k.1 = D ∧
        paperMultiSecondaryWeightDot B k = v :=
    ⟨_, k₀, hk₀, hd₀, rfl⟩
  obtain ⟨l, hl, hdl, hvl⟩ := Nat.find_spec hp
  refine ⟨l, hl, fun k hk hne => ?_⟩
  have hmin : D ≤ paperMultiTotalDegreeDot k.1 :=
    Nat.find_min' hex ⟨k, hk, rfl⟩
  rcases lt_or_eq_of_le hmin with hd | hd
  · exact Or.inl (by simpa only [hdl] using hd)
  have hdk : paperMultiTotalDegreeDot k.1 = D := hd.symm
  have hmin' : Nat.find hp ≤ paperMultiSecondaryWeightDot B k :=
    Nat.find_min' hp ⟨k, hk, hdk, rfl⟩
  rcases paperMultiInitial_trichotomy_dot l k with ht | he | ht
  · exact ht
  · exact (hne he.symm).elim
  rcases ht with hdlt | ⟨_, hs⟩
  · exact ((not_lt_of_ge (le_of_eq (hdl.trans hdk.symm))) hdlt).elim
  have hkB : ∀ i, k.1 i < B := by
    intro i
    have hi := paperMultiCoord_le_degree_dot k.1 i
    rw [hdk] at hi
    dsimp [B]
    omega
  have hlB : ∀ i, l.1 i < B := by
    intro i
    have hi := paperMultiCoord_le_degree_dot l.1 i
    rw [hdl] at hi
    dsimp [B]
    omega
  have hbad := paperMultiSecondaryWeight_lt_dot hkB hlB hs
  rw [hvl] at hbad
  exact (not_lt_of_ge hmin' hbad).elim

/-- Dickson finite cone cover of an arbitrary collection of vector positions,
with no noetherianity assumption on a coefficient ring. -/
theorem paperMultiDiagram_finite_cone_cover_dot {n m : ℕ}
    (S : Set (PaperMultiTermDot n m)) :
    ∃ F : Finset (PaperMultiTermDot n m),
      (∀ p ∈ F, p ∈ S) ∧
      ∀ q ∈ S, ∃ p ∈ F, paperMultiTermDividesDot p q := by
  classical
  let A (j : Fin m) : Set (PaperMultiExponentDot n) :=
    {a | (a, j) ∈ S ∧ ∀ b, (b, j) ∈ S → b ≤ a → b = a}
  have hfin (j : Fin m) : (A j).Finite := by
    have hanti : IsAntichain (· ≤ ·) (A j) := by
      intro a ha b hb hne hle
      exact hne (hb.2 a ha.1 hle)
    exact hanti.finite_of_wellQuasiOrdered wellQuasiOrdered_le
  have hcover : ∀ (j : Fin m) (a : PaperMultiExponentDot n), (a, j) ∈ S →
      ∃ b ∈ A j, b ≤ a := by
    intro j a ha
    let T : Set (PaperMultiExponentDot n) := {b | (b, j) ∈ S ∧ b ≤ a}
    have hT : T.Nonempty := ⟨a, ha, le_rfl⟩
    have hWF : WellFounded ((· < ·) : PaperMultiExponentDot n → PaperMultiExponentDot n → Prop) := wellFounded_lt
    obtain ⟨b, hb, hmin⟩ := hWF.has_min T hT
    refine ⟨b, ⟨hb.1, fun c hc hcb => ?_⟩, hb.2⟩
    by_contra hne
    exact hmin c ⟨hc, le_trans hcb hb.2⟩ (lt_of_le_of_ne hcb hne)
  let F : Finset (PaperMultiTermDot n m) := Finset.univ.biUnion fun j =>
    (hfin j).toFinset.image (fun b => (b, j))
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact ((hfin j).mem_toFinset.mp hb).1
  · intro q hq
    obtain ⟨b, hb, hle⟩ := hcover q.2 q.1 hq
    refine ⟨(b, q.2), Finset.mem_biUnion.mpr ⟨q.2, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨b, (hfin q.2).mem_toFinset.mpr hb, rfl⟩⟩, rfl, hle⟩

/-- Choose actual original coefficient arrays for all finitely many leading cones. -/
theorem paperMultiDiagram_finite_original_leads_dot {n m : ℕ}
    (M : Set (PaperMultiTermDot n m → ℝ)) :
    ∃ (F : Finset (PaperMultiTermDot n m))
      (g : F → (PaperMultiTermDot n m → ℝ)),
      (∀ p : F, g p ∈ M ∧ paperMultiLeadingDot (g p) p.1) ∧
      ∀ f ∈ M, ∀ l, paperMultiLeadingDot f l →
        ∃ p ∈ F, paperMultiTermDividesDot p l := by
  classical
  let S : Set (PaperMultiTermDot n m) :=
    {l | ∃ f ∈ M, paperMultiLeadingDot f l}
  obtain ⟨F, hF, hcover⟩ := paperMultiDiagram_finite_cone_cover_dot S
  let g : F → (PaperMultiTermDot n m → ℝ) :=
    fun p => Classical.choose (hF p.1 p.2)
  refine ⟨F, g, ?_, ?_⟩
  · intro p
    exact Classical.choose_spec (hF p.1 p.2)
  · intro f hf l hl
    exact hcover l ⟨f, hf, hl⟩

#print axioms paperMultiColex_trichotomy_dot
#print axioms paperMultiInitial_trichotomy_dot
#print axioms paperMultiInitial_shift_dot
#print axioms paperMultiDivides_iff_shift_dot
#print axioms paperMultiShift_injective_dot
#print axioms paperMultiRadix_bound_dot
#print axioms paperMultiRadix_colex_lt_dot
#print axioms paperMultiSecondaryWeight_lt_dot
#print axioms paperMultiLeading_exists_dot
#print axioms paperMultiDiagram_finite_cone_cover_dot
#print axioms paperMultiDiagram_finite_original_leads_dot

end Wigner.SupplementPV.AnalyticGerms
