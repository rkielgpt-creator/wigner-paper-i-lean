module
public import FixedCountBand
public import FixedDyadicCost

@[expose] public section

/-! Finite signed dyadic addresses for truncated bands. A dummy coordinate
gets address (positive, 0), including at its right endpoint. -/
noncomputable section
namespace Flandrin.FixedCount.Difference.Dyadic
open Set MeasureTheory Oscillator

def level (r : ℝ) : ℤ := ⌊Real.log r / Real.log 2⌋

theorem level_mono {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) : level r ≤ level s :=
  Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hr hrs)
    (Real.log_nonneg (by norm_num)))

theorem level_eq {r : ℝ} (hr : 0 < r) (k : ℤ) :
    level r = k ↔ (2:ℝ)^k ≤ r ∧ r < 2 * (2:ℝ)^k := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [level,Int.floor_eq_iff,le_div_iff₀ h₂,div_lt_iff₀ h₂,
    ← Real.log_le_log_iff (by positivity) hr,
    ← Real.log_lt_log_iff hr (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_zpow]
  rw [add_mul,one_mul,add_comm (Real.log 2)]

theorem level_one : level 1 = 0 := (level_eq one_pos 0).mpr (by norm_num)

abbrev Code (ι : Type*) := (ι → Bool) × (ι → ℤ)
variable {ι : Type*} [DecidableEq ι]

def key (Z : Finset ι) (y : ι → ℝ) : Code ι :=
  (fun i => decide (0 < y i), fun i => if i ∈ Z then 0 else level |y i|)

def radius (c : Code ι) (i : ι) : ℝ := (2:ℝ)^c.2 i

omit [DecidableEq ι] in
theorem radius_pos (c : Code ι) (i : ι) : 0 < radius c i := by unfold radius; positivity

variable (ε U : ι → ℝ) (A Z : Finset ι)

def codes : Set (Code ι) := key Z '' band ε U A Z

theorem mem_axis {y : ι → ℝ} (hy : y ∈ band ε U A Z) (i : ι) :
    y i ∈ bandAxis ε U A Z i := hy i (mem_univ i)

theorem coord_bounds (hε : ∀ i, 0 < ε i) {y : ι → ℝ} (hy : y ∈ band ε U A Z)
    {i : ι} (hz : i ∉ Z) : 0 < |y i| ∧ ε i ≤ |y i| ∧ |y i| ≤ U i := by
  have hi := mem_axis ε U A Z hy i
  rw [bandAxis,ite_eq_right hz] at hi
  split at hi
  · exact ⟨(hε _).trans_le hi.1,hi.1,hi.2.trans (min_le_right _ _)⟩
  · have hl := (le_max_left _ _).trans hi.1
    exact ⟨(hε _).trans_le hl,hl,hi.2⟩

theorem dummy {c : Code ι} (hc : c ∈ codes ε U A Z) {i : ι} (hi : i ∈ Z) :
    c.1 i = true ∧ c.2 i = 0 := by
  obtain ⟨y,hy,rfl⟩ := hc
  have hh := mem_axis ε U A Z hy i
  rw [bandAxis,ite_eq_left hi] at hh
  simp [key,hi,lt_of_lt_of_le zero_lt_one hh.1]

theorem codes_finite [Fintype ι] (hε : ∀ i, 0 < ε i) : (codes ε U A Z).Finite := by
  let l := fun i => min 0 (level (ε i))
  let r := fun i => max 0 (level (U i))
  have hfin : (Icc l r).Finite := by
    apply (Set.Finite.pi' (t:=fun i => Icc (l i) (r i)) (fun i => finite_Icc _ _)).subset
    exact fun _ h i => ⟨h.1 i,h.2 i⟩
  refine ((finite_univ (α:=ι → Bool)).prod hfin).subset ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨mem_univ _,?_,?_⟩
  · intro i
    by_cases hz : i ∈ Z
    · simp [l,key,hz]
    · have hh := coord_bounds ε U A Z hε hy hz
      simpa only [l,key,ite_eq_right hz] using
        (min_le_right (0:ℤ) _).trans (level_mono (hε i) hh.2.1)
  · intro i
    by_cases hz : i ∈ Z
    · simp [r,key,hz]
    · have hh := coord_bounds ε U A Z hε hy hz
      simpa only [r,key,ite_eq_right hz] using
        (level_mono hh.1 hh.2.2).trans (le_max_right (0:ℤ) _)

theorem low_active {c : Code ι} (hc : c ∈ codes ε U A Z)
    {i : ι} (hi : c.2 i < 0) : i ∈ A := by
  by_contra ha
  have hz : i ∉ Z := fun h => hi.ne (dummy ε U A Z hc h).2
  obtain ⟨y,hy,rfl⟩ := hc
  have hm := mem_axis ε U A Z hy i
  rw [bandAxis,ite_eq_right hz,ite_eq_right ha] at hm
  have h : 1 ≤ |y i| := (le_max_right _ _).trans hm.1
  have hn := level_mono zero_lt_one h
  rw [level_one] at hn
  simp only [key,ite_eq_right hz] at hi
  exact hi.not_ge hn

theorem high_active (hε : ∀ i, 0 < ε i) {c : Code ι} (hc : c ∈ codes ε U A Z)
    {i : ι} (hi : 0 < c.2 i) : i ∉ A ∪ Z ∧ 1 < U i := by
  have hz : i ∉ Z := fun h => hi.ne' (dummy ε U A Z hc h).2
  obtain ⟨y,hy,rfl⟩ := hc
  have hm := mem_axis ε U A Z hy i
  have hb := coord_bounds ε U A Z hε hy hz
  have h : 1 < |y i| := by
    by_contra! hn
    have hh := level_mono hb.1 hn
    rw [level_one] at hh
    simp only [key,ite_eq_right hz] at hi
    exact hi.not_ge hh
  refine ⟨?_,h.trans_le hb.2.2⟩
  intro ha
  have : i ∈ A := (Finset.mem_union.mp ha).resolve_right hz
  rw [bandAxis,ite_eq_right hz,ite_eq_left this] at hm
  exact h.not_ge (hm.2.trans (min_le_left _ _))

#print axioms codes_finite
#print axioms high_active
end Flandrin.FixedCount.Difference.Dyadic
