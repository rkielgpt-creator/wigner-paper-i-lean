module
public import FixedCountAddresses
public import FixedCountBandMeasure

@[expose] public section

/-! Clipped signed rectangles. Uniqueness off their finitely many faces
allows ordinary closed rectangles in the scalar estimates. -/
noncomputable section
namespace Flandrin.FixedCount.Difference.Dyadic
open Set MeasureTheory Oscillator

variable {ι : Type*} [DecidableEq ι]
variable (ε U : ι → ℝ) (A Z : Finset ι)

def smallEnd (ε : ι → ℝ) (A : Finset ι) (i : ι) : ℝ :=
  if i ∈ A then ε i else max (ε i) 1

def largeEnd (U : ι → ℝ) (A : Finset ι) (i : ι) : ℝ :=
  if i ∈ A then min 1 (U i) else U i

def lower (c : Code ι) (i : ι) : ℝ :=
  if i ∈ Z then 1 else
  if c.1 i then max (smallEnd ε A i) (radius c i)
  else -(min (largeEnd U A i) (2*radius c i))

def upper (c : Code ι) (i : ι) : ℝ :=
  if i ∈ Z then 2 else
  if c.1 i then min (largeEnd U A i) (2*radius c i)
  else -(max (smallEnd ε A i) (radius c i))

def rect (c : Code ι) : Set (ι → ℝ) := Icc (lower ε U A Z c) (upper ε U A Z c)

theorem signed {c : Code ι} (hc : c ∈ codes ε U A Z) :
    SignedBox (radius c) (lower ε U A Z c) (upper ε U A Z c) := by
  intro i
  by_cases hz : i ∈ Z
  · simp [lower,upper,hz,radius,(dummy ε U A Z hc hz).2]
  · cases hs : c.1 i
    · right
      simp only [lower,upper,hz,hs,Bool.false_eq_true,ite_false,neg_le_neg_iff]
      exact ⟨min_le_right _ _,le_max_right _ _⟩
    · left
      simp only [lower,upper,hz,hs,ite_false,ite_true]
      exact ⟨le_max_right _ _,min_le_right _ _⟩

theorem axis_real {i : ι} (hz : i ∉ Z) :
    bandAxis ε U A Z i = symCut (smallEnd ε A i) (largeEnd U A i) := by
  by_cases ha : i ∈ A <;> simp [bandAxis,hz,smallEnd,largeEnd,ha]

theorem mem_rect_key (hε : ∀ i, 0 < ε i) {y : ι → ℝ} (hy : y ∈ band ε U A Z) :
    y ∈ rect ε U A Z (key Z y) := by
  have h (i : ι) : lower ε U A Z (key Z y) i ≤ y i ∧ y i ≤ upper ε U A Z (key Z y) i := by
    have hm := mem_axis ε U A Z hy i
    by_cases hz : i ∈ Z
    · rw [bandAxis,ite_eq_left hz] at hm
      simpa only [lower,upper,ite_eq_left hz,mem_Icc] using hm
    · rw [axis_real ε U A Z hz] at hm
      obtain ⟨h1,h2⟩ := hm
      have hp := (coord_bounds ε U A Z hε hy hz).1
      obtain ⟨h3,h4⟩ := (level_eq hp _).mp rfl
      by_cases hs : 0 < y i
      · rw [abs_of_pos hs] at h1 h2 h3 h4
        simpa only [lower,upper,ite_eq_right hz,radius,key,abs_of_pos hs,decide_eq_true hs,ite_true]
          using And.intro (max_le h1 h3) (le_min h2 h4.le)
      · have hn : y i < 0 := lt_of_le_of_ne (not_lt.mp hs) (abs_pos.mp hp)
        rw [abs_of_neg hn] at h1 h2 h3 h4
        simp only [lower,upper,ite_eq_right hz,radius,key,abs_of_neg hn,decide_eq_false hs,
          Bool.false_eq_true,ite_false,neg_le,le_neg]
        exact ⟨le_min h2 h4.le,max_le h1 h3⟩
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem rect_key {c : Code ι} (hc : c ∈ codes ε U A Z)
    {y : ι → ℝ} (hy : y ∈ rect ε U A Z c)
    (hn : ∀ i, |y i| ≠ 2 * radius c i) : y ∈ band ε U A Z ∧ key Z y = c := by
  have h (i : ι) : y i ∈ bandAxis ε U A Z i ∧
      (key Z y).1 i = c.1 i ∧ (key Z y).2 i = c.2 i := by
    have hl := hy.1 i
    have hu := hy.2 i
    by_cases hz : i ∈ Z
    · obtain ⟨hs,ht⟩ := dummy ε U A Z hc hz
      rw [lower,ite_eq_left hz] at hl
      rw [upper,ite_eq_left hz] at hu
      rw [bandAxis,ite_eq_left hz]
      exact ⟨⟨hl,hu⟩,by simp [key,hs,zero_lt_one.trans_le hl],by simp [key,hz,ht]⟩
    · rw [axis_real ε U A Z hz]
      have hs := signed_mem (radius_pos c) (signed ε U A Z hc) hy i
      have hp := (radius_pos c i).trans_le hs.1
      have hk := (level_eq hp (c.2 i)).mpr ⟨hs.1,lt_of_le_of_ne hs.2 (hn i)⟩
      cases hb : c.1 i
      · simp only [lower,upper,ite_eq_right hz,hb,Bool.false_eq_true,ite_false] at hl hu
        have hn' : y i < 0 := hu.trans_lt (neg_neg_of_pos
          ((radius_pos c i).trans_le (le_max_right _ _)))
        refine ⟨?_, by simp [key,hn'.not_gt],by simpa only [key,ite_eq_right hz] using hk⟩
        rw [le_neg] at hu
        rw [neg_le] at hl
        rw [symCut,mem_ofPred,abs_of_neg hn']
        exact ⟨(le_max_left _ _).trans hu,hl.trans (min_le_left _ _)⟩
      · simp only [lower,upper,ite_eq_right hz,hb,ite_true] at hl hu
        have hp' := (radius_pos c i).trans_le ((le_max_right _ _).trans hl)
        refine ⟨?_,by simp [key,hp'],by simpa only [key,ite_eq_right hz] using hk⟩
        rw [symCut,mem_ofPred,abs_of_pos hp']
        exact ⟨(le_max_left _ _).trans hl,hu.trans (min_le_left _ _)⟩
  exact ⟨fun i _ => (h i).1,Prod.ext (funext fun i => (h i).2.1) (funext fun i => (h i).2.2)⟩

variable [Fintype ι]

omit [DecidableEq ι] in
theorem avoids_faces (c : Code ι) :
    ∀ᵐ y : ι → ℝ, ∀ i, |y i| ≠ 2 * radius c i := by
  apply ae_all_iff.mpr
  intro i
  have h (t : ℝ) : ∀ᵐ y : ι → ℝ, y i ≠ t :=
    Measure.ae_eval_ne (α := fun _ : ι => ℝ) (fun _ => volume) i t
  filter_upwards [h (2*radius c i),h (-(2*radius c i))] with y hp hn
  rcases le_total 0 (y i) with hy|hy
  · rwa [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy]
    exact fun h => hn (by linarith)

theorem rect_integrable {c : Code ι} (hc : c ∈ codes ε U A Z)
    {f : (ι → ℝ) → ℂ} (hf : Continuous f) (θ : ι → ℝ) :
    IntegrableOn (residual f A Z θ) (rect ε U A Z c) volume := by
  refine (residual_continuousOn hf A Z θ ?_).integrableOn_compact isCompact_Icc
  intro y hy i
  exact abs_pos.mp ((radius_pos c i).trans_le
    (signed_mem (radius_pos c) (signed ε U A Z hc) hy i).1)

/-- A finite partition up to null faces. Every rectangle used has an
actual witness in the truncated band. -/
theorem band_integral (hε : ∀ i, 0 < ε i)
    {f : (ι → ℝ) → ℂ} (hf : Continuous f) (θ : ι → ℝ) :
    (∫ y in band ε U A Z, residual f A Z θ y) =
      ∑ c ∈ (codes_finite ε U A Z hε).toFinset, ∫ y in rect ε U A Z c, residual f A Z θ y := by
  classical
  let S := (codes_finite ε U A Z hε).toFinset
  let G := residual f A Z θ
  have hc (c) : c ∈ S ↔ c ∈ codes ε U A Z := Set.Finite.mem_toFinset _
  have hr (c) : MeasurableSet (rect ε U A Z c) := measurableSet_Icc
  have he (c) : (∫ y in rect ε U A Z c, G y) = ∫ y, (rect ε U A Z c).indicator G y :=
    (integral_indicator (hr c)).symm
  have hi (c) (h : c ∈ S) : Integrable ((rect ε U A Z c).indicator G) volume :=
    (rect_integrable ε U A Z ((hc c).mp h) hf θ).integrable_indicator (hr c)
  change (∫ y in band ε U A Z, G y) = ∑ c ∈ S, ∫ y in rect ε U A Z c, G y
  simp_rw [he]
  rw [← integral_finsetSum _ hi, ← integral_indicator (band_compact ε U A Z).measurableSet]
  apply integral_congr_ae
  have ha : ∀ᵐ y : ι → ℝ, ∀ c : ↥S, ∀ i, |y i| ≠ 2 * radius c.val i :=
    ae_all_iff.mpr fun c => avoids_faces c.val
  filter_upwards [ha] with y hy
  have hu (c) (h : c ∈ S) (hrc : y ∈ rect ε U A Z c) :=
    rect_key ε U A Z ((hc c).mp h) hrc (hy ⟨c,h⟩)
  by_cases h : y ∈ band ε U A Z
  · have hk : key Z y ∈ S := (hc _).mpr ⟨y,h,rfl⟩
    rw [Finset.sum_eq_single_of_mem _ hk]
    · rw [indicator_of_mem h,indicator_of_mem (mem_rect_key ε U A Z hε h)]
    · intro c hcs hne
      exact indicator_of_notMem (fun hm => hne (hu c hcs hm).2.symm) _
  · rw [indicator_of_notMem h]
    exact (Finset.sum_eq_zero (fun c hcs => indicator_of_notMem (fun hm => h (hu c hcs hm).1) _)).symm

#print axioms signed
#print axioms rect_key
#print axioms band_integral
end Flandrin.FixedCount.Difference.Dyadic

