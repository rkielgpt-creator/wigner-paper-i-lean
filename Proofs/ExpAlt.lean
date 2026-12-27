module
public import Alt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace Flandrin
open Matrix Set Filter
open scoped Topology
noncomputable section
private theorem alt_anti {n : ℕ} (m : Fin n → ℕ) (hm : Function.Injective m)
    (x y : Fin n → ℝ) (hx : StrictAnti x) (hy : StrictAnti y)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    0 < (alt m x).det * (alt m y).det := by
  classical
  let z (t : ℝ) (i : Fin n) := (1-t)*x i+t*y i
  let D (t : ℝ) := (alt m (z t)).det
  have hd : Continuous D := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => by dsimp [alt,z]; fun_prop
  have h0 : D 0 = (alt m x).det := by simp [D,z]
  have h1 : D 1 = (alt m y).det := by simp [D,z]
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D t ≠ 0 := by
    apply alt_ne_zero _ hm _ 
    · apply StrictAnti.injective
      intro i j hij
      dsimp [z]
      have h := hx hij
      have g := hy hij
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · simp [←ht0,h]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.le),
          mul_pos ht0 (sub_pos.mpr g)]
    · intro i
      dsimp [z]
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · simpa [←ht0] using px i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (px i).le)
          (mul_pos ht0 (py i))
  rw [← h0, ← h1]
  have hne0 := hn 0 (by simp)
  have hne1 := hn 1 (by simp)
  by_contra! h
  rcases lt_or_gt_of_ne hne0 with hl | hl
  · have hh : 0 < D 1 := by by_contra! hn1; exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg hl (lt_of_le_of_ne hn1 hne1))
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hd.continuousOn ⟨hl.le,hh.le⟩
    exact hn t ht he
  · have hh : D 1 < 0 := by by_contra! hn1; exact (not_lt_of_ge h) (mul_pos hl (lt_of_le_of_ne hn1 hne1.symm))
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hd.continuousOn ⟨hh.le,hl.le⟩
    exact hn t ht he


def eAlt {n : ℕ} (a x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-(a i * x j))

/-- The ordered exponential alternant has one weak sign on the entire ordered chamber.
Its rates need not be ordered or distinct; the weak result suffices once the chamber
normalization is computed and shown nonzero. -/
theorem real_exp_chamber {n : ℕ} (a x y : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : StrictMono x) (hy : StrictMono y) :
    0 ≤ (eAlt a x).det * (eAlt a y).det := by
  let k (r : ℝ) (i : Fin n) := ⌊a i * r⌋₊
  let b (r : ℝ) (i : Fin n) := (k r i : ℝ)/r
  have tendB (i : Fin n) : Tendsto (fun r => b r i) atTop (𝓝 (a i)) :=
    tendsto_nat_floor_mul_div_atTop (ha i)
  have limD (w : Fin n → ℝ) :
      Tendsto (fun r => (eAlt (b r) w).det) atTop (𝓝 (eAlt a w).det) := by
    apply (continuous_id.matrix_det.continuousAt).tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact Real.continuous_exp.continuousAt.tendsto.comp (((tendB i).mul_const (w j)).neg)
  apply ge_of_tendsto ((limD x).mul (limD y))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let z (w : Fin n → ℝ) (j : Fin n) := Real.exp (-w j/r)
  have eqm (w : Fin n → ℝ) : eAlt (b r) w = alt (k r) (z w) := by
    ext i j
    dsimp [eAlt,alt,z,b]
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [eqm x,eqm y]
  by_cases hki : Function.Injective (k r)
  · apply le_of_lt
    apply alt_anti _ hki
    · intro i j hij
      apply Real.exp_lt_exp.mpr
      exact div_lt_div_of_pos_right (neg_lt_neg (hx hij)) hr
    · intro i j hij
      apply Real.exp_lt_exp.mpr
      exact div_lt_div_of_pos_right (neg_lt_neg (hy hij)) hr
    · exact fun _ => Real.exp_pos _
    · exact fun _ => Real.exp_pos _
  · unfold Function.Injective at hki
    push_neg at hki
    obtain ⟨i,j,hij,hne⟩ := hki
    have hrw : alt (k r) (z x) i = alt (k r) (z x) j := by
      funext h; dsimp [alt]; rw [hij]
    rw [Matrix.det_zero_of_row_eq hne hrw,zero_mul]
#print axioms real_exp_chamber
end
end Flandrin
