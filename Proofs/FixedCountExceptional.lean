module
public import FixedCountDilations

@[expose] public section

/-! # Small third-derivative sets for the actual cubic and oscillator phase -/
noncomputable section
namespace Flandrin.FixedCount.Radial
open WignerPaperIFixedEuler Augmented MeasureTheory Set Filter

structure Samples (m : ℕ) (h u : ℝ) where
  J : ℕ
  N : ℕ
  δ : ℝ
  weight : (20010000:ℝ) * h ≤ J
  count : 8^m * (2:ℝ)^J * Real.exp h ≤ N
  pos : 0 < δ
  step : δ ≤ 1
  width : (N:ℝ)*δ ≤ 1
  scale : u * (4/δ)^J + jetBound J * ((N:ℝ)*δ) <
    Real.exp (-20010000*h^2*Real.log (2*h))

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem damping_mono (b : ρ → ι → ℝ) (y : ι → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    damping b y ≤ damping b (r • y) := by
  refine Finset.sum_le_sum fun i _ => Real.log_le_log (by positivity) ?_
  change 1+rowArg b y i ^ 2 ≤ 1+rowArg b (scaleRay y r) i ^ 2
  rw [rowArg_scaleRay,mul_pow]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr))

theorem third_continuous (T : ι → ι → ι → ℝ) (energy : ρ → ℝ)
    (b : ρ → ι → ℝ) (j : ι) : Continuous (phaseThird T energy b j) := by
  have hm : Continuous (node 1) := by
    unfold node
    exact Continuous.inv₀ (by fun_prop) (by intro; positivity)
  have hf : Continuous phi3 := by unfold phi3 H;fun_prop
  have he : phaseThird T energy b j = fun y =>
      T j j j/2 + ∑ i, (energy i*(b i j)^3)*phi3 (rowArg b y i) :=
    funext (phaseThird_formula T energy b j)
  rw [he]
  unfold rowArg
  fun_prop

def exceptional (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι)
    (R h u : ℝ) : Set (ι → ℝ) :=
  cube ι ∩ {y | damping b y ≤ 2*h ∧ |phaseThird T energy b j y / R^3| ≤ u}

theorem exceptional_measurable (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι)
    (R h u : ℝ) : MeasurableSet (exceptional T energy b j R h u) := by
  have hz : Continuous (damping b) :=
    Oscillator.Z_continuous.comp (show Continuous (Oscillator.rows b) by
      unfold Oscillator.rows;fun_prop)
  exact measurableSet_Icc.inter ((isClosed_le hz continuous_const).measurableSet.inter
    (isClosed_le ((third_continuous T energy b j).div_const _).abs continuous_const).measurableSet)

theorem exceptional_volume (T : ι → ι → ι → ℝ) (energy : ρ → ℝ)
    (b : ρ → ι → ℝ) (j : ι) {R h u : ℝ}
    (hh : 1 ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ T j j j) (hR : 0 < R)
    (hcol : cubicWeight energy b (T j j j) j = R^3)
    (hu : 0 ≤ u) (w : Samples (Fintype.card ι) h u) :
    volume.real (exceptional T energy b j R h u) ≤ Real.exp (-h) := by
  classical
  let Y := exceptional T energy b j R h u
  let r := fun k : ℕ => 1+(k:ℝ)*w.δ
  have hr₀ (k : ℕ) : 1 ≤ r k :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) w.pos.le)
  have hr (k : ℕ) (hk : k ∈ Finset.range w.N) : r k ∈ Icc (1:ℝ) 2 := by
    have ha := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) w.pos.le
    exact ⟨hr₀ k,by unfold r;linarith only [ha,w.width]⟩
  have hn : 0 < (w.N:ℝ) := lt_of_lt_of_le (by positivity) w.count
  have hs (y : ι → ℝ) : (∑ i ∈ Finset.range w.N,
      Y.indicator (fun _ => (1:ℝ)) (r i • y)) ≤ 2^w.J := by
    by_cases hy : damping b y ≤ 2*h
    · obtain ⟨k,hk,hl⟩ := actual_eq112_euler_lower T energy b j y R h hh hE hb htau hR hcol hy
      have hkj : k ≤ w.J := by exact_mod_cast hk.trans w.weight
      rw [phaseThird_scaled_eq112,← augmented_G_eq] at hl
      have hS := euler_sublevel (augWeight_nonneg energy b (T j j j) R j hE hb htau hR)
        (augWeight_sum energy b (T j j j) R j hR hcol) (augSlope b y) hkj w.pos w.step hu
        w.width (w.scale.trans_le hl)
      rw [augmented_G_eq,← phaseThird_scaled_eq112] at hS
      have he (i : ℕ) : Y.indicator (fun _ => (1:ℝ)) (r i • y) ≤
          if |phaseThird T energy b j (scaleRay y (r i)) / R^3| ≤ u then 1 else 0 := by
        by_cases h : r i • y ∈ Y
        · rw [Set.indicator_of_mem h,ite_eq_left (show
            |phaseThird T energy b j (scaleRay y (r i))/R^3| ≤ u from h.2.2)]
        · rw [Set.indicator_of_notMem h];split <;> simp
      refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
      rw [Finset.sum_boole]
      exact_mod_cast hS.le
    · have hn' (i : ℕ) : r i • y ∉ Y :=
        fun hi => hy ((damping_mono b y (hr₀ i)).trans hi.2.1)
      simp only [Set.indicator_of_notMem (hn' _),Finset.sum_const_zero]
      positivity
  have hc := volume_count (exceptional_measurable T energy b j R h u) inter_subset_left r hr hs
  apply le_of_mul_le_mul_left _ hn
  refine hc.trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact w.count

#print axioms exceptional_volume
end Flandrin.FixedCount.Radial
