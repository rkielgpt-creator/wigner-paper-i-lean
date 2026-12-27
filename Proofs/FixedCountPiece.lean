module
public import FixedCountError

@[expose] public section

/-! # A uniform estimate for every clipped short piece on a coordinate line -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Radial

theorem short_distance {l u d x y : ℝ} (h : u-l ≤ d) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    |x-y| ≤ d := abs_sub_le_iff.mpr ⟨(sub_le_sub hx.2 hy.1).trans h,(sub_le_sub hy.2 hx.1).trans h⟩

theorem error_lower_interval {l u η : ℝ} (hl : l ≤ u) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume l u) (h : ∀ x, η ≤ f x) :
    η*(u-l) ≤ ∫ x in l..u, f x := by
  have he := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := η)) hf (fun x _ => h x)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at he

variable {ρ : Type*} [Fintype ρ] {m : ℕ}

theorem freeze_error (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1)) (w : Vec m)
    {R h : ℝ} (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ k, columnSq b k ≤ (Real.exp h)^2) (M : Mesh (m+1) R h)
    (x y : ℝ) (hxy : |x-y| ≤ M.d)
    (hx : ∀ k, |slice j x w k| ∈ Icc (1:ℝ) 2)
    (hy : ∀ k, |slice j y w k| ∈ Icc (1:ℝ) 2) :
    ‖scalar (rescaledCubic T) b energy θ (slice j x w) -
      (amplitude b (slice j y w):ℂ) * wave (fun z => fullPhase T energy b θ (slice j z w)) x‖ ≤
      Real.exp (-h) := by
  rw [scalar_factor,wave,← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hp := M.weight
  rw [Nat.cast_add,Nat.cast_one] at hp
  exact (amplitude_variation b j w x y hb hs hx hy).trans
    ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans hp)

theorem piece_bound (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1)) (w : Vec m)
    {R h : ℝ} (hR : 0 < R) (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ k, columnSq b k ≤ (Real.exp h)^2) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3) (M : Mesh (m+1) R h)
    {l u : ℝ} (hl : l ≤ u) (hd : u-l ≤ M.d)
    (hx : ∀ x ∈ Icc l u, ∀ k, |slice j x w k| ∈ Icc (1:ℝ) 2)
    (hf : IntervalIntegrable (fun x => scalar (rescaledCubic T) b energy θ (slice j x w))
      volume l u)
    (hg : IntervalIntegrable (fun x => errorTerm (exceptional T energy b j R h (cutoff h)) h
      (slice j x w)) volume l u) :
    ‖∫ x in l..u, scalar (rescaledCubic T) b energy θ (slice j x w)‖ ≤
    22/M.L + ∫ x in l..u, errorTerm (exceptional T energy b j R h (cutoff h)) h
      (slice j x w) := by
  by_cases he : ∀ x ∈ Icc l u, |phaseThird T energy b j (slice j x w) / R^3| ≤ cutoff h
  · apply (intervalIntegral.norm_integral_le_integral_norm hl).trans
    have hp := M.hL
    apply le_add_of_nonneg_of_le (by positivity)
    exact intervalIntegral.integral_mono_on hl hf.norm hg
      (fun x h' => small_third_point T energy b θ j _ (hx x h') (he x h'))
  push Not at he
  obtain ⟨y,hy,hy'⟩ := he
  have hp := oscillatory_slice T energy b θ j w hl M.hL (fun x hx' =>
    large_third_interval T energy b j w hR hE hb (hs j) htau hcol M x y
      (short_distance hd hx' hy) hy')
  have hc := wave_continuous
    ((fullPhase_continuous T energy b θ).comp (slice_continuous j w))
  have ha := amplitude_le_one b (fun k => (hx l (left_mem_Icc.mpr hl) k).1)
  have h₀ := freeze hl ha hf hc hp (fun x hx' =>
    freeze_error T energy b θ j w hb hs M x l (short_distance hd hx' (left_mem_Icc.mpr hl))
      (hx x hx') (hx _ (left_mem_Icc.mpr hl)))
  exact h₀.trans (add_le_add_right (error_lower_interval hl hg (fun _ => error_lower _ _ _)) _)

#print axioms piece_bound
end Flandrin.FixedCount.Oscillation
