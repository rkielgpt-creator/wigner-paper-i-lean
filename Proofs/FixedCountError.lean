module
public import FixedCountMesh

@[expose] public section

/-! # An integrable error majorant independent of the slice partition -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Radial

variable {ρ ι X : Type*} [Fintype ρ] [Fintype ι]

def errorTerm (s : Set X) (h : ℝ) (x : X) : ℝ :=
  s.indicator (fun _ => 1) x + Real.exp (-h)

theorem error_lower (s : Set X) (h : ℝ) (x : X) : Real.exp (-h) ≤ errorTerm s h x := by
  unfold errorTerm
  exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem error_integrable [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) (h : ℝ)
    {μ : Measure X} {D : Set X} (hd : μ D ≠ ⊤) :
    IntegrableOn (errorTerm s h) D μ :=
  ((integrableOn_const hd).indicator hs).add (integrableOn_const hd)

theorem error_integral {s : Set (ι → ℝ)} (hs : MeasurableSet s) (hs' : s ⊆ cube ι)
    {h : ℝ} (hv : volume.real s ≤ Real.exp (-h))
    {l u : ι → ℝ} (hl : ∀ i, u i - l i ≤ 1) :
    (∫ t in Icc l u, errorTerm s h t) ≤ 2 * Real.exp (-h) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Icc l u) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have he := hi.indicator hs
  have hc : IntegrableOn (fun _ => Real.exp (-h)) (Icc l u) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  unfold errorTerm
  rw [integral_add he hc,setIntegral_indicator hs,setIntegral_const,setIntegral_const,
      smul_eq_mul,smul_eq_mul,mul_one,two_mul]
  exact add_le_add ((measureReal_mono inter_subset_right
    (measure_ne_top_of_subset hs' isCompact_Icc.measure_lt_top.ne)).trans hv)
    (mul_le_of_le_one_left (Real.exp_pos _).le (box_volume hl))

omit [Fintype ι] in
theorem column_entry (b : ρ → ι → ℝ) (j : ι) {S : ℝ} (hS : 0 ≤ S)
    (hj : columnSq b j ≤ S^2) (i : ρ) : b i j ≤ S := by
  have he : (b i j)^2 ≤ columnSq b j :=
    Finset.single_le_sum (f := fun k => (b k j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [he,hj,hS]

variable [DecidableEq ι]

theorem small_third_point (T : ι → ι → ι → ℝ) (energy : ρ → ℝ)
    (b : ρ → ι → ℝ) (θ : ι → ℝ) (j : ι) (y : ι → ℝ) {R h : ℝ}
    (hy : ∀ i, |y i| ∈ Icc (1:ℝ) 2)
    (h₀ : |phaseThird T energy b j y / R^3| ≤ cutoff h) :
    ‖scalar (rescaledCubic T) b energy θ y‖ ≤
      errorTerm (exceptional T energy b j R h (cutoff h)) h y := by
  by_cases he : damping b y ≤ 2*h
  · have hm : y ∈ exceptional T energy b j R h (cutoff h) :=
      ⟨⟨fun i => (abs_le.mp (hy i).2).1,fun i => (abs_le.mp (hy i).2).2⟩,he,h₀⟩
    rw [errorTerm,Set.indicator_of_mem hm]
    exact (scalar_le_one _ _ _ _ _ (fun i => (hy i).1)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · apply (scalar_norm_le _ _ _ _ _ (fun i => (hy i).1)).trans
    refine le_trans ?_ (error_lower _ _ _)
    apply Real.exp_le_exp.mpr
    change -damping b y/2 ≤ -h
    linarith

variable {m : ℕ}

theorem large_third_interval (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (j : Fin (m+1)) (w : Vec m)
    {R h : ℝ} (hR : 0 < R) (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (hs : columnSq b j ≤ (Real.exp h)^2) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3) (M : Mesh (m+1) R h)
    (x y : ℝ) (hxy : |x-y| ≤ M.d)
    (hy : cutoff h < |phaseThird T energy b j (slice j y w) / R^3|) :
    M.L^3 ≤ |phaseThird T energy b j (slice j x w)| := by
  have hp := (Real.exp_pos h).le
  have hv := phaseThird_variation T energy b j w y x hp hE (fun i => hb i j)
    (column_entry b j hp hs) htau hcol
  rw [abs_sub_comm y x] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy hp)
      (by norm_num : (0:ℝ) ≤ 72)).trans M.phase) (pow_nonneg hR.le 3))
  rw [abs_div,abs_of_pos (pow_pos hR 3),lt_div_iff₀ (pow_pos hR 3)] at hy
  refine M.frequency.trans ?_
  linarith only [hv',hy,abs_sub_abs_le_abs_sub (phaseThird T energy b j (slice j y w))
    (phaseThird T energy b j (slice j x w))]

#print axioms large_third_interval
end Flandrin.FixedCount.Oscillation
