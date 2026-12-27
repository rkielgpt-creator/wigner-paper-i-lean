module
public import OpposingWideKInverse

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set MeasureTheory Flandrin.OpposingCutoff
open scoped ContDiff Interval

theorem UniformInverse.ibp {N : ℕ} {D C L x y : ℝ} {T S : Set ℝ} {d θ : ℝ → ℝ}
    {A : ℝ → ℂ} (h : UniformInverse N D T d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hL : L ≠ 0) (hxy : x ≤ y) (ht : Icc x y ⊆ T)
    (hs : IsClosed S) (hx : x ∉ S) (hy : y ∉ S)
    (h₀ : ∀ t ∉ S, A t = 0) (hA : ContDiff ℝ ∞ A)
    (hθ : ∀ t ∈ Icc x y, HasDerivAt θ (L*d t) t)
    (hJ : ∀ t ∈ Icc x y, ∀ n ≤ N, ‖iteratedDeriv n A t‖ ≤ C) :
    ‖∫ t in Icc x y, A t * wave (θ t)‖ ≤ C*(D*2^N)^N*(y-x)/|L|^N := by
  obtain ⟨r,hr,hm,hb⟩ := h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy]
  have hu : [[x,y]] = Icc x y := uIcc_of_le hxy
  have hv := arbitrary_nonstationary hs hx hy h₀ hr hA hD hC (le_refl 1) hL
    (θ:=θ) (d:=d) (by rwa [hu]) (by rw [hu]; exact fun t ht' => hm t (ht ht')) N
    (by rw [hu]; exact fun t ht' => hb t (ht ht')) (by simpa only [hu,one_pow,mul_one] using hJ)
  rwa [one_pow,mul_one,abs_of_nonneg (sub_nonneg.mpr hxy)] at hv

theorem interval_outer {x y C : ℝ} {f : ℝ → ℂ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ‖f t‖ ≤ C) :
    ‖∫ t in Icc x y, f t‖ ≤ C*(y-x) := by
  have hu := norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Icc_lt_top h
  rwa [Real.volume_real_Icc_of_le hxy] at hu

structure Band (l u : ℝ) : Prop where
  ordered : l ≤ u
  range : ∀ t ∈ Icc l u, 3/8 ≤ |t| ∧ |t| ≤ 3
  left : ¬ (1/2 ≤ |l| ∧ |l| ≤ 2)
  right : ¬ (1/2 ≤ |u| ∧ |u| ≤ 2)

theorem band_plus : Band (3/8) 3 := by
  refine ⟨by norm_num,?_,by norm_num,by norm_num⟩
  intro t ht
  rwa [abs_of_nonneg (le_trans (by norm_num) ht.1)]

theorem band_minus : Band (-3) (-(3/8)) := by
  refine ⟨by norm_num,?_,by norm_num,by norm_num⟩
  intro t ht
  rw [abs_of_nonpos (ht.2.trans (by norm_num))]
  constructor <;> linarith only [ht.1,ht.2]

theorem Band.length {l u : ℝ} (h : Band l u) : u-l ≤ 6 := by
  have hl := abs_le.mp (h.range l (left_mem_Icc.mpr h.ordered)).2
  have hu := abs_le.mp (h.range u (right_mem_Icc.mpr h.ordered)).2
  linarith only [hl.1,hu.2]

def cartWave (b a K L : ℝ) (P Y : Fin 4 → ℝ) (p : ℝ × ℝ) : ℂ :=
  wave (L * farPhase b a p.1 P (farB K p.2 P Y))

theorem cartWave_cont {b : ℝ} (hb : 1 ≤ b) (a K L : ℝ) (P Y : Fin 4 → ℝ) (l u : ℝ) :
    ContinuousOn (cartWave b a K L P Y) (Icc (3/8) 3 ×ˢ Icc l u) := by
  have hb' := zero_lt_one.trans_le hb
  have hm (p : ℝ × ℝ) (hp : p ∈ Icc (3/8:ℝ) 3 ×ˢ Icc l u) :
      4*b*(a^2+p.1^2) ≠ 0 := by
    have h := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hp.1.1
    positivity
  unfold cartWave farPhase farB squareNorm
  apply wave_continuous.comp_continuousOn
  fun_prop (disch := first | exact hm | positivity)

#print axioms UniformInverse.ibp
#print axioms interval_outer
#print axioms band_plus
#print axioms band_minus
#print axioms Band.length
#print axioms cartWave_cont
end Wigner.Opposing.Tube.Wide
