module
public import OpposingOffInverse

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {β ξ z U W a d : ℝ} {s : Params} {i k : ℤ}

def size (s : Params) (ξ : ℝ) := 1 + |ξ| * s.q

def pars (β : ℝ) (s : Params) (z U ξ : ℝ) : Plane :=
  ((-s.gammaZ β z + 2*π*ξ*s.q)/size s ξ,
   (s.detune/s.rho) * (√U/2) * Real.cos s.theta / size s ξ)

theorem size_one (hq : 0 ≤ s.q) (ξ : ℝ) : 1 ≤ size s ξ :=
  le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hq)

theorem pars_slope (hu : 0 < U) (hw : 0 < W) (hq : 0 ≤ s.q) :
    model (pars β s z U ξ,W) * size s ξ = slope β s z U W + 2*π*ξ*s.q := by
  have hs := zero_lt_one.trans_le (size_one hq ξ)
  have hx : U / (2*√(U*W)) = (√U/2)/√W := by
    rw [Real.sqrt_mul hu.le]
    field_simp
    exact (sq_sqrt hu.le).symm
  simp only [model,pars,slope,hx]
  field_simp
  ring

def radius (β d : ℝ) := max (5/β+2*π) √d

theorem pars_bound (hb : 0 < β) (hq : 0 ≤ s.q) (hu : 0 < U) (hd : U ≤ d)
    (hγ : -s.gammaZ β z ∈ Ioo (1/(4*β)) (5/β))
    (hr : 0 < s.rho) (hη : |s.detune| ≤ s.rho) (ξ : ℝ) :
    pars β s z U ξ ∈ disk (radius β d) := by
  have ht := size_one hq ξ
  have ht' := zero_lt_one.trans_le ht
  have hη' : |s.detune/s.rho| ≤ 1 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr hη
  rw [disk,Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  simp only [pars,Real.norm_eq_abs,abs_div,abs_of_pos ht']
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · apply (div_le_iff₀ ht').mpr
    apply (abs_add_le _ _).trans
    rw [abs_of_pos ((by positivity : 0 < 1/(4*β)).trans hγ.1),
      abs_mul,abs_mul,abs_of_nonneg hq,abs_of_pos (by positivity : 0 < 2*π)]
    unfold size
    nlinarith only [hγ.2,mul_nonneg (by positivity : 0 ≤ 5/β)
      (mul_nonneg (abs_nonneg ξ) hq),Real.pi_pos]
  · apply (div_le_iff₀ ht').mpr
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < √U/2)]
    apply le_trans _ (le_mul_of_one_le_right (sqrt_nonneg _) ht)
    have h' : √U/2 ≤ √d := (half_le_self (sqrt_nonneg U)).trans (sqrt_le_sqrt hd)
    exact (mul_le_mul (mul_le_mul hη' h' (by positivity) zero_le_one) (abs_cos_le_one _)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem pars_gap (hb : 1 ≤ β) (ha : 0 < a) (hu : 0 < U) (hd : U ≤ d)
    (hγ : -s.gammaZ β z ∈ Ioo (1/(4*β)) (5/β)) (hr : 0 < s.rho)
    (hη : |s.detune| ≤ √a/(4*β*√d)*s.rho) (hq : s.q = dyadic i)
    (h : (offBand (nearLeft β) (nearRight β) i k).value ξ ≠ 0)
    (hw : a ≤ W) : gap β ≤ |model (pars β s z U ξ,W)| := by
  have hq' := hq.symm ▸ dyadic_pos i
  have hs := zero_lt_one.trans_le (size_one hq'.le ξ)
  have h₀ := slope_bounds (zero_lt_one.trans_le hb) ha (hu.trans_le hd) hu hd hw hr hγ hη
  apply le_of_mul_le_mul_right _ hs
  have hh := gap_estimate hb hq h₀ h
  rw [← pars_slope hu (ha.trans_le hw) hq'.le,abs_mul,abs_of_pos hs] at hh
  exact hh

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
