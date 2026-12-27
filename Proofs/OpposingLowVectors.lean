module
public import OpposingLowPanel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

def vecX (U : ℝ) : Fin 4 → ℝ := ![√U,0,0,0]
def vecY (ρ x y W : ℝ) : Fin 4 → ℝ := ![ρ*√W*x,ρ*√W*y,0,0]

theorem squareX {U : ℝ} (hu : 0 ≤ U) : squareNorm (vecX U) = U := by
  simp [squareNorm,vecX,Fin.sum_univ_four,sq_sqrt hu]

theorem squareY {W : ℝ} (hw : 0 ≤ W) (ρ θ : ℝ) :
    squareNorm (vecY ρ (cos θ) (sin θ) W) = ρ^2*W := by
  simp [squareNorm,vecY,Fin.sum_univ_four,mul_pow,sq_sqrt hw]
  rw [← mul_add,cos_sq_add_sin_sq,mul_one]

theorem mixed {U : ℝ} (hu : 0 ≤ U) (W ρ θ : ℝ) :
    scalarProd (vecX U) (vecY ρ (cos θ) (sin θ) W) = ρ*√(U*W)*cos θ := by
  simp [scalarProd,vecX,vecY,Fin.sum_univ_four,Real.sqrt_mul hu]
  ring

namespace Params

def time (s : Params) (β z : ℝ) := 2*lowRoot β (s.freq,z)
def X (s : Params) (U : ℝ) : Fin 4 → ℝ := fun j => √s.R * vecX U j
def direction (s : Params) (W : ℝ) := vecY s.rho (cos s.theta) (sin s.theta) W
def Y (s : Params) (W : ℝ) : Fin 4 → ℝ := fun j => s.q*√s.R * s.direction W j

def residual (s : Params) (β z W U : ℝ) :=
  lowResidualExponent β (vecX U) (s.direction W) (s.point z)

def gaussian (s : Params) (β z W U : ℝ) := Complex.exp (s.residual β z W U)

end Params

variable {s : Params} {z : ℝ}
namespace Valid

variable (h : Valid δ s) (hb : Band β δ μ) (hz : z ∈ times)
include h hb hz

theorem time_pos : 0 < s.time β z := by
  have hm := hb.domain (show (s.freq,z) ∈ disk δ ×ˢ times from ⟨h.member,hz⟩)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hm.2.1)

theorem detuning : gamma β (s.q*z) (s.time β z) = s.detune := by
  have hm := hb.domain (show (s.freq,z) ∈ disk δ ×ˢ times from ⟨h.member,hz⟩)
  have hβ := zero_lt_one.trans_le hb.base
  have hq := h.qpos
  have hz' := times_pos hz
  unfold gamma Params.time lowRoot
  rw [mul_pow,Real.sq_sqrt hm.2.1.le]
  apply (div_eq_iff (by positivity)).mpr
  unfold lowRad Params.freq
  ring

theorem time_coefficients : s.alphaZ β z = alpha β (s.q*z) (s.time β z)/s.q ∧
    s.gammaZ β z = s.q * beta β (s.q*z) (s.time β z) := by
  have hd := @low_coefficients_exact β s.q z (s.time β z) (zero_lt_one.trans_le hb.base)
    h.qpos (times_pos hz) (h.time_pos hb hz)
  dsimp only at hd
  rw [h.detuning hb hz] at hd
  exact hd (hb.domain ⟨h.member,hz⟩)

theorem exact_residual (U W : ℝ) : s.residual β z W U =
    Wigner.Opposing.Tube.exponent β (frequency (1/s.R) (s.q*z)) (s.time β z) (s.X U) (s.Y W) -
    Wigner.Opposing.Tube.exponent β (frequency 0 (s.q*z)) (s.time β z) (s.X U) (s.Y W) := by
  have hd := low_residual_exponent_exact (zero_lt_one.trans_le hb.base)
    (zero_lt_one.trans_le h.radius) h.qpos (times_pos hz) (h.time_pos hb hz)
      (vecX U) (s.direction W)
  dsimp only at hd
  rw [h.detuning hb hz] at hd
  exact hd

end Valid

end Flandrin.OpposingTemporal.Stationary.Low
