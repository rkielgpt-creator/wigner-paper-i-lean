module
public import WignerOpposingTubeFarStationaryDot
public import OpposingSmallEnergy

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open scoped Real

/-! In the complement of an enlarged input annulus, a single coordinate
of the Cartesian phase is nonstationary on each full half-band. -/

def hole (κ : ℝ) : ℝ := (κ/(1+κ))/128
def edge (b : ℝ) : ℝ := 256*√b

theorem far_quadratic (K k : ℝ) (P Y : Fin 4 → ℝ) :
    let p := squareNorm P
    let y := squareNorm Y
    let v := squareNorm (farB K k P Y)
    v ≤ 2*(K*k/2)^2*p + 8*y ∧ 4*y ≤ 2*v + 2*(K*k/2)^2*p := by
  intro p y v
  have h := squareNorm_nonneg (fun i => (K*k/2)*P i+(-2:ℝ)*Y i)
  rw [squareNorm_mix] at h
  have g := squareNorm_nonneg (fun i => (K*k)*P i+(2:ℝ)*Y i)
  rw [squareNorm_mix] at g
  unfold v farB p y
  rw [squareNorm_mix]
  constructor
  · linarith only [h]
  · linarith only [g]

theorem far_coeff {b a z : ℝ} (hb : 1 ≤ b) (ha : |a| ≤ 1/4)
    (hz : z ∈ Icc (3/8:ℝ) 3) :
    1/(8192*b) ≤ (z^2-a^2)/(4*b*(a^2+z^2)^2) ∧
    (z^2-a^2)/(4*b*(a^2+z^2)^2) ≤ 2 ∧ 1/(128*b) ≤ z/(4*b*(a^2+z^2)) := by
  have hb' := zero_lt_one.trans_le hb
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have ha' := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at ha'
  have hz₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/8) hz.1 2
  have hz₂ := pow_le_pow_left₀ hz'.le hz.2 2
  have hF : 0 < a^2+z^2 := by positivity
  have hF' : a^2+z^2 ≤ 10 := by linarith only [ha',hz₂]
  have hF₂ := pow_le_pow_left₀ hF.le hF' 2
  refine ⟨?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hF₂ hb'.le,
      mul_nonneg hb'.le (show 0 ≤ z^2-a^2-5/64 by linarith only [ha',hz₁]),hb'.le]
  · rw [div_le_iff₀ (by positivity)]
    have ht : a^2+z^2 ≤ 8*(a^2+z^2)^2 := by
      nlinarith only [mul_nonneg hF.le (show 0 ≤ a^2+z^2-1/8 by
        linarith only [hz₁,sq_nonneg a])]
    nlinarith only [ht,le_mul_of_one_le_left (sq_nonneg (a^2+z^2)) hb,sq_nonneg a]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hF' hb'.le,
      mul_le_mul_of_nonneg_left hz.1 hb'.le,hb'.le]

theorem far_k_shift {κ K : ℝ} (hκ : 0 < κ) (hK : κ ≤ K) (P Y : Fin 4 → ℝ)
    (hy : squareNorm Y ≤ (hole κ)^2)
    (hp : 1/64 ≤ (1+K)^2*squareNorm P) :
    (κ/(1+κ))^2/64 ≤ K^2*squareNorm P ∧
      |2*scalarProd P Y/(K*squareNorm P)| ≤ 1/8 := by
  have hk := hκ.trans_le hK
  have hr : κ/(1+κ) ≤ K/(1+K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hl : (κ/(1+κ))^2/64 ≤ K^2*squareNorm P := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2)
      (by norm_num : (0:ℝ) ≤ 64)).trans ?_
    rw [div_pow]
    field_simp
    nlinarith only [hp]
  refine ⟨hl,?_⟩
  have hpp : 0 < squareNorm P := pos_of_mul_pos_right
    (show 0 < K^2*squareNorm P from lt_of_lt_of_le (by positivity) hl) (sq_nonneg _)
  have hv : 8*squareNorm Y ≤ K^2*squareNorm P/32 := by
    unfold hole at hy
    linarith only [hy,hl]
  have hm := squareNorm_nonneg (fun i => (K/8)*P i+(-2:ℝ)*Y i)
  have hp' := squareNorm_nonneg (fun i => (K/8)*P i+(2:ℝ)*Y i)
  rw [squareNorm_mix] at hm hp'
  rw [abs_div,abs_of_pos (mul_pos hk hpp),div_le_iff₀ (by positivity),abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hk
    linarith only [hp',hv]
  · apply le_of_mul_le_mul_left _ hk
    linarith only [hm,hv]

#print axioms far_quadratic
#print axioms far_coeff
#print axioms far_k_shift
end Wigner.Opposing.Tube.Wide
