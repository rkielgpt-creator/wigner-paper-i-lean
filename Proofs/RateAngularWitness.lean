module
public import RateShell
public import StripProfilePhase

@[expose] public section

/-!
The signed radial increment detected by the angular Fourier mode m−n.
We compare both perturbation signs so the constant disk contribution
cancels before taking absolute values.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Set MeasureTheory Wigner.Oval Wigner.Oval.StripProfile
open scoped ComplexConjugate
local notation "cf" => Wigner.Oval.StripProfile.coeff

def primitiveEntry (n m : ℕ) (r : ℝ) := ∫ u in (0:ℝ)..r, radialEntry n m u

theorem radialEntry_continuous (n m : ℕ) : Continuous (radialEntry n m) :=
  Complex.continuous_ofReal.mul ((cross_continuous 1 n m).comp Complex.continuous_ofReal)

theorem primitiveEntry_continuous (n m : ℕ) : Continuous (primitiveEntry n m) :=
  intervalIntegral.continuous_primitive (μ:=volume) (radialEntry_continuous n m).intervalIntegrable 0

theorem mask_coefficient {n m : ℕ} (hnm : n ≤ m) {K : Set ℂ} {r : ℝ → ℝ}
    (hK : IsCompact K) (hr : HasRadialMask K r) :
    (∫ z in K, cross 1 z n m) =
      (2*(π:ℂ)) * cf (m-n) (fun t => primitiveEntry n m (r t)) := by
  rw [hr.integral hK (cross_continuous 1 n m),Wigner.Oval.StripProfile.coeff,
    ← mul_assoc,mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)),one_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [primitiveEntry]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  let a := Complex.exp (θ*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hac : a * conj a = 1 := by rw [Complex.mul_conj',ha]; simp
  have hp : a^m * conj a^n = a^(m-n) := by
    calc
      _ = a^(m-n) * (a^n * conj a^n) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hnm]
      _ = _ := by rw [←mul_pow,hac,one_pow,mul_one]
  dsimp only
  rw [circleMap_zero,mul_comm (u:ℂ) (Complex.exp _)]
  change (u:ℂ) * cross 1 (a*(u:ℂ)) n m = a^(m-n) * radialEntry n m u
  rw [cross_rotation 1 _ ha,hp,radialEntry]
  exact mul_left_comm _ _ _

private theorem coeff_zero_constant (a : ℂ) : cf 0 (fun _ => a) = a := by
  simp only [Wigner.Oval.StripProfile.coeff,pow_zero,one_mul,intervalIntegral.integral_const,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_neg]
  have hp := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

private theorem primitiveEntry_sub (n m : ℕ) (r R : ℝ) :
    primitiveEntry n m r - primitiveEntry n m R = ∫ u in R..r, radialEntry n m u :=
  intervalIntegral.integral_interval_sub_left ((radialEntry_continuous n m).intervalIntegrable _ _)
    ((radialEntry_continuous n m).intervalIntegrable _ _)

variable {t s B R a : ℝ} {n m : ℕ}

theorem angular_witness (ht : 0 < t) (hs : 0 < s) (hB : 0 < B) (hR : 1 ≤ R)
    (n m : ℕ) (hm : 0 < m) (hb : (m:ℝ)+1 ≤ B*R^2) (ha : 0 ≤ a) (ha' : a ≤ 1/R) :
    ∃ β b : ℝ, |b| = a ∧
      a*R*‖cross 1 R n m‖ -
        2*shellD t s B * R^2 * exp (-tiltAction t s*R^2+t*n+s*m) * a^2 ≤
      2*‖cf (m-n) (fun θ => primitiveEntry n m (R+b*cos ((m-n:ℕ)*θ+β)))‖ := by
  let k := m-n
  let F := fun _ : ℝ => radialEntry n m R
  have hc : Continuous F := continuous_const
  obtain ⟨β,_,hβ⟩ := choose_phase (k:=k) (Nat.zero_le k) hc
  rw [Nat.sub_zero] at hβ
  have he : ‖cf 0 F‖ = R * ‖cross 1 R n m‖ := by
    unfold F
    rw [coeff_zero_constant,radialEntry,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hR)]
  rw [he] at hβ
  let G := fun b θ : ℝ => primitiveEntry n m (R+b*cos (k*θ+β))
  have hh (b) : Continuous (G b) :=
    (primitiveEntry_continuous n m).comp (show Continuous (fun θ : ℝ => R+b*cos (k*θ+β)) by fun_prop)
  let D := shellD t s B * R^2 * exp (-tiltAction t s*R^2+t*n+s*m)
  have hd : 0 ≤ D := by unfold D; have := shellD_pos ht hs B; positivity
  let H := fun b θ : ℝ => G b θ - primitiveEntry n m R -
    ((R+b*cos (k*θ+β)-R:ℝ):ℂ)*radialEntry n m R
  have h (b : ℝ) (hb' : |b| = a) (θ : ℝ) : ‖H b θ‖ ≤ D*a^2 := by
    unfold H G
    rw [primitiveEntry_sub]
    apply shell_remainder ht hs hB hR n m hm hb ha ha'
    rw [add_sub_cancel_left,abs_mul,hb']
    exact mul_le_of_le_one_right ha (abs_cos_le_one _)
  have hdiff (θ : ℝ) :
      ‖(G a θ - G (-a) θ) - ((2*a:ℝ):ℂ) * modulate k β F θ‖ ≤ 2*D*a^2 := by
    have heq : (G a θ - G (-a) θ) - ((2*a:ℝ):ℂ) * modulate k β F θ =
        H a θ - H (-a) θ := by
      unfold H modulate F
      push_cast
      ring
    rw [heq]
    apply (norm_sub_le _ _).trans
    linarith only [h a (abs_of_nonneg ha) θ,h (-a) ((abs_neg _).trans (abs_of_nonneg ha)) θ]
  have hl := coeff_lower_of_error (modulate_continuous k β hc) ((hh a).fun_sub (hh (-a)))
    k (show 0 ≤ 2*a by positivity) hdiff
  rw [coeff_sub k (hh a) (hh (-a))] at hl
  have hn := hl.trans (norm_sub_le _ _)
  have hmul := mul_le_mul_of_nonneg_left hβ (show 0 ≤ 2*a by positivity)
  rcases le_total ‖cf k (G a)‖ ‖cf k (G (-a))‖ with hle|hle
  · refine ⟨β,-a,(abs_neg _).trans (abs_of_nonneg ha),?_⟩
    change _ ≤ 2*‖cf k (G (-a))‖
    unfold D at hn
    linarith only [hn,hmul,hle]
  · refine ⟨β,a,abs_of_nonneg ha,?_⟩
    change _ ≤ 2*‖cf k (G a)‖
    unfold D at hn
    linarith only [hn,hmul,hle]

#print axioms mask_coefficient
#print axioms angular_witness
end Wigner.Fock.Rate
