module
public import RateAngularWitness
public import RateWitness

@[expose] public section

/-!
The amplitude in the sharpness example absorbs both the fixed
exponential localization loss and the radial Taylor remainder.
-/
noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Wigner.Oval Wigner.Oval.StripProfile

variable {t s d g B R ε C : ℝ} {j m : ℕ}

private theorem eventually_poly_exp (hd : 0 < d) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, C * R^2 < exp (d*R^2) := by
  have ht : Tendsto (fun R : ℝ => R^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  filter_upwards [ht.eventually_gt_atTop (4*C/d^2),eventually_gt_atTop (0:ℝ)] with R hR hR0
  have hp := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hR
  have he : d*R^2/2 < exp (d*R^2/2) := by linarith only [add_one_le_exp (d*R^2/2)]
  calc
    _ < (d*R^2/2)^2 := by linarith only [mul_lt_mul_of_pos_right hp (sq_pos_of_pos hR0)]
    _ ≤ (exp (d*R^2/2))^2 := pow_le_pow_left₀ (by positivity) he.le _
    _ = _ := by rw [sq (exp _),← exp_add,add_halves]

def perturbHeight (s d R : ℝ) (k : ℕ) := exp (-s*k-2*d*R^2)

private theorem perturbHeight_le (hs : 0 < s) (hd : 0 < d) (k : ℕ) (R : ℝ) :
    perturbHeight s d R k ≤ exp (-(d*R^2)) := by
  apply exp_le_exp.mpr
  linarith only [mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) k),
    mul_nonneg hd.le (sq_nonneg R)]

theorem perturbHeight_small (hs : 0 < s) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, perturbHeight s d R k ≤ 1/R ∧
      perturbHeight s d R k / R * exp (s*k) < ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_poly_exp hd 1,
    eventually_gt_atTop (1/ε)] with R hR h hε
  intro k
  have hR0 := zero_lt_one.trans_le hR
  constructor
  · apply (perturbHeight_le hs hd k R).trans
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le hR0 (by nlinarith only [h,hR])
  · rw [perturbHeight,div_mul_eq_mul_div,←exp_add]
    apply (div_lt_iff₀ hR0).mpr
    have hle : -s*k-2*d*R^2+s*k ≤ 0 := by
      linarith only [mul_nonneg hd.le (sq_nonneg R)]
    rw [mul_comm ε R]
    exact (exp_le_one_iff.mpr hle).trans_lt ((div_lt_iff₀ he).mp hε)

private theorem shell_cost (hs : 0 < s) (hD : 4*shellD t s B*R^2 ≤ exp (d*R^2))
    (j m : ℕ) :
    2*shellD t s B*R^2*exp (-tiltAction t s*R^2+t*j+s*m)*perturbHeight s d R (m-j)^2 ≤
    perturbHeight s d R (m-j)*exp (-(tiltAction t s+d)*R^2+t*j+s*m)/2 := by
  let a := perturbHeight s d R (m-j)
  let M := exp (-tiltAction t s*R^2+t*j+s*m)
  have ha : 0 < a := exp_pos _
  have hM : 0 < M := exp_pos _
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  calc
    _ = a * (4*shellD t s B*R^2 * M * a) := by unfold a M;ring
    _ ≤ a * (exp (d*R^2) * M * a) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      unfold M a perturbHeight
      rw [←exp_add,←exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) (m-j))]

private theorem response_sq (hjm : j ≤ m)
    (he : 2*(tiltAction t s+3*d)*R^2-2*(t+s)*j ≤ (g-d)*R^2) :
    exp (d*R^2)*exp (-g*R^2) ≤
    (perturbHeight s d R (m-j)*exp (-(tiltAction t s+d)*R^2+t*j+s*m))^2 := by
  unfold perturbHeight
  rw [Nat.cast_sub hjm,sq (exp _ * exp _)]
  simp only [← exp_add]
  apply exp_le_exp.mpr
  linarith only [he]

local notation "cf" => Wigner.Oval.StripProfile.coeff

theorem amplified_response (ht : 0 < t) (hs : 0 < s) (hd : 0 < d) (hB : 0 < B)
    (hC : 0 < C) (g : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ j m : ℕ, j < m → (m:ℝ)+1 ≤ B*R^2 →
    2*(tiltAction t s+3*d)*R^2-2*(t+s)*j ≤ (g-d)*R^2 →
    exp (-(tiltAction t s+d)*R^2+t*j+s*m) ≤ ‖cross 1 R j m‖ →
    ∃ β b : ℝ, |b| = perturbHeight s d R (m-j) ∧
      C * R * exp (-g*R^2) <
        ‖(2*(π:ℂ)) * cf (m-j) (fun θ => primitiveEntry j m (R+b*cos ((m-j:ℕ)*θ+β)))‖^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),perturbHeight_small hs hd zero_lt_one,
    eventually_poly_exp hd (4*shellD t s B), eventually_poly_exp hd (4*C)]
    with R hR ha0 hD hcost
  intro j m hjm hm he he'
  let a := perturbHeight s d R (m-j)
  let E := exp (-(tiltAction t s+d)*R^2+t*j+s*m)
  have ha : 0 < a := exp_pos _
  have hE : 0 < E := exp_pos _
  obtain ⟨β,b,hb,h⟩ := angular_witness ht hs hB hR j m (Nat.zero_le j |>.trans_lt hjm)
    hm ha.le (ha0 _).1
  refine ⟨β,b,hb,?_⟩
  let Y := cf (m-j) (fun θ => primitiveEntry j m (R+b*cos ((m-j:ℕ)*θ+β)))
  have hresp : a*E/2 ≤ 2*‖Y‖ := by
    have h1 : a*E ≤ a*R*‖cross 1 R j m‖ :=
      mul_le_mul (le_mul_of_one_le_right ha.le hR) he' hE.le
        (mul_nonneg ha.le (zero_le_one.trans hR))
    apply le_trans _ h
    change a*E/2 ≤ a*R*‖cross 1 R j m‖ - _
    have h2 := shell_cost hs hD.le j m
    unfold a E at h1 ⊢
    linarith only [h1,h2]
  have hresp' : a*E/2 ≤ ‖(2*(π:ℂ))*Y‖ := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg pi_pos.le]
    exact hresp.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (by linarith only [two_le_pi])) (norm_nonneg Y))
  have h4 : 4*C*R < exp (d*R^2) :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [hR] : R ≤ R^2) (by positivity)).trans_lt hcost
  have h5 : 4*C*R*exp (-g*R^2) < (a*E)^2 :=
    (mul_lt_mul_of_pos_right h4 (exp_pos _)).trans_le (response_sq hjm.le he)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hresp' 2)
  linarith only [h5]

#print axioms perturbHeight_small
#print axioms amplified_response
end Wigner.Fock.Rate
