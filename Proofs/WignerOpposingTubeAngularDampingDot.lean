module
public import WignerOpposingTubeCoordinatesDot

@[expose] public section


/-! Exact low/high angular-shell Gaussian rescalings of supplement §6.4.
All damping estimates use the actual Cartesian Gaussian exponent,
not a substituted positive model. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real
open scoped BigOperators

theorem squareNorm_scale (a : ℝ) (x : Fin 4 → ℝ) :
    squareNorm (fun i => a*x i) = a^2*squareNorm x := by
  unfold squareNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squareNorm_lin_bound (a c : ℝ) (x y : Fin 4 → ℝ) :
    squareNorm (fun i => a*x i+c*y i) ≤
      2*a^2*squareNorm x+2*c^2*squareNorm y := by
  unfold squareNorm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (a*x i-c*y i)]

def lowP (q : ℝ) (X Y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => X i+q*Y i

def lowB (q r t : ℝ) (X Y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (uMinus t*X i-q*uPlus t*Y i)/r

def lowDamping (b q r t : ℝ) (X Y : Fin 4 → ℝ) : ℝ :=
  squareNorm (lowP q X Y)/4+squareNorm (lowB q r t X Y)/(4*b)

theorem low_coordinates_inverse {q r : ℝ} (hq : q ≠ 0) (hr : r ≠ 0)
    (t : ℝ) (X Y : Fin 4 → ℝ) :
    X = (fun i => (uPlus t/2)*lowP q X Y i+(r/2)*lowB q r t X Y i) ∧
      Y = (fun i => (uMinus t/(2*q))*lowP q X Y i+
        (-r/(2*q))*lowB q r t X Y i) := by
  constructor <;> funext i <;> unfold lowP lowB uPlus uMinus <;>
    field_simp [hq,hr] <;> ring

theorem low_damping_exact {b R τ q : ℝ} (hb : 0 < b) (hR : 0 < R)
    (t : ℝ) (X Y : Fin 4 → ℝ) :
    -(exponent b (frequency (1/R) τ) t
      (fun i => Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re =
      lowDamping b q (Real.sqrt ((1/R)^2+τ^2)) t X Y := by
  let r := Real.sqrt ((1/R)^2+τ^2)
  have hr : 0 < r := by unfold r; positivity
  have hrs : r^2 = (1/R)^2+τ^2 := by
    unfold r
    exact Real.sq_sqrt (by positivity)
  rw [damping_eq]
  rw [show (fun i : Fin 4 => Real.sqrt R*X i+q*Real.sqrt R*Y i) =
      (fun i => Real.sqrt R*lowP q X Y i) by funext i; unfold lowP; ring]
  rw [show (fun i : Fin 4 => uMinus t*(Real.sqrt R*X i)-
        uPlus t*(q*Real.sqrt R*Y i)) =
        (fun i => (Real.sqrt R*r)*lowB q r t X Y i) by
      funext i
      unfold lowB
      field_simp [hr.ne'] <;> ring]
  rw [squareNorm_scale,squareNorm_scale,mul_pow,Real.sq_sqrt hR.le]
  change _ = squareNorm (lowP q X Y)/4+squareNorm (lowB q r t X Y)/(4*b)
  rw [hrs]
  field_simp [hb.ne',hR.ne',show (1/R)^2+τ^2 ≠ 0 by positivity] <;> ring

theorem low_damping_coercive {b q r U V L : ℝ} (hb : 1 ≤ b)
    (hq : 0 < q) (hq' : q ≤ 1) (hr : 0 < r)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (t : ℝ) (hup : |uPlus t| ≤ U) (hum : |uMinus t| ≤ V*q)
    (hrL : r ≤ L*q) (X Y : Fin 4 → ℝ) :
    squareNorm X+squareNorm Y ≤
      (4*b*(U^2+V^2+L^2+1))*lowDamping b q r t X Y := by
  let P := lowP q X Y
  let B := lowB q r t X Y
  let p := squareNorm P
  let v := squareNorm B
  have hp : 0 ≤ p := squareNorm_nonneg _
  have hv : 0 ≤ v := squareNorm_nonneg _
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hr' : r ≤ L := hrL.trans (by nlinarith only [mul_le_mul_of_nonneg_left hq' hL])
  obtain ⟨hX,hY⟩ := low_coordinates_inverse hq.ne' hr.ne' t X Y
  have hx : squareNorm X ≤ 2*(uPlus t/2)^2*p+2*(r/2)^2*v := by
    nth_rw 1 [hX]
    exact squareNorm_lin_bound _ _ _ _
  have hy : squareNorm Y ≤ 2*(uMinus t/(2*q))^2*p+2*(-r/(2*q))^2*v := by
    nth_rw 1 [hY]
    exact squareNorm_lin_bound _ _ _ _
  have hplus : (uPlus t/2)^2 ≤ U^2/4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hup 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hminus : (uMinus t/(2*q))^2 ≤ V^2/4 := by
    have hh : |uMinus t/(2*q)| ≤ V/2 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*q)]
      apply (div_le_iff₀ (by positivity : 0 < 2*q)).mpr
      linarith only [hum]
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    nlinarith only [hh']
  have hr2 : (r/2)^2 ≤ L^2/4 := by
    have hh := pow_le_pow_left₀ hr.le hr' 2
    nlinarith only [hh]
  have hrq2 : (-r/(2*q))^2 ≤ L^2/4 := by
    have htmp : |-r/(2*q)| ≤ L/2 := by
      rw [abs_div,abs_neg,abs_of_pos hr,abs_of_pos (by positivity : 0 < 2*q)]
      apply (div_le_iff₀ (by positivity : 0 < 2*q)).mpr
      linarith only [hrL]
    have hh := pow_le_pow_left₀ (abs_nonneg _) htmp 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  let C := U^2+V^2+L^2+1
  have hC : 0 ≤ C := by unfold C; positivity
  have hxyp : squareNorm X+squareNorm Y ≤ C*(p+v) := by
    unfold C
    nlinarith only [hx,hy,mul_le_mul_of_nonneg_right hplus hp,
      mul_le_mul_of_nonneg_right hminus hp,mul_le_mul_of_nonneg_right hr2 hv,
      mul_le_mul_of_nonneg_right hrq2 hv,mul_nonneg (sq_nonneg U) hv,
      mul_nonneg (sq_nonneg V) hv,mul_nonneg (sq_nonneg L) hp,hp,hv,
      mul_nonneg (sq_nonneg U) hp,mul_nonneg (sq_nonneg V) hp]
  have hD : p+v ≤ 4*b*lowDamping b q r t X Y := by
    change p+v ≤ 4*b*(p/4+v/(4*b))
    have hEq : 4*b*(p/4+v/(4*b)) = b*p+v := by field_simp [hb0.ne'] <;> ring
    rw [hEq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hp]
  exact hxyp.trans ((mul_le_mul_of_nonneg_left hD hC).trans_eq (by unfold C; ring))

def highP (X Y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => X i+Y i
def highD (X Y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => X i-Y i
def highB (t : ℝ) (X Y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => highD X Y i-(t/2)*highP X Y i

def highDamping (b q r t : ℝ) (X Y : Fin 4 → ℝ) : ℝ :=
  q^2*squareNorm (highP X Y)/4+q^2*squareNorm (highB t X Y)/(4*b*r^2)

theorem high_damping_exact {b R τ q : ℝ} (hb : 0 < b) (hR : 0 < R)
    (t : ℝ) (X Y : Fin 4 → ℝ) :
    -(exponent b (frequency (1/R) τ) t
      (fun i => q*Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re =
      highDamping b q (Real.sqrt ((1/R)^2+τ^2)) t X Y := by
  rw [damping_eq]
  rw [show (fun i : Fin 4 => q*Real.sqrt R*X i+q*Real.sqrt R*Y i) =
      (fun i => (q*Real.sqrt R)*highP X Y i) by funext i; unfold highP; ring]
  rw [show (fun i : Fin 4 => uMinus t*(q*Real.sqrt R*X i)-
        uPlus t*(q*Real.sqrt R*Y i)) =
        (fun i => (q*Real.sqrt R)*highB t X Y i) by
      funext i
      unfold highB highD highP uMinus uPlus
      ring]
  rw [squareNorm_scale,squareNorm_scale,mul_pow,Real.sq_sqrt hR.le]
  unfold highDamping
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hb.ne',hR.ne',show (1/R)^2+τ^2 ≠ 0 by positivity] <;> ring

/-- Actual high-frequency damping controls q²|X+Y|² and |X−Y|²
with a q-independent constant, as required for angular localization. -/
theorem high_damping_coercive {b q r t T L : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hr : 0 < r)
    (hT : 0 ≤ T) (hL : 0 < L)
    (ht : |t| ≤ T*q) (hrL : r ≤ L*q) (X Y : Fin 4 → ℝ) :
    q^2*squareNorm (highP X Y)+squareNorm (highD X Y) ≤
      (4+2*T^2+8*b*L^2)*highDamping b q r t X Y := by
  let p := squareNorm (highP X Y)
  let v := squareNorm (highB t X Y)
  let d := highDamping b q r t X Y
  have hp : 0 ≤ p := squareNorm_nonneg _
  have hv : 0 ≤ v := squareNorm_nonneg _
  have hd : 0 ≤ d := by change 0 ≤ q^2*p/4+q^2*v/(4*b*r^2); positivity
  have hpD : q^2*p ≤ 4*d := by
    change q^2*p ≤ 4*(q^2*p/4+q^2*v/(4*b*r^2))
    linarith only [show 0 ≤ q^2*v/(4*b*r^2) by positivity]
  have hcoeff : 1/(4*b*L^2) ≤ q^2/(4*b*r^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := pow_le_pow_left₀ hr.le hrL 2
    rw [mul_pow] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*b by positivity)]
  have hvD : v ≤ 4*b*L^2*d := by
    have hh := mul_le_mul_of_nonneg_right hcoeff hv
    have hd' : (q^2/(4*b*r^2))*v ≤ d := by
      change _ ≤ q^2*p/4+q^2*v/(4*b*r^2)
      rw [show q^2/(4*b*r^2)*v=q^2*v/(4*b*r^2) by ring]
      linarith only [show 0 ≤ q^2*p/4 by positivity]
    have hh' : v/(4*b*L^2) ≤ d := by
      simpa [div_eq_mul_inv,mul_comm] using hh.trans hd'
    have := (div_le_iff₀ (by positivity : 0 < 4*b*L^2)).mp hh'
    linarith only [this]
  have hD : highD X Y = fun i => 1*highB t X Y i+(t/2)*highP X Y i := by
    funext i
    unfold highB
    ring
  have hD2 : squareNorm (highD X Y) ≤ 2*v+2*(t/2)^2*p := by
    nth_rw 1 [hD]
    simpa only [one_pow, mul_one] using
      squareNorm_lin_bound 1 (t/2) (highB t X Y) (highP X Y)
  have ht2 : t^2 ≤ T^2*q^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rwa [sq_abs,mul_pow] at hh
  have htP := mul_le_mul_of_nonneg_right ht2 hp
  have hpD' := mul_le_mul_of_nonneg_left hpD (sq_nonneg T)
  change q^2*p+squareNorm (highD X Y) ≤ (4+2*T^2+8*b*L^2)*d
  nlinarith only [hpD,hvD,hD2,htP,hpD']

/-- A concrete bound on the low/high normalization radius under the
actual dyadic frequency coordinate, with σ no larger than q. -/
theorem normalized_radius_bound {σ τ q z : ℝ} (hσ : 0 ≤ σ) (hσq : σ ≤ q)
    (hq : 0 < q) (hz : 0 < z) (hz' : z ≤ 2) (hτ : τ = q*z) :
    0 < Real.sqrt (σ^2+τ^2) ∧ Real.sqrt (σ^2+τ^2) ≤ 3*q := by
  have ht : 0 < τ := by rw [hτ]; positivity
  have ht' : τ ≤ 2*q := by rw [hτ]; nlinarith only [mul_le_mul_of_nonneg_left hz' hq.le]
  have hsq : σ^2+τ^2 ≤ (σ+τ)^2 := by nlinarith only [mul_nonneg hσ ht.le]
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩
  exact ⟨by positivity, hs.trans (by linarith only [hσq,ht'])⟩

theorem low_angular_guards {b σ τ q z t : ℝ} (hb : 1 ≤ b)
    (hσ : 0 ≤ σ) (hσq : σ ≤ q) (hq : 0 < q) (hq' : q ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 2) (hτ : τ = q*z)
    (ht : 0 ≤ t) (hγ : |gamma b τ t| ≤ 1) :
    |uMinus t| ≤ (8*b)*q ∧ |uPlus t| ≤ 2+8*b ∧
    Real.sqrt (σ^2+τ^2) ≤ 3*q := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have htau : 0 < τ := by rw [hτ]; positivity
  have htaumax : τ ≤ 2*q := by rw [hτ]; nlinarith only [mul_le_mul_of_nonneg_left hz' hq.le]
  have hτsq : τ^2 ≤ 4*q := by
    have hh := pow_le_pow_left₀ htau.le htaumax 2
    nlinarith only [hh,mul_nonneg hq.le (sub_nonneg.mpr hq')]
  have hEq : uMinus t*(1+t/2) = -(b*τ^2+2*b*τ*gamma b τ t) := by
    unfold uMinus
    nlinarith only [gamma_identity (t:=t) hb0.ne' htau.ne']
  have hEq' : |uMinus t| * (1+t/2) = |b*τ^2+2*b*τ*gamma b τ t| := by
    rw [← abs_of_nonneg (show 0 ≤ 1+t/2 by positivity),← abs_mul,hEq,abs_neg]
  have hu : |uMinus t| ≤ 8*b*q := by
    calc
      |uMinus t| ≤ |uMinus t| * (1+t/2) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      _ = |b*τ^2+2*b*τ*gamma b τ t| := hEq'
      _ ≤ |b*τ^2|+|2*b*τ*gamma b τ t| := abs_add_le _ _
      _ ≤ b*τ^2+2*b*τ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ b*τ^2),abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2*b*τ)]
        exact add_le_add le_rfl (mul_le_of_le_one_right (show 0 ≤ 2*b*τ by positivity) hγ)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hτsq hb0.le,
          mul_le_mul_of_nonneg_left htaumax (show 0 ≤ 2*b by positivity)]
  have hup : |uPlus t| ≤ 2+8*b := by
    rw [show uPlus t=2-uMinus t by unfold uPlus uMinus; ring,
      sub_eq_add_neg]
    calc
      |2+ -uMinus t| ≤ |(2:ℝ)|+|-uMinus t| := abs_add_le _ _
      _ ≤ 2+8*b := by
        rw [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        nlinarith only [hu,mul_le_mul_of_nonneg_left hq' (show 0 ≤ 8*b by positivity)]
  exact ⟨hu,hup,(normalized_radius_bound hσ hσq hq hz hz' hτ).2⟩

/-- The concrete low-frequency Cartesian normalization from the manuscript,
not an abstract coercivity assumption. -/
theorem low_actual_normalized_gaussian {b R τ q z t : ℝ} (hb : 1 ≤ b)
    (hR : 0 < R) (hσq : 1/R ≤ q) (hq : 0 < q) (hq' : q ≤ 1)
    (hz : 0 < z) (hz' : z ≤ 2) (hτ : τ = q*z)
    (ht : 0 ≤ t) (hγ : |gamma b τ t| ≤ 1) (X Y : Fin 4 → ℝ) :
    squareNorm X+squareNorm Y ≤
      (4*b*((2+8*b)^2+(8*b)^2+3^2+1)) *
      (-(exponent b (frequency (1/R) τ) t
        (fun i => Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨hum,hup,hrL⟩ := low_angular_guards hb (show 0 ≤ 1/R by positivity) hσq hq hq' hz hz' hτ ht hγ
  have hr := (normalized_radius_bound (show 0 ≤ 1/R by positivity) hσq hq hz hz' hτ).1
  rw [low_damping_exact hb0 hR]
  exact low_damping_coercive hb hq hq' hr (by positivity) (by positivity)
    (by norm_num) t hup hum hrL X Y

theorem high_angular_guards {b σ τ q z t : ℝ} (hb : 1 ≤ b)
    (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hq : 1 ≤ q)
    (hz : 0 < z) (hz' : z ≤ 2) (hτ : τ = q*z)
    (ht : |t-center b τ| ≤ 1/(16*b)) :
    |t| ≤ (7*b)*q ∧ Real.sqrt (σ^2+τ^2) ≤ 3*q := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have htau : 0 < τ := by rw [hτ]; positivity
  have htaumax : τ ≤ 2*q := by rw [hτ]; nlinarith only [mul_le_mul_of_nonneg_left hz' hq0.le]
  have hc := (center_bounds hb htau.le).2
  have hpos := (tube_square_error hb htau.le ht).1
  have hWidth : 1/(16*b) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hT : t ≤ center b τ+1 := by linarith only [(abs_le.mp (ht.trans hWidth)).2]
  have hT' : t ≤ 7*b*q := by
    have hmul := mul_le_mul_of_nonneg_left htaumax (show 0 ≤ 2*b by positivity)
    have hbq : b ≤ b*q := by
      nlinarith only [mul_nonneg hb0.le (sub_nonneg.mpr hq)]
    nlinarith only [hT,hc,hmul,hbq,hb]
  exact ⟨by simpa [abs_of_pos hpos] using hT',
    (normalized_radius_bound hσ (hσ'.trans hq) hq0 hz hz' hτ).2⟩

/-- The concrete high-frequency normalization with the true
four-dimensional kernel; the q² damping of X+Y is preserved. -/
theorem high_actual_normalized_gaussian {b R τ q z t : ℝ} (hb : 1 ≤ b)
    (hR : 1 ≤ R) (hq : 1 ≤ q) (hz : 0 < z) (hz' : z ≤ 2)
    (hτ : τ = q*z) (ht : |t-center b τ| ≤ 1/(16*b)) (X Y : Fin 4 → ℝ) :
    q^2*squareNorm (highP X Y)+squareNorm (highD X Y) ≤
      (4+2*(7*b)^2+8*b*3^2) *
      (-(exponent b (frequency (1/R) τ) t
        (fun i => q*Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hσ : 0 ≤ 1/R := by positivity
  have hσ' : 1/R ≤ 1 := (div_le_iff₀ hR0).mpr (by simpa using hR)
  obtain ⟨hT,hrL⟩ := high_angular_guards hb hσ hσ' hq hz hz' hτ ht
  have hr := (normalized_radius_bound hσ (hσ'.trans hq) hq0 hz hz' hτ).1
  rw [high_damping_exact hb0 hR0]
  exact high_damping_coercive hb0 hq0 hr (by positivity) (by norm_num) hT hrL X Y

#print axioms low_damping_exact
#print axioms low_damping_coercive
#print axioms high_damping_exact
#print axioms high_damping_coercive
#print axioms low_actual_normalized_gaussian
#print axioms high_actual_normalized_gaussian

end Wigner.Opposing.Tube
