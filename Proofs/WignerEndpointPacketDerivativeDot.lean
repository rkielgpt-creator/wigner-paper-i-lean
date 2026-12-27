module
public import WignerEndpointCutoffCoreDot
public import CarrierSchwartz
public import WignerEndpointWeightedContradictionDot

@[expose] public section

/-! Actual normalized Gaussian packet representatives, and explicit
polynomials of its first four derivatives. The finite modulation window
|momentum|≤2M is essential. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Oval
open scoped SchwartzMap
set_option maxHeartbeats 1600000

def endpointPacketDot (M x μ : ℝ) (hM : 0<M) : 𝓢(ℝ,ℂ) :=
  (((√(√(π/M)))⁻¹:ℝ):ℂ) • Flandrin.packetSchwartz (M/2) (by positivity)
    ((M*x:ℝ)+(μ:ℂ)*Complex.I)
    (-(M*x^2/2:ℝ)-(μ*x:ℝ)*Complex.I)

theorem endpointPacket_apply_dot (M x μ t : ℝ) (hM : 0<M) :
    endpointPacketDot M x μ hM t=
      (((√(√(π/M)))⁻¹:ℝ):ℂ)*
        Complex.exp (-(M:ℂ)*((t:ℂ)-x)^2/2+(μ:ℂ)*((t:ℂ)-x)*Complex.I) := by
  rw [endpointPacketDot]
  simp only [smul_apply, smul_eq_mul]
  congr 1
  change Flandrin.packetGaussian _ _ _ t=_
  unfold Flandrin.packetGaussian
  congr 1
  push_cast
  ring

theorem endpointPacket_toLp_dot (M x μ : ℝ) (hM : 0<M) :
    (endpointPacketDot M x μ hM).toLp 2 (volume : Measure ℝ) =
      centeredCarrier (endpointWidthDot M) x ((endpointWidthDot M)^2*μ) := by
  let σ := endpointWidthDot M
  have hσ : 0<σ := endpointWidth_pos_dot hM
  have hs : σ^2=1/M := endpointWidth_sq_dot hM
  let h := flatGaussian_memLp (pow_pos hσ 2) x (σ^2*μ)
  have he (t : ℝ) : endpointPacketDot M x μ hM t =
      (((√(√(π*σ^2)))⁻¹:ℝ):ℂ)*flatGaussian (σ^2) x (σ^2*μ) t := by
    rw [endpointPacket_apply_dot,flatGaussian,hs,show π*(1/M)=π/M by ring]
    congr 2
    push_cast
    have hMc := Complex.ofReal_ne_zero.mpr hM.ne'
    field_simp <;> ring
  have hn : (((√(√(π*σ^2)))⁻¹:ℝ):ℂ) • h.toLp _ =
      centeredCarrier σ x (σ^2*μ) := by
    simp [centeredCarrier,hσ,h,flatGaussianWave]
  rw [← hn]
  apply Lp.ext
  filter_upwards [(endpointPacketDot M x μ hM).coeFn_toLp (p:=2) (by norm_num)
    (volume : Measure ℝ), h.coeFn_toLp, Lp.coeFn_smul (((√(√(π*σ^2)))⁻¹:ℝ):ℂ) (h.toLp _)]
    with t ht ht' ht''
  rw [ht,ht'',Pi.smul_apply,ht',he,smul_eq_mul]

def endpointPacketSlopeDot (M x μ t : ℝ) : ℂ :=
  -(M:ℂ)*((t:ℂ)-x)+(μ:ℂ)*Complex.I

theorem endpointPacketSlope_deriv_dot (M x μ t : ℝ) :
    HasDerivAt (endpointPacketSlopeDot M x μ) (-(M:ℂ)) t := by
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  unfold endpointPacketSlopeDot
  simpa using ((ht.sub_const (x:ℂ)).const_mul (-(M:ℂ))).add_const ((μ:ℂ)*Complex.I)

theorem endpointPacket_deriv_dot (M x μ t : ℝ) (hM : 0<M) :
    HasDerivAt (⇑(endpointPacketDot M x μ hM))
      (endpointPacketSlopeDot M x μ t * endpointPacketDot M x μ hM t) t := by
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hz := ht.sub_const (x:ℂ)
  have hQ := (((hz.pow 2).const_mul (-(M:ℂ))).div_const 2).add
    ((hz.const_mul (μ:ℂ)).mul_const Complex.I)
  have he := hQ.cexp.const_mul (((√(√(π/M)))⁻¹:ℝ):ℂ)
  rw [funext (fun t=>endpointPacket_apply_dot M x μ t hM)]
  convert he using 1
  unfold endpointPacketSlopeDot
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

def endpointPacketPolynomialDot (M : ℝ) (z : ℂ) (j : ℕ) : ℂ :=
  match j with
  | 0 => 1
  | 1 => z
  | 2 => z^2-(M:ℂ)
  | 3 => z^3-3*(M:ℂ)*z
  | 4 => z^4-6*(M:ℂ)*z^2+3*(M:ℂ)^2
  | _ => 0

theorem endpointPacket_iterated_dot (M x μ : ℝ) (hM : 0<M) :
    ∀ j≤4,∀ t : ℝ,
      iteratedDeriv j (endpointPacketDot M x μ hM) t =
        endpointPacketPolynomialDot M (endpointPacketSlopeDot M x μ t) j*
          endpointPacketDot M x μ hM t := by
  let u := endpointPacketDot M x μ hM
  let a := endpointPacketSlopeDot M x μ
  have ha (t : ℝ) := endpointPacketSlope_deriv_dot M x μ t
  have hu (t : ℝ) := endpointPacket_deriv_dot M x μ t hM
  have h1 (t : ℝ) : iteratedDeriv 1 u t=a t*u t := by
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (hu t).deriv
  have h2 (t : ℝ) : iteratedDeriv 2 u t=(a t^2-(M:ℂ))*u t := by
    rw [iteratedDeriv_succ (n:=1),funext h1]
    refine ((ha t).mul (hu t)).deriv.trans ?_
    unfold a u
    ring
  have h3 (t : ℝ) : iteratedDeriv 3 u t=(a t^3-3*(M:ℂ)*a t)*u t := by
    rw [iteratedDeriv_succ (n:=2),funext h2]
    refine ((((ha t).pow 2).sub_const (M:ℂ)).mul (hu t)).deriv.trans ?_
    simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat]
    unfold a u
    ring
  have h4 (t : ℝ) : iteratedDeriv 4 u t=(a t^4-6*(M:ℂ)*a t^2+3*(M:ℂ)^2)*u t := by
    rw [iteratedDeriv_succ (n:=3),funext h3]
    refine ((((ha t).pow 3).sub ((ha t).const_mul (3*(M:ℂ)))).mul (hu t)).deriv.trans ?_
    simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat]
    unfold a u
    ring
  intro j hj t
  change iteratedDeriv j u t = endpointPacketPolynomialDot M (a t) j * u t
  interval_cases j
  · simp [endpointPacketPolynomialDot]
  · exact h1 t
  · exact h2 t
  · exact h3 t
  · exact h4 t

theorem endpointPacketNormalization_le_dot {M : ℝ} (hM : 1≤M) :
    (√(√(π/M)))⁻¹≤M := by
  have hp : 0<M := by linarith
  have hs : 0<√(√(π/M)) := by positivity
  rw [← one_div, div_le_iff₀ hs]
  apply (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) (by positivity)).mp
  rw [one_pow,mul_pow,sq_sqrt (sqrt_nonneg (π/M))]
  apply (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) (by positivity)).mp
  rw [one_pow,mul_pow,sq_sqrt (by positivity : 0≤π/M)]
  have h : 1≤M^3 := one_le_pow₀ hM
  have hh : 1≤π*M^3 := by
    exact (by simpa using h : 1≤1*M^3).trans
      (mul_le_mul_of_nonneg_right (by linarith [two_le_pi]) (by positivity))
  convert hh using 1
  field_simp <;> ring

theorem endpointPacket_norm_dot (M x μ t : ℝ) (hM : 0<M) :
    ‖endpointPacketDot M x μ hM t‖ =
      (√(√(π/M)))⁻¹*exp (-M*(t-x)^2/2) := by
  rw [endpointPacket_apply_dot,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),Complex.norm_exp]
  have he : -(M:ℂ)*((t:ℂ)-x)^2/2+(μ:ℂ)*((t:ℂ)-x)*Complex.I =
      ((-M*(t-x)^2/2:ℝ):ℂ) + ((μ*(t-x):ℝ):ℂ)*Complex.I := by push_cast <;> ring
  rw [he]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    mul_zero, zero_mul, sub_zero, add_zero]

theorem endpointPacket_derivative_bound_dot {M x μ : ℝ}
    (hM : 1≤M) (hμ : |μ|≤2*M) :
    ∀ j≤4,∀ t : ℝ, ‖iteratedDeriv j (endpointPacketDot M x μ (by linarith)) t‖≤
      50*M^5*(1+|t-x|)^4*exp (-M*(t-x)^2/2) := by
  intro j hj t
  have hM0 : 0 < M := by linarith
  let Z := M*(1+|t-x|)
  let z := endpointPacketSlopeDot M x μ t
  have hZ : 1≤Z := by unfold Z; nlinarith [mul_nonneg (abs_nonneg (t-x)) (by linarith : 0≤M)]
  have hMZ : M≤Z := by unfold Z; nlinarith [mul_nonneg (abs_nonneg (t-x)) (by linarith : 0≤M)]
  have hz : ‖z‖≤2*Z := by
    unfold z endpointPacketSlopeDot
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,
      ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Complex.norm_I,mul_one]
    simp only [Real.norm_eq_abs, abs_of_pos hM0]
    unfold Z
    nlinarith [mul_nonneg (abs_nonneg (t-x)) (by linarith : 0≤M)]
  have hpow (k : ℕ) (hk : k≤4) : Z^k≤Z^4 :=
    pow_le_pow_right₀ hZ hk
  have hpoly : ‖endpointPacketPolynomialDot M z j‖≤50*Z^4 := by
    have hMn : ‖(M:ℂ)‖=M := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    interval_cases j
    · simp [endpointPacketPolynomialDot]
      nlinarith only [hpow 0 (by omega)]
    · simp only [endpointPacketPolynomialDot]
      nlinarith [hpow 1 (by omega)]
    · simp only [endpointPacketPolynomialDot]
      calc
        _≤‖z^2‖+‖(M:ℂ)‖ := norm_sub_le _ _
        _≤(2*Z)^2+Z := by rw [norm_pow,hMn]; gcongr
        _≤_ := by nlinarith [hpow 1 (by omega),hpow 2 (by omega)]
    · simp only [endpointPacketPolynomialDot]
      calc
        _≤‖z^3‖+‖(3:ℂ)*(M:ℂ)*z‖ := norm_sub_le _ _
        _≤(2*Z)^3+3*Z*(2*Z) := by rw [norm_pow,norm_mul,norm_mul,hMn,Complex.norm_ofNat]; gcongr
        _≤_ := by nlinarith [hpow 2 (by omega),hpow 3 (by omega)]
    · simp only [endpointPacketPolynomialDot]
      calc
        _≤‖z^4-(6:ℂ)*(M:ℂ)*z^2‖+‖(3:ℂ)*(M:ℂ)^2‖ := norm_add_le _ _
        _≤‖z^4‖+‖(6:ℂ)*(M:ℂ)*z^2‖+‖(3:ℂ)*(M:ℂ)^2‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
        _≤(2*Z)^4+6*Z*(2*Z)^2+3*Z^2 := by
          simp only [norm_mul,norm_pow,hMn,Complex.norm_ofNat]
          gcongr
        _≤_ := by nlinarith [hpow 2 (by omega),hpow 3 (by omega)]
  rw [endpointPacket_iterated_dot M x μ (by linarith) j hj t,norm_mul,endpointPacket_norm_dot]
  calc
    _≤(50*Z^4)*(M*exp (-M*(t-x)^2/2)) := by
      apply mul_le_mul hpoly
      · exact mul_le_mul_of_nonneg_right (endpointPacketNormalization_le_dot hM) (exp_pos _).le
      · positivity
      · positivity
    _ = _ := by unfold Z; ring

#print axioms endpointPacket_apply_dot
#print axioms endpointPacket_toLp_dot
#print axioms endpointPacket_iterated_dot
#print axioms endpointPacket_norm_dot
#print axioms endpointPacket_derivative_bound_dot
end Wigner.NegativeCorrection
