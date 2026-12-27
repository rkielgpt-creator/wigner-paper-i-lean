module
public import WignerEndpointPacketDerivativeDot
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Uniform finite Schwartz estimates for the literal cutoff packets and
their cross-pairing errors. Constants depend only on center range and
fixed cutoff neighborhood, not on modulation or packet centers. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped SchwartzMap
set_option maxHeartbeats 1200000

theorem endpointGaussianPolynomial_bound_dot (k : ℕ) {L : ℝ} (hL : 0≤L) :
    ∀ i≤k,∀ x t : ℝ, |x|≤L →
      |t|^i*(1+|t-x|)^4*exp (-(t-x)^2/4)≤
        exp ((k:ℝ)*L+((k:ℝ)+4)^2) := by
  intro i hi x t hx
  let s := |t-x|
  have hs : 0≤s := abs_nonneg _
  have ht : |t|≤s+L := by
    have h := abs_add_le (t-x) x
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add le_rfl hx)
  have hp : |t|^i≤exp ((k:ℝ)*(s+L)) := by
    have h := (pow_le_pow_left₀ (abs_nonneg t)
      (show |t|≤exp |t| by linarith [add_one_le_exp |t|]) i)
    rw [← exp_natCast_mul] at h
    refine h.trans (exp_le_exp.mpr ?_)
    have hi' : (i:ℝ)≤k := by exact_mod_cast hi
    exact mul_le_mul hi' ht (abs_nonneg _) (by positivity)
  have hq : (1+s)^4≤exp (4*s) := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1+s) (show 1+s ≤ exp s by linarith [add_one_le_exp s]) 4
    rw [← exp_natCast_mul] at h
    convert h using 1 <;> norm_num <;> ring
  have hsq : -(t-x)^2/4+((k:ℝ)+4)*s≤((k:ℝ)+4)^2 := by
    have h := sq_nonneg (s/2-((k:ℝ)+4))
    have he : s^2=(t-x)^2 := sq_abs _
    nlinarith only [h,he]
  calc
    _≤exp ((k:ℝ)*(s+L))*exp (4*s)*exp (-(t-x)^2/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) (by positivity)
    _≤_ := by rw [← exp_add,← exp_add]; exact exp_le_exp.mpr (by linarith)

theorem endpointPacketWaveSize_uniform_dot (L : ℝ) (hL : 0≤L) :
    ∃ C : ℝ,0≤C ∧ ∀ M x μ : ℝ,(hM : 1≤M) → |x|≤L → |μ|≤2*M →
      endpointWaveSizeDot (endpointPacketDot M x μ (by linarith))≤C*M^5 := by
  obtain ⟨k,C,hC,hbound⟩ := endpointWaveSize_from_pointwise_dot
  let K := exp (((k+4:Nat):ℝ)*L+(((k+4:Nat):ℝ)+4)^2)
  refine ⟨C*50*K,by positivity,?_⟩
  intro M x μ hM hx hμ
  have hM0 : 0 < M := by linarith
  refine (hbound (endpointPacketDot M x μ hM0) (50*M^5*K) (by positivity) ?_).trans_eq (by ring)
  intro i hi j hj t
  have hp := endpointPacket_derivative_bound_dot (x:=x) hM hμ j hj t
  have htail : exp (-M*(t-x)^2/2)≤exp (-(t-x)^2/4) := by
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg (t-x))]
  calc
    _≤|t|^i*(50*M^5*(1+|t-x|)^4*exp (-M*(t-x)^2/2)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _≤50*M^5*(|t|^i*(1+|t-x|)^4*exp (-(t-x)^2/4)) := by
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 50*M^5*(1+|t-x|)^4))
        (by positivity : 0 ≤ |t|^i)).trans_eq (by ring)
    _≤_ := mul_le_mul_of_nonneg_left (endpointGaussianPolynomial_bound_dot (k+4) hL i hi x t hx)
      (by positivity)

theorem endpointCutErrorWaveSize_uniform_dot (χ : 𝓢(ℝ,ℂ)) (L r : ℝ) (hL : 0≤L) (hr : 0<r) :
    ∃ C : ℝ,0≤C ∧ ∀ M x μ : ℝ,(hM : 1≤M) → |x|≤L → |μ|≤2*M →
      (∀ t,|t-x|<r → χ t=1) →
      endpointWaveSizeDot (endpointCutPacketDot χ (endpointPacketDot M x μ (by linarith))-
        endpointPacketDot M x μ (by linarith))≤C*M^5*exp (-r^2*M/4) := by
  obtain ⟨k,C,hC,hbound⟩ := endpointWaveSize_from_pointwise_dot
  obtain ⟨A,hA,hχder⟩ := endpointCutMultiplier_bound_dot χ
  let K := exp (((k+4:Nat):ℝ)*L+(((k+4:Nat):ℝ)+4)^2)
  have hA0 : 0 ≤ A := by linarith
  refine ⟨C*16*A*50*K,by positivity,?_⟩
  intro M x μ hM hx hμ hχ
  let u := endpointPacketDot M x μ (by linarith)
  have hc := endpointCutPacket_derivative_bound_dot χ u hA (K:=50) (by norm_num) hM hr hχ
    hχder (endpointPacket_derivative_bound_dot hM hμ)
  have hM0 : 0 < M := by linarith
  refine (hbound (endpointCutPacketDot χ u-u) (16*A*50*M^5*exp (-r^2*M/4)*K)
    (by positivity) ?_).trans_eq (by ring)
  intro i hi j hj t
  calc
    _≤|t|^i*(16*A*50*M^5*(1+|t-x|)^4*exp (-r^2*M/4)*exp (-(t-x)^2/4)) :=
      mul_le_mul_of_nonneg_left (hc j hj t) (by positivity)
    _=16*A*50*M^5*exp (-r^2*M/4)*(|t|^i*(1+|t-x|)^4*exp (-(t-x)^2/4)) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (endpointGaussianPolynomial_bound_dot (k+4) hL i hi x t hx)
      (by positivity)

/-- A fixed cutoff gives exponentially small error on the actual form,
uniformly in every region and in the bounded modulation window. -/
theorem endpointCutPair_decay_dot (χ : 𝓢(ℝ,ℂ)) (L r : ℝ) (hL : 0≤L) (hr : 0<r) :
    ∀ᶠ M : ℝ in atTop,∀ (hM : 1≤M) (x y μ ν : ℝ),
      |x|≤L → |y|≤L → |μ|≤2*M → |ν|≤2*M →
      (∀ t,|t-x|<r → χ t=1) → (∀ t,|t-y|<r → χ t=1) →
      ∀ S : Set ℂ,
      ‖endpointRegionFormDot S (endpointCutPacketDot χ (endpointPacketDot M x μ (by linarith)))
        (endpointCutPacketDot χ (endpointPacketDot M y ν (by linarith))) -
       endpointRegionFormDot S (endpointPacketDot M x μ (by linarith))
        (endpointPacketDot M y ν (by linarith))‖≤exp (-r^2*M/8) := by
  obtain ⟨A,hA,hraw⟩ := endpointPacketWaveSize_uniform_dot L hL
  obtain ⟨E,hE,herr⟩ := endpointCutErrorWaveSize_uniform_dot χ L r hL hr
  let C := endpointRegionalBoundConstantDot
  let c := r^2/8
  let K := C*(2*A*E+E^2)
  have hC : 0 ≤ C := endpointRegionalBoundConstant_nonneg_dot
  have hc : 0<c := by unfold c; positivity
  have hK : 0≤K := by unfold K; positivity
  have hlim : Tendsto (fun M : ℝ => K*M^10*exp (-c*M)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, mul_zero, mul_assoc] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(10:ℕ)) c hc).const_mul K
  filter_upwards [eventually_ge_atTop (1:ℝ),hlim.eventually (gt_mem_nhds zero_lt_one)]
    with M hM hsmall
  intro hM' x y μ ν hx hy hμ hν hχx hχy S
  let u := endpointPacketDot M x μ (by linarith)
  let v := endpointPacketDot M y ν (by linarith)
  let e := endpointCutPacketDot χ u-u
  let f := endpointCutPacketDot χ v-v
  let B := endpointRegionFormDot S
  have hue : endpointCutPacketDot χ u=e+u := by unfold e; abel
  have hvf : endpointCutPacketDot χ v=f+v := by unfold f; abel
  have hsplit : B (endpointCutPacketDot χ u) (endpointCutPacketDot χ v)-B u v =
      B e f+B e v+B u f := by
    rw [hue,hvf,map_add B,LinearMap.add_apply,map_add,map_add]
    ring
  have hEu := herr M x μ hM hx hμ hχx
  have hEv := herr M y ν hM hy hν hχy
  have hU := hraw M x μ hM hx hμ
  have hV := hraw M y ν hM hy hν
  have hM0 : 0 < M := by linarith
  have hd : exp (-r^2*M/4)≤1 := exp_le_one_iff.mpr (by
    rw [neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity))
  change endpointWaveSizeDot e ≤ E*M^5*exp (-r^2*M/4) at hEu
  change endpointWaveSizeDot f ≤ E*M^5*exp (-r^2*M/4) at hEv
  change endpointWaveSizeDot u ≤ A*M^5 at hU
  change endpointWaveSizeDot v ≤ A*M^5 at hV
  have hfn := endpointWaveSize_nonneg_dot f
  have hvn := endpointWaveSize_nonneg_dot v
  change ‖B (endpointCutPacketDot χ u) (endpointCutPacketDot χ v)-B u v‖≤_
  rw [hsplit]
  have hb1 := endpointRegionForm_bound_dot S e f
  have hb2 := endpointRegionForm_bound_dot S e v
  have hb3 := endpointRegionForm_bound_dot S u f
  calc
    _≤‖B e f‖+‖B e v‖+‖B u f‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ C*(E*M^5*exp (-r^2*M/4))*(E*M^5*exp (-r^2*M/4))+
         C*(E*M^5*exp (-r^2*M/4))*(A*M^5)+
         C*(A*M^5)*(E*M^5*exp (-r^2*M/4)) := by
      apply add_le_add
      · apply add_le_add
        · exact hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEu hC) hEv hfn (by positivity))
        · exact hb2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEu hC) hV hvn (by positivity))
      · exact hb3.trans (mul_le_mul (mul_le_mul_of_nonneg_left hU hC) hEv hfn (by positivity))
    _≤K*M^10*exp (-r^2*M/4) := by
      have h := mul_le_mul_of_nonneg_left hd (exp_pos (-r^2*M/4)).le
      unfold K
      linarith only [mul_le_mul_of_nonneg_left h (show 0≤C*E^2*M^10 by positivity)]
    _=(K*M^10*exp (-c*M))*exp (-c*M) := by
      rw [mul_assoc (K*M^10),← exp_add]
      congr 2
      unfold c
      ring
    _≤exp (-c*M) := mul_le_of_le_one_left (exp_pos _).le hsmall.le
    _=_ := by rw [show -c*M = -r^2*M/8 by unfold c; ring]

#print axioms endpointGaussianPolynomial_bound_dot
#print axioms endpointPacketWaveSize_uniform_dot
#print axioms endpointCutErrorWaveSize_uniform_dot
#print axioms endpointCutPair_decay_dot
end Wigner.NegativeCorrection
