module
public import WignerOpposingSeparatedActualChartDot
public import WignerOpposingSeparatedReciprocalDot
public import WignerOpposingSeparatedRectangleJetsDot

@[expose] public section

/-! Fixed compact chart guards for §6.6, including the inverse high
scale limiting boundary. Actual scalar, residual, detuning cutoff and
signed-root lower bounds are simultaneously valid on this compactum. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real Complex Metric
open scoped ContDiff

def separatedChartGuardDot (b z₀ g₀ E ρ : ℝ) : Set SeparatedAmplitudeChartDot :=
  {p | z₀≤p 4 ∧ -(1/4:ℝ)≤p 2 ∧ g₀≤|p 6| ∧ |p 1*p 3|≤p 4*g₀ ∧
    |p 0*(p 5*p 6)|≤p 4/(4*b) ∧
    |b*p 0*p 4*(p 5*p 6)|≤1/4 ∧ E≤(p 8)^2+(p 9)^2 ∧
    (|p 9|≤ρ*|p 8| ∨ |p 8|≤ρ*|p 9|)}

def separatedCompactChartDot (M b z₀ g₀ E ρ : ℝ) : Set SeparatedAmplitudeChartDot :=
  closedBall 0 M ∩ separatedChartGuardDot b z₀ g₀ E ρ

theorem separatedChartGuard_closed_dot (b z₀ g₀ E ρ : ℝ) :
    IsClosed (separatedChartGuardDot b z₀ g₀ E ρ) := by
  have h4 : Continuous (fun p : SeparatedAmplitudeChartDot => p 4) := by fun_prop
  have h2 : Continuous (fun p : SeparatedAmplitudeChartDot => p 2) := by fun_prop
  have h6 : Continuous (fun p : SeparatedAmplitudeChartDot => |p 6|) := by fun_prop
  have h13 : Continuous (fun p : SeparatedAmplitudeChartDot => |p 1*p 3|) := by fun_prop
  have h4g : Continuous (fun p : SeparatedAmplitudeChartDot => p 4*g₀) := by fun_prop
  have h056 : Continuous (fun p : SeparatedAmplitudeChartDot => |p 0*(p 5*p 6)|) := by fun_prop
  have h4b : Continuous (fun p : SeparatedAmplitudeChartDot => p 4/(4*b)) := by fun_prop
  have h0456 : Continuous (fun p : SeparatedAmplitudeChartDot => |b*p 0*p 4*(p 5*p 6)|) := by fun_prop
  have hXY : Continuous (fun p : SeparatedAmplitudeChartDot => (p 8)^2+(p 9)^2) := by fun_prop
  have hX : Continuous (fun p : SeparatedAmplitudeChartDot => |p 8|) := by fun_prop
  have hY : Continuous (fun p : SeparatedAmplitudeChartDot => |p 9|) := by fun_prop
  have hρX : Continuous (fun p : SeparatedAmplitudeChartDot => ρ*|p 8|) := by fun_prop
  have hρY : Continuous (fun p : SeparatedAmplitudeChartDot => ρ*|p 9|) := by fun_prop
  exact (isClosed_le continuous_const h4).inter
    ((isClosed_le continuous_const h2).inter ((isClosed_le continuous_const h6).inter
      ((isClosed_le h13 h4g).inter ((isClosed_le h056 h4b).inter
        ((isClosed_le h0456 continuous_const).inter ((isClosed_le continuous_const hXY).inter
          ((isClosed_le hY hρX).union (isClosed_le hX hρY))))))))

theorem separatedCompactChart_compact_dot (M b z₀ g₀ E ρ : ℝ) :
    IsCompact (separatedCompactChartDot M b z₀ g₀ E ρ) :=
  (isCompact_closedBall _ _).inter_right (separatedChartGuard_closed_dot b z₀ g₀ E ρ)

theorem separatedChartGuard_residual_dot {b z₀ g₀ E ρ : ℝ} (hb : 1 ≤ b)
    (hz₀ : 0 < z₀) {p : SeparatedAmplitudeChartDot}
    (hp : p ∈ separatedChartGuardDot b z₀ g₀ E ρ) :
    p∈separatedResidualDomainDot b := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨hz,hσ,hg,hdet,hγ,hsmall,hE,hRatio⟩ := hp
  have hzp : 0 < p 4 := hz₀.trans_le hz
  have h1 := (abs_le.mp hsmall).1
  have h2 := (abs_le.mp hγ).1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0≤2*b*p 4 by positivity)
  have hEq : (2*b*p 4)*(-(p 4/(4*b)))=-(p 4)^2/2 := by
    field_simp [hb0.ne']; ring
  rw [hEq] at h3
  have hl : 0 < lowRad b (separatedBandPointDot p) := by
    unfold lowRad separatedBandPointDot
    nlinarith only [h1,mul_nonneg hb0.le (mul_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 4)))]
  have hh : 0 < highRad b (separatedBandPointDot p) := by
    unfold highRad separatedBandPointDot
    nlinarith only [h3,hb,mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (p 4)),
      sq_nonneg (p 0),sq_pos_of_pos hzp]
  refine ⟨hzp,hl,?_,hh,?_⟩
  · unfold lowDen
    have hR : 0 ≤ lowRoot b (separatedBandPointDot p) := Real.sqrt_nonneg _
    change 0 < lowRoot b (separatedBandPointDot p)+1+b*p 0*p 4*(p 5*p 6)
    linarith only [h1,hR]
  · unfold highDen
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by change 0 < Real.sqrt b*p 4; positivity)

theorem separatedChartGuard_scalar_dot {e z₀ g₀ E ρ : ℝ} (hz₀ : 0 < z₀)
    (hg₀ : 0 < g₀) {p : SeparatedAmplitudeChartDot}
    (hp : p∈separatedChartGuardDot (shearB e) z₀ g₀ E ρ) :
    p∈separatedScalarDomainDot e := by
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hR := separatedChartGuard_residual_dot hb hz₀ hp
  obtain ⟨hz,hσ,hg,hdet,hγ,hsmall,hE,hRatio⟩ := hp
  have hzp : 0 < p 4 := hz₀.trans_le hz
  have hD : separatedNormalizedDenDot e (p 0) (p 1) (p 4) (p 5*p 6) ≠ 0 := by
    have hL := separatedNormalizedDen_real_lower_dot hzp hγ (e:=e) (a:=p 1)
    intro h0
    rw [h0,Complex.zero_re] at hL
    nlinarith [sq_pos_of_pos hzp]
  have hF : frequency (p 1) (p 4) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [frequency] at hi
    linarith
  have hZ : separatedDetuningDenDot (p 1) (p 3) (p 4) (p 6) ≠ 0 := by
    have hL := separatedDetuningDen_norm_lower_dot hzp hg₀ hg hdet
    intro h0
    rw [h0,norm_zero] at hL
    exact (not_le_of_gt (mul_pos hzp hg₀)) hL
  exact ⟨(show separatedBandPointDot p∈normalizedDomain b from hR).2.2.2.1,
    separatedNormalizedDelta_slit_extended_dot hb hσ hzp,hD,hF,hZ⟩

theorem separatedChartGuard_decay_dot {b z₀ g₀ E ρ : ℝ} (hb : 1 ≤ b)
    (hz₀ : 0 < z₀) (hρ : 0≤ρ) (hρ' : ρ≤1/4) {p : SeparatedAmplitudeChartDot}
    (hp : p∈separatedChartGuardDot b z₀ g₀ E ρ) :
    (separatedResidualChartDot b p).re ≤ -E/8 := by
  obtain ⟨hz,hσ,hg,hdet,hγ,hsmall,hE,hRatio⟩ := hp
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hzp : 0 < p 4 := hz₀.trans_le hz
  have hd : 0 < scaledDen (p 1) (separatedBandPointDot p) := by
    unfold scaledDen separatedBandPointDot
    positivity
  exact separatedHigh_residual_decay_dot hb0 hd hρ hρ' hE hRatio (p 10)

theorem separatedChartGuard_cutoff_dot {b z₀ g₀ E ρ : ℝ} (hb : 1 ≤ b)
    (hz₀ : 0 < z₀) (hg₀ : 0 < g₀) {p : SeparatedAmplitudeChartDot}
    (hp : p∈separatedChartGuardDot b z₀ g₀ E ρ) :
    p∈separatedNormalizedCutoffDomainDot b :=
  ⟨separatedChartGuard_residual_dot hb hz₀ hp,
    abs_pos.mp (hg₀.trans_le hp.2.2.1)⟩

/-- Angular exponent inserted after g IBP only. Its real part vanishes
on the entire signed-root chart. -/
def separatedAngularExponentDot (p : SeparatedAmplitudeChartDot) : ℂ :=
  (((p 6*p 8*p 9*Real.cos (p 10)):ℝ):ℂ)*Complex.I

theorem separatedAngularExponent_smooth_dot :
    ContDiff ℝ ∞ separatedAngularExponentDot := by
  unfold separatedAngularExponentDot
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => p 6*p 8*p 9*Real.cos (p 10)))).mul contDiff_const

theorem separatedAngularExponent_re_dot (p : SeparatedAmplitudeChartDot) :
    (separatedAngularExponentDot p).re=0 := by
  simp [separatedAngularExponentDot,Complex.mul_re]

/-- Actual reciprocal on the 11-parameter chart. Positive replacement
of z is exact on z≥z₀ and provides a globally smooth function for all
g, including away from the compact amplitude support. -/
def separatedReciprocalPointDot (z₀ : ℝ) (p : SeparatedAmplitudeChartDot) :
    SeparatedRootPointDot :=
  ![p 0/separatedPositiveReplacementDot (z₀/2) (p 4),p 5,p 6,p 8,p 9,p 10]

def separatedAmplitudeReciprocalDot (b τ₀ z₀ E : ℝ) (p : SeparatedAmplitudeChartDot) : ℂ :=
  separatedReciprocalDot b (separatedSlopeLowerDot τ₀*E/4) (separatedReciprocalPointDot z₀ p)

theorem separatedReciprocalPoint_smooth_dot {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ContDiff ℝ ∞ (separatedReciprocalPointDot z₀) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · have hD : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      separatedPositiveReplacementDot (z₀/2) (p 4)) :=
      (separatedPositiveReplacement_smooth_dot _).comp (by fun_prop)
    have hN : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => p 0) := by fun_prop
    exact hN.div hD (fun p => ne_of_gt ((by positivity : 0 < z₀/2).trans_le
      (separatedPositiveReplacement_ge_dot (by positivity : 0 < z₀/2) _)))
  all_goals
    simp [separatedReciprocalPointDot]
    fun_prop

theorem separatedAmplitudeReciprocal_smooth_dot {b τ₀ z₀ E : ℝ}
    (hb : 0 < b) (hz₀ : 0 < z₀) (hD : 0 < separatedSlopeLowerDot τ₀*E/4) :
    ContDiff ℝ ∞ (separatedAmplitudeReciprocalDot b τ₀ z₀ E) :=
  (separatedReciprocal_smooth_dot hb hD).comp (separatedReciprocalPoint_smooth_dot hz₀)

theorem separatedAmplitudeReciprocal_actual_dot {b τ₀ z₀ E ρ q : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hz₀ : 0 < z₀) (hE : 0 < E)
    (hρ : 0≤ρ) (hρ' : ρ≤separatedSlopeLowerDot τ₀/2) (hq : 0<q)
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (hz : z₀≤p 4)
    (hτ : τ₀≤q*p 4) (hγ : |p 5*p 6|≤(q*p 4)/4)
    (hXY : E≤(p 8)^2+(p 9)^2)
    (hRatio : |p 9|≤ρ*|p 8| ∨ |p 8|≤ρ*|p 9|) :
    separatedAmplitudeReciprocalDot b τ₀ z₀ E p*
      (separatedRootBracketDot (angularT b (q*p 4) (p 5*p 6))
        (p 8) (p 9) (p 10):ℂ)=1 := by
  have hzpos : 0 < p 4 := hz₀.trans_le hz
  have h := separatedRootBracket_uniform_dot hb hτ₀ hτ hγ hρ hρ' hE hXY hRatio (p 10)
  let P := separatedReciprocalPointDot z₀ p
  have hP : P 0=1/(q*p 4) := by
    simp only [P,separatedReciprocalPointDot,Matrix.cons_val_zero]
    rw [separatedPositiveReplacement_eq_dot (by positivity : 0<z₀/2) (by linarith),h0]
    field_simp [hq.ne',hzpos.ne']
  have hD : 0 < separatedSlopeLowerDot τ₀*E/4 := by linarith only [h.1]
  have hD' : 2*(separatedSlopeLowerDot τ₀*E/4) ≤
      separatedRootBracketDot (angularT b (q*p 4) (P 1*P 2)) (P 3) (P 4) (P 5) := by
    change 2*(separatedSlopeLowerDot τ₀*E/4) ≤
      separatedRootBracketDot (angularT b (q*p 4) (p 5*p 6)) (p 8) (p 9) (p 10)
    linarith only [h.2]
  exact separatedReciprocal_actual_dot (zero_lt_one.trans_le hb) hD
    (mul_pos hq hzpos) P hP hγ hD'

#print axioms separatedChartGuard_closed_dot
#print axioms separatedCompactChart_compact_dot
#print axioms separatedChartGuard_residual_dot
#print axioms separatedChartGuard_scalar_dot
#print axioms separatedChartGuard_decay_dot
#print axioms separatedChartGuard_cutoff_dot
#print axioms separatedAngularExponent_smooth_dot
#print axioms separatedAngularExponent_re_dot
#print axioms separatedReciprocalPoint_smooth_dot
#print axioms separatedAmplitudeReciprocal_smooth_dot
#print axioms separatedAmplitudeReciprocal_actual_dot

end Wigner.Opposing.Tube
