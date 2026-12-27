module
public import WignerOpposingSeparatedLiteralAmplitudeDot
public import WignerOpposingSeparatedGPhaseDot
public import WignerOpposingSeparatedIBPPolyDot
public import WignerOpposingSeparatedIBPDot

@[expose] public section

/-! Literal full g integration in the actual eleven-parameter chart.
All high-frequency radial phases remain in the differentiated phase;
only after IBP may they be used as unitary radial multipliers. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set MeasureTheory Filter
open scoped Interval ContDiff

def separatedAmplitudeLineDot (p : SeparatedAmplitudeChartDot) (g : ℝ) :
    SeparatedAmplitudeChartDot := p+g•separatedGVectorDot

theorem separatedAmplitudeLine_coordinate_dot (p : SeparatedAmplitudeChartDot)
    (g : ℝ) (i : Fin 11) (hi : i≠6) : separatedAmplitudeLineDot p g i=p i := by
  simp [separatedAmplitudeLineDot,separatedGVectorDot,hi]

theorem separatedAmplitudeLine_g_dot (p : SeparatedAmplitudeChartDot)
    (g : ℝ) (hp : p 6=0) : separatedAmplitudeLineDot p g 6=g := by
  simp [separatedAmplitudeLineDot,separatedGVectorDot,hp]

def separatedPhysicalPhaseLineDot (b q R : ℝ) (p : SeparatedAmplitudeChartDot) (n g : ℝ) : ℝ :=
  separatedRootPhaseDot b (q*p 4) R (R*q^2) (p 5) (p 8) (p 9) (p 10) n g

def separatedPhysicalBracketLineDot (b q : ℝ) (p : SeparatedAmplitudeChartDot) (g : ℝ) : ℝ :=
  separatedRootBracketDot (angularT b (q*p 4) (p 5*g)) (p 8) (p 9) (p 10)

theorem separatedPhysicalPhaseLine_derivative_dot {b q R τ₀ : ℝ}
    (hb : 1≤b) (hτ₀ : 0<τ₀) (p : SeparatedAmplitudeChartDot)
    (hτ : τ₀≤q*p 4) (n g : ℝ) (hγ : |p 5*g|≤(q*p 4)/4) :
    HasDerivAt (separatedPhysicalPhaseLineDot b q R p n)
      ((R*q^2*p 5)*separatedPhysicalBracketLineDot b q p g) g :=
  separatedRootPhase_g_derivative_dot (by linarith : b≠0)
    (ne_of_gt (hτ₀.trans_le hτ)) (separatedT_lower_dot hb hτ₀ hτ hγ).2.2

theorem separatedPhysicalReciprocalLine_dot {b q τ₀ z₀ E ρ : ℝ}
    (hb : 1≤b) (hq : 0<q) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hE : 0<E)
    (hρ : 0≤ρ) (hρ' : ρ≤separatedSlopeLowerDot τ₀/2)
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (h6 : p 6=0)
    (hz : z₀≤p 4) (hτ : τ₀≤q*p 4)
    (hXY : E≤(p 8)^2+(p 9)^2)
    (hRatio : |p 9|≤ρ*|p 8| ∨ |p 8|≤ρ*|p 9|)
    (g : ℝ) (hγ : |p 5*g|≤(q*p 4)/4) :
    separatedAmplitudeReciprocalDot b τ₀ z₀ E (separatedAmplitudeLineDot p g) *
      (separatedPhysicalBracketLineDot b q p g:ℂ)=1 := by
  let P := separatedAmplitudeLineDot p g
  have hP0 : P 0=p 0 := separatedAmplitudeLine_coordinate_dot p g 0 (by decide)
  have hP4 : P 4=p 4 := separatedAmplitudeLine_coordinate_dot p g 4 (by decide)
  have hP5 : P 5=p 5 := separatedAmplitudeLine_coordinate_dot p g 5 (by decide)
  have hP6 : P 6=g := separatedAmplitudeLine_g_dot p g h6
  have hP8 : P 8=p 8 := separatedAmplitudeLine_coordinate_dot p g 8 (by decide)
  have hP9 : P 9=p 9 := separatedAmplitudeLine_coordinate_dot p g 9 (by decide)
  have hP10 : P 10=p 10 := separatedAmplitudeLine_coordinate_dot p g 10 (by decide)
  have hh := separatedAmplitudeReciprocal_actual_dot hb hτ₀ hz₀ hE hρ hρ' hq P
    (hP0.trans h0) (hP4.symm ▸ hz) (by simpa only [hP4] using hτ)
    (by simpa only [hP4,hP5,hP6] using hγ)
    (by simpa only [hP8,hP9] using hXY)
    (by simpa only [hP8,hP9] using hRatio)
  simpa only [hP4,hP5,hP6,hP8,hP9,hP10,separatedPhysicalBracketLineDot] using hh

/-- Exact full oscillatory identity through N arbitrary g integrations
with actual reciprocal and actual Gaussian B exp(q²H). The recurrence
on the right is the already proved multivariable polynomial family. -/
theorem separatedPhysical_g_ibp_identity_dot {b q R τ₀ z₀ E ρ a c : ℝ}
    (hb : 1≤b) (hq : 0<q) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hE : 0<E)
    (hd : 0<separatedSlopeLowerDot τ₀*E/4)
    (hρ : 0≤ρ) (hρ' : ρ≤separatedSlopeLowerDot τ₀/2)
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (h6 : p 6=0)
    (hz : z₀≤p 4) (hτ : τ₀≤q*p 4)
    (hXY : E≤(p 8)^2+(p 9)^2)
    (hRatio : |p 9|≤ρ*|p 8| ∨ |p 8|≤ρ*|p 9|)
    (hγ : ∀ g∈[[a,c]], |p 5*g|≤(q*p 4)/4)
    {B H : SeparatedAmplitudeChartDot→ℂ} (hB : ContDiff ℝ ∞ B)
    (hH : ContDiff ℝ ∞ H) {S : Set SeparatedAmplitudeChartDot}
    (hS : IsClosed S) (hSupp : ∀ w∉S,B w=0)
    (ha : separatedAmplitudeLineDot p a∉S) (hc : separatedAmplitudeLineDot p c∉S)
    (n : ℝ) (N : ℕ) :
    ((((R*q^2*p 5:ℝ):ℂ))*Complex.I)^N *
      (∫ g in a..c,
        B (separatedAmplitudeLineDot p g)*Complex.exp (((q^2:ℝ):ℂ)*H (separatedAmplitudeLineDot p g))*
          Flandrin.OpposingCutoff.wave (separatedPhysicalPhaseLineDot b q R p n g)) =
      (-1:ℂ)^N*(∫ g in a..c,
        separatedGIBPFamilyDot (separatedAmplitudeReciprocalDot b τ₀ z₀ E) H B (q^2)
          separatedGVectorDot N (separatedAmplitudeLineDot p g)*
          Flandrin.OpposingCutoff.wave (separatedPhysicalPhaseLineDot b q R p n g)) := by
  let r := separatedAmplitudeReciprocalDot b τ₀ z₀ E
  let L := R*q^2*p 5
  let θ := separatedPhysicalPhaseLineDot b q R p n
  let D := separatedPhysicalBracketLineDot b q p
  let P := separatedAmplitudeLineDot p
  let A (g : ℝ) := B (P g)*Complex.exp (((q^2:ℝ):ℂ)*H (P g))
  let E₁ (g : ℝ) := Flandrin.OpposingCutoff.wave (θ g)
  let E₂ (g : ℝ) := E₁ g*((L*D g:ℝ):ℂ)*Complex.I
  let S' := P ⁻¹' S
  have hr : ContDiff ℝ ∞ r :=
    separatedAmplitudeReciprocal_smooth_dot (zero_lt_one.trans_le hb) hz₀ hd
  have hP : ContDiff ℝ ∞ P := by unfold P separatedAmplitudeLineDot; fun_prop
  have hS' : IsClosed S' := hS.preimage hP.continuous
  have hA : ContDiff ℝ ∞ A := (hB.comp hP).mul ((contDiff_const.mul (hH.comp hP)).cexp)
  have hA0 (g : ℝ) (hg : g∉S') : A g=0 := by
    unfold A
    rw [hSupp (P g) hg,zero_mul]
  have hR : ContDiff ℝ ∞ (r ∘ P) := hr.comp hP
  have hD (g : ℝ) (hg : g∈[[a,c]]) : (r (P g))*(D g:ℂ)=1 :=
    separatedPhysicalReciprocalLine_dot hb hq hτ₀ hz₀ hE hρ hρ' p h0 h6 hz hτ hXY hRatio g (hγ g hg)
  have hθ (g : ℝ) (hg : g∈[[a,c]]) : HasDerivAt θ (L*D g) g :=
    separatedPhysicalPhaseLine_derivative_dot hb hτ₀ p hτ n g (hγ g hg)
  have hE₁ (g : ℝ) (hg : g∈[[a,c]]) : HasDerivAt E₁ (E₂ g) g := by
    unfold E₁ E₂ Flandrin.OpposingCutoff.wave
    convert ((hθ g hg).ofReal_comp.mul_const Complex.I).cexp using 1;
      simp [E₁,Flandrin.OpposingCutoff.wave,mul_comm]; ring
  have hv0 (g : ℝ) (hg : g∈[[a,c]]) : r (P g)≠0 := by
    intro h; simpa [h] using hD g hg
  have hi (g : ℝ) (hg : g∈[[a,c]]) : D g=((r (P g))⁻¹).re := by
    have hh : (D g:ℂ)=(r (P g))⁻¹ := by
      calc
        _ = (r (P g))⁻¹*(r (P g)*(D g:ℂ)) := by
          rw [←mul_assoc,inv_mul_cancel₀ (hv0 g hg),one_mul]
        _ = _ := by rw [hD g hg,mul_one]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hh
  have hDc : ContinuousOn D [[a,c]] :=
    (Complex.continuous_re.comp_continuousOn (hR.continuous.continuousOn.inv₀ hv0)).congr hi
  have hθc : ContinuousOn θ [[a,c]] := fun g hg => (hθ g hg).continuousAt.continuousWithinAt
  have hE₂c : ContinuousOn E₂ [[a,c]] :=
    ((Flandrin.OpposingCutoff.wave_continuous.comp_continuousOn hθc).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hDc))).mul continuousOn_const
  have hstep (g : ℝ) (hg : g∈[[a,c]]) : (r∘P) g*E₂ g=(L:ℂ)*Complex.I*E₁ g := by
    unfold E₂
    simp only [Function.comp_apply]
    push_cast
    calc
      _ = (r (P g)*(D g:ℂ))*((L:ℂ)*Complex.I*E₁ g) := by ring
      _ = _ := by rw [hD g hg,one_mul]
  have hh := ibpAux_identity hS' ha hc hA0 hR hA hE₁ hE₂c.intervalIntegrable hstep N
  have hAux (g : ℝ) :
      ibpAux (r∘P) A N g = separatedGIBPFamilyDot r H B (q^2) separatedGVectorDot N (P g) :=
    (separatedGIBPFamily_slice_dot hr hH hB (q^2) p separatedGVectorDot N g).symm
  simpa only [hAux] using hh

/-- Exact high phase factorization after the g derivative operation.
The radial multipliers have z-independent coefficients at fixed g. -/
theorem separatedHigh_wave_factor_dot {b R q z η X Y θ n g : ℝ}
    (hb : 0<b) (hq : 0<q) (hz : 0<z)
    (hRad : 0<1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (hp : (((1/q,η*g),z) : BandPoint) ∈ normalizedDomain b) :
    Flandrin.OpposingCutoff.wave (separatedRootPhaseDot b (q*z) R (R*q^2) η X Y θ n g) =
      Flandrin.OpposingCutoff.wave ((R*q)*z-n*θ)*
      Flandrin.OpposingCutoff.wave (-(R*q)*highA b ((1/q,η*g),z)*X^2)*
      Flandrin.OpposingCutoff.wave (-(R*q)*highC b ((1/q,η*g),z)*Y^2)*
      Flandrin.OpposingCutoff.wave (-(R*q^2)*(1/(2*Real.sqrt b)-η*g/2)*X^2)*
      Flandrin.OpposingCutoff.wave (-(R*q^2)*(-1/(2*Real.sqrt b)-η*g/2)*Y^2)*
      Flandrin.OpposingCutoff.wave ((R*q^2*η)*g*X*Y*Real.cos θ) := by
  rw [separated_high_phase_split_dot hb hq hz hRad hp]
  unfold Flandrin.OpposingCutoff.wave
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Intermediate phase has no additional radial multipliers. -/
theorem separatedIntermediate_wave_factor_dot {b R z η X Y θ n g : ℝ}
    (hb : b≠0) (hz : z≠0)
    (hRad : 0≤1+b*z^2+2*b*z*(η*g)) :
    Flandrin.OpposingCutoff.wave (separatedRootPhaseDot b z R R η X Y θ n g) =
      Flandrin.OpposingCutoff.wave (R*z-n*θ)*
      Flandrin.OpposingCutoff.wave (-R*alpha b z (angularT b z (η*g))*X^2)*
      Flandrin.OpposingCutoff.wave (-R*beta b z (angularT b z (η*g))*Y^2)*
      Flandrin.OpposingCutoff.wave ((R*η)*g*X*Y*Real.cos θ) := by
  rw [separatedRootPhase_coefficients_dot hb hz hRad]
  unfold Flandrin.OpposingCutoff.wave
  rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms separatedAmplitudeLine_coordinate_dot
#print axioms separatedAmplitudeLine_g_dot
#print axioms separatedPhysicalPhaseLine_derivative_dot
#print axioms separatedPhysicalReciprocalLine_dot
#print axioms separatedPhysical_g_ibp_identity_dot
#print axioms separatedHigh_wave_factor_dot
#print axioms separatedIntermediate_wave_factor_dot

end Wigner.Opposing.Tube
