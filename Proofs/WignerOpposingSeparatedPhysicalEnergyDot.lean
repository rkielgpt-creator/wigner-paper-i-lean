module
public import WignerOpposingSeparatedBandIntegrationDot

@[expose] public section

/-! Actual intermediate/high band estimate on the finite physical
root chart. The signed phase is differentiated before splitting off
the pure radial waves. Only the two scalar z slopes and compact
cutoff geometry enter the estimate. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set MeasureTheory SchwartzMap
open scoped Interval SchwartzMap ContDiff

def separatedPhysicalEnergyPointDot (q R η k g θ : ℝ)
    (w : ℝ×ℝ×ℝ) : SeparatedAmplitudeChartDot :=
  separatedPhysicalChartPointDot (1/q) (1/(R*q)) (1/R) k w.1 η g (q/R)
    (Real.sqrt w.2.1) (Real.sqrt w.2.2) θ

theorem separatedPhysicalEnergyPoint_line_dot (q R η k θ g : ℝ) (w : ℝ×ℝ×ℝ) :
    separatedAmplitudeLineDot (separatedPhysicalEnergyPointDot q R η k 0 θ w) g =
      separatedPhysicalEnergyPointDot q R η k g θ w := by
  funext i
  simp only [separatedAmplitudeLineDot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i <;> simp [separatedPhysicalEnergyPointDot,
    separatedPhysicalChartPointDot,separatedGVectorDot]

def separatedPhysicalEnergyPhaseDot (b q R η n θ g : ℝ) (w : ℝ×ℝ×ℝ) : ℝ :=
  separatedRootPhaseDot b (q*w.1) R (R*q^2) η (Real.sqrt w.2.1) (Real.sqrt w.2.2) θ n g

theorem separatedPhysicalEnergyPhase_eq_dot {b q R η n θ g : ℝ}
    (hb : b≠0) (hq : 0<q) {w : ℝ×ℝ×ℝ} (hz : 0<w.1)
    (hRad : 0≤1+b*(q*w.1)^2+2*b*(q*w.1)*(η*g))
    (hU : 0≤w.2.1) (hV : 0≤w.2.2) :
    separatedPhysicalEnergyPhaseDot b q R η n θ g w =
      (q*w.1)*R -
        separatedIntermediateADot b (η*g) (q*w.1)*(R*q^2*w.2.1) -
        separatedIntermediateCDot b (η*g) (q*w.1)*(R*q^2*w.2.2) +
        R*q^2*η*g*Real.sqrt w.2.1*Real.sqrt w.2.2*Real.cos θ - n*θ := by
  unfold separatedPhysicalEnergyPhaseDot
  rw [separatedRootPhase_coefficients_dot hb (mul_ne_zero hq.ne' hz.ne') hRad]
  obtain ⟨ha,hc⟩ := separatedIntermediate_coefficients_actual_dot hb (mul_ne_zero hq.ne' hz.ne') hRad
  rw [←ha,←hc,Real.sq_sqrt hU,Real.sq_sqrt hV]

theorem separatedPhysicalEnergyPhase_continuousOn_dot {b q R η n θ a c l u W : ℝ}
    (hb : b≠0) (hq : 0<q) (hl : 0<l)
    (hRad : ∀ g∈Icc a c,∀ z∈Icc l u,0≤1+b*(q*z)^2+2*b*(q*z)*(η*g)) :
    ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) =>
      separatedPhysicalEnergyPhaseDot b q R η n θ x.1 x.2)
      (Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W) := by
  let S := Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W
  let z (x : ℝ×(ℝ×ℝ×ℝ)) := q*x.2.1
  let γ (x : ℝ×(ℝ×ℝ×ℝ)) := η*x.1
  have hz : Continuous z := by unfold z; fun_prop
  have hγ : Continuous γ := by unfold γ; fun_prop
  let T (x : ℝ×(ℝ×ℝ×ℝ)) := angularT b (z x) (γ x)
  have hT : Continuous T := by unfold T angularT; fun_prop
  have hd : Continuous (fun x => 4*b*z x) := by fun_prop
  have hd0 (x : ℝ×(ℝ×ℝ×ℝ)) (hx : x∈S) : 4*b*z x≠0 := by
    unfold z
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb)
      (mul_ne_zero hq.ne' (hl.trans_le hx.2.1.1).ne')
  have hA : ContinuousOn (fun x => separatedIntermediateADot b (γ x) (z x)) S :=
    ((hT.sub continuous_const).continuousOn.div hd.continuousOn hd0).sub
      (hγ.div_const 2).continuousOn
  have hC : ContinuousOn (fun x => separatedIntermediateCDot b (γ x) (z x)) S :=
    ((hT.add continuous_const).neg.continuousOn.div hd.continuousOn hd0).sub
      (hγ.div_const 2).continuousOn
  let A (x : ℝ×(ℝ×ℝ×ℝ)) := separatedIntermediateADot b (γ x) (z x)
  let C (x : ℝ×(ℝ×ℝ×ℝ)) := separatedIntermediateCDot b (γ x) (z x)
  have hCont : ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) =>
      z x*R - A x*(R*q^2*x.2.2.1) - C x*(R*q^2*x.2.2.2) +
      R*q^2*η*x.1*Real.sqrt x.2.2.1*Real.sqrt x.2.2.2*Real.cos θ - n*θ) S := by
    have hU : Continuous (fun x : ℝ×(ℝ×ℝ×ℝ) => R*q^2*x.2.2.1) := by fun_prop
    have hV : Continuous (fun x : ℝ×(ℝ×ℝ×ℝ) => R*q^2*x.2.2.2) := by fun_prop
    have hR : Continuous (fun x : ℝ×(ℝ×ℝ×ℝ) =>
      R*q^2*η*x.1*Real.sqrt x.2.2.1*Real.sqrt x.2.2.2*Real.cos θ - n*θ) := by fun_prop
    convert (((hz.mul_const R).continuousOn.sub (hA.mul hU.continuousOn)).sub
      (hC.mul hV.continuousOn)).add hR.continuousOn using 1
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    dsimp [A,C]
    ring
  apply hCont.congr
  intro x hx
  exact separatedPhysicalEnergyPhase_eq_dot hb hq (hl.trans_le hx.2.1.1)
    (hRad x.1 hx.1 x.2.1 hx.2.1) hx.2.2.1.1 hx.2.2.2.1

def separatedPhysicalEnergyIntegrandDot (B H : SeparatedAmplitudeChartDot→ℂ)
    (b q R η k n : ℝ) (f v : 𝓢(ℝ,ℂ)) (θ g : ℝ) (w : ℝ×ℝ×ℝ) : ℂ :=
  let p := separatedPhysicalEnergyPointDot q R η k g θ w
  B p*Complex.exp (((q^2:ℝ):ℂ)*H p)*
    Flandrin.OpposingCutoff.wave (separatedPhysicalEnergyPhaseDot b q R η n θ g w)*
    (f w.2.1*v w.2.2)

def separatedPhysicalEnergyAfterIBPDot (r H B : SeparatedAmplitudeChartDot→ℂ)
    (b q R η k n : ℝ) (f v : 𝓢(ℝ,ℂ)) (θ g : ℝ) (w : ℝ×ℝ×ℝ) : ℂ :=
  separatedGIBPFamilyDot r H B (q^2) separatedGVectorDot 6
    (separatedPhysicalEnergyPointDot q R η k g θ w)*
    Flandrin.OpposingCutoff.wave (separatedPhysicalEnergyPhaseDot b q R η n θ g w)*
    (f w.2.1*v w.2.2)

theorem separatedPhysicalEnergyPoint_continuous_dot (q R η k θ : ℝ) :
    Continuous (fun x : ℝ×(ℝ×ℝ×ℝ) => separatedPhysicalEnergyPointDot q R η k x.1 θ x.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [separatedPhysicalEnergyPointDot,separatedPhysicalChartPointDot] <;> fun_prop

theorem separatedPhysicalEnergyIntegrands_continuousOn_dot
    {r H B : SeparatedAmplitudeChartDot→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B)
    {b q R η k n θ a c l u W : ℝ} (hb : b≠0) (hq : 0<q) (hl : 0<l)
    (hRad : ∀ g∈Icc a c,∀ z∈Icc l u,0≤1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (f v : 𝓢(ℝ,ℂ)) :
    let K := Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W
    ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) =>
      separatedPhysicalEnergyIntegrandDot B H b q R η k n f v θ x.1 x.2) K ∧
    ContinuousOn (fun x : ℝ×(ℝ×ℝ×ℝ) =>
      separatedPhysicalEnergyAfterIBPDot r H B b q R η k n f v θ x.1 x.2) K := by
  let K := Icc a c ×ˢ separatedFiniteEnergyBoxDot l u W
  have hP := separatedPhysicalEnergyPoint_continuous_dot q R η k θ
  have hWave := Flandrin.OpposingCutoff.wave_continuous.comp_continuousOn
    (separatedPhysicalEnergyPhase_continuousOn_dot (R:=R) (n:=n) (θ:=θ) (W:=W) hb hq hl hRad)
  have hfv : Continuous (fun x : ℝ×(ℝ×ℝ×ℝ) => f x.2.2.1*v x.2.2.2) :=
    (f.continuous.comp (by fun_prop)).mul (v.continuous.comp (by fun_prop))
  have hConst : Continuous (fun _ : ℝ×(ℝ×ℝ×ℝ) => ((q^2:ℝ):ℂ)) := continuous_const
  have h0 := (hB.continuous.comp hP).mul
    ((hConst.mul (hH.continuous.comp hP)).cexp)
  have h1 := (separatedGIBPFamily_smooth_dot hr hH hB (q^2) separatedGVectorDot 6).continuous.comp hP
  exact ⟨(h0.continuousOn.mul hWave).mul hfv.continuousOn,
    (h1.continuousOn.mul hWave).mul hfv.continuousOn⟩

/-- The g identity for every energy on the box: if the shell/ratio
guard fails, both initial and all differentiated amplitudes vanish.
Otherwise apply the literal reciprocal and full-phase IBP theorem. -/
theorem separatedPhysicalEnergy_six_ibp_dot {b q R η k n θ G M τ₀ z₀ g₀ E ρ l u W : ℝ}
    (hb : 1≤b) (hq : 0<q) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀)
    (hE : 0<E) (hd : 0<separatedSlopeLowerDot τ₀*E/4)
    (hρ : 0≤ρ) (hρ' : ρ≤separatedSlopeLowerDot τ₀/2)
    (hG : 0<G) (hMG : M<G) (hl : z₀≤l) (hτ : τ₀≤q*l)
    (hγ : ∀ g∈Icc (-G) G, |η*g|≤q*l/4)
    {B H : SeparatedAmplitudeChartDot→ℂ} (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H)
    (hSupp : ∀ p∉separatedCompactChartDot M b z₀ g₀ E ρ,B p=0)
    (f v : 𝓢(ℝ,ℂ)) (w : ℝ×ℝ×ℝ) (hw : w∈separatedFiniteEnergyBoxDot l u W) :
    (((R*q^2*η:ℝ):ℂ)*Complex.I)^6*
      (∫ g in -G..G,separatedPhysicalEnergyIntegrandDot B H b q R η k n f v θ g w)=
      ∫ g in -G..G,separatedPhysicalEnergyAfterIBPDot
        (separatedAmplitudeReciprocalDot b τ₀ z₀ E) H B b q R η k n f v θ g w := by
  let K := separatedCompactChartDot M b z₀ g₀ E ρ
  let p := separatedPhysicalEnergyPointDot q R η k 0 θ w
  let X := Real.sqrt w.2.1
  let Y := Real.sqrt w.2.2
  let r := separatedAmplitudeReciprocalDot b τ₀ z₀ E
  have hDom (g : ℝ) (hp : separatedPhysicalEnergyPointDot q R η k g θ w∈K) :
      E≤X^2+Y^2 ∧ (|Y|≤ρ*|X| ∨ |X|≤ρ*|Y|) := by
    obtain ⟨_,_,_,_,_,_,hE',hρ''⟩ := hp.2
    exact ⟨hE',hρ''⟩
  by_cases hXY : E≤X^2+Y^2 ∧ (|Y|≤ρ*|X| ∨ |X|≤ρ*|Y|)
  · have hEnds (g : ℝ) (hg : |g|=G) : separatedAmplitudeLineDot p g∉K := by
      intro hp
      rw [separatedPhysicalEnergyPoint_line_dot] at hp
      have hbnd : ‖separatedPhysicalEnergyPointDot q R η k g θ w‖≤M := by
        simpa [Metric.mem_closedBall,dist_zero_right] using hp.1
      have h6 := (norm_le_pi_norm _ 6).trans hbnd
      change ‖g‖≤M at h6
      rw [Real.norm_eq_abs,hg] at h6
      linarith
    have hτw : τ₀≤q*w.1 := hτ.trans (mul_le_mul_of_nonneg_left hw.1.1 hq.le)
    have hγw (g : ℝ) (hg : g∈[[-G,G]]) : |p 5*g|≤q*p 4/4 := by
      have hg' : g∈Icc (-G) G := by simpa [uIcc_of_le (by linarith : -G≤G)] using hg
      have hh := hγ g hg'
      change |η*g|≤q*w.1/4
      exact hh.trans (by linarith [mul_le_mul_of_nonneg_left hw.1.1 hq.le])
    have h := separatedPhysical_g_ibp_identity_dot (R:=R) hb hq hτ₀ hz₀ hE hd hρ hρ' p
      (by rfl) (by rfl) (hl.trans hw.1.1) hτw hXY.1 hXY.2 hγw
      hB hH (separatedCompactChart_compact_dot M b z₀ g₀ E ρ).isClosed hSupp
      (hEnds (-G) (by rw [abs_neg,abs_of_pos hG])) (hEnds G (abs_of_pos hG)) n 6
    have hline (g : ℝ) : separatedAmplitudeLineDot p g =
        separatedPhysicalEnergyPointDot q R η k g θ w :=
      separatedPhysicalEnergyPoint_line_dot q R η k θ g w
    have hphase (g : ℝ) : separatedPhysicalPhaseLineDot b q R p n g =
        separatedPhysicalEnergyPhaseDot b q R η n θ g w := rfl
    have hη : p 5 = η := rfl
    have hone : (-1:ℂ)^6=1 := by norm_num
    simp only [hline,hphase,hη,hone,one_mul] at h
    unfold separatedPhysicalEnergyIntegrandDot separatedPhysicalEnergyAfterIBPDot
    simp only [intervalIntegral.integral_mul_const]
    rw [←mul_assoc]
    exact congrArg (fun z : ℂ => z*(f w.2.1*v w.2.2)) h
  · have hZ (g : ℝ) : separatedPhysicalEnergyPointDot q R η k g θ w∉K :=
      fun hp => hXY (hDom g hp)
    have h0 (g : ℝ) : separatedPhysicalEnergyIntegrandDot B H b q R η k n f v θ g w=0 := by
      simp [separatedPhysicalEnergyIntegrandDot,hSupp _ (hZ g)]
    have h1 (g : ℝ) : separatedPhysicalEnergyAfterIBPDot r H B b q R η k n f v θ g w=0 := by
      simp [separatedPhysicalEnergyAfterIBPDot,separatedGIBPFamily_support_dot r H B (q^2)
        separatedGVectorDot 6 (separatedCompactChart_compact_dot M b z₀ g₀ E ρ).isClosed hSupp _ (hZ g)]
    simp [h0,h1,r]

#print axioms separatedPhysicalEnergyPoint_line_dot
#print axioms separatedPhysicalEnergyPhase_eq_dot
#print axioms separatedPhysicalEnergyPhase_continuousOn_dot
#print axioms separatedPhysicalEnergyPoint_continuous_dot
#print axioms separatedPhysicalEnergyIntegrands_continuousOn_dot
#print axioms separatedPhysicalEnergy_six_ibp_dot

end Wigner.Opposing.Tube
