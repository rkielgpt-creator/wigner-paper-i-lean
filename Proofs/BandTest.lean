module
public import EntireRealJets
public import ShellBand
public import ScaledRadial

@[expose] public section
namespace Flandrin
open Real MeasureTheory Set
noncomputable section
def bandTest (k:ℕ)(t:ℝ):ℝ:=shellBump ((t-(k:ℝ)/2)/Real.sqrt k)
theorem bandTest_cont (k:ℕ):Continuous (bandTest k):=by
 unfold bandTest; exact shellBump.continuous.comp (by fun_prop)
theorem bandTest_lower (d:ℕ){k:ℕ}(hk:0<k)(U:ℝ)
 (hU:(k:ℝ)/2+Real.sqrt k/2≤U):
 Real.exp (-1)*(unitRoundMass (d+1)*(Real.sqrt k/2)*((k:ℝ)/2)^d) ≤
 ∫x in roundBall (d+1) U,bandTest k (roundEnergy x)*scaledRadial k (roundEnergy x) ∂phaseVolume (d+1) :=by
  let T:ℝ:=(k:ℝ)/2
  let w:ℝ:=Real.sqrt k/2
  let E:=roundBand (d+1) T (T+w)
  let D:=roundBall (d+1) U
  let μ:=phaseVolume (d+1)
  let f(x:PhaseX (d+1)):=bandTest k (roundEnergy x)*scaledRadial k (roundEnergy x)
  have hp:(0:ℝ)<k:=by exact_mod_cast hk
  have hT:0<T:=by dsimp [T];positivity
  have hw:0<w:=by dsimp [w];positivity
  have hU0:0≤U:=by change T+w≤U at hU;linarith
  have hRip:Continuous (@roundEnergy (d+1)):=by unfold roundEnergy quadraticWindow;fun_prop
  have hsc:Continuous (scaledRadial k):=by unfold scaledRadial;fun_prop
  have hfc:Continuous f:=((bandTest_cont k).comp hRip).mul (hsc.comp hRip)
  have sub:E⊆D:=by intro x hx;exact (roundBand_mem.mp hx).2.trans hU
  letI : IsFiniteMeasureOnCompacts μ:=by dsimp [μ,phaseVolume];infer_instance
  have ic:IsCompact D:=phaseCut_compact _ (fun _=>zero_lt_one) U hU0
  have hi:IntegrableOn f D μ:=hfc.continuousOn.integrableOn_compact ic
  have hem:MeasurableSet E:=roundBand_meas _ _ _
  have hme:μ E≠⊤:=ne_top_of_le_ne_top ic.measure_lt_top.ne (measure_mono sub)
  letI : IsFiniteMeasure (μ.restrict E):=⟨by simpa [Measure.restrict_apply,hem] using lt_top_iff_ne_top.mpr hme⟩
  have nonneg(x:PhaseX (d+1)):0≤f x :=by
    have nn:0≤roundEnergy x:=by unfold roundEnergy quadraticWindow;positivity
    dsimp [f,bandTest,scaledRadial]; exact mul_nonneg shellBump.nonneg (by positivity)
  have hb(x:PhaseX (d+1))(hx:x∈E): Real.exp (-1)≤f x := by
    obtain ⟨hx0,hx1⟩:=roundBand_mem.mp hx
    have hsq:0<Real.sqrt (k:ℝ):=Real.sqrt_pos.mpr hp
    have hc:|((roundEnergy x)-T)/Real.sqrt k|≤1/2 := by
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx0.le) hsq.le),div_le_iff₀ hsq]
      dsimp [w] at hx1;linarith
    change Real.exp (-1)≤shellBump ((roundEnergy x-T)/Real.sqrt k)*_
    rw [shellBump_one hc,one_mul]
    apply scaledRadial_window hk <;> dsimp [w,T] at hx0 hx1 <;> linarith
  have B:=setIntegral_mono_on (μ:=μ) (f:=fun _:PhaseX (d+1)=>Real.exp (-1)) (g:=f) (integrable_const _) (hi.mono_set sub) hem hb
  rw [setIntegral_const,smul_eq_mul] at B
  have M:=roundBand_measure_lower d hT hw.le
  change Real.exp (-1)*(unitRoundMass (d+1)*w*T^d)≤∫x in D,f x ∂μ
  exact (mul_le_mul_of_nonneg_left M (Real.exp_pos _).le).trans ((by simpa [mul_comm] using B : Real.exp (-1)*μ.real E≤∫x in E,f x ∂μ).trans (setIntegral_mono_set hi (ae_of_all _ nonneg) sub.eventuallySubset))
#print axioms bandTest_lower
end
end Flandrin