module
public import OpposingLowWeight

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {e β δ μ : ℝ} {p : WeightPoint}

@[local fun_prop] theorem smooth_cast {n : ℕ∞ω} : ContDiff ℝ n Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem sFreq_smooth : ContDiff ℝ ∞ sFreq := by
  unfold sFreq frequency
  fun_prop

theorem omega_smooth : ContDiff ℝ ∞ omega := by
  unfold omega frequency
  fun_prop

theorem mix_smooth : ContDiff ℝ ∞ weightMix := by
  unfold weightMix mix
  fun_prop

theorem det_smooth (h : ContDiffAt ℝ ∞ (weightTime (shearB e)) p) :
    ContDiffAt ℝ ∞ (wDelta e) p ∧ ContDiffAt ℝ ∞ (wDen e) p := by
  have hs := sFreq_smooth.contDiffAt (x:=p)
  have ht : ContDiffAt ℝ ∞ (fun x => (weightTime (shearB e) x:ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p h
  unfold wDelta delta wDen Wigner.Opposing.Tube.denominator
  constructor <;> fun_prop

theorem spectator_smooth (hb : Band (shearB e) δ μ)
    (hp : p ∈ weightSet (shearB e) δ ×ˢ Icc (1/2:ℝ) 2) (j : ℕ) :
    ContDiffAt ℝ ∞ (spectator e j) p := by
  obtain ⟨hd,hn⟩ := weight_positive hb hp
  obtain ⟨hs,hm⟩ := det_smooth (weight_time_smooth hb hp).1
  have hi : (Real.pi:ℂ)*wDen e p ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (positive_ne hn)
  have hk : ContDiffAt ℝ ∞ (fun x => (Real.pi:ℂ)*wDen e x) p :=
    contDiffAt_const.mul hm
  exact (contDiffAt_const.mul (power_smooth hs hd j)).mul (hk.inv hi)

theorem jacobian_smooth (hb : Band β δ μ)
    (hp : p ∈ weightSet β δ ×ˢ Icc (1/2:ℝ) 2) :
    ContDiffAt ℝ ∞ (jacobian β) p := by
  obtain ⟨ht,hz,_⟩ := weight_time_smooth hb hp
  have hc : ContDiffAt ℝ ∞ (fun x => (weightTime β x:ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p ht
  have hd : ContDiffAt ℝ ∞ (fun x => ((4:ℂ)*Real.pi*β*omega x)^2) p :=
    (contDiffAt_const.mul omega_smooth.contDiffAt).pow 2
  have hω : omega p ≠ 0 := frequency_ne (by linarith [hp.2.1] : 0 < p.2) _
  have h₁ := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hb.base).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : ((4:ℂ)*Real.pi*β*omega p)^2 ≠ 0 := pow_ne_zero 2
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h₂) h₁) hω)
  have hu : ContDiffAt ℝ ∞ (fun x : WeightPoint => 4*(β:ℂ)*(x.2:ℂ)) p := by fun_prop
  exact (hu.mul (hc.inv (Complex.ofReal_ne_zero.mpr hz.ne'))).mul (hd.inv hn)

theorem reciprocal_smooth (hp : p ∈ weightSet β δ ×ˢ Icc (1/2:ℝ) 2) :
    ContDiffAt ℝ ∞ reciprocal p := by
  have hm : weightMix p ≠ 0 := mix_ne hp.1.2.1 hp.1.2.2.1 hp.2 hp.1.2.2.2.1
  exact (contDiffAt_const.mul omega_smooth.contDiffAt).mul (mix_smooth.contDiffAt.inv hm)

theorem weight_smooth (hb : Band (shearB e) δ μ)
    (hp : p ∈ weightSet (shearB e) δ ×ˢ Icc (1/2:ℝ) 2) (j : ℕ) :
    ContDiffAt ℝ ∞ (weight e j) p :=
  ((spectator_smooth hb hp j).mul (jacobian_smooth hb hp)).mul (reciprocal_smooth hp)

end Flandrin.OpposingTemporal.Stationary.Low
