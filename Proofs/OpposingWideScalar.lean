module
public import OpposingWideGuard
public import OpposingRetainedWindow

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped ContDiff

/-- Parameters q, Kq, 1/(Rq), truncated K and truncated Rq. -/
abbrev Chart := Data × (ℝ × ℝ)

def stamp (r : Chart) : ℝ := 2+r.1.2.1*r.2.2
def freq (r : Chart) : ℂ := frequency (r.1.2.2.1*r.1.1) (r.1.1*r.2.1)
def offset (e : ℝ) (r : Chart) : ℝ := stamp r - center (shearB e) (r.1.1*r.2.1)

def drift (b q z : ℝ) : ℝ := 4*b*q*z^2 / (center b (q*z)+2)
def shift (e : ℝ) (r : Chart) : ℝ :=
  r.1.2.2.2.1*r.2.2-drift (shearB e) r.1.1 r.2.1

def gate (e L c : ℝ) (r : Chart) : ℝ :=
  (1-retainedCut (r.1.2.2.2.2*shift e r/L)) *
    (1-retainedCut ((shift e r/c)*reciprocal (1/4) r.2.1))

def cutoff (e L l c : ℝ) (χ : ℝ → ℝ) (r : Chart) : ℝ :=
  retainedCut ((r.1.1*r.2.1)/l) * gate e L c r *
    (smoothTransition (2*r.2.1) * retainedShell r.2.1) *
    retainedShell r.2.2 * χ (offset e r)

def spectator (e : ℝ) (j : ℕ) (r : Chart) : ℂ :=
  (e:ℂ)*Complex.exp 1 * (safe (delta (shearB e) (freq r) (stamp r)))^((j:ℂ)/2) /
    ((π:ℂ)*safe (denominator e (freq r) (stamp r)))

def prefactor (e : ℝ) (r : Chart) : ℂ :=
  (4*(π:ℂ)*(shearB e:ℂ) * (Complex.I*safe (frequency r.2.1 (-r.1.2.2.1))))^(-2:ℤ)

def amplitude (e L l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) (r : Chart) : ℂ :=
  (cutoff e L l c χ r : ℂ)*spectator e j r * prefactor e r

theorem shift_smooth (e : ℝ) : ContDiff ℝ ∞ (shift e) := by
  have ht := (center_smooth (shear_pos e)).comp
    (show ContDiff ℝ ∞ (fun r : Chart => r.1.1*r.2.1) by fun_prop)
  have hn (r : Chart) : center (shearB e) (r.1.1*r.2.1)+2 ≠ 0 := by
    unfold center
    positivity
  unfold shift drift
  exact ContDiff.sub (by fun_prop)
    (ContDiff.div (by fun_prop) (ht.add contDiff_const) hn)

theorem cutoff_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (e L l c : ℝ) :
    ContDiff ℝ ∞ (cutoff e L l c χ) := by
  have hu : ContDiff ℝ ∞ (offset e) := (show ContDiff ℝ ∞ stamp by unfold stamp; fun_prop).sub
    ((center_smooth (shear_pos e)).comp
      (show ContDiff ℝ ∞ (fun r : Chart => r.1.1*r.2.1) by fun_prop))
  have h₁ : ContDiff ℝ ∞ (fun r : Chart => retainedCut (r.1.2.2.2.2*shift e r/L)) :=
    retained_cut_smooth.comp ((ContDiff.mul (by fun_prop) (shift_smooth e)).div_const L)
  have hh : ContDiff ℝ ∞ (fun r : Chart => reciprocal (1/4) r.2.1) :=
    (reciprocal_smooth _).comp (contDiff_fst.comp contDiff_snd)
  have h₂ : ContDiff ℝ ∞ (fun r : Chart =>
      retainedCut ((shift e r/c)*reciprocal (1/4) r.2.1)) :=
    retained_cut_smooth.comp (((shift_smooth e).div_const c).mul hh)
  have hg : ContDiff ℝ ∞ (gate e L c) :=
    (contDiff_const.sub h₁).mul (contDiff_const.sub h₂)
  have hs := retained_shell_smooth
  have h := retained_cut_smooth
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold cutoff
  fun_prop

theorem spectator_smooth (e : ℝ) (j : ℕ) : ContDiff ℝ ∞ (spectator e j) := by
  have ho : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hs : ContDiff ℝ ∞ freq := by unfold freq frequency; fun_prop
  have ht : ContDiff ℝ ∞ stamp := by unfold stamp; fun_prop
  have hd : ContDiff ℝ ∞ (fun r => delta (shearB e) (freq r) (stamp r)) := by
    unfold delta; fun_prop
  have hn : ContDiff ℝ ∞ (fun r => denominator e (freq r) (stamp r)) := by
    unfold denominator; fun_prop
  have hp := (safe_power_smooth j).comp hd
  unfold spectator
  simp only [div_eq_mul_inv]
  exact (contDiff_const.mul hp).mul ((contDiff_const.mul (safe_smooth.comp hn)).inv
    (fun _ => mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (safe_ne _)))

theorem prefactor_smooth (e : ℝ) : ContDiff ℝ ∞ (prefactor e) := by
  have ho : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  have hs := safe_smooth.comp (show ContDiff ℝ ∞
    (fun r : Chart => frequency r.2.1 (-r.1.2.2.1)) by unfold frequency; fun_prop)
  have hb := zero_lt_one.trans_le (shear_pos e)
  have hn : (4:ℂ)*π*shearB e ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hb.ne')
  unfold prefactor
  simp only [zpow_neg,zpow_ofNat]
  exact (((contDiff_const.mul (contDiff_const.mul hs)).pow 2).inv
    (fun _ => pow_ne_zero _ (mul_ne_zero hn (mul_ne_zero Complex.I_ne_zero (safe_ne _)))))

theorem amplitude_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (e L l c : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (amplitude e L l c j χ) :=
  ((Complex.ofRealCLM.contDiff.comp (cutoff_smooth hχ e L l c)).mul
    (spectator_smooth e j)).mul (prefactor_smooth e)

#print axioms shift_smooth
#print axioms cutoff_smooth
#print axioms spectator_smooth
#print axioms prefactor_smooth
#print axioms amplitude_smooth
end Wigner.Opposing.Tube.Wide
