module
public import OpposingWideGate
public import OpposingWideChart

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

variable {e L c R q K z k l : ℝ} {χ : ℝ → ℝ} {j : ℕ}

theorem Setup.shell_args (s : Setup e L c R q K) (z k : ℝ) :
    q*z/q = z ∧ (2+K*q*k-2)/(K*q) = k := by
  have hq := s.time
  have hc := s.small
  have hK := lt_of_lt_of_le (by positivity : (0:ℝ)<c/8) s.ratio
  constructor <;> field_simp
  ring

theorem Setup.time_eq (s : Setup e L c R q K) (hz : 1/2 ≤ z) :
    retainedTime R (q*z) = 1 := by
  have hR := zero_lt_one.trans_le s.scale
  have ht : 2 ≤ |q*z/(1/R)| := by
    refine le_trans ?_ (le_abs_self _)
    rw [one_div,div_inv_eq_mul]
    linarith only [mul_le_mul s.large hz (by norm_num) (by linarith only [s.large])]
  rw [retainedTime,retained_cut_zero _ ht,sub_zero]

theorem Setup.cutoff_eq (s : Setup e L c R q K)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hk : 1/2 ≤ |k|) (l : ℝ) (χ : ℝ → ℝ) :
    cutoff e L l c χ (key L c R q K,z,k) =
      retainedWideBand e L R l c q K (q*z,2+K*q*k) *
        χ (2+K*q*k-center (shearB e) (q*z)) := by
  have hq := s.time
  have hw : 2+K*q*k-center (shearB e) (q*z) =
      q*(K*k-drift (shearB e) q z) := by
    rw [mul_sub,drift_identity (shear_pos e)]
    ring
  have ha : (2+K*q*k-center (shearB e) (q*z))/(L*(1/R)) =
      R*q*(K*k-drift (shearB e) q z)/L := by
    rw [hw]
    simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_one]
    ring
  have hb : (2+K*q*k-center (shearB e) (q*z))/(c*(q*z)) =
      (K*k-drift (shearB e) q z)/(c*z) := by
    rw [hw,show c*(q*z)=q*(c*z) by ring,mul_div_mul_left _ _ hq.ne']
  obtain ⟨h₁,h₂⟩ := s.shell_args z k
  unfold cutoff
  rw [s.gate_eq hz hk]
  unfold retainedWideBand retainedLowWide retainedRelativeCut retainedLowOuter retainedLow retainedCore
    offset stamp key both
  dsimp only
  rw [s.time_eq hz.1,h₁,h₂,ha,hb,smoothTransition.one_of_one_le (by linarith only [hz.1])]
  ring

theorem amplitude_window (p : Data) : Window (fun t => amplitude e L l c j χ (p,t)) := by
  intro t hn
  have h₁ : retainedShell t.1 ≠ 0 := fun h => hn (by simp [amplitude,cutoff,h])
  have h₂ : retainedShell t.2 ≠ 0 := fun h => hn (by simp [amplitude,cutoff,h])
  have ht : 0 < t.1 := by
    by_contra! hu
    have hs := smoothTransition.zero_of_nonpos (show 2*t.1 ≤ 0 by linarith)
    exact hn (by simp [amplitude,cutoff,hs])
  have hs := retained_shell_support _ h₁
  rw [abs_of_pos ht] at hs
  exact ⟨hs,retained_shell_support _ h₂⟩

def pulled (e L R l c q K : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (p : ℝ × ℝ) :=
  retainedQuadrant.indicator (wideKernel e L R l c q K j χ X Y) (q*p.1,2+K*q*p.2)

theorem Setup.pulled_window (s : Setup e L c R q K) (X Y : Four) :
    Window (pulled e L R l c q K j χ X Y) := by
  intro t hn
  obtain ⟨h₁,h₂⟩ := s.shell_args t.1 t.2
  unfold pulled at hn
  have hp := Set.mem_of_indicator_ne_zero hn
  rw [indicator_of_mem hp] at hn
  have hu : 0 < t.1 := pos_of_mul_pos_right hp.1 s.time.le
  have hz : retainedShell t.1 ≠ 0 := fun h =>
    hn (by simp only [wideKernel,retainedWideBand,h₁,h,mul_zero,Complex.ofReal_zero,zero_mul])
  have hk : retainedShell t.2 ≠ 0 := fun h =>
    hn (by simp only [wideKernel,retainedWideBand,h₂,h,mul_zero,Complex.ofReal_zero,zero_mul])
  have hs := retained_shell_support _ hz
  rw [abs_of_pos hu] at hs
  exact ⟨hs,retained_shell_support _ hk⟩

#print axioms Setup.shell_args
#print axioms Setup.time_eq
#print axioms Setup.cutoff_eq
#print axioms amplitude_window
#print axioms Setup.pulled_window
end Wigner.Opposing.Tube.Wide
