module
public import OpposingExtGaussianJets

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Metric Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped ContDiff

def args (e : ℝ) (r : Vars × ℝ) : Wide.Chart :=
  ((r.1.1,r.1.1,r.1.2.1,0,0),r.2,move (shearB e) r.1 r.2)

def cut (l c : ℝ) (χ : ℝ → ℝ) (r : Vars × ℝ) : ℝ :=
  retainedCut (r.1.1*r.2/l) *
    retainedCut ((r.1.2.2/c)*Wide.reciprocal (1/4) r.2) *
    (smoothTransition (2*r.2)*retainedShell r.2) * χ (r.1.1*r.1.2.2)

def scalar (e l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) (r : Vars × ℝ) : ℂ :=
  (cut l c χ r : ℂ) * Wide.spectator e j (args e r) * Wide.prefactor e (args e r)

def amplitude (e l c : ℝ) (j : ℕ) (χ : ℝ → ℝ) (h : Vars) (X Y : Four) (z : ℝ) : ℂ :=
  scalar e l c j χ (h,z) * gaussian (shearB e) h X Y z

theorem scalar_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (e l c : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (scalar e l c j χ) := by
  have hm := move_smooth (shear_pos e)
  have h : ContDiff ℝ ∞ (args e) := by
    unfold args
    exact ContDiff.prodMk (by fun_prop) (contDiff_snd.prodMk hm)
  have hs := retained_shell_smooth
  have ht := retained_cut_smooth
  have hq := Wide.reciprocal_smooth (1/4)
  have hu : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc : ContDiff ℝ ∞ (cut l c χ) := by unfold cut; fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hc).mul ((Wide.spectator_smooth e j).comp h)).mul
    ((Wide.prefactor_smooth e).comp h)

theorem amplitude_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e l c : ℝ) (j : ℕ) (h : Vars) (X Y : Four) :
    ContDiff ℝ ∞ (amplitude e l c j χ h X Y) :=
  ((scalar_smooth hχ e l c j).comp (contDiff_const.prodMk contDiff_id)).mul
    (gaussian_smooth (shear_pos e) h X Y)

theorem amplitude_support {e l c z : ℝ} {j : ℕ} {χ : ℝ → ℝ} {h : Vars} {X Y : Four}
    (hne : amplitude e l c j χ h X Y z ≠ 0) : z ∈ Icc (1/2:ℝ) 2 := by
  have hs : retainedShell z ≠ 0 := fun hz => hne (by simp [amplitude,scalar,cut,hz])
  have ht : 0 < z := by
    by_contra! hz
    have hk := smoothTransition.zero_of_nonpos (show 2*z ≤ 0 by linarith)
    exact hne (by simp [amplitude,scalar,cut,hk])
  have hh := retained_shell_support _ hs
  rwa [abs_of_pos ht] at hh

theorem amplitude_jets {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (e l c : ℝ) (j N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L M q u : ℝ}, Wide.Setup e L c M q 1 →
    (M*q)⁻¹ ≤ 4*c → |u| ≤ 4*c → ∀ X Y : Four, ∀ z ∈ band, ∀ n ≤ N,
      ‖iteratedDeriv n (amplitude e l c j χ (params M q u) X Y) z‖ ≤
        B*Wide.weight X*Wide.weight Y := by
  obtain ⟨A,hA,ha⟩ := Wide.compact_slices (scalar_smooth hχ e l c j)
    (isCompact_closedBall (0:Vars) 1) (show IsCompact band from isCompact_Icc) N
  obtain ⟨B,hB,hb⟩ := gaussian_jets e N
  refine ⟨2^N*(A*B),by positivity,?_⟩
  intro L M q u s hv hu X Y z hz n hn
  have hp := closedBall_subset_closedBall (by linarith only [s.cap] : 4*c ≤ 1)
    (parameter_size s hv hu)
  have hx := Wide.weight_pos X
  have hy := Wide.weight_pos Y
  have h₀ : ContDiff ℝ ∞ (fun t => scalar e l c j χ (params M q u,t)) :=
    (scalar_smooth hχ e l c j).comp (contDiff_const.prodMk contDiff_id)
  rw [show 2^N*(A*B)*Wide.weight X*Wide.weight Y =
    2^N*(A*(B*Wide.weight X*Wide.weight Y)) by ring]
  exact Wide.slice_mul h₀ (gaussian_smooth (shear_pos e) _ X Y) hA
    (by positivity) (ha _ hp z hz) (hb s hv hu X Y z hz) hn

#print axioms scalar_smooth
#print axioms amplitude_smooth
#print axioms amplitude_support
#print axioms amplitude_jets
end Wigner.Opposing.Tube.Ext
