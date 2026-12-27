module
public import OpposingWideFactor

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

variable {e L c R q K l : ℝ} {χ : ℝ → ℝ} {j : ℕ}

def packet (e L R l c q K : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (p : ℝ × ℝ) : ℂ :=
  amplitude e L l c j χ (key L c R q K,p) *
    damping (shearB e) ((R*q)⁻¹) K q X Y p

theorem packet_smooth (hχ : ContDiff ℝ ∞ χ) (e L R l c q K : ℝ) (j : ℕ) (X Y : Four) :
    ContDiff ℝ ∞ (packet e L R l c q K j χ X Y) :=
  ((amplitude_smooth hχ e L l c j).comp (contDiff_const.prodMk contDiff_id)).mul
    (damping_smooth _ _ _ _ _ _)

theorem packet_window (e L R l c q K : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) :
    Window (packet e L R l c q K j χ X Y) := by
  intro p hp
  exact amplitude_window _ p (mul_ne_zero_iff.mp hp).1

theorem Window.pointwise {A : ℝ × ℝ → ℂ} {B : ℝ} {N : ℕ}
    (hs : Window A) (hj : BoxJets N B A) (hB : 0 ≤ B) (p : ℝ × ℝ) : ‖A p‖ ≤ B := by
  by_cases hz : A p = 0
  · rwa [hz,norm_zero]
  obtain ⟨⟨hz₁,hz₂⟩,hk₁,hk₂⟩ := hs p hz
  have h := (hj p.1 ⟨by linarith,by linarith⟩ p.2 (by linarith) (by linarith)
    0 (Nat.zero_le _)).1
  simpa only [iteratedDeriv_zero] using h

theorem Setup.scale_inverse (s : Setup e L c R q K) : |(R*q)⁻¹| ≤ 1/4 := by
  have hq := s.time
  have hr := zero_lt_one.trans_le s.scale
  rw [abs_of_pos (by positivity),← one_div]
  exact one_div_le_one_div_of_le (by norm_num) s.large

theorem Setup.outside (s : Setup e L c R q K) (Y : Four)
    (hy : ‖Y‖ ≤ hole (c/8)/2 ∨ (2*edge (shearB e))*(1+K) ≤ ‖Y‖) :
    (annularMask (hole (c/8)) (edge (shearB e)*(1+K))).fn (‖Y‖^2) ≠ 1 := by
  have hc := s.small
  have hk := lt_of_lt_of_le (by positivity : (0:ℝ) < c/8) s.ratio
  have hb := zero_lt_one.trans_le (shear_pos e)
  rcases hy with hy|hy
  · rw [annularMask_inner _ (by unfold hole; positivity) (norm_nonneg _) hy]
    exact zero_ne_one
  · rw [mul_assoc] at hy
    rw [annularMask_outer _ (by unfold edge; positivity) hy]
    exact zero_ne_one

theorem packet_jets (hχ : ContDiff ℝ ∞ χ) (e L l c : ℝ) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R q K : ℝ}, Setup e L c R q K → K*q ≤ 1/4 →
    ∀ X Y : Four, BoxJets 3 (B*(2+K)^21*weight X*weight Y) (packet e L R l c q K j χ X Y) := by
  have hf := amplitude_smooth hχ e L l c j
  obtain ⟨A,hA,ha⟩ := compact_boxes hf (domain_compact L c) 3
  obtain ⟨B,hB,hb⟩ := damping_jets (shear_pos e) 3
  refine ⟨2^3*(A*B),by positivity,?_⟩
  intro R q K s hu X Y
  have hc := s.small
  have hk := lt_of_lt_of_le (by positivity : (0:ℝ) < c/8) s.ratio
  have hd := hb s.scale_inverse hk s.time (s.q_small.trans (by norm_num)) X Y
  have hx := weight_pos X
  have hy := weight_pos Y
  have H := (ha _ (s.key_mem hu)).mul hd (hf.comp (contDiff_const.prodMk contDiff_id))
    (damping_smooth _ _ _ _ _ _) hA (by positivity)
  rw [show 2^3*(A*B)*(2+K)^21*weight X*weight Y =
    2^3*(A*(B*(2+K)^(3*3+12)*weight X*weight Y)) by ring]
  exact H

#print axioms packet_smooth
#print axioms packet_window
#print axioms Window.pointwise
#print axioms Setup.scale_inverse
#print axioms Setup.outside
#print axioms packet_jets
end Wigner.Opposing.Tube.Wide
