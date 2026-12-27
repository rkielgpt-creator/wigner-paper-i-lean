module
public import OpposingExtNormalize

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set Metric Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped ContDiff

variable {e L c M q u : ℝ}

def params (M q u : ℝ) : Vars := (q,(M*q)⁻¹,u)

theorem parameter_size (s : Wide.Setup e L c M q 1)
    (ha : (M*q)⁻¹ ≤ 4*c) (hu : |u| ≤ 4*c) :
    params M q u ∈ closedBall (0:Vars) (4*c) := by
  have hq := s.time
  have hb := shear_pos e
  have hc := s.small
  have hM := zero_lt_one.trans_le s.scale
  have ht := (le_mul_of_one_le_left hq.le hb).trans s.tight
  rw [mem_closedBall,dist_zero_right,params,Prod.norm_def,Prod.norm_def]
  simp only [Real.norm_eq_abs,abs_of_pos hq,abs_of_pos (by positivity : 0 < (M*q)⁻¹)]
  exact max_le (by linarith) (max_le ha hu)

theorem move_bound (s : Wide.Setup e L c M q 1) (hu : |u| ≤ 4*c)
    {z : ℝ} (hz : z ∈ band) : |move (shearB e) (params M q u) z| ≤ 2 := by
  have hb := zero_lt_one.trans_le (shear_pos e)
  have hc := s.small
  have hq := s.time
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have ht := (center_bounds (shear_pos e) (mul_pos hq hz').le).1
  have hn : 0 < center (shearB e) (q*z)+2 := by linarith
  have hh := mul_le_mul s.tight (pow_le_pow_left₀ hz'.le hz.2 2) (sq_nonneg z) hc.le
  have hd : |Wide.drift (shearB e) q z| ≤ 9*c := by
    unfold Wide.drift
    rw [abs_of_pos (by positivity),div_le_iff₀ hn]
    linarith only [hh,mul_le_mul_of_nonneg_left ht hc.le]
  exact (abs_add_le u (Wide.drift (shearB e) q z)).trans (by linarith only [hd,hu,s.cap])

def gaussian (b : ℝ) (h : Vars) (X Y : Four) (z : ℝ) :=
  Wide.damping b h.2.1 1 h.1 X Y (z,move b h z)

theorem gaussian_smooth {b : ℝ} (hb : 1 ≤ b) (h : Vars) (X Y : Four) :
    ContDiff ℝ ∞ (gaussian b h X Y) :=
  (Wide.damping_smooth _ _ _ _ _ _).comp
    (contDiff_id.prodMk ((move_smooth hb).comp (contDiff_const.prodMk contDiff_id)))

theorem attenuation_bound {C b z : ℝ} {N : ℕ} (hb : 1 ≤ b) (hC : 0 ≤ C)
    (hh : ∀ h ∈ region, ∀ t ∈ band, ∀ j ≤ N,
       ‖iteratedDeriv j (fun x => attenuation b (h,x)) t‖ ≤ C)
    (h : Vars) (hp : h ∈ closedBall (0:Vars) 1) (hq : 0 < h.1) (hq' : h.1 ≤ 1)
    (X Y : Four) (hz : z ∈ band) (hk : |move b h z| ≤ 3) (n : ℕ) (hn : n ≤ N) :
    ‖iteratedDeriv n (fun t => Wide.exponent b h.2.1 1 (P h.1 X Y) (coord Y) (t,move b h t)) z‖ ≤
      (1+64*C)*(2+1)^3*(1+Wide.energy 1 (move b h z) (P h.1 X Y) (coord Y)) := by
  have ht := total_pos X Y
  have hf : ContDiff ℝ ∞ (fun t => attenuation b ((h,data X Y),t)) :=
    (attenuation_smooth hb).comp (contDiff_const.prodMk contDiff_id)
  simp_rw [attenuation_eq]
  rw [iteratedDeriv_const_mul (total X Y:ℂ) (hf.of_le (by simp)).contDiffAt,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have ha := hh (h,data X Y) ⟨hp,data_mem X Y⟩ z hz n hn
  refine (mul_le_mul (total_energy hq hq' hk X Y) ha (norm_nonneg _)
    (by have h₀ := Wide.energy_nonneg 1 (move b h z) (P h.1 X Y) (coord Y); positivity)).trans ?_
  have h₀ := Wide.energy_nonneg 1 (move b h z) (P h.1 X Y) (coord Y)
  nlinarith only [h₀,hC,mul_nonneg h₀ hC]

theorem gaussian_jets (e : ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L c M q u : ℝ}, Wide.Setup e L c M q 1 →
    (M*q)⁻¹ ≤ 4*c → |u| ≤ 4*c → ∀ X Y : Four, ∀ z ∈ band, ∀ n ≤ N,
      ‖iteratedDeriv n (gaussian (shearB e) (params M q u) X Y) z‖ ≤
        B*Wide.weight X*Wide.weight Y := by
  let b := shearB e
  have hb : 1 ≤ b := shear_pos e
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 < Wide.loss b := by unfold Wide.loss; positivity
  have hc' : Wide.loss b ≤ 2 := by unfold Wide.loss; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨C,hC,ht⟩ := Wide.compact_slices (attenuation_smooth hb) region_compact
    (show IsCompact band from isCompact_Icc) N
  refine ⟨(Wide.gaussianCost (Wide.loss b) (1+64*C) N * Wide.decayCost (Wide.loss b/2)) *
    (2+1)^(3*N+12),by unfold Wide.gaussianCost Wide.decayCost; positivity,?_⟩
  intro L c M q u s ha hu X Y z hz n hn
  have hk := (move_bound s hu hz).trans (by norm_num : (2:ℝ)≤3)
  have hq' := s.q_small.trans (by norm_num : (1/24:ℝ) ≤ 1)
  have h := parameter_size s ha hu
  have hp := closedBall_subset_closedBall (by linarith only [s.cap] : 4*c ≤ 1) h
  let r := params M q u
  have hm : ContDiff ℝ ∞ (fun t => move b r t) :=
    (move_smooth hb).comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ (fun t =>
      Wide.exponent b r.2.1 1 (P q X Y) (coord Y) (t,move b r t)) :=
    (Wide.exponent_smooth _ _ _ _ _).comp (contDiff_id.prodMk hm)
  exact Wide.absorb_slice X Y hc hc' (show 1 ≤ 1+64*C by linarith) one_pos hk s.time hq' rfl hf
    (Wide.exponent_gap hb s.scale_inverse hz _ _ _ _)
    (attenuation_bound hb hC ht r hp s.time hq' X Y hz hk) hn

#print axioms parameter_size
#print axioms move_bound
#print axioms gaussian_smooth
#print axioms attenuation_bound
#print axioms gaussian_jets
end Wigner.Opposing.Tube.Ext
