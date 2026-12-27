module
public import OpposingTemporalGeneralPhase

@[expose] public section

/-!
The first temporal bound for small smooth perturbations of z(1-U/4).
Each second partial derivative in (z,U) may differ from that of the affine
model by 1/16. No structure in the input energy is needed for this part.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

def nearAffine (a b c d z₀ z₁ : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ) :=
  ∀ w ∈ Icc a b, ∀ p ∈ box c d z₀ z₁,
    |coord true (coord true (view Θ)) w p| ≤ 1/16 ∧
    |coord true (coord false (view Θ)) w p+1/4| ≤ 1/16 ∧
    |coord false (coord true (view Θ)) w p+1/4| ≤ 1/16 ∧
    |coord false (coord false (view Θ)) w p| ≤ 1/16

variable {a b c d z₀ z₁ R N C B L p ρ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {Θ : ℝ → ℝ → ℝ → ℝ}

theorem nearAffine.hessian (hf : RegularFamily (view Θ)) (h : nearAffine a b c d z₀ z₁ Θ)
    (x : ℝ) {w : ℝ} (hw : w ∈ Icc a b) :
    Hessian c d z₀ z₁ (3/16) (1/16) (1/16) (phi Θ x w) := by
  intro z hz t ht
  simp only [phi_grad hf]
  have h₁ := (coord.first (coord.smooth hf true) w z t).sub_const (x*(axis true).2)
  have h₂ := (coord.first (coord.smooth hf false) w z t).sub_const (x*(axis false).2)
  have h₃ := (coord.second (coord.smooth hf true) w z t).sub_const (x*(axis true).2)
  have h₄ := (coord.second (coord.smooth hf false) w z t).sub_const (x*(axis false).2)
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,h₃.differentiableAt,h₄.differentiableAt,?_⟩
  rw [h₁.deriv,h₂.deriv,h₃.deriv,h₄.deriv]
  obtain ⟨hu,hv,hi,hj⟩ := h w hw (z,t) ⟨hz,ht⟩
  have hl (v : ℝ) (h : |v+1/4| ≤ 1/16) : 3/16 ≤ |v| := by
    linarith only [(abs_le.mp h).2,neg_le_abs v]
  exact ⟨hu,hl _ hv,hl _ hi,hj⟩

theorem general_tail (h : RegularFamily (view Θ)) (a b c d z₀ z₁ : ℝ) :
    ∃ R N, 1 ≤ R ∧ 0 ≤ N ∧ ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R N (Θ z w) := by
  have hs : IsCompact (Icc a b ×ˢ ([[z₀,z₁]] ×ˢ [[c,d]])) :=
    isCompact_Icc.prod (isCompact_uIcc.prod isCompact_uIcc)
  have h₁ := coord.smooth h false
  have h₂ := coord.smooth h₁ false
  have h₃ := coord.smooth h₂ false
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn h₂.continuous.continuousOn
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn h₃.continuous.continuousOn
  refine ⟨1+2*|A|,|B|+|D|,le_add_of_nonneg_right (by positivity),by positivity,?_⟩
  intro w hw z hz
  refine ⟨fun t => coord false (view Θ) w (z,t),fun t => coord false (coord false (view Θ)) w (z,t),
    fun t => coord false (coord false (coord false (view Θ))) w (z,t),⟨fun t _ => coord.second h w z t,
      fun t _ => coord.second h₁ w z t,fun t _ => coord.second h₂ w z t,
      fun t _ => (coord.second h₃ w z t).continuousAt.continuousWithinAt⟩,?_⟩
  intro t ht
  have hp : (w,z,t) ∈ Icc a b ×ˢ ([[z₀,z₁]] ×ˢ [[c,d]]) := ⟨hw,hz,ht⟩
  simp only [Real.norm_eq_abs] at hA hB hD
  exact ⟨(hA _ hp).trans (by linarith only [le_abs_self A]),
    (hB _ hp).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
    (hD _ hp).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

theorem perturbation_uniform (hf : RegularFamily (view Θ)) (h : nearAffine a b c d z₀ z₁ Θ)
    (hR : 1 ≤ R) (hN : 0 ≤ N) (hB : 1 ≤ B)
    (ht : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R N (Θ z w))
    (hg : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular (box c d z₀ z₁) B 4 (phi Θ x w))
    (hp : Packet a b c d z₀ z₁ C L p ρ H) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      roughCost a b c d z₀ z₁ R N C (3/16) (1/16) (1/16) B * (√L*ρ)*‖f‖ := by
  have hc : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.1,q.1,q.2.2)) := by fun_prop
  have ht' := hp.physical hR hN (hf.continuous.comp hc) ht
  exact temporal_crude ht' (by norm_num : (0:ℝ) < 3/16) (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hB
    (fun x hx w hw => hg x (abs_le.mp (by linarith only [hx])) w (by rwa [uIcc_of_le hp.input]))
    (fun x _ _ hw => h.hessian hf x hw) hp.jet4 f

theorem perturbation_fixed (hf : RegularFamily (view Θ)) (h : nearAffine a b c d z₀ z₁ Θ)
    (C : ℝ) :
    ∃ K, ∀ (p L ρ : ℝ) (H : ℝ → ℝ → ℝ → ℂ), Packet a b c d z₀ z₁ C L p ρ H →
      ∀ f : energy a b, MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
      ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ K * (√L*ρ)*‖f‖ := by
  obtain ⟨R,N,hR,hN,ht⟩ := general_tail hf a b c d z₀ z₁
  obtain ⟨B,hB,hg⟩ := regular_general hf (box.compact c d z₀ z₁) R a b 4
  exact ⟨_,fun _ _ _ _ => perturbation_uniform hf h hR hN hB ht hg⟩

#print axioms perturbation_fixed
end Flandrin.OpposingTemporal.Stationary
