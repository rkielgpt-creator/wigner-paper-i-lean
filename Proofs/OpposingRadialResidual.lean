module
public import OpposingRadialAssemble
public import OpposingCappedQuadrant

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open ContinuousLinearMap
open scoped InnerProductSpace Topology SchwartzMap

def radialBand (e L R q η l u : ℝ) (j ℓ : ℕ) (χ χz : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (v f : ℝ → ℂ) : ℂ :=
  ∫ p, retainedJointEntry e L R q η j ℓ χ χz E (retainedRescale (R*q^2) v)
    (retainedRescale (R*q^2) f) p ∂retainedJointMeasure q l u

def radialSum (e L R l : ℝ) (j ℓ : ℕ) (χ : ℝ → ℝ) (n : ℕ)
    (s t : Finset ℕ) (w : ℕ → Finset ℕ) (E : ℝ × ℝ → ℝ) (v f : ℝ → ℂ) : ℂ :=
  (∑ k ∈ s, radialBand e L R 1 (unequalEta k) l (2*unequalQ n) j ℓ χ
    (retainedIntermediate l n) E v f) + ∑ m ∈ t, ∑ k ∈ w m,
    radialBand e L R (unequalQ m) (unequalEta k) (1/2) 2 j ℓ χ retainedShell E v f

theorem radial_sum_pair {e R l : ℝ} (he : 0 < e) (hR : 0 < R) (hl : 0 < l)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {E : ℝ × ℝ → ℝ} (hE : Continuous E) {B : ℝ} (hB : ∀ p, |E p| ≤ B)
    (L : ℝ) (j ℓ n : ℕ) (s t : Finset ℕ) (w : ℕ → Finset ℕ)
    (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)) (hv : HasCompactSupport (v:ℝ → ℂ))
    (hf : HasCompactSupport (f:ℝ → ℂ)) :
    retainedWeylSum e L j χ retainedCut (retainedIntermediate l n) retainedShell retainedShell E
      R l (2*unequalQ n) s t w h (angularZonalProj ℓ g) v f =
    radialSum e L R l j ℓ χ n s t w E v f * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  rw [retainedWeylSum,radialSum,add_mul,Finset.sum_mul,Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k _
    exact retained_joint_band he hR one_pos hl _ _ _ _ _ hχ
      (retained_intermediate_smooth _ _).continuous hχs hE hB h g v f hv hf
  · apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact retained_joint_band he hR (zero_lt_one.trans_le (unequalQ_one_le m))
      (show (0:ℝ)<1/2 by norm_num) _ _ _ _ _ hχ retained_shell_smooth.continuous hχs hE hB h g v f hv hf

#print axioms radial_sum_pair
end Wigner.Opposing.Tube
