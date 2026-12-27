module
public import OpposingTemporalLocalGuard

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

/-- The packet inequalities follow from ordinary local Fréchet bounds
through order ten. Smoothness of the amplitude is tested only on its
closed support. -/
def AmpBounds (S : Set (ℝ × Plane)) (C p : ℝ) (n : ℕ) (F : Family) :=
  ∀ k ≤ n, ∀ x ∈ S, ‖iteratedFDeriv ℝ k (Function.uncurry F) x‖ ≤ C*p^k

variable {S : Set (ℝ × Plane)} {F : Family} {C p w : ℝ} {n : ℕ}

theorem AmpBounds.spatial_deriv (h : AmpBounds S C p (n+1) F)
    (hs : SmoothFamily F) (i : Bool) : AmpBounds S (C*p) p n (spatial i F) := by
  intro k hk x hx
  let v : ℝ × Plane := (0,axis i)
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hv : ‖v‖ = 1 := by cases i <;> simp [v,axis,Prod.norm_def]
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro f
    change ‖f v‖ ≤ _
    exact (f.le_opNorm v).trans_eq (by rw [hv,mul_one,one_mul])
  have ha := L.norm_iteratedFDeriv_comp_left (n:=k)
    ((hs.fderiv_right (m:=∞) (by simp)).contDiffAt (x:=x)) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at ha
  change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ (Function.uncurry F)) x‖ ≤ _
  refine ha.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
  exact (h (k+1) (by omega) x hx).trans_eq (by rw [pow_succ]; ring)

theorem AmpBounds.ordinary {W : Set ℝ} {V : Set Plane} (hs : SmoothFamily F)
    (h : AmpBounds (W ×ˢ V) C p (n+2) F) (hw : w ∈ W) :
    Ordinary V p w n C F := by
  induction n generalizing F C with
  | zero =>
    refine Ordinary.zero_iff.mpr fun z hz => ?_
    have h₀ := h 0 (by decide) (w,z) ⟨hw,hz⟩
    have h₁ := h 1 (by decide) (w,z) ⟨hw,hz⟩
    have h₂ := h 2 (by decide) (w,z) ⟨hw,hz⟩
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one] at h₀
    rw [norm_iteratedFDeriv_one,pow_one] at h₁
    rw [jet_two_hess] at h₂
    exact ⟨h₀,h₁,h₂⟩
  | succ n ih =>
    refine Ordinary.succ_iff.mpr ⟨ih hs (fun k hk => h k (by omega)),fun i => ?_⟩
    exact ih (spatial.smooth hs i) (h.spatial_deriv hs i)

structure Amplitude (a b c d z₀ z₁ C p : ℝ) (H : ℝ → ℝ → ℝ → ℂ) : Prop where
  nonneg : 0 ≤ C
  support : Stationary.interior a b c d z₀ z₁ (entry H)
  smooth : ∀ x ∈ tsupport (Function.uncurry (entry H)),
    ContDiffAt ℝ ∞ (Function.uncurry (entry H)) x
  derivatives : AmpBounds (regionBox a b c d z₀ z₁) C p 10 (entry H)

theorem Amplitude.packet {a b c d z₀ z₁ L ρ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    (ha : Amplitude a b c d z₀ z₁ C p H) (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 < ρ) (hle : ρ ≤ 1) :
    Packet a b c d z₀ z₁ C L p ρ H := by
  have hs : SmoothFamily (entry H) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (Function.uncurry (entry H))
    · exact ha.smooth x hx
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  refine ⟨hab,hcd,hz,ha.nonneg,hp,hL,hρ,hle,hs,ha.support,?_⟩
  intro w hw
  rw [uIcc_of_le hab] at hw
  exact AmpBounds.ordinary hs ha.derivatives hw

end Flandrin.OpposingTemporal.Stationary.Local
