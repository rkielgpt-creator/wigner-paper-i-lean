module
public import StripProfileRate
public import StripProfileDensity

@[expose] public section

/-! Theorem 8.1 stated with the positive part of the upper spectral excess. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology

variable {s : ℝ}

theorem generic_spectral (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    let late := {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      0 < P.excess hs R}
    let sharp := {P : StripProfile s symm boundary | ∀ R, 0 < R → P.excess hs R = 0}
    IsGδ late ∧ late ∈ residual (StripProfile s symm boundary) ∧ Dense late ∧
      IsClosed sharp ∧ IsNowhereDense sharp := by
  intro late sharp
  have hs₀ : sharp = {P : StripProfile s symm boundary | ∀ R, 0 < R →
      ∀ f, ‖f‖ = 1 → mass P R f ≤ 1} := by
    ext P
    simp only [sharp,mem_ofPred_eq]
    refine forall_congr' fun R => forall_congr' fun _ => ?_
    rw [le_antisymm_iff,and_iff_left (P.excess_nonneg hs R),← not_lt,P.excess_pos_iff hs R]
    simp
  rw [hs₀]
  unfold late
  simp_rw [excess_pos_iff]
  exact generic_dense symm boundary hs hs'

#print axioms generic_spectral
end Wigner.Oval.StripProfile
