module
public import CompareBands
public import OffEnergyBound

@[expose] public section

/-! The exact input field of the orthogonal Schur estimate. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV InverseCutoff
variable {d : ℕ} {P Q : Mat d}

theorem Band.scalar {N : ℝ} {u : PhysicalH d} (hu : Band N u) (z : ℂ) :
    Band N (z • u) := by
  intro k hk
  apply hu k
  intro hz
  apply hk
  rw [map_smul]
  change z * (bargmann d u) k = 0
  rw [hz,mul_zero]

theorem profile_input (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (h₁ : SpProfileInput P Q) (h₂ : SpProfileInput Q P) :
    ∃ r₀ B : ℝ, 0 < r₀ ∧ 0 ≤ B ∧
      ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ →
      ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex) (F : PhysicalH d →L[ℂ] PhysicalH d),
      (∀ v, F v = profileVector P Q s R r n a b v) →
      ∀ (i : ℕ) (u : PhysicalH d), Band ((2:ℝ)^i) u → ‖F u‖ ≤ B*‖u‖ := by
  obtain ⟨r₀,B,hr₀,hB,h⟩ := profileVector_bands hd hp hq h₁ h₂
  refine ⟨r₀,B,hr₀,hB,?_⟩
  intro R r hR hr hr' n a b s F hF i u hu
  by_cases hz : u = 0
  · simp [hz]
  let z : ℂ := (‖u‖:ℂ)⁻¹
  have hm : ‖z • u‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
  have hh := h R r ((2:ℝ)^i) hR hr hr' (by positivity) _ hm.le (hu.scalar z) n a b s
  rw [← hF,map_smul,norm_smul,show ‖z‖ = ‖u‖⁻¹ by
    rw [show z = (‖u‖:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,norm_norm],
    inv_mul_le_iff₀ (norm_pos_iff.mpr hz),mul_comm] at hh
  exact hh

#print axioms profile_input
end Flandrin.Graph
