module
public import ShiftCayleyCorner
public import ShiftSandwich

@[expose] public section

/-! Uniform control of the double-shift quotient in a neighborhood
of the four-dimensional origin. Its value on either shift axis is
given by the integrated mixed partial. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV ShiftArgs
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P : Mat d}

theorem coeff_bounds (hd : 0 < d) (hP : P.PosDef) (Q : Mat d) :
    ∃ (c C M : ℝ) (B D : ShiftArgs → Mat d),
      0 < c ∧ c ≤ C ∧ 0 ≤ M ∧ Continuous B ∧ Continuous D ∧
      (∀ x y h k : ℝ, h*k ≠ 0 →
        HasDerivAt (fun t => B (t,y,h,k)) (D (x,y,h,k)) x) ∧
      ∀ᶠ p in 𝓝 (0 : ShiftArgs),
        coeffFamily P Q p = (p.2.2.1*p.2.2.2) • B p ∧ ‖D p‖ ≤ M ∧
        (p.2.2.1*p.2.2.2 ≠ 0 → (B p).PosDef ∧ Sandwich (B p) c C) := by
  obtain ⟨F,hf,ha,he⟩ := extend_flat (coeffFamily_diff P Q) (coeffFamily_flat P Q)
  have h₂ : ContDiff ℝ 2 F := hf.of_le (by norm_num)
  have hp : (average F 0).PosDef := by
    rw [average_zero h₂,corner_eq he]
    exact coeffFamily_positive hP Q
  have hb := continuous_average h₂
  have hd' := continuous_average (smooth_dx hf)
  obtain ⟨c,C,hc,hC,hs⟩ := sandwich_near hd hb hp
  let M := ‖average (dx F) 0‖+1
  have hm : ∀ᶠ p in 𝓝 0, ‖average (dx F) p‖ < M :=
    hd'.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨c,C,M,average F,average (dx F),hc,hC,by unfold M;positivity,hb,hd',
    average_deriv hf ha,?_⟩
  filter_upwards [hs,hm,he] with p hs' hm' he'
  have hfac : coeffFamily P Q p = (p.2.2.1*p.2.2.2) • average F p := by
    rw [← he']
    exact average_factor h₂ ha _ _ _ _
  refine ⟨hfac,hm'.le,fun hn => ⟨hs'.posDef hc ?_,hs'⟩⟩
  have ht := (coeffFamily_hermitian hP.isHermitian Q p).smul
    (show IsSelfAdjoint ((p.2.2.1*p.2.2.2)⁻¹) from by simp [IsSelfAdjoint])
  rwa [hfac,inv_smul_smul₀ hn] at ht

#print axioms coeff_bounds
end Flandrin.Graph
