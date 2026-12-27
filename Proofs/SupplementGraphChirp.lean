module
public import SupplementGraphFrame
public import FixedSchwartzWigner
public import FixedCountCombined
public import SympMeasure

@[expose] public section

/-! # The Weyl chirp on arbitrary Schwartz pairs -/
noncomputable section
namespace Flandrin.Graph
open Complex FixedCount FixedCount.Oscillator MeasureTheory Filter WignerPaperIFixedPacket Set
open scoped ComplexConjugate ComplexInnerProductSpace SchwartzMap

variable {d : ℕ}

def radialSymbol (s : Fin d → ℝ) (x : PhaseX d) : ℂ :=
  exp (↑(quadraticWindow s x) * I)

theorem radialSymbol_cont (s : Fin d → ℝ) : Continuous (radialSymbol s) := by
  unfold radialSymbol quadraticWindow
  fun_prop

theorem radialSymbol_norm (s : Fin d → ℝ) (x : PhaseX d) : ‖radialSymbol s x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem packet_scaling (F G : PhysicalH d) (u v : ℂ) (x : PhaseX d) :
    wignerPhase (u • F) (v • G) x = (u * conj v) * wignerPhase F G x := by
  have he (f g : PhysicalH d) : wignerPhase f g x = ((Real.pi:ℂ)⁻¹)^d *
      ⟪phaseReflect (qCoord x) (pCoord x) g,f⟫ :=
    wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl _ _
  rw [he,he,map_smul,inner_smul_left,inner_smul_right]
  ring

theorem radial_packet (s : Fin d → ℝ) (z w : Fin d → ℂ) (u v : ℂ) :
    (∫ x, radialSymbol s x * wignerPhase (u • packetLp z) (v • packetLp w) x ∂phaseVolume d) =
      ⟪v • packetLp w,operator s (u • packetLp z)⟫ := by
  simp_rw [packet_scaling,mul_left_comm (radialSymbol s _) (u*conj v),
    integral_const_mul]
  rw [map_smul,inner_smul_right,inner_smul_left]
  unfold radialSymbol
  rw [physical_multiplier]
  ring

theorem radial_span (s : Fin d → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    (z : α → Fin d → ℂ) (w : β → Fin d → ℂ) (u : α → ℂ) (v : β → ℂ) :
    (∫ x, radialSymbol s x *
      wignerPhase (∑ i, u i • packetLp (z i)) (∑ j, v j • packetLp (w j)) x ∂phaseVolume d) =
    ⟪∑ j, v j • packetLp (w j),operator s (∑ i, u i • packetLp (z i))⟫ := by
  have hi (i : α) (j : β) : Integrable
      (fun x => radialSymbol s x *
        wignerPhase (u i • packetLp (z i)) (v j • packetLp (w j)) x) (phaseVolume d) := by
    simp_rw [packet_scaling]
    exact ((wigner_packet_integrable (z i) (w j)).const_mul _).bdd_mul (c := 1)
      (radialSymbol_cont s).aestronglyMeasurable
      (Eventually.of_forall fun x => (radialSymbol_norm _ _).le)
  simp_rw [wignerPhase_finite,Finset.mul_sum,map_sum,inner_sum,sum_inner]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun _ _ => radial_packet _ _ _ _ _

#print axioms radial_span
end Flandrin.Graph
