module
public import ShearVacuumCoherent
@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Flandrin Flandrin.Graph Complex MeasureTheory Matrix Filter
open scoped ComplexInnerProductSpace Matrix Topology

theorem samePartials {p : XYDot} {f g : XYDot → ℂ} (h : f =ᶠ[𝓝 p] g) (α : Fin 4) :
    coherentDerivativeDot α f p = coherentDerivativeDot α g p := by
  have hp (v : XYDot) : coherentPartialDot v f =ᶠ[𝓝 p] coherentPartialDot v g := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with x hx
    unfold coherentPartialDot
    rw [hx]
  unfold coherentDerivativeDot
  rw [h.eq_of_nhds, (hp axisXDot).eq_of_nhds, (hp axisYDot).eq_of_nhds]
  have hxy : coherentPartialDot axisYDot (coherentPartialDot axisXDot f) p =
      coherentPartialDot axisYDot (coherentPartialDot axisXDot g) p :=
    congrArg (fun e : XYDot →L[ℝ] ℂ => e axisYDot) ((hp axisXDot).fderiv_eq (𝕜:=ℝ))
  rw [hxy]

variable {d : ℕ}
def physicalKernel (P Q : Mat d) (z w : Fin d → ℂ) (p : XYDot) :=
  ⟪normalizedCoherentDot w, physicalFamily P Q p (normalizedCoherentDot z)⟫

theorem physical_four (P Q : Mat d) (hP : P.IsSymm) (hQ : Q.IsSymm)
    {a : ℝ} (ha : 0 < a) :
    ∃ r q C : ℝ, 0 < r ∧ 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ p : XYDot, dist p 0 < r → ∀ z w : Fin d → ℂ, ∀ α : Fin 4,
      ‖coherentDerivativeDot α (physicalKernel P Q
        (weightedCoherentRightDot a z) (weightedCoherentLeftDot a w)) p‖ ≤
        C * Real.exp (q*(coherentSqSumDot z + coherentSqSumDot w)/2) ∧
      ‖coherentDerivativeDot α (physicalKernel P Q
        (weightedCoherentLeftDot a z) (weightedCoherentRightDot a w)) p‖ ≤
        C * Real.exp (q*(coherentSqSumDot z + coherentSqSumDot w)/2) := by
  obtain ⟨s,hs,hs'⟩ := coherent_physical_local P Q hP hQ
  obtain ⟨r,q,C,hr,hq,hq',hC,H⟩ := normalizedCayley_four_derivative_envelope_dot P Q
    (Matrix.isHermitian_iff_isSymm.mpr hP) (Matrix.isHermitian_iff_isSymm.mpr hQ) ha
  refine ⟨min r s,q,C,lt_min hr hs,hq,hq',hC,?_⟩
  intro p hp z w α
  have h (u v : Fin d → ℂ) : coherentDerivativeDot α (physicalKernel P Q u v) p =
      coherentDerivativeDot α (fun x => normalizedCayleyWeylDot (Matrix.J (Fin d) ℝ)
          (coherentPhaseXYDot P Q x) u v) p := by
    apply samePartials
    filter_upwards [Metric.isOpen_ball.mem_nhds (show p ∈ Metric.ball (0:XYDot) s from
      (lt_min_iff.mp hp).2)] with x hx
    exact hs' x hx u v
  rw [h, h]
  exact H p (lt_min_iff.mp hp).1 z w α

#print axioms physical_four
end Wigner.SupplementPV
