module
public import WignerSupplementOrderedMaskAuthorVectorDot
public import WignerSupplementActualOddSquareFiniteControlDot
public import CompareExtension
public import ShearVacuumCoherent

@[expose] public section

/-! Use the author's *already verified* actual strong extension
and physical family in the finite-mask CLM compatibility theorem.
No new graph, differential, or global unitary representation
is introduced. The inline vector expression is the literal
profileVector definition announced by the author; its named
adapter can be added only at the committed CompareInput pin. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount Filter MeasureTheory Set
open scoped Real Topology Matrix

theorem physicalPair_eq_physicalFamily_apply_dot {d : ℕ} (P Q : Mat d)
    (p : ℝ × ℝ) (v : PhysicalH d) :
    physicalPair P Q p.1 p.2 v = physicalFamily P Q p v := by
  simp [physicalPair,physicalFamily,mix,coherentPhaseXYDot]

/-- A single radius, extension and strong-continuity proof
for all ordered masks, independent profile families and
character frequencies. -/
theorem authorOrderedCLM_exists_dot {d : ℕ} (hd : 0 < d)
    (P Q : Mat d) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∃ (r₀ : ℝ) (U : LocalFamily d), 0 < r₀ ∧
      ∃ hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v),
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ →
        U p.1 p.2 = physicalPair P Q p.1 p.2) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : ℕ → ℝ → ℂ) (A : ℝ)
          (hψ : ∀ i, LocalBump (ψ i) A) (hχ : ∀ i, LocalBump (χ i) A)
          (a b : ℝ) (v : PhysicalH d),
        finiteLocalMaskCLMDot U s (orderedProfileLeftDot ψ) (orderedProfileRightDot χ)
          A a b r hU (fun p _ => orderedProfileLeft_local_dot hψ p)
            (fun p _ => orderedProfileRight_local_dot hχ p) v =
          separatedPhysicalVectorIntegralDot (physicalFamily P Q) (absoluteOrderedMaskDot s) r
            (separatedAuthorBumpDot ψ a r) (separatedAuthorBumpDot χ b r) v := by
  obtain ⟨U,hU,he⟩ := physical_extension hd hP hQ
  obtain ⟨R,hR,hc⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let r₀ := R/2
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hm (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r₀) (hy : |p.2| ≤ 2*r₀) :
      U p.1 p.2 = physicalPair P Q p.1 p.2 := by
    apply hc (x:=p)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le hx hy).trans (by unfold r₀; linarith)
  refine ⟨r₀,U,hr₀,hU,hm,?_⟩
  intro r hr hrr s ψ χ A hψ hχ a b v
  apply orderedMaskCLM_eq_authorVector_dot U (physicalFamily P Q) s ψ χ A a b r hr hU
  · intro p hx hy w
    have hx' : |p.1| ≤ 2*r₀ := by linarith
    have hy' : |p.2| ≤ 2*r₀ := by linarith
    rw [hm p hx' hy',physicalPair_eq_physicalFamily_apply_dot]
  · exact hψ
  · exact hχ

/-- Actual odd profiles, including the floating physical cutoff
R and exact regularization index n. The right side is the
author's announced profileVector for absoluteOrderedMaskDot s. -/
theorem actualOddOrderedCLM_author_exists_dot {d : ℕ} (hd : 0 < d)
    (P Q : Mat d) (hP : P.IsSymm) (hQ : Q.IsSymm) :
    ∃ (r₀ : ℝ) (U : LocalFamily d), 0 < r₀ ∧
      ∃ hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v),
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ →
        U p.1 p.2 = physicalPair P Q p.1 p.2) ∧
      ∀ r R : ℝ, 0 < r → r ≤ r₀ → r ≤ 1 → 1 ≤ R →
        ∀ (n : ℕ) (s : Finset MaskIndex)
          (a b : ℝ), ∃ (hψ : ∀ p ∈ s, LocalBump (actualOddLeftDot r R n p) actualOddProfileBudgetDot)
          (hχ : ∀ p ∈ s, LocalBump (actualOddRightDot r R n p) actualOddProfileBudgetDot),
          ∀ v : PhysicalH d,
          finiteLocalMaskCLMDot U s (actualOddLeftDot r R n) (actualOddRightDot r R n)
            actualOddProfileBudgetDot a b r hU hψ hχ v =
          separatedPhysicalVectorIntegralDot (physicalFamily P Q) (absoluteOrderedMaskDot s) r
            (separatedAuthorBumpDot (actualCentralOddProfileDot r R n) a r)
            (separatedAuthorBumpDot (actualCentralOddProfileDot r R n) b r) v := by
  obtain ⟨r₀,U,hr₀,hU,hm,h⟩ := authorOrderedCLM_exists_dot hd P Q hP hQ
  refine ⟨r₀,U,hr₀,hU,hm,?_⟩
  intro r R hr hrr hr1 hR n s a b
  have hp (i : ℕ) : LocalBump (actualCentralOddProfileDot r R n i) actualOddProfileBudgetDot :=
    (actualOddProfileBudget_spec_dot.2 r R hr hr1 hR n i).1
  refine ⟨fun p _ => orderedProfileLeft_local_dot hp p,
    fun p _ => orderedProfileRight_local_dot hp p,?_⟩
  intro v
  exact h r hr hrr s _ _ _ hp hp a b v

#print axioms physicalPair_eq_physicalFamily_apply_dot
#print axioms authorOrderedCLM_exists_dot
#print axioms actualOddOrderedCLM_author_exists_dot
end Flandrin.InverseCutoff
