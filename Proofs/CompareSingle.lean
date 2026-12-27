module
public import CompareStrong
public import SupplementGraphSingle

@[expose] public section

/-! The physical family satisfies the single-curve input through
the Weyl packet calculation. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d}

theorem lineBody (hd : 0 < d) : LineBody hd :=
  fun _ _ _ _ hp hq h => single_body hd hp hq h

theorem physical_comparison (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ (N : ℝ) (v : PhysicalH d), 0 < N → ‖v‖ ≤ 1 → Band N v →
      ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        ‖physicalPair P Q x y v - comparisonPair P Q x y v‖ ≤
          C * N * |x| * |y| * (|x|+|y|) :=
  (lineBody hd).comparison hp hq

theorem physical_regular (P Q : Mat d) : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), good P Q p.2 p.1 := by
  have ht : Continuous (fun p : ℝ × ℝ => 1 - paperJ d * mix P Q p.1 p.2) := by
    unfold mix
    fun_prop
  have hu : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), IsUnit (1 - paperJ d * mix P Q p.1 p.2) :=
    (ht.tendsto 0).eventually (Units.isOpen.eventually_mem
      (show IsUnit (1 - paperJ d * mix P Q 0 0) by simp [mix]))
  exact hu.mono fun _ h => (Matrix.isUnit_iff_isUnit_det _).mp h

theorem physical_body (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    BodyLaw hd (physicalPair P Q) P Q :=
  (physical_regular P Q).mono fun _ h => single_body hd hp hq h

theorem physical_axis (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm) :
    ∃ r R L : ℝ, 0 < r ∧ 0 ≤ R ∧ 0 ≤ L ∧
      ∀ (δ y N : ℝ) (v : PhysicalH d), 0 < δ → δ ≤ r → |y| ≤ 2*δ →
      0 < N → ‖v‖ ≤ 1 → Band N v → axisShift hd (physicalPair P Q) v δ y N R L :=
  (physical_body hd (by simpa [IsSymm] using hp.isHermitian.eq) hq).axis hp

#print axioms physical_comparison
#print axioms physical_axis
end Flandrin.Graph
