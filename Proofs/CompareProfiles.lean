module
public import CompareHaar
public import ShearVacuumDyadic

@[expose] public section

/-! The scalar input here is only for the actual dyadic Cauchy profiles.
The second independent dyadic index is the first index plus the gap.
Characters may vary, as required when inserting a smooth amplitude. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real
variable {d : ℕ} {P Q : Mat d}

def normalizedOdd (R r : ℝ) (n : ℕ) : ℕ → ℝ → ℂ :=
  oddProfile (R⁻¹/2/(2*π)) r (cutoffScale n)⁻¹

def largerProfile (R r : ℝ) (n : ℕ) (p : MaskIndex) := normalizedOdd R r n p.1
def smallerProfile (R r : ℝ) (n : ℕ) (p : MaskIndex) := normalizedOdd R r n (p.1+p.2)

theorem normalizedOdd_parameters {R r : ℝ} (hR : 1 ≤ R)
    (hr' : r ≤ 1) (n : ℕ) :
    0 < R⁻¹/2/(2*π) ∧ 0 ≤ (cutoffScale n)⁻¹ ∧ (cutoffScale n)⁻¹*r ≤ 1 := by
  have hp := cutoffScale_pos n
  have hR' : 0 < R := by linarith
  refine ⟨by positivity,by positivity,?_⟩
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact hr'.trans (by unfold cutoffScale; simp)

theorem normalizedOdd_local :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ 1 →
      ∀ n j : ℕ, LocalBump (normalizedOdd R r n j) A := by
  obtain ⟨A,h⟩ := oddProfile_family
  have hh (R r : ℝ) (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ 1) (n j : ℕ) :
      LocalBump (normalizedOdd R r n j) A := by
    obtain ⟨ha,hv,hvr⟩ := normalizedOdd_parameters hR hr' n
    exact (h _ _ _ ha hr hv hvr j).1
  exact ⟨A,(hh 1 1 le_rfl one_pos le_rfl 0 0).nonneg,hh⟩

/-- The local singular Radon estimate needed for one order of the
two scales. It tests scalar functions on a fixed symplectic Haar
neighborhood. No physical representation or energy band occurs. -/
def SpProfileInput (P Q : Mat d) : Prop :=
  ∃ ρ r₀ L : ℝ, 0 < ρ ∧ 0 < r₀ ∧ 0 ≤ L ∧
    ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ → ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex),
    SpScalarMask P Q ρ s (largerProfile R r n) (smallerProfile R r n) a b r L

theorem profile_transfer (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm)
    (hscalar : SpProfileInput P Q) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧
      ∀ R r N : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ → 0 < N →
      ∀ v : PhysicalH d, ‖v‖ ≤ 1 → Band N v →
      ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex),
      ‖∑ p ∈ s, bandPiece (physicalPair P Q) v
        (largerProfile R r n) (smallerProfile R r n) a b r p‖ ≤ C := by
  obtain ⟨ρ,u,L,hρ,hu,hL,hh⟩ := hscalar
  obtain ⟨A,hA,ha⟩ := normalizedOdd_local
  obtain ⟨r₀,C,hr₀,hC,h⟩ := sp_transfer hd hp hq hρ hA hL
  refine ⟨min 1 (min u r₀),C,by positivity,hC,?_⟩
  intro R r N hR hr hr' hN v hv hb n a b s
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  obtain ⟨hr₃,hr₄⟩ := le_min_iff.mp hr₂
  exact h r N v hr hr₄ hN hv hb a b s _ _
    (fun p _ => ha R r hR hr hr₁ n p.1)
    (fun p _ => ha R r hR hr hr₁ n (p.1+p.2))
    (fun t _ => hh R r hR hr hr₃ n a b t)

#print axioms normalizedOdd_local
#print axioms profile_transfer
end Flandrin.Graph
