module
public import OpposingLowAngularLinear
public import OpposingLowHilbertDiagonal

@[expose] public section

/-! Hilbert bases of the closed angular eigenspaces and their positive
energy copies. The basis is chosen in each degree separately. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace

def harmonicSpace (l : ℕ) : Submodule ℂ TubeAngularL2 :=
  ((angularZonalProj l - 1).toLinearMap).ker

instance (l : ℕ) : CompleteSpace (harmonicSpace l) :=
  (angularZonalProj l - 1).isClosed_ker.completeSpace_coe

theorem harmonicSpace_mem (l : ℕ) (g : TubeAngularL2) :
    g ∈ harmonicSpace l ↔ angularZonalProj l g = g := sub_eq_zero

def harmonicLabels (l : ℕ) : Set (harmonicSpace l) :=
  (exists_hilbertBasis ℂ (harmonicSpace l)).choose

def harmonicBasis (l : ℕ) : HilbertBasis (harmonicLabels l) ℂ (harmonicSpace l) :=
  (exists_hilbertBasis ℂ (harmonicSpace l)).choose_spec.choose

abbrev HarmonicLabel := (l : ℕ) × (harmonicLabels l)

def harmonicVector (i : HarmonicLabel) : TubeAngularL2 :=
  harmonicBasis i.1 i.2

theorem harmonicVector_fixed (i : HarmonicLabel) :
    angularZonalProj i.1 (harmonicVector i) = harmonicVector i :=
  (harmonicSpace_mem _ _).mp (harmonicBasis i.1 i.2).property

theorem harmonicVector_orthonormal : Orthonormal ℂ harmonicVector := by
  constructor
  · intro i
    exact (harmonicBasis i.1).orthonormal.norm_eq_one i.2
  · rintro ⟨l,i⟩ ⟨m,j⟩ h
    by_cases h' : l = m
    · subst m
      have hij : i ≠ j := by
        intro e
        subst j
        exact h rfl
      exact (harmonicBasis l).orthonormal.inner_eq_zero hij
    · have hz := angularZonalProj_orthogonal h'
        (harmonicVector ⟨l,i⟩) (harmonicVector ⟨m,j⟩)
      rwa [harmonicVector_fixed ⟨l,i⟩,harmonicVector_fixed ⟨m,j⟩] at hz

def harmonicCopy (i : HarmonicLabel) : positiveEnergy →ₗᵢ[ℂ] Data Four :=
  radialIsometry (harmonicVector i) (harmonicVector_orthonormal.norm_eq_one i)

theorem harmonicCopy_orthogonal :
    OrthogonalFamily ℂ (fun _ => positiveEnergy) harmonicCopy := by
  intro i j hij f g
  exact cartesianLift_orthogonal (harmonicVector_orthonormal.inner_eq_zero hij) f g

theorem harmonicCopy_field (I : Finset HarmonicLabel) (x : Data Four) :
    ‖liftedField I harmonicVector (fun i => (modeCoeff harmonicCopy x i : positiveEnergy).val)‖ ≤ ‖x‖ :=
  modeCoeff_bessel harmonicCopy_orthogonal x I

theorem harmonicSpace_action (T : Operator Four) (l : ℕ) (f z : Data ℝ)
    (h : ∀ i : harmonicLabels l, T (cartesianLift (harmonicVector ⟨l,i⟩) f) =
      cartesianLift (harmonicVector ⟨l,i⟩) z) (g : TubeAngularL2) :
    T (cartesianLift (angularZonalProj l g) f) = cartesianLift (angularZonalProj l g) z := by
  let y : harmonicSpace l :=
    ⟨angularZonalProj l g,(harmonicSpace_mem l _).mpr (angularZonalProj_idempotent l g)⟩
  have hs := (harmonicBasis l).hasSum_repr y
  let F := T.comp ((angularLift f).comp (harmonicSpace l).subtypeL)
  let G := (angularLift z).comp (harmonicSpace l).subtypeL
  have he (i : harmonicLabels l) : F (harmonicBasis l i) = G (harmonicBasis l i) := h i
  have hF := hs.mapL F
  have hG := hs.mapL G
  simp only [map_smul,he] at hF hG
  exact hF.unique hG

end Flandrin.OpposingTemporal.Stationary.Low
