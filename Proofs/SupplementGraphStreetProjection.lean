module
public import SupplementGraphStreetPrinciple

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

scoped instance matrixMeasurable : MeasurableSpace M := borel _
scoped instance matrixBorel : BorelSpace M := ⟨rfl⟩
scoped instance matrixCountable : SecondCountableTopology M :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))

/-- Dividing the second row by the determinant commutes with right
multiplication by determinant-one matrices. -/
def normalizeRows (A : M) : M :=
  !![1,0;0,A.det⁻¹] * A

theorem normalizeRows_det {A : M} (h : A.det ≠ 0) : (normalizeRows A).det = 1 := by
  rw [normalizeRows,Matrix.det_mul,Matrix.det_fin_two]
  simp [h]

theorem normalizeRows_mul (A : M) {B : M} (h : B.det = 1) :
    normalizeRows (A*B) = normalizeRows A * B := by
  rw [normalizeRows,normalizeRows,Matrix.det_mul,h,mul_one,Matrix.mul_assoc]

theorem normalizeRows_one {A : M} (h : A.det = 1) : normalizeRows A = A := by
  rw [normalizeRows,h,inv_one,show (!![1,0;0,1] : M) = 1 from by
    ext i j;fin_cases i <;> fin_cases j <;> simp,Matrix.one_mul]

theorem normalized_projection :
    ∃ q : M → SpGroup 1, Continuous q ∧ ∀ᶠ A in 𝓝 (1:M),
      (q A).val = modeRepeat 1 (normalizeRows A) := by
  have ha : ∀ᶠ A in 𝓝 (1:M), A.det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.eventually_ne (by simp))
  obtain ⟨u,hu,hn,he⟩ := neighborhood_retraction ha
  have hm (A : M) := modeRepeat_sympl 1 (normalizeRows_det (hn A))
  let q : M → SpGroup 1 := fun A => ⟨_,hm A⟩
  refine ⟨q,?_,?_⟩
  · apply continuous_induced_rng.mpr
    apply (modeRepeat_cont 1).comp (f := fun A => normalizeRows (u A))
    unfold normalizeRows
    apply Continuous.mul _ hu
    have hi := hu.matrix_det.inv₀ hn
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · filter_upwards [he] with A hA
    change modeRepeat 1 (normalizeRows (u A)) = _
    rw [hA,id_eq]

#print axioms normalized_projection
end MatrixStreet
end Flandrin.Graph
