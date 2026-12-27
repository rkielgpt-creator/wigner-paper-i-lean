module
public import CompareScalar

@[expose] public section

/-! The diagonal embedding of the rank-one symplectic group. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open WignerPaperISteinStreet
open scoped Topology Matrix.Norms.Operator Real

def singleMode (U : Mat 1) : M :=
  !![U (.inl 0) (.inl 0), U (.inl 0) (.inr 0);
     U (.inr 0) (.inl 0), U (.inr 0) (.inr 0)]

theorem singleMode_repeat (X : M) : singleMode (modeRepeat 1 X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singleMode,modeRepeat]

theorem repeat_singleMode (U : Mat 1) : modeRepeat 1 (singleMode U) = U := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [singleMode,modeRepeat]

theorem modeRepeat_sympl_of_one (d : ℕ) (X : M)
    (hx : modeRepeat 1 X ∈ Matrix.symplecticGroup (Fin 1) ℝ) :
    modeRepeat d X ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have h : X * WignerPaperISteinStreet.J * Xᵀ = WignerPaperISteinStreet.J := by
    apply Function.LeftInverse.injective singleMode_repeat
    rw [modeRepeat_mul,modeRepeat_mul,modeRepeat_transpose,modeRepeat_J,paperJ_eq,
      Matrix.mul_neg,Matrix.neg_mul,SymplecticGroup.mem_iff.mp hx]
  apply SymplecticGroup.mem_iff.mpr
  have he := congrArg (modeRepeat d) h
  rw [modeRepeat_mul,modeRepeat_mul,modeRepeat_J,modeRepeat_transpose,paperJ_eq,
    Matrix.mul_neg,Matrix.neg_mul,neg_inj] at he
  exact he

def diagonalMode (d : ℕ) (S : SpGroup 1) : SpGroup d :=
  ⟨modeRepeat d (singleMode S.val),modeRepeat_sympl_of_one d _
    (by rw [repeat_singleMode]; exact S.property)⟩

theorem diagonalMode_mul (d : ℕ) (S T : SpGroup 1) :
    diagonalMode d (S*T) = diagonalMode d S * diagonalMode d T := by
  have he : singleMode (S*T).val = singleMode S.val * singleMode T.val := by
    apply Function.LeftInverse.injective singleMode_repeat
    rw [modeRepeat_mul,repeat_singleMode,repeat_singleMode,repeat_singleMode]
    rfl
  apply Subtype.ext
  change modeRepeat d (singleMode (S*T).val) = modeRepeat d (singleMode S.val) *
    modeRepeat d (singleMode T.val)
  rw [he,modeRepeat_mul]

theorem diagonalMode_cont (d : ℕ) : Continuous (diagonalMode d) := by
  have h : Continuous singleMode := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [singleMode] <;> fun_prop
  apply continuous_induced_rng.mpr
  exact ((modeRepeat_cont d).comp h).comp continuous_subtypeVal

theorem diagonalMode_eq (d : ℕ) (e : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ), diagonalMode d (modeSurface e z) =
      comparisonG (shearAxis d e) (shearAxis d (-e)) z := by
  have hs (a : ℝ) : (shearAxis d a).IsSymm := by
    simpa [IsSymm] using (shearAxis_positive d a).isHermitian.eq
  filter_upwards [mode_comparison d e,comparisonC_symplectic (hs e) (hs (-e))]
    with z he hz
  apply Subtype.ext
  change modeRepeat d (singleMode (modeSurface e z).val) = (spImage _).val
  rw [modeSurface_val,singleMode_repeat,spImage_val hz,he]

#print axioms diagonalMode_mul
#print axioms diagonalMode_cont
#print axioms diagonalMode_eq
end Flandrin.Graph
