module
public import CompareInput
public import OpposingNoncommutation
public import WignerSteinStreetRadialDerivativeDot

@[expose] public section

/-! The real symplectic matrices of the opposing pair lie in the
same three-dimensional subgroup in every physical dimension. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open WignerPaperISteinStreet
open scoped Topology Matrix.Norms.Operator Real

def modeRepeat (d : ℕ) (X : M) : Mat d :=
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  fromBlocks (X 0 0 • I) (X 0 1 • I) (X 1 0 • I) (X 1 1 • I)

theorem modeRepeat_one (d : ℕ) : modeRepeat d 1 = 1 := by
  simp [modeRepeat,Matrix.fromBlocks_one]

theorem modeRepeat_add (d : ℕ) (X Y : M) :
    modeRepeat d (X + Y) = modeRepeat d X + modeRepeat d Y := by
  simp [modeRepeat,add_smul,Matrix.fromBlocks_add]

theorem modeRepeat_sub (d : ℕ) (X Y : M) :
    modeRepeat d (X - Y) = modeRepeat d X - modeRepeat d Y := by
  rw [eq_sub_iff_add_eq,← modeRepeat_add,sub_add_cancel]

theorem modeRepeat_smul (d : ℕ) (r : ℝ) (X : M) :
    modeRepeat d (r • X) = r • modeRepeat d X := by
  simp [modeRepeat,mul_smul,Matrix.fromBlocks_smul]

theorem modeRepeat_mul (d : ℕ) (X Y : M) :
    modeRepeat d (X * Y) = modeRepeat d X * modeRepeat d Y := by
  simp [modeRepeat,Matrix.fromBlocks_multiply,Matrix.mul_apply,Fin.sum_univ_two,
    add_smul,mul_smul]
  exact ⟨by module,by module,by module,by module⟩

theorem modeRepeat_transpose (d : ℕ) (X : M) :
    modeRepeat d Xᵀ = (modeRepeat d X)ᵀ := by
  simp [modeRepeat,Matrix.fromBlocks_transpose,Matrix.transpose_smul]

theorem modeRepeat_J (d : ℕ) : modeRepeat d WignerPaperISteinStreet.J = paperJ d := by
  simp [modeRepeat,WignerPaperISteinStreet.J,paperJ]

theorem modeRepeat_P (d : ℕ) (e : ℝ) : modeRepeat d (P e) = shearGram d e := by
  simp [modeRepeat,P,b,shearGram,tiltMatrix,bUpper,Matrix.fromBlocks_transpose,
    Matrix.transpose_smul,Matrix.fromBlocks_multiply,
    add_smul]
  module

theorem modeRepeat_Q (d : ℕ) (e : ℝ) : modeRepeat d (Q e) = shearGram d (-e) := by
  rw [← modeRepeat_P]
  simp [Q,P,b]

theorem modeRepeat_cont (d : ℕ) : Continuous (modeRepeat d) := by
  unfold modeRepeat
  dsimp
  fun_prop

#print axioms modeRepeat_P
#print axioms modeRepeat_Q
#print axioms modeRepeat_mul
end Flandrin.Graph
