module
public import CompareRankOne

@[expose] public section

/-! The fixed quarter turn for the metric diag(1,b) interchanges
the two elliptic generators. No reversal of a character is needed. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open WignerPaperISteinStreet
open scoped Topology Matrix.Norms.Operator Real

def shearTurn (e : ℝ) : M := !![0,√(b e); -(√(b e))⁻¹,0]

theorem shearTurn_det (e : ℝ) : (shearTurn e).det = 1 := by
  have h : 0 < b e := by unfold b; positivity
  rw [Matrix.det_fin_two]
  simp [shearTurn,(Real.sqrt_pos.mpr h).ne']

theorem shearTurn_A (e : ℝ) : shearTurn e * A e = A (-e) * shearTurn e := by
  have h : 0 < b e := by unfold b; positivity
  have h' := Real.sqrt_pos.mpr h
  have hneg : b (-e) = b e := by simp [b]
  rw [A_entries,A_entries,hneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearTurn,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> simp [Real.sq_sqrt h.le]

theorem shearTurn_B (e : ℝ) : shearTurn e * B e = B (-e) * shearTurn e := by
  have he (x : ℝ) : B x = A (-x) := by
    rw [A_entries,B_entries]
    simp [b]
  have ht : shearTurn (-e) = shearTurn e := by simp [shearTurn,b]
  rw [he,he]
  simpa only [ht] using shearTurn_A (-e)

theorem shearTurn_surface (e x y : ℝ) :
    shearTurn e * symmetric e x y = symmetric (-e) x y * shearTurn e := by
  have hx : shearTurn e * cx e x = cx (-e) x * shearTurn e := by
    simp [cx,Matrix.mul_add,Matrix.add_mul,shearTurn_A]
  have hy : shearTurn e * half e y = half (-e) y * shearTurn e := by
    simp [half,Matrix.mul_add,Matrix.add_mul,shearTurn_B]
  rw [symmetric,symmetric,← Matrix.mul_assoc,← Matrix.mul_assoc,hy,
    Matrix.mul_assoc (half (-e) y) (shearTurn e) (cx e x),hx,
    ← Matrix.mul_assoc (half (-e) y) (cx (-e) x),
    Matrix.mul_assoc _ (shearTurn e) (half e y),hy,← Matrix.mul_assoc]

def switchMode (e : ℝ) : SpGroup 1 :=
  ⟨modeRepeat 1 (shearTurn e),modeRepeat_sympl 1 (shearTurn_det e)⟩

theorem switchMode_surface (e : ℝ) (z : ℝ × ℝ) :
    switchMode e * modeSurface e z * (switchMode e)⁻¹ = modeSurface (-e) z := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change modeRepeat 1 (shearTurn e) * (modeSurface e z).val =
    (modeSurface (-e) z).val * modeRepeat 1 (shearTurn e)
  rw [modeSurface_val,modeSurface_val,← modeRepeat_mul,← modeRepeat_mul,shearTurn_surface]

#print axioms switchMode_surface
end Flandrin.Graph
