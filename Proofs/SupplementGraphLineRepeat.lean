module
public import SupplementGraphStreetConclusion
public import SupplementGraphStripOdd

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

/-- Repeating a single mode preserves inversion at every regular point. -/
def repeatMode (d : ℕ) (X : Mat 1) := modeRepeat d (singleMode X)

theorem repeatMode_one (d : ℕ) : repeatMode d 1 = 1 := by
  have h : singleMode 1 = 1 := by rw [←modeRepeat_one 1,singleMode_repeat]
  rw [repeatMode,h,modeRepeat_one]

theorem repeatMode_mul (d : ℕ) (X Y : Mat 1) :
    repeatMode d (X*Y) = repeatMode d X * repeatMode d Y := by
  have h : singleMode (X*Y) = singleMode X * singleMode Y := by
    apply Function.LeftInverse.injective singleMode_repeat
    rw [repeat_singleMode,modeRepeat_mul,repeat_singleMode,repeat_singleMode]
  rw [repeatMode,h,modeRepeat_mul]; rfl

theorem repeatMode_inv (d : ℕ) (X : Mat 1) (hx : IsUnit X.det) :
    repeatMode d X⁻¹ = (repeatMode d X)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [←repeatMode_mul,Matrix.mul_nonsing_inv _ hx,repeatMode_one]

def modeLift (e : ℝ) (u : ℝ × ℝ) (y : ℝ) : M :=
  singleMode (stripCurve (shearAxis 1 e) (shearAxis 1 (-e)) u y)

theorem repeatMode_pencil (d : ℕ) (e : ℝ) (u : ℝ × ℝ) (y : ℝ) :
    repeatMode d (pencil (shearAxis 1 e) (shearAxis 1 (-e)) u y) =
    pencil (shearAxis d e) (shearAxis d (-e)) u y := by
  let X := WignerPaperISteinStreet.J *
    (u.2 • ((2*π) • P e) + (u.1*y) • ((2*π) • Q e))
  have h (n : ℕ) : modeRepeat n X = pencil (shearAxis n e) (shearAxis n (-e)) u y := by
    simp only [X,pencil,mix,modeRepeat_mul,modeRepeat_add,modeRepeat_smul,modeRepeat_P,
      modeRepeat_Q,modeRepeat_J,shearAxis_gram]
  rw [←h,←h,repeatMode,singleMode_repeat]

theorem repeatMode_strip (d : ℕ) (e : ℝ) (u : ℝ × ℝ) (y : ℝ)
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    repeatMode d (stripMatrix (shearAxis 1 e) (shearAxis 1 (-e)) u y) =
    stripMatrix (shearAxis d e) (shearAxis d (-e)) u y := by
  have h (X : Mat 1) : repeatMode d (u.1 • 1 - X) = u.1 • 1 - repeatMode d X ∧
      repeatMode d (u.1 • 1 + X) = u.1 • 1 + repeatMode d X := by
    let Y := singleMode X
    have ht : X = modeRepeat 1 Y := (repeat_singleMode _).symm
    rw [ht,repeatMode,repeatMode,repeatMode]
    simp only [←modeRepeat_one 1,←modeRepeat_smul,←modeRepeat_add,←modeRepeat_sub,singleMode_repeat]
    rw [modeRepeat_sub,modeRepeat_add,modeRepeat_smul,modeRepeat_one]
    exact ⟨rfl,rfl⟩
  rw [stripMatrix,repeatMode_mul,repeatMode_inv _ _ hi,stripMatrix,denominator,denominator,
    (h _).1,(h _).2,repeatMode_pencil]

theorem modeLift_repeat (d : ℕ) (e : ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) {y : ℝ}
    (hi : IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det) :
    modeRepeat d (modeLift e u y) = stripCurve (shearAxis d e) (shearAxis d (-e)) u y := by
  have h := shearAxis_positive 1 e
  change repeatMode d (stripCurve _ _ _ _) = _
  rw [stripCurve,repeatMode_mul,repeatMode_inv _ _ (strip_axis_invertible h _ hu),
    repeatMode_strip _ _ _ _ (denominator_axis h _ hu),repeatMode_strip _ _ _ _ hi,stripCurve]

#print axioms modeLift_repeat
end MatrixStreet
end Flandrin.Graph
