module
public import SupplementGraphStreetCharacter

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal

variable {d : ℕ}

def streetCharacter (a b : ℝ) (x : ℝ × ℝ) := shiftCharacterDot a x.1 * shiftCharacterDot b x.2

theorem streetCharacter_add (a b : ℝ) (x y : ℝ × ℝ) :
    streetCharacter a b (x+y) = streetCharacter a b x * streetCharacter a b y := by
  simp only [streetCharacter,shiftCharacterDot,Prod.fst_add,Prod.snd_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem streetCharacter_norm (a b : ℝ) (x : ℝ × ℝ) : ‖streetCharacter a b x‖ = 1 := by
  rw [streetCharacter,norm_mul,shiftCharacter_norm_dot,shiftCharacter_norm_dot,one_mul]

variable {G : Type*} [MeasurableSpace G] [Mul G] {μ : Measure G}
  {S T : Set G} {g : ℝ × ℝ → G} {s : Finset MaskIndex}
  {ψ χ : MaskIndex → ℝ → ℂ} {A r R L : ℝ}

theorem maskKernel_character (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r : ℝ) :
    maskKernel s ψ χ a b r = fun z =>
      maskKernel s ψ χ 0 0 r z * streetCharacter a b (maskMap s id r z) := by
  funext z
  simp only [maskKernel,maskWeight,maskMap,id_eq,maskArgs,streetCharacter,shiftCharacterDot,
    zero_mul,ofReal_zero,Complex.exp_zero,mul_one,mul_assoc]
  ring

def StreetMask (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (r R L : ℝ) : Prop :=
  StreetEstimate μ volume S T (closedBall (0:ℝ × ℝ) R) (closedBall 0 (2*R))
    (maskMeasure s) (maskMap s g r) (maskMap s id r) (maskKernel s ψ χ 0 0 r) L

def streetCost (R L : ℝ) :=
  coordinateCost L (volume (closedBall (0:ℝ × ℝ) R)) (volume (closedBall (0:ℝ × ℝ) (2*R)))

theorem StreetMask.modulate [SFinite μ] (h : StreetMask μ S T g s ψ χ r R L)
    (hr : 0 < r) (hR : 2*r ≤ R)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A) (hχ : ∀ p ∈ s, LocalBump (χ p) A) (a b : ℝ) :
    ScalarMaskEstimate μ S T g s ψ χ a b r (streetCost R L) := by
  have hp : 0 < R := by linarith
  unfold ScalarMaskEstimate
  rw [maskKernel_character]
  unfold StreetMask at h
  apply h.character measurableSet_closedBall measurableSet_closedBall
    (measure_closedBall_pos volume _ hp).ne'
    (isCompact_closedBall _ _).measure_ne_top (isCompact_closedBall _ _).measure_ne_top
    (streetCharacter a b) (by unfold streetCharacter shiftCharacterDot;fun_prop)
    (streetCharacter_add a b) (streetCharacter_norm a b)
  intro u hu z hz
  have hs := maskArgs_small hr z.1 (maskWeight_support
    (hψ z.1 z.1.2) (hχ z.1 z.1.2) 0 0 r (z := z.2) hz)
  have ht : ‖maskMap s id r z‖ ≤ R := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hs.1.trans hR) (hs.2.trans hR)
  rw [mem_closedBall,dist_zero_right] at hu ⊢
  exact (norm_add_le _ _).trans (by linarith)

#print axioms StreetMask.modulate
end Flandrin.Graph
