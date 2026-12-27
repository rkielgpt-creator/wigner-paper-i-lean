module
public import OpposingSmallConjugate
public import OpposingSmallEnergy

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

/-- The physical position shell is at q√R. Its transform uses the
ordinary normalized Fourier frequency divided by Rq. -/
theorem symbol_argument (hR : 0 < R) (hq : 0 < q) (ε : ℝ) (ξ : Cart d) :
    √(paperB ε) • scaleFrequency d hR ξ.ofLp =
      (q*√R) • ((2*π*√(paperB ε)) • ((R*q)⁻¹ • ξ.ofLp)) := by
  have ht : R*q = (q*√R)*√R := by
    rw [mul_assoc,←sq,Real.sq_sqrt hR.le,mul_comm]
  change √(paperB ε) • ((2*π/√R) • ξ.ofLp) = _
  rw [smul_smul,smul_smul,smul_smul,ht,mul_inv_rev]
  congr 1
  have hu := Real.sqrt_pos.mpr hR
  field_simp

def normalizedSymbol (p : EnergyMask) (ε : ℝ) (ξ : Cart d) :=
  (p.fn (‖(2*π*√(paperB ε)) • ξ‖^2) : ℂ)

theorem symbol_match (p : EnergyMask) (hR : 0 < R) (hq : 0 < q) (ε : ℝ) (ξ : Cart d) :
    ((p.physical d (q*√R)).fn (√(paperB ε) • scaleFrequency d hR ξ.ofLp):ℂ) =
      normalizedSymbol p ε ((R*q)⁻¹ • ξ) := by
  rw [symbol_argument hR hq]
  exact congrArg Complex.ofReal
    (p.physical_normalized (mul_pos hq (Real.sqrt_pos.mpr hR))
      ((2*π*√(paperB ε)) • ((R*q)⁻¹ • ξ)))

def shellInner (ε a : ℝ) := (a/2)/(2*π*√(paperB ε))

theorem shellInner_pos (ε : ℝ) {a : ℝ} (ha : 0 < a) : 0 < shellInner ε a :=
  div_pos (half_pos ha) (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr (paperB_pos ε)))

theorem symbol_bound (p : EnergyMask) (ε : ℝ) (ξ : Cart d) :
    ‖normalizedSymbol p ε ξ‖ ≤ 1 := by
  rw [normalizedSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.unit _).1]
  exact (p.unit _).2

theorem symbol_vanish {a : ℝ} (ha : 0 < a) (b ε : ℝ) (ξ : Cart d)
    (h : ‖ξ‖ < shellInner ε a) : normalizedSymbol (annularMask a b) ε ξ = 0 := by
  have ht := mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr (paperB_pos ε))
  have hs : ‖(2*π*√(paperB ε)) • ξ‖ ≤ a/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
    exact (lt_div_iff₀ ht).mp h |>.le
  rw [normalizedSymbol,annularMask_inner b ha (norm_nonneg _) hs,Complex.ofReal_zero]

theorem normalized_annular_shell (d : ℕ) (hR : 0 < R) (hq : 0 < q)
    (ε : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Shell (R*q) (shellInner ε a) (normalized (scaler d hR)
      (transform d ε ((annularMask a b).physical d (q*√R)).position)) :=
  shell_of_symbol hR ε _ (normalizedSymbol (annularMask a b) ε)
    (symbol_bound _ _) (symbol_vanish ha b ε) (symbol_match _ hR hq ε)

#print axioms symbol_match
#print axioms normalized_annular_shell
end Flandrin.OpposingCutoff.Small
