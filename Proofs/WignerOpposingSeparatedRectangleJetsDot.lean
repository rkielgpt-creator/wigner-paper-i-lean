module
public import WignerOpposingSeparatedIBPPolyDot
public import WignerOpposingSeparatedFourierTwoDot

@[expose] public section

/-! Construct the actual two-dimensional Fourier jet record from the
post-g-IBP amplitude. No assumed coefficient estimate: all four root
derivatives have the proved polynomial-exponential bound, and the
explicit support makes the periodic boundary faces vanish. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def separatedRectangleChartDot (p ex ey : E) (x y : ℝ) : E :=
  p+x•ex+y•ey

def separatedRectangleMixedDot (F : E→ℂ) (p ex ey : E)
    (i j : ℕ) (x y : ℝ) : ℂ :=
  separatedDirectionalPowDot ey j (separatedDirectionalPowDot ex i F)
    (separatedRectangleChartDot p ex ey x y)

theorem separatedRectangleMixed_continuous_dot {F : E→ℂ} (hF : ContDiff ℝ ∞ F)
    (p ex ey : E) (i j : ℕ) :
    Continuous (fun z : ℝ×ℝ => separatedRectangleMixedDot F p ex ey i j z.1 z.2) := by
  have hC : Continuous (fun z : ℝ×ℝ => separatedRectangleChartDot p ex ey z.1 z.2) := by
    unfold separatedRectangleChartDot
    fun_prop
  exact (separatedDirectionalPow_smooth_dot
    (separatedDirectionalPow_smooth_dot hF ex i) ey j).continuous.comp hC

theorem separatedRectangleMixed_dx_dot {F : E→ℂ} (hF : ContDiff ℝ ∞ F)
    (p ex ey : E) (i j : ℕ) (x y : ℝ) :
    HasDerivAt (fun u => separatedRectangleMixedDot F p ex ey i j u y)
      (separatedRectangleMixedDot F p ex ey (i+1) j x y) x := by
  let G := separatedDirectionalPowDot ex i F
  have hG : ContDiff ℝ ∞ G := separatedDirectionalPow_smooth_dot hF ex i
  have hQ : ContDiff ℝ ∞ (separatedDirectionalPowDot ey j G) :=
    separatedDirectionalPow_smooth_dot hG ey j
  have h := separatedDirectional_line_dot hQ (p+y•ey) ex x
  have hchart (u : ℝ) : p+y•ey+u•ex=separatedRectangleChartDot p ex ey u y := by
    unfold separatedRectangleChartDot
    abel
  simp only [hchart] at h
  rw [separatedDirectionalPow_comm_dot hG ex ey j] at h
  exact h

theorem separatedRectangleMixed_dy_dot {F : E→ℂ} (hF : ContDiff ℝ ∞ F)
    (p ex ey : E) (i j : ℕ) (x y : ℝ) :
    HasDerivAt (separatedRectangleMixedDot F p ex ey i j x)
      (separatedRectangleMixedDot F p ex ey i (j+1) x y) y :=
  separatedDirectional_line_dot
    (separatedDirectionalPow_smooth_dot
      (separatedDirectionalPow_smooth_dot hF ex i) ey j) (p+x•ex) ey y

theorem separatedRectangleMixed_zero_dot (F : E→ℂ) {S : Set E} (hS : IsClosed S)
    (hF : ∀ p∉S,F p=0) (p ex ey : E) (i j : ℕ) (x y : ℝ)
    (h : separatedRectangleChartDot p ex ey x y∉S) :
    separatedRectangleMixedDot F p ex ey i j x y=0 :=
  separatedDirectionalPow_support_dot _ ey j hS
    (separatedDirectionalPow_support_dot F ex i hS hF) _ h

def separatedRectangleJetsOfSmoothDot (F : E→ℂ) (hF : ContDiff ℝ ∞ F)
    (p ex ey : E) (S : Set E) (hS : IsClosed S)
    (hSupp : ∀ w∉S,F w=0)
    (hX : ∀ y, separatedRectangleChartDot p ex ey 0 y∉S ∧
      separatedRectangleChartDot p ex ey 1 y∉S)
    (hY : ∀ x, separatedRectangleChartDot p ex ey x 0∉S ∧
      separatedRectangleChartDot p ex ey x 1∉S) : SeparatedRectangleJetsDot where
  J := separatedRectangleMixedDot F p ex ey
  continuous_J := fun i _ j _ => separatedRectangleMixed_continuous_dot hF p ex ey i j
  dx_J := fun i _ j _ x y => separatedRectangleMixed_dx_dot hF p ex ey i j x y
  dy_J := fun i _ j _ x y => separatedRectangleMixed_dy_dot hF p ex ey i j x y
  x_face := fun i _ j _ y => by
    rw [separatedRectangleMixed_zero_dot F hS hSupp p ex ey i j 1 y (hX y).2,
      separatedRectangleMixed_zero_dot F hS hSupp p ex ey i j 0 y (hX y).1]
  y_face := fun i _ j _ x => by
    rw [separatedRectangleMixed_zero_dot F hS hSupp p ex ey i j x 1 (hY x).2,
      separatedRectangleMixed_zero_dot F hS hSupp p ex ey i j x 0 (hY x).1]

/-- A single C_N works for all actual base parameters whose support
in the root rectangle lies in the fixed compact chart K.
Outside this chart the derivatives vanish by actual support.
The radius directions include the fixed affine rectangle widths,
so there is no hidden derivative scaling. -/
theorem separatedPostAngular_rectangle_jets_dot {r H B J : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B) (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0 < δ) (K S : Set E) (hK : IsCompact K) (hS : IsClosed S)
    (hHneg : ∀ w∈K,(H w).re ≤ -δ) (hJre : ∀ w∈K,(J w).re=0)
    (hSupp : ∀ w∉S,B w=0) (eg ex ey : E) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q μ, 0 ≤ Q → 0 ≤ μ → ∀ p,
      (∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
        separatedRectangleChartDot p ex ey x y∈S →
        separatedRectangleChartDot p ex ey x y∈K) →
      ∀ i≤2, ∀ j≤2, ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
        ‖separatedRectangleMixedDot (separatedPostAngularDot r H B J Q μ eg N)
          p ex ey i j x y‖ ≤ C*(1+μ)^4 := by
  have hEach (i j : ℕ) := separatedPostAngular_mixed_bound_dot
    hr hH hB hJ hδ K hK hHneg hJre eg ex ey N i j
  choose C hC hEach using hEach
  let Ctot := ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, C i j
  have hCtot : 0 ≤ Ctot := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hC i j))
  have hCij (i j : ℕ) (hi : i≤2) (hj : j≤2) : C i j ≤ Ctot := by
    unfold Ctot
    calc
      _ ≤ ∑ j' ∈ Finset.range 3,C i j' :=
        Finset.single_le_sum (fun j' _ => hC i j') (Finset.mem_range.mpr (by omega))
      _ ≤ _ := Finset.single_le_sum (fun i' _ =>
        Finset.sum_nonneg (fun j' _ => hC i' j')) (Finset.mem_range.mpr (by omega))
  refine ⟨Ctot,hCtot,?_⟩
  intro Q μ hQ hμ p hCov i hi j hj x hx y hy
  by_cases h : separatedRectangleChartDot p ex ey x y∈S
  · have hW := hEach i j Q μ hQ hμ _ (hCov x hx y hy h)
    apply hW.trans
    exact mul_le_mul (hCij i j hi hj)
      (pow_le_pow_right₀ (by linarith : 1≤1+μ) (by omega)) (by positivity) hCtot
  · rw [separatedRectangleMixed_zero_dot _ hS
      (separatedPostAngular_support_dot r H B J Q μ eg N hS hSupp) p ex ey i j x y h]
    simp only [norm_zero]
    positivity

/-- For each actual chart the coefficient sequence has the derived
summable majorant from its actual two-by-two root derivatives. -/
theorem separatedPostAngular_rectangle_fourier_dot {r H B J : E→ℂ}
    (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (hB : ContDiff ℝ ∞ B) (hJ : ContDiff ℝ ∞ J)
    {δ : ℝ} (hδ : 0 < δ) (K S : Set E) (hK : IsCompact K) (hS : IsClosed S)
    (hHneg : ∀ w∈K,(H w).re ≤ -δ) (hJre : ∀ w∈K,(J w).re=0)
    (hSupp : ∀ w∉S,B w=0) (eg ex ey : E) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q μ, 0 ≤ Q → 0 ≤ μ → ∀ p,
      (∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,
        separatedRectangleChartDot p ex ey x y∈S →
        separatedRectangleChartDot p ex ey x y∈K) →
      (∀ y, separatedRectangleChartDot p ex ey 0 y∉S ∧
        separatedRectangleChartDot p ex ey 1 y∉S) →
      (∀ x, separatedRectangleChartDot p ex ey x 0∉S ∧
        separatedRectangleChartDot p ex ey x 1∉S) →
      let F := separatedRectangleMixedDot (separatedPostAngularDot r H B J Q μ eg N)
        p ex ey 0 0
      (∀ m n, ‖separatedDoubleCoeffDot F m n‖ ≤
        C*(1+μ)^4*(separatedFourierWeightDot m*separatedFourierWeightDot n)) ∧
      ∀ x∈Ioc (0:ℝ) 1,∀ y∈Ioc (0:ℝ) 1,
        HasSum (fun v : ℤ×ℤ => separatedDoubleCoeffDot F v.1 v.2*
          separatedUnitModeDot v.1 x*separatedUnitModeDot v.2 y)
          (separatedPostAngularDot r H B J Q μ eg N (separatedRectangleChartDot p ex ey x y)) := by
  obtain ⟨C,hC,hBound⟩ := separatedPostAngular_rectangle_jets_dot
    hr hH hB hJ hδ K S hK hS hHneg hJre hSupp eg ex ey N
  refine ⟨C,hC,?_⟩
  intro Q μ hQ hμ p hCov hX hY
  dsimp only
  let T := separatedRectangleJetsOfSmoothDot _ (separatedPostAngular_smooth_dot hr hH hB hJ Q μ eg N)
    p ex ey S hS (separatedPostAngular_support_dot r H B J Q μ eg N hS hSupp) hX hY
  have hT : separatedRectangleJetBoundDot T (C*(1+μ)^4) :=
    hBound Q μ hQ hμ p hCov
  constructor
  · intro m n
    exact separatedDoubleCoeff_decay_dot T hT m n
  · intro x hx y hy
    exact separatedDoubleCoeff_expansion_dot T (by positivity) hT hx hy

/-- N=6 suffices, with no hidden loss from the g recurrence. -/
theorem separatedDetuning_six_four_decay_dot {μ : ℝ} (hμ : 1 ≤ μ) :
    (1+μ)^4/μ^6 ≤ 16/μ^2 := by
  have hm : 0 < μ := by linarith
  have h := pow_le_pow_left₀ (by positivity : 0≤1+μ) (by linarith : 1+μ≤2*μ) 4
  rw [mul_pow] at h
  calc
    _ ≤ ((2:ℝ)^4*μ^4)/μ^6 := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp [hm.ne']; ring

end

#print axioms separatedRectangleMixed_continuous_dot
#print axioms separatedRectangleMixed_dx_dot
#print axioms separatedRectangleMixed_dy_dot
#print axioms separatedRectangleMixed_zero_dot
#print axioms separatedPostAngular_rectangle_jets_dot
#print axioms separatedPostAngular_rectangle_fourier_dot
#print axioms separatedDetuning_six_four_decay_dot

end Wigner.Opposing.Tube
