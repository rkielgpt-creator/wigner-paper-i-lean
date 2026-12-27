module
public import CompareShears

@[expose] public section

/-! The remaining scalar estimate concerns translations by an explicit
surface on a single copy of Sp(2,ℝ), with normalized Cauchy profiles. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open WignerPaperISteinStreet
open scoped Topology Matrix.Norms.Operator Real

def modeSurface (e : ℝ) (z : ℝ × ℝ) : SpGroup 1 :=
  spImage (modeRepeat 1 (symmetric e (2*π*z.1) (2*π*z.2)))

def modeScalarInput (e : ℝ) : Prop :=
  ∃ ρ r₀ L : ℝ, 0 < ρ ∧ 0 < r₀ ∧ 0 ≤ L ∧
    ∀ R r : ℝ, 1 ≤ R → 0 < r → r ≤ r₀ → ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex),
    ScalarMaskEstimate Measure.haar (spWindow 1 ρ) (spWindow 1 ρ)
      (modeSurface e) s (largerProfile R r n) (smallerProfile R r n) a b r L

theorem modeRepeat_sympl (d : ℕ) {X : M} (hx : X.det = 1) :
    modeRepeat d X ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have he : X * WignerPaperISteinStreet.J * Xᵀ = X.det • WignerPaperISteinStreet.J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [WignerPaperISteinStreet.J,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.det_fin_two] <;> ring
  rw [hx,one_smul] at he
  have h := congrArg (modeRepeat d) he
  rw [modeRepeat_mul,modeRepeat_mul,modeRepeat_J,modeRepeat_transpose,paperJ_eq,
    Matrix.mul_neg,Matrix.neg_mul,neg_inj] at h
  exact SymplecticGroup.mem_iff.mpr h

theorem mode_det (e x y : ℝ) : (symmetric e x y).det = 1 := by
  have hx : (cx e x).det = 1 := by
    rw [Matrix.det_fin_two,cx,A_entries]
    simp [b]
    convert u_sq_add_v_sq x using 1
    ring
  have hy : (half e y).det = 1 := by
    rw [Matrix.det_fin_two,half,B_entries]
    simp [b,h1,h0]
    have hp := sqrt_den_pos y
    field_simp
    rw [sqrt_den_sq]
    unfold den
    ring
  rw [symmetric,Matrix.det_mul,Matrix.det_mul,hx,hy,one_mul,one_mul]

theorem modeSurface_val (e : ℝ) (z : ℝ × ℝ) :
    (modeSurface e z).val = modeRepeat 1 (symmetric e (2*π*z.1) (2*π*z.2)) :=
  spImage_val (modeRepeat_sympl 1 (mode_det _ _ _))

theorem modeSurface_cont (e : ℝ) : Continuous (modeSurface e) := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,modeSurface_val]
  have hx : Continuous (cx e) := continuous_iff_continuousAt.mpr fun x => (cx_deriv e x).continuousAt
  have hy : Continuous (half e) :=
    continuous_iff_continuousAt.mpr fun y => (half_deriv e y).continuousAt
  apply (modeRepeat_cont 1).comp
  unfold symmetric
  fun_prop

theorem modeSurface_zero (e : ℝ) : modeSurface e 0 = 1 := by
  apply Subtype.ext
  rw [modeSurface_val]
  simp [symmetric,half,h0,h1,cx,u,v,den,modeRepeat_one]

#print axioms modeSurface_val
#print axioms modeSurface_cont
#print axioms modeSurface_zero
end Flandrin.Graph
