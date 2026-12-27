module
public import WignerSupplementActualGeneratedFiniteFramesDot

@[expose] public section

/-! Actual two individual left logarithmic derivative curves
take their values in the generated pure Lie subalgebra of the
symmetric product. In particular the half curve Y is not put
in the generated algebra by assumption: its coefficients are
recovered from the actual Y² pure side using the already proved
radial adjoint recurrence. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset Set
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem ordinaryTaylorCoeff_t_smul_succ_dot (f : ℝ → E) (n : ℕ) (hf : ContDiffAt ℝ ∞ f 0) :
    ordinaryTaylorCoeffDot (fun t : ℝ => t • f t) (n+1) = ordinaryTaylorCoeffDot f n := by
  rw [ordinaryTaylorCoeff_smul_dot (fun t : ℝ => t) f (n+1) contDiffAt_id hf]
  rw [Finset.sum_eq_single 1]
  · rw [ordinaryTaylorCoeff_id_dot,ite_eq_left rfl,one_smul,
      Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  · intro k _ hk
    simp [ordinaryTaylorCoeff_id_dot,hk]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- If every ordinary Taylor coefficient of an actual analytic
curve lies in a fixed closed submodule, the curve itself takes
values there on a genuine neighborhood. -/
theorem ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot
    (f : ℝ → E) (P : Submodule ℝ E) (hc : IsClosed (P : Set E))
    (hf : AnalyticAt ℝ f 0) (hcoeff : ∀ n, ordinaryTaylorCoeffDot f n ∈ P) :
    ∀ᶠ t : ℝ in 𝓝 0, f t ∈ P := by
  obtain ⟨p,r,hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hp.r_pos] with t ht
  apply hc.mem_of_tendsto (ordinaryTaylorCoeff_hasSum_onBall_dot f p r hp t ht)
  refine Eventually.of_forall fun s => ?_
  exact P.sum_mem fun n _ => P.smul_mem _ (hcoeff n)

#print axioms ordinaryTaylorCoeff_t_smul_succ_dot
#print axioms ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset Set
open scoped Matrix.Norms.Operator Topology ContDiff BigOperators
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperMatrixLeftBodyDot {d : ℕ} (Z : ℝ → Mat d) (t : ℝ) : Mat d :=
  (Z t)⁻¹ * deriv Z t

theorem paperMatrixLeftBody_analytic_dot {d : ℕ} (Z : ℝ → Mat d)
    (hZ : AnalyticAt ℝ Z 0) (hZ₀ : Z 0 = 1) :
    AnalyticAt ℝ (paperMatrixLeftBodyDot Z) 0 :=
  (paperMatrixCurve_inverse_analytic_dot Z hZ hZ₀).mul hZ.deriv

/-- True radial coefficients of each individual curve belong
to the appropriate pure bidegree subspace of the actual
symmetric matrix body's coefficients. -/
theorem paperActualPureRadialBodies_grade_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1)
    (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let A := fun k => W k 0
    let B := fun k => W 0 k
    ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) n ∈
      pureBracketGradeDot (forgetContinuousBracketDot (paperMatrixAdDot d)) A B (n,0) ∧
    ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y) n ∈
      pureBracketGradeDot (forgetContinuousBracketDot (paperMatrixAdDot d)) A B (0,n) := by
  let Lx := ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X)
  let Ly := ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y)
  let Ax := fun n => (ordinaryTaylorCoeffDot (paperMatrixAdjointDot X) n).toLinearMap
  let Ay := fun n => (ordinaryTaylorCoeffDot (paperMatrixAdjointDot Y) n).toLinearMap
  let br := forgetContinuousBracketDot (paperMatrixAdDot d)
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k => W k 0
  let B := fun k => W 0 k
  let Grade := pureBracketGradeDot br A B
  have hXf : FormalRadialAdjointDot br Lx Ax :=
    formalRadialAdjoint_of_actual_ode_dot (paperMatrixAdDot d)
      (paperMatrixRadialBodyDot X) (paperMatrixAdjointDot X)
      (paperMatrixRadialBody_analytic_dot X hX hX₀).contDiffAt
      (paperMatrixAdjoint_analytic_dot X hX hX₀).contDiffAt
      (paperMatrixRadialBody_zero_dot X) (paperMatrixAdjoint_zero_dot hX₀)
      (paperMatrixAdjoint_radial_ode_dot X hX hX₀)
  have hYf : FormalRadialAdjointDot br Ly Ay :=
    formalRadialAdjoint_of_actual_ode_dot (paperMatrixAdDot d)
      (paperMatrixRadialBodyDot Y) (paperMatrixAdjointDot Y)
      (paperMatrixRadialBody_analytic_dot Y hY hY₀).contDiffAt
      (paperMatrixAdjoint_analytic_dot Y hY hY₀).contDiffAt
      (paperMatrixRadialBody_zero_dot Y) (paperMatrixAdjoint_zero_dot hY₀)
      (paperMatrixAdjoint_radial_ode_dot Y hY hY₀)
  have hEq (i j : ℕ) : W i j = symmetricRadialBodyCoeffDot Lx Ly Ax Ay i j := by
    dsimp only [W,Lx,Ly,Ax,Ay]
    rw [paperOrdinaryBivariateTaylorCoeff_congr_dot
      (paperActualSymmetricMatrixBody_eventually_eq_dot X Y hX hY hX₀ hY₀)]
    exact actualSymmetricRadialBody_coeff_dot _ _ _ _
      (paperMatrixRadialBody_analytic_dot X hX hX₀).contDiffAt
      (paperMatrixRadialBody_analytic_dot Y hY hY₀).contDiffAt
      (paperMatrixAdjoint_analytic_dot X hX hX₀).contDiffAt
      (paperMatrixAdjoint_analytic_dot Y hY hY₀).contDiffAt i j
  have hbr : ∀ i j k l : ℕ, ∀ v w : Mat d, v ∈ Grade (i,j) → w ∈ Grade (k,l) →
      br v w ∈ Grade (i+k,j+l) := pureBracketGrade_bracket_dot br A B
  have hPureY (k : ℕ) (hk : 0 < k) :
      symmetricRadialBodyCoeffDot Lx Ly Ax Ay 0 k ∈ Grade (0,k) := by
    rw [←hEq]
    exact pureBracketGrade_second_dot br A B k hk
  refine ⟨?_,(adjoint_second_grade_dot br Lx Ly Ax Ay hXf hYf Grade hPureY hbr n).1⟩
  change Lx n ∈ Grade (n,0)
  by_cases hn : n = 0
  · subst n
    rw [hXf.body_zero]
    exact (Grade (0,0)).zero_mem
  · rw [←symmetricRadialBody_first_dot hXf hYf n,←hEq]
    exact pureBracketGrade_first_dot br A B n (Nat.pos_of_ne_zero hn)

/-- Coefficient membership for the ordinary nonradial left
logarithmic derivatives. The shift of one coefficient is exact
and does not divide a field by t at the origin. -/
theorem paperActualPureLeftBodies_coeff_mem_generated_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1)
    (n : ℕ) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let G := paperGeneratedPureLieDot (fun k => W k 0) (fun k => W 0 k)
    ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot X) n ∈ G ∧
    ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot Y) n ∈ G := by
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let A := fun k => W k 0
  let B := fun k => W 0 k
  have h := paperActualPureRadialBodies_grade_dot X Y hX hY hX₀ hY₀ (n+1)
  dsimp only at h
  rw [paperMatrixAd_forget_eq_lie_dot d] at h
  have hx : ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot X) (n+1) =
      ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot X) n :=
    ordinaryTaylorCoeff_t_smul_succ_dot _ n (paperMatrixLeftBody_analytic_dot X hX hX₀).contDiffAt
  have hy : ordinaryTaylorCoeffDot (paperMatrixRadialBodyDot Y) (n+1) =
      ordinaryTaylorCoeffDot (paperMatrixLeftBodyDot Y) n :=
    ordinaryTaylorCoeff_t_smul_succ_dot _ n (paperMatrixLeftBody_analytic_dot Y hY hY₀).contDiffAt
  rw [hx,hy] at h
  have hle (i j : ℕ) : pureBracketGradeDot paperLiePureBracketDot A B (i,j) ≤
      (paperGeneratedPureLieDot A B).toSubmodule := by
    apply Submodule.span_mono
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩
  exact ⟨hle (n+1) 0 h.1,hle 0 (n+1) h.2⟩

/-- Actual local ordinary logarithmic derivatives of X and the
half curve Y lie in the actual generated pure Lie subalgebra,
including at the origin, by closedness and genuine analytic
Taylor convergence. -/
theorem paperActualPureLeftBodies_eventually_mem_generated_dot {d : ℕ} (X Y : ℝ → Mat d)
    (hX : AnalyticAt ℝ X 0) (hY : AnalyticAt ℝ Y 0) (hX₀ : X 0 = 1) (hY₀ : Y 0 = 1) :
    let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
    let G := paperGeneratedPureLieDot (fun k => W k 0) (fun k => W 0 k)
    (∀ᶠ t : ℝ in 𝓝 0, paperMatrixLeftBodyDot X t ∈ G) ∧
    (∀ᶠ t : ℝ in 𝓝 0, paperMatrixLeftBodyDot Y t ∈ G) := by
  let W := ordinaryBivariateTaylorCoeffDot (paperActualSymmetricMatrixBodyDot X Y)
  let P := (paperGeneratedPureLieDot (fun k => W k 0) (fun k => W 0 k)).toSubmodule
  have hc : IsClosed (P : Set (Mat d)) := P.isClosed_of_finiteDimensional
  exact ⟨ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot _ P hc
    (paperMatrixLeftBody_analytic_dot X hX hX₀)
    (fun n => (paperActualPureLeftBodies_coeff_mem_generated_dot X Y hX hY hX₀ hY₀ n).1),
    ordinaryTaylorCoeff_eventually_mem_closedSubmodule_dot _ P hc
    (paperMatrixLeftBody_analytic_dot Y hY hY₀)
    (fun n => (paperActualPureLeftBodies_coeff_mem_generated_dot X Y hX hY hX₀ hY₀ n).2)⟩

#print axioms paperMatrixLeftBody_analytic_dot
#print axioms paperActualPureRadialBodies_grade_dot
#print axioms paperActualPureLeftBodies_coeff_mem_generated_dot
#print axioms paperActualPureLeftBodies_eventually_mem_generated_dot
end Flandrin.Graph
