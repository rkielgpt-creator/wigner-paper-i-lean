module
public import WignerSupplementActualNormalizedChartJacobianDot
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section

/-! Compact finite-dimensional normalized operator family:
one common ball of invertibility and uniform inverse norm
and Lipschitz bound. Use the open unit locus, compact tube,
joint C¹ and the exact inverse difference identity. No
ambient frame inverse condition number occurs. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric
open scoped Topology NNReal ContDiff

variable {P E R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Compact tube of actual invertibility over the parameter
compact set, in an arbitrary normed coordinate space. -/
theorem paperCompactUnitTube_dot {P E R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (K : Set P) (hK : IsCompact K)
    (A : P×E → R) (hA : Continuous A) (h₀ : ∀ p∈K, A (p,0)=1) :
    ∃ a : ℝ≥0, 0<a ∧ ∀ p∈K, ∀ x∈closedBall (0:E) a, IsUnit (A (p,x)) := by
  let U := {z : P×E | IsUnit (A z)}
  have hU : IsOpen U := Units.isOpen.preimage hA
  have ht : K ×ˢ ({0}:Set E) ⊆ U := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have he : x=0 := mem_singleton_iff.mp hx
    subst x
    change IsUnit (A (p,0))
    rw [h₀ p hp]
    exact isUnit_one
  obtain ⟨S,V,_,hV,hKS,h0V,hSV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU ht
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton _)))
  let a : ℝ≥0 := ⟨r/2,by positivity⟩
  have ha : 0<a := by
    change (0:ℝ)<r/2
    positivity
  refine ⟨a,ha,?_⟩
  intro p hp x hx
  have hx' : x∈Metric.ball (0:E) r := by
    rw [Metric.mem_ball]
    have h := Metric.mem_closedBall.mp hx
    change dist x 0 ≤ r/2 at h
    linarith
  exact hSV ⟨hKS hp,hrV hx'⟩

/-- Uniform inverse norm and Lipschitz constant on a single
common closed ball. The parameter set need not itself be
convex: mean value is used only on each fixed parameter's
singleton times the coordinate ball. -/
theorem paperCompactInverseFamily_uniform_dot [ProperSpace E]
    (K : Set P) (hK : IsCompact K) (A : P×E → R) (hA : ContDiff ℝ 1 A)
    (h₀ : ∀ p∈K, A (p,0)=1) :
    ∃ a : ℝ≥0, 0<a ∧ ∃ N M : ℝ≥0, ∀ p∈K,
      (∀ x∈closedBall (0:E) a, IsUnit (A (p,x)) ∧ ‖Ring.inverse (A (p,x))‖≤N) ∧
      LipschitzOnWith M (fun x=>Ring.inverse (A (p,x))) (closedBall (0:E) a) := by
  obtain ⟨a,ha,hUnit⟩ := paperCompactUnitTube_dot K hK A hA.continuous h₀
  let B := K ×ˢ closedBall (0:E) a
  have hB : IsCompact B := hK.prod (isCompact_closedBall _ _)
  have hInvCont : ContinuousOn (fun z=>Ring.inverse (A z)) B := by
    intro z hz
    have hu : IsUnit (A z) := hUnit z.1 hz.1 z.2 hz.2
    have h : AnalyticAt ℝ Ring.inverse (A z) := by
      simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) hu.unit)
    exact (h.continuousAt.comp hA.continuous.continuousAt).continuousWithinAt
  obtain ⟨N₀,hN₀⟩ := hB.exists_bound_of_continuousOn hInvCont
  obtain ⟨D₀,hD₀⟩ := hB.exists_bound_of_continuousOn
    (hA.continuous_fderiv (by norm_num)).continuousOn
  let N : ℝ≥0 := ⟨max 0 N₀,le_max_left _ _⟩
  let D : ℝ≥0 := ⟨max 0 D₀,le_max_left _ _⟩
  have hN (p : P) (hp : p∈K) (x : E) (hx : x∈closedBall 0 a) :
      ‖Ring.inverse (A (p,x))‖≤N := (hN₀ _ ⟨hp,hx⟩).trans (le_max_right _ _)
  have hD (p : P) (hp : p∈K) (x : E) (hx : x∈closedBall 0 a) :
      ‖fderiv ℝ A (p,x)‖≤D := (hD₀ _ ⟨hp,hx⟩).trans (le_max_right _ _)
  have hA_diff (p : P) (hp : p∈K) (x y : E)
      (hx : x∈closedBall 0 a) (hy : y∈closedBall 0 a) :
      ‖A (p,y)-A (p,x)‖≤(D:ℝ)*‖y-x‖ := by
    let S := ({p}:Set P) ×ˢ closedBall (0:E) a
    have hS : Convex ℝ S := (convex_singleton p).prod (convex_closedBall _ _)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f:=A) (s:=S)
      (fun z _ => hA.differentiable (by norm_num) z)
      (fun z hz => by
        have he : z.1=p := mem_singleton_iff.mp hz.1
        exact hD z.1 (he.symm ▸ hp) z.2 hz.2)
      hS (show (p,x)∈S from ⟨mem_singleton _,hx⟩) (show (p,y)∈S from ⟨mem_singleton _,hy⟩)
    simpa [Prod.norm_def] using h
  let M : ℝ≥0 := N*D*N
  refine ⟨a,ha,N,M,?_⟩
  intro p hp
  refine ⟨fun x hx => ⟨hUnit p hp x hx,hN p hp x hx⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hUx := hUnit p hp x hx
  have hUy := hUnit p hp y hy
  have he : Ring.inverse (A (p,x))-Ring.inverse (A (p,y)) =
      Ring.inverse (A (p,x))*(A (p,y)-A (p,x))*Ring.inverse (A (p,y)) := by
    symm
    calc
      _ = Ring.inverse (A (p,x))*(A (p,y)*Ring.inverse (A (p,y))) -
          (Ring.inverse (A (p,x))*A (p,x))*Ring.inverse (A (p,y)) := by noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hUy,Ring.inverse_mul_cancel _ hUx,mul_one,one_mul]
  rw [dist_eq_norm,dist_eq_norm,he]
  calc
    _ ≤ (‖Ring.inverse (A (p,x))‖*‖A (p,y)-A (p,x)‖)*‖Ring.inverse (A (p,y))‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((N:ℝ)*((D:ℝ)*‖y-x‖))*(N:ℝ) :=
      mul_le_mul (mul_le_mul (hN p hp x hx) (hA_diff p hp x y hx hy)
        (norm_nonneg _) (NNReal.coe_nonneg _)) (hN p hp y hy) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [M,NNReal.coe_mul,norm_sub_rev]; ring

#print axioms paperCompactUnitTube_dot
#print axioms paperCompactInverseFamily_uniform_dot
end Wigner.SupplementPV.AnalyticWordControlDot
