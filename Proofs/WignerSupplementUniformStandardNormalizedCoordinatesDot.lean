module
public import WignerSupplementCompactNormalizedInverseDot

@[expose] public section

/-! Uniform normalized coordinate ODE for the actual
second-kind chart matrix. Bounded finite-dimensional
normalized commutator arrays give one compact parameter ball,
one common coordinate ball of actual invertibility, and
one actual ordinary coordinate-ODE existence interval. No
ambient inverse-chart conditioning is used. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Set Filter Metric
open scoped Matrix.Norms.Operator Topology NNReal ContDiff

abbrev PaperNormalizedCoordinatesDot (m : ℕ) := Fin m → ℝ
abbrev PaperNormalizedAdjointArrayDot (m : ℕ) :=
  Fin m → PaperNormalizedCoordinatesDot m →L[ℝ] PaperNormalizedCoordinatesDot m

/-- Actual normalized chart realization, uniform over an
arbitrary family whose normalized commutator operators and
ordinary left velocities are uniformly bounded. The actual
chart differential law is the one proved for genuine basis
exponential charts in checkpoint23. -/
theorem paperUniformStandardNormalizedCoordinateRealization_dot {d m : ℕ} {Θ : Type*}
    (K : Θ → PaperNormalizedAdjointArrayDot m) (C : ℝ) (hC : 0≤C)
    (hK : ∀ θ i, ‖K θ i‖≤C)
    (Φ : Θ → PaperNormalizedCoordinatesDot m → Mat d)
    (emb : Θ → PaperNormalizedCoordinatesDot m →L[ℝ] Mat d)
    (Z D : Θ → ℝ → Mat d) (ξ : Θ → ℝ → PaperNormalizedCoordinatesDot m)
    (T : ℝ) (hT : 0<T) (V : ℝ≥0)
    (hξCont : ∀ θ, ContinuousOn (ξ θ) (Icc (-T) T))
    (hξNorm : ∀ θ, ∀ t∈Icc (-T) T, ‖ξ θ t‖≤V)
    (hΦdiff : ∀ θ c, DifferentiableAt ℝ (Φ θ) c)
    (hΦlaw : ∀ θ c u,
      fderiv ℝ (Φ θ) c u =
        Φ θ c*emb θ (paperStandardNormalizedChartJacDot (K θ) c u))
    (hD : ∀ θ, ∀ t∈Ioo (-T) T,D θ t=emb θ (ξ θ t))
    (hDcont : ∀ θ, ContinuousOn (D θ) (Icc (-T) T))
    (hZ : ∀ θ, ∀ t∈Ioo (-T) T, HasDerivAt (Z θ) (Z θ t*D θ t) t)
    (hZ₀ : ∀ θ,Z θ 0=Φ θ 0) :
    ∃ a : ℝ≥0, 0<a ∧ ∃ ε : ℝ, 0<ε ∧ ε≤T ∧ ∃ M : ℝ≥0,
      ∀ θ, ∃ c : ℝ → PaperNormalizedCoordinatesDot m, c 0=0 ∧
        (∀ t∈Ioo (-ε) ε,
          c t∈closedBall 0 a ∧ ‖deriv c t‖≤M ∧ Z θ t=Φ θ (c t)) := by
  let P := PaperNormalizedAdjointArrayDot m
  let E := PaperNormalizedCoordinatesDot m
  let S : Set P := closedBall 0 C
  have hS : IsCompact S := isCompact_closedBall _ _
  have hKS (θ : Θ) : K θ∈S := by
    change K θ∈closedBall (0:P) C
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hC).mpr (hK θ)
  let A := fun p : P×E => paperStandardNormalizedChartJacDot p.1 p.2
  obtain ⟨a,ha,N,B,hInv⟩ := paperCompactInverseFamily_uniform_dot S hS A
    (paperStandardNormalizedChartJac_joint_contDiff_dot m)
    (fun k _=>paperStandardNormalizedChartJac_zero_dot k)
  let f := fun θ t c => (Ring.inverse (A (K θ,c))) (ξ θ t)
  have hLip (θ : Θ) (t : ℝ) (ht : t∈Icc (-T) T) :
      LipschitzOnWith (B*V) (f θ t) (closedBall (0:E) a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hDiff := (hInv (K θ) (hKS θ)).2.dist_le_mul x hx y hy
    rw [dist_eq_norm,dist_eq_norm] at hDiff
    rw [dist_eq_norm,dist_eq_norm]
    change ‖Ring.inverse (A (K θ,x)) (ξ θ t)-Ring.inverse (A (K θ,y)) (ξ θ t)‖ ≤ _
    change ‖(Ring.inverse (A (K θ,x))-Ring.inverse (A (K θ,y))) (ξ θ t)‖ ≤ _
    calc
      _ ≤ ‖Ring.inverse (A (K θ,x))-Ring.inverse (A (K θ,y))‖*‖ξ θ t‖ :=
        (Ring.inverse (A (K θ,x))-Ring.inverse (A (K θ,y))).le_opNorm (ξ θ t)
      _ ≤ ((B:ℝ)*‖x-y‖)*(V:ℝ) :=
        mul_le_mul hDiff (hξNorm θ t ht) (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  have hCont (θ : Θ) (x : E) (_hx : x∈closedBall (0:E) a) :
      ContinuousOn (fun t=>f θ t x) (Icc (-T) T) :=
    (Ring.inverse (A (K θ,x))).continuous.comp_continuousOn (hξCont θ)
  have hNorm (θ : Θ) (t : ℝ) (ht : t∈Icc (-T) T) (x : E) (hx : x∈closedBall (0:E) a) :
      ‖f θ t x‖≤(N*V:ℝ≥0) := by
    change ‖Ring.inverse (A (K θ,x)) (ξ θ t)‖≤(N:ℝ)*(V:ℝ)
    exact (Ring.inverse (A (K θ,x))).le_opNorm _ |>.trans
      (mul_le_mul ((hInv (K θ) (hKS θ)).1 x hx).2
        (hξNorm θ t ht) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hLaw (θ : Θ) (t : ℝ) (ht : t∈Ioo (-T) T) (c : E) (hc : c∈closedBall (0:E) a) :
      ∃ B' : E →L[ℝ] Mat d, HasFDerivAt (Φ θ) B' c ∧ B' (f θ t c)=Φ θ c*D θ t := by
    refine ⟨fderiv ℝ (Φ θ) c,(hΦdiff θ c).hasFDerivAt,?_⟩
    have hUnit := ((hInv (K θ) (hKS θ)).1 c hc).1
    have he : paperStandardNormalizedChartJacDot (K θ) c (f θ t c)=ξ θ t := by
      change (A (K θ,c)*Ring.inverse (A (K θ,c))) (ξ θ t)=ξ θ t
      rw [Ring.mul_inverse_cancel _ hUnit]
      rfl
    rw [hΦlaw,he,hD θ t ht]
  obtain ⟨ε,hε,hεT,hSol⟩ := paperUniformActualMatrixCoordinateODE_realization_dot
    Φ Z D f T hT a (N*V) (B*V) ha hLip hCont hNorm hZ₀ hDcont hZ hLaw
  refine ⟨a,ha,ε,hε,hεT,N*V,?_⟩
  intro θ
  obtain ⟨c,hc,hcd,hEq⟩ := hSol θ
  refine ⟨c,hc,?_⟩
  intro t ht
  have ht' : t∈Icc (-T) T :=
    Icc_subset_Icc (neg_le_neg hεT) hεT (Ioo_subset_Icc_self ht)
  refine ⟨(hcd t ht).1,?_,hEq t ht⟩
  rw [(hcd t ht).2.deriv]
  exact hNorm θ t ht' (c t) (hcd t ht).1

#print axioms paperUniformStandardNormalizedCoordinateRealization_dot
end Flandrin.Graph
