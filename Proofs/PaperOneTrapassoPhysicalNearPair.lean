module
public import PaperOneTrapassoShortPairJoin
public import PaperOneTrapassoCompactStoppingPartition

@[expose] public section

/-!
# Physical near kernel on the literal finite stopping partition

The original truncated graph kernel is localized at the actual
midpoint and cell width. The same primitive gauge on both tests
reduces its integrand exactly to the previously constructed
finite localized fixed-cut main term plus curvature error.
The native stopping mass and comparability results discharge
all geometric premises.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

def finitePhysicalNearKernelDot {ι : Type*} (S : Finset ι) (a b : ι→ℝ)
    (γ : ℝ→ℝ) (ε : ℝ) (z : ℝ×ℝ) : ℂ :=
  ∑ j∈S, if (z.1+z.2)/2∈Ico (a j) (b j) ∧ |z.1-z.2|<b j-a j then
    physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2 else 0

/-- Exact weighted equality, including the boundary and omitted
cutoff cases, on the entire product space. -/
theorem finitePhysicalNear_gauge_dot {ι : Type*} (S : Finset ι)
    (a' b' : ι→ℝ) (F γ : ℝ→ℝ) (ε : ℝ) (u v : ℝ→ℂ) (z : ℝ×ℝ) :
    conj (v z.1)*finitePhysicalNearKernelDot S a' b' γ ε z*u z.2=
      conj (midpointGaugedTestDot F v z.1)*
        finiteShortGaugedKernelDot S a' b' ε (physicalMidpointPhaseErrorDot F γ) z*
        midpointGaugedTestDot F u z.2 := by
  unfold finitePhysicalNearKernelDot finiteShortGaugedKernelDot
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=>?_
  by_cases hm : (z.1+z.2)/2∈Ico (a' j) (b' j)
  · by_cases hs : |z.1-z.2|<b' j-a' j
    · rw [ite_eq_left ⟨hm,hs⟩,ite_eq_left hm]
      simpa only [hs,and_true] using physical_graph_gauge_pair_dot F γ ε z.1 z.2 u v
    · simp [hm,hs]
  · simp [hm]

theorem midpoint_gauged_test_memLp_dot (F : ℝ→ℝ) (hF : Measurable F)
    (u : ℝ→ℂ) (huM : Measurable u) (hu : MemLp u 2 volume) :
    MemLp (midpointGaugedTestDot F u) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (midpoint_gauged_test_measurable_dot F hF u huM).aestronglyMeasurable).mpr
  simpa only [midpoint_gauged_test_norm_dot] using
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

/-- Actual finite physical near pair, with literal curvature
rather than an independently postulated phase estimate. -/
theorem finitePhysicalNear_pair_bound_dot {ι : Type*} (S : Finset ι)
    (a b : ι→ℝ) {ε : ℝ} (hε : 0<ε) (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hpos : ∀ i∈S,a i<b i)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (a i) (b i)))
    (hRatio : ∀ i∈S,∀ j∈S,∀ x∈cellDoubleDot (a i) (b i),
      x∈cellDoubleDot (a j) (b j) → b i-a i≤16*(b j-a j))
    (hStop : ∀ i∈S,(b i-a i)^2*(∫ t in cellTripleDot (a i) (b i),κ t)≤1)
    {A B : ℝ} (hCover : Icc A B⊆⋃ i∈S,Ico (a i) (b i))
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*finitePhysicalNearKernelDot S a b γ ε z*u z.2)
      ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (finitePhysicalNearKernelDot S a b γ ε) u v‖≤
      shortFiniteConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  have hFM : Measurable F := (continuous_iff_continuousAt.2 fun t=>(hF t).continuousAt).measurable
  have hγM : Measurable γ := (continuous_iff_continuousAt.2 fun t=>(hγ t).continuousAt).measurable
  let U := midpointGaugedTestDot F u
  let V := midpointGaugedTestDot F v
  let δ := physicalMidpointPhaseErrorDot F γ
  have hδ (j : ι) (hj : j∈S) (z : ℝ×ℝ)
      (hm : (z.1+z.2)/2∈Ico (a j) (b j)) (hn : |z.1-z.2|<b j-a j) :
      |δ z|≤2*Real.pi*|z.1-z.2|^2/(8*(b j-a j)^2) :=
    physical_midpoint_phase_curvature_bound_dot F γ γ' κ (hpos j hj) hm hn
      hF hγ hγ' hκ hκ0 (hStop j hj)
  have hUS : ∀ y∉Icc A B,U y=0 := by
    intro y hy
    simp [U,midpointGaugedTestDot,huS y hy]
  have hVS : ∀ x∉Icc A B,V x=0 := by
    intro x hx
    simp [V,midpointGaugedTestDot,hvS x hx]
  have h := finiteShortGauged_pair_bound_dot S a b hε δ hpos hD hRatio hδ
    (midpoint_phase_error_measurable_dot F γ hFM hγM) hCover U V
    (midpoint_gauged_test_measurable_dot F hFM u huM)
    (midpoint_gauged_test_measurable_dot F hFM v hvM)
    (midpoint_gauged_test_memLp_dot F hFM u huM hu)
    (midpoint_gauged_test_memLp_dot F hFM v hvM hv) hUS hVS
  have hEq (z : ℝ×ℝ) := finitePhysicalNear_gauge_dot S a b F γ ε u v z
  refine ⟨h.1.congr (Filter.Eventually.of_forall fun z=>(hEq z).symm),?_⟩
  have hPair : schurPairDot volume volume (finitePhysicalNearKernelDot S a b γ ε) u v=
      schurPairDot volume volume (finiteShortGaugedKernelDot S a b ε δ) U V := by
    unfold schurPairDot
    exact integral_congr_ae (Filter.Eventually.of_forall hEq)
  rw [hPair]
  simpa only [U,V,midpoint_gauged_test_norm_dot] using h.2

/-- No extra stopping-mass, comparability or ratio hypotheses:
these are actual consequences of the native finite dyadic partition. -/
theorem gridStopped_physicalNear_pair_bound_dot (S : Finset (ℤ×ℤ))
    {ε : ℝ} (hε : 0<ε) (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStop : ∀ p∈S,gridCellStoppedDot κ p.1 p.2)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    {A B : ℝ} (hCover : Icc A B⊆⋃ p∈S,gridCellDot p.1 p.2)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    let a := fun p : ℤ×ℤ=>gridCellLeftDot p.1 p.2
    let b := fun p : ℤ×ℤ=>gridCellRightDot p.1 p.2
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*finitePhysicalNearKernelDot S a b γ ε z*u z.2)
      ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (finitePhysicalNearKernelDot S a b γ ε) u v‖≤
      shortFiniteConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  dsimp only
  exact finitePhysicalNear_pair_bound_dot S (fun p=>gridCellLeftDot p.1 p.2)
    (fun p=>gridCellRightDot p.1 p.2) hε F γ γ' κ hF hγ hγ' hκ hκ0
    (fun p _=>gridCell_left_lt_right_dot p.1 p.2) hD
    (fun i hi j hj _ hx hx'=>gridStopped_double_ratio_dot κ hκ hκ0 (hStop i hi) (hStop j hj) hx hx')
    (fun p hp=>(gridCell_stopped_mass_data_dot κ hκ hκ0 (hStop p hp)).1)
    hCover u v huM hvM hu hv huS hvS

#print axioms finitePhysicalNear_gauge_dot
#print axioms midpoint_gauged_test_memLp_dot
#print axioms finitePhysicalNear_pair_bound_dot
#print axioms gridStopped_physicalNear_pair_bound_dot
end Wigner.PaperOneTrapasso
