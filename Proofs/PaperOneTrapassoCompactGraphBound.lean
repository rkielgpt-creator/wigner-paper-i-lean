module
public import PaperOneTrapassoGridKernelCoverage

@[expose] public section

/-!
# Actual compactly supported physical truncated pairing bound

The finite compact stopping partition is constructed, not assumed.
The actual full graph truncation is the sum of its localized near
term, positive long finite operator, and the actual negative adjoint
term. The weighted identity holds on the full product including
outside the compact support. The integrable summands justify exact
integral additivity and an absolute bound independent of epsilon,
compact interval and curvature distribution. The curvature here is
continuous nonnegative and somewhere positive.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate

def graphFiniteConstantDot : ℝ := shortFiniteConstantDot+2*longFiniteConstantDot

theorem graphFiniteConstant_nonneg_dot : 0≤graphFiniteConstantDot := by
  unfold graphFiniteConstantDot
  linarith [shortFiniteConstant_nonneg_dot,longFiniteConstant_nonneg_dot]

/-- Weighted full-space identity for the actual finite compact
stopped grid, using only the original supported tests. -/
theorem gridGraphKernel_weighted_decompose_dot (S : Finset (ℤ×ℤ)) (M : ℕ)
    (γ : ℝ→ℝ) (hγ : Continuous γ) {ε : ℝ} (hε : 0<ε)
    (hD : (↑S : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    {A B : ℝ} (hCover : Icc A B⊆⋃ p∈S,gridCellDot p.1 p.2)
    (hUpper : ∀ k∈gridFamilyScalesDot S,B-A<(2:ℝ)^M*dyadicScaleDot k)
    (u v : ℝ→ℂ) (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0)
    (z : ℝ×ℝ) :
    let K := finitePhysicalNearKernelDot S (fun i=>gridCellLeftDot i.1 i.2)
      (fun i=>gridCellRightDot i.1 i.2) γ ε
    let D := gridPositiveLongDataDot S (Finset.range M) γ hγ ε
    let E := finiteKernelAdjointDataDot D
    conj (v z.1)*physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2=
      conj (v z.1)*K z*u z.2+conj (v z.1)*D.K z*u z.2+conj (v z.1)*E.K z*u z.2 := by
  dsimp only
  by_cases hx : z.1∈Icc A B
  · by_cases hy : z.2∈Icc A B
    · have hm : (z.1+z.2)/2∈Icc A B :=
        ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
      obtain ⟨p,hp'⟩ := Set.mem_iUnion.mp (hCover hm)
      obtain ⟨hp,hmp⟩ := Set.mem_iUnion.mp hp'
      have hk : p.1∈gridFamilyScalesDot S := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      have hSep : |z.1-z.2|≤B-A := abs_le.mpr
        ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
      rw [gridGraphKernel_decompose_dot S M γ hγ hε hD z hp hmp (hSep.trans_lt (hUpper p.1 hk))]
      ring
    · simp [huS z.2 hy]
  · simp [hvS z.1 hx]

/-- Literal compactly supported truncated physical kernel, with a
uniform absolute bound that does not grow with either stop scale or
test support. All finite operators and their kernels are explicit. -/
theorem physicalGraph_compact_nonzero_curvature_bound_dot
    (F γ γ' κ : ℝ→ℝ)
    (hF : ∀ t,HasDerivAt F (γ t) t) (hγ : ∀ t,HasDerivAt γ (γ' t) t)
    (hγ' : ∀ t,HasDerivAt γ' (κ t) t)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t) (hκpos : ∃ t,0<κ t)
    {ε : ℝ} (hε : 0<ε) {A B : ℝ} (hAB : A≤B)
    (u v : ℝ→ℂ) (huM : Measurable u) (hvM : Measurable v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (huS : ∀ y∉Icc A B,u y=0) (hvS : ∀ x∉Icc A B,v x=0) :
    Integrable (fun z : ℝ×ℝ=>conj (v z.1)*physicalGraphKernelDot
      (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2) ((volume : Measure ℝ).prod volume) ∧
    ‖schurPairDot volume volume (fun z=>physicalGraphKernelDot (fun m=>2*Real.pi*γ m) ε z.1 z.2) u v‖≤
      graphFiniteConstantDot*(Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)) := by
  obtain ⟨S,hStop,hD,hCover⟩ := finite_compact_stopping_partition_dot κ hκ hκ0 hκpos hAB
  obtain ⟨M,hUpper⟩ := finite_dyadic_band_upper_dot (gridFamilyScalesDot S) (B-A)
  have hGamma : Continuous γ := continuous_iff_continuousAt.2 fun t=>(hγ t).continuousAt
  let K := finitePhysicalNearKernelDot S (fun i=>gridCellLeftDot i.1 i.2)
    (fun i=>gridCellRightDot i.1 i.2) γ ε
  let D := gridPositiveLongDataDot S (Finset.range M) γ hGamma ε
  let E := finiteKernelAdjointDataDot D
  let N : ℝ×ℝ→ℂ := fun z=>conj (v z.1)*K z*u z.2
  let P : ℝ×ℝ→ℂ := fun z=>conj (v z.1)*D.K z*u z.2
  let Q : ℝ×ℝ→ℂ := fun z=>conj (v z.1)*E.K z*u z.2
  let G : ℝ×ℝ→ℂ := fun z=>conj (v z.1)*physicalGraphKernelDot
    (fun m=>2*Real.pi*γ m) ε z.1 z.2*u z.2
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  let R := Real.sqrt (∫ x,‖v x‖^2)*Real.sqrt (∫ y,‖u y‖^2)
  have hNear : Integrable N μ ∧ ‖schurPairDot volume volume K u v‖≤shortFiniteConstantDot*R :=
    gridStopped_physicalNear_pair_bound_dot S hε F γ γ' κ hF hγ hγ' hκ hκ0 hStop hD hCover
      u v huM hvM hu hv huS hvS
  have hLong : (Integrable P μ ∧ ‖schurPairDot volume volume D.K u v‖≤longFiniteConstantDot*R) ∧
      (Integrable Q μ ∧ ‖schurPairDot volume volume E.K u v‖≤longFiniteConstantDot*R) :=
    gridLong_pair_bounds_dot S (Finset.range M) γ γ' κ hGamma hε hγ hγ' hκ hκ0 hStop hD
      u v huM hvM hu hv
  have hEq (z : ℝ×ℝ) : G z=N z+P z+Q z :=
    gridGraphKernel_weighted_decompose_dot S M γ hGamma hε hD hCover hUpper u v huS hvS z
  have hSum := (hNear.1.add hLong.1.1).add hLong.2.1
  have hGI : Integrable G μ := hSum.congr (Filter.Eventually.of_forall fun z=>(hEq z).symm)
  refine ⟨hGI,?_⟩
  have hPair : (∫ z,G z ∂μ)=(∫ z,N z ∂μ)+(∫ z,P z ∂μ)+(∫ z,Q z ∂μ) := by
    calc
      _ = ∫ z,N z+P z+Q z ∂μ := integral_congr_ae (Filter.Eventually.of_forall hEq)
      _ = _ := by rw [integral_add (show Integrable (fun z => N z + P z) μ from hNear.1.add hLong.1.1) hLong.2.1,integral_add hNear.1 hLong.1.1]
  change ‖∫ z,G z ∂μ‖≤graphFiniteConstantDot*R
  rw [hPair]
  have hN : ‖∫ z,N z ∂μ‖≤shortFiniteConstantDot*R := hNear.2
  have hP : ‖∫ z,P z ∂μ‖≤longFiniteConstantDot*R := hLong.1.2
  have hQ : ‖∫ z,Q z ∂μ‖≤longFiniteConstantDot*R := hLong.2.2
  calc
    _ ≤ ‖(∫ z,N z ∂μ)+(∫ z,P z ∂μ)‖+‖∫ z,Q z ∂μ‖ := norm_add_le _ _
    _ ≤ (‖∫ z,N z ∂μ‖+‖∫ z,P z ∂μ‖)+‖∫ z,Q z ∂μ‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ (shortFiniteConstantDot*R+longFiniteConstantDot*R)+longFiniteConstantDot*R :=
      add_le_add (add_le_add hN hP) hQ
    _ = _ := by unfold graphFiniteConstantDot; ring

#print axioms graphFiniteConstant_nonneg_dot
#print axioms gridGraphKernel_weighted_decompose_dot
#print axioms physicalGraph_compact_nonzero_curvature_bound_dot
end Wigner.PaperOneTrapasso
