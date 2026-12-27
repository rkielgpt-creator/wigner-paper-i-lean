module

public import WignerSupplementActualIntrinsicTwoAxisSampleLoopDerivativeDot
public import WignerSupplementActualCanonicalAllReserveGramUniformDot
public import WignerSupplementActualIntrinsicTwoCenterProductChartDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Flandrin.Graph
open scoped Topology ContDiff BigOperators Matrix Ring

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The actual intrinsic physical reserve word, including the
literal two augmented centers. There is no matrix representation. -/
def intrinsicRankPhysicalWordDot {n : ℕ} (X Y : ℝ→G) (swapped : Bool)
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (p : Fin n→GeneralStreetBlockParamDot) : IntrinsicStreetAugmentedGroupDot G :=
  intrinsicStreetAugmentDot
    (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swapped) r i j flip n p)

/-- Exact physical sample factor in the true intrinsic two-center
chart. A sampled affine coordinate direction is a genuine direction
in the original complete positive reserve word, with h/τ in
physical coordinates. Its derivative equals the actual sampled
pure-loop column in the same held frame. The complete word is
identity at the sample. The actual local chart analyticity is a
separate real analytic collar input to this point connector, not
a substituted rank or differentiability hypothesis on the loops. -/
theorem intrinsicRankPhysicalSampleFactor_dot {m N : ℕ}
    (X Y : ℝ→G) (hX : X 0=1) (hY : Y 0=1) (swapped : Bool)
    (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (b : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P)
    (τ h : ℝ) (hτ : 0<τ) :
    let C' := intrinsicTwoCenterProductChartDot C
    let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
    let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
    let Z := intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ)
    let A := actualAxisSampleArrayDot (N:=N)
      (fun axis=>intrinsicActualBasisInverseAdjointDot C' P b q (Z axis))
      (fun axis=>intrinsicActualBasisRadialBodyDot C' b q (Z axis)) h
    let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
    let W := intrinsicRankPhysicalWordDot (n:=n) X Y swapped r i j flip
    let p₀ := sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) swapped (h/τ) r i j flip 0
    let D := sampledOrderedCommonReserveDirectionDot (d:=m) (N:=N) swapped (h/τ) r i j flip
    let T := (intrinsicBasisAmbientCoordinateDot b q).comp
      (fderiv ℝ (fun p=>C'.chart (W p)) p₀)
    AnalyticAt ℝ (fun p=>C'.chart (W p)) p₀ →
    (∀ k : PureAxisColumnDot m N,
      HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot b q
        (C'.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u)))
        (sampledOrbitColumnDot A k) 0) →
    W p₀=1 ∧ ∀ k : PureAxisColumnDot m N,T (D k)=sampledOrbitColumnDot A k := by
  dsimp only
  intro hAna hTang
  let C' := intrinsicTwoCenterProductChartDot C
  let δ := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) r i j
  let η := sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) r i j
  let Z := intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
    (intrinsicStreetAugmentedHalfCurveDot Y swapped) (δ/τ) (η/τ)
  let A := actualAxisSampleArrayDot (N:=N)
    (fun axis=>intrinsicActualBasisInverseAdjointDot C' P b q (Z axis))
    (fun axis=>intrinsicActualBasisRadialBodyDot C' b q (Z axis)) h
  let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
  let W := intrinsicRankPhysicalWordDot (n:=n) X Y swapped r i j flip
  let p₀ := sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) swapped (h/τ) r i j flip 0
  let D := sampledOrderedCommonReserveDirectionDot (d:=m) (N:=N) swapped (h/τ) r i j flip
  let T := (intrinsicBasisAmbientCoordinateDot b q).comp
    (fderiv ℝ (fun p=>C'.chart (W p)) p₀)
  obtain ⟨hW₀,hAxis⟩ := intrinsicStreetOrderedPositiveReserve_tau_sample_dot
    (d:=m) (N:=N) X Y hX hY swapped r i j flip h hτ
  refine ⟨hW₀,?_⟩
  intro k
  let L := fun t : ℝ=>p₀+t•D k
  have hL : HasDerivAt L (D k) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (D k)).const_add p₀
  have hC := hAna.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L,p₀])
  have hCL := (intrinsicBasisAmbientCoordinateDot b q).hasFDerivAt.comp_hasDerivAt 0 hC
  change HasDerivAt (fun t : ℝ=>intrinsicBasisAmbientCoordinateDot b q (C'.chart (W (L t))))
    (T (D k)) 0 at hCL
  have hEq : (fun t : ℝ=>intrinsicBasisAmbientCoordinateDot b q (C'.chart (W (L t))))=
      fun t : ℝ=>intrinsicBasisAmbientCoordinateDot b q
        (C'.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k t)) := by
    funext t
    have hL' : L t=sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) swapped (h/τ) r i j flip
        (t•(Pi.single k (1:ℝ) : PureAxisColumnDot m N→ℝ)) :=
      (sampled_ordered_common_reserve_axis_dot swapped (h/τ) r i j flip k t).symm
    rw [hL']
    exact congrArg (fun g => intrinsicBasisAmbientCoordinateDot b q (C'.chart g)) (hAxis k t)
  rw [hEq] at hCL
  exact hCL.deriv.symm.trans (hTang k).deriv

/-- Uniform actual canonical all-slot Gram from the exact
sampled intrinsic group tangents. Full matrices use ALL fixed
8n canonical slot directions, not the varying sampled directions.
The original coordinate order and flip may vary; the physical
mask pair is never swapped. The derivative is the actual chart
derivative in the same generated basis. Actual word chart
analyticity and the uniform full-entry cap are the independently
derived physical word fields still required by this connector.

The sampled positive Gram input is supplied by the actual shared
field rank theorem, not a hypothesis of the final analytic scalar
argument. This step is the exact bounded-factor rank transfer. -/
theorem intrinsicRankPhysicalCanonicalGram_uniform_dot {m N : ℕ} {Q : Type*}
    (X Y : ℝ→G) (hX : X 0=1) (hY : Y 0=1)
    (swapped : Q→Bool) (r : Q→ℝ) (i j : Q→MaskIndex) (flip : Q→Bool)
    (P : Q→Submodule ℝ (E×(ℝ×ℝ))) (b : ∀ p : Q,Module.Basis (Fin m) ℝ (P p))
    (q : ∀ p : Q,(E×(ℝ×ℝ))→ₗ[ℝ]P p)
    (τ h c B : ℝ) (hτ : 0<τ) (hh : 0<h)
    (hhτ : h*((N+1:ℕ):ℝ)≤τ) (hc : 0<c) (hB : 0≤B) :
    let C' := intrinsicTwoCenterProductChartDot C
    let δ := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) true) (r p) (i p) (j p)
    let η := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) false) (r p) (i p) (j p)
    let Z := fun p : Q=>intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X (swapped p))
      (intrinsicStreetAugmentedHalfCurveDot Y (swapped p)) (δ p/τ) (η p/τ)
    let A := fun p : Q=>actualAxisSampleArrayDot (N:=N)
      (fun axis=>intrinsicActualBasisInverseAdjointDot C' (P p) (b p) (q p) (Z p axis))
      (fun axis=>intrinsicActualBasisRadialBodyDot C' (b p) (q p) (Z p axis)) h
    let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
    let W := fun p : Q=>intrinsicRankPhysicalWordDot (n:=n) X Y (swapped p) (r p) (i p) (j p) (flip p)
    let p₀ := fun p : Q=>sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) (swapped p)
      (h/τ) (r p) (i p) (j p) (flip p) 0
    let T := fun p : Q=>(intrinsicBasisAmbientCoordinateDot (b p) (q p)).comp
      (fderiv ℝ (fun x=>C'.chart (W p x)) (p₀ p))
    let M := fun p : Q=>(Matrix.of (fun a k=>T p (canonicalReserveDirectionDot n k) a) :
      Matrix (Fin m) (ReserveScalarIndexDot n) ℝ)
    (∀ p,AnalyticAt ℝ (fun x=>C'.chart (W p x)) (p₀ p)) →
    (∀ (p : Q) (k : PureAxisColumnDot m N),HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot (b p) (q p)
      (C'.chart (intrinsicSampledTwoAxisColumnLoopDot (Z p) h k u)))
      (sampledOrbitColumnDot (A p) k) 0) →
    (∀ p,c≤sampledOrbitGramDetDot (A p)) →
    (∀ p a k,|M p a k|≤B) →
    ∃ c' : ℝ,0<c' ∧ ∀ p,W p (p₀ p)=1 ∧ ‖p₀ p‖≤1 ∧ c'≤(M p*(M p)ᴴ).det := by
  dsimp only
  intro hAna hTang hRank hBound
  let C' := intrinsicTwoCenterProductChartDot C
  let δ := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) true) (r p) (i p) (j p)
  let η := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) false) (r p) (i p) (j p)
  let Z := fun p : Q=>intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X (swapped p))
    (intrinsicStreetAugmentedHalfCurveDot Y (swapped p)) (δ p/τ) (η p/τ)
  let A := fun p : Q=>actualAxisSampleArrayDot (N:=N)
    (fun axis=>intrinsicActualBasisInverseAdjointDot C' (P p) (b p) (q p) (Z p axis))
    (fun axis=>intrinsicActualBasisRadialBodyDot C' (b p) (q p) (Z p axis)) h
  let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
  let W := fun p : Q=>intrinsicRankPhysicalWordDot (n:=n) X Y (swapped p) (r p) (i p) (j p) (flip p)
  let p₀ := fun p : Q=>sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) (swapped p)
    (h/τ) (r p) (i p) (j p) (flip p) 0
  let D := fun p : Q=>sampledOrderedCommonReserveDirectionDot (d:=m) (N:=N) (swapped p)
    (h/τ) (r p) (i p) (j p) (flip p)
  let T := fun p : Q=>(intrinsicBasisAmbientCoordinateDot (b p) (q p)).comp
    (fderiv ℝ (fun x=>C'.chart (W p x)) (p₀ p))
  let M := fun p : Q=>(Matrix.of (fun a k=>T p (canonicalReserveDirectionDot n k) a) :
    Matrix (Fin m) (ReserveScalarIndexDot n) ℝ)
  have hMesh : (h/τ)*((N+1:ℕ):ℝ)≤1 := by
    calc
      _=(h*((N+1:ℕ):ℝ))/τ := by ring
      _≤τ/τ := div_le_div_of_nonneg_right hhτ hτ.le
      _=1 := div_self hτ.ne'
  have hPoint (p : Q) : W p (p₀ p)=1 ∧ ∀ k : PureAxisColumnDot m N,
      T p (D p k)=sampledOrbitColumnDot (A p) k :=
    intrinsicRankPhysicalSampleFactor_dot C X Y hX hY (swapped p) (r p) (i p) (j p) (flip p)
      (P p) (b p) (q p) τ h hτ (hAna p) (hTang p)
  have hD (p : Q) (k : PureAxisColumnDot m N) : ‖D p k‖≤1 :=
    sampled_ordered_common_reserve_direction_norm_dot (swapped p) (h/τ) (r p) (i p) (j p) (flip p)
      (div_nonneg hh.le hτ.le) hMesh k
  have hSample (p : Q) :
      (Matrix.of (fun a k=>T p (D p k) a) : Matrix (Fin m) (PureAxisColumnDot m N) ℝ)=
        sampledOrbitMatrixDot (A p) := by
    ext a k
    exact congrFun ((hPoint p).2 k) a
  have hRank' (p : Q) :
      c≤((Matrix.of (fun a k=>T p (D p k) a) : Matrix (Fin m) (PureAxisColumnDot m N) ℝ)*
        (Matrix.of (fun a k=>T p (D p k) a) : Matrix (Fin m) (PureAxisColumnDot m N) ℝ)ᴴ).det := by
    rw [hSample]
    exact hRank p
  obtain ⟨c',hc',hC⟩ := canonical_all_reserve_gram_uniform_dot T D hD hB hc hBound hRank'
  refine ⟨c',hc',fun p=>⟨(hPoint p).1,?_,hC p⟩⟩
  exact (sampled_ordered_common_reserve_base_norm_dot (d:=m) (N:=N) (swapped p)
    (h/τ) (r p) (i p) (j p) (flip p) (div_nonneg hh.le hτ.le)).trans hMesh

#print axioms intrinsicRankPhysicalSampleFactor_dot
#print axioms intrinsicRankPhysicalCanonicalGram_uniform_dot

end Wigner.Supplement51.Parametric
