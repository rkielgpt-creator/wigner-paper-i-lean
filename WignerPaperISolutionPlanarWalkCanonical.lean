module
public import Mathlib
public import WalkOriginal
public import WalkAnalytic

/-!
# Sharp Wigner bounds: canonical Appendix A walk tests
The original planar normalized walk statistics, actual physical localization spectrum,
and analytical finite-test obstruction. Point-integrability of the genuine
physical Wigner point operator is an explicit necessary auxiliary target.
-/

@[expose] public section
noncomputable section

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- The physical complex Hilbert space L²(ℝ) with Lebesgue measure. -/
abbrev WaveSpace := Lp ℂ 2 (volume : Measure ℝ)

end WignerPaperIPalomar.PlanarWalk.Wigner.Fock

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Fock
open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- The exact angular phase exp(−i p y/h) in the one-dimensional Wigner convention. -/
def oscillation (h p y : ℝ) : ℂ := Complex.exp (-((p*y/h : ℝ) : ℂ) * I)

/-- The oscillatory phase has unit modulus for all real parameters. -/
theorem oscillation_norm (h p y : ℝ) : ‖oscillation h p y‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

end WignerPaperIPalomar.PlanarWalk.Wigner.Fock

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

/-- The displaced parity action on functions: conjugated oscillatory phase times reflection x ↦ 2q−x. -/
def parityWave (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  conj (oscillation h p (2*(x-q))) * g (2*q-x)

/-- Displaced parity changes the pointwise norm only by reflection. -/
theorem parityWave_norm (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    ‖parityWave h q p g x‖ = ‖g (2*q-x)‖ := by
  rw [parityWave, norm_mul, RCLike.norm_conj, oscillation_norm, one_mul]

/-- The displaced parity action preserves membership in the actual L² function class. -/
theorem parityWave_memLp (h q p : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    MemLp (parityWave h q p g) 2 := by
  have h₁ := hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume (2*q))
  have hc : Continuous (fun x => conj (oscillation h p (2*(x-q)))) := by
    unfold oscillation
    fun_prop
  exact h₁.mono (hc.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
    (Eventually.of_forall fun x => (parityWave_norm h q p g x).le)

/-- Displaced parity on physical L² equivalence classes. -/
def parityLp (h q p : ℝ) (g : WaveSpace) : WaveSpace :=
  (parityWave_memLp h q p (Lp.memLp g)).toLp _

/-- The chosen L² representative agrees almost everywhere with the explicit parity function. -/
theorem parityLp_ae (h q p : ℝ) (g : WaveSpace) :
    ⇑(parityLp h q p g) =ᵐ[volume] parityWave h q p g :=
  (parityWave_memLp h q p (Lp.memLp g)).coeFn_toLp

/-- Reflection about q preserves almost-everywhere equality. -/
theorem reflect_ae (q : ℝ) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (2*q-x) = g (2*q-x) :=
  (Measure.measurePreserving_sub_left volume (2*q)).quasiMeasurePreserving.ae_eq_comp he

/-- The actual complex linear isometry of L² given by displaced parity. -/
def parityIsometry (h q p : ℝ) : WaveSpace →ₗᵢ[ℂ] WaveSpace where
  toFun := parityLp h q p
  map_add' f g := by
    apply Lp.ext
    filter_upwards [parityLp_ae h q p (f+g), parityLp_ae h q p f, parityLp_ae h q p g,
      Lp.coeFn_add (parityLp h q p f) (parityLp h q p g), reflect_ae q (Lp.coeFn_add f g)]
      with x hx h₁ h₂ h₃ h₄
    rw [hx, h₃, Pi.add_apply, h₁, h₂]
    simp only [parityWave, h₄, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [parityLp_ae h q p (c • g), parityLp_ae h q p g,
      Lp.coeFn_smul c (parityLp h q p g), reflect_ae q (Lp.coeFn_smul c g)]
      with x hx h₁ h₂ h₃
    rw [hx, RingHom.id_apply, h₂, Pi.smul_apply, h₁]
    simp only [parityWave, h₃, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' g := by
    let T := Measure.measurePreserving_sub_left (volume : Measure ℝ) (2*q)
    have H : ∀ᵐ x : ℝ, ‖parityLp h q p g x‖ = ‖Lp.compMeasurePreserving _ T g x‖ := by
      filter_upwards [parityLp_ae h q p g, Lp.coeFn_compMeasurePreserving g T] with x hx hy
      rw [hx, hy, parityWave_norm]
      rfl
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.ge))).trans (Lp.norm_compMeasurePreserving g T)

end WignerPaperIPalomar.PlanarWalk.Wigner.Fock

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] Complex.instFiniteDimensionalReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A : X → WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
  (hM : ∀ t, ‖A t‖ ≤ M)
  (hi : ∀ f g : WaveSpace, Integrable (fun t => inner ℂ g (A t f)) μ)

omit [MeasurableSpace X] in
include hM in
/-- An operator norm bound controls every pointwise Hilbert matrix coefficient. -/
theorem weak_bound (f g : WaveSpace) (t : X) :
    ‖inner ℂ g (A t f)‖ ≤ M * ‖g‖ * ‖f‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((A t).le_of_opNorm_le (hM t) f) (norm_nonneg _)

include hM in
/-- Integrating the pointwise bound gives the finite-measure bilinear coefficient estimate. -/
theorem weak_integral_bound (f g : WaveSpace) :
    ‖∫ t, inner ℂ g (A t f) ∂μ‖ ≤ (μ.real Set.univ * M) * ‖g‖ * ‖f‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const _)
    (Eventually.of_forall (weak_bound hM f g))).trans ?_
  rw [integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The sesquilinear form obtained by integrating actual Hilbert matrix coefficients against the specified measure. -/
def weakForm : WaveSpace →ₗ⋆[ℂ] WaveSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ t, inner ℂ g (A t f) ∂μ)
    (by intro g k f; simp only [inner_add_left]; exact integral_add (hi f g) (hi f k))
    (by intro c g f; simp only [inner_smul_left, integral_const_mul, smul_eq_mul])
    (by intro g f k; simp only [map_add, inner_add_right]; exact integral_add (hi f g) (hi k g))
    (by intro c g f; simp only [map_smul, inner_smul_right, integral_const_mul,
        smul_eq_mul, RingHom.id_apply])

/-- The bounded operator representing that integrated form, constructed through the continuous bilinear form and adjoint. -/
def weakIntegral : WaveSpace →L[ℂ] WaveSpace :=
  ContinuousLinearMap.adjoint (continuousLinearMapOfBilin
    ((weakForm hi).mkContinuous₂ (μ.real Set.univ * M)
      (fun g f => weak_integral_bound hM f g)))

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] Complex.instFiniteDimensionalReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A : X → WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
  (hM : ∀ t, ‖A t‖ ≤ M)
  (hi : ∀ f g : WaveSpace, Integrable (fun t => inner ℂ g (A t f)) μ)

/-- The physical Wigner point operator: displaced parity multiplied by (πh)⁻¹. -/
def pointOperator (h : ℝ) (z : ℂ) : WaveSpace →L[ℂ] WaveSpace :=
  ((π : ℂ) * h)⁻¹ • (parityIsometry h z.re z.im).toContinuousLinearMap

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] Complex.instFiniteDimensionalReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A : X → WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
  (hM : ∀ t, ‖A t‖ ≤ M)
  (hi : ∀ f g : WaveSpace, Integrable (fun t => inner ℂ g (A t f)) μ)
variable {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)

include hh in
/-- For positive h, the actual physical point operator has norm at most (πh)⁻¹. -/
theorem point_norm (z : ℂ) : ‖pointOperator h z‖ ≤ (π*h)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖((π : ℂ) * h)⁻¹ • parityIsometry h z.re z.im f‖ ≤ _
  rw [norm_smul, norm_inv,
    ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity)]
  rw [LinearIsometry.norm_map]

include hh hk in
/-- On a compact phase-space set and for positive h, every Hilbert matrix coefficient of the actual point operator is integrable. -/
theorem point_integrable (f g : WaveSpace) :
    IntegrableOn (fun z => inner ℂ g (pointOperator h z f)) K volume := by
  exact _root_.Wigner.Strip.Interior.point_integrable hh hk f g

/-- The physical localization operator on a compact set, given by the finite weak integral of its Wigner point operators. -/
def localization : WaveSpace →L[ℂ] WaveSpace :=
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  weakIntegral (point_norm hh) (point_integrable hh hk)

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory

/-- The uniform restricted Lebesgue measure normalized by the inverse volume of the body. -/
def bodyLaw (K : Set ℂ) : Measure ℂ := (volume K)⁻¹ • volume.restrict K

/-- The vector mean of the original body's normalized uniform law. -/
def bodyMean (K : Set ℂ) := ∫ z, z ∂bodyLaw K

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- Every continuous vector-valued function is integrable against the normalized law of this compact positive-volume body. -/
theorem bodyLaw_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : IsCompact K) (hv : 0 < volume K) {f : ℂ → F} (hf : Continuous f) :
    Integrable f (bodyLaw K) :=
  (hf.continuousOn.integrableOn_compact hk).smul_measure (ENNReal.inv_ne_top.mpr hv.ne')

/-- The real covariance endomorphism given by integrating the centered rank-one quadratic expression against the body law. -/
def bodyCov (hk : IsCompact K) (hv : 0 < volume K) : Module.End ℝ ℂ where
  toFun v := ∫ z, inner ℝ (z - bodyMean K) v • (z - bodyMean K) ∂bodyLaw K
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    exact integral_add (bodyLaw_integrable hk hv (by fun_prop))
      (bodyLaw_integrable hk hv (by fun_prop))
  map_smul' r x := by
    simp only [inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul _ _

/-- The covariance matrix coefficient equals the integral of the two centered scalar projections. -/
theorem bodyCov_inner (hk : IsCompact K) (hv : 0 < volume K) (v w : ℂ) :
    inner ℝ (bodyCov hk hv v) w =
      ∫ z, inner ℝ (z - bodyMean K) v * inner ℝ (z - bodyMean K) w ∂bodyLaw K := by
  change inner ℝ (∫ z, inner ℝ (z - bodyMean K) v • (z - bodyMean K) ∂bodyLaw K) w = _
  rw [real_inner_comm, ← integral_inner (bodyLaw_integrable hk hv (by fun_prop))]
  simp only [inner_smul_right, real_inner_comm w]

/-- The actual covariance endomorphism is symmetric. -/
theorem bodyCov_symmetric (hk : IsCompact K) (hv : 0 < volume K) :
    (bodyCov hk hv).IsSymmetric := by
  intro v w
  rw [real_inner_comm _ v, bodyCov_inner, bodyCov_inner]
  simp only [mul_comm]

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk

open scoped MatrixOrder in
/-- Every positive real endomorphism of the plane has a unique positive square root. -/
theorem existsUnique_positive_root (C : Module.End ℝ ℂ) (hC : C.IsPositive) :
    ∃! S : Module.End ℝ ℂ, S.IsPositive ∧ S ^ 2 = C := by
  let b := Complex.orthonormalBasisOneI
  let M := (LinearMap.toMatrixOrthonormal b).toAlgEquiv
  have hM (A : Module.End ℝ ℂ) : 0 ≤ M A ↔ A.IsPositive :=
    Matrix.nonneg_iff_posSemidef.trans (LinearMap.posSemidef_toMatrix_iff b)
  refine ⟨M.symm (CFC.sqrt (M C)), ⟨?_, ?_⟩, ?_⟩
  · rw [← hM, M.apply_symm_apply]
    exact CFC.sqrt_nonneg _
  · apply M.injective
    rw [map_pow, M.apply_symm_apply, CFC.sq_sqrt _ ((hM C).mpr hC)]
  · rintro T ⟨hT, hsq⟩
    apply M.injective
    rw [M.apply_symm_apply]
    exact (CFC.sqrt_unique (by rw [← sq, ← map_pow, hsq]) ((hM T).mpr hT)).symm

/-- A strictly positive symmetric covariance admits an invertible positive inverse square root that whitens it. -/
theorem exists_positive_whitening (C : Module.End ℝ ℂ) (hs : C.IsSymmetric)
    (hpos : ∀ x : ℂ, x ≠ 0 → 0 < inner ℝ (C x) x) :
    ∃ L : ℂ ≃ₗ[ℝ] ℂ, L.toLinearMap.IsPositive ∧ L.symm.toLinearMap ^ 2 = C ∧
      L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1 := by
  have hC : C.IsPositive := by
    refine (LinearMap.isPositive_iff _).mpr ⟨hs, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  obtain ⟨S, ⟨hS, hsq⟩, _⟩ := existsUnique_positive_root C hC
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr fun x hx => ?_
    by_contra hne
    apply (hpos x hne).ne'
    rw [← hsq, sq, mul_apply_eq_comp, hx, map_zero, inner_zero_left]
  let E := LinearEquiv.ofBijective S ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hL : E.symm.toLinearMap.IsPositive := LinearEquiv.isPositive_symm_iff.mpr hS
  refine ⟨E.symm, hL, hsq, ?_⟩
  have hE : E.toLinearMap ^ 2 = C := hsq
  rw [hL.adjoint_eq, ← hE, sq]
  ext x
  simp

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- No nonzero centered scalar projection can vanish on the whole nonempty interior. -/
theorem projection_nonzero (hi : (interior K).Nonempty) (v : ℂ) (hv : v ≠ 0) :
    ∃ z ∈ interior K, inner ℝ (z - bodyMean K) v ≠ 0 := by
  obtain ⟨z,hz⟩ := hi
  by_cases h : inner ℝ (z - bodyMean K) v = 0
  · have he : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ interior K := by
      have hc : Continuous (fun t : ℝ => z + t • v) := by fun_prop
      exact (hc.continuousAt.continuousWithinAt).eventually
        (isOpen_interior.eventually_mem (by simpa using hz))
    obtain ⟨t,ht,hz'⟩ := (eventually_mem_nhdsWithin.and he).exists
    refine ⟨_, hz', ?_⟩
    rw [add_sub_right_comm, inner_add_left, h, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_ne_zero (show 0 < t from ht).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  · exact ⟨z,hz,h⟩

/-- A compact positive-volume body with nonempty interior has strictly positive covariance in every nonzero real direction. -/
theorem bodyCov_pos (hk : IsCompact K) (hp : 0 < volume K)
    (hi : (interior K).Nonempty) (v : ℂ) (hv : v ≠ 0) :
    0 < inner ℝ (bodyCov hk hp v) v := by
  let f := fun z => inner ℝ (z - bodyMean K) v * inner ℝ (z - bodyMean K) v
  have hc : Continuous f := by unfold f; fun_prop
  have hn : 0 ≤ f := fun z => mul_self_nonneg _
  rw [bodyCov_inner, integral_pos_iff_support_of_nonneg hn (bodyLaw_integrable hk hp hc)]
  have ho : IsOpen (Function.support f) := isOpen_ne_fun hc continuous_const
  rw [bodyLaw, smul_apply, smul_eq_mul, Measure.restrict_apply ho.measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_pos.mpr hk.measure_ne_top).ne' (ne_of_gt ?_)
  apply lt_of_lt_of_le _ (measure_mono (Set.inter_subset_inter Set.Subset.rfl interior_subset))
  apply IsOpen.measure_pos volume (ho.inter isOpen_interior)
  obtain ⟨z,hz,h⟩ := projection_nonzero hi v hv
  exact ⟨z,mul_ne_zero h h,hz⟩

/-- The chosen actual inverse positive square root of the covariance of the compact body with nonempty interior. -/
noncomputable def whitening (hk : IsCompact K) (hi : (interior K).Nonempty) :=
  (exists_positive_whitening _ (bodyCov_symmetric hk (volume.measure_pos_of_nonempty_interior hi))
    (bodyCov_pos hk _ hi)).choose

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real

/-- The scalar area normalization √(π/(|det L| times volume K)). -/
def normalizeFactor (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) : ℝ :=
  √(π / (|LinearMap.det L.toLinearMap| * (volume K).toReal))

/-- The image of the body after centering, applying the chosen invertible linear map, and area rescaling. -/
def normalizedBody (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (m : ℂ) : Set ℂ :=
  (fun z => normalizeFactor K L • L (z - m)) '' K

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- The paper's normalized body constructed from its actual mean and covariance whitening, then area-rescaled. -/
def isotropicBody (hk : IsCompact K) (hi : (interior K).Nonempty) :=
  normalizedBody K (whitening hk hi) (bodyMean K)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior MeasureTheory Real

/-- Every real scalar dilation of the compact body is compact. -/
theorem scaled_compact {K : Set ℂ} (hk : IsCompact K) (b : ℝ) :
    IsCompact ((fun z : ℂ => b • z) '' K) := hk.image (by fun_prop)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real Filter Topology WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior
variable {K : Set ℂ}

/-- The set of all real spectral values, including negative values, of actual localization on every positive dilation at h = 1. -/
def dilateSpectra (hk : IsCompact K) : Set ℝ :=
  {s | ∃ b : ℝ, 0 < b ∧ s ∈ spectrum ℝ (localization one_pos (scaled_compact hk b))}

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock

/-- The oriented real planar area pairing det(a,b). -/
def wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk

/-- The alternating centered steps (−1)ʲ(zⱼ−c) of the ordered sample list. -/
def steps (c : ℂ) (zs : List ℂ) : List ℂ :=
  List.ofFn fun j : Fin zs.length => (-1 : ℂ) ^ j.val * (zs.get j - c)

/-- The squared norm of the sum of the alternating steps. -/
def endpointSq (c : ℂ) (zs : List ℂ) : ℝ := ‖(steps c zs).sum‖ ^ 2

/-- Half the sum of oriented wedges over pairs of step positions with the first strictly earlier than the second. -/
def area (vs : List ℂ) : ℝ :=
  (∑ i : Fin vs.length, ∑ j : Fin vs.length,
    if i < j then wedge (vs.get i) (vs.get j) else 0) / 2

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior MeasureTheory Real

/-- Lebesgue measure restricted to the body and divided by π; it is the uniform probability law when the body has area π. -/
def uniformPoint (K : Set ℂ) : Measure ℂ :=
  ENNReal.ofReal π⁻¹ • volume.restrict K

/-- The finite product law of k independent planar samples with the specified marginal measure. -/
abbrev samples (μ : Measure ℂ) (k : ℕ) : Measure (Fin k → ℂ) :=
  Measure.pi fun _ => μ

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real

/-- The map from center and ordered samples to squared endpoint distance and signed walk area. -/
def geometry (k : ℕ) (p : ℂ × (Fin k → ℂ)) : ℝ × ℝ :=
  (endpointSq p.1 (List.ofFn p.2), area (steps p.1 (List.ofFn p.2)))

/-- The product of the center measure divided by π and the k-fold sample law with that same marginal. -/
def jointPoints (K : Set ℂ) (k : ℕ) :=
  (uniformPoint K).prod (samples (uniformPoint K) k)

/-- The pushforward of the center-and-sample measure to squared endpoint distance and signed area, a probability law at normalized body area π. -/
def walkLaw (K : Set ℂ) (k : ℕ) := (jointPoints K k).map (geometry k)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk

/-- The complex walk phase X + 4iS formed from squared endpoint distance and signed area. -/
def phase (X S : ℝ) : ℂ := (X : ℂ) + 4 * Complex.I * S

/-- The real part of the reciprocal (k+1)-st power of one plus the complex walk phase. -/
def walkValue (k : ℕ) (X S : ℝ) : ℝ :=
  (((1 + phase X S) ^ (k + 1))⁻¹).re

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk
end

section
open MeasureTheory Filter Finset Real
open scoped Topology
namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk

/-- The finite sum through order 2n²+1 of nᵏ times the expected rational walk statistic of order k. -/
def geometricTest (ν : ℕ → Measure (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ∑ k ∈ range (2*n^2+2), (n : ℝ)^k * ∫ z, walkValue k z.1 z.2 ∂ν k

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk
end

section
open Finset Real
namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk

/-- The exponential Taylor polynomial through the natural order d, evaluated at a real argument. -/
def taylor (d : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (d+1), x^k / (k.factorial : ℝ)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk
end

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open Real Finset

/-- The inverse function selected for the actual odd-degree exponential Taylor polynomial of degree 2m+1. -/
def taylorInverse (m : ℕ) (y : ℝ) : ℝ := Function.invFun (taylor (2*m+1)) y

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- The inverse of the degree-(2n²+1) Taylor polynomial at the geometric test, divided by n. -/
def walkCertificate (K : Set ℂ) (n : ℕ) :=
  taylorInverse (n^2) (geometricTest (walkLaw K) n) / n

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Filter Topology

/-- The exact nonnegative endpoint ripple amplitude √((√k · 2ᵏ)⁻¹). -/
def amplitude (k : ℕ) : ℝ := √((√(k:ℝ) * 2^k)⁻¹)

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Filter Topology
open Real MeasureTheory intervalIntegral

/-- The radial graph of the endpoint ripple, 1 + amplitude(k) cos(kt). -/
def radius (k : ℕ) (t : ℝ) := 1 + amplitude k * cos (k*t)

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Real Filter Topology
open scoped ComplexConjugate

/-- The unit circle direction exp(i t) at real angle t. -/
def direction (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Real MeasureTheory Filter Set WignerPaperIPalomar.PlanarWalk.Wigner.Fock

/-- The radial set whose points satisfy the actual ripple bound at their complex argument. -/
def shape (k : ℕ) := {z : ℂ | ‖z‖ ≤ radius k z.arg}

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Real Filter Set Metric Topology

/-- The actual polar boundary parametrization radius(k,t) exp(i t). -/
def boundaryCurve (k : ℕ) (t : ℝ) : ℂ := radius k t • direction t

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open Real Filter Topology

/-- The signed curvature expression of the actual polar curve using its radius and first and second derivatives. -/
def polarCurvature (k : ℕ) (t : ℝ) : ℝ :=
  let r := radius k t
  let v := deriv (radius k) t
  (r^2 + 2*v^2 - r * deriv (deriv (radius k)) t) / ((r^2+v^2) * √(r^2+v^2))

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] Complex.instFiniteDimensionalReal

/-- The actual native and canonical displaced parity maps coincide by their a.e. representatives. -/
private theorem nativeParityIsometry_eq (h q p : ℝ) :
    _root_.Wigner.Fock.parityIsometry h q p = parityIsometry h q p := by
  apply LinearIsometry.ext
  intro g
  apply Lp.ext
  have hn := _root_.Wigner.Fock.parity_ae h q p g
  have hw : _root_.Wigner.Fock.parityWave h q p g = parityWave h q p g := rfl
  rw [hw] at hn
  exact hn.trans (parityLp_ae h q p g).symm

/-- The point operators are the same actual bounded maps, not merely equal in norm. -/
private theorem nativePointOperator_eq (h : ℝ) (z : ℂ) :
    _root_.Wigner.Strip.Interior.pointOperator h z = pointOperator h z := by
  simp only [_root_.Wigner.Strip.Interior.pointOperator, pointOperator, nativeParityIsometry_eq]

variable {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)

/-- Every Hilbert coefficient of the localization agrees through the literal weak integral. -/
private theorem nativeLocalization_eq :
    _root_.Wigner.Strip.Interior.localization hh hk = localization hh hk := by
  letI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  have hn : inner ℂ g (_root_.Wigner.Strip.Interior.localization hh hk f) =
      ∫ z in K, inner ℂ g (_root_.Wigner.Strip.Interior.pointOperator h z f) := by
    exact _root_.Wigner.Strip.Interior.weakIntegral_inner (μ := volume.restrict K)
      (_root_.Wigner.Strip.Interior.point_norm hh)
      (_root_.Wigner.Strip.Interior.point_integrable hh hk) f g
  have hc : inner ℂ g (localization hh hk f) =
      ∫ z in K, inner ℂ g (pointOperator h z f) := by
    let B : WaveSpace →L⋆[ℂ] WaveSpace →L[ℂ] ℂ :=
      (weakForm (μ := volume.restrict K) (point_integrable hh hk)).mkContinuous₂
        ((volume.restrict K).real Set.univ * (π*h)⁻¹)
        (fun a b => weak_integral_bound (μ := volume.restrict K) (point_norm hh) b a)
    change inner ℂ g (ContinuousLinearMap.adjoint (continuousLinearMapOfBilin B) f) = _
    calc
      _ = inner ℂ (continuousLinearMapOfBilin B g) f :=
        ContinuousLinearMap.adjoint_inner_right (continuousLinearMapOfBilin B) g f
      _ = B g f := continuousLinearMapOfBilin_apply B g f
      _ = _ := rfl
  calc
    inner ℂ g (_root_.Wigner.Strip.Interior.localization hh hk f) = _ := hn
    _ = ∫ z in K, inner ℂ g (pointOperator h z f) := by
      simp only [nativePointOperator_eq]
    _ = inner ℂ g (localization hh hk f) := hc.symm

end WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint
open MeasureTheory Real Filter Topology Metric
variable {K : Set ℂ}

/-- The original and copied covariance maps have the very same integrated rank-one data. -/
private theorem nativeBodyCov_eq (hk : IsCompact K) (hp : 0 < volume K) :
    _root_.Wigner.Walk.bodyCov hk hp = bodyCov hk hp := rfl

/-- The selected whitening maps agree: their inverse maps are positive square roots of the same covariance, hence equal by the native uniqueness theorem. -/
private theorem nativeWhitening_eq (hk : IsCompact K) (hi : (interior K).Nonempty) :
    _root_.Wigner.Walk.whitening hk hi = whitening hk hi := by
  let hp : 0 < volume K := volume.measure_pos_of_nonempty_interior hi
  have hpos : (bodyCov hk hp).IsPositive := by
    refine (LinearMap.isPositive_iff _).mpr ⟨bodyCov_symmetric hk hp, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (bodyCov_pos hk hp hi x hx).le
  obtain ⟨S, hS, hUnique⟩ := _root_.Wigner.Walk.existsUnique_positive_root (bodyCov hk hp) hpos
  have hn := _root_.Wigner.Walk.whitening_spec hk hi hp
  have hc : (whitening hk hi).toLinearMap.IsPositive ∧
      (whitening hk hi).symm.toLinearMap ^ 2 = bodyCov hk hp ∧
      (whitening hk hi).toLinearMap * bodyCov hk hp *
        LinearMap.adjoint (whitening hk hi).toLinearMap = 1 := by
    unfold whitening
    exact (exists_positive_whitening _ (bodyCov_symmetric hk hp)
      (bodyCov_pos hk hp hi)).choose_spec
  have hns : (_root_.Wigner.Walk.whitening hk hi).symm.toLinearMap = S :=
    hUnique _ ⟨LinearEquiv.isPositive_symm_iff.mpr hn.1, hn.2.1.trans (nativeBodyCov_eq hk hp)⟩
  have hcs : (whitening hk hi).symm.toLinearMap = S :=
    hUnique _ ⟨LinearEquiv.isPositive_symm_iff.mpr hc.1, hc.2.1⟩
  have hs : (_root_.Wigner.Walk.whitening hk hi).symm = (whitening hk hi).symm := by
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun (hns.trans hcs.symm) x
  simpa only [LinearEquiv.symm_symm] using
    congrArg (fun e : ℂ ≃ₗ[ℝ] ℂ => e.symm) hs

private theorem nativeIsotropicBody_eq (hk : IsCompact K) (hi : (interior K).Nonempty) :
    _root_.Wigner.Walk.isotropicBody hk hi = isotropicBody hk hi := by
  unfold _root_.Wigner.Walk.isotropicBody isotropicBody
  rw [nativeWhitening_eq] <;> rfl

private theorem nativeDilateSpectra_eq (hk : IsCompact K) :
    _root_.Wigner.Walk.dilateSpectra hk = dilateSpectra hk := by
  simp only [_root_.Wigner.Walk.dilateSpectra, dilateSpectra,
    WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior.nativeLocalization_eq]

private theorem nativeWalkLaw_eq (K : Set ℂ) :
    _root_.Wigner.Walk.walkLaw K = walkLaw K := rfl

private theorem nativeGeometricTest_eq (ν : ℕ → Measure (ℝ × ℝ)) :
    _root_.Wigner.Walk.geometricTest ν = geometricTest ν := rfl

private theorem nativeTaylor_eq (d : ℕ) :
    _root_.Wigner.Walk.taylor d = taylor d := rfl

private theorem nativeWalkCertificate_eq (K : Set ℂ) :
    _root_.Wigner.Walk.walkCertificate K = walkCertificate K := rfl

private theorem nativeRadius_eq (k : ℕ) :
    _root_.Wigner.Strip.Endpoint.radius k = radius k := rfl

private theorem nativeShape_eq (k : ℕ) :
    _root_.Wigner.Strip.Endpoint.shape k = shape k := rfl

private theorem nativeBoundaryCurve_eq (k : ℕ) :
    _root_.Wigner.Strip.Endpoint.boundaryCurve k = boundaryCurve k := rfl

private theorem nativePolarCurvature_eq (k : ℕ) :
    _root_.Wigner.Strip.Endpoint.polarCurvature k = polarCurvature k := rfl

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Fock WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Interior MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- Appendix A.1: all positive integer walk tests characterize each upper spectral threshold; failure is eventual, with exact finite or infinite exponential rate. -/
theorem original_walk_tests (hk : IsCompact K) (hi : (interior K).Nonempty) :
    let P := geometricTest (walkLaw (isotropicBody hk hi))
    (∀ n : ℕ, 0 < n → 0 < P n) ∧
    (∀ b : ℝ, (∀ s ∈ dilateSpectra hk, s ≤ b) ↔
      ∀ n : ℕ, 0 < n → P n ≤ taylor (2*n^2+1) (n*b)) ∧
    ((∀ s ∈ dilateSpectra hk, s ≤ 1) ↔
      ∀ n : ℕ, 0 < n → P n ≤ taylor (2*n^2+1) n) ∧
    (∀ b : ℝ, (∃ s ∈ dilateSpectra hk, b < s) →
      ∀ᶠ n : ℕ in atTop, taylor (2*n^2+1) (n*b) < P n) ∧
    (BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (P n) / n) atTop (𝓝 (sSup (dilateSpectra hk)))) ∧
    (¬ BddAbove (dilateSpectra hk) →
      Tendsto (fun n : ℕ => log (P n) / n) atTop atTop) := by
  simpa only [nativeIsotropicBody_eq, nativeDilateSpectra_eq, nativeWalkLaw_eq,
    nativeGeometricTest_eq, nativeTaylor_eq] using
    (_root_.Wigner.Walk.original_walk_tests hk hi)

/-- Appendix A.2: the inverse-Taylor certificates bound the log rate and converge to the exact spectral supremum, or diverge to positive infinity. -/
theorem original_walk_certificate (hk : IsCompact K) (hi : (interior K).Nonempty) :
    let L := isotropicBody hk hi
    (BddAbove (dilateSpectra hk) →
      (∀ n : ℕ, 0 < n → log (geometricTest (walkLaw L) n) / n ≤ walkCertificate L n ∧
        walkCertificate L n ≤ sSup (dilateSpectra hk)) ∧
      Tendsto (walkCertificate L) atTop (𝓝 (sSup (dilateSpectra hk)))) ∧
    (¬ BddAbove (dilateSpectra hk) → Tendsto (walkCertificate L) atTop atTop) := by
  simpa only [nativeIsotropicBody_eq, nativeDilateSpectra_eq, nativeWalkLaw_eq,
    nativeGeometricTest_eq, nativeWalkCertificate_eq] using
    (_root_.Wigner.Walk.original_walk_certificate hk hi)

/-- Appendix A.2: a spectral upper bound of one on all positive dilations forces the stated positive slack in every positive-order test. -/
theorem original_walk_margin (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hb : ∀ s ∈ dilateSpectra hk, s ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 < (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ∧
      (1 - exp (-1)) * (taylor (2*n^2+1) n - taylor (2*n^2+1) (n / √2)) ≤
        taylor (2*n^2+1) n - geometricTest (walkLaw (isotropicBody hk hi)) n := by
  have hbn : ∀ s ∈ _root_.Wigner.Walk.dilateSpectra hk, s ≤ 1 := by
    simpa only [nativeDilateSpectra_eq] using hb
  simpa only [nativeIsotropicBody_eq, nativeWalkLaw_eq,
    nativeGeometricTest_eq, nativeTaylor_eq] using
    (_root_.Wigner.Walk.original_walk_margin hk hi hbn hn)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

namespace WignerPaperIPalomar.PlanarWalk.Wigner.Walk
open WignerPaperIPalomar.PlanarWalk.Wigner.Strip.Endpoint Filter Topology Metric

/-- Appendix A.2: arbitrarily near the disk, an even centrally symmetric convex analytic positively curved witness passes any prescribed finite positive-order tests but has a spectral violation. -/
theorem no_finite_walk_test_analytic (I : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∃ hc : IsCompact (shape k), ∃ hi : (interior (shape k)).Nonempty,
      0 < k ∧ Even k ∧ Convex ℝ (shape k) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      hausdorffDist (shape k) (closedBall (0 : ℂ) 1) < δ ∧
      frontier (shape k) = Set.range (boundaryCurve k) ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun x => (boundaryCurve k x).re) t ∧
        AnalyticAt ℝ (fun x => (boundaryCurve k x).im) t) ∧
      (∀ t : ℝ,
        let X := fun x => (boundaryCurve k x).re
        let Y := fun x => (boundaryCurve k x).im
        0 < (deriv X t)^2 + (deriv Y t)^2 ∧
        0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      (∀ m ∈ I, 0 < m → geometricTest (walkLaw (isotropicBody hc hi)) m <
        taylor (2*m^2+1) m) ∧ (∃ s ∈ dilateSpectra hc, 1 < s) := by
  simpa only [nativeIsotropicBody_eq, nativeDilateSpectra_eq, nativeWalkLaw_eq,
    nativeGeometricTest_eq, nativeTaylor_eq, nativeRadius_eq, nativeShape_eq,
    nativeBoundaryCurve_eq, nativePolarCurvature_eq] using
    (_root_.Wigner.Walk.no_finite_walk_test_analytic I hδ)

end WignerPaperIPalomar.PlanarWalk.Wigner.Walk

end
