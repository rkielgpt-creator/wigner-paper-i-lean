module
public import Mathlib
public import WeakAssembly
public import GenericStripAdmissible
public import StripProfileSpectrum
public import StripProfileDensity
public import StripPrescribed
public import RateResidual

/-!
# Sharp Wigner bounds: canonical generic strip profiles, Section 8
The actual open-strip profile spaces with their induced supremum pseudometric,
physical localization excess, and extended-real normalized lower rate. The two
actual geometry and integrability formation theorems are explicit auxiliary targets.
-/

@[expose] public section
noncomputable section

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- The physical complex Hilbert space L²(ℝ) with Lebesgue measure. -/
abbrev WaveSpace := Lp ℂ 2 (volume : Measure ℝ)

end WignerPaperIPalomar.PlanarGeneric.Wigner.Fock

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- The exact angular phase exp(−i p y/h) in the one-dimensional Wigner convention. -/
def oscillation (h p y : ℝ) : ℂ := Complex.exp (-((p*y/h : ℝ) : ℂ) * I)

/-- The oscillatory phase has unit modulus for all real parameters. -/
theorem oscillation_norm (h p y : ℝ) : ‖oscillation h p y‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

end WignerPaperIPalomar.PlanarGeneric.Wigner.Fock

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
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

end WignerPaperIPalomar.PlanarGeneric.Wigner.Fock

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarGeneric.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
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

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarGeneric.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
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

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarGeneric.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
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

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior

section
open WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord

/-- The real radial boundary point at angle θ: the real trace of f multiplied by the unit-circle point. -/
def polarPoint (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  ((f θ).re : ℂ) * circleMap 0 1 θ

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord
end

section
open Set Metric
namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord

/-- The filled planar polar set containing every radial segment from zero to the specified polar boundary point. -/
def radialBody (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ θ : ℝ, ∃ u ∈ Icc (0 : ℝ) 1, z = (u : ℂ) * polarPoint f θ}

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord
end

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval
open Real MeasureTheory Set Filter Topology WignerPaperIPalomar.PlanarGeneric.Wigner.Fock WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open scoped Pointwise

/-- A nonnegative radial function exactly describes membership on every positive-radius ray; the zero-radius pole is excluded from the membership equivalence. -/
def HasRadialMask (K : Set ℂ) (r : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ r t) ∧ ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t)

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval
open Real Set Filter Metric WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord

/-- A common strict lower margin for both the real radial trace and its actual polar curvature numerator. -/
def GenericPolarMargin (F : ℂ → ℂ) (c : ℝ) : Prop :=
  let r := fun t : ℝ => (F t).re
  ∀ t : ℝ, c < r t ∧ c < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval
open Set Real Filter WignerPaperIPalomar.PlanarGeneric.Wigner.Fock WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open scoped Pointwise
attribute [-instance] CommCStarAlgebra.toNormedCommRing
variable {s : ℝ} {F : ℂ → ℂ}

/-- An analytic periodic profile on the open strip with positive radial and polar-curvature margins defines an actual compact strictly convex filled radial body, containing zero in its interior with exact mask and frontier. -/
theorem generic_admissible_body (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hc : GenericPolarMargin F 0) :
    IsCompact (radialBody F) ∧ StrictConvex ℝ (radialBody F) ∧
      (0 : ℂ) ∈ interior (radialBody F) ∧
      HasRadialMask (radialBody F) (fun t => (F t).re) ∧
      range (polarPoint F) = frontier (radialBody F) := by
  exact _root_.Wigner.Oval.generic_admissible_body hs hp hf hc

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric WignerPaperIPalomar.PlanarGeneric.Wigner.Fock WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open scoped ComplexConjugate NNReal
variable {K : Set ℂ} {h : ℝ}

/-- The nonnegative part of the actual real spectral supremum of compact localization minus one. -/
def localizationExcess (hh : 0 < h) (hk : IsCompact K) : ℝ :=
  max (sSup (spectrum ℝ (localization hh hk)) - 1) 0

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval
open Set Real Filter Topology MeasureTheory WignerPaperIPalomar.PlanarGeneric.Wigner.Fock WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord
open scoped Pointwise

/-- An open-strip bounded holomorphic periodic representative with real trace and positive polar radius/curvature numerator; the independent symmetry and boundary conditions are encoded by propositions. -/
structure StripProfile (s : ℝ) (symm boundary : Prop) where
  F : ℂ → ℂ
  bounded : ∃ M : ℝ, ∀ z : ℂ, |z.im| < s → ‖F z‖ ≤ M
  periodic : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z
  holomorphic : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}
  real_on_real : ∀ t : ℝ, (F t).im = 0
  polar : let r := fun t : ℝ => (F t).re
          ∀ t : ℝ, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t
  half : symm → ∀ t : ℝ, F (t + (π:ℂ)) = F t
  extend : boundary → ContinuousOn F {z : ℂ | |z.im| ≤ s}

namespace StripProfile
variable {s : ℝ} {symm boundary : Prop}

/-- The actual bounded continuous function obtained by restricting the holomorphic profile to the open strip. -/
def restriction (P : StripProfile s symm boundary) :
    BoundedContinuousFunction {z : ℂ // |z.im| < s} ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => P.F z)
    P.holomorphic.continuousOn.domRestrict P.bounded.choose
    (fun z => P.bounded.choose_spec z z.property)

/-- The relative supremum pseudometric induced by restriction; differing representative values outside the strip do not affect distance. -/
instance : PseudoMetricSpace (StripProfile s symm boundary) :=
  PseudoMetricSpace.induced restriction inferInstance

end StripProfile
end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology WignerPaperIPalomar.PlanarGeneric.Wigner.Fock WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
variable {s : ℝ} {symm boundary : Prop}

/-- The infimum of the actual real radial trace over all real angles. -/
def minRadius (P : StripProfile s symm boundary) : ℝ :=
  sInf (range fun t : ℝ => (P.F t).re)

/-- The actual physical localization excess at h = 1 on the real dilation of the compact radial body formed from the profile. -/
def excess (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) : ℝ :=
  localizationExcess (h:=1) zero_lt_one
    ((generic_admissible_body hs P.periodic P.holomorphic P.polar).1.smul R)

/-- The normalized negative log spectral excess divided by minRadius² times R², with positive infinity assigned to zero excess. -/
def decay (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) : EReal :=
  if P.excess hs R = 0 then ⊤ else ((-log (P.excess hs R) / (P.minRadius^2 * R^2) : ℝ) : EReal)

/-- The extended-real lower limit of normalized decay along scales tending to infinity within the prescribed set D. -/
def lowerRate (P : StripProfile s symm boundary) (hs : 0 < s) (D : Set ℝ) : EReal :=
  liminf (P.decay hs) (atTop ⊓ 𝓟 D)

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
open Real Set
open WignerPaperIPalomar.PlanarGeneric.Wigner.Strip

/-- The critical strip half-width log(2)/2. -/
def critical : ℝ := log 2 / 2

end WignerPaperIPalomar.PlanarGeneric.Wigner.Fock

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Fock.Rate
open Real Set Filter Topology WignerPaperIPalomar.PlanarGeneric.Wigner.Strip
variable {s x : ℝ}

/-- The critical strip half-width is strictly positive. -/
theorem crit_pos : 0 < critical := by
  unfold critical
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

end WignerPaperIPalomar.PlanarGeneric.Wigner.Fock.Rate

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior
open WignerPaperIPalomar.PlanarGeneric.Wigner.Fock MeasureTheory Filter Topology Real InnerProductSpace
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

end WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology MeasureTheory WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
open WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Chord WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior

/-- The native representative retains all eight fields of the actual holomorphic profile. -/
private def profileToNative {s : ℝ} {symm boundary : Prop} (P : StripProfile s symm boundary) :
    _root_.Wigner.Oval.StripProfile s symm boundary :=
  ⟨P.F, P.bounded, P.periodic, P.holomorphic, P.real_on_real, P.polar, P.half, P.extend⟩

private def profileFromNative {s : ℝ} {symm boundary : Prop}
    (P : _root_.Wigner.Oval.StripProfile s symm boundary) : StripProfile s symm boundary :=
  ⟨P.F, P.bounded, P.periodic, P.holomorphic, P.real_on_real, P.polar, P.half, P.extend⟩

/-- The bounded continuous restrictions are equal as functions, irrespective of their chosen bound proofs. -/
private theorem nativeRestriction_eq {s : ℝ} {symm boundary : Prop}
    (P : StripProfile s symm boundary) :
    _root_.Wigner.Oval.StripProfile.restriction (profileToNative P) = restriction P := by
  apply BoundedContinuousFunction.ext
  intro z
  rfl

/-- This is the genuine distance-preserving bijection for the original induced supremum pseudometrics. -/
private def profileIso (s : ℝ) (symm boundary : Prop) :
    StripProfile s symm boundary ≃ᵢ _root_.Wigner.Oval.StripProfile s symm boundary where
  toEquiv := {
    toFun := profileToNative
    invFun := profileFromNative
    left_inv := by intro P; cases P; rfl
    right_inv := by intro P; cases P; rfl }
  isometry_toFun := by
    apply isometry_iff_dist_eq.mpr
    intro P Q
    change dist (_root_.Wigner.Oval.StripProfile.restriction (profileToNative P))
      (_root_.Wigner.Oval.StripProfile.restriction (profileToNative Q)) =
        dist (restriction P) (restriction Q)
    simp only [nativeRestriction_eq]

private def profileHomeomorph (s : ℝ) (symm boundary : Prop) :
    StripProfile s symm boundary ≃ₜ _root_.Wigner.Oval.StripProfile s symm boundary :=
  (profileIso s symm boundary).toHomeomorph

/-- The actual radial body localization has exactly the same spectral excess. -/
private theorem nativeExcess_eq {s : ℝ} {symm boundary : Prop}
    (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) :
    _root_.Wigner.Oval.StripProfile.excess (profileToNative P) hs R = excess P hs R := by
  unfold _root_.Wigner.Oval.StripProfile.excess excess
  unfold _root_.Wigner.Oval.localizationExcess localizationExcess
  rw [WignerPaperIPalomar.PlanarGeneric.Wigner.Strip.Interior.nativeLocalization_eq] <;> rfl

private theorem nativeMinRadius_eq {s : ℝ} {symm boundary : Prop}
    (P : StripProfile s symm boundary) :
    _root_.Wigner.Oval.StripProfile.minRadius (profileToNative P) = minRadius P := rfl

private theorem nativeDecay_eq {s : ℝ} {symm boundary : Prop}
    (P : StripProfile s symm boundary) (hs : 0 < s) (R : ℝ) :
    _root_.Wigner.Oval.StripProfile.decay (profileToNative P) hs R = decay P hs R := by
  simp only [_root_.Wigner.Oval.StripProfile.decay, decay, nativeExcess_eq, nativeMinRadius_eq]

private theorem nativeLowerRate_eq {s : ℝ} {symm boundary : Prop}
    (P : StripProfile s symm boundary) (hs : 0 < s) (D : Set ℝ) :
    _root_.Wigner.Oval.StripProfile.lowerRate (profileToNative P) hs D = lowerRate P hs D := by
  have h : _root_.Wigner.Oval.StripProfile.decay (profileToNative P) hs =
      decay P hs := funext (nativeDecay_eq P hs)
  simp only [_root_.Wigner.Oval.StripProfile.lowerRate, lowerRate, h]

/-- Residual membership is genuinely preserved in both directions by the profile homeomorphism. -/
private theorem nativeResidual_iff {s : ℝ} {symm boundary : Prop} (hs : 0 < s)
    (A : Set (_root_.Wigner.Oval.StripProfile s symm boundary)) :
    (profileHomeomorph s symm boundary ⁻¹' A) ∈ residual (StripProfile s symm boundary) ↔
      A ∈ residual (_root_.Wigner.Oval.StripProfile s symm boundary) := by
  let e := profileHomeomorph s symm boundary
  letI : BaireSpace (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    _root_.Wigner.Oval.StripProfile.baire symm boundary hs
  letI : BaireSpace (StripProfile s symm boundary) := e.symm.baireSpace
  change (e ⁻¹' A) ∈ residual (StripProfile s symm boundary) ↔
    A ∈ residual (_root_.Wigner.Oval.StripProfile s symm boundary)
  constructor
  · intro h
    obtain ⟨T, hT, hG, hD⟩ := mem_residual.mp h
    refine mem_residual.mpr ⟨e.symm ⁻¹' T, ?_,
      IsGδ.preimage e.symm.continuous hG, hD.preimage e.symm.isOpenMap⟩
    intro P hP
    have h' : e (e.symm P) ∈ A := hT hP
    simpa only [e.apply_symm_apply] using h'
  · intro h
    obtain ⟨T, hT, hG, hD⟩ := mem_residual.mp h
    exact mem_residual.mpr ⟨e ⁻¹' T, fun P hP => hT hP,
      IsGδ.preimage e.continuous hG, hD.preimage e.isOpenMap⟩

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology
variable {s : ℝ}

/-- Section 8.1: for each symmetry and boundary option and positive strip half-width at most log(2)/2, arbitrarily late positive excess is dense residual Gδ and the exact-cap set is closed nowhere dense. -/
theorem generic_spectral (symm boundary : Prop) (hs : 0 < s) (hs' : s ≤ log 2 / 2) :
    let late := {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      0 < P.excess hs R}
    let sharp := {P : StripProfile s symm boundary | ∀ R, 0 < R → P.excess hs R = 0}
    IsGδ late ∧ late ∈ residual (StripProfile s symm boundary) ∧ Dense late ∧
      IsClosed sharp ∧ IsNowhereDense sharp := by
  let e := profileHomeomorph s symm boundary
  let L : Set (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    {P | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ 0 < P.excess hs R}
  let S : Set (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    {P | ∀ R, 0 < R → P.excess hs R = 0}
  have hL : e ⁻¹' L = {P : StripProfile s symm boundary |
      ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ 0 < P.excess hs R} := by
    ext P
    change (∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      0 < _root_.Wigner.Oval.StripProfile.excess (profileToNative P) hs R) ↔
      (∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ 0 < P.excess hs R)
    simp only [nativeExcess_eq]
  have hS : e ⁻¹' S = {P : StripProfile s symm boundary | ∀ R, 0 < R → P.excess hs R = 0} := by
    ext P
    change (∀ R, 0 < R → _root_.Wigner.Oval.StripProfile.excess (profileToNative P) hs R = 0) ↔
      (∀ R, 0 < R → P.excess hs R = 0)
    simp only [nativeExcess_eq]
  have hn := _root_.Wigner.Oval.StripProfile.generic_spectral symm boundary hs hs'
  change IsGδ L ∧ L ∈ residual (_root_.Wigner.Oval.StripProfile s symm boundary) ∧
    Dense L ∧ IsClosed S ∧ IsNowhereDense S at hn
  obtain ⟨hG, hR, hD, hC, hN⟩ := hn
  have hCD := isClosed_isNowhereDense_iff_compl.mp ⟨hC, hN⟩
  have hO : IsOpen (e ⁻¹' Sᶜ) := e.continuous.isOpen_preimage _ hCD.1
  have hdC : Dense (e ⁻¹' Sᶜ) := hCD.2.preimage e.isOpenMap
  have hN' : IsClosed (e ⁻¹' S) ∧ IsNowhereDense (e ⁻¹' S) :=
    isClosed_isNowhereDense_iff_compl.mpr (by
      simpa only [Set.preimage_compl] using And.intro hO hdC)
  change IsGδ {P : StripProfile s symm boundary |
      ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ 0 < P.excess hs R} ∧
    {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧
      0 < P.excess hs R} ∈ residual (StripProfile s symm boundary) ∧
    Dense {P : StripProfile s symm boundary | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ 0 < P.excess hs R} ∧
    IsClosed {P : StripProfile s symm boundary | ∀ R, 0 < R → P.excess hs R = 0} ∧
      IsNowhereDense {P : StripProfile s symm boundary | ∀ R, 0 < R → P.excess hs R = 0}
  rw [← hL, ← hS]
  exact ⟨IsGδ.preimage e.continuous hG, (nativeResidual_iff hs L).2 hR,
    hD.preimage e.isOpenMap, hN'.1, hN'.2⟩

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology WignerPaperIPalomar.PlanarGeneric.Wigner.Fock
variable {s : ℝ} {symm boundary : Prop}

/-- Section 8.1: each open-strip supremum pseudometric profile space, for either symmetry and boundary option, is Baire at every positive half-width. -/
theorem baire (symm boundary : Prop) (hs : 0 < s) :
    BaireSpace (StripProfile s symm boundary) := by
  letI : BaireSpace (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    _root_.Wigner.Oval.StripProfile.baire symm boundary hs
  exact (profileHomeomorph s symm boundary).symm.baireSpace

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology
variable {s : ℝ}

/-- Section 8.2: for every unbounded-above prescribed scale set, the normalized lower rate is generically strictly between zero and 2(1−exp(−2s)). -/
theorem prescribed_rate (symm boundary : Prop)
    (hs : 0 < s) (hs' : s ≤ log 2 / 2) (D : Set ℝ) (hD : ¬ BddAbove D) :
    {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧
      P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)}
      ∈ residual (StripProfile s symm boundary) := by
  let e := profileHomeomorph s symm boundary
  let L : Set (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    {P | 0 < P.lowerRate hs D ∧ P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)}
  have hL : e ⁻¹' L = {P : StripProfile s symm boundary | 0 < P.lowerRate hs D ∧
      P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)} := by
    ext P
    change (0 < _root_.Wigner.Oval.StripProfile.lowerRate (profileToNative P) hs D ∧
      _root_.Wigner.Oval.StripProfile.lowerRate (profileToNative P) hs D <
        ((2 * (1 - exp (-2 * s)) : ℝ) : EReal)) ↔
      (0 < P.lowerRate hs D ∧ P.lowerRate hs D < ((2 * (1 - exp (-2 * s)) : ℝ) : EReal))
    simp only [nativeLowerRate_eq]
  have hn : L ∈ residual (_root_.Wigner.Oval.StripProfile s symm boundary) :=
    _root_.Wigner.Oval.StripProfile.prescribed_rate symm boundary hs hs' D hD
  rw [← hL]
  exact (nativeResidual_iff hs L).2 hn

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

namespace WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile
open Real Set Filter Topology WignerPaperIPalomar.PlanarGeneric.Wigner.Fock

/-- Section 8.2: at critical half-width, any residual upper bound on the prescribed-set normalized lower rate is at least one. -/
theorem residual_critical_bound (symm boundary : Prop) (D : Set ℝ) {b : ℝ}
    (hres : {P : StripProfile critical symm boundary | P.lowerRate Rate.crit_pos D ≤ (b:EReal)}
      ∈ residual (StripProfile critical symm boundary)) :
    1 ≤ b := by
  let e := profileHomeomorph critical symm boundary
  let L : Set (_root_.Wigner.Oval.StripProfile critical symm boundary) :=
    {P | P.lowerRate _root_.Wigner.Fock.Rate.crit_pos D ≤ (b : EReal)}
  have hL : e ⁻¹' L = {P : StripProfile critical symm boundary |
      P.lowerRate Rate.crit_pos D ≤ (b : EReal)} := by
    ext P
    change (_root_.Wigner.Oval.StripProfile.lowerRate (profileToNative P)
      Rate.crit_pos D ≤ (b : EReal)) ↔
      P.lowerRate Rate.crit_pos D ≤ (b : EReal)
    have he := congrArg (fun x : EReal => x ≤ (b : EReal))
      (nativeLowerRate_eq P Rate.crit_pos D)
    exact ⟨Eq.mp he, Eq.mpr he⟩
  have hpre : e ⁻¹' L ∈ residual (StripProfile critical symm boundary) := hL.symm ▸ hres
  have hn : L ∈ residual (_root_.Wigner.Oval.StripProfile critical symm boundary) :=
    (nativeResidual_iff Rate.crit_pos L).1 hpre
  exact _root_.Wigner.Oval.StripProfile.residual_critical_bound symm boundary D hn

end WignerPaperIPalomar.PlanarGeneric.Wigner.Oval.StripProfile

end
