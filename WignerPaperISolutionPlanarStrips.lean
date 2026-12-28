module
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.ParametricCircleIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UrysohnsLemma
public import Std
public import VariationalGap
public import AngularGain
public import WeakAssembly
public import HermiteAllModes
public import PositiveStrip
public import PhysicalEndpoint
public import PlanarShearGeometry
public import StripFourthHarmonic
public import StripExampleWigner
public import PaperOneChordContinuation
public import PaperOneStripSpectrum

@[expose] public section
noncomputable section

/-!
# Sharp Wigner bounds: strip geometry and spectral examples

Literal independent statement interface for article §5.1–5.5 (strip examples, spectral gap, chord continuation, Hermite tail and action lemmas) in Ryan Kielhorn's published
Paper I, DOI 10.5281/zenodo.25699257. All needed mathematical definitions and
their genuine proof fields are copied from the published native development.
The explicitly selected formation assertions are also compared. The
intentional proof holes occur only in the listed theorem targets; the
original Solution contains the actual proved statements.
-/

-- Original module: HermiteRotation
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- The complex L² Hilbert space of real-line wave functions. -/
abbrev WaveSpace := Lp ℂ 2 (volume : Measure ℝ)

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: DividedChord
section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace WignerPaperIPalomar.PlanarStrips.Strip.Interior
variable {U V : Set ℂ} {X : ℂ → ℂ → ℂ}

/-- The affine segment interpolation from x to y. -/
def seg (x y : ℂ) (s : ℝ) := x + (s:ℂ) * (y-x)

/-- The divided-difference extension obtained by integrating the complex derivative along a segment. -/
def dd (g : ℂ → ℂ) (x y : ℂ) := ∫ s : ℝ in 0..1, deriv g (seg x y s)

end WignerPaperIPalomar.PlanarStrips.Strip.Interior
end

-- Original module: FockCoefficient
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Complex MeasureTheory Set Metric Real

/-- The Taylor coefficient at zero of a complex function, with the factorial normalization. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: HermitePackets
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- The generating Gaussian packet whose Taylor coefficients determine Hermite waves. -/
def packet (h x : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (((-(x^2/(2*h)) : ℝ) : ℂ) + ((√(2/h)*x : ℝ) : ℂ) * u - u^2/2)

/-- The scale-h Hermite wave obtained from the normalized packet Taylor coefficient. -/
def hermite (h : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((√(n.factorial : ℝ) / √(√(π*h)) : ℝ) : ℂ) * coeff (packet h x) n

/-- The complex exponential of the Fourier phase in the cross Wigner integral. -/
def oscillation (h p y : ℝ) : ℂ := Complex.exp (-((p*y/h : ℝ) : ℂ) * I)

theorem oscillation_norm (h p y : ℝ) : ‖oscillation h p y‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: StripComparison
section
namespace WignerPaperIPalomar.PlanarStrips.Strip
open Lean.Grind Std
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

/-- The two-index rational weight (1-x)(1-y)/(1-xy). -/
def pair (x y : R) : R := (1-x)*(1-y)/(1-x*y)

/-- The single-index rational slope (1-x)/(1+x). -/
def slope (x : R) : R := (1-x)/(1+x)

/-- A normalized positive strictly decreasing multiplicative weight in additive time. -/
structure Decay (R : Type u) [Lean.Grind.Field R] [LE R] [LT R] where
  E : R → R
  at_zero : E 0 = 1
  add : ∀ r s, E (r+s) = E r * E s
  pos : ∀ r, 0 < E r
  decreases : ∀ {r s}, r < s → E s < E r

end WignerPaperIPalomar.PlanarStrips.Strip
end

-- Original module: StripComparison
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Decay
open Lean.Grind Std
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
variable (D : Decay R)

/-- The single-mode action W*slope(E(p))-2ap. -/
def action (W a p : R) : R := W * slope (D.E p) - 2*a*p

end WignerPaperIPalomar.PlanarStrips.Strip.Decay
end

-- Original module: VariationalGap
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Decay
open Lean.Grind Std
variable {R : Type u} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
variable (D : Decay R)

/-- The scalar action comes arbitrarily close from below to the given value J. -/
def Approachable (V a J : R) : Prop :=
  ∀ δ : R, 0 < δ → ∃ p : R, 0 ≤ p ∧ J - δ ≤ D.action V a p

/-- The two explicit local slope existence inequalities for the actual decay. -/
structure LocalSlope : Prop where
  tangent : ∀ V W : R, 0 ≤ V → V < W →
    ∃ p : R, 0 < p ∧ V*p < W*slope (D.E p)
  small : ∀ W K b : R, 0 < W → 0 < K → 0 < b →
    ∃ r : R, 0 < r ∧ r ≤ b ∧ W*slope (D.E r) ≤ K

theorem action_gap {V W c : R} (hV : 0 ≤ V) (hVW : V < W)
    (hc : 2*D.E c = 1) (hlocal : D.LocalSlope) :
    ∃ m δ κ : R, 0 < m ∧ 0 < δ ∧ 0 < κ ∧
      ∀ a b J J' : R, 0 ≤ a → 2*a ≤ V → a ≤ b →
      D.Approachable V a J → D.Approachable V b J' →
      ∃ t u : R, m ≤ t ∧ m ≤ u ∧ κ ≤ pair (D.E t) (D.E u) ∧
        (J+J')/2+δ-c*(b-a) ≤ W*pair (D.E t) (D.E u)-a*t-b*u := by
  let nativeD : _root_.Wigner.Strip.Decay R :=
    { E := D.E
      at_zero := D.at_zero
      add := D.add
      pos := D.pos
      decreases := D.decreases }
  have nativeLocal : _root_.Wigner.Strip.Decay.LocalSlope nativeD :=
    ⟨hlocal.tangent, hlocal.small⟩
  exact _root_.Wigner.Strip.Decay.action_gap nativeD hV hVW hc nativeLocal

theorem local_slope_of_tangent (htan : ∀ t : R, 1-2*t ≤ D.E t) : D.LocalSlope := by
  let nativeD : _root_.Wigner.Strip.Decay R :=
    { E := D.E
      at_zero := D.at_zero
      add := D.add
      pos := D.pos
      decreases := D.decreases }
  have nativeLocal := _root_.Wigner.Strip.Decay.local_slope_of_tangent nativeD htan
  exact ⟨nativeLocal.tangent, nativeLocal.small⟩

end WignerPaperIPalomar.PlanarStrips.Strip.Decay
end

-- Original module: AngularGain
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real Set
open WignerPaperIPalomar.PlanarStrips.Strip

/-- The actual positive multiplicative exponential decay E(t)=exp(-2t) on the reals. -/
def decay : Decay ℝ where
  E t := exp (-2*t)
  at_zero := by simp
  add r s := by rw [mul_add, exp_add]
  pos _ := exp_pos _
  decreases := by intro r s hrs; exact exp_lt_exp.mpr (by linarith)

/-- The critical strip half-width log(2)/2. -/
def critical : ℝ := log 2 / 2

theorem critical_eq : 2 * decay.E critical = 1 := by
  exact _root_.Wigner.Fock.critical_eq

/-- The supremum of the single-index action V tanh(t)-2at over nonnegative t. -/
def cost (V a : ℝ) : ℝ := sSup ((fun t : ℝ => V * tanh t - 2*a*t) '' Ici 0)

theorem cost_approachable (V a : ℝ) : decay.Approachable V a (cost V a) := by
  exact _root_.Wigner.Fock.cost_approachable V a

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: PacketGaussian
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Complex MeasureTheory Real
open scoped ComplexConjugate

/-- The complex coordinate q+ip of the real phase plane. -/
def coordinate (q p : ℝ) : ℂ := (q : ℂ) + (p : ℂ) * I

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: PhysicalCross
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- The physical cross Wigner integral at scale h and phase point (q,p). -/
def wigner (h : ℝ) (f g : ℝ → ℂ) (q p : ℝ) : ℂ :=
  (2 * (π:ℂ) * h)⁻¹ *
    ∫ y : ℝ, oscillation h p y * f (q + y/2) * conj (g (q - y/2))

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: WignerParity
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate

/-- The pointwise modulated reflection of a wave about position q and momentum p. -/
def parityWave (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  conj (oscillation h p (2*(x-q))) * g (2*q-x)

theorem parityWave_norm (h q p : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    ‖parityWave h q p g x‖ = ‖g (2*q-x)‖ := by
  rw [parityWave, norm_mul, RCLike.norm_conj, oscillation_norm, one_mul]

theorem parityWave_memLp (h q p : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2) :
    MemLp (parityWave h q p g) 2 := by
  have h₁ := hg.comp_measurePreserving (Measure.measurePreserving_sub_left volume (2*q))
  have hc : Continuous (fun x => conj (oscillation h p (2*(x-q)))) := by
    unfold oscillation
    fun_prop
  exact h₁.mono (hc.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
    (Eventually.of_forall fun x => (parityWave_norm h q p g x).le)

/-- The L² equivalence class of the modulated reflection of a wave. -/
def parityLp (h q p : ℝ) (g : WaveSpace) : WaveSpace :=
  (parityWave_memLp h q p (Lp.memLp g)).toLp _

/-- The chosen L² representative of the actual modulated reflection agrees almost everywhere. -/
theorem parityLp_ae (h q p : ℝ) (g : WaveSpace) :
    ⇑(parityLp h q p g) =ᵐ[volume] parityWave h q p g :=
  (parityWave_memLp h q p (Lp.memLp g)).coeFn_toLp

/-- Reflection preserves almost-everywhere equality for Lebesgue measure. -/
theorem reflect_ae (q : ℝ) {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) :
    ∀ᵐ x : ℝ, f (2*q-x) = g (2*q-x) :=
  (Measure.measurePreserving_sub_left volume (2*q)).quasiMeasurePreserving.ae_eq_comp he

/-- The actual modulated reflection as a complex-linear isometry on L². -/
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

/-- The cross Wigner value of L² waves at a complex phase point. -/
def wignerLp (h : ℝ) (f g : WaveSpace) (z : ℂ) := wigner h f g z.re z.im

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: RidgeSlice
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

/-- The phase point obtained by rotating the complex coordinate q+ip by t. -/
def ray (t q p : ℝ) : ℂ := circleMap 0 1 t * coordinate q p

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: PlaneChart
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

/-- The orthogonal scalar projection of a phase point onto direction t. -/
def lineProjection (t : ℝ) (z : ℂ) : ℝ := z.re * cos t + z.im * sin t

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: RadonFilter
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

/-- The integral of the function along the rotated line with scalar coordinate q. -/
def radonSlice (a : ℂ → ℂ) (t q : ℝ) : ℂ := ∫ p, a (ray t q p)

/-- The Radon slice of the indicator function of the planar body. -/
def chordSlice (K : Set ℂ) := radonSlice (K.indicator fun _ => (1:ℂ))

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: InteriorFormula
section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace WignerPaperIPalomar.PlanarStrips.Strip.Interior

/-- The affine parametrization of the segment from a to b by v in [-1,1]. -/
def point (a b : ℂ) (v : ℝ) : ℂ := (a+b)/2 + ((b-a)/2) * v

/-- The semicircular square-root weight in the fixed-interval correction. -/
def weight (v : ℝ) : ℂ := Real.sqrt (1 - v^2)

/-- The fixed-interval weighted integral of the regularized divided difference. -/
def correction (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  ∫ v : ℝ in (-1)..1, weight v * dd g x (point a b v)

/-- The continued interior half-Hilbert-transform expression with its exact correction sign. -/
def halfHilbert (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  (x - (a+b)/2) * g x - ((b-a)/2)^2 / (Real.pi : ℂ) * correction g a b x

/-- The differentiated interior expression one minus the derivative of halfHilbert. -/
def interiorF (g : ℂ → ℂ) (a b x : ℂ) : ℂ := 1 - deriv (halfHilbert g a b) x

end WignerPaperIPalomar.PlanarStrips.Strip.Interior
end

-- Original module: WeakAssembly
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [-instance] Complex.instFiniteDimensionalReal
namespace WignerPaperIPalomar.PlanarStrips.Strip.Interior
open WignerPaperIPalomar.PlanarStrips.Fock MeasureTheory Filter Topology Real InnerProductSpace
open scoped SchwartzMap
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A : X → WaveSpace →L[ℂ] WaveSpace} {M : ℝ}
  (hM : ∀ t, ‖A t‖ ≤ M)
  (hi : ∀ f g : WaveSpace, Integrable (fun t => inner ℂ g (A t f)) μ)

omit [MeasurableSpace X] in
include hM in
theorem weak_bound (f g : WaveSpace) (t : X) :
    ‖inner ℂ g (A t f)‖ ≤ M * ‖g‖ * ‖f‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((A t).le_of_opNorm_le (hM t) f) (norm_nonneg _)

include hM in
theorem weak_integral_bound (f g : WaveSpace) :
    ‖∫ t, inner ℂ g (A t f) ∂μ‖ ≤ (μ.real Set.univ * M) * ‖g‖ * ‖f‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const _)
    (Eventually.of_forall (weak_bound hM f g))).trans ?_
  rw [integral_const, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The integrated sesquilinear matrix-coefficient form of a measurable operator family. -/
def weakForm : WaveSpace →ₗ⋆[ℂ] WaveSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ t, inner ℂ g (A t f) ∂μ)
    (by intro g k f; simp only [inner_add_left]; exact integral_add (hi f g) (hi f k))
    (by intro c g f; simp only [inner_smul_left, integral_const_mul, smul_eq_mul])
    (by intro g f k; simp only [map_add, inner_add_right]; exact integral_add (hi f g) (hi k g))
    (by intro c g f; simp only [map_smul, inner_smul_right, integral_const_mul,
        smul_eq_mul, RingHom.id_apply])

/-- The actual bounded operator representing the integrated matrix-coefficient form. -/
def weakIntegral : WaveSpace →L[ℂ] WaveSpace :=
  ContinuousLinearMap.adjoint (continuousLinearMapOfBilin
    ((weakForm hi).mkContinuous₂ (μ.real Set.univ * M)
      (fun g f => weak_integral_bound hM f g)))

/-- The scaled parity isometry interpreted as a bounded operator at a phase point. -/
def pointOperator (h : ℝ) (z : ℂ) : WaveSpace →L[ℂ] WaveSpace :=
  ((π : ℂ) * h)⁻¹ • (parityIsometry h z.re z.im).toContinuousLinearMap

variable {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K)
include hh in
theorem point_norm (z : ℂ) : ‖pointOperator h z‖ ≤ (π*h)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖((π : ℂ) * h)⁻¹ • parityIsometry h z.re z.im f‖ ≤ _
  rw [norm_smul, norm_inv,
    ← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity)]
  rw [LinearIsometry.norm_map]

include hh hk in
theorem point_integrable (f g : WaveSpace) :
    IntegrableOn (fun z => inner ℂ g (pointOperator h z f)) K volume := by
  exact _root_.Wigner.Strip.Interior.point_integrable hh hk f g

/-- The actual localization operator as the weak integral of point operators over the compact phase set. -/
def localization : WaveSpace →L[ℂ] WaveSpace :=
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  weakIntegral (point_norm hh) (point_integrable hh hk)

end WignerPaperIPalomar.PlanarStrips.Strip.Interior
end

-- Original module: ChordTrace
section
open WignerPaperIPalomar.PlanarStrips.Fock
namespace WignerPaperIPalomar.PlanarStrips.Strip.Chord

/-- The polar boundary point of the real radial trace of the complex profile. -/
def polarPoint (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  ((f θ).re : ℂ) * circleMap 0 1 θ

end WignerPaperIPalomar.PlanarStrips.Strip.Chord
end

-- Original module: ChordBody
section
open Set Metric
namespace WignerPaperIPalomar.PlanarStrips.Strip.Chord

/-- The filled radial body traced by all segments from zero to the polar boundary. -/
def radialBody (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ θ : ℝ, ∃ u ∈ Icc (0 : ℝ) 1, z = (u : ℂ) * polarPoint f θ}

end WignerPaperIPalomar.PlanarStrips.Strip.Chord
end

-- Original module: HermiteTailGap
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Filter Set

/-- The squared Hermite wave mass outside the interval of radius R. -/
def hermiteTail (h : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  ∫ x : ℝ in {x : ℝ | R < |x|}, ‖hermite h n x‖^2

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: HermiteAllModes
section
namespace WignerPaperIPalomar.PlanarStrips.Fock
open Real MeasureTheory Set

theorem hermite_tail {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
      (h ≤ 1 → c * h * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R) ∧
      (S^2/2 ≤ (n:ℝ)*h ∨ 1 ≤ h → c ≤ hermiteTail h n R) := by
  exact _root_.Wigner.Fock.hermite_tail hr hrs

end WignerPaperIPalomar.PlanarStrips.Fock
end

-- Original module: PositiveStrip
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CStarAlgebra.toNormedRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
namespace WignerPaperIPalomar.PlanarStrips.Strip.Chord
open Set MeasureTheory Real WignerPaperIPalomar.PlanarStrips.Fock WignerPaperIPalomar.PlanarStrips.Strip.Interior

set_option maxHeartbeats 2500000 in
theorem positive_strip {s : ℝ} (hs : log 2 / 2 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ d : ℝ → ℝ,
    (∀ h, 0 < h → 0 < d h) ∧
    (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
    ∀ f : ℂ → ℂ, (∀ z : ℂ, |z.im| < s → f (z + 2 * π) = f z) →
      DifferentiableOn ℂ f {z : ℂ | |z.im| < s} →
      (∀ t : ℝ, (f t).im = 0) →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε₀) →
      let r := fun t : ℝ => (f t).re
      (∀ t : ℝ, 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t) ∧
      range (polarPoint f) = frontier (radialBody f) ∧
      (∀ t : ℝ, let X := fun x => (polarPoint f x).re
                let Y := fun x => (polarPoint f x).im
                0 < (deriv X t)^2 + (deriv Y t)^2 ∧
                0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      StrictConvex ℝ (radialBody f) ∧ Convex ℝ (radialBody f) ∧ (0 : ℂ) ∈ interior (radialBody f) ∧
      ∃ hk : IsCompact (radialBody f), ∀ {h : ℝ} (hh : 0 < h),
        IsSelfAdjoint (localization hh hk) ∧
        spectrum ℂ (localization hh hk) = (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
        (spectrum ℝ (localization hh hk)).Nonempty ∧
        sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h := by
  exact _root_.Wigner.Strip.Chord.positive_strip hs

end WignerPaperIPalomar.PlanarStrips.Strip.Chord
end

-- Original module: RealEndpoint
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Filter Topology

/-- The chosen frequency-dependent positive-perturbation amplitude for endpoint examples. -/
def amplitude (k : ℕ) : ℝ := √((√(k:ℝ) * 2^k)⁻¹)

open Real MeasureTheory intervalIntegral
/-- The real high-frequency radial profile 1+a_k cos(kt). -/
def radius (k : ℕ) (t : ℝ) := 1 + amplitude k * cos (k*t)

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: PolarShape
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Real MeasureTheory Filter Set WignerPaperIPalomar.PlanarStrips.Fock

/-- The actual filled radial body specified using the argument and radial profile. -/
def shape (k : ℕ) := {z : ℂ | ‖z‖ ≤ radius k z.arg}

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: EndpointConvex
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Real Filter Topology
open scoped ComplexConjugate

/-- The unit complex direction exp(it). -/
def direction (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: EndpointStrip
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Real Filter Topology

/-- The complex analytic extension of the same high-frequency radial profile. -/
def radiusExt (k : ℕ) (z : ℂ) : ℂ := 1 + (amplitude k : ℂ) * Complex.cos (k*z)

/-- The polar-curve signed curvature from the first and second radial derivatives. -/
def polarCurvature (k : ℕ) (t : ℝ) : ℝ :=
  let r := radius k t
  let v := deriv (radius k) t
  (r^2 + 2*v^2 - r * deriv (deriv (radius k)) t) / ((r^2+v^2) * √(r^2+v^2))

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: EndpointCurve
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Real Filter Set Metric Topology

/-- The actual regular candidate polar boundary curve radius(k,t) times direction(t). -/
def boundaryCurve (k : ℕ) (t : ℝ) : ℂ := radius k t • direction t

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: PhysicalEndpoint
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] Complex.instFiniteDimensionalReal
namespace WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
open Real MeasureTheory Filter Set WignerPaperIPalomar.PlanarStrips.Fock
open scoped ComplexConjugate

theorem strip_endpoint :
    TendstoUniformlyOn radiusExt (fun _ => 1) atTop {z : ℂ | |z.im| ≤ log 2/2} ∧
    ∀ᶠ k : ℕ in atTop,
      Differentiable ℂ (radiusExt k) ∧ Function.Periodic (radiusExt k) (2*(π:ℂ)) ∧
      (∀ t : ℝ, radiusExt k t = (radius k t : ℂ)) ∧
      Convex ℝ (shape k) ∧ IsCompact (shape k) ∧ Metric.closedBall (0:ℂ) (7/8) ⊆ shape k ∧
      frontier (shape k) = Set.range (boundaryCurve k) ∧
      (∀ t : ℝ, let X := fun x => (boundaryCurve k x).re
                let Y := fun x => (boundaryCurve k x).im
                AnalyticAt ℝ X t ∧ AnalyticAt ℝ Y t ∧
                0 < (deriv X t)^2 + (deriv Y t)^2 ∧
                0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) ∧
      ∃ f : ℝ → ℂ, MemLp f 2 ∧
        0 < (∫ t, ‖f t‖^2) ∧
        (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  exact _root_.Wigner.Strip.Endpoint.strip_endpoint

theorem symmetric_examples {s ε : ℝ} (hs : s ≤ log 2 / 2) (he : 0 < ε) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ Even k ∧
      (∀ z : ℂ, |z.im| ≤ s → ‖radiusExt k z - 1‖ < ε) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      Convex ℝ (shape k) ∧ IsCompact (shape k) ∧
      ∃ f : ℝ → ℂ, MemLp f 2 ∧
        0 < (∫ t, ‖f t‖^2) ∧
        (∫ t, ‖f t‖^2) < ∫ z in shape k, (wigner (k:ℝ)⁻¹ f f z.re z.im).re := by
  exact _root_.Wigner.Strip.Endpoint.symmetric_examples hs he N

end WignerPaperIPalomar.PlanarStrips.Strip.Endpoint
end

-- Original module: ShearAffinePerimeter
section
open Real MeasureTheory Set
namespace WignerPaperIPalomar.PlanarStrips.Shear

/-- The real-coordinate disk sheared by the quadratic displacement εq². -/
def oval (ε : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ^ 2 + (z.2 - ε * z.1 ^ 2) ^ 2 ≤ 1}

end WignerPaperIPalomar.PlanarStrips.Shear
end

-- Original module: PlanarShearGeometry
section
open Real Set
namespace WignerPaperIPalomar.PlanarStrips.Shear

theorem not_affine_disk {ε : ℝ} (hne : ε ≠ 0) (F : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :
    oval ε ≠ F '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1} := by
  exact _root_.Wigner.Shear.not_affine_disk hne F

end WignerPaperIPalomar.PlanarStrips.Shear
end

-- Original module: StripShearRadius
section
namespace WignerPaperIPalomar.PlanarStrips.Strip.Shear
open Set Filter Metric Topology Real WignerPaperIPalomar.PlanarStrips.Strip.Chord
open scoped ComplexConjugate

/-- The complex-coordinate disk sheared by the quadratic imaginary displacement δq². -/
def shearMask (δ : ℝ) : Set ℂ :=
  {z | z.re ^ 2 + (z.im - δ * z.re ^ 2) ^ 2 ≤ 1}

end WignerPaperIPalomar.PlanarStrips.Strip.Shear
end

-- Original module: StripFourthHarmonic
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
namespace WignerPaperIPalomar.PlanarStrips.Strip.Fourth
open Set Metric Real WignerPaperIPalomar.PlanarStrips.Strip.Chord WignerPaperIPalomar.PlanarStrips.Strip.Interior

/-- The complex analytic fourth-harmonic radial perturbation of the unit disk. -/
def radius (δ : ℝ) (z : ℂ) : ℂ := 1 + δ * Complex.cos (4 * z)

theorem not_ellipse {δ : ℝ} (hδ : δ ≠ 0)
    (hf : range (polarPoint (radius δ)) = frontier (radialBody (radius δ)))
    (F : ℂ ≃ᵃ[ℝ] ℂ) :
    radialBody (radius δ) ≠ F '' closedBall (0 : ℂ) 1 := by
  exact _root_.Wigner.Strip.Fourth.not_ellipse hδ hf F

end WignerPaperIPalomar.PlanarStrips.Strip.Fourth
end

-- Original module: StripExampleWigner
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] Complex.instFiniteDimensionalReal
namespace WignerPaperIPalomar.PlanarStrips.Strip
open Set Real MeasureTheory WignerPaperIPalomar.PlanarStrips.Fock WignerPaperIPalomar.PlanarStrips.Strip.Interior
open scoped Pointwise

theorem strip_examples_wigner :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ → ℝ,
      (∀ h, 0 < h → 0 < d h) ∧
      (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
      ∀ δ : ℝ, |δ| < η → ∀ K : Set ℂ,
        (K = Shear.shearMask δ ∨ K = Chord.radialBody (Fourth.radius δ)) →
        (∀ h : ℝ, 0 < h → ∀ f : WaveSpace,
          (∫ z in K, wignerLp h f f z).re ≤ (1 - d h) * ‖f‖^2) ∧
        ∀ T : ℝ, 0 < T → ∀ f : WaveSpace,
          (∫ z in T • K, wignerLp 1 f f z).re ≤ (1 - d ((T^2)⁻¹)) * ‖f‖^2 := by
  exact _root_.Wigner.Strip.strip_examples_wigner

end WignerPaperIPalomar.PlanarStrips.Strip
end

-- Original module: PaperOneChordContinuation
section
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
namespace WignerPaperIPalomar.PlanarStrips.Strip.Chord
open Set Metric MeasureTheory WignerPaperIPalomar.PlanarStrips.Fock WignerPaperIPalomar.PlanarStrips.Strip.Interior

set_option maxHeartbeats 1000000 in
theorem chord_continuation {σ s : ℝ} (hσ : 0 < σ) (hs : σ < s) :
    ∃ (U Z : Set ℂ) (C e : ℝ), IsOpen U ∧ IsOpen Z ∧
      {t : ℂ | |t.im| ≤ σ} ⊆ U ∧ (∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ Z) ∧
      0 < C ∧ 0 < e ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      (∀ u : ℝ, (f u).im = 0) → Convex ℝ (radialBody f) →
      ∃ (A B : ℂ → ℂ) (G : ℂ → ℂ → ℂ), AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ B U ∧
        AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ Z) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ => interiorF (G p.1) (A p.1) (B p.1) p.2) (U ×ˢ Z) ∧
        (∀ t ∈ U, ∀ z ∈ Z, ‖G t z - 1‖ ≤ C * ε ∧
                          ‖interiorF (G t) (A t) (B t) z‖ ≤ C * ε) ∧
        ∀ t : ℝ, A t = ↑(A t).re ∧ B t = ↑(B t).re ∧
          ‖A t + 1‖ ≤ C * ε ∧ ‖B t - 1‖ ≤ C * ε ∧
          lineProjection t '' radialBody f = Icc (A t).re (B t).re ∧
          chordSlice (radialBody f) t =ᵐ[volume]
            (Ioc (A t).re (B t).re).indicator (fun u : ℝ =>
              2 * (↑(Real.sqrt ((u - (A t).re) * ((B t).re - u))) : ℂ) * G t u) := by
  exact _root_.Wigner.Strip.Chord.chord_continuation hσ hs

end WignerPaperIPalomar.PlanarStrips.Strip.Chord
end

-- Original module: PaperOneStripSpectrum
section
namespace WignerPaperIPalomar.PlanarStrips.Strip
open Set Filter Topology Real MeasureTheory WignerPaperIPalomar.PlanarStrips.Fock WignerPaperIPalomar.PlanarStrips.Strip.Interior
open WignerPaperIPalomar.PlanarStrips.Strip.Endpoint

theorem strip_spectral_examples {s ε : ℝ} (hs : s ≤ log 2 / 2) (he : 0 < ε) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ Even k ∧ Differentiable ℂ (radiusExt k) ∧
      Function.Periodic (radiusExt k) (2*(π:ℂ)) ∧
      (∀ t : ℝ, radiusExt k t = (radius k t : ℂ)) ∧
      (∀ z : ℂ, |z.im| ≤ s → ‖radiusExt k z - 1‖ < ε) ∧
      (∀ z : ℂ, -z ∈ shape k ↔ z ∈ shape k) ∧
      (∀ t : ℝ, 0 < radius k t ∧ 0 < polarCurvature k t) ∧
      Convex ℝ (shape k) ∧ ∃ (hc : IsCompact (shape k)) (hh : 0 < (k : ℝ)⁻¹),
        1 < sSup (spectrum ℝ (localization hh hc)) := by
  exact _root_.Wigner.Strip.strip_spectral_examples hs he N

theorem strip_examples_spectral_gap :
    ∃ η R c : ℝ, 0 < η ∧ 1 < R ∧ 0 < c ∧
      ∀ δ : ℝ, |δ| < η →
        (δ ≠ 0 → ∀ F : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          WignerPaperIPalomar.PlanarStrips.Shear.oval δ ≠ F '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1}) ∧
        (δ ≠ 0 → ∀ F : ℂ ≃ᵃ[ℝ] ℂ,
          Chord.radialBody (Fourth.radius δ) ≠ F '' Metric.closedBall (0 : ℂ) 1) ∧
        ∀ K : Set ℂ, (K = Shear.shearMask δ ∨ K = Chord.radialBody (Fourth.radius δ)) →
          ∃ hk : IsCompact K, ∀ {h : ℝ} (hh : 0 < h),
            IsSelfAdjoint (localization hh hk) ∧
            (spectrum ℝ (localization hh hk)).Nonempty ∧
            sSup (spectrum ℝ (localization hh hk)) ≤ 1 - c * min h 1 * exp (-R^2/h) := by
  exact _root_.Wigner.Strip.strip_examples_spectral_gap

end WignerPaperIPalomar.PlanarStrips.Strip
end

end
end
