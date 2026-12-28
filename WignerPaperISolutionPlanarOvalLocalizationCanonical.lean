module
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Units
public import Std

public import HermiteOrthonormal
public import HermiteRotation
public import CoherentRotation
public import CoherentFubini
public import CoherentAnalysis
public import RidgeAssembly
public import ArticleLocalization

@[expose] public section
noncomputable section

/-! Physical coherent-collar localization for analytic planar ovals. -/

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Complex L² wave space on the real line with Lebesgue measure. -/
abbrev WaveSpace := Lp ℂ 2 (volume : Measure ℝ)

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace WignerPaperIPalomar.OvalLocalization.Strip.Interior
variable {U V : Set ℂ} {X : ℂ → ℂ → ℂ}

/-- Straight segment parametrization between two complex points. -/
def seg (x y : ℂ) (s : ℝ) := x + (s:ℂ) * (y-x)

/-- Normalized parameter integral from 0 to 1 of deriv g at x+s(y−x). -/
def dd (g : ℂ → ℂ) (x y : ℂ) := ∫ s : ℝ in 0..1, deriv g (seg x y s)

end WignerPaperIPalomar.OvalLocalization.Strip.Interior
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Complex MeasureTheory Set Metric Real

/-- Taylor coefficient at zero, normalized by the derivative factorial. -/
def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- Gaussian entire generating packet for the Hermite coefficients. -/
def packet (h x : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (((-(x^2/(2*h)) : ℝ) : ℂ) + ((√(2/h)*x : ℝ) : ℂ) * u - u^2/2)

/-- Normalized Hermite wave defined from coefficients of the generating packet. -/
def hermite (h : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((√(n.factorial : ℝ) / √(√(π*h)) : ℝ) : ℂ) * coeff (packet h x) n

/-- Complex Wigner oscillatory phase exp(−ipy/h). -/
def oscillation (h p y : ℝ) : ℂ := Complex.exp (-((p*y/h : ℝ) : ℂ) * I)

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Complex MeasureTheory Real
open scoped ComplexConjugate

/-- Complex coordinate of position q and momentum p. -/
def coordinate (q p : ℝ) : ℂ := (q : ℂ) + (p : ℂ) * I

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory
open scoped ComplexConjugate

theorem hermite_memLp {h : ℝ} (hh : 0 < h) (n : ℕ) : MemLp (hermite h n) 2 := by
  exact _root_.Wigner.Fock.hermite_memLp hh n

/-- L² class of the normalized Hermite wave. -/
def hermiteLp {h : ℝ} (hh : 0 < h) (m : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (hermite_memLp hh m).toLp _

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Hermite coefficient series for rotation on the unit circle, before the half-angle phase. -/
def phaseWave {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) : WaveSpace :=
  ∑' i : ℕ, (conj z ^ i * inner ℂ (hermiteLp hh i) f) • hermiteLp hh i

/-- Oscillator phase at level n including the half-integer shift. -/
def oscillatorPhase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-((n:ℝ)+1/2)*t : ℝ):ℂ) * Complex.I)

/-- Rotated wave obtained from its Hermite coefficient series with the half-angle phase. -/
def rotated {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) : WaveSpace :=
  oscillatorPhase t 0 • phaseWave hh f (circleMap 0 1 t)

theorem rotated_inner {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) (n : ℕ) :
    inner ℂ (hermiteLp hh n) (rotated hh t f) =
      oscillatorPhase t n * inner ℂ (hermiteLp hh n) f := by
  exact _root_.Wigner.Fock.rotated_inner hh t f n

theorem rotated_norm {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) :
    ‖rotated hh t f‖ = ‖f‖ := by
  exact _root_.Wigner.Fock.rotated_norm hh t f

theorem hermite_ext {h : ℝ} (hh : 0 < h) {f g : WaveSpace}
    (H : ∀ n, inner ℂ (hermiteLp hh n) f = inner ℂ (hermiteLp hh n) g) : f = g := by
  exact _root_.Wigner.Fock.hermite_ext hh H

theorem rotated_zero {h : ℝ} (hh : 0 < h) (f : WaveSpace) : rotated hh 0 f = f := by
  apply hermite_ext hh
  intro n
  simp [rotated_inner, oscillatorPhase]

theorem rotated_add {h : ℝ} (hh : 0 < h) (s t : ℝ) (f : WaveSpace) :
    rotated hh (s+t) f = rotated hh s (rotated hh t f) := by
  apply hermite_ext hh
  intro n
  rw [rotated_inner, rotated_inner, rotated_inner, ← mul_assoc]
  unfold oscillatorPhase
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Complex linear isometric equivalence implementing physical oscillator rotation. -/
def oscillatorRotation {h : ℝ} (hh : 0 < h) (t : ℝ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun := rotated hh t
  invFun := rotated hh (-t)
  left_inv f := by rw [← rotated_add, neg_add_cancel, rotated_zero]
  right_inv f := by rw [← rotated_add, add_neg_cancel, rotated_zero]
  map_add' f g := by
    apply hermite_ext hh
    intro n
    simp only [rotated_inner, inner_add_right, mul_add]
  map_smul' a f := by
    apply hermite_ext hh
    intro n
    simp only [rotated_inner, inner_smul_right, RingHom.id_apply, mul_left_comm]
  norm_map' := rotated_norm hh t

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

/-- Complex point with the given rotated position and momentum coordinates. -/
def ray (t q p : ℝ) : ℂ := circleMap 0 1 t * coordinate q p

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap

/-- Real coordinate of the orthogonal projection onto the angle-t line. -/
def lineProjection (t : ℝ) (z : ℂ) : ℝ := z.re * cos t + z.im * sin t

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

/-- Line integral along the rotated phase-space ray. -/
def radonSlice (a : ℂ → ℂ) (t q : ℝ) : ℂ := ∫ p, a (ray t q p)

/-- Radon integral of the indicator of a planar mask along a rotated line. -/
def chordSlice (K : Set ℂ) := radonSlice (K.indicator fun _ => (1:ℂ))

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real Set Filter Topology WignerPaperIPalomar.OvalLocalization.Fock
variable {K : Set ℂ} {t x l u : ℝ}

/-- Infimum of the real projection of the planar mask. -/
def projectionLower (K : Set ℂ) (t : ℝ) := sInf (lineProjection t '' K)

/-- Supremum of the real projection of the planar mask. -/
def projectionUpper (K : Set ℂ) (t : ℝ) := sSup (lineProjection t '' K)

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real Set Filter Topology WignerPaperIPalomar.OvalLocalization.Fock
variable {r : ℝ} {f : ℝ → ℝ} {F : ℂ → ℂ}

/-- Local real-analytic frontier parametrizations with nonzero turning determinant. -/
def RealAnalyticFrontier (K : Set ℂ) : Prop :=
  ∀ z ∈ frontier K, ∃ (X Y : ℝ → ℝ) (r : ℝ),
    AnalyticAt ℝ X r ∧ AnalyticAt ℝ Y r ∧ coordinate (X r) (Y r) = z ∧
    (∀ᶠ u : ℝ in 𝓝 r, coordinate (X u) (Y u) ∈ frontier K) ∧
    deriv X r * deriv (deriv Y) r - deriv Y r * deriv (deriv X) r ≠ 0

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Set Topology
open scoped ComplexConjugate SchwartzMap
variable {b : ℝ → ℂ} (hb : Measurable b) {M : ℝ} (hM : ∀ q : ℝ, ‖b q‖ ≤ M)

include hb hM in
theorem multiplier_memLp (f : WaveSpace) : MemLp (fun q => b q * f q) 2 := by
  apply (Lp.memLp f).of_le_mul (c := M)
    (hb.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards with q
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)

/-- L² class of multiplication by the bounded measurable line symbol. -/
def multLp (f : WaveSpace) := (multiplier_memLp hb hM f).toLp _

theorem multLp_ae (f : WaveSpace) :
    ⇑(multLp hb hM f) =ᵐ[volume] fun q => b q * f q :=
  (multiplier_memLp hb hM f).coeFn_toLp

/-- Linear map given by multiplication by the bounded measurable line symbol. -/
def multLinear : WaveSpace →ₗ[ℂ] WaveSpace where
  toFun := multLp hb hM
  map_add' f g := by
    apply Lp.ext
    filter_upwards [multLp_ae hb hM (f+g), multLp_ae hb hM f, multLp_ae hb hM g,
      Lp.coeFn_add (multLp hb hM f) (multLp hb hM g), Lp.coeFn_add f g] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃,h₅,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [multLp_ae hb hM (c • g), multLp_ae hb hM g,
      Lp.coeFn_smul c (multLp hb hM g), Lp.coeFn_smul c g] with q h₁ h₂ h₃ h₄
    rw [h₁,RingHom.id_apply,h₃,Pi.smul_apply,h₂,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

theorem mult_bound (f : WaveSpace) : ‖multLinear hb hM f‖ ≤ M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multLp_ae hb hM f] with q hq
  change ‖multLp hb hM f q‖ ≤ _
  rw [hq,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)

/-- Bounded continuous linear multiplication operator on wave space. -/
def positionMultiplier : WaveSpace →L[ℂ] WaveSpace :=
  (multLinear hb hM).mkContinuous M (mult_bound hb hM)

/-- Position multiplication conjugated by the physical oscillator rotation. -/
def ridgeOperator {h : ℝ} (hh : 0 < h) (t : ℝ) : WaveSpace →L[ℂ] WaveSpace :=
  (oscillatorRotation hh t).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((positionMultiplier hb hM).comp
      (oscillatorRotation hh t).toContinuousLinearEquiv.toContinuousLinearMap)

variable {h : ℝ} (hh : 0 < h) (t : ℝ)
theorem ridgeOperator_norm : ‖ridgeOperator hb hM hh t‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM 0))
  intro f
  let R := oscillatorRotation hh t
  change ‖R.symm (positionMultiplier hb hM (R f))‖ ≤ M * ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact (mult_bound hb hM (R f)).trans (by rw [LinearIsometryEquiv.norm_map])

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Gaussian vacuum translated in position and modulated by the coherent-state phase. -/
def vacuumWave (h : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  conj (oscillation h z.im (x-z.re/2)) * hermite h 0 (x-z.re)

theorem vacuumWave_memLp {h : ℝ} (hh : 0 < h) (z : ℂ) :
    MemLp (vacuumWave h z) 2 := by
  exact _root_.Wigner.Fock.vacuumWave_memLp hh z

/-- The L² class of the translated and phase-modulated vacuum wave. -/
def coherentState {h : ℝ} (hh : 0 < h) (z : ℂ) : WaveSpace :=
  (vacuumWave_memLp hh z).toLp _

/-- Coherent-state coefficient of a wave at a phase-space point. -/
def coherentV {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) : ℂ :=
  inner ℂ (coherentState hh z) f

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Plane measure scaled by the inverse of 2πh. -/
def coherentMeasure (h : ℝ) : Measure ℂ := ENNReal.ofReal (2*π*h)⁻¹ • volume

theorem coherentV_memLp {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    MemLp (coherentV hh f) 2 (coherentMeasure h) := by
  exact _root_.Wigner.Fock.coherentV_memLp hh f

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

/-- Complex L² space with the normalized coherent-state plane measure. -/
abbrev CoherentSpace (h : ℝ) := Lp ℂ 2 (coherentMeasure h)

variable {h : ℝ} (hh : 0 < h)
theorem coherentV_parseval (f g : WaveSpace) :
    (∫ z, coherentV hh f z * conj (coherentV hh g z) ∂coherentMeasure h) = inner ℂ g f := by
  exact _root_.Wigner.Fock.coherentV_parseval hh f g

/-- The L² class of the coherent-state coefficient function. -/
def coherentLp (f : WaveSpace) : CoherentSpace h :=
  (coherentV_memLp hh f).toLp _

theorem coherentLp_ae (f : WaveSpace) :
    ⇑(coherentLp hh f) =ᵐ[coherentMeasure h] coherentV hh f :=
  (coherentV_memLp hh f).coeFn_toLp

theorem coherentLp_inner (f g : WaveSpace) :
    inner ℂ (coherentLp hh g) (coherentLp hh f) = inner ℂ g f := by
  rw [L2.inner_def, ← coherentV_parseval hh]
  apply integral_congr_ae
  filter_upwards [coherentLp_ae hh f, coherentLp_ae hh g] with z hf hg
  rw [RCLike.inner_apply, hf, hg]

/-- Coherent transform as a complex linear isometry, using its actual L² Parseval identity. -/
def coherentAnalysis : WaveSpace →ₗᵢ[ℂ] CoherentSpace h where
  toFun := coherentLp hh
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coherentLp_ae hh (f+g), Lp.coeFn_add (coherentLp hh f) (coherentLp hh g),
      coherentLp_ae hh f, coherentLp_ae hh g] with z ha hb hf hg
    rw [ha, hb, Pi.add_apply, hf, hg, coherentV, inner_add_right]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coherentLp_ae hh (c • f), Lp.coeFn_smul c (coherentLp hh f),
      coherentLp_ae hh f] with z ha hb hf
    rw [ha, RingHom.id_apply, hb, Pi.smul_apply, hf, coherentV, inner_smul_right]
    rfl
  norm_map' f := by
    have he := congrArg (fun w : ℂ => ‖w‖) (coherentLp_inner hh f f)
    simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate
section Multiplication
variable {h : ℝ} {a : ℂ → ℂ} (ha : Measurable a) {A : ℝ} (hA : ∀ z, ‖a z‖ ≤ A)

include ha hA in
theorem planeMul_memLp (f : CoherentSpace h) :
    MemLp (fun z => a z * f z) 2 (coherentMeasure h) := by
  apply (Lp.memLp f).of_le_mul (c := A)
    (ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _)

/-- L² class of multiplication by the bounded measurable plane symbol. -/
def planeMul (f : CoherentSpace h) : CoherentSpace h :=
  (planeMul_memLp ha hA f).toLp _

theorem planeMul_ae (f : CoherentSpace h) :
    ⇑(planeMul ha hA f) =ᵐ[coherentMeasure h] fun z => a z * f z :=
  (planeMul_memLp ha hA f).coeFn_toLp

/-- Complex linear map implementing plane multiplication on coherent-state functions. -/
def planeMulLinear : CoherentSpace h →ₗ[ℂ] CoherentSpace h where
  toFun := planeMul ha hA
  map_add' f g := by
    apply Lp.ext
    filter_upwards [planeMul_ae ha hA (f+g), planeMul_ae ha hA f, planeMul_ae ha hA g,
      Lp.coeFn_add (planeMul ha hA f) (planeMul ha hA g), Lp.coeFn_add f g]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [planeMul_ae ha hA (c • g), planeMul_ae ha hA g,
      Lp.coeFn_smul c (planeMul ha hA g), Lp.coeFn_smul c g] with z h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

theorem planeMul_bound (f : CoherentSpace h) :
    ‖planeMulLinear ha hA f‖ ≤ A * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [planeMul_ae ha hA f] with z hz
  change ‖planeMul ha hA f z‖ ≤ _
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA z) (norm_nonneg _)

/-- Bounded complex multiplication on the coherent-state L² space. -/
def coherentMultiplier : CoherentSpace h →L[ℂ] CoherentSpace h :=
  (planeMulLinear ha hA).mkContinuous A (planeMul_bound ha hA)

end Multiplication
variable {h : ℝ} (hh : 0 < h) {a : ℂ → ℂ} (ha : Measurable a) {A : ℝ}
  (hA : ∀ z, ‖a z‖ ≤ A)
/-- Compression of plane multiplication by the coherent analysis isometry. -/
def coherentToeplitz : WaveSpace →L[ℂ] WaveSpace :=
  let V := (coherentAnalysis hh).toContinuousLinearMap
  (ContinuousLinearMap.adjoint V).comp ((coherentMultiplier ha hA).comp V)

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace WignerPaperIPalomar.OvalLocalization.Strip.Interior

/-- Affine image of a real parameter v in the complex segment with endpoints a and b. -/
def point (a b : ℂ) (v : ℝ) : ℂ := (a+b)/2 + ((b-a)/2) * v

/-- Semicircular weight √(1−v²) in the fixed-interval integral. -/
def weight (v : ℝ) : ℂ := Real.sqrt (1 - v^2)

/-- Fixed-interval integral of the divided difference weighted by the semicircle factor. -/
def correction (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  ∫ v : ℝ in (-1)..1, weight v * dd g x (point a b v)

/-- Continued interior half-Hilbert expression including its divided-difference correction. -/
def halfHilbert (g : ℂ → ℂ) (a b x : ℂ) : ℂ :=
  (x - (a+b)/2) * g x - ((b-a)/2)^2 / (Real.pi : ℂ) * correction g a b x

/-- Continued interior filter symbol given by one minus the derivative of the half-Hilbert expression. -/
def interiorF (g : ℂ → ℂ) (a b x : ℂ) : ℂ := 1 - deriv (halfHilbert g a b) x

end WignerPaperIPalomar.OvalLocalization.Strip.Interior
end

section
namespace WignerPaperIPalomar.OvalLocalization.Strip.Interior
open WignerPaperIPalomar.OvalLocalization.Fock MeasureTheory Filter Topology Real InnerProductSpace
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

/-- Sesquilinear form integrating matrix coefficients of the operator family. -/
def weakForm : WaveSpace →ₗ⋆[ℂ] WaveSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ t, inner ℂ g (A t f) ∂μ)
    (by intro g k f; simp only [inner_add_left]; exact integral_add (hi f g) (hi f k))
    (by intro c g f; simp only [inner_smul_left, integral_const_mul, smul_eq_mul])
    (by intro g f k; simp only [map_add, inner_add_right]; exact integral_add (hi f g) (hi k g))
    (by intro c g f; simp only [map_smul, inner_smul_right, integral_const_mul,
        smul_eq_mul, RingHom.id_apply])

/-- Bounded operator representing the integrated matrix coefficients by the Riesz construction. -/
def weakIntegral : WaveSpace →L[ℂ] WaveSpace :=
  ContinuousLinearMap.adjoint (continuousLinearMapOfBilin
    ((weakForm hi).mkContinuous₂ (μ.real Set.univ * M)
      (fun g f => weak_integral_bound hM f g)))

end WignerPaperIPalomar.OvalLocalization.Strip.Interior
end

section
namespace WignerPaperIPalomar.OvalLocalization.Strip.Interior
open Set MeasureTheory Real Filter Topology WignerPaperIPalomar.OvalLocalization.Fock
open scoped SchwartzMap
variable {w : ℝ × ℝ → ℂ} (hw : Measurable w) {M : ℝ} (hM : ∀ p, ‖w p‖ ≤ M)
  {h : ℝ} (hh : 0 < h)

/-- Bounded ridge operator associated with one angle of the line-family symbol. -/
def directionOp (t : ℝ) : WaveSpace →L[ℂ] WaveSpace :=
  ridgeOperator (b := fun x => w (t,x))
    (hw.comp (measurable_const.prodMk measurable_id)) (fun x => hM (t,x)) hh t

theorem direction_norm (t : ℝ) : ‖directionOp hw hM hh t‖ ≤ M :=
  ridgeOperator_norm _ _ _ _

theorem direction_integrable (f g : WaveSpace) :
    Integrable (fun t => inner ℂ g (directionOp hw hM hh t f))
      (volume.restrict (Ioo (-π) π)) := by
  exact _root_.Wigner.Strip.Interior.direction_integrable hw hM hh f g

/-- Weak angular average of the bounded physical ridge operators with normalization 1/(2π). -/
def averageOp : WaveSpace →L[ℂ] WaveSpace :=
  (2 * (π : ℂ))⁻¹ • weakIntegral (direction_norm hw hM hh) (direction_integrable hw hM hh)

end WignerPaperIPalomar.OvalLocalization.Strip.Interior
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real MeasureTheory Set Filter WignerPaperIPalomar.OvalLocalization.Fock WignerPaperIPalomar.OvalLocalization.Strip.Interior
open scoped ComplexConjugate

/-- Normalized angular average of the real line-family symbol at a phase-space point. -/
def meanRidge (j : ℝ × ℝ → ℝ) (z : ℂ) : ℂ :=
  (2*(π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, (j (t,lineProjection t z) : ℂ)

variable {j : ℝ × ℝ → ℝ} (hj : Measurable j) {M : ℝ} (hb : ∀ p, |j p| ≤ M)
include hj in
theorem meanRidge_measurable : Measurable (meanRidge j) := by
  have hc : Continuous (fun p : ℂ × ℝ => (p.2,lineProjection p.2 p.1)) := by
    unfold lineProjection
    fun_prop
  have hm := Complex.continuous_ofReal.measurable.comp (hj.comp hc.measurable)
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioo (-π) π)) (f := fun z t => (j (t,lineProjection t z):ℂ)) hm.stronglyMeasurable).measurable

include hb in
theorem meanRidge_bound (z : ℂ) : ‖meanRidge j z‖ ≤ M := by
  unfold meanRidge
  rw [norm_mul,norm_inv, show (2*(π:ℂ))=↑(2*π:ℝ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  have h := norm_integral_le_of_norm_le
    (μ := volume.restrict (Ioo (-π) π)) (g := fun _ : ℝ => M)
    (f := fun t => (j (t,lineProjection t z) : ℂ)) (integrable_const _)
    (Eventually.of_forall fun t => by simpa [Complex.norm_real, Real.norm_eq_abs] using hb (t,lineProjection t z))
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
    Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]), smul_eq_mul,
    show π - -π = 2*π by ring, inv_mul_cancel_left₀ (by positivity)]

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Fock
open Real MeasureTheory Set Filter WignerPaperIPalomar.OvalLocalization.Strip.Interior

/-- Real continued interior symbol multiplied by the distance cutoff of the projected mask. -/
def ovalGamma (K : Set ℂ) (t a b : ℝ) (g : ℂ → ℂ) (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  χ (Metric.infDist x (lineProjection t '' K)) * (interiorF g a b x).re

/-- Line-family correction symbol assembled from the actual oval chord factors. -/
def ovalFamilyGamma (K : Set ℂ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) (χ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := ovalGamma K p.1 (l p.1) (u p.1) (G p.1) χ p.2

end WignerPaperIPalomar.OvalLocalization.Fock
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real MeasureTheory Set Filter WignerPaperIPalomar.OvalLocalization.Fock WignerPaperIPalomar.OvalLocalization.Strip.Interior
open scoped ComplexConjugate
variable {h : ℝ} (hh : 0 < h) {j : ℝ × ℝ → ℝ} {M : ℝ}
  (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)

/-- Weak angular average of the real oval correction symbol as a wave-space operator. -/
def ovalCorrection : WaveSpace →L[ℂ] WaveSpace :=
  averageOp (M := M) (Complex.continuous_ofReal.measurable.comp hj)
    (fun p => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb p) hh

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Set Filter Topology Metric

/-- Analytic normalized chord-factor chart with positive complex radii and agreement on real interior points. -/
structure NormalizedChordPatch (C : ℝ → ℝ → ℂ) where
  angle : ℝ
  position : ℝ
  position_mem : position ∈ Icc (-1:ℝ) 1
  angleRadius : ℝ
  positionRadius : ℝ
  angle_pos : 0 < angleRadius
  position_pos : 0 < positionRadius
  value : ℂ × ℂ → ℂ
  analytic : AnalyticOnNhd ℂ value
    (ball (angle:ℂ) angleRadius ×ˢ ball (position:ℂ) positionRadius)
  agrees : ∀ (t x : ℝ), x ∈ Ioo (-1:ℝ) 1 →
    ((t:ℂ),(x:ℂ)) ∈ ball (angle:ℂ) angleRadius ×ˢ ball (position:ℂ) positionRadius →
      value (t,x) = C t x

/-- Product of complex balls forming the domain of a normalized chord patch. -/
def NormalizedChordPatch.domain {C : ℝ → ℝ → ℂ} (i : NormalizedChordPatch C) : Set (ℂ × ℂ) :=
  ball (i.angle:ℂ) i.angleRadius ×ˢ ball (i.position:ℂ) i.positionRadius

/-- Chord-factor value chosen from a covering analytic chart, or zero outside all charts. -/
def gluedChordFactor (C : ℝ → ℝ → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  exact
  if h : ∃ i : NormalizedChordPatch C, p ∈ i.domain then
    h.choose.value p
  else 0

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real Set Filter Topology Metric WignerPaperIPalomar.OvalLocalization.Fock

/-- Physical line position corresponding to a normalized coordinate between −1 and 1. -/
def normalizedPhysicalLevel (l u : ℝ → ℝ) (t q : ℝ) :=
  l t + (q+1)*(u t-l t)/2

/-- Physical chord slice divided by its local endpoint square-root factor. -/
def normalizedPhysicalFactor (K : Set ℂ) (l u : ℝ → ℝ) (t q : ℝ) :=
  let x := normalizedPhysicalLevel l u t q
  chordSlice K t x / (2 * ((√((x-l t)*(u t-x)) : ℝ) : ℂ))

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Set Filter Topology Metric MeasureTheory WignerPaperIPalomar.OvalLocalization.Fock WignerPaperIPalomar.OvalLocalization.Strip.Interior

/-- Half the difference of the two projection endpoints. -/
def projectionHalfWidth (a b : ℝ) : ℝ := (b-a)/2

/-- Affine complex coordinate taking the projection interval to the interval from −1 to 1. -/
def normalizeProjection (a b : ℝ) (z : ℂ) : ℂ :=
  (z-((a+b)/2:ℝ)) / (projectionHalfWidth a b : ℂ)

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real Set Filter Topology Metric MeasureTheory WignerPaperIPalomar.OvalLocalization.Fock WignerPaperIPalomar.OvalLocalization.Strip.Interior

/-- Glued chord factor in the original physical projection coordinate. -/
def physicalChartFactor (C : ℝ → ℝ → ℂ) (l u : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  gluedChordFactor C ((t:ℂ),normalizeProjection (l t) (u t) z)

end WignerPaperIPalomar.OvalLocalization.Oval
end

section
namespace WignerPaperIPalomar.OvalLocalization.Oval
open Real MeasureTheory Set Filter Topology Metric WignerPaperIPalomar.OvalLocalization.Fock WignerPaperIPalomar.OvalLocalization.Strip.Interior
variable {K : Set ℂ}

/-- Joint norm, coherent-column, and global lower estimates for the actual oval correction and Toeplitz operators. -/
def CoherentCollarEstimate (K : Set ℂ) (ρ : ℝ) (j : ℝ × ℝ → ℝ) : Prop :=
  let S := {z | infDist z K ≤ ρ}
  ∃ (M : ℝ) (hj : Measurable j) (hb : ∀ p, |j p| ≤ M),
    ∃ c C h₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧
      ∀ h : ℝ, ∀ hh : 0 < h, h < h₀ →
      let E := ovalCorrection hh hj hb -
        coherentToeplitz hh (meanRidge_measurable hj) (meanRidge_bound hb)
      ‖E‖ ≤ C*h ∧
      (⨆ z : S, ‖E (coherentState hh z.val)‖) ≤ C * exp (-c / h) ∧
      ∀ f : WaveSpace,
        (∫ z, ((meanRidge j z).re - C*h * Sᶜ.indicator (fun _ => (1:ℝ)) z) *
          ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
          C * exp (-c/h) * ‖f‖^2 ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re

/-- The canonical chart and original native chart contain the same ten
fields; their analytic value and agreement conditions are unchanged. -/
private def nativePatch {C : ℝ → ℝ → ℂ} (i : NormalizedChordPatch C) :
    _root_.Wigner.Oval.NormalizedChordPatch C :=
  ⟨i.angle, i.position, i.position_mem, i.angleRadius, i.positionRadius,
    i.angle_pos, i.position_pos, i.value, i.analytic, i.agrees⟩

private def canonicalPatch {C : ℝ → ℝ → ℂ}
    (i : _root_.Wigner.Oval.NormalizedChordPatch C) : NormalizedChordPatch C :=
  ⟨i.angle, i.position, i.position_mem, i.angleRadius, i.positionRadius,
    i.angle_pos, i.position_pos, i.value, i.analytic, i.agrees⟩

/-- The value chosen by the canonical gluing is the original value on
every covering chart, by the native overlap/uniqueness theorem. Outside
all charts both definitions are zero. -/
private theorem gluedChordFactor_native (C : ℝ → ℝ → ℂ) :
    gluedChordFactor C = _root_.Wigner.Oval.gluedChordFactor C := by
  classical
  funext p
  by_cases hp : ∃ i : NormalizedChordPatch C, p ∈ i.domain
  · rw [gluedChordFactor, dite_eq_left hp]
    let i : _root_.Wigner.Oval.NormalizedChordPatch C := nativePatch hp.choose
    have hi : p ∈ i.domain := hp.choose_spec
    exact (_root_.Wigner.Oval.NormalizedChordPatch.glued_agrees i hi).symm
  · have hn : ¬ ∃ i : _root_.Wigner.Oval.NormalizedChordPatch C, p ∈ i.domain := by
      rintro ⟨i, hi⟩
      exact hp ⟨canonicalPatch i, hi⟩
    simp only [gluedChordFactor, _root_.Wigner.Oval.gluedChordFactor, dif_neg hp, dif_neg hn]

private theorem physicalChartFactor_native (C : ℝ → ℝ → ℂ)
    (l u : ℝ → ℝ) :
    physicalChartFactor C l u = _root_.Wigner.Oval.physicalChartFactor C l u := by
  funext t z
  exact congrFun (gluedChordFactor_native C)
    ((t : ℂ), normalizeProjection (l t) (u t) z)

theorem real_analytic_oval_localization
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (harc : RealAnalyticFrontier K) :
    let l := projectionLower K
    let u := projectionUpper K
    let G := physicalChartFactor (normalizedPhysicalFactor K l u) l u
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ χ : ℝ → ℝ, (∀ v, χ v ∈ Icc (0:ℝ) 1) →
        (∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1) → (∀ v, 3*ρ ≤ v → χ v = 0) → ContDiff ℝ 2 χ →
      let j := ovalFamilyGamma K l u G χ
      CoherentCollarEstimate K ρ j := by
  intro l u G
  have hG : G = _root_.Wigner.Oval.physicalChartFactor
      (normalizedPhysicalFactor K l u) l u :=
    physicalChartFactor_native (normalizedPhysicalFactor K l u) l u
  rw [hG]
  exact _root_.Wigner.Oval.real_analytic_oval_localization hk hconv hint harc

theorem real_analytic_oval_localization_smooth
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (harc : RealAnalyticFrontier K) :
    let l := projectionLower K
    let u := projectionUpper K
    let G := physicalChartFactor (normalizedPhysicalFactor K l u) l u
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      CoherentCollarEstimate K ρ (ovalFamilyGamma K l u G
        (fun v => Real.smoothTransition ((3*ρ-v)/ρ))) := by
  intro l u G
  have hG : G = _root_.Wigner.Oval.physicalChartFactor
      (normalizedPhysicalFactor K l u) l u :=
    physicalChartFactor_native (normalizedPhysicalFactor K l u) l u
  rw [hG]
  exact _root_.Wigner.Oval.real_analytic_oval_localization_smooth hk hconv hint harc

end WignerPaperIPalomar.OvalLocalization.Oval
end

end
end
