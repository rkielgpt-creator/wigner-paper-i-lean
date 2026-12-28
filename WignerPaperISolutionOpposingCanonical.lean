module
public import Mathlib
public import IntersectionSpectrum
public import OpposingOperators
public import OpposingTemporalLocalPerturbation
public import OpposingTemporalLocalAmplitude
public import OpposingTemporalLocalLemma
public import OpposingQuadraticCutoff
public import InverseWeightedWeylDot
public import InverseShearGeometryDot
public import InverseTwoStepCutDot
public import PaperOneQuadraticSets
public import PaperOneOpposingTheorem

/-! Paper I: Opposing. The original mathematical definitions and selected theorem heads are stated independently of the proof development.
The independently stated canonical definitions and complete theorem statements are identical to the Challenge. Each selected theorem is proved by genuine transport of its original published native theorem, with no additional assumption. -/

@[expose] public section
noncomputable section

namespace WignerPaperIPalomar.Opposing
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
/-- The actual multidimensional cross-Wigner integral with angular frequencies;
the product Lebesgue measure is the canonical coordinate-space measure. -/
def wignerN {n : ℕ} (f g : (Fin n → ℝ) → ℂ) (q p : Fin n → ℝ) : ℂ :=
    (1/(2*(Real.pi:ℂ)))^n * ∫ u : Fin n → ℝ,
      Complex.exp (∑ i, -(I*(u i)*(p i))) *
      f (fun i => q i+u i/2) * conj (g (fun i => q i-u i/2))
      ∂Measure.pi (fun _ : Fin n => (volume:Measure ℝ))

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The physical Hilbert space of complex square-integrable waves on ℝᵈ. -/
abbrev PhysicalH (d:ℕ) := Lp ℂ 2 (volume:Measure (Fin d→ℝ))

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open Complex MeasureTheory ProbabilityTheory Set Finset
open scoped ComplexConjugate BigOperators
/-- Product Lebesgue measure in all position-momentum planes. -/
def phaseVolume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))

/-- The weighted sum of the squared phase-coordinate radii. -/
def quadraticWindow {d : ℕ} (rates : Fin d → ℝ) (x : Fin d → ℝ×ℝ) := ∑ i, rates i*((x i).1^2+(x i).2^2)

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open MeasureTheory Complex Filter
open scoped ComplexConjugate BigOperators
/-- The d position-momentum planes. -/
abbrev PhaseX (d:ℕ) := Fin d→ℝ×ℝ

/-- The position coordinates of a phase-space point. -/
def qCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).1

/-- The momentum coordinates of a phase-space point. -/
def pCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).2

/-- The physical cross-Wigner integral in phase coordinates. -/
def wignerPhase {d:ℕ} (F G:PhysicalH d) (x:PhaseX d) := wignerN F G (qCoord x) (pCoord x)

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
/-- The closed weighted quadratic sublevel in phase coordinates. -/
def phaseCut {d:ℕ} (rates:Fin d→ℝ) (R:ℝ) : Set (Fin d→ℝ×ℝ) := {x|quadraticWindow rates x≤R}

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open MeasureTheory Complex Filter Set
open scoped ComplexInnerProductSpace Topology
/-- An operator represents the cut Wigner pairing whenever the full cross-Wigner function is integrable. -/
def representsCut {d:ℕ} (E:Set (PhaseX d)) (A:PhysicalH d→L[ℂ]PhysicalH d) : Prop :=
  ∀F G,Integrable (wignerPhase F G) (phaseVolume d)→(∫x in E,wignerPhase F G x ∂phaseVolume d)=⟪G,A F⟫

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open MeasureTheory Complex Real Filter Set Finset
open scoped BigOperators
/-- The positive quadratic sum of position squares and weighted momentum squares. -/
def shearS {d:ℕ} (b:ℝ) (x:PhaseX d) : ℝ := ∑i,((x i).1^2+b*(x i).2^2)

/-- The position-momentum cross term summed over coordinates. -/
def shearT {d:ℕ} (x:PhaseX d) : ℝ := ∑i,(x i).1*(x i).2

/-- The intersection of the two opposing signed quadratic sublevels. -/
def shearCut {d:ℕ} (b e R:ℝ) : Set (PhaseX d) :=
  {x|shearS b x+e*shearT x≤R ∧ shearS b x-e*shearT x≤R}

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open MeasureTheory Set Matrix Finset
open scoped Matrix
/-- The position shear q↦q+h p leaving momentum unchanged. -/
def tiltPhase {d:ℕ} (h:ℝ) (x:PhaseX d) : PhaseX d := fun i=>((x i).1+h*(x i).2,(x i).2)

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing.OpposingByParts
open MeasureTheory Real Set
open scoped Interval ComplexConjugate
variable {a b : ℝ} {z : ℂ} {E E' r r' r'' A A' A'' : ℝ → ℂ}
/-- The product-rule derivative of the two displayed scalar factors. -/
def first (r r' A A' : ℝ → ℂ) (x : ℝ) : ℂ := r' x * A x + r x * A' x

end WignerPaperIPalomar.Opposing.OpposingByParts

namespace WignerPaperIPalomar.Opposing.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
/-- The square root of the integral of the squared absolute value. -/
def ltwo (h : V → ℂ) : ℝ := √(∫ x, ‖h x‖ ^ 2)

/-- The complex phase factor exp(iu). -/
def wave (u : ℝ) : ℂ := Complex.exp ((u:ℂ) * Complex.I)

/-- The Fourier multiplier written as integration against the translated Fourier cutoff. -/
def multiplier (Q : 𝓢(V,ℂ)) (t : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ w, (𝓕 Q) w * f (x + t • w)

end WignerPaperIPalomar.Opposing.OpposingCutoff

namespace WignerPaperIPalomar.Opposing.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]
/-- The directional derivative normalized by the Fourier factor 2πi. -/
def moment (v : V) (Q : 𝓢(V, ℂ)) : 𝓢(V,ℂ) :=
  (2 * (π:ℂ) * Complex.I)⁻¹ • ∂_{v} Q

/-- The homogeneous quadratic form with coefficients a in the orthonormal basis b. -/
def quad (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ) (w : V) : ℝ :=
  ∑ i, a i * ⟪w,b i.1⟫ * ⟪w,b i.2⟫

/-- The cutoff is locally the constant c at every gradient image of the amplitude support. -/
def flatOn (G : V → V) (Q H : 𝓢(V,ℂ)) (c : ℂ) : Prop :=
  ∀ x ∈ tsupport (H : V → ℂ), (Q : V → ℂ) =ᶠ[𝓝 (G x)] (fun _ => c)

end WignerPaperIPalomar.Opposing.OpposingCutoff

namespace WignerPaperIPalomar.Opposing.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]
variable {G : V → V} {Q H : 𝓢(V,ℂ)} {c : ℂ}
variable (b : OrthonormalBasis ι ℝ V)
/-- The recursively summed L² costs of directional derivatives in the specified basis. -/
def jet : ℕ → 𝓢(V,ℂ) → ℝ :=
  Nat.rec (motive := fun _ => 𝓢(V,ℂ) → ℝ) (fun H => ltwo H)
    (fun _ f H => f H + ∑ i, f (∂_{b i} H))

/-- The recursively summed Fourier L¹ costs of normalized first and weighted second directional derivatives. -/
def cost (B : ℝ) : ℕ → 𝓢(V,ℂ) → ℝ :=
  Nat.rec (motive := fun _ => 𝓢(V,ℂ) → ℝ) (fun Q => 2 * ∫ w, ‖(𝓕 Q) w‖)
    (fun _ f Q => (∑ i, f (moment (b i) Q)) +
      ∑ i : ι × ι, B * f (moment (b i.1) (moment (b i.2) Q)))

end WignerPaperIPalomar.Opposing.OpposingCutoff

namespace WignerPaperIPalomar.Opposing.OpposingTemporal
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff
open scoped Interval ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace
/-- The physical complex L² space on the input energy interval. -/
abbrev energy (a b : ℝ) : Type := Lp ℂ 2 (volume : Measure (Icc a b))

/-- The integral-kernel action on an input L² vector over that interval. -/
def applyKernel {a b : ℝ} (K : ℝ → ℝ → ℂ) (u : energy a b) (x : ℝ) :=
  ∫ w : Icc a b, K x w * u w

end WignerPaperIPalomar.Opposing.OpposingTemporal

namespace WignerPaperIPalomar.Opposing.OpposingTemporal
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff
open scoped Interval ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace
/-- The original time integral kernel with amplitude H, phase Θ and scaling factor Lρ. -/
def original (z₀ z₁ L ρ : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ)
    (H : ℝ → ℝ → ℝ → ℂ) (t w : ℝ) : ℂ :=
  (↑(L*ρ):ℂ) * ∫ z in z₀..z₁, H z w t * wave (L * Θ z w t)

end WignerPaperIPalomar.Opposing.OpposingTemporal

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
/-- The real time-output coordinate plane. -/
abbrev Plane := ℝ × ℝ

/-- A complex-valued function on that plane. -/
abbrev Scalar := Plane → ℂ

/-- The two coordinate unit vectors, selected by a Boolean index. -/
def axis (i : Bool) : Plane := if i then (1,0) else (0,1)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff
/-- The product of the closed time and output-energy intervals. -/
def box (c d z₀ z₁ : ℝ) : Set Plane := Icc z₀ z₁ ×ˢ Icc c d

/-- The amplitude as a function of input energy and the time-output pair. -/
def entry (H : ℝ → ℝ → ℝ → ℂ) (w : ℝ) (z : Plane) := H z.1 w z.2

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set Filter
/-- A family of complex plane amplitudes indexed by input energy. -/
abbrev Family := ℝ → Scalar

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff
open scoped Interval
/-- A family of real plane functions indexed by input energy. -/
abbrev RealFamily := ℝ → Plane → ℝ

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff WignerPaperIPalomar.Opposing.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace
/-- The literal temporal phase z−α(z)t−γ(z)ρ²w+φ(t,w). -/
def temporalPhase (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ z w t : ℝ) :=
  z - α z*t - γ z*ρ^2*w + φ t w

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff
/-- Infinite joint smoothness of a real function of two variables. -/
abbrev smooth (f : ℝ → ℝ → ℝ) := ContDiff ℝ ∞ (Function.uncurry f)

/-- Infinite joint smoothness of the amplitude family in input and plane variables. -/
abbrev SmoothFamily (F : Family) := ContDiff ℝ ∞ (Function.uncurry F)

/-- The directional Fréchet derivative along the chosen plane coordinate, at fixed input. -/
def spatial (i : Bool) (F : Family) : Family :=
  fun w z => fderiv ℝ (Function.uncurry F) (w,z) (0,axis i)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff
variable {F : Family} {y : ℝ → Plane} {Y C p w : ℝ} {z : Plane}
/-- The zeroth, first and second full derivative bounds at an input-plane point. -/
def differential_bounds (C p : ℝ) (F : Family) (w : ℝ) (z : Plane) :=
  ‖F w z‖ ≤ C ∧ ‖fderiv ℝ (Function.uncurry F) (w,z)‖ ≤ C*p ∧
    ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (w,z)‖ ≤ C*p^2

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff
/-- Recursive ordinary derivative bounds including all selected spatial derivatives. -/
def Ordinary (S : Set Plane) (p w : ℝ) : ℕ → ℝ → Family → Prop :=
  Nat.rec (motive:=fun _ => ℝ → Family → Prop)
    (fun C F => ∀ z ∈ S, differential_bounds C p F w z)
    (fun _ rec C F => rec C F ∧ ∀ i, rec (C*p) (spatial i F))

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval
/-- Support in the open input and output intervals and closed time interval. -/
def interior (a b c d z₀ z₁ : ℝ) (F : Family) :=
  tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ (Icc z₀ z₁ ×ˢ Ioo c d)

/-- The original packet inequalities, support and ordinary derivative conditions. -/
structure Packet (a b c d z₀ z₁ C L p ρ : ℝ) (H : ℝ → ℝ → ℝ → ℂ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  amp : 0 ≤ C
  scale : 1 ≤ p
  large : p^3 ≤ L
  energyPos : 0 < ρ
  energyLe : ρ ≤ 1
  smooth : SmoothFamily (entry H)
  support : interior a b c d z₀ z₁ (entry H)
  derivatives : ∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) p w 8 C (entry H)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff WignerPaperIPalomar.Opposing.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N D C B G T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}
/-- Both L² energy-operator bounds, with their two distinct scale factors. -/
def estimates (a b z₀ z₁ L p ρ K J : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ) :=
  ∀ f : energy a b,
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ K * (√L*ρ) * ‖f‖ ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ J * √p * ‖f‖

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval
/-- The real phase as a function of input energy and the time-output pair. -/
def view (Θ : ℝ → ℝ → ℝ → ℝ) : RealFamily := fun w z => Θ z.1 w z.2

/-- The phase derivative along the selected plane coordinate. -/
def coord (i : Bool) (P : RealFamily) : RealFamily :=
  fun w z => fderiv ℝ (Function.uncurry P) (w,z) (0,axis i)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary
open MeasureTheory Real Set
open WignerPaperIPalomar.Opposing.OpposingCutoff WignerPaperIPalomar.Opposing.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace
/-- The four specified second-derivative closeness inequalities on the original rectangle. -/
def nearAffine (a b c d z₀ z₁ : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ) :=
  ∀ w ∈ Icc a b, ∀ p ∈ box c d z₀ z₁,
    |coord true (coord true (view Θ)) w p| ≤ 1/16 ∧
    |coord true (coord false (view Θ)) w p+1/4| ≤ 1/16 ∧
    |coord false (coord true (view Θ)) w p+1/4| ≤ 1/16 ∧
    |coord false (coord false (view Θ)) w p| ≤ 1/16

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {ι κ E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
/-- Smoothness and uniform jet bounds are only tested at points of S. -/
structure Control (S : Set E) (f : ι → E → F) : Prop where
  smooth : ∀ i, ∀ x ∈ S, ContDiffAt ℝ ∞ (f i) x
  bounds : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ S, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
/-- The open interval enlarged by a margin r at both ends. -/
def collar (a b r : ℝ) := Ioo (a-r) (b+r)

/-- The enlarged output-input rectangle for the scalar phase field. -/
def fieldBox (a b c d r : ℝ) := collar c d r ×ˢ collar a b r

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {ι : Type} {a b c d r : ℝ}
/-- Uniform Fréchet derivative norms through order two on S. -/
def JetTwo (S : Set Plane) (f : Plane → ℝ) (ε : ℝ) :=
  ∀ n ≤ (2:ℕ), ∀ x ∈ S, ‖iteratedFDeriv ℝ n f x‖ ≤ ε

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
/-- The rectangle has margin r, lower slope μ and fixed bound A. -/
structure Setup (a b c d z₀ z₁ r μ A : ℝ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  margin : 0 < r
  lower : 0 < μ
  one : 1 ≤ A

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}
/-- Fixed data for the two time coefficients, independent of any phase or
curvature threshold. Only three low-order bounds need the displayed A. -/
structure TimeData (q : Setup a b c d z₀ z₁ r μ A) (ρ : ι → ℝ)
    (α γ : ι → ℝ → ℝ) : Prop where
  alpha : Control (collar z₀ z₁ r) α
  gamma : Control (collar z₀ z₁ r) γ
  pos : ∀ i, 0 < ρ i
  le : ∀ i, ρ i ≤ 1
  slopeA : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (α i) z
  slopeC : ∀ i, ∀ z ∈ collar z₀ z₁ r, μ ≤ deriv (γ i) z
  valueA : ∀ i, ∀ z ∈ collar z₀ z₁ r, |α i z| ≤ A
  boundC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (γ i) z| ≤ A
  curveC : ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (γ i)) z| ≤ A

/-- The common local upper bound on curvature of the temporal curve plus squared energy scale. -/
def Curve (z₀ z₁ r : ℝ) (ρ : ι → ℝ) (α : ι → ℝ → ℝ) (η : ℝ) :=
  ∀ i, ∀ z ∈ collar z₀ z₁ r, |deriv (deriv (α i)) z| + ρ i^2 ≤ η

/-- Joint local smoothness, uniform derivative control and the required small second-order jet. -/
def SmallField (a b c d r : ℝ) (φ : ι → ℝ → ℝ → ℝ) (ε : ℝ) :=
  Control (fieldBox a b c d r) (fun i => Function.uncurry (φ i)) ∧
    ∀ i, JetTwo (fieldBox a b c d r) (Function.uncurry (φ i)) ε

/-- The phase field divided by the squared energy scale. -/
def normalize (ρ : ι → ℝ) (φ : ι → ℝ → ℝ → ℝ) (i : ι) (t w : ℝ) :=
  φ i t w / ρ i^2

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {a b c d z₀ z₁ r : ℝ} {ι : Type}
/-- The product of enlarged input, time and output intervals. -/
def region (a b c d z₀ z₁ r : ℝ) :=
  collar a b r ×ˢ (collar z₀ z₁ r ×ˢ collar c d r)

/-- The original closed input-time-output rectangle. -/
def regionBox (a b c d z₀ z₁ : ℝ) := Icc a b ×ˢ box c d z₀ z₁

/-- A real phase of time, input and output energy. -/
abbrev Phase := ℝ → ℝ → ℝ → ℝ

/-- The uncurry of the phase in input-plane coordinates. -/
def phaseFunction (Θ : Phase) := Function.uncurry (view Θ)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
/-- The packet inequalities follow from ordinary local Fréchet bounds
through order ten. Smoothness of the amplitude is tested only on its
closed support. -/
def AmpBounds (S : Set (ℝ × Plane)) (C p : ℝ) (n : ℕ) (F : Family) :=
  ∀ k ≤ n, ∀ x ∈ S, ‖iteratedFDeriv ℝ k (Function.uncurry F) x‖ ≤ C*p^k

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {S : Set (ℝ × Plane)} {F : Family} {C p w : ℝ} {n : ℕ}
/-- The original localized smooth amplitude with support and derivative bounds through order ten. -/
structure Amplitude (a b c d z₀ z₁ C p : ℝ) (H : ℝ → ℝ → ℝ → ℂ) : Prop where
  nonneg : 0 ≤ C
  support : Stationary.interior a b c d z₀ z₁ (entry H)
  smooth : ∀ x ∈ tsupport (Function.uncurry (entry H)),
    ContDiffAt ℝ ∞ (Function.uncurry (entry H)) x
  derivatives : AmpBounds (regionBox a b c d z₀ z₁) C p 10 (entry H)

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.Tube
open Real Complex
/-- The coefficient 1+e²/4 of the opposing shear quadratic. -/
def shearB (e : ℝ) : ℝ := 1 + e^2/4

/-- The positive caustic center 2√(1+bτ²). -/
def center (b τ : ℝ) : ℝ := 2 * Real.sqrt (1 + b*τ^2)

/-- The complex damped frequency σ+iτ. -/
def frequency (σ τ : ℝ) : ℂ := (σ:ℂ) + (τ:ℂ)*Complex.I

/-- The complex determinant factor (1+s)(1+bs)+t²/4. -/
def delta (b : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (1+s)*(1+(b:ℂ)*s)+(t:ℂ)^2/4

/-- The complex opposing-frequency denominator e²s²+t². -/
def denominator (e : ℝ) (s : ℂ) (t : ℝ) : ℂ := (e:ℂ)^2*s^2+(t:ℂ)^2

/-- The actual complex inverse-cutoff tube weight, including the determinant power and frequency denominator. -/
def tubeWeight (e σ τ t R : ℝ) (j : ℕ) : ℂ :=
  (e:ℂ)*Complex.exp (frequency σ τ*(R:ℂ)) *
    (delta (shearB e) (frequency σ τ) t)^((j:ℂ)/2) /
      ((Real.pi:ℂ)*denominator e (frequency σ τ) t)

end WignerPaperIPalomar.Opposing.Tube

namespace WignerPaperIPalomar.Opposing.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]
/-- The exact quadratic expansion with gradient divided by 2π and homogeneous quadratic remainder. -/
def quadraticPhase (Φ : V → ℝ) (G : V → V) (A : V → ℝ) : Prop :=
  ∀ (x w : V) (t : ℝ), Φ (x+t • w) = Φ x + t * (2*π*⟪w,G x⟫) + t^2 * A w

/-- The Schwartz amplitude multiplied by the complex phase at scale L. -/
def packet (Φ : V → ℝ) (L : ℝ) (H : 𝓢(V,ℂ)) (x : V) : ℂ := wave (L*Φ x) * H x

end WignerPaperIPalomar.Opposing.OpposingCutoff

namespace WignerPaperIPalomar.Opposing.InverseCutoff
open MeasureTheory Complex Filter Set Finset
open scoped ComplexInnerProductSpace ComplexConjugate Topology
/-- The bounded complex-linear operators on the physical Hilbert space. -/
abbrev Operator (d : ℕ) := PhysicalH d →L[ℂ] PhysicalH d

/-- The genuine Wigner pairing integrated against a complex symbol m. -/
def weightedForm {d : ℕ} (m : PhaseX d → ℂ) (F G : PhysicalH d) : ℂ :=
  ∫ z, m z * wignerPhase F G z ∂phaseVolume d

/-- The absolute integral of the symbol scaled by π⁻ᵈ. -/
def symbolCost {d : ℕ} (m : PhaseX d → ℂ) : ℝ :=
  Real.pi⁻¹^d * ∫ z, ‖m z‖ ∂phaseVolume d

/-- Auxiliary comparison: the actual Wigner form is bounded by the symbol cost and both Hilbert norms. -/
theorem weightedForm_bound {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F G : PhysicalH d) : ‖weightedForm m F G‖ ≤ symbolCost m * ‖F‖ * ‖G‖ := by
  exact _root_.Flandrin.InverseCutoff.weightedForm_bound hm F G

/-- Auxiliary comparison: additivity in the ket slot of the actual weighted Wigner form. -/
theorem weightedForm_addL {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F J G : PhysicalH d) :
    weightedForm m (F+J) G = weightedForm m F G + weightedForm m J G := by
  exact _root_.Flandrin.InverseCutoff.weightedForm_addL hm F J G

/-- Auxiliary comparison: additivity in the bra slot of the actual weighted Wigner form. -/
theorem weightedForm_addR {d : ℕ} {m : PhaseX d → ℂ} (hm : Integrable m (phaseVolume d))
    (F G J : PhysicalH d) :
    weightedForm m F (G+J) = weightedForm m F G + weightedForm m F J := by
  exact _root_.Flandrin.InverseCutoff.weightedForm_addR hm F G J

/-- Auxiliary comparison: the ket slot is complex-linear. -/
theorem weightedForm_smulL {d : ℕ} (m : PhaseX d → ℂ) (c : ℂ) (F G : PhysicalH d) :
    weightedForm m (c • F) G = c * weightedForm m F G := by
  exact _root_.Flandrin.InverseCutoff.weightedForm_smulL m c F G

/-- Auxiliary comparison: the bra slot is complex-antilinear. -/
theorem weightedForm_smulR {d : ℕ} (m : PhaseX d → ℂ) (c : ℂ) (F G : PhysicalH d) :
    weightedForm m F (c • G) = conj c * weightedForm m F G := by
  exact _root_.Flandrin.InverseCutoff.weightedForm_smulR m c F G

/-- Riesz convention: the conjugate of the physical Wigner form is
antilinear in the ket and linear in the bra; this retains complex
symbols instead of silently replacing them by their real parts. -/
def weightedBilin {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d)) :
    PhysicalH d →L⋆[ℂ] PhysicalH d →L[ℂ] ℂ :=
  let B : PhysicalH d →ₗ⋆[ℂ] PhysicalH d →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => conj (weightedForm m f g))
      (fun f j g => by rw [weightedForm_addL hm]; simp only [map_add])
      (fun c f g => by rw [weightedForm_smulL]; simp only [map_mul]; rfl)
      (fun f g j => by rw [weightedForm_addR hm]; simp only [map_add])
      (fun c f g => by rw [weightedForm_smulR]; simp only [map_mul, Complex.conj_conj]; rfl)
  B.mkContinuous₂ (symbolCost m) (fun f g => by
    change ‖conj (weightedForm m f g)‖ ≤ symbolCost m * ‖f‖ * ‖g‖
    rw [Complex.norm_conj]
    exact weightedForm_bound hm f g)

/-- The Riesz operator of the actual bounded sesquilinear Wigner form. -/
def weightedWeyl {d : ℕ} (m : PhaseX d → ℂ) (hm : Integrable m (phaseVolume d)) : Operator d :=
  InnerProductSpace.continuousLinearMapOfBilin (weightedBilin m hm)

end WignerPaperIPalomar.Opposing.InverseCutoff

namespace WignerPaperIPalomar.Opposing.InverseCutoff
open MeasureTheory Set Filter Complex Real Finset
open scoped Topology ComplexInnerProductSpace BigOperators
/-- The opposing shear quadratic coefficient 1+ε²/4. -/
def paperB (ε : ℝ) : ℝ := 1 + ε^2/4

/-- The opposing shear coefficient is at least one. -/
theorem paperB_ge_one (ε : ℝ) : 1 ≤ paperB ε := by unfold paperB; linarith [sq_nonneg ε]

/-- In particular, the opposing shear coefficient is positive. -/
theorem paperB_pos (ε : ℝ) : 0 < paperB ε := zero_lt_one.trans_le (paperB_ge_one ε)

/-- The exact symbol in (4.1)–(4.4). `τ,t` are angular frequencies,
σ is the fixed positive real part of the manuscript's s. -/
def dampedShearSymbol {d : ℕ} (b σ τ t : ℝ) (z : PhaseX d) : ℂ :=
  Complex.exp (-((σ : ℂ)+(τ : ℂ)*I)*(shearS b z : ℂ)-I*(t : ℂ)*(shearT z : ℂ))

/-- Auxiliary comparison: positive damping makes the actual shear symbol integrable. -/
theorem dampedShearSymbol_integrable {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    Integrable (dampedShearSymbol (d:=d) b σ τ t) (phaseVolume d) := by
  exact _root_.Flandrin.InverseCutoff.dampedShearSymbol_integrable (d:=d) hb hσ τ t

/-- The Weyl operator of the actual damped shear symbol. -/
def dampedShearOperator {d : ℕ} {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) : Operator d :=
  weightedWeyl (dampedShearSymbol b σ τ t) (dampedShearSymbol_integrable hb hσ τ t)

end WignerPaperIPalomar.Opposing.InverseCutoff

namespace WignerPaperIPalomar.Opposing.InverseCutoff
open MeasureTheory Set Filter Complex Real
open scoped Topology ComplexInnerProductSpace
/-- The intersection of the two paper shear sublevels. -/
def paperCut {d : ℕ} (ε R : ℝ) : Set (PhaseX d) := shearCut (paperB ε) ε R

/-- The complex-valued indicator of that intersection. -/
def paperIndicator {d : ℕ} (ε R : ℝ) : PhaseX d → ℂ :=
  (paperCut (d:=d) ε R).indicator (fun _ => 1)

/-- Auxiliary comparison: the actual finite-level opposing intersection indicator is integrable. -/
theorem paperIndicator_integrable {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    Integrable (paperIndicator (d:=d) ε R) (phaseVolume d) := by
  exact _root_.Flandrin.InverseCutoff.paperIndicator_integrable (d:=d) ε hR

/-- The physical Weyl operator of the actual cut indicator. -/
def paperCutOperator {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) : Operator d :=
  weightedWeyl (paperIndicator (d:=d) ε R) (paperIndicator_integrable ε hR)

end WignerPaperIPalomar.Opposing.InverseCutoff

namespace WignerPaperIPalomar.Opposing.OpposingGlobal
open MeasureTheory Complex Filter Set
open WignerPaperIPalomar.Opposing.Tube
open scoped Topology
/-- Signed detuning of the absolute shear frequency from its caustic center. -/
def tubeCoordinate (ε : ℝ) (p : ℝ × ℝ) : ℝ := |p.2|-center (shearB ε) p.1

end WignerPaperIPalomar.Opposing.OpposingGlobal

namespace WignerPaperIPalomar.Opposing.OpposingGlobal
open MeasureTheory Complex Filter Set
open WignerPaperIPalomar.Opposing.Tube
open WignerPaperIPalomar.Opposing.InverseCutoff
open scoped Topology ComplexInnerProductSpace
/-- The bounded complex-linear physical operators. -/
abbrev PhysOp (d : ℕ) := PhysicalH d →L[ℂ] PhysicalH d

/-- The actual damped shear operator family over the full pair of real frequencies. -/
def globalShearFamily (d : ℕ) (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ × ℝ) : PhysOp d :=
  dampedShearOperator (paperB_pos ε) hσ p.1 p.2

end WignerPaperIPalomar.Opposing.OpposingGlobal

namespace WignerPaperIPalomar.Opposing.InverseCutoff
open MeasureTheory OpposingGlobal WignerPaperIPalomar.Opposing.Tube Set
open scoped Real ContDiff ComplexInnerProductSpace
/-- The two sublevels in Theorem 2.11 in the phase coordinates of the paper. -/
def opposingIntersection (d : ℕ) (ε R : ℝ) : Set (PhaseX d) :=
  {x | (∑ i, (((x i).1 + (ε/2)*(x i).2)^2 + (x i).2^2)) ≤ R ∧
       (∑ i, (((x i).1 - (ε/2)*(x i).2)^2 + (x i).2^2)) ≤ R}

theorem opposingIntersection_eq (d : ℕ) (ε R : ℝ) :
    opposingIntersection d ε R = paperCut ε R := by
  exact _root_.Flandrin.InverseCutoff.opposingIntersection_eq d ε R

/-- Supplement Proposition 6.1 over the full frequency plane, with complex cutoff. -/
theorem uniform_caustic_integral {ε : ℝ} (he : 0 < ε) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, χ (tubeCoordinate ε p) •
          (tubeWeight ε R⁻¹ p.1 p.2 R j •
           globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)) p)‖ ≤ C := by
  intro j hj
  obtain ⟨δ₀, hδ, hNative⟩ := _root_.Flandrin.InverseCutoff.uniform_caustic_integral he j hj
  refine ⟨δ₀, hδ, ?_⟩
  intro χ hχ hs
  obtain ⟨C, hC, hBound⟩ := hNative χ hχ hs
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hFamily (p : ℝ × ℝ) : globalShearFamily 4 ε hσ p =
      _root_.Flandrin.OpposingGlobal.globalShearFamily 4 ε hσ p := by rfl
  change ‖∫ p : ℝ × ℝ, χ (tubeCoordinate ε p) •
      (tubeWeight ε R⁻¹ p.1 p.2 R j • globalShearFamily 4 ε hσ p)‖ ≤ C
  have hCoordinate (p : ℝ × ℝ) : tubeCoordinate ε p =
      _root_.Flandrin.OpposingGlobal.tubeCoordinate ε p := by rfl
  have hWeight (p : ℝ × ℝ) : tubeWeight ε R⁻¹ p.1 p.2 R j =
      _root_.Wigner.Opposing.Tube.tubeWeight ε R⁻¹ p.1 p.2 R j := by rfl
  simpa only [hCoordinate, hWeight, hFamily] using hBound R hR

/-- Supplement Theorem 4.1, with no frequency or scalar hypotheses. -/
theorem uniform_opposing_upper {ε : ℝ} (he : 0 < ε) :
    ∀ dim : ℕ, 1 ≤ dim → dim ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=dim) ε hR‖ ≤ C := by
  intro dim hd₁ hd₄
  obtain ⟨C, hC, hBound⟩ := _root_.Flandrin.InverseCutoff.uniform_opposing_upper he dim hd₁ hd₄
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hOp : paperCutOperator (d:=dim) ε hR =
      _root_.Flandrin.InverseCutoff.paperCutOperator (d:=dim) ε hR := by rfl
  simpa only [hOp] using hBound R hR

/-- Article Theorem 2.11, upper branch, on the stated quadratic intersection. -/
theorem uniform_opposing_intersection {ε : ℝ} (he : 0 < ε) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ ‖A‖ ≤ C ∧
        ∀ F G : PhysicalH d,
          (∫ x in opposingIntersection d ε R, wignerPhase F G x ∂phaseVolume d) =
            ⟪G, A F⟫ := by
  exact _root_.Flandrin.InverseCutoff.uniform_opposing_intersection he

end WignerPaperIPalomar.Opposing.InverseCutoff

namespace WignerPaperIPalomar.Opposing
open MeasureTheory
open scoped ComplexInnerProductSpace
/-- The quantified positive limsup for the fixed opposing pair. The real
spectral edge and the Schwartz integral exceed `M` at the same level. -/
theorem opposing_spectrum_large_level (d : ℕ) (hd : 5 ≤ d) {e : ℝ}
    (he : 0 < e) (M R₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ < R ∧
      let E : Set (PhaseX d) := {x | shearS (1 + e ^ 2 / 4) x + e * |shearT x| ≤ R}
      ∃ L : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint L ∧ M < ‖L‖ ∧
        M < sSup (spectrum ℝ L) ∧
        (∀ F G : PhysicalH d, (∫ x in E, wignerPhase F G x ∂phaseVolume d) = ⟪G, L F⟫) ∧
        ∃ f : SchwartzMap (Fin d → ℝ) ℂ, ‖f.toLp 2 volume‖ = 1 ∧
          (∫ y, ‖f y‖ ^ 2) = 1 ∧
          IntegrableOn (fun x => wignerN f f (qCoord x) (pCoord x)) E (phaseVolume d) ∧
          (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d) =
            ⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ ∧
          M < (⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ : ℂ).re ∧
          M < (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d).re := by
  exact _root_.Flandrin.opposing_spectrum_large_level d hd he M R₀

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace
theorem opposing_operator_noncommutation (d : ℕ) (hd : 0 < d) {e R : ℝ}
    (he : 0 < e) (hR : 0 < R) :
    ∃ A B : PhysicalH d →L[ℂ] PhysicalH d,
      representsCut (tiltPhase (e/2) ⁻¹' phaseCut (fun _ => 1) R) A ∧
      representsCut (tiltPhase (-(e/2)) ⁻¹' phaseCut (fun _ => 1) R) B ∧
      0 < ‖A‖ ∧ ‖A‖ < 1 ∧ 0 < ‖B‖ ∧ ‖B‖ < 1 ∧ ¬ Commute A B := by
  exact _root_.Flandrin.opposing_operator_noncommutation d hd he hR

end WignerPaperIPalomar.Opposing

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
open WignerPaperIPalomar.Opposing.OpposingCutoff WignerPaperIPalomar.Opposing.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {ι : Type} {a b c d z₀ z₁ r : ℝ} {Θ : ι → Phase}
/-- Arbitrary perturbations have the rough estimate under the same local
smoothness convention. The Hessian is tested only on the support box. -/
theorem perturbation (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁) (hr : 0 < r)
    (h : Control (region a b c d z₀ z₁ r) (fun i => phaseFunction (Θ i)))
    (ha : ∀ i, nearAffine a b c d z₀ z₁ (Θ i)) (C : ℝ) :
    ∃ K, ∀ i, ∀ (p L ρ : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      Packet a b c d z₀ z₁ C L p ρ H →
      ∀ f : energy a b,
        MemLp (applyKernel (original z₀ z₁ L ρ (Θ i) H) f) 2 ∧
        ltwo (applyKernel (original z₀ z₁ L ρ (Θ i) H) f) ≤ K * (√L*ρ) * ‖f‖ := by
  have hControlN : _root_.Flandrin.OpposingTemporal.Stationary.Local.Control
      (_root_.Flandrin.OpposingTemporal.Stationary.Local.region a b c d z₀ z₁ r)
      (fun i => _root_.Flandrin.OpposingTemporal.Stationary.Local.phaseFunction (Θ i)) :=
    ⟨h.smooth, h.bounds⟩
  obtain ⟨K, hK⟩ := _root_.Flandrin.OpposingTemporal.Stationary.Local.perturbation (Θ:=Θ)
    hab hcd hz hr hControlN ha C
  refine ⟨K, ?_⟩
  intro i p L ρ H hPacket
  have hPacketN : _root_.Flandrin.OpposingTemporal.Stationary.Packet a b c d z₀ z₁ C L p ρ H :=
    ⟨hPacket.input, hPacket.output, hPacket.time, hPacket.amp, hPacket.scale,
      hPacket.large, hPacket.energyPos, hPacket.energyLe, hPacket.smooth,
      hPacket.support, hPacket.derivatives⟩
  exact hK i p L ρ H hPacketN

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
variable {S : Set (ℝ × Plane)} {F : Family} {C p w : ℝ} {n : ℕ}
theorem Amplitude.packet {a b c d z₀ z₁ L ρ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    (ha : Amplitude a b c d z₀ z₁ C p H) (hab : a ≤ b) (hcd : c ≤ d) (hz : z₀ ≤ z₁)
    (hp : 1 ≤ p) (hL : p^3 ≤ L) (hρ : 0 < ρ) (hle : ρ ≤ 1) :
    Packet a b c d z₀ z₁ C L p ρ H := by
  have haN : _root_.Flandrin.OpposingTemporal.Stationary.Local.Amplitude a b c d z₀ z₁ C p H :=
    ⟨ha.nonneg, ha.support, ha.smooth, ha.derivatives⟩
  have hNative := _root_.Flandrin.OpposingTemporal.Stationary.Local.Amplitude.packet haN hab hcd hz hp hL hρ hle
  exact ⟨hNative.input, hNative.output, hNative.time, hNative.amp, hNative.scale,
    hNative.large, hNative.energyPos, hNative.energyLe, hNative.smooth,
    hNative.support, hNative.derivatives⟩

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology
open WignerPaperIPalomar.Opposing.OpposingCutoff WignerPaperIPalomar.Opposing.OpposingByParts
attribute [local instance] Measure.Subtype.measureSpace
variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}
theorem first (q : Setup a b c d z₀ z₁ r μ A) (he : 0 ≤ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) (ρ : ι → ℝ) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q ρ α γ → Curve z₀ z₁ r ρ α η → SmallField a b c d r φ ε →
      ∀ C, ∃ K, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p (ρ i) H →
        ∀ f : energy a b,
          MemLp (applyKernel (original z₀ z₁ L (ρ i)
            (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) 2 ∧
          ltwo (applyKernel (original z₀ z₁ L (ρ i)
            (temporalPhase (α i) (γ i) (φ i) (ρ i)) H) f) ≤ K * (√L*ρ i) * ‖f‖ := by
  have qN : _root_.Flandrin.OpposingTemporal.Stationary.Local.Setup a b c d z₀ z₁ r μ A :=
    ⟨q.input, q.output, q.time, q.margin, q.lower, q.one⟩
  obtain ⟨ε, hε, hNative⟩ := _root_.Flandrin.OpposingTemporal.Stationary.Local.first qN he
  refine ⟨ε, hε, ?_⟩
  intro ι ρ α γ φ hTime hCurve hSmall C
  have hTimeN : _root_.Flandrin.OpposingTemporal.Stationary.Local.TimeData qN ρ α γ :=
    ⟨⟨hTime.alpha.smooth, hTime.alpha.bounds⟩,
      ⟨hTime.gamma.smooth, hTime.gamma.bounds⟩,
      hTime.pos, hTime.le, hTime.slopeA, hTime.slopeC, hTime.valueA,
      hTime.boundC, hTime.curveC⟩
  have hSmallN : _root_.Flandrin.OpposingTemporal.Stationary.Local.SmallField a b c d r φ ε :=
    ⟨⟨hSmall.1.smooth, hSmall.1.bounds⟩, hSmall.2⟩
  obtain ⟨K, hK⟩ := hNative ι ρ α γ φ hTimeN hCurve hSmallN C
  refine ⟨K, ?_⟩
  intro i p L H hPacket
  have hPacketN : _root_.Flandrin.OpposingTemporal.Stationary.Packet a b c d z₀ z₁ C L p (ρ i) H :=
    ⟨hPacket.input, hPacket.output, hPacket.time, hPacket.amp, hPacket.scale,
      hPacket.large, hPacket.energyPos, hPacket.energyLe, hPacket.smooth,
      hPacket.support, hPacket.derivatives⟩
  exact hK i p L H hPacketN

theorem unit (q : Setup a b c d z₀ z₁ r μ A) (he : 0 ≤ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q (fun _ => 1) α γ → Curve z₀ z₁ r (fun _ => 1) α η →
      SmallField a b c d r φ ε →
      ∀ C, ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p 1 H →
        estimates a b z₀ z₁ L p 1 K J (temporalPhase (α i) (γ i) (φ i) 1) H := by
  have qN : _root_.Flandrin.OpposingTemporal.Stationary.Local.Setup a b c d z₀ z₁ r μ A :=
    ⟨q.input, q.output, q.time, q.margin, q.lower, q.one⟩
  obtain ⟨ε, hε, hNative⟩ := _root_.Flandrin.OpposingTemporal.Stationary.Local.unit qN he
  refine ⟨ε, hε, ?_⟩
  intro ι α γ φ hTime hCurve hSmall C
  have hTimeN : _root_.Flandrin.OpposingTemporal.Stationary.Local.TimeData qN (fun _ : ι => 1) α γ :=
    ⟨⟨hTime.alpha.smooth, hTime.alpha.bounds⟩,
      ⟨hTime.gamma.smooth, hTime.gamma.bounds⟩,
      hTime.pos, hTime.le, hTime.slopeA, hTime.slopeC, hTime.valueA,
      hTime.boundC, hTime.curveC⟩
  have hSmallN : _root_.Flandrin.OpposingTemporal.Stationary.Local.SmallField a b c d r φ ε :=
    ⟨⟨hSmall.1.smooth, hSmall.1.bounds⟩, hSmall.2⟩
  obtain ⟨K, J, hKJ⟩ := hNative ι α γ φ hTimeN hCurve hSmallN C
  refine ⟨K, J, ?_⟩
  intro i p L H hPacket
  have hPacketN : _root_.Flandrin.OpposingTemporal.Stationary.Packet a b c d z₀ z₁ C L p 1 H :=
    ⟨hPacket.input, hPacket.output, hPacket.time, hPacket.amp, hPacket.scale,
      hPacket.large, hPacket.energyPos, hPacket.energyLe, hPacket.smooth,
      hPacket.support, hPacket.derivatives⟩
  exact hKJ i p L H hPacketN

/-- A fixed C² bound T on φ/ρ² determines a positive curvature threshold.
The other derivative bounds on φ/ρ² need only be uniform in the family. -/
theorem scaled (q : Setup a b c d z₀ z₁ r μ A) (hT : 0 ≤ T) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ι : Type) (ρ : ι → ℝ) (α γ : ι → ℝ → ℝ) (φ : ι → ℝ → ℝ → ℝ),
      TimeData q ρ α γ → Curve z₀ z₁ r ρ α η → SmallField a b c d r (normalize ρ φ) T →
      ∀ C, ∃ K J, ∀ i, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
        Packet a b c d z₀ z₁ C L p (ρ i) H →
        estimates a b z₀ z₁ L p (ρ i) K J (temporalPhase (α i) (γ i) (φ i) (ρ i)) H := by
  have qN : _root_.Flandrin.OpposingTemporal.Stationary.Local.Setup a b c d z₀ z₁ r μ A :=
    ⟨q.input, q.output, q.time, q.margin, q.lower, q.one⟩
  obtain ⟨η, hη, hNative⟩ := _root_.Flandrin.OpposingTemporal.Stationary.Local.scaled qN hT
  refine ⟨η, hη, ?_⟩
  intro ι ρ α γ φ hTime hCurve hSmall C
  have hTimeN : _root_.Flandrin.OpposingTemporal.Stationary.Local.TimeData qN ρ α γ :=
    ⟨⟨hTime.alpha.smooth, hTime.alpha.bounds⟩,
      ⟨hTime.gamma.smooth, hTime.gamma.bounds⟩,
      hTime.pos, hTime.le, hTime.slopeA, hTime.slopeC, hTime.valueA,
      hTime.boundC, hTime.curveC⟩
  have hSmallN : _root_.Flandrin.OpposingTemporal.Stationary.Local.SmallField a b c d r (_root_.Flandrin.OpposingTemporal.Stationary.Local.normalize ρ φ) T :=
    ⟨⟨hSmall.1.smooth, hSmall.1.bounds⟩, hSmall.2⟩
  obtain ⟨K, J, hKJ⟩ := hNative ι ρ α γ φ hTimeN hCurve hSmallN C
  refine ⟨K, J, ?_⟩
  intro i p L H hPacket
  have hPacketN : _root_.Flandrin.OpposingTemporal.Stationary.Packet a b c d z₀ z₁ C L p (ρ i) H :=
    ⟨hPacket.input, hPacket.output, hPacket.time, hPacket.amp, hPacket.scale,
      hPacket.large, hPacket.energyPos, hPacket.energyLe, hPacket.smooth,
      hPacket.support, hPacket.derivatives⟩
  exact hKJ i p L H hPacketN

end WignerPaperIPalomar.Opposing.OpposingTemporal.Stationary.Local

namespace WignerPaperIPalomar.Opposing.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]
variable {Φ : V → ℝ} {G : V → V} {A : V → ℝ} {L : ℝ}
theorem packet_fourier (hΦ : quadraticPhase Φ G A) (hA : Continuous A)
    (Q H : 𝓢(V,ℂ)) (L : ℝ) (ξ : V) :
    𝓕 (multiplier Q L⁻¹ (packet Φ L H)) ξ =
      Q (L⁻¹ • ξ) * 𝓕 (packet Φ L H) ξ := by
  exact _root_.Flandrin.OpposingCutoff.packet_fourier hΦ hA Q H L ξ

theorem quadratic_cutoff (b : OrthonormalBasis ι ℝ V) {B : ℝ} {a : ι × ι → ℝ}
    (hΦ : quadraticPhase Φ G (quad b a)) (hG : Continuous G)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) (n : ℕ) (Q H : 𝓢(V,ℂ))
    (hQ : flatOn G Q H 1) (hL : 1 ≤ L) :
    ltwo (packet Φ L H - multiplier Q L⁻¹ (packet Φ L H)) ≤
      cost b B n Q * L^(-(n:ℤ)) * jet b n H := by
  exact _root_.Flandrin.OpposingCutoff.quadratic_cutoff b hΦ hG hB ha n Q H hQ hL

end WignerPaperIPalomar.Opposing.OpposingCutoff

end
