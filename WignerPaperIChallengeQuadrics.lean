module
public import Mathlib

/-! Paper I: Quadrics. The original mathematical definitions and selected theorem heads are stated independently of the proof development.
Only the principal endpoints and explicitly selected auxiliary formation theorems have intentional statement holes; Solution imports the original verified proofs. -/

@[expose] public section
noncomputable section

namespace Flandrin
open Matrix
open scoped Matrix
/-- The two sets of d position and momentum coordinates, as a disjoint union. -/
abbrev JIx (d:ℕ) := Fin d ⊕ Fin d

/-- The matrix bilinear form xᵀ Q y. -/
def qdot {n:Type*} [Fintype n] (Q:Matrix n n ℝ) (x y:n→ℝ) := x ⬝ᵥ Q *ᵥ y

end Flandrin

namespace Flandrin
open Matrix
open scoped Matrix
variable {d:ℕ} {Q:Matrix (JIx d) (JIx d) ℝ}
/-- The repeated inverse-rate diagonal matrix of the Williamson coordinates. -/
def frameDiag (r:Fin d→ℝ) : Matrix (JIx d) (JIx d) ℝ := Matrix.diagonal (Sum.elim (fun i=>(r i)⁻¹) (fun i=>(r i)⁻¹))

end Flandrin

namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate
/-- Hermite generating packets for the physicists' convention. Coefficient of
z^k equals exp(-q²/2) H_k(q)/k!; no normalized-basis theorem is assumed here. -/
def hermitePacket (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)^2/2+2*z*x-z^2)

end Flandrin

namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
/-- The product of one-dimensional wave functions in independent coordinates. -/
def packetTensor {n : ℕ} (f : Fin n → ℝ → ℂ) (x : Fin n → ℝ) : ℂ := ∏ i, f i (x i)

/-- The actual multidimensional cross-Wigner integral with angular frequencies;
the product Lebesgue measure is the canonical coordinate-space measure. -/
def wignerN {n : ℕ} (f g : (Fin n → ℝ) → ℂ) (q p : Fin n → ℝ) : ℂ :=
    (1/(2*(Real.pi:ℂ)))^n * ∫ u : Fin n → ℝ,
      Complex.exp (∑ i, -(I*(u i)*(p i))) *
      f (fun i => q i+u i/2) * conj (g (fun i => q i-u i/2))
      ∂Measure.pi (fun _ : Fin n => (volume:Measure ℝ))

end Flandrin

namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
/-- Lebesgue measure restricted to the positive real half-line. -/
def posAxis : Measure ℝ := volume.restrict (Ioi 0)

end Flandrin

namespace Flandrin
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The product Hermite generating wave packet with complex parameters z. -/
def packetVec {d:ℕ} (z:Fin d→ℂ) := packetTensor (fun i=>hermitePacket (z i))

/-- Auxiliary comparison: the actual product generating wave lies in physical L². -/
theorem packetVec_memLp {d:ℕ} (z:Fin d→ℂ) : MemLp (packetVec z) 2 volume := by sorry

/-- The physical Hilbert space of complex square-integrable waves on ℝᵈ. -/
abbrev PhysicalH (d:ℕ) := Lp ℂ 2 (volume:Measure (Fin d→ℝ))

/-- The actual L² equivalence class of the product generating packet. -/
def packetLp {d:ℕ} (z:Fin d→ℂ) : PhysicalH d := (packetVec_memLp z).toLp _

end Flandrin

namespace Flandrin
open MeasureTheory Set Finset Real
open scoped BigOperators
/-- The degree-k Laguerre polynomial in its finite binomial expansion. -/
noncomputable def laguerre (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (-x)^j / (j.factorial : ℝ)

/-- Signed radial eigenmode marginal, parametrized by positive rate a=1/λ.
The density below is integrated over positive radii-squared only. -/
noncomputable def radial (k : ℕ) (a u : ℝ) : ℝ :=
  (-1:ℝ)^k * a * Real.exp (-(a*u)) * laguerre k (2*a*u)

end Flandrin

namespace Flandrin
open MeasureTheory Set
/-- The signed orientation of a list, with the NEW clock inserted first. Diagonals
are assigned zero. The unit convention is chosen so a single pole has response
1-2 exp(-a t), not its negative. -/
def orient (t u : ℝ) : ℝ := if u < t then 1 else if t < u then -1 else 0

/-- The product of orientation signs of t against the entries of a list. -/
def parity (t : ℝ) (x : List ℝ) : ℝ := (x.map (orient t)).prod

/-- The product of all ordered pairwise orientation signs, including the empty-list value. -/
def orientation : List ℝ → ℝ :=
  List.rec (motive := fun _ => ℝ) 1 (fun t x prev => parity t x * prev)

end Flandrin

namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
/-- The independent product of exponential measures with the specified rates. -/
def expVector {n : ℕ} (a : Fin n → ℝ) : Measure (Fin n → ℝ) := Measure.pi fun i => expMeasure (a i)

end Flandrin

namespace Flandrin
open Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
/-- Product Lebesgue measure on the positive radial axes. -/
def radiiAxis (d : ℕ) := Measure.pi (fun _ : Fin d => posAxis)

/-- The product of the signed one-mode radial profiles. -/
def modeWeight {d : ℕ} (k : Fin d → ℕ) (a x : Fin d → ℝ) := ∏ i,radial (k i) (a i) (x i)

/-- The integral of the signed product radial profile over the sum sublevel. -/
def modeCDF {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (R : ℝ) :=
  ∫ x in {x : Fin d → ℝ | ∑ i,x i ≤ R}, modeWeight k a x ∂radiiAxis d

end Flandrin

namespace Flandrin
open Complex MeasureTheory ProbabilityTheory Set Finset
open scoped ComplexConjugate BigOperators
/-- Product Lebesgue measure in all position-momentum planes. -/
def phaseVolume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))

/-- The weighted sum of the squared phase-coordinate radii. -/
def quadraticWindow {d : ℕ} (rates : Fin d → ℝ) (x : Fin d → ℝ×ℝ) := ∑ i, rates i*((x i).1^2+(x i).2^2)

end Flandrin

namespace Flandrin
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

end Flandrin

namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators ENNReal
/-- The product Hermite generating coefficient indexed by a multi-index k. -/
def gammaCoeff {d:ℕ} (z:Fin d→ℂ) (k:Fin d→ℕ) : ℂ :=
  ∏ i,(Real.sqrt ((2:ℝ)^(k i)/(Nat.factorial (k i):ℝ)):ℂ)*(z i)^(k i)

/-- Auxiliary comparison: the actual generating coefficient sequence is square summable. -/
theorem gamma_mem {d:ℕ} (z:Fin d→ℂ) :
    Memℓp (gammaCoeff z) 2 := by sorry

/-- The complex square-summable coefficient space indexed by multi-indices. -/
abbrev FockH (d:ℕ) := lp (fun _:Fin d→ℕ=>ℂ) 2

/-- The actual square-summable generating coefficient vector. -/
def feature {d:ℕ} (z:Fin d→ℂ) : FockH d := ⟨gammaCoeff z,gamma_mem z⟩

end Flandrin

namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The unnormalised coherent packet Gram mass (√π)ᵈ. -/
def gramMass (d:ℕ) : ℝ := (Real.sqrt Real.pi)^d

/-- The coefficient vector scaled by the square root of the Gram mass. -/
def scaledFeature {d:ℕ} (z:Fin d→ℂ) := (Real.sqrt (gramMass d):ℂ) • feature z

/-- Auxiliary comparison: the actual coherent-packet Gram isometry exists with its prescribed values. -/
theorem exists_bargmann (d:ℕ) : ∃T:PhysicalH d→ₗᵢ[ℂ]FockH d,∀z,T (packetLp z)=scaledFeature z := by sorry

/-- The isometry carrying every actual generating packet to its scaled coefficient vector, chosen from the stated existence theorem. -/
def bargmann (d:ℕ) := Classical.choose (exists_bargmann d)

end Flandrin

namespace Flandrin
open Complex Filter
open scoped ENNReal BigOperators
/-- The complex square-summable coefficient Hilbert space on an index type. -/
abbrev CoeffH (ι:Type*) := lp (fun _:ι=>ℂ) 2

end Flandrin

namespace Flandrin
open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
/-- The expectation of the ordered-pair sign product under independent exponential clocks. -/
def Zclock {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ x, orientation (List.ofFn x) ∂expVector a

end Flandrin

namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators
/-- The same clock expectation with the additional product of signs at time t. -/
def Zparity {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (∏ j, orient t (x j)) * orientation (List.ofFn x) ∂expVector a

end Flandrin

namespace Flandrin
open MeasureTheory Set Matrix Finset
open scoped BigOperators ENNReal
/-- Product Lebesgue measure on the positive orthant. -/
def orthant (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => volume.restrict (Ioi (0:ℝ))

/-- The strictly increasing coordinate chamber. -/
def chamber (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

end Flandrin

namespace Flandrin
open MeasureTheory Filter Set
open scoped Topology BigOperators
/-- One real all-pass step: negative input plus its one-sided exponential convolution. -/
def poleStep (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  -f t+2*a*∫ u in (0:ℝ)..t, Real.exp (-(a*(t-u)))*f u

/-- The recursively composed finite all-pass steps, starting from the constant one response. -/
def cascade : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ :=
  Nat.rec (motive := fun n => (Fin n → ℝ) → ℝ → ℝ) (fun _ _ => 1)
    (fun _ prev a => poleStep (a 0) (prev (a ∘ Fin.succ)))

end Flandrin

namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators
/-- The sum of the real radial or clock coordinates. -/
def sumLaw {d:ℕ} (x:Fin d→ℝ) := ∑ i,x i

end Flandrin

namespace Flandrin
open scoped BigOperators
/-- The index type repeating each coordinate according to its mode number. -/
abbrev poleSlots {d:ℕ} (k:Fin d→ℕ) := Σ i:Fin d,Fin (k i)

/-- The exponential rate at a repeated pole slot. -/
def poleRate {d:ℕ} (k:Fin d→ℕ) (a:Fin d→ℝ) (j:Fin (Fintype.card (poleSlots k))) : ℝ :=
  a ((Fintype.equivFin (poleSlots k)).symm j).1

end Flandrin

namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The radial sublevel mass in the all-zero mode. -/
def vacuumMass {d:ℕ} (a:Fin d→ℝ) (R:ℝ) := modeCDF (fun _=>0) a R

end Flandrin

namespace Flandrin
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
/-- The closed weighted quadratic sublevel in phase coordinates. -/
def phaseCut {d:ℕ} (rates:Fin d→ℝ) (R:ℝ) : Set (Fin d→ℝ×ℝ) := {x|quadraticWindow rates x≤R}

end Flandrin

namespace Flandrin
open MeasureTheory Matrix
open scoped Matrix
/-- The linear equivalence from phase pairs to separate position and momentum coordinates. -/
def splitP (d:ℕ) : PhaseX d≃ₗ[ℝ]((Fin d⊕Fin d)→ℝ) where
  toFun x := Sum.elim (fun i=>(x i).1) (fun i=>(x i).2)
  invFun x i := (x (Sum.inl i),x (Sum.inr i))
  left_inv x := by ext i <;> rfl
  right_inv x := by ext i; cases i <;> rfl
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' a x := by ext i; cases i <;> rfl

end Flandrin

namespace Flandrin
open MeasureTheory Matrix Set Filter
open scoped Matrix ComplexInnerProductSpace
/-- The closed centered quadratic sublevel for Q, center m and level R. -/
def centeredCut {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (m:JIx d→ℝ) (R:ℝ) : Set (PhaseX d) :=
  {x | qdot Q (splitP d x-m) (splitP d x-m) ≤ R}

/-- The quadratic, linear and constant terms of an affine energy in phase coordinates. -/
def affineEnergy {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (l:JIx d→ℝ) (k:ℝ) (x:PhaseX d) :=
  qdot Q (splitP d x) (splitP d x) + (splitP d x ⬝ᵥ l) + k

end Flandrin

namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
theorem vacuumMass_tendsto_one {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) :
    Tendsto (vacuumMass a) atTop (𝓝 1) := by sorry

end Flandrin

namespace Flandrin
open MeasureTheory Complex Filter Set
open scoped ComplexInnerProductSpace Topology
/-- An operator represents the cut Wigner pairing whenever the full cross-Wigner function is integrable. -/
def representsCut {d:ℕ} (E:Set (PhaseX d)) (A:PhysicalH d→L[ℂ]PhysicalH d) : Prop :=
  ∀F G,Integrable (wignerPhase F G) (phaseVolume d)→(∫x in E,wignerPhase F G x ∂phaseVolume d)=⟪G,A F⟫

end Flandrin

namespace Flandrin
open MeasureTheory Matrix Set
open scoped Matrix ComplexConjugate ComplexInnerProductSpace
variable {d : ℕ}
/-- The manuscript's angular-momentum convention: the exponent is the
negative squared Euclidean length of the vector S(z−m). -/
def unitGaussian (S : Matrix (JIx d) (JIx d) ℝ)
    (m : JIx d → ℝ) (x : PhaseX d) : ℂ :=
  ((Real.pi : ℂ)⁻¹) ^ d *
    (Real.exp (-(∑ i, (S *ᵥ (splitP d x - m)) i ^ 2)) : ℂ)

/-- All conclusions for a single physical ellipsoid and a specified frame.
The diagonal Wigner mass is complex-valued in the notation of the cross
pairing, so the signed maximum uses its real part. -/
structure UnitEllipsoid (E : Set (PhaseX d)) (r : Fin d → ℝ) (R : ℝ)
    (S : Matrix (JIx d) (JIx d) ℝ) (m : JIx d → ℝ)
    (A : PhysicalH d →L[ℂ] PhysicalH d) (g : PhysicalH d) : Prop where
  compact : IsCompact E
  pairing : ∀ F G, (∫ x in E, wignerPhase F G x ∂phaseVolume d) = ⟪G, A F⟫
  unique : ∀ B : PhysicalH d →L[ℂ] PhysicalH d, representsCut E B → B = A
  selfadjoint : IsSelfAdjoint A
  diagonal_real : ∀ f, (∫ x in E, wignerPhase f f x ∂phaseVolume d).im = 0
  probability : ‖A‖ = (expVector r).real {y | sumLaw y < R}
  positive : 0 < ‖A‖
  strict : ‖A‖ < 1
  unit : ‖g‖ = 1
  eigenvector : A g = (‖A‖ : ℂ) • g
  profile : ∀ x, wignerPhase g g x = unitGaussian S m x
  phase_unique : ∀ f, ‖f‖ = 1 → (∀ x, wignerPhase f f x = unitGaussian S m x) →
    ∃ c : ℂ, ‖c‖ = 1 ∧ f = c • g
  attainers : ∀ f, ‖A f‖ = ‖A‖ * ‖f‖ ↔ ∃ c : ℂ, f = c • g
  mass : (∫ x in E, wignerPhase g g x ∂phaseVolume d) = (‖A‖ : ℂ)
  signed_max : IsGreatest
    ((fun f => (∫ x in E, wignerPhase f f x ∂phaseVolume d).re) '' {f | ‖f‖ = 1}) ‖A‖
  absolute_max : IsGreatest
    ((fun f => ‖∫ x in E, wignerPhase f f x ∂phaseVolume d‖) '' {f | ‖f‖ = 1}) ‖A‖
  absolute_unique : ∀ f, ‖f‖ = 1 → ‖∫ x in E, wignerPhase f f x ∂phaseVolume d‖ = ‖A‖ →
    ∃ c : ℂ, ‖c‖ = 1 ∧ f = c • g

/-- Theorem 1.1 for every choice of Williamson coordinates in the paper.
The exponential rates can repeat and may be in any order. -/
theorem unit_ellipsoid_of_frame
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R)
    (r : Fin (d+1) → ℝ) (hr : ∀ i, 0 < r i)
    (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (hS : S ∈ symplecticGroup (Fin (d+1)) ℝ) (hQ : Q = Sᵀ * frameDiag r * S) :
    ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by sorry

/-- Bare matrix version, including existence of the symplectic frame. -/
theorem unit_ellipsoid_of_posDef
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ (r : Fin (d+1) → ℝ) (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ),
      (∀ i, 0 < r i) ∧ S ∈ symplecticGroup (Fin (d+1)) ℝ ∧
      Q = Sᵀ * frameDiag r * S ∧ ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by sorry

end Flandrin

namespace Flandrin
open MeasureTheory Matrix Filter Set
open scoped Matrix ComplexInnerProductSpace Topology
variable {d : ℕ}
/-- The affine cut allows arbitrary null-space components of the linear
term. No norm or order hypothesis is required for uniqueness. -/
theorem psd_unique_bounded_extension
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosSemidef)
    (l : JIx (d+1) → ℝ) (c : ℝ) :
    let E := {x | affineEnergy Q l c x ≤ 0}
    ∃ A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1),
      representsCut E A ∧
      (∀ B : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1), representsCut E B → B = A) ∧
      IsSelfAdjoint A ∧ -1 ≤ A ∧ A ≤ 1 ∧ ‖A‖ ≤ 1 := by sorry

/-- Every real bound below one fails for a compact ellipsoid in the
prescribed dimension. The actual signed unit-state mass attains the norm. -/
theorem ellipsoid_class_sharp_fixed_dimension
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (b : ℝ) (hb : b < 1) :
    ∃ (R : ℝ) (A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1)) (g : PhysicalH (d+1)),
      0 < R ∧ IsCompact (centeredCut Q m R) ∧ IsSelfAdjoint A ∧ b < ‖A‖ ∧ ‖A‖ < 1 ∧
      (∀ F G, (∫ x in centeredCut Q m R, wignerPhase F G x ∂phaseVolume (d+1)) = ⟪G, A F⟫) ∧
      ‖g‖ = 1 ∧
      (∫ x in centeredCut Q m R, wignerPhase g g x ∂phaseVolume (d+1)) = (‖A‖ : ℂ) := by sorry

end Flandrin

namespace Flandrin
open MeasureTheory Set Matrix Finset
/-- The determinant in the ordered exponential density, including its row factors. -/
def chamberDet {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => a i * Real.exp (-(a i * x j))).det

end Flandrin

namespace Flandrin
/-- The signed ordered product of rate differences divided by rate sums. -/
def chamberProduct {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) / (a i + a j)

end Flandrin

namespace Flandrin
open MeasureTheory
variable {n : ℕ}
/-- All row factors included, with the printed convention i < j. -/
theorem ordered_chamber_normalization (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    (∫ x in chamber n, chamberDet a x ∂orthant n) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) / (a i + a j) := by sorry

theorem ordered_clock_density (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    chamberProduct a ≠ 0 ∧
    IntegrableOn (fun x => chamberDet a x / chamberProduct a) (chamber n) (orthant n) ∧
    (∀ x ∈ chamber n, 0 < chamberDet a x / chamberProduct a) ∧
    (∫ x in chamber n, chamberDet a x / chamberProduct a ∂orthant n) = 1 := by sorry

end Flandrin

namespace Flandrin
open MeasureTheory Complex Finset Filter
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators Topology
/-- The circle of period one. -/
abbrev TorusOne := AddCircle (1:ℝ)

/-- The integer Fourier character of the period-one circle. -/
def phaseMon (n:ℤ) (t:TorusOne) : ℂ := AddCircle.fourier n t

/-- Product normalized Haar measure over the coordinate circles. -/
def torusProb (d:ℕ) := Measure.pi (fun _:Fin d => (AddCircle.haarAddCircle : Measure TorusOne))

/-- The product Fourier character selected by a multi-index. -/
def phaseWeight {d:ℕ} (k:Fin d→ℕ) (t:Fin d→TorusOne) : ℂ := ∏ i,phaseMon (k i:ℤ) (t i)

end Flandrin

namespace Flandrin
open Complex MeasureTheory Finset
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators Topology
/-- The coordinate-wise first Fourier characters used as coherent packet parameters. -/
def phaseParam {d:ℕ} (t:Fin d→TorusOne) : Fin d→ℂ := fun i=>phaseMon 1 (t i)

/-- The exact normalization coefficient for the torus-extracted Hermite mode. -/
def hermiteTorusNorm {d:ℕ} (k:Fin d→ℕ) : ℂ := (Real.sqrt (gramMass d):ℂ) *
  ∏ i,(Real.sqrt ((2:ℝ)^k i/(Nat.factorial (k i):ℝ)):ℂ)

/-- The generating packet times the conjugated mode-selection character. -/
def modeIntegrand {d:ℕ} (k:Fin d→ℕ) (t:Fin d→TorusOne) : PhysicalH d :=
  conj (phaseWeight k t) • packetLp (phaseParam t)

/-- The unnormalised mode extracted by integration over the parameter torus. -/
def rawHermite {d:ℕ} (k:Fin d→ℕ) : PhysicalH d := ∫ t, modeIntegrand k t ∂torusProb d

/-- The physical Hermite mode obtained by dividing the torus extraction by its normalization. -/
def physicalHermite {d:ℕ} (k:Fin d→ℕ) : PhysicalH d := (hermiteTorusNorm k)⁻¹ • rawHermite k

end Flandrin

namespace Flandrin
open MeasureTheory
open scoped ComplexInnerProductSpace
/-- A finite family of commuting strict contractions whose intersection
has positive spectral edge above `M`, witnessed by one repeated mode. -/
theorem commuting_cut_spectrum (d : ℕ) (hd : 5 ≤ d) (M δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∃ S : Finset (Fin d → ℝ), S.Nonempty ∧
      (∀ v ∈ S, ∀ i, 0 < v i ∧ |v i - 1| < δ) ∧ IsCompact (⋂ v ∈ S, phaseCut v R) ∧
      (∃ B : {v : Fin d → ℝ // v ∈ S} → PhysicalH d →L[ℂ] PhysicalH d,
        (∀ v, 0 < ‖B v‖ ∧ ‖B v‖ < 1 ∧ ∀ f g : PhysicalH d,
          (∫ x in phaseCut v.1 R, wignerPhase f g x ∂phaseVolume d) = ⟪g, B v f⟫) ∧
        ∀ v w, (B v).comp (B w) = (B w).comp (B v)) ∧
      ∃ n : ℕ, let G := physicalHermite (fun _ : Fin d => n)
      ‖G‖ = 1 ∧ ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ M < ‖A‖ ∧
        M < sSup (spectrum ℝ A) ∧ M < (⟪G, A G⟫ : ℂ).re ∧ ∀ f g : PhysicalH d,
        (∫ x in ⋂ v ∈ S, phaseCut v R, wignerPhase f g x ∂phaseVolume d) = ⟪g, A f⟫ := by sorry

end Flandrin

namespace Flandrin
open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace Topology
/-- All three conclusions of Proposition 2.3, including coalescing poles. -/
theorem allpass_proposition {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∀ t : ℝ, 0 ≤ t → |cascade n a t| ≤ 1) ∧
    (0 < n → ∀ᶠ t in 𝓝[>] (0:ℝ), |cascade n a t| < 1) ∧
    ∀ s : ℝ, 0 < s →
      s * (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) * cascade n a t) =
        ∏ i, (a i-s)/(a i+s) := by sorry

/-- Agreement with the sign convention of the labeled clocks. -/
theorem clock_orientation_sign {n : ℕ} (x : Fin n → ℝ) :
    orientation (List.ofFn x) =
      ∏ i, ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) := by sorry

/-- Lemma 2.4. Labels are indexed from zero. The map i.succAbove skips
the deleted label and retains the original order of the remaining clocks. -/
theorem clock_deletion_lemma {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 < s) :
    Zparity a t = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (1-Real.exp (-(a i*t))) * Zclock (a ∘ i.succAbove) ∧
    Zclock (Fin.cons s a) = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (a i/(s+a i)) * Zclock (a ∘ i.succAbove) ∧
    (Function.Injective a →
      Zclock a = ∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i)/(a j + a i)) := by sorry

theorem clock_deletion_empty (a : Fin 0 → ℝ) (t s : ℝ) (hs : 0 < s) :
    Zparity a t = 1 ∧ Zclock (Fin.cons s a) = 1 ∧ Zclock a = 1 := by sorry

/-- The final expectation identity in Lemma 2.5, with no restriction on t. -/
theorem ordered_parity_ratio {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (t : ℝ) :
    (∫ x in chamber n, (∏ j, Real.sign (t - x j)) *
      (chamberDet a x / chamberProduct a) ∂orthant n) = Zparity a t / Zclock a := by sorry

/-- Lemma 2.7. The type of pole slots repeats each rate with its prescribed
multiplicity. The strict comparison is with the actual waiting-time law. -/
theorem mode_dominance_lemma {d : ℕ} (k : Fin (d+1) → ℕ)
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 < a i) (T : ℝ) (hT : 0 < T) :
    modeCDF k a T = (∫ x, (if sumLaw x < T then
      cascade _ (poleRate k a) (T-sumLaw x) else 0) ∂expVector a) ∧
    (k ≠ 0 → |modeCDF k a T| < modeCDF 0 a T) ∧
    modeCDF 0 a T = (expVector a).real {x | sumLaw x < T} ∧
    0 < modeCDF 0 a T ∧ modeCDF 0 a T < 1 := by sorry

/-- Lemma 2.8. The diagonal map has the claimed coefficients and norm
bound. An operator has the physical pairing if and only if it is J* M J. -/
theorem ellipsoid_compression_lemma {d : ℕ}
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 < a i) (T : ℝ) (hT : 0 < T) :
    ∃ M : CoeffH (Fin (d+1) → ℕ) →L[ℂ] CoeffH (Fin (d+1) → ℕ),
      (∀ x k, M x k = (modeCDF k a T : ℂ) * x k) ∧
      ‖M‖ ≤ modeCDF 0 a T ∧ modeCDF 0 a T < 1 ∧
      ∀ A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1),
        (∀ F G, (∫ x in phaseCut (fun i => (a i)⁻¹) T,
          wignerPhase F G x ∂phaseVolume (d+1)) = ⟪G,A F⟫) ↔
          A = (ContinuousLinearMap.adjoint (bargmann (d+1)).toContinuousLinearMap).comp
            (M.comp (bargmann (d+1)).toContinuousLinearMap) := by sorry

end Flandrin

namespace Flandrin
open Real Set Filter Finset MeasureTheory
open scoped ContDiff Topology
/-- The signed cutoff profile, already zero on the negative half-line when
the cutoff is supported in the required band. -/
def bulkProfile (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(2*(n:ℝ)+1) * χ (t/(2*n+1)) * radial n 1 t

/-- In the unit-rate radial coordinate the signed density is exactly
the one printed in the supplement. The two signs cancel in the product. -/
theorem bulk_profile_formula (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    radial n 1 t = (-1:ℝ)^n * Real.exp (-t) * laguerre n (2*t) ∧
    bulkProfile χ n t * radial n 1 t =
      √(2*(n:ℝ)+1) * χ (t/(2*n+1)) * (radial n 1 t)^2 := by sorry

/-- Both assertions of Supplement Lemma 2.2, uniformly for all positive
indices, with the specified zero extension and an arbitrary admissible cutoff. -/
theorem commuting_bulk_lemma (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20))
    (hp : ∀ x ∈ Icc (1/10:ℝ) (9/10), χ x = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      1/100 ≤ (∫ t : ℝ in Ioi 0, χ (t/(2*n+1)) * (radial n 1 t)^2) ∧
      (∀ t : ℝ, t < 0 → bulkProfile χ n t = 0) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ t : ℝ, |iteratedDeriv j (bulkProfile χ n) t| ≤ K := by sorry

end Flandrin

namespace WignerPaperIFixedEuler
open Real Set Polynomial MeasureTheory Finset
open scoped BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- The real reciprocal quadratic node 1/(1+t²s²). -/
def node (s t:ℝ):ℝ:=(1+t^2*s^2)⁻¹

/-- The cubic polynomial in the reciprocal quadratic node. -/
def H (u:ℝ):ℝ:=u^2*(4*u-3)

/-- The Euler differential operator t d/dt. -/
def E (f:ℝ→ℝ):ℝ→ℝ:=fun t=>t*deriv f t

/-- The weighted sum of cubic reciprocal-node evaluations, with factor two. -/
def G (p s:ι→ℝ):ℝ→ℝ:=fun t=>2*∑ i,p i*H (node (s i) t)

end WignerPaperIFixedEuler

namespace WignerPaperIFixedEuler
open Real Set Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- Paper formulation with one unspecified absolute constant.
The proof above chooses it independently of the finite type. -/
theorem fc_finite (p s:ι→ℝ) (h:ℝ) (hh:1≤h)
    (hp:∀ i,0≤p i) (hnorm:∑ i,p i=1)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ∃ j:Nat,(j:ℝ)≤20010000*h ∧
      |(E^[j]) (G p s) 1|≥Real.exp (-20010000*h^2*Real.log (2*h)) := by sorry

end WignerPaperIFixedEuler

namespace WignerPaperIFixedEuler
namespace Augmented
open Finset
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
/-- The linear row argument of the matrix b at y. -/
def rowArg (b : ι → κ → ℝ) (y : κ → ℝ) (i : ι) : ℝ :=
  ∑ k, b i k * y k

/-- The energy-weighted sum of cubes in one column, plus the scalar cubic contribution τ/4. -/
def cubicWeight (energy : ι → ℝ) (b : ι → κ → ℝ) (tau : ℝ) (j : κ) : ℝ :=
  (∑ i, energy i * (b i j)^3) + tau/4

/-- The sum of logarithms of one plus the squared row arguments. -/
def damping (b : ι → κ → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, Real.log (1+(rowArg b y i)^2)

end Augmented
end WignerPaperIFixedEuler

namespace WignerPaperIFixedEuler
namespace Augmented
open Polynomial Finset
open scoped BigOperators
/-- The one-variable phase x minus arctan x. -/
def phi (x : ℝ) : ℝ := x - Real.arctan x

end Augmented
end WignerPaperIFixedEuler

namespace WignerPaperIFixedEuler
namespace Augmented
open Finset Polynomial
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- The Kronecker delta of two coordinate indices. -/
def delta (j k : κ) : ℝ := if k=j then 1 else 0

/-- The coordinate vector y shifted by x in coordinate j. -/
def coordShift (j : κ) (y : κ → ℝ) (x : ℝ) (k : κ) : ℝ :=
  y k + delta j k * x

/-- The literal rescaled cubic Pρ. T denotes T' in the manuscript. -/
def rescaledCubic (T : κ → κ → κ → ℝ) (y : κ → ℝ) : ℝ :=
  (1/12:ℝ) * ∑ a, ∑ b, ∑ c, T a b c * y a * y b * y c

/-- The actual rescaled cubic phase plus the energy-weighted arctangent-corrected row phases. -/
def phase (T : κ → κ → κ → ℝ) (energy : ι → ℝ) (b : ι → κ → ℝ)
    (y : κ → ℝ) : ℝ :=
  rescaledCubic T y + ∑ i, energy i * phi (rowArg b y i)

/-- Three coordinate derivatives of the actual phase, evaluated at y.
The line parameter is evaluated at zero only after the three derivatives
are taken. -/
def phaseThird (T : κ → κ → κ → ℝ) (energy : ι → ℝ)
    (b : ι → κ → ℝ) (j : κ) (y : κ → ℝ) : ℝ :=
  deriv (deriv (deriv (fun x => phase T energy b (coordShift j y x)))) 0

end Augmented
end WignerPaperIFixedEuler

namespace Flandrin.FixedCount
open Matrix
open scoped Matrix
variable {d : ℕ} {ι : Type*}
/-- The real vector of separated position and momentum coordinates. -/
abbrev Phase (d : ℕ) := Fin d ⊕ Fin d → ℝ

/-- A real matrix on the separated position-momentum coordinates. -/
abbrev Quad (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ

/-- The canonical real symplectic matrix in the paper's sign convention. -/
def Jc (d : ℕ) : Quad d := -Matrix.J (Fin d) ℝ

/-- The scalar affine quadratic xᵀAx+l·x+c. -/
def affineQuad (A : Quad d) (l : Phase d) (c : ℝ) (x : Phase d) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) + l ⬝ᵥ x + c

/-- The affine gradient 2Ax+l of a symmetric quadratic. -/
def gradient (A : Quad d) (l : Phase d) (x : Phase d) : Phase d :=
  (2:ℝ) • (A *ᵥ x) + l

/-- Vanishing pairwise canonical Poisson brackets at every phase point. -/
def PoissonCommute (A : ι → Quad d) (l : ι → Phase d) : Prop :=
  ∀ i j x, gradient (A i) (l i) x ⬝ᵥ (Jc d *ᵥ gradient (A j) (l j) x) = 0

end Flandrin.FixedCount

namespace Flandrin.FixedCount
open LinearMap Submodule
/-- The real coordinate vector space of size n. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A pair of position and momentum vectors. -/
abbrev Pair (n : ℕ) := Vec n × Vec n

/-- The canonical symplectic pairing q·p′−p·q′. -/
def pairing {n : ℕ} (x y : Pair n) : ℝ := x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1

end Flandrin.FixedCount

namespace Flandrin.FixedCount
open Matrix Module
open scoped Matrix
variable {ι : Type*} [Fintype ι]
/-- Supplement Lemma 1.2 for the literal family xᵀ Aᵢ x + ℓᵢ·x + cᵢ.
PoissonCommute expands to (2 Aᵢ x + ℓᵢ)ᵀ J (2 Aⱼ x + ℓⱼ) = 0 at every x.
The matrix Jc has position-momentum block +I and momentum-position block -I. -/
theorem fc_normal {d : ℕ} (A : ι → Quad d) (l : ι → Phase d) (c : ι → ℝ)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) :
    ∃ (r n : ℕ) (S : (Pair r × Pair n) ≃ₗ[ℝ] Phase d) (t : Phase d)
      (a : ι → Vec r) (B : ι → Matrix (Fin n) (Fin n) ℝ)
      (b v : ι → Vec n) (c' : ι → ℝ),
      r + n = d ∧
      (∀ x y, S x ⬝ᵥ (Jc d *ᵥ S y) = pairing x.1 y.1 + pairing x.2 y.2) ∧
      (∀ i k, 0 ≤ a i k) ∧
      (∀ i, (B i).IsSymm ∧ (B i).PosSemidef) ∧
      (∀ i j, B j *ᵥ v i = B i *ᵥ v j ∧ v i ⬝ᵥ b j = v j ⬝ᵥ b i) ∧
      (∀ (i : ι) (x : Pair r) (q p : Vec n),
        affineQuad (A i) (l i) (c i) (t + S (x,(q,p))) =
        (∑ k, a i k * ((x.1 k)^2 + (x.2 k)^2)) +
        p ⬝ᵥ (B i *ᵥ p) + b i ⬝ᵥ p + v i ⬝ᵥ q + c' i) := by sorry

end Flandrin.FixedCount

namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory Matrix
open scoped Matrix ComplexConjugate
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]
/-- The log damping sum over oscillator rows. -/
def Z (y : ρ → ℝ) : ℝ := ∑ j, Real.log (1 + y j ^ 2)

/-- The cubic phase plus energy-weighted row terms y−arctan y. -/
def Ψ (p : ℝ) (E y : ρ → ℝ) : ℝ := p + ∑ j, E j * (y j - Real.arctan (y j))

/-- The row-wise linear forms of the coefficient family. -/
def rows (a : ρ → ι → ℝ) (t : ι → ℝ) (j : ρ) : ℝ := a j ⬝ᵥ t

/-- The doubly truncated absolute-coordinate band. -/
def cut (ε M : ι → ℝ) : Set (ι → ℝ) := {t | ∀ i, ε i ≤ |t i| ∧ |t i| ≤ M i}

/-- The actual shifted complex oscillatory multiplier with damping and signed product denominator. -/
def scalar (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ t : ι → ℝ) : ℂ :=
  exp (↑(θ ⬝ᵥ t) * I) * exp (↑(-Z (rows a t)/2) + ↑(Ψ (P t) E (rows a t)) * I) / ↑(∏ i, t i)

end Flandrin.FixedCount.Oscillator

namespace Flandrin.FixedCount
open Complex MeasureTheory Matrix Oscillator
open scoped Matrix
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]
/-- Proposition 1.3 as a hypothesis for a fixed pair of finite index sets
and a prescribed bound. The bound in the paper is exp(C m log(2 m)). -/
def ScalarEstimate (ι ρ : Type*) [Fintype ι] [Fintype ρ] (B : ℝ) : Prop :=
  ∀ (T : ι → ι → ι → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (ε M : ι → ℝ),
    (∀ i j k, T i j k = T j i k) → (∀ i j k, T i j k = T i k j) →
    (∀ i, 0 ≤ T i i i) →
    (∀ i j k, |T i j k| ≤ (T i i i * T j j j * T k k k) ^ (1/3:ℝ)) →
    (∀ j i, 0 ≤ a j i) → (∀ j, 1 ≤ E j) →
    (∀ i, 0 < ε i) → (∀ i, ε i < M i) →
    ∀ η, ‖∫ t in cut ε M, scalar
      (fun s => (∑ i, ∑ j, ∑ k, T i j k * s i * s j * s k) / 12) a E η t‖ ≤ B

end Flandrin.FixedCount

namespace Flandrin.FixedCount.Oscillator
open MeasureTheory
open scoped Matrix
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]
/-- The sum of squared entries in one coefficient column. -/
def columnSq (a : ρ → ι → ℝ) (j : ι) : ℝ := ∑ i, a i j ^ 2

end Flandrin.FixedCount.Oscillator

namespace Flandrin.FixedCount.Radial
open MeasureTheory Set Filter
variable {ι : Type*} [Fintype ι]
/-- The real coordinate box with each coordinate between −2 and 2. -/
def cube (ι : Type*) : Set (ι → ℝ) := Icc (fun _ => -2) (fun _ => 2)

end Flandrin.FixedCount.Radial

namespace Flandrin.FixedCount.Radial
open WignerPaperIFixedEuler Augmented MeasureTheory Set Filter
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
/-- The portion of that cube with small damping and small normalized third phase derivative. -/
def exceptional (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι)
    (R h u : ℝ) : Set (ι → ℝ) :=
  cube ι ∩ {y | damping b y ≤ 2*h ∧ |phaseThird T energy b j y / R^3| ≤ u}

end Flandrin.FixedCount.Radial

namespace Flandrin.FixedCount.Radial
open Real WignerPaperIFixedEuler Augmented MeasureTheory
/-- The explicit linear derivative-count budget used in the exceptional-set estimate. -/
def budget (h : ℝ) : ℝ := 20010002 * h

/-- The explicit exponentially small derivative cutoff. -/
def cutoff (h : ℝ) : ℝ := exp (-1000 * (budget h)^4)

theorem exceptional_bound {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι) {R h : ℝ}
    (hh : 1 ≤ h) (hm : (Fintype.card ι:ℝ) ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ T j j j) (hR : 0 < R)
    (hcol : cubicWeight energy b (T j j j) j = R^3) :
    volume.real (exceptional T energy b j R h (cutoff h)) ≤ exp (-h) := by sorry

end Flandrin.FixedCount.Radial

namespace Flandrin.FixedCount.Oscillation
open Real Radial
/-- The absolute numerical height threshold for the oscillatory bound. -/
def threshold : ℝ := 10000 * 20010002^4

end Flandrin.FixedCount.Oscillation

namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Radial
variable {ρ : Type*} [Fintype ρ] {m : ℕ}
theorem box_small_columns (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1)) (j : Fin (m+1))
    {R h : ℝ} (hR : 0 < R) (he : Real.log R = h^5-1)
    (hh : threshold ≤ h) (hm : (m:ℝ)+1 ≤ h)
    (hE : ∀ i, 1 ≤ energy i) (hb : ∀ i k, 0 ≤ b i k)
    (hs : ∀ k, columnSq b k ≤ (Real.exp h)^2) (htau : 0 ≤ T j j j)
    (hcol : cubicWeight energy b (T j j j) j = R^3)
    {l u : Vec (m+1)} (hl : ∀ k, u k-l k ≤ 1)
    (hx : ∀ t ∈ Icc l u, ∀ k, |t k| ∈ Icc (1:ℝ) 2) :
    ‖∫ t in Icc l u, scalar (rescaledCubic T) b energy θ t‖ ≤ 3 * Real.exp (-h) := by sorry

end Flandrin.FixedCount.Oscillation

namespace Flandrin.FixedCount.Oscillator
open MeasureTheory Set WignerPaperIFixedEuler.Augmented Oscillation Radial
/-- The fifth root of one plus the logarithm of the scale. -/
def height (R : ℝ) := (1+Real.log R) ^ (1/5:ℝ)

/-- Each coordinate box lies within a positive or negative dyadic shell. -/
def SignedBox {ι : Type*} (s l u : ι → ℝ) : Prop :=
  ∀ i, (s i ≤ l i ∧ u i ≤ 2*s i) ∨ (-(2*s i) ≤ l i ∧ u i ≤ -s i)

end Flandrin.FixedCount.Oscillator

namespace Flandrin.FixedCount.Oscillator
open MeasureTheory Set WignerPaperIFixedEuler.Augmented Oscillation Radial
variable {ρ : Type*} [Fintype ρ] {m : ℕ}
/-- Lemma 1.5. The first assertion holds at every scale, even below one.
For the decay assertion any column j with one normalized weight suffices. -/
theorem fc_box (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (a : ρ → Vec (m+1)) (θ : Vec (m+1))
    {s l u : Vec (m+1)} (hs : ∀ i, 0 < s i) (hbox : SignedBox s l u)
    (hE : ∀ i, 1 ≤ energy i) (ha : ∀ i k, 0 ≤ a i k)
    (j : Fin (m+1)) (htau : 0 ≤ T j j j)
    (hcol : columnSq a j = 1 ∨ cubicWeight energy a (T j j j) j = 1) :
    (‖∫ t in Icc l u, scalar (rescaledCubic T) a energy θ t‖ ≤ 1) ∧
    (1 ≤ s j → threshold*((m:ℝ)+1) ≤ height (s j) →
      ‖∫ t in Icc l u, scalar (rescaledCubic T) a energy θ t‖ ≤
        3 * Real.exp (-height (s j)/2)) := by sorry

end Flandrin.FixedCount.Oscillator

namespace Flandrin.FixedCount.Difference
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator Oscillation
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]
/-- The scale convention allows a column whose upper truncation is at most one
to have both weights below one. -/
structure Normal (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ) (U : ι → ℝ) : Prop where
  energy : ∀ i, 1 ≤ E i
  nonneg : ∀ i j, 0 ≤ a i j
  tau : ∀ i, 0 ≤ T i i i
  tensor : ∀ i j k, |T i j k| ≤ 4
  square : ∀ j, columnSq a j ≤ 1
  cube : ∀ j, cubicWeight E a (T j j j) j ≤ 1
  active : ∀ j, 1 < U j → columnSq a j = 1 ∨ cubicWeight E a (T j j j) j = 1

end Flandrin.FixedCount.Difference

namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator Real
open WignerPaperIFixedEuler.Augmented (rescaledCubic)
theorem normal_estimate :
    ∃ K : ℝ, ∀ (ρ : Type) [Fintype ρ] (m : ℕ)
      (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ) (a : ρ → Vec (m+1))
      (ε U θ : Vec (m+1)), Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) →
      ‖∫ y in cut ε U, scalar (rescaledCubic T) a E θ y‖ ≤
        exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by sorry

end Flandrin.FixedCount.Difference

namespace Flandrin.FixedCount
open MeasureTheory
open scoped SchwartzMap
/-- The physical L² class has a Schwartz representative. -/
def IsSchwartzWave {d : ℕ} (F : PhysicalH d) : Prop :=
  ∃ u : 𝓢(Vec d,ℂ), u.toLp 2 (volume : Measure (Vec d)) = F

end Flandrin.FixedCount

namespace Flandrin.FixedCount
open Matrix
open scoped Matrix
variable {d r n : ℕ} {ι : Type*}
/-- The Boolean combination of actual closed affine-quadratic sublevels in phase coordinates. -/
def booleanCut (A : ι → Quad d) (l : ι → Phase d) (c T : ι → ℝ)
    (φ : (ι → Bool) → Prop) : Set (PhaseX d) :=
  {x | φ (fun i => decide (affineQuad (A i) (l i) (c i) (splitP d x) ≤ T i))}

end Flandrin.FixedCount

namespace Flandrin.FixedCount
open Difference MeasureTheory Real
open scoped ComplexInnerProductSpace
theorem scalar_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (ρ : Type) [Fintype ρ],
      ScalarEstimate (Fin m) ρ (exp (C * m * log (2*(m:ℝ)))) := by sorry

theorem commuting_boolean_sublevels :
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ)
    (A : Fin m → Quad d) (l : Fin m → Phase d) (c T : Fin m → ℝ),
    (∀ i, (A i).PosSemidef) → PoissonCommute A l → ∀ φ : (Fin m → Bool) → Prop,
    ∃! L : PhysicalH d →L[ℂ] PhysicalH d,
      ‖L‖ ≤ exp (C * m * log (2*(m:ℝ))) ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in booleanCut A l c T φ, wignerPhase F G x ∂phaseVolume d) = ⟪G,L F⟫ := by sorry

end Flandrin.FixedCount

end
