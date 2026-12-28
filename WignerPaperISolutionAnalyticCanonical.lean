module
public import Mathlib
public import WignerSupplementLineChartOperator
public import WignerSupplementPhysicalWeyl
public import Rotation

/-!
# Sharp Wigner bounds: canonical analytic supplement, Sections 5.1 and 5.2
Compared statements use the original analytic group germs, dyadic kernels, actual calibrated physical lift,
and literal Weyl pairing, in a descriptive canonical namespace. Calibration existence is an explicit supporting target.
-/

@[expose] public section
noncomputable section
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators

/-- The physical complex Hilbert space L² of real d-dimensional coordinate space with Lebesgue measure. -/
abbrev PhysicalH (d:ℕ) := Lp ℂ 2 (volume:Measure (Fin d→ℝ))

end WignerPaperIPalomar.Analytic.Flandrin

namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Finset Filter

/-- The dyadic scale r2⁻ʲ for a real base r; positivity is imposed separately when needed. -/
def scale (r : ℝ) (j : ℕ) : ℝ := r * (1/2:ℝ)^j

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
section
open MeasureTheory Set Function
open scoped InnerProductSpace Interval ComplexConjugate
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The angular-frequency modulation character t ↦ exp(i a t) with real frequency a. -/
noncomputable def shiftCharacterDot (a t : ℝ) : ℂ :=
  Complex.exp (((a*t:ℝ):ℂ)*Complex.I)

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
end
namespace WignerPaperIPalomar.Analytic.Flandrin
open Matrix
open scoped Matrix

/-- Phase-space indices: the position and momentum copies of Fin d. -/
abbrev JIx (d:ℕ) := Fin d ⊕ Fin d

/-- The real bilinear matrix pairing xᵀ Q y. -/
def qdot {n:Type*} [Fintype n] (Q:Matrix n n ℝ) (x y:n→ℝ) := x ⬝ᵥ Q *ᵥ y

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open LinearMap Submodule

/-- The real coordinate vector space of dimension n. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

end WignerPaperIPalomar.Analytic.Flandrin.FixedCount
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate

/-- The physicists' Gaussian Hermite generating packet exp(−x²/2 + 2zx − z²). -/
def hermitePacket (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)^2/2+2*z*x-z^2)

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate

/-- Conjugating a packet conjugates its complex generating parameter. -/
theorem conj_hermitePacket (z : ℂ) (x : ℝ) : conj (hermitePacket z x) = hermitePacket (conj z) x := by
  have htwo : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  unfold hermitePacket
  refine (Complex.exp_conj (-(x:ℂ)^2/2+2*z*x-z^2)).symm.trans (congrArg Complex.exp ?_)
  simp [htwo]

/-- The two-packet product is the displayed complex Gaussian with negative real quadratic coefficient. -/
theorem packetTimes (z w : ℂ) (x : ℝ) : hermitePacket z x * conj (hermitePacket w x) =
    Complex.exp ((-1:ℂ)*(x:ℂ)^2+(2*(z+conj w))*x+(-z^2-(conj w)^2)) := by
  rw [conj_hermitePacket]
  unfold hermitePacket
  rw [←Complex.exp_add]
  congr 1
  ring

/-- The product of one generating packet and the conjugate of another is Lebesgue integrable. -/
theorem packets_overlap_integrable (z w : ℂ) :
    Integrable (fun x => hermitePacket z x * conj (hermitePacket w x)) := by
  simp_rw [packetTimes]
  apply integrable_cexp_quadratic'
  norm_num

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators

/-- The coordinatewise product of a finite family of one-dimensional packets. -/
def packetTensor {n : ℕ} (f : Fin n → ℝ → ℂ) (x : Fin n → ℝ) : ℂ := ∏ i, f i (x i)

/-- The cross-Wigner transform with angular frequencies, factor (2π)⁻ⁿ, and position shifts q ± u/2. -/
def wignerN {n : ℕ} (f g : (Fin n → ℝ) → ℂ) (q p : Fin n → ℝ) : ℂ :=
    (1/(2*(Real.pi:ℂ)))^n * ∫ u : Fin n → ℝ,
      Complex.exp (∑ i, -(I*(u i)*(p i))) *
      f (fun i => q i+u i/2) * conj (g (fun i => q i-u i/2))
      ∂Measure.pi (fun _ : Fin n => (volume:Measure ℝ))

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators

/-- The d-dimensional tensor product of the one-dimensional Hermite generating packets. -/
def packetVec {d:ℕ} (z:Fin d→ℂ) := packetTensor (fun i=>hermitePacket (z i))

set_option maxHeartbeats 1200000 in
/-- Every tensor generating packet belongs to the actual Lebesgue L² space. -/
theorem packetVec_memLp {d:ℕ} (z:Fin d→ℂ) : MemLp (packetVec z) 2 volume := by
  have hC : Continuous (packetVec z) := by unfold packetVec packetTensor hermitePacket; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
  have hI (i:Fin d) : Integrable (fun x=>‖hermitePacket (z i) x‖^2) := by
    have h := (packets_overlap_integrable (z i) (z i)).norm
    have heq (x : ℝ) :
        ‖hermitePacket (z i) x * conj (hermitePacket (z i) x)‖ =
          ‖hermitePacket (z i) x‖^2 :=
      (Complex.norm_mul (hermitePacket (z i) x) (conj (hermitePacket (z i) x))).trans
        ((congrArg (fun a : ℝ => ‖hermitePacket (z i) x‖ * a)
          (Complex.norm_conj (hermitePacket (z i) x))).trans (pow_two ‖hermitePacket (z i) x‖).symm)
    exact Eq.mp (congrArg (fun f : ℝ → ℝ => Integrable f volume) (funext heq)) h
  have ht : Integrable (fun x:Fin d→ℝ=>∏ i,‖hermitePacket (z i) (x i)‖^2) volume :=
    Integrable.fintype_prod (μ:=fun _:Fin d=>(volume:Measure ℝ)) (f:=fun (i:Fin d) (x:ℝ)=>‖hermitePacket (z i) x‖^2) hI
  simpa only [packetVec,packetTensor,norm_prod,Finset.prod_pow] using ht

/-- The actual L² equivalence class of a tensor generating packet, using its proved integrability. -/
def packetLp {d:ℕ} (z:Fin d→ℂ) : PhysicalH d := (packetVec_memLp z).toLp _

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory Matrix
open scoped ComplexInnerProductSpace Matrix

/-- The position and momentum coordinate index type used by covariance matrices. -/
abbrev IndexP (d:ℕ) := (Fin d) ⊕ (Fin d)

/-- The cross-Wigner transform evaluated at the position and momentum blocks of a phase-space vector. -/
def wg {d:ℕ} (F G:PhysicalH d) (x:IndexP d→ℝ) := wignerN F G (x ∘ Sum.inl) (x ∘ Sum.inr)

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate BigOperators

/-- Phase space as a position-momentum pair for each of the d signal coordinates. -/
abbrev PhaseX (d:ℕ) := Fin d→ℝ×ℝ

/-- Extract the position vector from a phase-space point. -/
def qCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).1

/-- Extract the momentum vector from a phase-space point. -/
def pCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).2

/-- The actual cross-Wigner transform of physical L² vectors at a phase-space point. -/
def wignerPhase {d:ℕ} (F G:PhysicalH d) (x:PhaseX d) := wignerN F G (qCoord x) (pCoord x)

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open Complex MeasureTheory ProbabilityTheory Set Finset
open scoped ComplexConjugate BigOperators

/-- The product of Lebesgue measures in all position-momentum planes. -/
def phaseVolume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin
open MeasureTheory Matrix
open scoped Matrix

/-- The real linear equivalence from paired phase-space coordinates to position and momentum blocks. -/
def splitP (d:ℕ) : PhaseX d≃ₗ[ℝ]((Fin d⊕Fin d)→ℝ) where
  toFun x := Sum.elim (fun i=>(x i).1) (fun i=>(x i).2)
  invFun x i := (x (Sum.inl i),x (Sum.inr i))
  left_inv x := by ext i <;> rfl
  right_inv x := by ext i; cases i <;> rfl
  map_add' x y := by ext i; cases i <;> rfl
  map_smul' a x := by ext i; cases i <;> rfl

end WignerPaperIPalomar.Analytic.Flandrin
namespace WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open MeasureTheory
open scoped SchwartzMap

/-- A physical Hilbert vector is a Schwartz wave if it is represented by an actual Schwartz function. -/
def IsSchwartzWave {d : ℕ} (F : PhysicalH d) : Prop :=
  ∃ u : 𝓢(Vec d,ℂ), u.toLp 2 (volume : Measure (Vec d)) = F

end WignerPaperIPalomar.Analytic.Flandrin.FixedCount
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped ComplexInnerProductSpace
variable {d : ℕ} {hd : 0 < d} {c C K : ℝ}
  {b : (Fin d → ℕ) → ℝ}

/-- A metaplectic-type lift is a complex linear isometric equivalence of the actual physical Hilbert space. -/
abbrev Lift (d : ℕ) := PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix

/-- A real phase-space vector indexed by the two blocks JIx d. -/
abbrev Phase (d : ℕ) := JIx d → ℝ

/-- A real matrix on the position and momentum coordinate blocks. -/
abbrev Mat (d : ℕ) := Matrix (JIx d) (JIx d) ℝ

/-- Exact covariance: applying U to both Wigner inputs equals evaluation at the transformed point Mx. -/
def Covers (U : Lift d) (M : Mat d) : Prop :=
  ∀ F G x, wg (U F) (U G) x = wg F G (M *ᵥ x)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Matrix MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open scoped Matrix ComplexInnerProductSpace
variable {d : ℕ} {Q : Matrix (JIx d) (JIx d) ℝ}

/-- The paper's real symplectic matrix convention with blocks 0, I, −I, 0. -/
def paperJ (d : ℕ) : Matrix (JIx d) (JIx d) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix

/-- The Cayley expression (I − JL)⁻¹(I + JL) of a quadratic matrix L. -/
def cayley (L : Mat d) := (1 - paperJ d * L)⁻¹ * (1 + paperJ d * L)

/-- The linear combination xP + yQ of the two quadratic matrices. -/
def mix (P Q : Mat d) (x y : ℝ) := x • P + y • Q

/-- The Cayley transform of the two-coordinate quadratic combination. -/
def coeffC (P Q : Mat d) (x y : ℝ) := cayley (mix P Q x y)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix

/-- The complex d-dimensional parameter space for the generating Gaussian packets. -/
abbrev Params (d : ℕ) := Fin d → ℂ

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix

/-- The explicit dimension-d constant in the Gaussian cross-Wigner formula. -/
def carrier (d : ℕ) :=
  ((1/(2*(π:ℂ))) * (((π:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)))^d

/-- The explicit complex exponent of the cross-Wigner generating-packet formula in phase-space coordinates. -/
def packetExp (z w : Params d) (x : Phase d) :=
  ∑ i, (-(x (.inl i):ℂ)^2-(x (.inr i):ℂ)^2+
    2*((x (.inl i):ℂ)-I*x (.inr i))*z i+2*((x (.inl i):ℂ)+I*x (.inr i))*conj (w i)-
      2*z i*conj (w i))

/-- The Gaussian cross-Wigner expression obtained from its exact carrier and exponent. -/
def wave (z w : Params d) (x : Phase d) := carrier d * Complex.exp (packetExp z w x)

/-- The quadratic oscillatory symbol exp(−i xᵀ L x). -/
def phaseFactor (L : Mat d) (x : Phase d) :=
  Complex.exp (-I*(qdot L x x:ℂ))

/-- The integral of the quadratic oscillatory symbol times the Gaussian cross-Wigner expression. -/
def element (L : Mat d) (z w : Params d) := ∫ x, phaseFactor L x * wave z w x

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}

/-- The Hilbert matrix coefficient of U from the packet with parameter z to the packet with parameter w. -/
def matrixElement (U : Lift d) (z w : Params d) := ⟪packetLp w,U (packetLp z)⟫

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix
variable {L : Mat d}

/-- The calibration amplitude √|det(I + JL)|. -/
def factor (L : Mat d) := Real.sqrt |(1 + paperJ d * L).det|

/-- Calibration requires symmetry and regular determinant, exact inverse-Cayley covariance, and the literal Gaussian matrix-element identity. -/
structure Calibrated (L : Mat d) (U : Lift d) : Prop where
  symmetric : L.IsSymm
  regular : IsUnit (1-paperJ d * L).det
  cov : Covers U (cayley L)⁻¹
  packet : ∀ z w, (factor L:ℂ) * element L z w = matrixElement U z w

/-- A symmetric quadratic with regular Cayley denominator admits an actual calibrated physical lift. -/
theorem calibrated_exists (hl : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det) :
    ∃ U : Lift d, Calibrated L U := by
  obtain ⟨U, hU⟩ := _root_.Flandrin.Graph.calibrated_exists (L := L) hl hi
  exact ⟨U, ⟨hU.symmetric, hU.regular, hU.cov, hU.packet⟩⟩

/-- The calibrated lift chosen from the existence theorem on its regular symmetric locus, and the identity elsewhere. -/
def physical (L : Mat d) : Lift d :=
  open Classical in if h : L.IsSymm ∧ IsUnit (1-paperJ d * L).det then
    (calibrated_exists h.1 h.2).choose else LinearIsometryEquiv.refl ℂ _

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV MeasureTheory Set

/-- A family of physical isometric equivalences indexed by two real variables. -/
abbrev LocalFamily (d : ℕ) := ℝ → ℝ → (PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter Matrix Metric Set NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d} {P Q : Mat d}

/-- The actual calibrated physical lift of xP + yQ in the original two coordinates. -/
def physicalPair (P Q : Mat d) : LocalFamily d :=
  fun x y => physical (mix P Q x y)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.InverseCutoff
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV WignerPaperIPalomar.Analytic.Flandrin.Graph WignerPaperIPalomar.Analytic.Flandrin.FixedCount MeasureTheory Complex Set
open scoped Real Topology ComplexInnerProductSpace

/-- One normalized modulated dyadic leg δ⁻¹ ψ(x/δ) exp(i a x); no oddness hypothesis is built into it. -/
def scaledOddLegDot (ψ : ℝ → ℂ) (a δ x : ℝ) : ℂ :=
  (δ:ℂ)⁻¹ * ψ (x/δ) * shiftCharacterDot a x

end WignerPaperIPalomar.Analytic.Flandrin.InverseCutoff
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory WignerPaperIPalomar.Analytic.Wigner.SupplementPV WignerPaperIPalomar.Analytic.Flandrin.InverseCutoff
open scoped Topology Matrix.Norms.Operator Real
variable {d : ℕ} {P Q : Mat d} {r A B : ℝ}

/-- The bounded complex linear map underlying the actual physical pair lift at the given point. -/
def localPhysical (P Q : Mat d) (p : ℝ × ℝ) : PhysicalH d →L[ℂ] PhysicalH d :=
  (physicalPair P Q p.1 p.2).toContinuousLinearEquiv.toContinuousLinearMap

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Set
open scoped Matrix Topology ContDiff

/-- The quadratic matrix at the local parameter point, p₁P + p₂Q. -/
def graphLocalQuadraticDot {d : ℕ} (P Q : Mat d) (p : ℝ × ℝ) : Mat d :=
  p.1 • P + p.2 • Q

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Complex MeasureTheory Filter Metric WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ}
open scoped Matrix SchwartzMap
open WignerPaperIPalomar.Analytic.Flandrin.FixedCount Set

/-- The quadratic oscillatory symbol on paired phase-space coordinates. -/
def totalSymbol (L : Mat d) (x : PhaseX d) := phaseFactor L (splitP d x)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open MeasureTheory Complex Set WignerPaperIPalomar.Analytic.Flandrin WignerPaperIPalomar.Analytic.Flandrin.Graph WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open scoped Matrix SchwartzMap ComplexInnerProductSpace

/-- The literal Weyl pairing of the quadratic oscillatory symbol with the cross-Wigner transform, integrated over phase space. -/
def localGraphWeylCoefficientDot {d : ℕ} (P Q : Mat d)
    (p : ℝ × ℝ) (u v : PhysicalH d) : ℂ :=
  ∫ x : PhaseX d, totalSymbol (graphLocalQuadraticDot P Q p) x *
    wignerPhase u v x ∂phaseVolume d

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV MeasureTheory Set

/-- The two natural scale indices for an ordered dyadic pair. -/
abbrev MaskIndex := ℕ × ℕ

/-- A point of a finitely selected mask, together with two real normalized coordinates. -/
abbrev MaskPoint (s : Finset MaskIndex) := ↥s × (ℝ × ℝ)

/-- Counting measure on the selected mask pairs times the two-coordinate Lebesgue measure. -/
def maskMeasure (s : Finset MaskIndex) : Measure (MaskPoint s) :=
  Measure.count.prod (volume.prod volume)

/-- Convert normalized coordinates to physical scales r2⁻ⁱ and r2⁻ⁱ⁻ˡ. -/
def maskArgs (r : ℝ) (p : MaskIndex) (z : ℝ × ℝ) : ℝ × ℝ :=
  (scale r p.1*z.1,scale (scale r p.1) p.2*z.2)

/-- The product of the two selected bump evaluations and their actual scaled modulation characters. -/
def maskWeight (ψ χ : MaskIndex → ℝ → ℂ) (a b r : ℝ) (p : MaskIndex)
    (z : ℝ × ℝ) : ℂ :=
  (χ p z.2 * shiftCharacterDot (b*scale (scale r p.1) p.2) z.2) *
    (ψ p z.1 * shiftCharacterDot (a*scale r p.1) z.1)

/-- The mask weight on the counting-times-Lebesgue parameter space. -/
def maskKernel (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (z : MaskPoint s) := maskWeight ψ χ a b r z.1 z.2

/-- Evaluate the group-valued geometry at the physical coordinates attached to a mask point. -/
def maskMap {G : Type*} (s : Finset MaskIndex) (g : ℝ × ℝ → G)
    (r : ℝ) (z : MaskPoint s) := g (maskArgs r z.1 z.2)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
variable {G P H ι : Type*}
variable [MeasurableSpace G] [MeasurableSpace P]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable [Countable ι]

/-- The extended nonnegative integral of the square norm, with the specified measure. -/
noncomputable def localL2MassDot {A E : Type*} [MeasurableSpace A] [Norm E]
    (ν : Measure A) (F : A → E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂ν

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
end
section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
variable {G P H ι : Type*}
variable [MeasurableSpace G] [MeasurableSpace P]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable [Countable ι]
variable [Mul G]

/-- The scalar integral operator sending f at h to the K-weighted integral of f(h g(p)). -/
noncomputable def localScalarTranslationDot (ν : Measure P)
    (g : P → G) (K : P → ℂ) (f : G → ℂ) : G → ℂ :=
  fun h => ∫ p, K p*f (h*g p) ∂ν

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
end
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV MeasureTheory Set
open scoped ENNReal
variable {G : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} {P r : ℝ} {ψ χ : MaskIndex → ℝ → ℂ} {s : Finset MaskIndex}
variable [Mul G]

/-- The scalar L² mass estimate on output window S for measurable tests supported in input window T, with multiplier C². -/
def ScalarMaskEstimate (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r C : ℝ) : Prop :=
  ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
    localL2MassDot (μ.restrict T) f ≠ ∞ →
    localL2MassDot (μ.restrict S) (localScalarTranslationDot (maskMeasure s)
      (maskMap s g r) (maskKernel s ψ χ a b r) f) ≤
        ENNReal.ofReal (C^2) * localL2MassDot (μ.restrict T) f

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open MeasureTheory Set WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff ENNReal

/-- A smooth mean-zero annulus-supported bump with all iterated derivative suprema bounded by the given budget. -/
structure PaperDyadicBumpDot (J : ℕ → ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  annulus : ∀ t : ℝ, ¬ ((1:ℝ)/2 ≤ |t| ∧ |t| ≤ 2) → ψ t = 0
  cancel : (∫ t, ψ t) = 0
  jets : ∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n ψ t‖ ≤ J n

/-- A single positive radius and window-translation condition, followed by uniform scalar bounds for every ordered finite dyadic mask and modulation. -/
def GeneralOrderedProductScalarInputDot {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧
    (∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r₀ → |z.2| ≤ 2*r₀ → h*g z ∈ T) ∧
    ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, ScalarMaskEstimate μ S T g s ψ χ a b r C

/-- The original one-coordinate profile: amplitude multiplied by the finite normalized dyadic sum and its common modulation character. -/
def generalLineProfileDot (r : ℝ) (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (a : ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  A t * (∑ i ∈ s, (scale r i : ℂ)⁻¹ * ψ i (t / scale r i)) *
    shiftCharacterDot a t

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open WignerPaperIPalomar.Analytic.Flandrin.Graph WignerPaperIPalomar.Analytic.Flandrin.InverseCutoff MeasureTheory Set
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- The original two-coordinate array kernel: sum over the chosen pairs of two inversely scaled, modulated dyadic legs. -/
def paperOriginalArrayKernelDot (s : Finset MaskIndex) (r a b : ℝ)
    (ψ χ : MaskIndex → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ q ∈ s, scaledOddLegDot (ψ q) a (scale r q.1) p.1 *
    scaledOddLegDot (χ q) b (scale r q.2) p.2

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ}

/-- The actual real symplectic matrix subgroup with its subtype topology. -/
abbrev SpGroup (d : ℕ) := ↥(Matrix.symplecticGroup (Fin d) ℝ)

/-- The symplectic subgroup is closed under the literal continuous matrix equation defining it. -/
theorem sp_closed (d : ℕ) : Topology.IsClosedEmbedding (Subtype.val : SpGroup d → Mat d) := by
  apply IsClosed.isClosedEmbedding_subtypeVal
  change IsClosed {A : Mat d | A * J (Fin d) ℝ * Aᵀ = J (Fin d) ℝ}
  exact isClosed_eq ((continuous_id.mul continuous_const).mul continuous_id.matrix_transpose)
    continuous_const

/-- The Borel measurable structure on the actual symplectic subgroup. -/
scoped instance spBorel (d : ℕ) : MeasurableSpace (SpGroup d) := borel _

/-- The measurable structure of the symplectic subgroup is its Borel structure. -/
scoped instance spBorelSpace (d : ℕ) : BorelSpace (SpGroup d) := ⟨rfl⟩

/-- The symplectic subgroup inherits second countability from its finite-dimensional real matrix space. -/
scoped instance spCountable (d : ℕ) : SecondCountableTopology (SpGroup d) := by
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (JIx d → JIx d → ℝ))
  exact (sp_closed d).isEmbedding.secondCountableTopology

/-- The symplectic subgroup inherits local compactness as a closed subspace of its matrix space. -/
scoped instance spLocallyCompact (d : ℕ) : LocallyCompactSpace (SpGroup d) := by
  let : LocallyCompactSpace (Mat d) :=
    Function.locallyCompactSpace_of_finite (ι := JIx d) (Y := JIx d → ℝ)
  exact (sp_closed d).locallyCompactSpace

/-- The actual topological group structure, using the symplectic inverse formula to establish continuity of inversion. -/
scoped instance spTopological (d : ℕ) : IsTopologicalGroup (SpGroup d) where
  continuous_inv := by
    have h : Continuous (fun S : SpGroup d => -J (Fin d) ℝ * S.valᵀ * J (Fin d) ℝ) :=
      (continuous_const.mul continuous_subtypeVal.matrix_transpose).mul continuous_const
    exact h.subtype_mk (fun S => (S⁻¹).property)

/-- The group window given by the closed ambient operator-norm matrix ball about the identity. -/
def spWindow (d : ℕ) (ρ : ℝ) : Set (SpGroup d) := Subtype.val ⁻¹' closedBall 1 ρ

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

/-- The real matrix exponential has identity strict derivative at the zero matrix. -/
theorem matrix_exp_deriv (d : ℕ) :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) 0 :=
  hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat d)

/-- The local inverse of the actual matrix exponential at zero, obtained through its strict derivative. -/
def localLog : Mat d → Mat d :=
  (matrix_exp_deriv d).localInverse _ _ _

/-- The local half-curve formed by exponentiating half the logarithm of the axis Cayley curve. -/
def halfCayley (Q : Mat d) (y : ℝ) :=
  exp ((1/2 : ℝ) • localLog (coeffC Q Q y 0))

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

/-- The symmetric matrix product with the actual half-Cayley curve on both sides of the first axis. -/
def comparisonC (P Q : Mat d) (x y : ℝ) :=
  halfCayley Q y * coeffC P Q x 0 * halfCayley Q y

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {ρ : ℝ}

/-- The total symplectic-group-valued map that returns its argument on the symplectic locus and the identity elsewhere. -/
def spImage (S : Mat d) : SpGroup d := by
  classical
  exact if h : S ∈ Matrix.symplecticGroup (Fin d) ℝ then ⟨S,h⟩ else 1

/-- The actual group image of the symmetric matrix comparison product. -/
def comparisonG (P Q : Mat d) (z : ℝ × ℝ) := spImage (comparisonC P Q z.1 z.2)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator ENNReal
variable {d : ℕ} {P Q : Mat d} {ρ : ℝ}

/-- The scalar estimate with the actual symplectic Haar measure, same closed group window, and symmetric comparison geometry. -/
def SpScalarMask (P Q : Mat d) (ρ : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r L : ℝ) : Prop :=
  ScalarMaskEstimate Measure.haar (spWindow d ρ) (spWindow d ρ) (comparisonG P Q)
    s ψ χ a b r L

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV Matrix MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Operator

/-- Uniform scalar estimates for all finite dyadic masks and modulations after choosing a fixed positive radius and symplectic window. -/
def GeneralSpScalarInputDot {d : ℕ} (P Q : Mat d) : Prop :=
  ∃ ρ r₀ : ℝ, 0 < ρ ∧ 0 < r₀ ∧
    ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, SpScalarMask P Q ρ s ψ χ a b r C

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV Filter NormedSpace Matrix MeasureTheory
open scoped Matrix.Norms.Operator Topology ENNReal
variable {d : ℕ}

/-- The uniform scalar-mask proposition for an arbitrary fixed pair of windows and an ordered two-coordinate group map. -/
def GeneralOrderedScalarEstimateDot {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
    (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
    (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
    ∀ a b : ℝ, ScalarMaskEstimate μ S T g s ψ χ a b r C

/-- The scalar principle for arbitrary analytic symplectic matrix germs and their symmetric products on genuine Haar windows. -/
def GeneralSymplecticProductScalarPrincipleDot (d : ℕ) : Prop :=
  ∀ X Y : ℝ → Mat d,
    AnalyticAt ℝ X 0 → AnalyticAt ℝ Y 0 → X 0 = 1 → Y 0 = 1 →
    (∀ᶠ x in 𝓝 (0:ℝ), X x ∈ Matrix.symplecticGroup (Fin d) ℝ) →
    (∀ᶠ y in 𝓝 (0:ℝ), Y y ∈ Matrix.symplecticGroup (Fin d) ℝ) →
    ∃ ρ : ℝ, 0 < ρ ∧
      GeneralOrderedScalarEstimateDot Measure.haar (spWindow d ρ) (spWindow d ρ)
        (fun p : ℝ × ℝ => spImage (Y p.2 * X p.1 * Y p.2))

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open WignerPaperIPalomar.Analytic.Flandrin.Graph MeasureTheory Set Filter Metric
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuine local chart at the identity, with analytic local-coordinate multiplication and inversion in a finite-dimensional real normed space. -/
structure PaperLocalAnalyticGroupChartDot (G E : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  chart : OpenPartialHomeomorph G E
  one_mem : (1:G) ∈ chart.source
  chart_one : chart 1 = 0
  mul_analytic : AnalyticAt ℝ
    (fun p : E × E => chart (chart.symm p.1 * chart.symm p.2)) 0
  inv_analytic : AnalyticAt ℝ (fun x : E => chart ((chart.symm x)⁻¹)) 0

/-- A continuous group-valued representative through the identity with analytic chart germ at zero. -/
structure PaperAnalyticGroupCurveDot
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) : Prop where
  identity : g 0 = 1
  continuous : Continuous g
  analytic : AnalyticAt ℝ (fun t => C.chart (g t)) 0

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open WignerPaperIPalomar.Analytic.Flandrin.Graph MeasureTheory Set Filter Metric
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]

/-- Measurability and finite Haar masses on S and T, with nonzero mass on S; no inclusion condition is built in. -/
structure PaperHaarWindowsDot (μ : Measure G) (S T : Set G) : Prop where
  measurableS : MeasurableSet S
  measurableT : MeasurableSet T
  nonzeroS : μ S ≠ 0
  finiteS : μ S ≠ (⊤ : ENNReal)
  finiteT : μ T ≠ (⊤ : ENNReal)

/-- The scalar two-order principle on genuine Haar windows for symmetric products of arbitrary analytic group curves through the identity. -/
def GeneralAnalyticGroupProductScalarPrincipleDot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) : Prop :=
  μ.IsHaarMeasure →
  ∀ X Y : ℝ → G, PaperAnalyticGroupCurveDot C X → PaperAnalyticGroupCurveDot C Y →
    let g := fun p : ℝ × ℝ => Y p.2 * X p.1 * Y p.2
    ∃ S T S' T' : Set G,
      PaperHaarWindowsDot μ S T ∧ PaperHaarWindowsDot μ S' T' ∧
      GeneralOrderedProductScalarInputDot μ S T g ∧
      GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap)

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric
open scoped Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A curve through the identity, with analytic chart germ at zero and eventual membership in the actual chart source. -/
structure PaperAnalyticGroupCurveGerm
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) : Prop where
  identity : g 0 = 1
  analytic : AnalyticAt ℝ (fun t => C.chart (g t)) 0
  chartLocal : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ C.chart.source

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped Topology
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A family of identity-based curves with jointly analytic chart germs and actual chart-source neighborhoods at every parameter point of K. -/
structure PaperAnalyticGroupFamilyGerm
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X → ℝ → G) : Prop where
  identity : ∀ u ∈ K, g u 0 = 1
  analytic : ∀ u ∈ K, AnalyticAt ℝ (fun p : X × ℝ => C.chart (g p.1 p.2)) (u,0)
  chartLocal : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:ℝ)), g p.1 p.2 ∈ C.chart.source

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV

namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open MeasureTheory Set Filter Metric WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology

/-- Transport the same analytic local chart, retaining its actual map and four chart laws. -/
private def toNativeChart {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : PaperLocalAnalyticGroupChartDot G E) :
    _root_.Wigner.SupplementPV.PaperLocalAnalyticGroupChartDot G E :=
  ⟨C.chart, C.one_mem, C.chart_one, C.mul_analytic, C.inv_analytic⟩

private theorem nativeBump_iff (J : ℕ → ℝ) (ψ : ℝ → ℂ) :
    _root_.Wigner.SupplementPV.PaperDyadicBumpDot J ψ ↔ PaperDyadicBumpDot J ψ := by
  constructor <;> intro h <;> exact ⟨h.smooth, h.annulus, h.cancel, h.jets⟩

private theorem nativeHaarWindows_iff {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (S T : Set G) :
    _root_.Wigner.SupplementPV.PaperHaarWindowsDot μ S T ↔ PaperHaarWindowsDot μ S T := by
  constructor <;> intro h <;>
    exact ⟨h.measurableS, h.measurableT, h.nonzeroS, h.finiteS, h.finiteT⟩

section
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem nativeCurve_iff (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) :
    _root_.Wigner.SupplementPV.PaperAnalyticGroupCurveDot (toNativeChart C) g ↔
      PaperAnalyticGroupCurveDot C g := by
  constructor <;> intro h <;> exact ⟨h.identity, h.continuous, h.analytic⟩

private theorem nativeCurveGerm_iff (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) :
    _root_.Wigner.SupplementPV.PaperAnalyticGroupCurveGerm (toNativeChart C) g ↔
      PaperAnalyticGroupCurveGerm C g := by
  constructor <;> intro h <;> exact ⟨h.identity, h.analytic, h.chartLocal⟩

private theorem nativeFamilyGerm_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X → ℝ → G) :
    _root_.Wigner.SupplementPV.PaperAnalyticGroupFamilyGerm (toNativeChart C) K g ↔
      PaperAnalyticGroupFamilyGerm C K g := by
  constructor <;> intro h <;> exact ⟨h.identity, h.analytic, h.chartLocal⟩
end

private theorem nativeArrayKernel_eq (s : Finset MaskIndex) (r a b : ℝ)
    (ψ χ : MaskIndex → ℝ → ℂ) (p : ℝ × ℝ) :
    _root_.Wigner.SupplementPV.paperOriginalArrayKernelDot s r a b ψ χ p =
      paperOriginalArrayKernelDot s r a b ψ χ p := rfl

private theorem nativeLineProfile_eq (r : ℝ) (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (a : ℝ) (A : ℝ → ℂ) (t : ℝ) :
    _root_.Wigner.SupplementPV.generalLineProfileDot r s ψ a A t =
      generalLineProfileDot r s ψ a A t := rfl

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV

namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open MeasureTheory Set Matrix WignerPaperIPalomar.Analytic.Wigner.SupplementPV WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open scoped ComplexInnerProductSpace Matrix.Norms.Operator Topology ENNReal

/-- The scalar comparison keeps the same measure, masks, kernels, and both windows. -/
private theorem nativeScalarMaskEstimate_iff {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r C : ℝ) :
    _root_.Flandrin.Graph.ScalarMaskEstimate μ S T g s ψ χ a b r C ↔
      ScalarMaskEstimate μ S T g s ψ χ a b r C := by
  rfl

private theorem nativeSpScalarMask_iff {d : ℕ} (P Q : Mat d) (ρ : ℝ)
    (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ) (a b r L : ℝ) :
    _root_.Flandrin.Graph.SpScalarMask P Q ρ s ψ χ a b r L ↔
      SpScalarMask P Q ρ s ψ χ a b r L := by
  rfl

private theorem nativeGeneralSpScalarInput_iff {d : ℕ} (P Q : Mat d) :
    _root_.Flandrin.Graph.GeneralSpScalarInputDot P Q ↔ GeneralSpScalarInputDot P Q := by
  simp only [_root_.Flandrin.Graph.GeneralSpScalarInputDot, GeneralSpScalarInputDot,
    WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeBump_iff, nativeSpScalarMask_iff]

private theorem nativeOrderedScalarEstimate_iff {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) :
    _root_.Flandrin.Graph.GeneralOrderedScalarEstimateDot μ S T g ↔
      GeneralOrderedScalarEstimateDot μ S T g := by
  simp only [_root_.Flandrin.Graph.GeneralOrderedScalarEstimateDot, GeneralOrderedScalarEstimateDot,
    WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeBump_iff, nativeScalarMaskEstimate_iff]

private theorem nativeSymplecticPrinciple_iff (d : ℕ) :
    _root_.Flandrin.Graph.GeneralSymplecticProductScalarPrincipleDot d ↔
      GeneralSymplecticProductScalarPrincipleDot d := by
  simp only [_root_.Flandrin.Graph.GeneralSymplecticProductScalarPrincipleDot,
    GeneralSymplecticProductScalarPrincipleDot, nativeOrderedScalarEstimate_iff] <;> rfl

private theorem nativePacketLp_eq {d : ℕ} (z : Params d) :
    _root_.Flandrin.packetLp z = packetLp z := rfl

private theorem nativeMatrixElement_eq {d : ℕ} (U : Lift d) (z w : Params d) :
    _root_.Flandrin.Graph.matrixElement U z w = matrixElement U z w := by
  simp only [_root_.Flandrin.Graph.matrixElement, matrixElement, nativePacketLp_eq]

/-- The two calibrated choices agree by the actual density of the Gaussian packet span. -/
private theorem physical_eq_native {d : ℕ} (L : Mat d) :
    physical L = _root_.Flandrin.Graph.physical L := by
  classical
  by_cases h : L.IsSymm ∧ IsUnit (1 - paperJ d * L).det
  · have hc : Calibrated L (physical L) := by
      unfold physical
      rw [dif_pos h]
      exact (calibrated_exists h.1 h.2).choose_spec
    have hn := _root_.Flandrin.Graph.physical_calibrated (L := L) h.1 h.2
    let A : _root_.Flandrin.PhysicalH d →L[ℂ] _root_.Flandrin.PhysicalH d :=
      ContinuousLinearMap.id ℂ _
    let B : _root_.Flandrin.PhysicalH d →L[ℂ] _root_.Flandrin.PhysicalH d :=
      (physical L).toContinuousLinearEquiv.toContinuousLinearMap
    let D : _root_.Flandrin.PhysicalH d →L[ℂ] _root_.Flandrin.PhysicalH d :=
      (_root_.Flandrin.Graph.physical L).toContinuousLinearEquiv.toContinuousLinearMap
    have hpk (z w : Fin d → ℂ) :
        ⟪A (_root_.Flandrin.packetLp w), B (_root_.Flandrin.packetLp z)⟫ =
          ⟪A (_root_.Flandrin.packetLp w), D (_root_.Flandrin.packetLp z)⟫ := by
      change _root_.Flandrin.Graph.matrixElement (physical L) z w =
        _root_.Flandrin.Graph.matrixElement (_root_.Flandrin.Graph.physical L) z w
      calc
        _root_.Flandrin.Graph.matrixElement (physical L) z w =
            matrixElement (physical L) z w := nativeMatrixElement_eq (physical L) z w
        _ = (factor L : ℂ) * element L z w := (hc.packet z w).symm
        _ = (_root_.Flandrin.Graph.factor L : ℂ) * _root_.Flandrin.Graph.element L z w := rfl
        _ = _root_.Flandrin.Graph.matrixElement (_root_.Flandrin.Graph.physical L) z w :=
          hn.packet z w
    have hAll := _root_.Flandrin.packet_bipair_ext A B A D hpk
    apply LinearIsometryEquiv.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    exact hAll u v
  · have hn : ¬ (L.IsSymm ∧ IsUnit (1 - _root_.Flandrin.Graph.paperJ d * L).det) := h
    simp only [physical, _root_.Flandrin.Graph.physical, dif_neg h, dif_neg hn]

private theorem nativeLocalPhysical_eq {d : ℕ} (P Q : Mat d) (p : ℝ × ℝ) :
    _root_.Flandrin.Graph.localPhysical P Q p = localPhysical P Q p := by
  simp only [_root_.Flandrin.Graph.localPhysical, localPhysical,
    _root_.Flandrin.Graph.physicalPair, physicalPair, physical_eq_native] <;> rfl

private theorem nativeWeylCoefficient_eq {d : ℕ} (P Q : Mat d)
    (p : ℝ × ℝ) (u v : PhysicalH d) :
    _root_.Wigner.SupplementPV.localGraphWeylCoefficientDot P Q p u v =
      localGraphWeylCoefficientDot P Q p u v := rfl

private theorem nativeSchwartzWave_iff {d : ℕ} (u : PhysicalH d) :
    _root_.Flandrin.FixedCount.IsSchwartzWave u ↔ IsSchwartzWave u := by
  rfl

private theorem nativePaperJ_eq (d : ℕ) : _root_.Flandrin.Graph.paperJ d = paperJ d := rfl

private theorem nativeMix_eq {d : ℕ} (P Q : Mat d) (x y : ℝ) :
    _root_.Flandrin.Graph.mix P Q x y = mix P Q x y := rfl

end WignerPaperIPalomar.Analytic.Flandrin.Graph

namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open MeasureTheory Set Filter Metric WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology

private theorem nativeOrderedProductInput_iff {G : Type*} [MeasurableSpace G] [Mul G]
    (μ : Measure G) (S T : Set G) (g : ℝ × ℝ → G) :
    _root_.Wigner.SupplementPV.GeneralOrderedProductScalarInputDot μ S T g ↔
      GeneralOrderedProductScalarInputDot μ S T g := by
  simp only [_root_.Wigner.SupplementPV.GeneralOrderedProductScalarInputDot,
    GeneralOrderedProductScalarInputDot, nativeBump_iff,
    WignerPaperIPalomar.Analytic.Flandrin.Graph.nativeScalarMaskEstimate_iff]

private theorem nativeAnalyticScalarPrinciple_iff {G E : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) :
    _root_.Wigner.SupplementPV.GeneralAnalyticGroupProductScalarPrincipleDot (toNativeChart C) μ ↔
      GeneralAnalyticGroupProductScalarPrincipleDot C μ := by
  simp only [_root_.Wigner.SupplementPV.GeneralAnalyticGroupProductScalarPrincipleDot,
    GeneralAnalyticGroupProductScalarPrincipleDot,
    nativeCurve_iff, nativeHaarWindows_iff, nativeOrderedProductInput_iff]

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV

namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The analytic local square-root branch at identity satisfies both square and inverse laws on neighborhoods. -/
theorem paper_group_square_root (C : PaperLocalAnalyticGroupChartDot G E) :
    ∃ S : G → G, S 1 = 1 ∧
      AnalyticAt ℝ (fun x => C.chart (S (C.chart.symm x))) 0 ∧
      (∀ᶠ h in 𝓝 (1:G), ContinuousAt S h) ∧
      (∀ᶠ h in 𝓝 (1:G), S h * S h = h) ∧
      (∀ᶠ h in 𝓝 (1:G), S (h*h) = h) := by
  exact _root_.Wigner.SupplementPV.paper_group_square_root (toNativeChart C)

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every continuous representative of an analytic identity-based curve has an analytic local half-curve on a positive interval. -/
theorem paper_curve_half (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G)
    (hg : PaperAnalyticGroupCurveDot C g) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ R : ℝ, 0 < R ∧ ∀ t, |t| ≤ R → Y t * Y t = g t := by
  simpa only [nativeCurve_iff] using
    (_root_.Wigner.SupplementPV.paper_curve_half (toNativeChart C) g
      ((nativeCurve_iff C g).2 hg))

/-- Two identity-based curves continuous at zero whose squares agree nearby also agree as germs. -/
theorem paper_curve_half_unique (C : PaperLocalAnalyticGroupChartDot G E) (Y Z : ℝ → G)
    (hY : ContinuousAt Y 0) (hZ : ContinuousAt Z 0) (hY0 : Y 0 = 1) (hZ0 : Z 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, Y t * Y t = Z t * Z t) : Y =ᶠ[𝓝 0] Z := by
  exact _root_.Wigner.SupplementPV.paper_curve_half_unique (toNativeChart C) Y Z hY hZ hY0 hZ0 h

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conditional Haar-scalar transfer: the two actual curves give a local half-curve and uniform vector-integral estimates. -/
theorem paper_symmetric_product_with_half
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot C μ)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveDot C g₁)
    (h₂ : PaperAnalyticGroupCurveDot C g₂) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  simpa only [nativeCurve_iff, nativeBump_iff, nativeArrayKernel_eq] using
    (_root_.Wigner.SupplementPV.paper_symmetric_product_with_half (toNativeChart C) μ hμ
      ((nativeAnalyticScalarPrinciple_iff C μ).2 hScalar) π hmul hπ g₁ g₂
      ((nativeCurve_iff C g₁).2 h₁) ((nativeCurve_iff C g₂).2 h₂))

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement 5.1: a global continuous unitary action gives bounded operators for all finite two-variable dyadic profiles with smooth amplitude. -/
theorem supplement51_product_chart_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveGerm C g₁)
    (h₂ : PaperAnalyticGroupCurveGerm C g₂) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, ∃ T : H →L[ℂ] H,
        (∀ u, Integrable (fun p : ℝ × ℝ =>
          paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
          T u = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) ∧
        ‖T‖ ≤ M := by
  simpa only [nativeCurve_iff, nativeBump_iff, nativeArrayKernel_eq] using
    (_root_.Wigner.SupplementPV.supplement51_product_chart_operator (toNativeChart C)
      π hmul hπ g₁ g₂ ((nativeCurveGerm_iff C g₁).2 h₁)
      ((nativeCurveGerm_iff C g₂).2 h₂))

/-- Supplement 5.1: the same two-coordinate operator bound for a local unitary action and amplitude smooth on a ball. -/
theorem supplement51_product_chart_local_unitary_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveGerm C g₁)
    (h₂ : PaperAnalyticGroupCurveGerm C g₂) (D : ℝ) (hD : 0 < D) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ → g p ∈ U) ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ A (Metric.ball 0 D) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ a b : ℝ, ∃ T : H →L[ℂ] H,
        (∀ u, Integrable (fun p : ℝ × ℝ =>
          paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
          T u = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) ∧
        ‖T‖ ≤ M := by
  simpa only [nativeCurve_iff, nativeBump_iff, nativeArrayKernel_eq] using
    (_root_.Wigner.SupplementPV.supplement51_product_chart_local_unitary_operator
      (toNativeChart C) U hU π hmul hπ g₁ g₂ ((nativeCurveGerm_iff C g₁).2 h₁)
      ((nativeCurveGerm_iff C g₂).2 h₂) D hD)

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Wigner.SupplementPV
open Set Filter Metric MeasureTheory WignerPaperIPalomar.Analytic.Flandrin.Graph
open scoped ContDiff Topology
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℝ X]

/-- Supplement 5.1: a compact family of analytic curve germs gives uniform one-coordinate bounds for a local unitary action and locally smooth amplitude. -/
theorem supplement51_line_chart_local_unitary_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ u ∈ K, ∀ t, |t| ≤ 2*r₀ → g u t ∈ U) ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ a : ℝ, ∃ T : H →L[ℂ] H,
        (∀ v, Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
          T v = ∫ t : ℝ, generalLineProfileDot r s ψ a (A u) t • π (g u t) v) ∧
        ‖T‖ ≤ M := by
  simpa only [nativeBump_iff, nativeLineProfile_eq] using
    (_root_.Wigner.SupplementPV.supplement51_line_chart_local_unitary_operator
      (toNativeChart C) U hU π hmul hπ K hK g A
      ((nativeFamilyGerm_iff C K g).2 hg) hA)

/-- Supplement 5.1: the corresponding uniform one-coordinate bounded operators for a global continuous unitary action. -/
theorem supplement51_line_chart_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ a : ℝ, ∃ T : H →L[ℂ] H,
        (∀ v, Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
          T v = ∫ t : ℝ, generalLineProfileDot r s ψ a (A u) t • π (g u t) v) ∧
        ‖T‖ ≤ M := by
  simpa only [nativeBump_iff, nativeLineProfile_eq] using
    (_root_.Wigner.SupplementPV.supplement51_line_chart_operator
      (toNativeChart C) π hmul hπ K hK g A ((nativeFamilyGerm_iff C K g).2 hg) hA)

end WignerPaperIPalomar.Analytic.Wigner.SupplementPV
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open WignerPaperIPalomar.Analytic.Wigner.SupplementPV MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Operator

/-- The genuine symplectic group satisfies the displayed scalar principle for symmetric products of analytic germs. -/
theorem symplectic_product_scalar (d : ℕ) :
    GeneralSymplecticProductScalarPrincipleDot d := by
  exact (nativeSymplecticPrinciple_iff d).1 (_root_.Flandrin.Graph.symplectic_product_scalar d)

/-- The exact symplectic scalar comparison holds in both matrix orders. -/
theorem both_sp_comparisons {d : ℕ} {P Q : Mat d} (hp : P.IsSymm) (hq : Q.IsSymm) :
    GeneralSpScalarInputDot P Q ∧ GeneralSpScalarInputDot Q P := by
  obtain ⟨hPQ, hQP⟩ := _root_.Flandrin.Graph.both_sp_comparisons hp hq
  exact ⟨(nativeGeneralSpScalarInput_iff P Q).1 hPQ,
    (nativeGeneralSpScalarInput_iff Q P).1 hQP⟩

/-- Supplement 5.2: arbitrary positive definite quadratic matrices give uniform physical operator bounds for every smooth amplitude and finite mask. -/
theorem supplement52_physical_original {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M := by
  simpa only [WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeBump_iff,
    WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeArrayKernel_eq, nativeLocalPhysical_eq] using
    (_root_.Flandrin.Graph.supplement52_physical_original hd hp hq)

/-- Supplement 5.2: the physical operator conclusion holds when the amplitude is smooth only on a neighborhood of the origin. -/
theorem supplement52_physical_local_amplitude {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (A : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hA : ContDiffOn ℝ ∞ A (Metric.ball (0:ℝ × ℝ) R)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M := by
  simpa only [WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeBump_iff,
    WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeArrayKernel_eq, nativeLocalPhysical_eq] using
    (_root_.Flandrin.Graph.supplement52_physical_local_amplitude hd hp hq A R hR hA)

end WignerPaperIPalomar.Analytic.Flandrin.Graph
namespace WignerPaperIPalomar.Analytic.Flandrin.Graph
open MeasureTheory WignerPaperIPalomar.Analytic.Wigner.SupplementPV WignerPaperIPalomar.Analytic.Flandrin.FixedCount
open scoped ContDiff ComplexInnerProductSpace

/-- On a fixed positive square, the literal Weyl coefficient is the physical matrix coefficient times the smooth inverse square-root determinant amplitude. -/
theorem physical_weyl_coefficient_square {d : ℕ} {P Q : Mat d}
    (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∃ R : ℝ, 0 < R ∧ ∃ m : ℝ × ℝ → ℂ, ContDiff ℝ ∞ m ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ 2*R → |p.2| ≤ 2*R →
      let D := (1 + paperJ d * mix P Q p.1 p.2).det
      0 < D ∧ m p = (Real.sqrt D : ℂ)⁻¹ ∧
      ∀ u v : PhysicalH d, IsSchwartzWave u → IsSchwartzWave v →
        localGraphWeylCoefficientDot P Q p u v = m p * ⟪v, localPhysical P Q p u⟫ := by
  simpa only [nativeWeylCoefficient_eq, nativeLocalPhysical_eq, nativeSchwartzWave_iff,
    nativePaperJ_eq, nativeMix_eq] using (_root_.Flandrin.Graph.physical_weyl_coefficient_square hp hq)

/-- Supplement 5.2: one bounded operator realizes all literal integrated Weyl pairings of Schwartz-wave inputs, uniformly over finite masks. -/
theorem supplement52_physical_weyl {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          ‖F‖ ≤ M ∧ ∀ u v : PhysicalH d, IsSchwartzWave u → IsSchwartzWave v →
            Integrable (fun p : ℝ × ℝ => paperOriginalArrayKernelDot s r a b ψ χ p *
              (A p * localGraphWeylCoefficientDot P Q p u v)) volume ∧
            ⟪v, F u⟫ = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p *
              (A p * localGraphWeylCoefficientDot P Q p u v) := by
  simpa only [WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeBump_iff,
    WignerPaperIPalomar.Analytic.Wigner.SupplementPV.nativeArrayKernel_eq, nativeWeylCoefficient_eq,
    nativeSchwartzWave_iff] using (_root_.Flandrin.Graph.supplement52_physical_weyl hd hp hq)

end WignerPaperIPalomar.Analytic.Flandrin.Graph

end
