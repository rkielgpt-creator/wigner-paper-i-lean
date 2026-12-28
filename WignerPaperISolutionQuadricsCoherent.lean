module
public import Mathlib
public import PacketSpace
public import Features
public import Bargmann
public import IntersectionSpectrum
public import QuadraticStatements

/-! Paper I: coherent packets, the ellipsoid compression, and large commuting-cut spectra. The exact three formation statements and two principal theorems are reproduced with their actual packet, coefficient and choice-derived definitions. The separate Solution supplies the formation proofs and every principal result from the unchanged published native proofs. -/

@[expose] public section
noncomputable section

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex MeasureTheory
open scoped ComplexConjugate
/-- Hermite generating packets for the physicists' convention. Coefficient of
z^k equals exp(-q²/2) H_k(q)/k!; no normalized-basis theorem is assumed here. -/
def hermitePacket (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)^2/2+2*z*x-z^2)

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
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

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
/-- Lebesgue measure restricted to the positive real half-line. -/
def posAxis : Measure ℝ := volume.restrict (Ioi 0)

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex MeasureTheory Set Submodule Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The product Hermite generating wave packet with complex parameters z. -/
def packetVec {d:ℕ} (z:Fin d→ℂ) := packetTensor (fun i=>hermitePacket (z i))

/-- Auxiliary comparison: the actual product generating wave lies in physical L². -/
theorem packetVec_memLp {d:ℕ} (z:Fin d→ℂ) : MemLp (packetVec z) 2 volume := _root_.Flandrin.packetVec_memLp z

/-- The physical Hilbert space of complex square-integrable waves on ℝᵈ. -/
abbrev PhysicalH (d:ℕ) := Lp ℂ 2 (volume:Measure (Fin d→ℝ))

/-- The actual L² equivalence class of the product generating packet. -/
def packetLp {d:ℕ} (z:Fin d→ℂ) : PhysicalH d := (packetVec_memLp z).toLp _

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open MeasureTheory Set Finset Real
open scoped BigOperators
/-- The degree-k Laguerre polynomial in its finite binomial expansion. -/
noncomputable def laguerre (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (-x)^j / (j.factorial : ℝ)

/-- Signed radial eigenmode marginal, parametrized by positive rate a=1/λ.
The density below is integrated over positive radii-squared only. -/
noncomputable def radial (k : ℕ) (a u : ℝ) : ℝ :=
  (-1:ℝ)^k * a * Real.exp (-(a*u)) * laguerre k (2*a*u)

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Set MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
/-- Product Lebesgue measure on the positive radial axes. -/
def radiiAxis (d : ℕ) := Measure.pi (fun _ : Fin d => posAxis)

/-- The product of the signed one-mode radial profiles. -/
def modeWeight {d : ℕ} (k : Fin d → ℕ) (a x : Fin d → ℝ) := ∏ i,radial (k i) (a i) (x i)

/-- The integral of the signed product radial profile over the sum sublevel. -/
def modeCDF {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (R : ℝ) :=
  ∫ x in {x : Fin d → ℝ | ∑ i,x i ≤ R}, modeWeight k a x ∂radiiAxis d

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex MeasureTheory ProbabilityTheory Set Finset
open scoped ComplexConjugate BigOperators
/-- Product Lebesgue measure in all position-momentum planes. -/
def phaseVolume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))

/-- The weighted sum of the squared phase-coordinate radii. -/
def quadraticWindow {d : ℕ} (rates : Fin d → ℝ) (x : Fin d → ℝ×ℝ) := ∑ i, rates i*((x i).1^2+(x i).2^2)

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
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

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators ENNReal
/-- The product Hermite generating coefficient indexed by a multi-index k. -/
def gammaCoeff {d:ℕ} (z:Fin d→ℂ) (k:Fin d→ℕ) : ℂ :=
  ∏ i,(Real.sqrt ((2:ℝ)^(k i)/(Nat.factorial (k i):ℝ)):ℂ)*(z i)^(k i)

/-- Auxiliary comparison: the actual generating coefficient sequence is square summable. -/
theorem gamma_mem {d:ℕ} (z:Fin d→ℂ) :
    Memℓp (gammaCoeff z) 2 := _root_.Flandrin.gamma_mem z

/-- The complex square-summable coefficient space indexed by multi-indices. -/
abbrev FockH (d:ℕ) := lp (fun _:Fin d→ℕ=>ℂ) 2

/-- The actual square-summable generating coefficient vector. -/
def feature {d:ℕ} (z:Fin d→ℂ) : FockH d := ⟨gammaCoeff z,gamma_mem z⟩

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex MeasureTheory Finset
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
/-- The unnormalised coherent packet Gram mass (√π)ᵈ. -/
def gramMass (d:ℕ) : ℝ := (Real.sqrt Real.pi)^d

/-- The coefficient vector scaled by the square root of the Gram mass. -/
def scaledFeature {d:ℕ} (z:Fin d→ℂ) := (Real.sqrt (gramMass d):ℂ) • feature z

/-- Auxiliary comparison: the actual coherent-packet Gram isometry exists with its prescribed values. -/
theorem exists_bargmann (d:ℕ) : ∃T:PhysicalH d→ₗᵢ[ℂ]FockH d,∀z,T (packetLp z)=scaledFeature z := _root_.Flandrin.exists_bargmann d

/-- The isometry carrying every actual generating packet to its scaled coefficient vector, chosen from the stated existence theorem. -/
def bargmann (d:ℕ) := Classical.choose (exists_bargmann d)

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Complex Filter
open scoped ENNReal BigOperators
/-- The complex square-summable coefficient Hilbert space on an index type. -/
abbrev CoeffH (ι:Type*) := lp (fun _:ι=>ℂ) 2

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
/-- The closed weighted quadratic sublevel in phase coordinates. -/
def phaseCut {d:ℕ} (rates:Fin d→ℝ) (R:ℝ) : Set (Fin d→ℝ×ℝ) := {x|quadraticWindow rates x≤R}

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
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

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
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

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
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
        (∫ x in ⋂ v ∈ S, phaseCut v R, wignerPhase f g x ∂phaseVolume d) = ⟪g, A f⟫ := by
  exact _root_.Flandrin.commuting_cut_spectrum d hd M δ hδ

end WignerPaperIPalomar.QuadricsCoherent

namespace WignerPaperIPalomar.QuadricsCoherent
open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace Topology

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
            (M.comp (bargmann (d+1)).toContinuousLinearMap) := by
  have hB : bargmann (d+1) = _root_.Flandrin.bargmann (d+1) := by rfl
  rw [hB]
  exact _root_.Flandrin.ellipsoid_compression_lemma a ha T hT

end WignerPaperIPalomar.QuadricsCoherent

end
