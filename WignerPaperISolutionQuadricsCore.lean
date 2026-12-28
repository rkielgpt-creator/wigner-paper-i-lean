module
public import WignerPaperIPalomarQuadricsCoreDefinitions
public import Mass
public import UnitEllipsoid
public import FixedDimensionSharpness
public import OrderedClocks
public import QuadraticStatements
public import BulkStatement
public import FixedEulerFinalDot
public import FixedCountNormal
public import FixedCountSampleScale
public import FixedCountSmallColumns
public import FixedCountBoxEstimate
public import FixedCountEstimate
public import FixedCountConclusion

/-! Exact proof transports from the published Paper I development. The independently elaborated canonical definitions are imported first, before the unchanged native proofs. All original hypotheses, quantifiers and conclusions are preserved; nominal proposition structures are transported by their actual fields. -/

@[expose] public section
noncomputable section

namespace WignerPaperIPalomar.Quadrics
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
theorem vacuumMass_tendsto_one {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) :
    Tendsto (vacuumMass a) atTop (𝓝 1) := by
  exact _root_.Flandrin.vacuumMass_tendsto_one a ha

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics
open MeasureTheory Matrix Set
open scoped Matrix ComplexConjugate ComplexInnerProductSpace
variable {d : ℕ}

/-- Theorem 1.1 for every choice of Williamson coordinates in the paper.
The exponential rates can repeat and may be in any order. -/
theorem unit_ellipsoid_of_frame
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R)
    (r : Fin (d+1) → ℝ) (hr : ∀ i, 0 < r i)
    (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (hS : S ∈ symplecticGroup (Fin (d+1)) ℝ) (hQ : Q = Sᵀ * frameDiag r * S) :
    ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by
  rcases _root_.Flandrin.unit_ellipsoid_of_frame (d := d) Q m R hR r hr S hS hQ with ⟨A, g, h⟩
  exact ⟨A, g, ⟨h.compact, h.pairing, h.unique, h.selfadjoint,
    h.diagonal_real, h.probability, h.positive, h.strict, h.unit, h.eigenvector,
    h.profile, h.phase_unique, h.attainers, h.mass, h.signed_max,
    h.absolute_max, h.absolute_unique⟩⟩

/-- Bare matrix version, including existence of the symplectic frame. -/
theorem unit_ellipsoid_of_posDef
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ (r : Fin (d+1) → ℝ) (S : Matrix (JIx (d+1)) (JIx (d+1)) ℝ),
      (∀ i, 0 < r i) ∧ S ∈ symplecticGroup (Fin (d+1)) ℝ ∧
      Q = Sᵀ * frameDiag r * S ∧ ∃ A g, UnitEllipsoid (centeredCut Q m R) r R S m A g := by
  rcases _root_.Flandrin.unit_ellipsoid_of_posDef (d := d) Q hQ m R hR with
    ⟨r, S, hr, hS, hframe, A, g, h⟩
  exact ⟨r, S, hr, hS, hframe, A, g, ⟨h.compact, h.pairing, h.unique,
    h.selfadjoint, h.diagonal_real, h.probability, h.positive, h.strict, h.unit,
    h.eigenvector, h.profile, h.phase_unique, h.attainers, h.mass, h.signed_max,
    h.absolute_max, h.absolute_unique⟩⟩

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics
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
      IsSelfAdjoint A ∧ -1 ≤ A ∧ A ≤ 1 ∧ ‖A‖ ≤ 1 := by
  exact _root_.Flandrin.psd_unique_bounded_extension Q hQ l c

/-- Every real bound below one fails for a compact ellipsoid in the
prescribed dimension. The actual signed unit-state mass attains the norm. -/
theorem ellipsoid_class_sharp_fixed_dimension
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (b : ℝ) (hb : b < 1) :
    ∃ (R : ℝ) (A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1)) (g : PhysicalH (d+1)),
      0 < R ∧ IsCompact (centeredCut Q m R) ∧ IsSelfAdjoint A ∧ b < ‖A‖ ∧ ‖A‖ < 1 ∧
      (∀ F G, (∫ x in centeredCut Q m R, wignerPhase F G x ∂phaseVolume (d+1)) = ⟪G, A F⟫) ∧
      ‖g‖ = 1 ∧
      (∫ x in centeredCut Q m R, wignerPhase g g x ∂phaseVolume (d+1)) = (‖A‖ : ℂ) := by
  exact _root_.Flandrin.ellipsoid_class_sharp_fixed_dimension Q hQ m b hb

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics
open MeasureTheory
variable {n : ℕ}
/-- All row factors included, with the printed convention i < j. -/
theorem ordered_chamber_normalization (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    (∫ x in chamber n, chamberDet a x ∂orthant n) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (a i - a j) / (a i + a j) := by
  exact _root_.Flandrin.ordered_chamber_normalization a ha hd

theorem ordered_clock_density (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) :
    chamberProduct a ≠ 0 ∧
    IntegrableOn (fun x => chamberDet a x / chamberProduct a) (chamber n) (orthant n) ∧
    (∀ x ∈ chamber n, 0 < chamberDet a x / chamberProduct a) ∧
    (∫ x in chamber n, chamberDet a x / chamberProduct a ∂orthant n) = 1 := by
  exact _root_.Flandrin.ordered_clock_density a ha hd

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics
open MeasureTheory Set Filter
open scoped ComplexInnerProductSpace Topology
/-- All three conclusions of Proposition 2.3, including coalescing poles. -/
theorem allpass_proposition {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∀ t : ℝ, 0 ≤ t → |cascade n a t| ≤ 1) ∧
    (0 < n → ∀ᶠ t in 𝓝[>] (0:ℝ), |cascade n a t| < 1) ∧
    ∀ s : ℝ, 0 < s →
      s * (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) * cascade n a t) =
        ∏ i, (a i-s)/(a i+s) := by
  exact _root_.Flandrin.allpass_proposition a ha

/-- Agreement with the sign convention of the labeled clocks. -/
theorem clock_orientation_sign {n : ℕ} (x : Fin n → ℝ) :
    orientation (List.ofFn x) =
      ∏ i, ∏ j ∈ Finset.Ioi i, Real.sign (x i - x j) := by
  exact _root_.Flandrin.clock_orientation_sign x

/-- Lemma 2.4. Labels are indexed from zero. The map i.succAbove skips
the deleted label and retains the original order of the remaining clocks. -/
theorem clock_deletion_lemma {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 < s) :
    Zparity a t = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (1-Real.exp (-(a i*t))) * Zclock (a ∘ i.succAbove) ∧
    Zclock (Fin.cons s a) = (-1:ℝ)^(n+1) * Zclock a +
      2 * ∑ i, (-1:ℝ)^i.val * (a i/(s+a i)) * Zclock (a ∘ i.succAbove) ∧
    (Function.Injective a →
      Zclock a = ∏ i, ∏ j ∈ Finset.Ioi i, (a j - a i)/(a j + a i)) := by
  exact _root_.Flandrin.clock_deletion_lemma a ha t s ht hs

theorem clock_deletion_empty (a : Fin 0 → ℝ) (t s : ℝ) (hs : 0 < s) :
    Zparity a t = 1 ∧ Zclock (Fin.cons s a) = 1 ∧ Zclock a = 1 := by
  exact _root_.Flandrin.clock_deletion_empty a t s hs

/-- The final expectation identity in Lemma 2.5, with no restriction on t. -/
theorem ordered_parity_ratio {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (t : ℝ) :
    (∫ x in chamber n, (∏ j, Real.sign (t - x j)) *
      (chamberDet a x / chamberProduct a) ∂orthant n) = Zparity a t / Zclock a := by
  exact _root_.Flandrin.ordered_parity_ratio a ha hd t

/-- Lemma 2.7. The type of pole slots repeats each rate with its prescribed
multiplicity. The strict comparison is with the actual waiting-time law. -/
theorem mode_dominance_lemma {d : ℕ} (k : Fin (d+1) → ℕ)
    (a : Fin (d+1) → ℝ) (ha : ∀ i, 0 < a i) (T : ℝ) (hT : 0 < T) :
    modeCDF k a T = (∫ x, (if sumLaw x < T then
      cascade _ (poleRate k a) (T-sumLaw x) else 0) ∂expVector a) ∧
    (k ≠ 0 → |modeCDF k a T| < modeCDF 0 a T) ∧
    modeCDF 0 a T = (expVector a).real {x | sumLaw x < T} ∧
    0 < modeCDF 0 a T ∧ modeCDF 0 a T < 1 := by
  exact _root_.Flandrin.mode_dominance_lemma k a ha T hT

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics
open Real Set Filter Finset MeasureTheory
open scoped ContDiff Topology

/-- In the unit-rate radial coordinate the signed density is exactly
the one printed in the supplement. The two signs cancel in the product. -/
theorem bulk_profile_formula (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    radial n 1 t = (-1:ℝ)^n * Real.exp (-t) * laguerre n (2*t) ∧
    bulkProfile χ n t * radial n 1 t =
      √(2*(n:ℝ)+1) * χ (t/(2*n+1)) * (radial n 1 t)^2 := by
  exact _root_.Flandrin.bulk_profile_formula χ n t

/-- Both assertions of Supplement Lemma 2.2, uniformly for all positive
indices, with the specified zero extension and an arbitrary admissible cutoff. -/
theorem commuting_bulk_lemma (χ : ℝ → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hs : Function.support χ ⊆ Icc (1/20:ℝ) (19/20))
    (hp : ∀ x ∈ Icc (1/10:ℝ) (9/10), χ x = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      1/100 ≤ (∫ t : ℝ in Ioi 0, χ (t/(2*n+1)) * (radial n 1 t)^2) ∧
      (∀ t : ℝ, t < 0 → bulkProfile χ n t = 0) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ t : ℝ, |iteratedDeriv j (bulkProfile χ n) t| ≤ K := by
  exact _root_.Flandrin.commuting_bulk_lemma χ hc hb hs hp

end WignerPaperIPalomar.Quadrics

namespace WignerPaperIPalomar.Quadrics.FixedEuler
open Real Set Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- Paper formulation with one unspecified absolute constant.
The proof above chooses it independently of the finite type. -/
theorem fc_finite (p s:ι→ℝ) (h:ℝ) (hh:1≤h)
    (hp:∀ i,0≤p i) (hnorm:∑ i,p i=1)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ∃ j:Nat,(j:ℝ)≤20010000*h ∧
      |(E^[j]) (G p s) 1|≥Real.exp (-20010000*h^2*Real.log (2*h)) := by
  exact _root_.WignerPaperIFixedEuler.fc_finite p s h hh hp hnorm hs

end WignerPaperIPalomar.Quadrics.FixedEuler

namespace WignerPaperIPalomar.Quadrics.FixedCount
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
        p ⬝ᵥ (B i *ᵥ p) + b i ⬝ᵥ p + v i ⬝ᵥ q + c' i) := by
  exact _root_.Flandrin.FixedCount.fc_normal A l c ha hb

end WignerPaperIPalomar.Quadrics.FixedCount

namespace WignerPaperIPalomar.Quadrics.FixedCount.Radial
open Real WignerPaperIPalomar.Quadrics.FixedEuler Augmented MeasureTheory

theorem exceptional_bound {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ) (j : ι) {R h : ℝ}
    (hh : 1 ≤ h) (hm : (Fintype.card ι:ℝ) ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ T j j j) (hR : 0 < R)
    (hcol : cubicWeight energy b (T j j j) j = R^3) :
    volume.real (exceptional T energy b j R h (cutoff h)) ≤ exp (-h) := by
  exact _root_.Flandrin.FixedCount.Radial.exceptional_bound T energy b j hh hm hE hb htau hR hcol

end WignerPaperIPalomar.Quadrics.FixedCount.Radial

namespace WignerPaperIPalomar.Quadrics.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIPalomar.Quadrics.FixedEuler Augmented Oscillator Radial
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
    ‖∫ t in Icc l u, scalar (rescaledCubic T) b energy θ t‖ ≤ 3 * Real.exp (-h) := by
  exact _root_.Flandrin.FixedCount.Oscillation.box_small_columns T energy b θ j hR he hh hm hE hb hs htau hcol hl hx

end WignerPaperIPalomar.Quadrics.FixedCount.Oscillation

namespace WignerPaperIPalomar.Quadrics.FixedCount.Oscillator
open MeasureTheory Set WignerPaperIPalomar.Quadrics.FixedEuler.Augmented Oscillation Radial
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
        3 * Real.exp (-height (s j)/2)) := by
  exact _root_.Flandrin.FixedCount.Oscillator.fc_box T energy a θ hs hbox hE ha j htau hcol

end WignerPaperIPalomar.Quadrics.FixedCount.Oscillator

namespace WignerPaperIPalomar.Quadrics.FixedCount.Difference
open Set MeasureTheory Oscillator Real
open WignerPaperIPalomar.Quadrics.FixedEuler.Augmented (rescaledCubic)
theorem normal_estimate :
    ∃ K : ℝ, ∀ (ρ : Type) [Fintype ρ] (m : ℕ)
      (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ) (a : ρ → Vec (m+1))
      (ε U θ : Vec (m+1)), Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) →
      ‖∫ y in cut ε U, scalar (rescaledCubic T) a E θ y‖ ≤
        exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by
  rcases _root_.Flandrin.FixedCount.Difference.normal_estimate with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro ρ instρ m T E a ε U θ hN hε hU
  exact hK ρ m T E a ε U θ
    ⟨hN.energy, hN.nonneg, hN.tau, hN.tensor, hN.square, hN.cube, hN.active⟩ hε hU

end WignerPaperIPalomar.Quadrics.FixedCount.Difference

namespace WignerPaperIPalomar.Quadrics.FixedCount
open Difference MeasureTheory Real
open scoped ComplexInnerProductSpace
theorem scalar_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (ρ : Type) [Fintype ρ],
      ScalarEstimate (Fin m) ρ (exp (C * m * log (2*(m:ℝ)))) := by
  exact _root_.Flandrin.FixedCount.scalar_estimate

theorem commuting_boolean_sublevels :
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ)
    (A : Fin m → Quad d) (l : Fin m → Phase d) (c T : Fin m → ℝ),
    (∀ i, (A i).PosSemidef) → PoissonCommute A l → ∀ φ : (Fin m → Bool) → Prop,
    ∃! L : PhysicalH d →L[ℂ] PhysicalH d,
      ‖L‖ ≤ exp (C * m * log (2*(m:ℝ))) ∧ IsSelfAdjoint L ∧
      ∀ F G, IsSchwartzWave F → IsSchwartzWave G →
        (∫ x in booleanCut A l c T φ, wignerPhase F G x ∂phaseVolume d) = ⟪G,L F⟫ := by
  exact _root_.Flandrin.FixedCount.commuting_boolean_sublevels

end WignerPaperIPalomar.Quadrics.FixedCount

end
