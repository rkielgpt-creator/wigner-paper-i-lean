module
public import WignerSupplementOddOrderedMasksDot
public import WignerSupplementSeparatedAuthorBumpsDot

@[expose] public section

/-! Literal compatibility with the already checked author's
rectangular normalized profile-vector representation. An ordered
mask (i,l) uses absolute indices (i,i+l). On the support, the
smooth global family agrees with the actual calibrated physical
family. The exact bounded operator constructed earlier therefore
has the author's actual vector-integral values. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology BigOperators

def absoluteOrderIndexDot (p : MaskIndex) : MaskIndex := (p.1,p.1+p.2)

def absoluteOrderedMaskDot (s : Finset MaskIndex) : Finset MaskIndex :=
  s.image absoluteOrderIndexDot

theorem absoluteOrderIndex_injective_dot : Function.Injective absoluteOrderIndexDot := by
  intro p q he
  unfold absoluteOrderIndexDot at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (by omega)

theorem orderedMaskWeight_eq_author_dot (ψ χ : ℕ → ℝ → ℂ)
    (a b r : ℝ) (p : MaskIndex) (z : ℝ × ℝ) :
    maskWeight (orderedProfileLeftDot ψ) (orderedProfileRightDot χ) a b r p z =
      separatedAuthorBumpDot ψ a r p.1 z.1 *
        separatedAuthorBumpDot χ b r (p.1+p.2) z.2 := by
  unfold maskWeight orderedProfileLeftDot orderedProfileRightDot separatedAuthorBumpDot
  rw [orderedScale_eq_dot]
  ring

theorem separatedAuthorBump_support_of_local_dot {ψ : ℕ → ℝ → ℂ} {A : ℝ}
    (hψ : ∀ i, LocalBump (ψ i) A) (a r : ℝ) (i : ℕ) :
    ∀ t, t ∉ separatedBumpIntervalDot → separatedAuthorBumpDot ψ a r i t = 0 := by
  intro t ht
  unfold separatedAuthorBumpDot
  rw [(hψ i).support t ht,zero_mul]

/-- The nested normalized productPiece is exactly the full
two-coordinate Bochner integral on the normalized mask variables.
The integrand is absolutely integrable from the actual compact
profiles and strong continuity of the isometric family. -/
theorem orderedBandPiece_full_integral_dot {d : ℕ}
    (U : LocalFamily d) (ψ χ : MaskIndex → ℝ → ℂ) (A a b r : ℝ)
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (p : MaskIndex) (hψ : LocalBump (ψ p) A) (hχ : LocalBump (χ p) A)
    (v : PhysicalH d) :
    bandPiece U v ψ χ a b r p =
      ∫ z : ℝ × ℝ, maskWeight ψ χ a b r p z •
        U (maskArgs r p z).1 (maskArgs r p z).2 v := by
  have hg : Measurable (maskArgs r p) := by unfold maskArgs; fun_prop
  have hi : Integrable (fun z : ℝ × ℝ =>
      maskWeight ψ χ a b r p z • U (maskArgs r p z).1 (maskArgs r p z).2 v)
      (volume.prod volume) :=
    orbit_integrable (fun z : ℝ × ℝ => U z.1 z.2) hU hg
      (maskWeight_integrable hψ hχ a b r) v
  rw [Measure.volume_eq_prod,integral_prod_symm _ hi]
  unfold bandPiece scaledPiece productPiece axisPiece
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  unfold maskWeight maskArgs
  rw [smul_smul]

/-- Exact compatibility for one ordered piece and the author's
absolute-index rectangle integral. Outside either compact
profile support both terms are zero, so no equality of the
global extension and actual physical graph is needed there. -/
theorem orderedBandPiece_eq_authorBox_dot {d : ℕ}
    (U : LocalFamily d) (V : (ℝ × ℝ) → (PhysicalH d →L[ℂ] PhysicalH d))
    (ψ χ : ℕ → ℝ → ℂ) (A a b r : ℝ) (hr : 0 < r)
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hV : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
      ∀ v, U p.1 p.2 v = V p v)
    (hψ : ∀ i, LocalBump (ψ i) A) (hχ : ∀ i, LocalBump (χ i) A)
    (p : MaskIndex) (v : PhysicalH d) :
    bandPiece U v (orderedProfileLeftDot ψ) (orderedProfileRightDot χ) a b r p =
      separatedScaledBoxDot (fun x y => V (x,y) v)
        (separatedAuthorBumpDot ψ a r p.1)
        (separatedAuthorBumpDot χ b r (p.1+p.2))
        (separatedDyadicScaleDot r p.1)
        (separatedDyadicScaleDot r (p.1+p.2)) := by
  rw [orderedBandPiece_full_integral_dot U _ _ A a b r hU p
    (orderedProfileLeft_local_dot hψ p) (orderedProfileRight_local_dot hχ p) v,
    separatedScaledBox_full_integral_dot _ _ _ _ _
      (separatedAuthorBump_support_of_local_dot hψ a r p.1)
      (separatedAuthorBump_support_of_local_dot hχ b r (p.1+p.2)),
    separatedDyadicScale_author_eq_dot,separatedDyadicScale_author_eq_dot,
    ← orderedScale_eq_dot r p.1 p.2]
  apply integral_congr_ae
  filter_upwards with z
  rw [← orderedMaskWeight_eq_author_dot]
  by_cases hz : maskWeight (orderedProfileLeftDot ψ) (orderedProfileRightDot χ)
      a b r p z = 0
  · simp [hz]
  have hsmall := maskArgs_small hr p
    (maskWeight_support (orderedProfileLeft_local_dot hψ p)
      (orderedProfileRight_local_dot hχ p) a b r hz)
  exact congrArg (fun w : PhysicalH d => maskWeight (orderedProfileLeftDot ψ)
    (orderedProfileRightDot χ) a b r p z • w) (hV _ hsmall.1 hsmall.2 v)

theorem orderedMaskCLM_eq_authorVector_dot {d : ℕ}
    (U : LocalFamily d) (V : (ℝ × ℝ) → (PhysicalH d →L[ℂ] PhysicalH d))
    (s : Finset MaskIndex) (ψ χ : ℕ → ℝ → ℂ) (A a b r : ℝ) (hr : 0 < r)
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hV : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
      ∀ v, U p.1 p.2 v = V p v)
    (hψ : ∀ i, LocalBump (ψ i) A) (hχ : ∀ i, LocalBump (χ i) A)
    (v : PhysicalH d) :
    finiteLocalMaskCLMDot U s (orderedProfileLeftDot ψ) (orderedProfileRightDot χ)
      A a b r hU (fun p _ => orderedProfileLeft_local_dot hψ p)
        (fun p _ => orderedProfileRight_local_dot hχ p) v =
      separatedPhysicalVectorIntegralDot V (absoluteOrderedMaskDot s) r
        (separatedAuthorBumpDot ψ a r) (separatedAuthorBumpDot χ b r) v := by
  rw [finiteLocalMaskCLM_bandPiece_dot]
  unfold separatedPhysicalVectorIntegralDot absoluteOrderedMaskDot
  rw [Finset.sum_image (fun x _ y _ h => absoluteOrderIndex_injective_dot h)]
  apply Finset.sum_congr rfl
  intro p hp
  exact orderedBandPiece_eq_authorBox_dot U V ψ χ A a b r hr hU hV hψ hχ p v

#print axioms absoluteOrderIndex_injective_dot
#print axioms orderedMaskWeight_eq_author_dot
#print axioms orderedBandPiece_full_integral_dot
#print axioms orderedBandPiece_eq_authorBox_dot
#print axioms orderedMaskCLM_eq_authorVector_dot
end Flandrin.InverseCutoff
