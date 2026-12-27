module
public import WignerSupplementOddOrderedMasksDot

@[expose] public section

/-! Actual independent central odd profiles and the literal
oddLeg decomposition. The regularization/cutoff parameters are
not changed: a=R⁻¹/2/(2π), v=(cutoffScale n)⁻¹,
base scale r=w/(4π), character frequency 2πR. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount MeasureTheory Complex Set
open scoped Real Topology BigOperators ContDiff

def actualCentralOddProfileDot (r R : ℝ) (n i : ℕ) : ℝ → ℂ :=
  oddProfile (R⁻¹/2/(2*Real.pi)) r (cutoffScale n)⁻¹ i

def oddLegConstantDot : ℂ := (2*(Real.pi:ℂ))⁻¹ * (-Complex.I)

theorem plusPhase_oddChar_dot (R x : ℝ) :
    plusPhase x R = shiftCharacterDot (2*Real.pi*R) x := by
  unfold plusPhase shiftCharacterDot
  congr 1
  push_cast
  ring

theorem oddLeg_exact_scaled_sum_dot (w R : ℝ) (n J : ℕ) (x : ℝ) :
    oddLeg w R n J x =
      oddLegConstantDot * ∑ i ∈ Finset.range J,
        scaledOddLegDot (actualCentralOddProfileDot (w/(4*Real.pi)) R n i)
          (2*Real.pi*R) (scale (w/(4*Real.pi)) i) x := by
  unfold oddLeg linePhase partialOdd oddLegConstantDot
    actualCentralOddProfileDot scaledOddLegDot
  rw [plusPhase_oddChar_dot]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actualCentralOddProfile_params_dot {r R : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 ≤ R) (n i : ℕ) :
    scale r i/(scale r i + R⁻¹/2/(2*Real.pi)) ∈ Icc (0:ℝ) 1 ∧
      (cutoffScale n)⁻¹ * scale r i ∈ Icc (0:ℝ) 1 := by
  have hRp : 0 < R := by linarith
  have ha : 0 < R⁻¹/2/(2*Real.pi) := by positivity
  have hc : 1 ≤ cutoffScale n := by
    unfold cutoffScale
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hv : 0 ≤ (cutoffScale n)⁻¹ := inv_nonneg.mpr (cutoffScale_pos n).le
  have hv1 : (cutoffScale n)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_one (cutoffScale_pos n)).mpr hc
  have hvr : (cutoffScale n)⁻¹*r ≤ 1 :=
    (mul_le_of_le_one_right hv hr1).trans hv1
  exact oddProfile_params ha hr hv hvr i

theorem localBump_mono_bound_dot {ψ : ℝ → ℂ} {A B : ℝ}
    (h : LocalBump ψ A) (hAB : A ≤ B) : LocalBump ψ B := by
  obtain ⟨d,hd,hc,hdb⟩ := h.smooth
  exact ⟨h.support,fun t => (h.bound t).trans hAB,
    d,hd,hc,fun t => (hdb t).trans hAB⟩

theorem cancellingBump_mono_bound_dot {ψ : ℝ → ℂ} {A B : ℝ}
    (h : CancellingBump ψ A) (hAB : A ≤ B) : CancellingBump ψ B :=
  ⟨h.smooth,h.support,fun t => (h.bound t).trans hAB,
    fun t => (h.second t).trans hAB,h.cancel⟩

/-- One fixed first/second derivative bound for every exact
regularized profile, in addition to its literal annular support
and zero integral. -/
theorem actualCentralOddProfile_uniform_dot :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r R : ℝ, 0 < r → r ≤ 1 → 1 ≤ R →
      ∀ n i : ℕ,
      LocalBump (actualCentralOddProfileDot r R n i) A ∧
      CancellingBump (actualCentralOddProfileDot r R n i) A ∧
      ∀ t : ℝ, |t| ≤ 1/2 ∨ 2 ≤ |t| → actualCentralOddProfileDot r R n i t = 0 := by
  obtain ⟨P,hP⟩ := profile_local
  obtain ⟨Q,hQ,hQ'⟩ := profile_cancelling
  refine ⟨max P Q,hQ.trans (le_max_right _ _),?_⟩
  intro r R hr hr1 hR n i
  obtain ⟨hu,hv⟩ := actualCentralOddProfile_params_dot hr hr1 hR n i
  let u := scale r i/(scale r i+R⁻¹/2/(2*Real.pi))
  let v := (cutoffScale n)⁻¹*scale r i
  change LocalBump (profile u v) _ ∧ CancellingBump (profile u v) _ ∧ _
  refine ⟨localBump_mono_bound_dot (hP u hu v hv) (le_max_left _ _),
    cancellingBump_mono_bound_dot (hQ' u hu v hv) (le_max_right _ _),?_⟩
  intro t ht
  exact profile_support u v ht

/-- All derivative orders required by the analytic-product
kernel theorem really are uniform on the actual profiles, not
merely on a fixed finite truncation. -/
theorem actualCentralOddProfile_allJets_dot (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r R : ℝ, 0 < r → r ≤ 1 → 1 ≤ R →
      ∀ n i : ℕ, ∀ t : ℝ,
      ‖iteratedDeriv k (actualCentralOddProfileDot r R n i) t‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_uniform k
  refine ⟨C,hC,?_⟩
  intro r R hr hr1 hR n i t
  obtain ⟨hu,hv⟩ := actualCentralOddProfile_params_dot hr hr1 hR n i
  exact h _ hu _ hv t

theorem pairing_const_mul_both_dot {d : ℕ} (ε : ℝ)
    (u v : PhysicalH d) (f g : ℝ → ℂ) (c e : ℂ) :
    pairing ε u v (fun x => c*f x) (fun y => e*g y) =
      (c*e)*pairing ε u v f g := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by ring

theorem pairing_finset_left_dot {d : ℕ} {ι : Type*} (ε : ℝ)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v)
    (s : Finset ι) (f : ι → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) (hg : Integrable g volume) :
    pairing ε u v (fun x => ∑ i ∈ s, f i x) g =
      ∑ i ∈ s, pairing ε u v (f i) g := by
  simp only [pairing,Measure.volume_eq_prod,Finset.sum_mul]
  exact integral_finsetSum s (fun i hi => pair_integrable ε hu hv (hf i hi) hg)

theorem pairing_finset_right_dot {d : ℕ} {ι : Type*} (ε : ℝ)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v)
    (s : Finset ι) (f : ℝ → ℂ) (g : ι → ℝ → ℂ)
    (hf : Integrable f volume) (hg : ∀ i ∈ s, Integrable (g i) volume) :
    pairing ε u v f (fun y => ∑ i ∈ s, g i y) =
      ∑ i ∈ s, pairing ε u v f (g i) := by
  simp only [pairing,Measure.volume_eq_prod,Finset.mul_sum,Finset.sum_mul]
  exact integral_finsetSum s (fun i hi => pair_integrable ε hu hv hf (hg i hi))

theorem pairing_finset_product_dot {d : ℕ} {ι κ : Type*} (ε : ℝ)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v)
    (s : Finset ι) (t : Finset κ) (f : ι → ℝ → ℂ) (g : κ → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume)
    (hg : ∀ j ∈ t, Integrable (g j) volume) :
    pairing ε u v (fun x => ∑ i ∈ s, f i x) (fun y => ∑ j ∈ t, g j y) =
      ∑ p ∈ s ×ˢ t, pairing ε u v (f p.1) (g p.2) := by
  rw [pairing_finset_left_dot ε u v hu hv s f _ hf (integrable_finsetSum t hg),
    Finset.sum_product]
  exact Finset.sum_congr rfl fun i hi =>
    pairing_finset_right_dot ε u v hu hv t (f i) g (hf i hi) hg

/-- Literal finite odd×odd pairing reduces to the exact normalized
rectangular sum with the single constant squared. -/
theorem actualOddLeg_pairing_rectangle_dot {d : ℕ} (ε : ℝ)
    (w R A : ℝ) (hw : 0 < w) (n J : ℕ)
    (hψ : ∀ i, LocalBump (actualCentralOddProfileDot (w/(4*Real.pi)) R n i) A)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    pairing ε u v (oddLeg w R n J) (oddLeg w R n J) =
      (oddLegConstantDot*oddLegConstantDot) *
        ∑ p ∈ oddRectangleDot J,
          normalizedOddPairDot ε
            (actualCentralOddProfileDot (w/(4*Real.pi)) R n p.1)
            (actualCentralOddProfileDot (w/(4*Real.pi)) R n p.2)
            (2*Real.pi*R) (2*Real.pi*R)
            (scale (w/(4*Real.pi)) p.1) (scale (w/(4*Real.pi)) p.2) u v := by
  let r := w/(4*Real.pi)
  let a := 2*Real.pi*R
  let f (i : ℕ) := scaledOddLegDot (actualCentralOddProfileDot r R n i) a (scale r i)
  have hr : 0 < r := by unfold r; positivity
  have hf (i : ℕ) : Integrable (f i) volume :=
    scaledOddLeg_integrable_dot (hψ i) a (scale_pos hr i)
  have he : oddLeg w R n J =
      fun x => oddLegConstantDot*∑ i ∈ Finset.range J, f i x := by
    funext x
    exact oddLeg_exact_scaled_sum_dot w R n J x
  rw [he,pairing_const_mul_both_dot,
    pairing_finset_product_dot ε u v hu hv (Finset.range J) (Finset.range J)
      f f (fun i _ => hf i) (fun i _ => hf i)]
  congr 1
  unfold oddRectangleDot
  apply Finset.sum_congr rfl
  intro p hp
  exact normalizedOddPair_rescale_dot ε (hψ p.1) (hψ p.2) a a
    (scale_pos hr p.1) (scale_pos hr p.2) u v hu hv

/-- Two orders, one actual finite central pairing. In the reverse
order the exact reflection changes ε to −ε, not the frequency
sign or the regularization. -/
theorem actualOddLeg_pairing_two_masks_dot {d : ℕ} (ε : ℝ)
    (w R A : ℝ) (hw : 0 < w) (n J : ℕ)
    (hψ : ∀ i, LocalBump (actualCentralOddProfileDot (w/(4*Real.pi)) R n i) A)
    (u v : PhysicalH d) (hu : IsSchwartzWave u) (hv : IsSchwartzWave v) :
    pairing ε u v (oddLeg w R n J) (oddLeg w R n J) =
      (oddLegConstantDot*oddLegConstantDot) *
      (literalOpposingMaskWeylDot ε (oddOrderedMaskDot J)
        (orderedProfileLeftDot (actualCentralOddProfileDot (w/(4*Real.pi)) R n))
        (orderedProfileRightDot (actualCentralOddProfileDot (w/(4*Real.pi)) R n))
        (2*Real.pi*R) (2*Real.pi*R) (w/(4*Real.pi)) u v +
       literalOpposingMaskWeylDot (-ε) (oddStrictOrderedMaskDot J)
        (orderedProfileLeftDot (actualCentralOddProfileDot (w/(4*Real.pi)) R n))
        (orderedProfileRightDot (actualCentralOddProfileDot (w/(4*Real.pi)) R n))
        (2*Real.pi*R) (2*Real.pi*R) (w/(4*Real.pi)) u v) := by
  rw [actualOddLeg_pairing_rectangle_dot ε w R A hw n J hψ u v hu hv,
    independentOddRectangle_to_masks_dot ε J _ _ A _ _ _ hψ hψ u v hu hv]

#print axioms oddLeg_exact_scaled_sum_dot
#print axioms actualCentralOddProfile_params_dot
#print axioms actualCentralOddProfile_uniform_dot
#print axioms actualCentralOddProfile_allJets_dot
#print axioms pairing_const_mul_both_dot
#print axioms pairing_finset_product_dot
#print axioms actualOddLeg_pairing_rectangle_dot
#print axioms actualOddLeg_pairing_two_masks_dot
end Flandrin.InverseCutoff
