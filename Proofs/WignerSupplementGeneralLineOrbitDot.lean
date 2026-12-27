module
public import WignerSupplementGeneralOrbitWeightedDot

@[expose] public section

/-! Arbitrary compact-parametric one-variable part of the literal
unitary transfer. The unresolved scalar estimate is the precise
GeneralLineScalarInputDot. All finite scales and characters are
retained, and the kernel is the actual unscaled dyadic sum. -/
noncomputable section
namespace Wigner.SupplementPV
open Flandrin.Graph MeasureTheory Set
open scoped ComplexInnerProductSpace BigOperators

theorem generalLineProfile_support_dot (r : ℝ) (hr : 0 < r)
    (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ) {J : ℕ → ℝ}
    (hψ : ∀ j ∈ s, PaperDyadicBumpDot J (ψ j))
    (a : ℝ) (A : ℝ → ℂ) {t : ℝ} (ht : generalLineProfileDot r s ψ a A t ≠ 0) :
    |t| ≤ 2*r := by
  by_contra! ht'
  have hz (j : ℕ) (hj : j ∈ s) : ψ j (t/scale r j) = 0 := by
    apply (hψ j hj).annulus _
    intro h
    have hp := scale_pos hr j
    have he := h.2
    rw [abs_div,abs_of_pos hp] at he
    have hle := (div_le_iff₀ hp).mp he
    have hh := scale_le hr.le j
    linarith
  have hsum : (∑ j ∈ s, (scale r j : ℂ)⁻¹ * ψ j (t/scale r j)) = 0 :=
    Finset.sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero])
  exact ht (by simp [generalLineProfileDot,hsum])

theorem generalLineProfile_integrable_dot (r : ℝ) (hr : 0 < r)
    (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ) {J : ℕ → ℝ}
    (hψ : ∀ j ∈ s, PaperDyadicBumpDot J (ψ j))
    (a : ℝ) (A : ℝ → ℂ) (hA : Continuous A) :
    Integrable (generalLineProfileDot r s ψ a A) volume := by
  have hsum : Continuous (fun t : ℝ => ∑ j ∈ s,
      (scale r j : ℂ)⁻¹ * ψ j (t / scale r j)) :=
    continuous_finsetSum s (fun j hj => continuous_const.mul
      ((hψ j hj).smooth.continuous.comp (continuous_id.div_const _)))
  have hchar : Continuous (shiftCharacterDot a) :=
    continuous_iff_continuousAt.mpr fun t => (char_hasDeriv a t).continuousAt
  have hc : Continuous (generalLineProfileDot r s ψ a A) := (hA.mul hsum).mul hchar
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2*r)) (b := 2*r))
  intro t ht
  exact abs_le.mp (generalLineProfile_support_dot r hr s ψ hψ a A ht)

variable {G H X : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [Mul G] [Nonempty G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem general_line_orbit_from_scalar_dot
    (μ : Measure G) (S T : Set G) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (K : Set X) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (hg : ∀ u ∈ K, Measurable (g u)) (hA : ∀ u ∈ K, Continuous (A u))
    (hscalar : GeneralLineScalarInputDot μ S T K g A) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₀,hr₀,htr,h⟩ := hscalar
  refine ⟨r₀,hr₀,?_⟩
  intro J
  obtain ⟨C,hC,hb⟩ := h J
  let M := C*√((μ T).toReal/(μ S).toReal)
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  refine local_orbit_transfer μ volume π (g u) (generalLineProfileDot r s ψ a (A u))
    S T hS hT hS₀ hSfin hTfin hmul ?_ hπ (hg u hu)
    (generalLineProfile_integrable_dot r hr s ψ hψ a (A u) (hA u hu))
    C hC (hb u hu r hr hrr s ψ hψ a) v
  intro h hh
  exact ae_of_all _ (fun t ht => htr u hu h hh t
    ((generalLineProfile_support_dot r hr s ψ hψ a (A u) ht).trans (by linarith)))

#print axioms generalLineProfile_support_dot
#print axioms generalLineProfile_integrable_dot
#print axioms general_line_orbit_from_scalar_dot
end Wigner.SupplementPV
