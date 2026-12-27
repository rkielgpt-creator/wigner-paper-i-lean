module
public import SupplementLineSum

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- The single scalar input needed for a given compact family is the
unweighted estimate, with the amplitude identically one. Insert a
fixed locally smooth amplitude after the transfer to the representation. -/
theorem paper_line_from_unweighted_scalar
    (μ : Measure G) (S T : Set G) (hST : PaperHaarWindowsDot μ S T)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : ∀ u ∈ K, Measurable (g u))
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0))
    (hScalar : GeneralLineScalarInputDot μ S T K g (fun _ _ => 1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₁,hr₁,h⟩ := general_line_orbit_from_scalar_dot μ S T hST.measurableS
    hST.measurableT hST.nonzeroS hST.finiteS hST.finiteT π K g (fun _ _ => 1)
    hmul hπ hg (fun _ _ => continuous_const) hScalar
  obtain ⟨R,D,hR,hD,hAmp⟩ := paper_line_amplitude_collar K hK A hA
  refine ⟨min r₁ (R/2),by positivity,?_⟩
  intro J
  obtain ⟨B,hB,hb⟩ := h J
  have hJ := paperDyadicBudget_nonneg_dot J
  refine ⟨D*B + R*(8*D*paperDyadicBudgetDot J),by positivity,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hrR : 2*r ≤ R := by linarith [hrr.trans (min_le_right r₁ (R/2))]
  obtain ⟨hc,h0,hd⟩ := hAmp u hu
  refine ⟨orbit_integrable π hπ (hg u hu)
    (generalLineProfile_integrable_local_dot r R hr hrR s ψ hψ a (A u) hc) v,?_⟩
  let L := fun t => A u t - A u 0
  have hL : ContinuousOn L (Icc (-R) R) := hc.sub continuousOn_const
  let F := fun (Z : ℝ → ℂ) (t : ℝ) => generalLineProfileDot r s ψ a Z t • π (g u t) v
  have he (t : ℝ) : F (A u) t = A u 0 • F (fun _ => 1) t + F L t := by
    simp only [F,generalLineProfileDot,L,one_mul,smul_smul,← add_smul]
    congr 1
    ring
  have hi : Integrable (F L) volume := orbit_integrable π hπ (hg u hu)
    (generalLineProfile_integrable_local_dot r R hr hrR s ψ hψ a L hL) v
  have hi' : Integrable (F (fun _ => 1)) volume := orbit_integrable π hπ (hg u hu)
    (generalLineProfile_integrable_dot r hr s ψ hψ a (fun _ => 1) continuous_const) v
  change ‖∫ t, F (A u) t‖ ≤ _
  simp_rw [he]
  rw [integral_add (f := fun t => A u 0 • F (fun _ => 1) t) (hi'.smul (A u 0)) hi,integral_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul h0 (hb u hu r hr (hrr.trans (min_le_left _ _)) s ψ hψ a v)
      (norm_nonneg _) hD
  · rw [mul_assoc R]
    exact paper_line_remainder_sum π (g u) hπ (hg u hu) hD hr hrR L hL hd s ψ hψ a v

#print axioms paper_line_from_unweighted_scalar

end Wigner.SupplementPV
