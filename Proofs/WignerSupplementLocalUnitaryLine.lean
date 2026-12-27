module
public import WignerSupplementLocalUnitaryProduct
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot
public import SupplementLineApplication

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A translate of a single positive part of the output window works for
all parameters and scales. -/
theorem localUnitary_line_unweighted
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G)
    (S T : Set G) (hST : PaperHaarWindowsDot μ S T)
    (V : Set G) (hV : V ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ V, ∀ y ∈ V, x*y ∈ V → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hScalar : GeneralLineScalarInputDot μ S T K g (fun _ _ => 1)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (fun _ => 1)) v‖ ≤ M*‖v‖ := by
  obtain ⟨U,ho,hU,hUU⟩ := exists_open_nhds_one_split hV
  have hUV : U ⊆ V := fun x hx => by simpa using hUU x hx 1 hU
  obtain ⟨d,hd,hBox⟩ := oneParamCompactNormedTube_dot K hK (fun p : X × ℝ => g p.1 p.2 ∈ U)
    (fun u hu => (oneParamActualFamily_group_tendsto_dot C g K hg u hu).eventually
      (ho.mem_nhds hU))
  obtain ⟨c,W,hWS,hW,hW₀,hView⟩ := localUnitary_window hST.measurableS hST.nonzeroS ho hU
  have hWfin : μ W ≠ (⊤ : ENNReal) := (lt_of_le_of_lt (measure_mono hWS)
    (lt_top_iff_ne_top.mpr hST.finiteS)).ne
  let ρ := fun x : G => π (c*x)
  have hρ (v : H) : Continuous (fun x => ρ x v) :=
    (hπ v).comp (continuous_const.mul continuous_id)
  obtain ⟨r₀,hr₀,htr,h⟩ := hScalar
  refine ⟨min r₀ (d/2),by positivity,?_⟩
  intro J
  obtain ⟨B,hB,hb⟩ := h J
  refine ⟨B*√((μ T).toReal/(μ W).toReal),by positivity,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hr₁ := hrr.trans (min_le_left r₀ (d/2))
  have hr₂ := hrr.trans (min_le_right r₀ (d/2))
  refine localUnitary_transfer μ volume π (g u) (generalLineProfileDot r s ψ a (fun _ => 1))
    W T hW hST.measurableT hW₀ hWfin hST.finiteT S hWS ρ hρ ?_ ?_ hπ
    (hg.continuous u hu).measurable
    (generalLineProfile_integrable_dot r hr s ψ hψ a (fun _ => 1) continuous_const)
    B hB (hb u hu r hr hr₁ s ψ hψ a) v
  · intro x hx
    refine ae_of_all _ fun t ht w => ?_
    have he : g u t ∈ U := hBox u hu t (by
      rw [Real.norm_eq_abs]
      exact (generalLineProfile_support_dot r hr s ψ hψ a (fun _ => 1) ht).trans (by linarith))
    have hc := hView x hx
    dsimp only [ρ]
    rw [← mul_assoc]
    exact hmul _ (hUV hc) _ (hUV he) (hUU _ hc _ he) w
  · intro x hx
    refine ae_of_all _ fun t ht => ?_
    exact htr u hu x (hWS hx) t
      ((generalLineProfile_support_dot r hr s ψ hψ a (fun _ => 1) ht).trans (by linarith))

omit [Group G] [IsTopologicalGroup G] [CompleteSpace H] in
/-- Insert the original locally smooth amplitude using only the unweighted
orbit bound and continuity. -/
theorem localUnitary_line_amplitude
    (π : G → H ≃ₗᵢ[ℂ] H) (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : ∀ u ∈ K, Measurable (g u))
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0))
    (hbound :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (fun _ => 1)) v‖ ≤ M*‖v‖) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₁,hr₁,h⟩ := hbound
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

#print axioms localUnitary_line_unweighted
#print axioms localUnitary_line_amplitude
end Wigner.SupplementPV
