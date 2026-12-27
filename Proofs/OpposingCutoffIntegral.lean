module
public import OpposingCutoffDerivative

@[expose] public section

/-!
Paper I supplement, Lemma 6.3. Differentiate a scalar pairing under
the product integral with a global integrable bound on its derivative.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

def majorSlope (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ)
    (Q H : 𝓢(V,ℂ)) (T : 𝓢(V,ℂ) → 𝓢(V,ℂ) → ℝ) : ℝ :=
  (∑ i, T (moment (b i) Q) (∂_{b i} H)) +
    ∑ i : ι × ι, |a i| * T (moment (b i.1) (moment (b i.2) Q)) H

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem slope_le (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ) (Q H : 𝓢(V,ℂ))
    {T : 𝓢(V,ℂ) → 𝓢(V,ℂ) → ℂ} {D : 𝓢(V,ℂ) → 𝓢(V,ℂ) → ℝ}
    (h : ∀ q h, ‖T q h‖ ≤ D q h) : ‖slope b a Q H T‖ ≤ majorSlope b a Q H D := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
    ((norm_sum_le _ _).trans ?_))
  · exact Finset.sum_le_sum fun _ _ => h _ _
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

variable (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ) (Q H : 𝓢(V,ℂ)) {G : V → V} {g : V → ℂ}

theorem pairing_deriv (hG : Continuous G) (hg : Integrable g) (t : ℝ) :
    HasDerivAt (pairing G (quad b a) Q H g)
      (slope b a Q H (fun q h => pairing G (quad b a) q h g t)) t := by
  let μ : Measure (V × V) := volume.prod volume
  let F := integrand G (quad b a)
  let J (u : ℝ) (p : V × V) := slope b a Q H (fun q h => F q h g u p)
  let D (p : V × V) := majorSlope b a Q H (fun q h => major q h g p)
  have hD : Integrable D μ := by
    apply Integrable.add
    · exact integrable_finsetSum _ fun _ _ => major_integrable _ _ hg
    · exact integrable_finsetSum _ fun _ _ => (major_integrable _ _ hg).const_mul _
  have hbound (p : V × V) (u : ℝ) : ‖J u p‖ ≤ D p :=
    slope_le b a Q H (fun q h => integrand_le q h G (quad b a) g u p)
  have hi (q h : 𝓢(V,ℂ)) (u : ℝ) : Integrable (F q h g u) μ :=
    integrand_integrable q h hG (quad_continuous b a) hg u
  have h₁ (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (F (moment (b i) Q) (∂_{b i} H) g t) μ := hi _ _ _
  have h₂ (i : ι × ι) (_ : i ∈ Finset.univ) :
      Integrable (fun p => ((a i:ℂ) * Complex.I) *
        F (moment (b i.1) (moment (b i.2) Q)) H g t p) μ := (hi _ _ _).const_mul _
  have hJ : Integrable (J t) μ :=
    (integrable_finsetSum _ h₁).add (integrable_finsetSum _ h₂)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F Q H g) (F' := J) (x₀ := t) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun u => (hi Q H u).aestronglyMeasurable)
    (hi Q H t) hJ.aestronglyMeasurable
    (ae_of_all _ fun p u _ => hbound p u) hD
    (ae_of_all _ fun p u _ => density_deriv b a G Q H g p u)
  have he : (∫ p, J t p ∂μ) = slope b a Q H (fun q h => pairing G (quad b a) q h g t) := by
    unfold J slope
    rw [integral_add (integrable_finsetSum _ h₁) (integrable_finsetSum _ h₂),
      integral_finsetSum _ h₁,integral_finsetSum _ h₂]
    simp only [integral_const_mul]
    rfl
  rw [← he]
  exact hd.2

#print axioms pairing_deriv
end Flandrin.OpposingCutoff
