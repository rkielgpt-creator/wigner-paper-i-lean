module
public import OpposingCutoffCost

@[expose] public section

/-!
Paper I supplement, Lemma 6.3. Repeated mean value bounds on the tested
conjugated multiplier give the Taylor estimate at arbitrary order.
Each child has zero cutoff on a neighborhood of the required gradients.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

variable (b : OrthonormalBasis ι ℝ V) {B : ℝ} {a : ι × ι → ℝ} {G : V → V} {g : V → ℂ}

theorem pairing_taylor (hG : Continuous G) (hg : Integrable g) (h2 : MemLp g 2)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) (n : ℕ) (Q H : 𝓢(V,ℂ)) {c : ℂ}
    (hQ : flatOn G Q H c) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairing G (quad b a) Q H g t - pairing G (quad b a) Q H g 0‖ ≤
      cost b B n Q * (t^n * (jet b n H * ltwo g)) := by
  have hA := quad_continuous b a
  induction n generalizing Q H c t with
  | zero =>
    refine (norm_sub_le _ _).trans ((add_le_add (pairing_bound Q H hG hA hg h2 t)
      (pairing_bound Q H hG hA hg h2 0)).trans ?_)
    rw [cost_zero, jet_zero, pow_zero, one_mul, two_mul, add_mul]
  | succ n ih =>
    let d (u : ℝ) := slope b a Q H (fun q h => pairing G (quad b a) q h g u)
    let K := t^n * (jet b (n+1) H * ltwo g)
    have hK : 0 ≤ K := mul_nonneg (pow_nonneg ht n)
      (mul_nonneg (jet_nonneg _ _ _) (ltwo_nonneg _))
    have bound (u : ℝ) (hu : u ∈ Set.Ico 0 t) : ‖d u‖ ≤ cost b B (n+1) Q * K := by
      have child (q h : 𝓢(V,ℂ)) (hflat : flatOn G q h 0) (hjet : jet b n h ≤ jet b (n+1) H) :
          ‖pairing G (quad b a) q h g u‖ ≤ cost b B n q * K := by
        have h₀ := ih q h hflat u hu.1
        rw [hflat.pairing_zero hG hA hg,sub_zero] at h₀
        refine h₀.trans (mul_le_mul_of_nonneg_left ?_ (cost_nonneg b hB n _))
        exact mul_le_mul (pow_le_pow_left₀ hu.1 hu.2.le n)
          (mul_le_mul_of_nonneg_right hjet (ltwo_nonneg _))
          (mul_nonneg (jet_nonneg _ _ _) (ltwo_nonneg _)) (pow_nonneg ht n)
      rw [cost_succ, add_mul, Finset.sum_mul, Finset.sum_mul]
      unfold d slope
      refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
        ((norm_sum_le _ _).trans ?_))
      · exact Finset.sum_le_sum fun i _ =>
          child _ _ (hQ.translated (b i)) (jet_deriv_le b n H i)
      · refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
          mul_assoc B]
        exact mul_le_mul (ha i)
          (child _ _ (hQ.quadratic (b i.1) (b i.2)) (jet_le b n H)) (norm_nonneg _) hB
    have hd (u : ℝ) (_ : u ∈ Set.Icc 0 t) :
        HasDerivWithinAt (pairing G (quad b a) Q H g) (d u) (Set.Icc 0 t) u :=
      (pairing_deriv b a Q H hG hg u).hasDerivWithinAt
    refine (norm_image_sub_le_of_norm_deriv_le_segment' hd bound t ⟨ht,le_rfl⟩).trans ?_
    rw [sub_zero, pow_succ]
    unfold K
    exact le_of_eq (by ring)

#print axioms pairing_taylor
end Flandrin.OpposingCutoff
