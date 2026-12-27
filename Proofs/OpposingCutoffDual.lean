module
public import OpposingCutoffBound

@[expose] public section

/-! Paper I supplement, Lemma 6.3. Testing against the conjugate error. -/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

theorem ltwo_conj (f : V → ℂ) : ltwo (fun x => conj (f x)) = ltwo f := by
  simp only [ltwo,Complex.norm_conj]

theorem ltwo_bound {f h : V → ℂ} (hf : Integrable f) (hh : Integrable h)
    (hf₂ : MemLp f 2) (hh₂ : MemLp h 2) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ g : V → ℂ, Integrable g → MemLp g 2 →
      ‖(∫ x, f x * g x) - ∫ x, h x * g x‖ ≤ C * ltwo g) :
    ltwo (f-h) ≤ C := by
  let g : V → ℂ := fun x => conj ((f-h) x)
  have hg : Integrable g := (Complex.conjCLE.integrable_comp_iff).mpr (hf.sub hh)
  have hg₂ : MemLp g 2 := (hf₂.sub hh₂).star
  have hh₀ := hpair g hg hg₂
  have he : ((∫ x, f x * g x) - ∫ x, h x * g x) = ((ltwo (f-h)^2 : ℝ):ℂ) := by
    rw [← integral_sub (μ := volume) (f := fun x => f x * g x) (g := fun x => h x * g x)
      (hf₂.integrable_mul hg₂) (hh₂.integrable_mul hg₂),
      ltwo_sq,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← sub_mul,← Pi.sub_apply]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  rw [he, Complex.norm_of_nonneg (sq_nonneg _),show ltwo g = ltwo (f-h) from ltwo_conj _,
    sq] at hh₀
  rcases (ltwo_nonneg (f-h)).eq_or_lt with h₀ | h₀
  · rw [← h₀]; exact hC
  · exact le_of_mul_le_mul_right hh₀ h₀

variable (b : OrthonormalBasis ι ℝ V) {B : ℝ} {a : ι × ι → ℝ} {G : V → V}

theorem family_taylor (hG : Continuous G) (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) (n : ℕ)
    (Q H : 𝓢(V,ℂ)) {c : ℂ} (hQ : flatOn G Q H c) (t : ℝ) (ht : 0 ≤ t) :
    ltwo (family G (quad b a) Q H t - family G (quad b a) Q H 0) ≤
      cost b B n Q * t^n * jet b n H := by
  have hA := quad_continuous b a
  refine ltwo_bound (family_integrable _ _ hG hA _) (family_integrable _ _ hG hA _)
    (family_memLp _ _ hG hA _) (family_memLp _ _ hG hA _)
    (mul_nonneg (mul_nonneg (cost_nonneg b hB n _) (pow_nonneg ht n)) (jet_nonneg b n _)) ?_
  intro g hg h₂
  rw [← pairing_eq Q H hG hA hg, ← pairing_eq Q H hG hA hg]
  simpa only [mul_assoc] using pairing_taylor b hG hg h₂ hB ha n Q H hQ t ht

#print axioms ltwo_bound
#print axioms family_taylor
end Flandrin.OpposingCutoff
