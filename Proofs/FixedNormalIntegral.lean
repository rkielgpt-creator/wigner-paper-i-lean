module
public import FixedNormalize
@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator WignerPaperIFixedEuler.Augmented
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

omit [Fintype ι] in
theorem cut_scale (s ε U : ι → ℝ) (hs : ∀ i, 0 < s i) :
    cut ε U = (fun x => s*x) '' cut (ε/s) (U/s) := by
  ext x
  constructor
  · intro hx
    refine ⟨x/s,fun i => ?_,?_⟩
    · simp only [Pi.div_apply,abs_div,abs_of_pos (hs i)]
      exact ⟨(div_le_div_iff_of_pos_right (hs i)).mpr (hx i).1,
        (div_le_div_iff_of_pos_right (hs i)).mpr (hx i).2⟩
    · ext i
      simp [mul_div_cancel₀ _ (hs i).ne']
  · rintro ⟨y,hy,rfl⟩ i
    simp only [Pi.mul_apply,abs_mul,abs_of_pos (hs i)]
    exact ⟨(div_le_iff₀' (hs i)).mp (hy i).1,(le_div_iff₀' (hs i)).mp (hy i).2⟩

def NormalBound (ι ρ : Type*) [Fintype ι] [Fintype ρ] (B : ℝ) : Prop :=
  ∀ (T : ι → ι → ι → ℝ) (E : ρ → ℝ) (a : ρ → ι → ℝ) (ε U θ : ι → ℝ),
    Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) →
    ‖∫ t in cut ε U, scalar (rescaledCubic T) a E θ t‖ ≤ B

theorem scalar_of_normal {B : ℝ} (h : NormalBound ι ρ B) : ScalarEstimate ι ρ B := by
  intro T a E ε U _ _ ht hb ha hE hε hU θ
  obtain ⟨s,hs,hn⟩ := normalize T E a U ht hb ha hE (fun i => (hε i).trans (hU i))
  have hp : (fun t => (∑ i, ∑ j, ∑ k, T i j k * t i * t j * t k)/12) = rescaledCubic T := by
    ext t
    rw [rescaledCubic,one_div,inv_mul_eq_div]
  rw [hp,cut_scale s ε U hs,integral_scale (cut_compact _ _).measurableSet s hs]
  exact h _ _ _ _ _ _ hn (fun i => div_pos (hε i) (hs i))
    (fun i => (div_lt_div_iff_of_pos_right (hs i)).mpr (hU i))

#print axioms scalar_of_normal
end Flandrin.FixedCount.Difference
