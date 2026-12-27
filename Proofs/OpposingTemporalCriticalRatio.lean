module
public import OpposingTemporalCriticalJets

@[expose] public section

/-!
Quantitative differentiation of the mixed-derivative formula. The size
ρ² is retained in both derivatives. No lower bound independent of ρ on
the mixed derivative is needed.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

def cost₀ (δ M : ℝ) := M/δ
def cost₁ (δ M : ℝ) := (M+cost₀ δ M*M)/δ
def cost₂ (δ M : ℝ) := (M+2*(cost₁ δ M*M)+cost₀ δ M*M)/δ
def ratioCost (δ M : ℝ) := cost₁ δ M + cost₂ δ M

variable {δ M ρ w : ℝ} {J F G : TwoJet}

theorem ratio_nonneg (hδ : 0 < δ) (hM : 0 < M) :
    0 ≤ cost₀ δ M ∧ 0 ≤ cost₁ δ M ∧ 0 ≤ cost₂ δ M := by
  unfold cost₂ cost₁ cost₀
  exact ⟨by positivity,by positivity,by positivity⟩

theorem ratioCost.nonneg (hδ : 0 < δ) (hM : 0 < M) : 0 ≤ ratioCost δ M :=
  add_nonneg (ratio_nonneg hδ hM).2.1 (ratio_nonneg hδ hM).2.2

theorem ratio_bounds (hδ : 0 < δ) (hM : 0 < M)
    (hf : F.bounded M w) (hg : G.bounded M w)
    (hF : δ ≤ F.val w) (hG : δ ≤ G.val w)
    (he : ∀ u, J.val u * G.val u = ρ^2 * F.val u) :
    δ/M*ρ^2 ≤ |J.val w| ∧ |J.d w| ≤ ratioCost δ M*ρ^2 ∧ |J.dd w| ≤ ratioCost δ M*ρ^2 := by
  obtain ⟨hu,hv⟩ := TwoJet.agree (A:=J.times G) (B:=F.scale (ρ^2)) he
  have e₁ : J.d w*G.val w + J.val w*G.d w = ρ^2*F.d w := congrFun hu w
  have e₂ : J.dd w*G.val w + J.d w*G.d w + (J.d w*G.d w + J.val w*G.dd w) =
      ρ^2*F.dd w := congrFun hv w
  have norm (x : ℝ) : |x * G.val w| = |x| * G.val w := by
    rw [abs_mul,abs_of_pos (hδ.trans_le hG)]
  have prod {x y : ℝ} (hx : |x| ≤ y) : |ρ^2*x| ≤ y*ρ^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have aux {x y C : ℝ} (hx : |x| ≤ C*ρ^2) (hy : |y| ≤ M) : |x*y| ≤ C*M*ρ^2 := by
    rw [abs_mul,mul_right_comm C M]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have divide {x C : ℝ} (hx : |x*G.val w| ≤ C*ρ^2) : |x| ≤ C/δ*ρ^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    rw [norm] at hx
    exact (mul_le_mul_of_nonneg_left hG (abs_nonneg x)).trans hx
  have h₀ : |J.val w| ≤ cost₀ δ M*ρ^2 := divide (by rw [he]; exact prod hf.1)
  have h₁ : |J.d w| ≤ cost₁ δ M*ρ^2 := by
    apply divide
    rw [eq_sub_of_add_eq e₁,add_mul]
    exact (abs_sub _ _).trans (add_le_add (prod hf.2.1) (aux h₀ hg.2.1))
  have h₂ : |J.dd w| ≤ cost₂ δ M*ρ^2 := by
    apply divide
    have e₂' : J.dd w*G.val w = ρ^2*F.dd w - J.d w*G.d w - J.d w*G.d w - J.val w*G.dd w :=
      by linarith only [e₂]
    rw [e₂']
    have h := aux h₁ hg.2.1
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (prod hf.2.2) h)) h))
      (aux h₀ hg.2.2)).trans (le_of_eq (by ring)))
  obtain ⟨_,hc,hc'⟩ := ratio_nonneg hδ hM
  refine ⟨?_,h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc') (sq_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (sq_nonneg _))⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  calc
    _ ≤ F.val w*ρ^2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _ = J.val w*G.val w := by rw [he,mul_comm]
    _ ≤ |J.val w*G.val w| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg.1 (abs_nonneg _)

end Flandrin.OpposingTemporal.Stationary
