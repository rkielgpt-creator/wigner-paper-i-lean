module
public import OpposingTemporalLeading
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. A lower bound on the mixed derivative
and upper bounds on its first two W derivatives imply the normalized
phase-difference estimates by the ordinary mean value theorem.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingByParts Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate

variable {a b m D ρ C p L x y : ℝ} {Ψ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℂ}

theorem slope_point {f : ℝ → ℝ} (hne : x ≠ y)
    (h : ∀ z ∈ [[x,y]], DifferentiableAt ℝ f z) :
    ∃ z ∈ [[x,y]], deriv f z = (f x - f y) / (x-y) := by
  have hc : ContinuousOn f [[x,y]] := fun z hz => (h z hz).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [uIcc_of_le hl.le] at h hc ⊢
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hl hc
      (fun z hz => (h z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
    refine ⟨z,Ioo_subset_Icc_self hz,he.trans ?_⟩
    rw [← neg_sub (f x),← neg_sub x,neg_div_neg_eq]
  · rw [uIcc_of_ge hl.le] at h hc ⊢
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f hl hc
      (fun z hz => (h z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
    exact ⟨z,Ioo_subset_Icc_self hz,he⟩

/-- The three W derivatives at a single retained frequency. -/
def phaseJet (a b : ℝ) (f d u v : ℝ → ℝ) : Prop :=
  (∀ w ∈ [[a,b]], HasDerivAt f (d w) w) ∧
  (∀ w ∈ [[a,b]], HasDerivAt d (u w) w) ∧
  (∀ w ∈ [[a,b]], HasDerivAt u (v w) w) ∧ ContinuousOn v [[a,b]]

def mixed (a b m D ρ x y : ℝ) (d u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ w ∈ [[a,b]], ∀ z ∈ [[x,y]],
    DifferentiableAt ℝ (fun j => d j w) z ∧
    DifferentiableAt ℝ (fun j => u j w) z ∧
    DifferentiableAt ℝ (fun j => v j w) z ∧
    m*ρ^2 ≤ |deriv (fun j => d j w) z| ∧
    |deriv (fun j => u j w) z| ≤ D*ρ^2 ∧
    |deriv (fun j => v j w) z| ≤ D*ρ^2

theorem separated_of_mixed (hρ : 0 < ρ) (hD : 0 ≤ D) {d u v : ℝ → ℝ → ℝ}
    (hx : phaseJet a b (Ψ x) (d x) (u x) (v x))
    (hy : phaseJet a b (Ψ y) (d y) (u y) (v y))
    (h : mixed a b m D ρ x y d u v) :
    separated a b m D ρ Ψ x y := by
  by_cases hxy : x = y
  · subst y
    refine ⟨fun _ => m,fun _ => 0,fun _ => 0,?_,?_,?_,continuousOn_const,?_⟩
    · intro w hw
      simpa only [sub_self,mul_zero,zero_mul] using hasDerivAt_const w (0:ℝ)
    · exact fun w _ => hasDerivAt_const w m
    · exact fun w _ => hasDerivAt_const w (0:ℝ)
    · exact fun _ _ => ⟨le_abs_self _,by simpa only [abs_zero] using hD,
        by simpa only [abs_zero] using hD⟩
  let R := ρ^2*(x-y)
  have hn : R ≠ 0 := mul_ne_zero (pow_ne_zero _ hρ.ne') (sub_ne_zero.mpr hxy)
  let q (f : ℝ → ℝ → ℝ) (w : ℝ) := (f x w - f y w)/R
  refine ⟨q d,q u,q v,?_,?_,?_,?_,?_⟩
  · intro w hw
    change HasDerivAt _ (R*((d x w - d y w)/R)) w
    rw [mul_div_cancel₀ _ hn]
    exact (hx.1 w hw).sub (hy.1 w hw)
  · exact fun w hw => ((hx.2.1 w hw).sub (hy.2.1 w hw)).div_const R
  · exact fun w hw => ((hx.2.2.1 w hw).sub (hy.2.2.1 w hw)).div_const R
  · exact (hx.2.2.2.sub hy.2.2.2).div_const R
  · intro w hw
    have eq (f : ℝ → ℝ → ℝ) (hf : ∀ z ∈ [[x,y]], DifferentiableAt ℝ (fun j => f j w) z) :
        ∃ z ∈ [[x,y]], |q f w| = |deriv (fun j => f j w) z| / ρ^2 := by
      obtain ⟨z,hz,he⟩ := slope_point hxy hf
      refine ⟨z,hz,?_⟩
      rw [he]
      unfold q R
      rw [mul_comm (ρ^2),div_mul_eq_div_div,abs_div,abs_of_pos (sq_pos_of_pos hρ)]
    obtain ⟨i,hi,ei⟩ := eq d fun z hz => (h w hw z hz).1
    obtain ⟨j,hj,ej⟩ := eq u fun z hz => (h w hw z hz).2.1
    obtain ⟨k,hk,ek⟩ := eq v fun z hz => (h w hw z hz).2.2.1
    rw [ei,ej,ek]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (h w hw i hi).2.2.2.1,
      (div_le_iff₀ (by positivity)).mpr (h w hw j hj).2.2.2.2.1,
      (div_le_iff₀ (by positivity)).mpr (h w hw k hk).2.2.2.2.2⟩

theorem leading_of_mixed (hab : a ≤ b) (hm : 0 < m) (hD : 0 ≤ D)
    (hp : 1 ≤ p) (hL : 0 < L) (hρ : 0 < ρ)
    {S : Set ℝ} (hs : IsCompact S) (hk : ∀ x ∉ S, ∀ w ∈ Icc a b, H x w = 0)
    (hc : Continuous (Function.uncurry (leading L ρ Ψ H))) {d u v : ℝ → ℝ → ℝ}
    (hj : ∀ x ∈ S, phaseJet a b (Ψ x) (d x) (u x) (v x))
    (h : ∀ x ∈ S, ∀ y ∈ S, mixed a b m D ρ x y d u v)
    (hH : ∀ x ∈ S, amplitude a b C p (H x)) (f : energy a b) :
    MemLp (applyKernel (leading L ρ Ψ H) f) 2 ∧
    ltwo (applyKernel (leading L ρ Ψ H) f) ≤ √(oscCost a b m D (4*C^2)*π*p) * ‖f‖ :=
  leading_bound hab hm hD hp hL hρ hs hk hc
    (fun x hx y hy => separated_of_mixed hρ hD (hj x hx) (hj y hy) (h x hx y hy)) hH f

#print axioms separated_of_mixed
#print axioms leading_of_mixed
end Flandrin.OpposingTemporal
