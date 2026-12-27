module
public import OpposingWideAbsorption

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small
open scoped Real ContDiff

def damping (b a K q : ℝ) (X Y : Four) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (exponent b a K (farP q (coord X) (coord Y)) (coord Y) p)

theorem damping_smooth (b a K q : ℝ) (X Y : Four) : ContDiff ℝ ∞ (damping b a K q X Y) :=
  (exponent_smooth _ _ _ _ _).cexp

/-- Uniform polynomial loss in K, with the two spatial weights retained. -/
theorem damping_jets {b : ℝ} (hb : 1 ≤ b) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a K q : ℝ}, |a| ≤ 1/4 → 0 < K → 0 < q → q ≤ 1 →
      ∀ X Y : Four, BoxJets N (B*(2+K)^(3*N+12)*weight X*weight Y) (damping b a K q X Y) := by
  obtain ⟨C,hC,h⟩ := exponent_jets b N
  have hb' := zero_lt_one.trans_le hb
  have hc : 0 < loss b := by unfold loss; positivity
  have hc' : loss b ≤ 2 := by unfold loss; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨gaussianCost (loss b) C N * decayCost (loss b/2),
    by unfold gaussianCost decayCost; positivity,?_⟩
  intro a K q ha hK hq hq' X Y z hz k hk₁ hk n hn
  let P := farP q (coord X) (coord Y)
  have hh := h ha hK P (coord Y) z hz k hk₁ hk
  have hx := exponent_gap hb ha hz K k P (coord Y)
  have hf := exponent_smooth b a K P (coord Y)
  exact ⟨absorb_slice X Y hc hc' hC hK hk hq hq' rfl
    (f:=fun t => exponent b a K P (coord Y) (t,k))
    (hf.comp (contDiff_id.prodMk contDiff_const)) hx (fun j hj => (hh j hj).1) hn,
    absorb_slice X Y hc hc' hC hK hk hq hq' rfl
    (f:=fun t => exponent b a K P (coord Y) (z,t))
    (hf.comp (contDiff_const.prodMk contDiff_id)) hx (fun j hj => (hh j hj).2) hn⟩

theorem slice_mul {A B t : ℝ} {N n : ℕ} {f g : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf' : ∀ j ≤ N, ‖iteratedDeriv j f t‖ ≤ A) (hg' : ∀ j ≤ N, ‖iteratedDeriv j g t‖ ≤ B)
    (hn : n ≤ N) :
    ‖iteratedDeriv n (fun x => f x * g x) t‖ ≤ 2^N * (A*B) := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).contDiffAt
    (hg.of_le (by simp : (n:WithTop ℕ∞) ≤ ∞)).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*(A*B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [norm_mul,norm_mul,Complex.norm_natCast,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf' i (by omega)) (hg' (n-i) (by omega)) (norm_nonneg _) ha) (Nat.cast_nonneg _)
    _ = (2:ℝ)^n*(A*B) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ (2:ℝ)^N*(A*B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

theorem BoxJets.mul {A B : ℝ} {N : ℕ} {f g : ℝ × ℝ → ℂ}
    (hf' : BoxJets N A f) (hg' : BoxJets N B g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    BoxJets N (2^N * (A*B)) (fun p => f p*g p) := by
  intro z hz k hk₁ hk₂ n hn
  have hh := hf' z hz k hk₁ hk₂
  have hi := hg' z hz k hk₁ hk₂
  exact ⟨slice_mul (f:=fun t => f (t,k)) (g:=fun t => g (t,k))
    (hf.comp (contDiff_id.prodMk contDiff_const)) (hg.comp (contDiff_id.prodMk contDiff_const))
    ha hb (fun j hj => (hh j hj).1) (fun j hj => (hi j hj).1) hn,
    slice_mul (f:=fun t => f (z,t)) (g:=fun t => g (z,t))
    (hf.comp (contDiff_const.prodMk contDiff_id)) (hg.comp (contDiff_const.prodMk contDiff_id))
    ha hb (fun j hj => (hh j hj).2) (fun j hj => (hi j hj).2) hn⟩

#print axioms damping_smooth
#print axioms damping_jets
#print axioms slice_mul
#print axioms BoxJets.mul
end Wigner.Opposing.Tube.Wide
