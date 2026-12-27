module
public import OpposingRetainedJoin

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set

/-- Upper bound for detuning in the original positive quadrant. -/
theorem retained_detuning_upper {b τ t : ℝ} (hb : 1 ≤ b) (hτ : 0 < τ) (ht : 0 < t) :
    |t-center b τ| ≤ 4*Real.sqrt b*|gamma b τ t| := by
  have hb0 := zero_lt_one.trans_le hb
  have hLow : 2*Real.sqrt b*τ ≤ center b τ := by
    have h : Real.sqrt (b*τ^2) ≤ Real.sqrt (1+b*τ^2) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul hb0.le,Real.sqrt_sq hτ.le] at h
    unfold center
    linarith only [h]
  have hT : 0 < t+center b τ := add_pos ht (lt_of_lt_of_le (by positivity) hLow)
  have h := congrArg abs (angular_detuning_exact (t:=t) hb0 hτ)
  rw [abs_mul,abs_of_pos hT,abs_mul,abs_of_pos (by positivity : 0 < 8*b*τ)] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*Real.sqrt b*τ)
  calc
    _ ≤ |t-center b τ| *(t+center b τ) :=
      mul_le_mul_of_nonneg_left (hLow.trans (le_add_of_nonneg_left ht.le)) (abs_nonneg _)
    _ = 8*b*τ*|gamma b τ t| := h
    _ = 8*(Real.sqrt b)^2*τ*|gamma b τ t| := by rw [Real.sq_sqrt hb0.le]
    _ = _ := by ring

/-- Choose the support radius after the integration box has been
padded. Only the lower bound on the actual signed annulus enters,
so the choice works for arbitrarily large upper frequencies. -/
theorem retained_detuning_threshold {b τ₀ g₀ G δ : ℝ} (hb : 1 ≤ b) (hτ₀ : 0 < τ₀)
    (hg₀ : 0 < g₀) (hG : 0 < G) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ τ t η : ℝ, τ₀ ≤ τ → 0 < t → 0 < η →
      g₀ ≤ |gamma b τ t/η| → |t-center b τ| ≤ d → η*G ≤ δ := by
  have hb0 := zero_lt_one.trans_le hb
  let M := 4*b + (1+4*b)/τ₀
  have hM : 0 < M := by unfold M; positivity
  let d := min 1 (δ*(8*b*g₀)/(G*M))
  refine ⟨d,by unfold d; positivity,min_le_left _ _,?_⟩
  intro τ t η hτ ht hη hg hd
  have hτp := hτ₀.trans_le hτ
  have hT : 0 < t+center b τ := by linarith only [ht,(center_bounds hb hτp.le).1]
  have hMτ : t+center b τ ≤ M*τ := by
    have h₁ := (abs_le.mp (hd.trans (min_le_left _ _))).2
    have h₂ := mul_le_mul_of_nonneg_left hτ
      (show 0 ≤ (1+4*b)/τ₀ by positivity)
    rw [div_mul_cancel₀ _ hτ₀.ne'] at h₂
    unfold M
    linarith only [h₁,h₂,(center_bounds hb hτp.le).2]
  rw [abs_div,abs_of_pos hη,le_div_iff₀ hη] at hg
  have h := congrArg abs (angular_detuning_exact (t:=t) hb0 hτp)
  rw [abs_mul,abs_of_pos hT,abs_mul,abs_of_pos (by positivity : 0 < 8*b*τ)] at h
  have hd' : d*(G*M) ≤ δ*(8*b*g₀) :=
    (le_div_iff₀ (mul_pos hG hM)).mp (min_le_right _ _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*b*g₀*τ)
  calc
    _ = (8*b*τ*(g₀*η))*G := by ring
    _ ≤ (8*b*τ*|gamma b τ t|)*G := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by positivity)) hG.le
    _ = |t-center b τ| *(t+center b τ)*G := by rw [h]
    _ ≤ d*(M*τ)*G := mul_le_mul_of_nonneg_right
      (mul_le_mul hd hMτ hT.le ((abs_nonneg _).trans hd)) hG.le
    _ = d*(G*M)*τ := by ring
    _ ≤ δ*(8*b*g₀)*τ := mul_le_mul_of_nonneg_right hd' hτp.le
    _ = _ := by ring

/-- On a nonzero mask the inner plateau forces Rη > 1 and the tube
cutoff forces ηG small. Neither is an extra retained-scale assumption. -/
theorem retained_mask_guards {e : ℝ} (a : UnequalGeometry e)
    (hL : 4*Real.sqrt (shearB e)*a.G₀ ≤ a.L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ χTube ζ χg : ℝ → ℝ, tsupport χTube ⊆ Icc (-d) d →
        (∀ x, |x| ≤ 1 → ζ x = 1) →
        (∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀) →
      ∀ (χz : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (R q η τ t : ℝ) (p : ℝ × ℝ),
        0 < R → 0 < η → a.τ₀ ≤ τ → 0 < t →
        retainedOriginalMask e a.L χTube ζ χz χg E R q η τ t p ≠ 0 →
        1 < R*η ∧ η*a.G ≤ δ := by
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hG := ((zero_lt_one.trans_le a.hM1).trans a.hM).trans a.hG
  obtain ⟨d,hd,hd1,hcut⟩ :=
    retained_detuning_threshold hb a.hτ (mul_pos (by norm_num : (0:ℝ)<2) a.hg) hG hδ
  refine ⟨d,hd,hd1,?_⟩
  intro χTube ζ χg hT hζ hg χz E R q η τ t p hR hη hτ ht hm
  let γ := gamma b τ t
  have hχ : χTube (t-center b τ) ≠ 0 := by
    intro h
    apply hm
    exact (by simp [retainedOriginalMask,b] at h ⊢; simp [h])
  have hg' : χg (γ/η) ≠ 0 := by
    intro h
    apply hm
    exact (by simp [retainedOriginalMask,γ,b] at h ⊢; simp [h])
  obtain ⟨hgl,hgu⟩ := hg _ hg'
  have hd' := abs_le.mpr (hT (subset_closure hχ))
  refine ⟨?_,hcut τ t η hτ ht hη hgl hd'⟩
  have hret : 1 < |(t-center b τ)/(a.L*(1/R))| := by
    by_contra h
    apply hm
    have hz := hζ _ (le_of_not_gt h)
    unfold b at hz
    simp only [retainedOriginalMask,hz,sub_self,mul_zero]
  have hL0 := a.hL
  rw [abs_div,abs_of_pos (by positivity : 0 < a.L*(1/R)),
    lt_div_iff₀ (by positivity : 0 < a.L*(1/R)),one_mul] at hret
  rw [abs_div,abs_of_pos hη,div_le_iff₀ hη] at hgu
  have hupper : |t-center b τ| ≤ a.L*η := by
    calc
      _ ≤ 4*Real.sqrt b*|γ| := retained_detuning_upper hb (a.hτ.trans_le hτ) ht
      _ ≤ 4*Real.sqrt b*(a.G₀*η) :=
        mul_le_mul_of_nonneg_left hgu (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hη.le
  have hscale := lt_of_mul_lt_mul_left (hret.trans_le hupper) hL0.le
  rw [mul_comm]
  exact (div_lt_iff₀ hR).mp hscale

#print axioms retained_detuning_upper
#print axioms retained_detuning_threshold
#print axioms retained_mask_guards
end Wigner.Opposing.Tube
