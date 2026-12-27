module
public import OpposingRetainedSupport

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Wigner.PaperOneTrapasso
open scoped ContDiff SchwartzMap

/-- Original physical operator identity in harmonic degree ℓ. -/
def RetainedModeRealization (e L : ℝ) (j ℓ : ℕ)
    (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (R q η l u W : ℝ) (T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot) : Prop :=
  ∀ f v : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) →
    ∀ hv : HasCompactSupport (v : ℝ → ℂ),
    inner ℂ (v.toLp 2 volume) (T (f.toLp 2 volume)) =
      retainedOriginalModePair e L j ℓ χTube ζ χz χg E R q η l u W
        (separatedConjugateSchwartzDot v hv) f

theorem retained_zero_realization {e L q R η l u : ℝ} (j ℓ : ℕ)
    (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ) (W : ℝ)
    (h : ∀ τ ∈ Icc (q*l) (q*u), ∀ t : ℝ, 0 < t → ∀ p : ℝ × ℝ,
      retainedOriginalMask e L χTube ζ χz χg E R q η τ t p = 0) :
    RetainedModeRealization e L j ℓ χTube ζ χz χg E R q η l u W 0 := by
  intro f v _ hv
  change inner ℂ (v.toLp 2 volume) (0 : PhysicalKernelL2Dot) = _
  rw [inner_zero_right]
  symm
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro τ hτ
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  simp only [retainedOriginalModeValue,h τ hτ t ht,Complex.ofReal_zero,zero_mul,integral_zero]

/-- Summable original mode operators. Only the frequency masks are
restricted to the retained range. Every dyadic detuning scale is
allowed, since inactive rows vanish on the literal cutoffs. -/
theorem unequal_original_dyadic_sum {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : UnequalGeometry e) (l u : ℝ),
    a.τ₀ ≤ l → 2*a.z₀ ≤ l → l ≤ u → u ≤ a.U₀ → 2*a.z₀ ≤ 1/2 → 2 ≤ a.U₀ →
    4*Real.sqrt (shearB e)*a.G₀ ≤ a.L →
    ∃ d : ℝ, 0 < d ∧
    ∀ (j : ℕ) (left : Bool) (ε E₁ C₁ C₀ : ℝ),
      j ≤ 2 → 0 < ε → a.E < E₁ → C₁ < C₀ → C₀ ≤ a.M₀^2 →
    ∀ χTube ζ χI χH χg : ℝ → ℝ,
      ContDiff ℝ ∞ χTube → tsupport χTube ⊆ Icc (-d) d → ContDiff ℝ ∞ ζ →
      (∀ x, |x| ≤ 1 → ζ x = 1) → (∀ x, 2 ≤ |x| → ζ x = 0) →
      ContDiff ℝ ∞ χI → ContDiff ℝ ∞ χH → ContDiff ℝ ∞ χg →
      (∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (ℓ : ℕ), 1 ≤ R →
    ∀ (s t : Finset ℕ) (w : ℕ → Finset ℕ),
      (∀ m ∈ t, (unequalQ m)^2 ≤ R ∧ a.τ₀ ≤ unequalQ m/2 ∧ 1/unequalQ m ≤ r) →
    ∃ (I : ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot)
      (H : ℕ → ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot),
      (∀ k ∈ s, RetainedModeRealization e a.L j ℓ χTube ζ χI χg
        (retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀) R 1 (unequalEta k) l u a.W (I k)) ∧
      (∀ m ∈ t, ∀ k ∈ w m, RetainedModeRealization e a.L j ℓ χTube ζ χH χg
        (retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀) R (unequalQ m) (unequalEta k)
        (1/2) 2 a.W (H m k)) ∧
      (∑ k ∈ s, ‖I k‖) + (∑ m ∈ t, ∑ k ∈ w m, ‖H m k‖) ≤ C := by
  classical
  obtain ⟨r,hr,hGeo⟩ := unequal_physical_dyadic_sum e
  refine ⟨r,hr,?_⟩
  intro a l u hτ hl hlu hu hl' hu' hL
  obtain ⟨δ,hδ,hRows⟩ := hGeo a l u hτ hl hlu hu hl' hu'
  let D := min δ (min (l/4) (1/8))
  have hl0 := a.hτ.trans_le hτ
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨d,hd,_,hcut⟩ := retained_mask_guards a hL hD
  refine ⟨d,hd,?_⟩
  intro j left ε E₁ C₁ C₀ hj hε hE hC hBox χTube ζ χI χH χg hTube hTubeS hζ hζ1 hζ0 hI hH hg hγ
  obtain ⟨C,hC0,hSum⟩ := hRows j left ε E₁ C₁ C₀ hj hε hE hC hBox
    χTube ζ χI χH χg hTube hζ hζ1 hζ0 hI hH hg hγ
  refine ⟨C,hC0,?_⟩
  intro R ℓ hR s t w ht
  have hR0 := zero_lt_one.trans_le hR
  let E := retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀
  let P (k : ℕ) := 1 ≤ R*unequalEta k ∧ unequalEta k*a.G ≤ D
  let s' := s.filter P
  let w' (m : ℕ) := (w m).filter P
  have hδ' : D ≤ δ := min_le_left _ _
  have hs' (k : ℕ) (hk : k ∈ s') : 1 ≤ R*unequalEta k ∧ unequalEta k*a.G ≤ δ :=
    let h := (Finset.mem_filter.mp hk).2
    ⟨h.1,h.2.trans hδ'⟩
  have ht' (m : ℕ) (hm : m ∈ t) :
      (unequalQ m)^2 ≤ R ∧ a.τ₀ ≤ unequalQ m/2 ∧ 1/unequalQ m ≤ r ∧
      ∀ k ∈ w' m, 1 ≤ R*(unequalQ m)^2*unequalEta k ∧ unequalEta k*a.G ≤ δ := by
    refine ⟨(ht m hm).1,(ht m hm).2.1,(ht m hm).2.2,?_⟩
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    have hq2 := one_le_pow₀ (unequalQ_one_le m) (n:=2)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR0.le hq2)
      (unequalEta_mem k).1.le),h.2.trans hδ'⟩
  obtain ⟨I,H,hIR,hHR,hN⟩ := hSum R (↑(ℓ+1:ℕ)) hR s' t w' hs' ht'
  have hgs (g : ℝ) (h : a.G < |g|) : χg g = 0 := by
    by_contra hn
    exact (not_lt_of_ge ((hγ g hn).2.trans (a.hMG.trans (a.hM.le.trans a.hG.le)))) h
  have hzero (k : ℕ) (hk : ¬ P k) (χz : ℝ → ℝ) (q l' u' : ℝ) (hql : a.τ₀ ≤ q*l') :
      RetainedModeRealization e a.L j ℓ χTube ζ χz χg E R q (unequalEta k) l' u' a.W 0 := by
    apply retained_zero_realization
    intro τ hτ' t ht0 p
    by_contra hn
    obtain ⟨hrη,hηG⟩ := hcut χTube ζ χg hTubeS hζ1 hγ χz E R q (unequalEta k) τ t p hR0
      (unequalEta_mem k).1 (hql.trans hτ'.1) ht0 hn
    exact hk ⟨hrη.le,hηG⟩
  refine ⟨fun k => if P k then I k else 0,fun m k => if P k then H m k else 0,?_,?_,?_⟩
  · intro k hk
    by_cases h : P k
    · simp only [ite_eq_left h]
      have hsmall : unequalEta k*a.G ≤ 1*l/4 := by
        rw [one_mul]
        exact h.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact unequal_realization_original a j ℓ left ε E₁ C₁ C₀ he one_pos hR0
        (unequalEta_mem k).1 hl0 hsmall hTube.continuous hζ.continuous hI.continuous
        hg.continuous hgs (hIR k (Finset.mem_filter.mpr ⟨hk,h⟩))
    · simp only [ite_eq_right h]
      exact hzero k h χI 1 l u (by simpa using hτ)
  · intro m hm k hk
    by_cases h : P k
    · simp only [ite_eq_left h]
      have hq := unequalQ_one_le m
      have hsmall : unequalEta k*a.G ≤ unequalQ m*(1/2)/4 :=
        h.2.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith))
      exact unequal_realization_original a j ℓ left ε E₁ C₁ C₀ he (zero_lt_one.trans_le hq)
        hR0 (unequalEta_mem k).1 (by norm_num) hsmall hTube.continuous hζ.continuous
        hH.continuous hg.continuous hgs (hHR m hm k (Finset.mem_filter.mpr ⟨hk,h⟩))
    · simp only [ite_eq_right h]
      exact hzero k h χH _ (1/2) 2 (by linarith only [(ht m hm).2.1])
  · simpa only [s',w',Finset.sum_filter,apply_ite norm,norm_zero] using hN

#print axioms retained_zero_realization
#print axioms unequal_original_dyadic_sum
end Wigner.Opposing.Tube
