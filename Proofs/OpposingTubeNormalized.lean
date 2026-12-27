module
public import OpposingGlobalPartitionDot

@[expose] public section

/-! A uniform bound for nonnegative cutoffs bounded by one implies the
four-dimensional tube estimate for all smooth real cutoffs. The support
radius is chosen before the cutoff, and the constant before the scale. -/
noncomputable section
namespace Flandrin.OpposingGlobal

open Set MeasureTheory Wigner.Opposing.Tube
open scoped ContDiff

theorem cutoff_zero_beyond_support {χ : ℝ → ℝ} {δ : ℝ}
    (h : tsupport χ ⊆ Icc (-δ) δ) (x : ℝ) (hx : δ < |x|) : χ x = 0 := by
  by_contra hn
  exact (not_le.mpr hx) (abs_le.mpr (h (subset_tsupport χ hn)))

/-- A fixed plateau on the smaller interval dominates both signs of
the rescaled cutoff, even at the boundary of its topological support. -/
theorem split_tube_cutoff {δ : ℝ} (hδ : 0 < δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Icc (-(δ/2)) (δ/2)) :
    ∃ (A : ℝ) (f g : ℝ → ℝ), 0 < A ∧
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ Icc (-δ) δ ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ContDiff ℝ ∞ g ∧ tsupport g ⊆ Icc (-δ) δ ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∀ x, χ x = A * (f x - g x) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=-(δ/2)) (b:=δ/2)).exists_bound_of_continuousOn
    hχ.continuous.continuousOn
  let A := max 1 B
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let ψ : ℝ → ℝ := centeredBump δ hδ
  let f := fun x => (ψ x + χ x / A) / 2
  let g := fun x => (ψ x - χ x / A) / 2
  have hψ : ContDiff ℝ ∞ ψ := (centeredBump δ hδ).contDiff
  have hχA : ContDiff ℝ ∞ (fun x => χ x / A) := hχ.div_const A
  have hout (x : ℝ) (hx : δ < |x|) : f x = 0 ∧ g x = 0 := by
    have hz := cutoff_zero_beyond_support hs x ((half_lt_self hδ).trans hx)
    have hp : ψ x = 0 := centeredBump_zero hδ x hx.le
    simp [f,g,hz,hp]
  have hsup (k : ℝ → ℝ) (hk : ∀ x, δ < |x| → k x = 0) :
      tsupport k ⊆ Icc (-δ) δ := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx (hk x h))
  have hb (x : ℝ) : (0 ≤ f x ∧ f x ≤ 1) ∧ (0 ≤ g x ∧ g x ≤ 1) := by
    have hp : 0 ≤ ψ x := centeredBump_nonneg hδ x
    have hp' : ψ x ≤ 1 := centeredBump_le_one hδ x
    dsimp only [f,g]
    by_cases hx : |x| ≤ δ/2
    · have h1 : ψ x = 1 := centeredBump_one hδ x hx
      have h2 : |χ x| ≤ A := by
        rw [← Real.norm_eq_abs]
        exact (hB x (abs_le.mp hx)).trans (le_max_right _ _)
      have h3 : |χ x / A| ≤ 1 := by
        rw [abs_div,abs_of_pos hA]
        exact (div_le_one hA).mpr h2
      obtain ⟨hlo,hhi⟩ := abs_le.mp h3
      constructor <;> constructor <;> linarith
    · rw [cutoff_zero_beyond_support hs x (lt_of_not_ge hx),zero_div]
      constructor <;> constructor <;> linarith
  refine ⟨A,f,g,hA,(hψ.add hχA).div_const 2,hsup f (fun x h => (hout x h).1),
    fun x => (hb x).1,(hψ.sub hχA).div_const 2,hsup g (fun x h => (hout x h).2),
    fun x => (hb x).2,?_⟩
  intro x
  dsimp only [f,g]
  field_simp [hA.ne']
  ring

/-- The signed cutoff is decomposed inside the actual Bochner integral.
Both normalized terms are integrable at every fixed positive damping. -/
theorem tube_bound_of_normalized {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  intro j hj
  obtain ⟨δ₀,hδ₀,hbound⟩ := hTube j hj
  let δ := min δ₀ (1/(16*shearB ε))
  have hβ := shearB_one_le ε
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hwidth : δ ≤ 1/(16*shearB ε) := min_le_right _ _
  have hsub : Icc (-δ) δ ⊆ Icc (-δ₀) δ₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro χ hχ hs
  obtain ⟨A,f,g,hA,hf,hfs,hfb,hg,hgs,hgb,he⟩ := split_tube_cutoff hδ hχ hs
  obtain ⟨C,hC,hCf⟩ := hbound f hf (hfs.trans hsub) hfb
  obtain ⟨D,hD,hDg⟩ := hbound g hg (hgs.trans hsub) hgb
  refine ⟨A * (C + D),by positivity,?_⟩
  intro R hR
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hσ1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  let T := tubeWeightedAction (globalShearFamily 4 ε hσ) ε R⁻¹ R j
  have hfi : Integrable (T f) (volume : Measure (ℝ × ℝ)) :=
    weightedPhysicalTube_integrable_four f hε hσ hσ1 hwidth hj hf.continuous hfb
      (cutoff_zero_beyond_support hfs)
  have hgi : Integrable (T g) (volume : Measure (ℝ × ℝ)) :=
    weightedPhysicalTube_integrable_four g hε hσ hσ1 hwidth hj hg.continuous hgb
      (cutoff_zero_beyond_support hgs)
  have hsplit : T χ = fun p => (A:ℂ) • (T f p - T g p) := by
    funext p
    simp only [T,tubeWeightedAction,he,Complex.ofReal_mul,Complex.ofReal_sub,
      mul_smul]
    exact congrArg (fun X : PhysOp 4 => (A:ℂ) • X)
      (sub_smul (f (tubeCoordinate ε p):ℂ) (g (tubeCoordinate ε p):ℂ)
        (tubeWeight ε R⁻¹ p.1 p.2 R j • globalShearFamily 4 ε hσ p))
  change ‖∫ p, T χ p‖ ≤ A * (C+D)
  rw [hsplit,integral_smul,integral_sub hfi hgi,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hA]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hCf R hR) (hDg R hR))) hA.le

#print axioms cutoff_zero_beyond_support
#print axioms split_tube_cutoff
#print axioms tube_bound_of_normalized
end Flandrin.OpposingGlobal

