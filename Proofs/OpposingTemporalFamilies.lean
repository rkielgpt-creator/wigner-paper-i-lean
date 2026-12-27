module
public import OpposingTemporalRectangles

@[expose] public section

/-!
Uniform ordinary derivative bounds over compact parameter sets for a
smooth family of physical amplitudes.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

abbrev Parametric (F : ℝ → Family) :=
  ContDiff ℝ ∞ (fun q : ℝ × ℝ × Plane => F q.1 q.2.1 q.2.2)

theorem parametric_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → (ℝ × Plane) → E} (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × Plane => fderiv ℝ (F p.1) p.2) := by
  have he : ContDiff ℝ ∞
      (Function.uncurry (fun p : ℝ × ℝ × Plane => F p.1)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact he.fderiv contDiff_snd (by simp)

variable {S : Set Plane} {a b R C D w : ℝ} {n : ℕ} {F : ℝ → Family}

theorem Parametric.spatial (hf : Parametric F) (i : Bool) :
    Parametric (fun x => Stationary.spatial i (F x)) :=
  (parametric_derivative (F:=fun x => Function.uncurry (F x)) hf).clm_apply contDiff_const

theorem Ordinary.increase {G : Family} (h : Ordinary S 1 w n C G)
    (hd : C ≤ D) : Ordinary S 1 w n D G := by
  induction n generalizing C D G with
  | zero =>
    refine zero_iff.mpr (fun z hz => ?_)
    obtain ⟨h₀,h₁,h₂⟩ := zero_iff.mp h z hz
    exact ⟨h₀.trans hd,h₁.trans (mul_le_mul_of_nonneg_right hd zero_le_one),
      h₂.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))⟩
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := succ_iff.mp h
    exact succ_iff.mpr ⟨ih h₀ hd,fun i => ih (h₁ i) (mul_le_mul_of_nonneg_right hd zero_le_one)⟩

theorem Parametric.ordinary (hf : Parametric F) (R a b : ℝ) (hs : IsCompact S) (n : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ band R, ∀ w ∈ [[a,b]], Ordinary S 1 w n C (F x) := by
  induction n generalizing F with
  | zero =>
    have ht : IsCompact (band R ×ˢ ([[a,b]] ×ˢ S)) :=
      isCompact_Icc.prod (isCompact_uIcc.prod hs)
    have hd := parametric_derivative (F:=fun x => Function.uncurry (F x)) hf
    have he := parametric_derivative (F:=fun x => fderiv ℝ (Function.uncurry (F x))) hd
    obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn hf.continuous.continuousOn
    obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn hd.continuous.continuousOn
    obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn he.continuous.continuousOn
    let M := max 1 (max A (max B C))
    have ha : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hb : B ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hc : C ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨M,le_max_left _ _,fun x hx w hw => Ordinary.zero_iff.mpr (fun z hz => ?_)⟩
    have hq : (x,w,z) ∈ band R ×ˢ ([[a,b]] ×ˢ S) := ⟨hx,hw,hz⟩
    simp only [differential_bounds,mul_one,one_pow]
    exact ⟨(hA _ hq).trans ha,(hB _ hq).trans hb,(hC _ hq).trans hc⟩
  | succ n ih =>
    obtain ⟨A,hA,h₀⟩ := ih hf
    obtain ⟨B,_,h₁⟩ := ih (hf.spatial true)
    obtain ⟨C,_,h₂⟩ := ih (hf.spatial false)
    let M := max A (max B C)
    have ha : A ≤ M := le_max_left _ _
    have hb : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hc : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨M,hA.trans ha,fun x hx w hw =>
      Ordinary.succ_iff.mpr ⟨(h₀ x hx w hw).increase ha,?_⟩⟩
    rw [mul_one]
    rintro (_|_)
    · exact (h₂ x hx w hw).increase hc
    · exact (h₁ x hx w hw).increase hb

end Flandrin.OpposingTemporal.Stationary
