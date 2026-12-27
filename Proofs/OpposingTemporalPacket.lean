module
public import OpposingTemporalInterior

@[expose] public section

/-!
A single set of hypotheses for both temporal operator bounds. The
amplitude is measured only in the original coordinates. Tail regularity
for the structured phase follows from the first three U derivatives.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

structure Packet (a b c d z₀ z₁ C L p ρ : ℝ) (H : ℝ → ℝ → ℝ → ℂ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  amp : 0 ≤ C
  scale : 1 ≤ p
  large : p^3 ≤ L
  energyPos : 0 < ρ
  energyLe : ρ ≤ 1
  smooth : SmoothFamily (entry H)
  support : interior a b c d z₀ z₁ (entry H)
  derivatives : ∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) p w 8 C (entry H)

variable {a b c d z₀ z₁ R N C L p ρ μ : ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem Packet.physical (h : Packet a b c d z₀ z₁ C L p ρ H)
    (hR : 1 ≤ R) (hN : 0 ≤ N)
    (ht : Continuous (fun q : ℝ × ℝ × ℝ => Θ q.1 q.2.1 q.2.2))
    (hf : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R N (Θ z w)) :
    Physical a b c d z₀ z₁ R N C L p ρ Θ H := by
  have hc : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.1,q.1,q.2.2)) := by fun_prop
  refine ⟨h.input,h.output,h.time,hR,hN,h.amp,h.scale,h.large,h.energyPos,h.energyLe,
    ht,h.smooth.continuous.comp hc,?_,hf,?_⟩
  · intro w _ z hz
    exact (inside_of_tsupport h.support.subset w z hz).2
  · intro w hw z hz
    rw [uIcc_of_le h.time] at hz
    exact output_amplitude (n:=6) h.smooth h.support h.output hz
      (h.derivatives w (by rwa [uIcc_of_le h.input]))

def outputBounds (α : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (a b c d z₀ z₁ R N : ℝ) :=
  ∀ w ∈ Icc a b, ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d,
    |-α z + du φ t w| ≤ R/2 ∧ |du (du φ) t w| ≤ N ∧ |du (du (du φ)) t w| ≤ N

theorem output_phase (hf : smooth φ) (α γ : ℝ → ℝ) (ρ z w c d : ℝ) :
    phaseJet c d (temporalPhase α γ φ ρ z w)
      (fun t => -α z+du φ t w) (fun t => du (du φ) t w)
      (fun t => du (du (du φ)) t w) := by
  refine ⟨fun t _ => ?_,fun t _ => (hf.left.slice t w).1.const_add (-α z),
    fun t _ => (hf.left.left.slice t w).1,fun t _ =>
      (hf.left.left.left.slice t w).1.continuousAt.continuousWithinAt⟩
  have h := ((((hasDerivAt_id' t).const_mul (α z)).const_sub z).sub_const (γ z*ρ^2*w)).add
    (hf.slice t w).1
  rw [mul_one] at h
  exact h

theorem Packet.structured (h : Packet a b c d z₀ z₁ C L p ρ H)
    (hm : Model μ ρ α γ φ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hb : outputBounds α φ a b c d z₀ z₁ R N) :
    Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H := by
  refine h.physical hR hN ?_ ?_
  · have hg : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.2,q.2.1)) := by fun_prop
    have hf := hm.smoothF.continuous.comp hg
    have ha := hm.smoothA.continuous
    have hc := hm.smoothC.continuous
    unfold temporalPhase
    exact Continuous.add (by fun_prop) hf
  · intro w hw z hz
    rw [uIcc_of_le h.time] at hz
    exact ⟨_,_,_,output_phase hm.smoothF α γ ρ z w c d,
      fun t ht => hb w hw z hz t (by rwa [uIcc_of_le h.output] at ht)⟩

theorem Model.output_bounds_exist (h : Model μ ρ α γ φ) (a b c d z₀ z₁ : ℝ) :
    ∃ R N, 1 ≤ R ∧ 0 ≤ N ∧ outputBounds α φ a b c d z₀ z₁ R N := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=z₀) (b:=z₁)).exists_bound_of_continuousOn
    h.smoothA.continuous.continuousOn
  have hs : IsCompact (Icc c d ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn h.smoothF.left.continuous.continuousOn
  obtain ⟨U,hU⟩ := hs.exists_bound_of_continuousOn h.smoothF.left.left.continuous.continuousOn
  obtain ⟨V,hV⟩ := hs.exists_bound_of_continuousOn h.smoothF.left.left.left.continuous.continuousOn
  refine ⟨1+2*(|A|+|B|),|U|+|V|,le_add_of_nonneg_right (by positivity),by positivity,?_⟩
  intro w hw z hz t ht
  have hi : (t,w) ∈ Icc c d ×ˢ Icc a b := ⟨ht,hw⟩
  simp only [Real.norm_eq_abs] at hA hB hU hV
  refine ⟨(abs_add_le _ _).trans ?_,(hU _ hi).trans ?_,(hV _ hi).trans ?_⟩
  · rw [abs_neg]
    exact (add_le_add (hA _ hz) (hB _ hi)).trans (by linarith [le_abs_self A,le_abs_self B])
  · exact (le_abs_self U).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self V).trans (le_add_of_nonneg_left (abs_nonneg _))

end Flandrin.OpposingTemporal.Stationary
