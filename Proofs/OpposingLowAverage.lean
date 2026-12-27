module
public import OpposingLowPrimitive

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b C : ℝ}

theorem integral_jet (n : ℕ) (f : E × ℝ → F) (h : ContDiff ℝ ∞ f)
    (x : E) (hb : ∀ t ∈ [[a,b]], ‖iteratedFDeriv ℝ n (fun y => f (y,t)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in a..b, f (y,t)) x‖ ≤ C * |b-a| := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hb t (uIoc_subset_uIcc ht))
  | succ n ih =>
    let d := fun p : E × ℝ => fderiv ℝ (fun y => f (y,p.2)) p.1
    have hd : ContDiff ℝ ∞ d := by
      let g := fun p : E × ℝ => fun y : E => f (y,p.2)
      have hg : ContDiff ℝ ∞ (Function.uncurry g) :=
        h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact hg.fderiv contDiff_fst (by simp)
    have he : fderiv ℝ (fun y => ∫ t in a..b, f (y,t)) =
        fun y => ∫ t in a..b, d (y,t) := by
      funext y
      exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (f:=fun y t => f (y,t)) univ_mem
        (h.of_le (by simp)).contDiffOn).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
    refine ih d hd ?_
    intro t ht
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (fun y => f (y,t))) x‖ ≤ C
    rw [norm_iteratedFDeriv_fderiv]
    exact hb t ht

theorem average_control {S : Set E} {f : ι → E × ℝ → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : Control S (fun j : ι × ↥([[a,b]]) => fun x => f j.1 (x,j.2))) :
    Control S (fun i y => ∫ t in a..b, f i (y,t)) := by
  refine ⟨fun i x _ => (hf i).parametric_intervalIntegral.contDiffAt,fun n => ?_⟩
  obtain ⟨C,hC,hb⟩ := hc.bounds n
  exact ⟨C*|b-a|,by positivity,fun i x hx =>
    integral_jet n (f i) (hf i) x (fun t ht => hb (i,⟨t,ht⟩) x hx)⟩

theorem fixed_control {S : Set E} {f : ι → E × ℝ → F}
    (hs : IsCompact S) (h : Control (S ×ˢ [[a,b]]) f) :
    Control S (fun j : ι × ↥([[a,b]]) => fun x => f j.1 (x,j.2)) := by
  let J := ι × ↥([[a,b]])
  have hc := constant_compact S isCompact_uIcc (f:=fun j : J => (j.2:ℝ))
    (fun j => j.2.property)
  exact (h.pre (fun j : J => j.1)).comp
    (pair (Control.fixed J hs contDiff_id) hc) (fun j _ hx => ⟨hx,j.2.property⟩)

end Flandrin.OpposingTemporal.Stationary.Low
