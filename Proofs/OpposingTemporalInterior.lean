module
public import OpposingTemporalFixed

@[expose] public section

/-!
Interior support and ordinary derivatives of H give the endpoint conditions
and derivative estimates for every output-energy integration.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

def interior (a b c d z₀ z₁ : ℝ) (F : Family) :=
  tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ (Icc z₀ z₁ ×ˢ Ioo c d)

variable {a b c d z₀ z₁ w z t p C : ℝ} {F : Family} {n : ℕ}

theorem interior.subset (h : interior a b c d z₀ z₁ F) :
    tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ box c d z₀ z₁ :=
  h.trans (prod_mono Subset.rfl (prod_mono Subset.rfl Ioo_subset_Icc_self))

theorem interior.spatial (h : interior a b c d z₀ z₁ F) (i : Bool) :
    interior a b c d z₀ z₁ (Stationary.spatial i F) :=
  (tsupport_fderiv_apply_subset ℝ (f:=Function.uncurry F) ((0,axis i):ℝ × Plane)).trans h

theorem interior.endpoints (h : interior a b c d z₀ z₁ F) (w z : ℝ) :
    F w (z,c) = 0 ∧ F w (z,d) = 0 := by
  constructor
  · by_contra hn
    exact lt_irrefl _ (h (subset_tsupport _ (show (w,z,c) ∈ Function.support (Function.uncurry F)
      from hn))).2.2.1
  · by_contra hn
    exact lt_irrefl _ (h (subset_tsupport _ (show (w,z,d) ∈ Function.support (Function.uncurry F)
      from hn))).2.2.2

theorem output_deriv (hf : SmoothFamily F) (w z t : ℝ) :
    HasDerivAt (fun u => F w (z,u)) (spatial false F w (z,t)) t := by
  rw [spatial.eq_dir hf]
  exact (hf.diff w (z,t)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id' t))

theorem output_amplitude (hf : SmoothFamily F) (hs : interior a b c d z₀ z₁ F)
    (hc : c ≤ d) (hz : z ∈ Icc z₀ z₁) (hd : Ordinary (box c d z₀ z₁) p w (n+2) C F) :
    amplitude c d C p (fun u => F w (z,u)) := by
  have hu := spatial.smooth hf false
  have hv := spatial.smooth hu false
  have h₁ := (Ordinary.succ_iff.mp hd).2 false
  have h₂ := (Ordinary.succ_iff.mp h₁).2 false
  have hu' := hs.spatial false
  refine ⟨fun t => spatial false F w (z,t),fun t => spatial false (spatial false F) w (z,t),
    fun t _ => output_deriv hf w z t,fun t _ => output_deriv hu w z t,
    ((hv.diff w).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn,
    (hs.endpoints w z).1,(hs.endpoints w z).2,(hu'.endpoints w z).1,(hu'.endpoints w z).2,?_⟩
  intro t ht
  rw [uIcc_of_le hc] at ht
  have hm : (z,t) ∈ box c d z₀ z₁ := ⟨hz,ht⟩
  exact ⟨(hd.jet hf).point hm,(h₁.jet hu).point hm,
    ((h₂.jet hv).point hm).trans (le_of_eq (by ring))⟩

end Flandrin.OpposingTemporal.Stationary
