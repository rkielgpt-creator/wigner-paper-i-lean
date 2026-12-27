module
public import UnboundedForward
public import UnboundedUpper

@[expose] public section

/-!
# The unbounded alternative for the Schwartz form

The reverse implication and sharpness use only the physical cylinder
and quadratic estimates. The forward implication has precisely the
two graph hypotheses. Every finite bound gives the same classification.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Wigner.Fock Wigner.Oval Filter
open scoped Pointwise SchwartzMap

variable {K : Set ℂ}

/-- The two normal forms have sharp upper bound one. -/
theorem unboundedNormalForm_sharp (h : unboundedNormalForm K) :
    IsLUB (unitSchwartzValues K) 1 := by
  obtain ⟨θ,h⟩ := h
  rcases h with ⟨J,ho,hn,_,he⟩|⟨a,b,c,ha,he⟩
  · exact (strip_rotated ho hn he).isLUB
  · exact quadratic_rotated ha.le b c he

theorem unboundedNormalForm_index (hc : Convex ℝ K)
    (h : unboundedNormalForm K) (k : ℕ) :
    IndexLE (complementRegionForm K) k := by
  have hpos (u : 𝓢(ℝ,ℂ)) : 0 ≤ (complementRegionForm K u u).re := by
    have hi := plane_wigner_integrable one_pos u u
    rw [complementRegionForm_apply,setIntegral_compl₀ (hc.nullMeasurableSet volume) hi,
      wignerLp_total one_pos hi,Complex.sub_re,schwartz_inner_self]
    exact sub_nonneg.mpr ((sharp_schwartz_bound (unboundedNormalForm_sharp h)).1 u)
  intro v hv hn
  exact (hpos (v 0)).not_gt (hn _ (Submodule.subset_span (Set.mem_range_self 0)) (hv.ne_zero 0))

theorem unbounded_index_classification
    (hproper : ProperIntervalExclusion) (hfull : WholeLineRigidity)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    (k : ℕ) : IndexLE (complementRegionForm K) k ↔ unboundedNormalForm K :=
  ⟨finite_index_unboundedNormalForm hproper hfull hc hi hu,
    fun h => unboundedNormalForm_index hc h k⟩

theorem unboundedNormalForm_smul (h : unboundedNormalForm K) {R : ℝ} (hR : 0 < R) :
    unboundedNormalForm (R • K) := by
  obtain ⟨θ,h⟩ := h
  refine ⟨θ,?_⟩
  rcases h with ⟨J,ho,hn,hc,he⟩|⟨a,b,c,ha,he⟩
  · let J' := (fun x : ℝ => R⁻¹*x) ⁻¹' J
    have ho' : IsOpen J' := ho.preimage (by fun_prop)
    obtain ⟨x,hx⟩ := hn
    have hn' : J'.Nonempty := ⟨R*x,by
      change R⁻¹ * (R*x) ∈ J
      rwa [inv_mul_cancel_left₀ hR.ne']⟩
    refine Or.inl ⟨J',ho',hn',hc.smul_preimage R⁻¹,(rotated_dilation hR he).trans ?_⟩
    filter_upwards with z
    change (R⁻¹ • z).re ∈ J ↔ R⁻¹*z.re ∈ J
    simp only [Complex.real_smul,Complex.re_ofReal_mul]
  · refine Or.inr ⟨a/R,b,R*c, div_pos ha hR,(rotated_dilation hR he).trans ?_⟩
    filter_upwards with z
    change (a*(R⁻¹ • z).re^2 + b*(R⁻¹ • z).re + c ≤ (R⁻¹ • z).im) ↔
        a / R * z.re^2 + b*z.re + R*c ≤ z.im
    simp only [Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    rw [le_inv_mul_iff₀ hR]
    rw [show R*(a*(R⁻¹*z.re)^2 + b*(R⁻¹*z.re) + c) = a/R*z.re^2 + b*z.re + R*c by
      field_simp]

theorem unboundedNormalForm_smul_iff {R : ℝ} (hR : 0 < R) :
    unboundedNormalForm (R • K) ↔ unboundedNormalForm K := by
  refine ⟨fun h => ?_, fun h => unboundedNormalForm_smul h hR⟩
  have hi := unboundedNormalForm_smul h (inv_pos.mpr hR)
  rwa [inv_smul_smul₀ hR.ne'] at hi

theorem unbounded_index_classification_smul
    (hproper : ProperIntervalExclusion) (hfull : WholeLineRigidity)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    IndexLE (complementRegionForm (R • K)) k ↔ unboundedNormalForm K := by
  have hi' : (interior (R • K)).Nonempty := by
    rw [interior_smul₀ hR.ne']
    exact hi.smul_set
  have hu' : ¬ Bornology.IsBounded (R • K) := by
    intro hb
    apply hu
    have h := hb.smul₀ R⁻¹
    rwa [inv_smul_smul₀ hR.ne'] at h
  exact (unbounded_index_classification hproper hfull (hc.smul R) hi' hu' k).trans
    (unboundedNormalForm_smul_iff hR)

#print axioms unboundedNormalForm_sharp
#print axioms unboundedNormalForm_index
#print axioms unbounded_index_classification
#print axioms unboundedNormalForm_smul_iff
#print axioms unbounded_index_classification_smul
end Wigner.NegativeCorrection
