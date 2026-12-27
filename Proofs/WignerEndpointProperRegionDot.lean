module
public import SchwartzSubgraph
public import CarrierEstimate

@[expose] public section

/-! Paper I, Lemma 3.7. Exact complementary Wigner form for a proper
projection interval. The general region pairing proof is adapted from
the author's pinned SchwartzSubgraph; full vertical fibres off D are
retained. The restricted test space is the compactly supported Schwartz
submodule, not a formal substitute for the actual test vectors. -/
noncomputable section
open MeasureTheory Set Wigner.Fock
open scoped ComplexConjugate SchwartzMap

namespace Wigner.NegativeCorrection

def endpointRegionPairingDot (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ z in s, wignerLp 1 (u.toLp 2) (v.toLp 2) z

private theorem endpointRegionPairingDot_swap (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) :
    endpointRegionPairingDot s v u = conj (endpointRegionPairingDot s u v) := by
  unfold endpointRegionPairingDot
  simp_rw [wignerLp_swap 1 (u.toLp 2) (v.toLp 2)]
  exact integral_conj

private theorem endpointRegionPairingDot_add (s : Set ℂ) (u v w : 𝓢(ℝ, ℂ)) :
    endpointRegionPairingDot s (u + v) w = endpointRegionPairingDot s u w + endpointRegionPairingDot s v w := by
  unfold endpointRegionPairingDot
  rw [← integral_add (plane_wigner_integrable one_pos u w).integrableOn
    (plane_wigner_integrable one_pos v w).integrableOn]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add]
  simp only [SchwartzMap.toLpCLM_apply, wignerLp_inner, inner_add_right, mul_add]

private theorem endpointRegionPairingDot_smul (s : Set ℂ) (a : ℂ) (u v : 𝓢(ℝ, ℂ)) :
    endpointRegionPairingDot s (a • u) v = a * endpointRegionPairingDot s u v := by
  unfold endpointRegionPairingDot
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply]
  simp only [wignerLp_inner, inner_smul_right, mul_left_comm]

def endpointRegionFormDot (s : Set ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := endpointRegionPairingDot s u
      map_add' := fun v w => by
        rw [endpointRegionPairingDot_swap s (v + w) u, endpointRegionPairingDot_add, map_add,
          endpointRegionPairingDot_swap s v u, endpointRegionPairingDot_swap s w u]
      map_smul' := fun a v => by
        rw [endpointRegionPairingDot_swap s (a • v) u, endpointRegionPairingDot_smul, map_mul, endpointRegionPairingDot_swap s v u, smul_eq_mul] }
  map_add' u v := by
    apply LinearMap.ext
    exact fun w => endpointRegionPairingDot_add s u v w
  map_smul' a u := by
    apply LinearMap.ext
    exact fun v => endpointRegionPairingDot_smul s a u v


def endpointProperRegionDot (D : Set ℝ) (f : ℝ → ℝ) : Set ℂ :=
  {z | z.re∉D ∨ z.im<f z.re}

theorem endpointProperRegion_measurable_dot {D : Set ℝ} {f : ℝ → ℝ}
    (hD : MeasurableSet D) (hf : Measurable f) :
    MeasurableSet (endpointProperRegionDot D f) := by
  exact (hD.preimage Complex.continuous_re.measurable).compl.union
    (measurableSet_lt Complex.continuous_im.measurable
      (hf.comp Complex.continuous_re.measurable))

def endpointProperFormDot (D : Set ℝ) (f : ℝ → ℝ) :
    𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ) →ₗ⋆[ℂ] ℂ :=
  endpointRegionFormDot (endpointProperRegionDot D f)

theorem endpointProperForm_apply_dot (D : Set ℝ) (f : ℝ → ℝ) (u v : 𝓢(ℝ,ℂ)) :
    endpointProperFormDot D f u v =
      ∫ z in endpointProperRegionDot D f,wignerLp 1 (u.toLp 2) (v.toLp 2) z := rfl

theorem endpointProperForm_hermitian_dot (D : Set ℝ) (f : ℝ → ℝ)
    (u v : 𝓢(ℝ,ℂ)) :
    endpointProperFormDot D f v u = conj (endpointProperFormDot D f u v) :=
  endpointRegionPairingDot_swap _ u v

def endpointSupportedSchwartzDot (I : Set ℝ) : Submodule ℂ 𝓢(ℝ,ℂ) where
  carrier := {u | ∃ S : Set ℝ, IsCompact S ∧ S⊆I ∧ ∀ t∉S,u t=0}
  zero_mem' := ⟨∅,isCompact_empty,empty_subset _,by simp⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨S,hS,hSI,hu⟩ := hu
    obtain ⟨T,hT,hTI,hv⟩ := hv
    refine ⟨S∪T,hS.union hT,union_subset hSI hTI,?_⟩
    intro t ht
    have h := not_or.mp (show ¬(t∈S∨t∈T) from ht)
    simp [SchwartzMap.add_apply,hu t h.1,hv t h.2]
  smul_mem' := by
    intro c u hu
    obtain ⟨S,hS,hSI,hu⟩ := hu
    exact ⟨S,hS,hSI,fun t ht=>by simp [SchwartzMap.smul_apply,hu t ht]⟩

abbrev EndpointTestsDot (I : Set ℝ) := endpointSupportedSchwartzDot I

def endpointRestrictedFormDot (D : Set ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    EndpointTestsDot I →ₗ[ℂ] EndpointTestsDot I →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := fun v => endpointProperFormDot D f u.val v.val
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }
  map_add' u v := by ext w; simp
  map_smul' c u := by ext w; simp

theorem endpointRestrictedForm_hermitian_dot (D : Set ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (u v : EndpointTestsDot I) :
    endpointRestrictedFormDot D f I v u=conj (endpointRestrictedFormDot D f I u v) :=
  endpointProperForm_hermitian_dot D f u.val v.val

theorem endpointRestrictedForm_apply_dot (D : Set ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) (u v : EndpointTestsDot I) :
    endpointRestrictedFormDot D f I u v =
      ∫ z in endpointProperRegionDot D f,wignerLp 1 (u.val.toLp 2) (v.val.toLp 2) z :=
  rfl

#print axioms endpointProperRegion_measurable_dot
#print axioms endpointProperForm_apply_dot
#print axioms endpointProperForm_hermitian_dot
#print axioms endpointRestrictedForm_apply_dot
#print axioms endpointRestrictedForm_hermitian_dot
end Wigner.NegativeCorrection
