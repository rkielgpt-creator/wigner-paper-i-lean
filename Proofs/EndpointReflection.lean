module
public import UnboundedForward
public import ReflectedWigner

@[expose] public section

/-! Reflection of the position coordinate preserves the finite negative
index on Schwartz tests. Conjugation of test functions reflects momentum.
Composing it with the half turn reverses position alone. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Wigner.Fock Wigner.Walk MeasureTheory Filter Set
open scoped SchwartzMap ComplexConjugate

private def endpointConj : 𝓢(ℝ,ℂ) →L[ℝ] 𝓢(ℝ,ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

private theorem endpointConj_apply (u : 𝓢(ℝ,ℂ)) (x : ℝ) :
    endpointConj u x = conj (u x) := rfl

private theorem endpointConj_twice (u : 𝓢(ℝ,ℂ)) :
    endpointConj (endpointConj u) = u := by
  ext x : 1
  exact starRingEnd_self_apply (u x)

private theorem endpointConj_smul (c : ℂ) (u : 𝓢(ℝ,ℂ)) :
    endpointConj (c • u) = conj c • endpointConj u := by
  ext x : 1
  exact map_mul (conj : ℂ →+* ℂ) c (u x)

private theorem endpointConj_ae (u : 𝓢(ℝ,ℂ)) :
    ⇑((endpointConj u).toLp 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun x => conj (u.toLp 2 (volume : Measure ℝ) x) := by
  filter_upwards [(endpointConj u).coeFn_toLp (p := 2) (by norm_num) volume,
    u.coeFn_toLp (p := 2) (by norm_num) volume] with x hx hy
  rw [hx,hy,endpointConj_apply]

private theorem endpointConj_form (K : Set ℂ) (u : 𝓢(ℝ,ℂ)) :
    complementRegionForm K (endpointConj u) (endpointConj u) =
      conj (complementRegionForm ((conj : ℂ → ℂ) ⁻¹' K) u u) := by
  rw [complementRegionForm_apply,complementRegionForm_apply,
    ← reflection_preserving.setIntegral_preimage_emb Complex.conjLIE.toHomeomorph.measurableEmbedding,
    ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (wignerLp_reflected 1 (u.toLp 2) (u.toLp 2) _ _ (endpointConj_ae u) (endpointConj_ae u)))

theorem endpoint_conjugate_index {K : Set ℂ} {k : ℕ} (hk : IndexLE (complementRegionForm K) k) :
    IndexLE (complementRegionForm ((conj : ℂ → ℂ) ⁻¹' K)) k := by
  intro v hv hneg
  have hlin : LinearIndependent ℂ (endpointConj ∘ v) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he := congrArg endpointConj hc
    simp only [map_sum,endpointConj_smul,Function.comp_apply,endpointConj_twice,map_zero] at he
    have hi := Fintype.linearIndependent_iff.mp hv (fun j => conj (c j)) he i
    simpa using congrArg (conj : ℂ → ℂ) hi
  apply hk _ hlin
  intro x hx hne
  have hmem : endpointConj x ∈ Submodule.span ℂ (Set.range v) := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun j => conj (c j),?_⟩
    simp only [map_sum,endpointConj_smul,Function.comp_apply,endpointConj_twice]
  have hn : endpointConj x ≠ 0 := by
    intro he
    apply hne
    rw [← endpointConj_twice x,he,map_zero]
  have hr := congrArg Complex.re (endpointConj_form K (endpointConj x))
  rw [endpointConj_twice,Complex.conj_re] at hr
  rw [hr]
  exact hneg _ hmem hn

/-- Position reflection on a restricted epigraph, with no assumptions
about the values of its defining function outside the domain. -/
theorem endpoint_position_index {D : Set ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hk : IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k) :
    IndexLE (complementRegionForm
      {z : ℂ | -z.re ∈ D ∧ f (-z.re) ≤ z.im}) k := by
  let K := {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}
  have hid : planeRotation Real.pi ⁻¹' K =ᵐ[volume] (fun z : ℂ => -z) ⁻¹' K := by
    apply EventuallyEqSet.of_eq
    ext z
    change circleMap 0 1 Real.pi * z ∈ K ↔ -z ∈ K
    rw [circleMap_zero,Complex.exp_pi_mul_I,Complex.ofReal_one,one_mul,neg_one_mul]
  have hr := endpoint_conjugate_index ((complementRegionForm_rotation hid k).mp hk)
  have he : (conj : ℂ → ℂ) ⁻¹' ((fun z : ℂ => -z) ⁻¹' K) =
      {z : ℂ | -z.re ∈ D ∧ f (-z.re) ≤ z.im} := by
    ext z
    simp [K]
  rwa [he] at hr

#print axioms endpoint_conjugate_index
#print axioms endpoint_position_index
end Wigner.NegativeCorrection
