module
public import UnboundedStrips
public import UnboundedRotation

@[expose] public section

/-! Physical rotations and changes on null sets preserve the entire range
of unit Schwartz expectations. The upper bound and its sharpness therefore
transfer together from the canonical regions in Theorem 3.1. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Set Filter Topology MeasureTheory Wigner.Fock Wigner.Oval
open scoped SchwartzMap Pointwise

variable {K S : Set ℂ} {θ : ℝ}

private theorem values_rotation_subset (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) :
    unitSchwartzValues S ⊆ unitSchwartzValues K := by
  obtain ⟨U,T,hT,hU⟩ := schwartz_rotation θ
  rintro r ⟨u,hu,rfl⟩
  refine ⟨T u,by rw [hT,LinearIsometryEquiv.norm_map,hu],?_⟩
  have hm := (planeRotation θ).measurePreserving
  have hemb := hm.measurable.measurableEmbedding (planeRotation θ).injective
  rw [hT,← hm.setIntegral_preimage_emb hemb]
  simp_rw [hU]
  exact congrArg Complex.re (setIntegral_congr_set he)

theorem values_rotation (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) :
    unitSchwartzValues K = unitSchwartzValues S := by
  have hi := (planeRotation (-θ)).measurePreserving.quasiMeasurePreserving.preimage_ae_eq he.symm
  have hcancel : planeRotation (-θ) ⁻¹' (planeRotation θ ⁻¹' K) = K := by
    ext z
    change circleMap 0 1 θ * (circleMap 0 1 (-θ) * z) ∈ K ↔ z ∈ K
    rw [← mul_assoc,circleMap_zero_mul]
    simp [circleMap]
  rw [hcancel] at hi
  exact Set.Subset.antisymm (values_rotation_subset hi) (values_rotation_subset he)

theorem strip_rotated {J : Set ℝ} (hJ : IsOpen J) (hi : J.Nonempty)
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] Complex.re ⁻¹' J) :
    IsGreatest (unitSchwartzValues K) 1 := by
  rw [values_rotation he]
  exact strip_greatest hJ.measurableSet (by rwa [hJ.interior_eq])

theorem quadratic_rotated {a : ℝ} (ha : 0 ≤ a) (b c : ℝ)
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im}) :
    IsLUB (unitSchwartzValues K) 1 := by
  rw [values_rotation he]
  exact quadratic_epigraph_supremum ha b c

theorem rotated_dilation {R : ℝ} (hR : 0 < R)
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) :
    planeRotation θ ⁻¹' (R • K) =ᵐ[volume] (fun z : ℂ => R⁻¹ • z) ⁻¹' S := by
  have ht := (Measure.quasiMeasurePreserving_smul (volume : Measure ℂ)
    (inv_ne_zero hR.ne')).preimage_ae_eq he
  have hK : planeRotation θ ⁻¹' (R • K) =
      (fun z : ℂ => R⁻¹ • z) ⁻¹' (planeRotation θ ⁻¹' K) := by
    ext z
    rw [mem_preimage,mem_smul_set_iff_inv_smul_mem₀ hR.ne',mem_preimage,mem_preimage,map_smul]
  rw [hK]
  exact ht

theorem sharp_schwartz_bound (hs : IsLUB (unitSchwartzValues K) 1) :
    (∀ u : 𝓢(ℝ,ℂ), (∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re ≤
      ‖u.toLp 2 (volume : Measure ℝ)‖^2) ∧
    ∀ b : ℝ, b < 1 → ∃ u : 𝓢(ℝ,ℂ), ‖u.toLp 2 (volume : Measure ℝ)‖ = 1 ∧
      b < (∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re := by
  constructor
  · intro u
    let v := u.toLp 2 (volume : Measure ℝ)
    change (∫ z in K, wignerLp 1 v v z).re ≤ ‖v‖^2
    by_cases hv : v = 0
    · simp [hv,wignerLp_inner]
    have hn := norm_pos_iff.mpr hv
    let α := (↑(‖v‖⁻¹) : ℂ)
    have he : (α • u).toLp 2 (volume : Measure ℝ) = α • v :=
      map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) α u
    have ha : ‖(α • u).toLp 2 (volume : Measure ℝ)‖ = 1 := by
      rw [he,norm_smul,Complex.norm_of_nonneg (inv_pos.mpr hn).le,inv_mul_cancel₀ hn.ne']
    have h : (∫ z in K, wignerLp 1 ((α • u).toLp 2) ((α • u).toLp 2) z).re ≤ 1 :=
      hs.1 ⟨α • u,ha,rfl⟩
    simp_rw [he,wignerLp_smul,integral_const_mul] at h
    unfold α at h
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul,← sq,
      inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hn),mul_one] at h
    exact h
  · intro b hb
    by_contra! h
    apply hb.not_ge
    refine hs.2 ?_
    rintro r ⟨u,hu,rfl⟩
    exact h u hu

#print axioms sharp_schwartz_bound
#print axioms values_rotation
#print axioms rotated_dilation
end Wigner.NegativeCorrection
