module
public import NegativeCorrection
public import WalkChirp
public import WalkFourier
public import PlaneChart

@[expose] public section

/-!
# Schwartz-preserving physical rotations

For an unbounded set the operator pairing may initially be given only
on Schwartz tests. Build the physical rotation from quadratic phases and
the Fourier quarter turn, tracking both the unitary on L² and its action
on Schwartz space. The phase convention agrees with WalkChirp and WalkFourier.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Wigner.Fock Wigner.Walk MeasureTheory Filter Real FourierTransform
open scoped SchwartzMap

def SchwartzAction (R : ℂ → ℂ) : Prop :=
  ∃ (U : WaveSpace ≃ₗᵢ[ℂ] WaveSpace) (T : 𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ)),
    (∀ f : 𝓢(ℝ,ℂ), (T f).toLp 2 (volume : Measure ℝ) = U (f.toLp 2 volume)) ∧
    ∀ f g z, wignerLp 1 (U f) (U g) (R z) = wignerLp 1 f g z

theorem SchwartzAction.comp {R S : ℂ → ℂ} (hr : SchwartzAction R) (hs : SchwartzAction S) :
    SchwartzAction (R ∘ S) := by
  obtain ⟨U,T,ht,hu⟩ := hr
  obtain ⟨V,W,hw,hv⟩ := hs
  refine ⟨V.trans U,T.comp W,fun f => ?_,fun f g z => (hu _ _ _).trans (hv f g z)⟩
  rw [LinearMap.comp_apply,ht,hw]
  rfl

theorem schwartz_chirp (c : ℝ) : SchwartzAction (phaseChirp c) := by
  have hh : Function.HasTemperateGrowth (chirpPhase c) :=
    Complex.hasTemperateGrowth_exp_mul_I.comp (f := fun x : ℝ => c*x^2/2) (by simp only [div_eq_mul_inv]; fun_prop)
  let T : 𝓢(ℝ,ℂ) →L[ℂ] 𝓢(ℝ,ℂ) := SchwartzMap.smulLeftCLM ℂ (chirpPhase c)
  refine ⟨waveChirp c,T.toLinearMap,?_,?_⟩
  · intro f
    apply Lp.ext
    filter_upwards [(T f).coeFn_toLp (p:=2) (by norm_num) volume,
      waveChirp_ae c (f.toLp 2 volume), f.coeFn_toLp (p:=2) (by norm_num) volume]
      with x hx hy hz
    change (T f).toLp 2 volume x = _
    rw [hx,hy,hz]
    exact SchwartzMap.smulLeftCLM_apply_apply hh f x
  · intro f g z
    rw [wignerLp_inner,wignerLp_inner]
    simp only [phaseChirp,parity_waveChirp,LinearIsometryEquiv.inner_map_map]

private theorem schwartz_dilation {r : ℝ} (hr : 0 < r) :
    ∃ T : 𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ), ∀ f : 𝓢(ℝ,ℂ),
      (T f).toLp 2 (volume : Measure ℝ) = waveDilation hr (f.toLp 2 volume) := by
  let R : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => r*x
      invFun := fun x => x/r
      left_inv := fun x => mul_div_cancel_left₀ x hr.ne'
      right_inv := fun x => mul_div_cancel₀ x hr.ne'
      map_add' := fun x y => mul_add r x y
      map_smul' := fun a x => mul_left_comm r a x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let T : 𝓢(ℝ,ℂ) →L[ℂ] 𝓢(ℝ,ℂ) :=
    (√r:ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R
  refine ⟨T.toLinearMap,fun f => ?_⟩
  have hs : ∀ᵐ x : ℝ, f.toLp 2 volume (r*x) = f (r*x) :=
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (f.coeFn_toLp (p:=2) (by norm_num) volume)
  apply Lp.ext
  filter_upwards [(T f).coeFn_toLp (p:=2) (by norm_num) volume,
    waveDilation_ae hr (f.toLp 2 volume),hs] with x hx hy hz
  change (T f).toLp 2 volume x = _
  rw [hx,hy,hz]
  rfl

theorem schwartz_quarter : SchwartzAction phaseQuarter := by
  obtain ⟨T,hT⟩ := schwartz_dilation (show 0 < (2*π)⁻¹ by positivity)
  refine ⟨quarterFourier,T.comp (SchwartzMap.fourierTransformCLM ℂ).toLinearMap,?_,?_⟩
  · intro f
    change (T (𝓕 f)).toLp 2 volume = waveDilation (show 0 < (2*π)⁻¹ by positivity) (𝓕 (f.toLp 2 volume))
    rw [hT,SchwartzMap.toLp_fourier_eq]
  · intro f g z
    rw [wignerLp_inner,wignerLp_inner,phaseQuarter,quarterFourier_parity,
      LinearIsometryEquiv.inner_map_map]

#print axioms schwartz_chirp
#print axioms schwartz_quarter

open Set

private def planarTurn (a b : ℝ) (z : ℂ) : ℂ :=
  ⟨a*z.re + b*z.im, -b*z.re + a*z.im⟩

private theorem schwartz_turn (a b : ℝ) (h : a^2+b^2 = 1) :
    SchwartzAction (planarTurn a b) := by
  by_cases hb : b = 0
  · subst b
    have ha : a = 1 ∨ a = -1 := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp _)
      linarith
    cases ha with
    | inl he =>
      subst a
      have hid : planarTurn 1 0 = id := by
        funext z
        apply Complex.ext <;> simp [planarTurn]
      rw [hid]
      exact ⟨LinearIsometryEquiv.refl ℂ _, LinearMap.id,fun _ => rfl,fun _ _ _ => rfl⟩
    | inr he =>
      subst a
      have hid : planarTurn (-1) 0 = phaseQuarter ∘ phaseQuarter := by
        funext z
        apply Complex.ext <;> simp [planarTurn,phaseQuarter]
      rw [hid]
      exact schwartz_quarter.comp schwartz_quarter
  let c := (1+a)/b
  have h₁ : b*c = 1+a := mul_div_cancel₀ _ hb
  have h₂ : c*(a-1) = -b := by
    unfold c
    rw [div_mul_eq_mul_div,div_eq_iff hb]
    nlinarith
  have he : planarTurn a b = phaseChirp c ∘ phaseQuarter ∘
      phaseChirp b ∘ phaseQuarter ∘ phaseChirp c := by
    funext z
    apply Complex.ext <;> simp only [planarTurn,phaseChirp,Function.comp_apply,phaseQuarter]
    · linear_combination -z.re * h₁
    · linear_combination -(c*z.re + z.im) * h₁ - z.re * h₂
  rw [he]
  exact (schwartz_chirp c).comp (schwartz_quarter.comp
    ((schwartz_chirp b).comp (schwartz_quarter.comp (schwartz_chirp c))))

theorem schwartz_rotation (θ : ℝ) : SchwartzAction (planeRotation θ) := by
  let w := circleMap 0 1 θ
  have hn : w.re^2 + (-w.im)^2 = 1 := by
    rw [neg_sq,sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    simp [w]
  have he : ⇑(planeRotation θ) = planarTurn w.re (-w.im) := by
    funext z
    change w*z = _
    apply Complex.ext <;> simp [planarTurn] <;> ring
  rw [he]
  exact schwartz_turn _ _ hn

theorem rotation_integrals {K S : Set ℂ} {θ : ℝ}
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] S) :
    ∃ T : 𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ), Function.Injective T ∧
      ∀ u v : 𝓢(ℝ,ℂ), (∫ z in K, wignerLp 1 ((T u).toLp 2) ((T v).toLp 2) z) =
        ∫ z in S, wignerLp 1 (u.toLp 2) (v.toLp 2) z := by
  obtain ⟨U,T,hT,hU⟩ := schwartz_rotation θ
  refine ⟨T,?_,?_⟩
  · intro x y h
    apply SchwartzMap.injective_toLp (p := 2) (by norm_num) (volume : Measure ℝ)
    apply U.injective
    rw [← hT, ← hT, h]
  · intro u v
    have hm := (planeRotation θ).measurePreserving
    have hemb := hm.measurable.measurableEmbedding (planeRotation θ).injective
    rw [hT,hT,← hm.setIntegral_preimage_emb hemb]
    simp_rw [hU]
    exact setIntegral_congr_set he

/-- Apply this to the complements of the original set and its rotated
representative. The hypotheses permit either a cylindrical or an
epigraph description and allow changes on null sets. -/
theorem rotation_index {K S : Set ℂ} {θ : ℝ}
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] S)
    {A B : 𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ) →ₗ⋆[ℂ] ℂ} {k : ℕ}
    (hA : ∀ u, (A u u).re =
      (∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re)
    (hB : ∀ u, (B u u).re =
      (∫ z in S, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re)
    (hk : IndexLE A k) : IndexLE B k := by
  obtain ⟨T,hi,hT⟩ := rotation_integrals he
  intro v hv hneg
  apply hk (T ∘ v) (hv.map' T (LinearMap.ker_eq_bot.mpr hi))
  intro x hx hx0
  rw [Set.range_comp,Submodule.span_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [hA,hT,← hB]
  exact hneg _ hy (fun hy0 => hx0 (by rw [hy0,map_zero]))

#print axioms schwartz_rotation
#print axioms rotation_integrals
#print axioms rotation_index
/-- The rotation used by the geometric reduction preserves the index
of the two complementary forms, for every finite bound. -/
theorem rotation_complement_index_iff {K S : Set ℂ} {θ : ℝ}
    (he : planeRotation θ ⁻¹' K =ᵐ[volume] S)
    {A B : 𝓢(ℝ,ℂ) →ₗ[ℂ] 𝓢(ℝ,ℂ) →ₗ⋆[ℂ] ℂ} (k : ℕ)
    (hA : ∀ u, (A u u).re =
      (∫ z in Kᶜ, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re)
    (hB : ∀ u, (B u u).re =
      (∫ z in Sᶜ, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re) :
    IndexLE A k ↔ IndexLE B k := by
  have hm : planeRotation θ ⁻¹' Kᶜ =ᵐ[volume] Sᶜ := by
    filter_upwards [he] with z hz using not_congr hz
  have hi := (planeRotation (-θ)).measurePreserving.quasiMeasurePreserving.preimage_ae_eq hm.symm
  have hcancel : planeRotation (-θ) ⁻¹' (planeRotation θ ⁻¹' Kᶜ) = Kᶜ := by
    ext z
    change circleMap 0 1 θ * (circleMap 0 1 (-θ) * z) ∈ Kᶜ ↔ z ∈ Kᶜ
    rw [← mul_assoc,circleMap_zero_mul]
    simp [circleMap]
  rw [hcancel] at hi
  exact ⟨rotation_index hm hA hB, rotation_index hi hB hA⟩

#print axioms rotation_complement_index_iff
end Wigner.NegativeCorrection
