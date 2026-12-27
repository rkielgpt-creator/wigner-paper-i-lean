module
public import WignerOpposingSeparatedEnergyDensityDot
public import PaperOneTrapassoFiniteKernelOperator

@[expose] public section

/-! Pass the actual compact interior Schwartz pair bound to the
genuine finite-kernel L² operator. The existing native project
FiniteRectKernel construction is reused; no assumed operator is
introduced. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Wigner.PaperOneTrapasso Set MeasureTheory Filter SchwartzMap
open scoped SchwartzMap ComplexConjugate Topology

theorem separatedFiniteKernel_pair_representatives_dot (D : FiniteRectKernelDot)
    (u v : PhysicalKernelL2Dot) (f g : ℝ→ℂ)
    (hf : (u:ℝ→ℂ)=ᵐ[volume] f) (hg : (v:ℝ→ℂ)=ᵐ[volume] g) :
    inner ℂ v (finiteKernelOperatorDot D u)=
      schurPairDot volume volume D.K f g := by
  rw [finiteKernelOperator_pair_dot]
  unfold schurPairDot
  apply integral_congr_ae
  have h1 := (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))).ae ((kernelL2Rep_ae_dot u).symm.trans hf)
  have h2 := (Measure.quasiMeasurePreserving_fst (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))).ae ((kernelL2Rep_ae_dot v).symm.trans hg)
  filter_upwards [h1,h2] with w hwu hwv
  rw [hwu,hwv]

theorem separatedFiniteKernel_pair_mask_dot (D : FiniteRectKernelDot) (W : ℝ)
    (hout : D.output=separatedEnergyIntervalDot W) (hin : D.input=separatedEnergyIntervalDot W)
    (f g : ℝ→ℂ) :
    schurPairDot volume volume D.K ((separatedEnergyIntervalDot W).indicator f)
      ((separatedEnergyIntervalDot W).indicator g)=schurPairDot volume volume D.K f g := by
  unfold schurPairDot
  apply integral_congr_ae
  filter_upwards with w
  by_cases h₁ : w.1∈separatedEnergyIntervalDot W
  · by_cases h₂ : w.2∈separatedEnergyIntervalDot W
    · simp [Set.indicator_of_mem h₁,Set.indicator_of_mem h₂]
    · have hK := D.support w (Or.inr (hin.symm ▸ h₂))
      simp [hK]
  · have hK := D.support w (Or.inl (hout.symm ▸ h₁))
    simp [hK]

theorem separatedSchwartzMask_norm_le_dot (W : ℝ) (f : 𝓢(ℝ,ℂ)) :
    let S := separatedEnergyIntervalDot W
    let h := (f.memLp 2 two_ne_zero volume).indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
    ‖h.toLp (S.indicator (f:ℝ→ℂ))‖≤‖f.toLp 2 volume‖ := by
  let S := separatedEnergyIntervalDot W
  have hf := f.memLp 2 two_ne_zero volume
  have hg := hf.indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
  change ‖hg.toLp _‖≤_
  rw [SchwartzMap.toLp_of_ne_zero _ two_ne_zero,Lp.norm_toLp,Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_indicator_le _ measurableSet_Ioo.nullMeasurableSet)

/-- The hypothesis is a pair estimate on genuine smooth, positive-
energy interior tests. Cutoff convergence, exact finite support, and
global Schwartz density prove the operator norm with no additional
analytic bound. -/
theorem separatedFiniteKernel_norm_of_interior_test_dot (D : FiniteRectKernelDot)
    (W C : ℝ) (hC : 0≤C)
    (hout : D.output=separatedEnergyIntervalDot W) (hin : D.input=separatedEnergyIntervalDot W)
    (hTest : ∀ f g : 𝓢(ℝ,ℂ), HasCompactSupport (f:ℝ→ℂ) → HasCompactSupport (g:ℝ→ℂ) →
      tsupport (f:ℝ→ℂ)⊆separatedEnergyIntervalDot W →
      tsupport (g:ℝ→ℂ)⊆separatedEnergyIntervalDot W →
      ‖schurPairDot volume volume D.K f g‖ ≤
        C*Real.sqrt (∫ x,‖f x‖^2)*Real.sqrt (∫ x,‖g x‖^2)) :
    ‖finiteKernelOperatorDot D‖≤C := by
  let T := finiteKernelOperatorDot D
  let S := separatedEnergyIntervalDot W
  have hAllSchwartz (f g : 𝓢(ℝ,ℂ)) :
      ‖inner ℂ (g.toLp 2 volume) (T (f.toLp 2 volume))‖ ≤
        C*‖f.toLp 2 volume‖*‖g.toLp 2 volume‖ := by
    let hF := (f.memLp 2 two_ne_zero volume).indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
    let hG := (g.memLp 2 two_ne_zero volume).indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
    let F := hF.toLp (S.indicator (f:ℝ→ℂ))
    let G := hG.toLp (S.indicator (g:ℝ→ℂ))
    let fₙ (n : ℕ) := separatedCutoffSchwartzDot W n f
    let gₙ (n : ℕ) := separatedCutoffSchwartzDot W n g
    have hf := separatedCutoffSchwartz_tendsto_dot W f
    have hg := separatedCutoffSchwartz_tendsto_dot W g
    have hf' : Tendsto (fun n=> (fₙ n).toLp 2 volume) atTop (𝓝 F) := hf
    have hg' : Tendsto (fun n=> (gₙ n).toLp 2 volume) atTop (𝓝 G) := hg
    have h₁ : Tendsto (fun n=>‖inner ℂ ((gₙ n).toLp 2 volume) (T ((fₙ n).toLp 2 volume))‖)
        atTop (𝓝 ‖inner ℂ G (T F)‖) :=
      (hg'.inner ((T.continuous.tendsto F).comp hf')).norm
    have h₂ : Tendsto (fun n=>C*‖(fₙ n).toLp 2 volume‖*‖(gₙ n).toLp 2 volume‖)
        atTop (𝓝 (C*‖F‖*‖G‖)) := (tendsto_const_nhds.mul hf'.norm).mul hg'.norm
    have hlim : ‖inner ℂ G (T F)‖ ≤ C*‖F‖*‖G‖ := by
      apply le_of_tendsto_of_tendsto h₁ h₂
      filter_upwards with n
      obtain ⟨hfC,hfS⟩ := separatedCutoffSchwartz_support_dot W n f
      obtain ⟨hgC,hgS⟩ := separatedCutoffSchwartz_support_dot W n g
      rw [separatedFiniteKernel_pair_representatives_dot D _ _ (fₙ n) (gₙ n)
        ((fₙ n).coeFn_toLp two_ne_zero volume) ((gₙ n).coeFn_toLp two_ne_zero volume)]
      have hh := hTest (fₙ n) (gₙ n) hfC hgC hfS hgS
      rw [separatedEnergy_norm_toLp_dot ((fₙ n).memLp 2 two_ne_zero volume),
        separatedEnergy_norm_toLp_dot ((gₙ n).memLp 2 two_ne_zero volume)] at hh
      simpa [SchwartzMap.toLp_of_ne_zero _ two_ne_zero] using hh
    have hEq : inner ℂ G (T F)=inner ℂ (g.toLp 2 volume) (T (f.toLp 2 volume)) := by
      rw [separatedFiniteKernel_pair_representatives_dot D F G _ _ hF.coeFn_toLp hG.coeFn_toLp,
        separatedFiniteKernel_pair_mask_dot D W hout hin,
        ←separatedFiniteKernel_pair_representatives_dot D (f.toLp 2 volume) (g.toLp 2 volume)
          f g (f.coeFn_toLp two_ne_zero volume) (g.coeFn_toLp two_ne_zero volume)]
    rw [←hEq]
    exact hlim.trans (mul_le_mul (mul_le_mul_of_nonneg_left (separatedSchwartzMask_norm_le_dot W f) hC)
      (separatedSchwartzMask_norm_le_dot W g) (norm_nonneg _) (by positivity))
  have hD : DenseRange (fun f : 𝓢(ℝ,ℂ)=>f.toLp 2 (volume:Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (p:=2) (by norm_num)
  have hAll (u v : PhysicalKernelL2Dot) : ‖inner ℂ v (T u)‖≤C*‖u‖*‖v‖ := by
    refine hD.induction_on₂ (p:=fun u v => ‖inner ℂ v (T u)‖≤C*‖u‖*‖v‖) ?_ hAllSchwartz u v
    apply isClosed_le
    · exact (continuous_snd.inner (T.continuous.comp continuous_fst)).norm
    · fun_prop
  apply ContinuousLinearMap.opNorm_le_bound T hC
  intro u
  have hh := hAll u (T u)
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hh
  by_cases hz : ‖T u‖=0
  · rw [hz]; positivity
  · have hpos : 0 < ‖T u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hh) hpos

#print axioms separatedFiniteKernel_pair_representatives_dot
#print axioms separatedFiniteKernel_pair_mask_dot
#print axioms separatedSchwartzMask_norm_le_dot
#print axioms separatedFiniteKernel_norm_of_interior_test_dot

end Wigner.Opposing.Tube
