module
public import WignerSteinStreetActualFineInversePathsDot

@[expose] public section
/-! Uniform exact adjoint control for the three frozen factors of
the reserved outside convolution block. This uses the same
normalized direct Cayley formula, not a radial chart or assumed
uniform bound on physical frame inverses. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

abbrev GammaAdDataDot := (Fin 2→M5) × (Fin 6→ℝ)

def gammaAdModelCLMDot (z:GammaAdDataDot) : V5→L[ℝ] V5 :=
  matrixMulVecCLM (normalizedGammaAdDot (z.1 0) (z.1 1)
    (z.2 0) (z.2 1) (z.2 2) (z.2 3) (z.2 4) (z.2 5))

theorem gammaAdModelCLM_continuous_dot : Continuous gammaAdModelCLMDot := by
  have hA (i : Fin 2) : ContDiff ℝ ∞ (fun z : GammaAdDataDot => z.1 i) :=
    contDiff_pi.mp contDiff_fst i
  have hB (i : Fin 6) : ContDiff ℝ ∞ (fun z : GammaAdDataDot => z.2 i) :=
    contDiff_pi.mp contDiff_snd i
  have hg := normalizedGammaAd_contDiff_dot (hA 0) (hA 1)
    (hB 0) (hB 1) (hB 2) (hB 3) (hB 4) (hB 5)
  exact matrixMulVecCLM.toContinuousLinearMap.continuous.comp hg.continuous

theorem normalizedGammaAd_uniform_action_dot (e:ℝ) :
    ∃ K:ℝ,1≤K∧∀ δ η:ℝ,δ∈Set.Ioc (0:ℝ) 1→η∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e δ η pick→(frameMatrix e δ η pick).det≠0→
      ∀ d h x y:ℝ,0≤d→d≤δ→0≤h→h≤η→|x|≤1→|y|≤1→∀ v:V5,
      ‖normalizedGammaAdDot (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1)
        d h (d/δ) (h/η) x y *ᵥ v‖≤K*‖v‖ := by
  obtain ⟨C,hC,hU⟩:=coarseGenAd_uniform_dot e
  let K0:=max 1 (C*∑ i:Fin 5,∑ j:Fin 5,‖oneEntry i j‖)
  obtain ⟨K,hK⟩:=
    (isCompact_closedBall (0:GammaAdDataDot) K0).exists_bound_of_continuousOn
      gammaAdModelCLM_continuous_dot.continuousOn
  refine ⟨max K 1,le_max_right _ _,?_⟩
  intro δ η hδ hη pick hm hn d h x y hd0 hd hh0 hh hx hy v
  let z:GammaAdDataDot:=(![coarseGenAdDot e δ η pick 0,coarseGenAdDot e δ η pick 1],
    ![d,h,d/δ,h/η,x,y])
  have hA(i:GI):‖coarseGenAdDot e δ η pick i‖≤K0:=
    (M5_norm_entry_bound_dot _ C hC
      (hU δ η ⟨hδ.1.le,hδ.2⟩ ⟨hη.1.le,hη.2⟩ pick hm hn i)).trans (le_max_right _ _)
  have hr:‖d/δ‖≤1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hd0 hδ.1.le)]
    exact (div_le_iff₀ hδ.1).2 (by simpa using hd)
  have hs:‖h/η‖≤1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh0 hη.1.le)]
    exact (div_le_iff₀ hη.1).2 (by simpa using hh)
  have hz:‖z‖≤K0:=by
    rw [Prod.norm_def,max_le_iff]
    constructor
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      fin_cases i
      · exact hA 0
      · exact hA 1
    · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      fin_cases i
      · exact (show ‖d‖ ≤ 1 by simpa [Real.norm_eq_abs,abs_of_nonneg hd0] using hd.trans hδ.2).trans (le_max_left _ _)
      · exact (show ‖h‖ ≤ 1 by simpa [Real.norm_eq_abs,abs_of_nonneg hh0] using hh.trans hη.2).trans (le_max_left _ _)
      · exact hr.trans (le_max_left _ _)
      · exact hs.trans (le_max_left _ _)
      · exact (show ‖x‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hx).trans (le_max_left _ _)
      · exact (show ‖y‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hy).trans (le_max_left _ _)
  have hz':z∈Metric.closedBall (0:GammaAdDataDot) K0:=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have hBound:‖gammaAdModelCLMDot z‖≤K:=hK _ hz'
  change ‖gammaAdModelCLMDot z v‖≤_
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hBound.trans (le_max_left _ _)) (norm_nonneg _))

/-- Fixed three reserve factors following the first inverse fine
factor of the 21st outer block. -/
def reserveSuffixDot (e dj hj dk hk:ℝ) (p:Fin 3→ℝ×ℝ) : Aug :=
  groupMul (gamma e dk hk (p 0).1 (p 0).2)
    (groupMul (gammaInv e dk hk (p 1).1 (p 1).2)
      (gamma e dj hj (p 2).1 (p 2).2))

def reserveSuffixInvDot (e dj hj dk hk:ℝ) (p:Fin 3→ℝ×ℝ) : Aug :=
  groupMul (gammaInv e dj hj (p 2).1 (p 2).2)
    (groupMul (gamma e dk hk (p 1).1 (p 1).2)
      (gammaInv e dk hk (p 0).1 (p 0).2))

theorem reserveSuffix_inverse_dot (e dj hj dk hk:ℝ) (p:Fin 3→ℝ×ℝ) :
    groupMul (reserveSuffixDot e dj hj dk hk p) (reserveSuffixInvDot e dj hj dk hk p)=groupOne := by
  simp only [reserveSuffixDot,reserveSuffixInvDot,groupMul_assoc]
  rw [←groupMul_assoc (gamma e dj hj (p 2).1 (p 2).2),gamma_inverse,one_groupMul]
  rw [←groupMul_assoc (gammaInv e dk hk (p 1).1 (p 1).2),gamma_inverse',one_groupMul,
    gamma_inverse]

theorem reserveSuffix_inverse'_dot (e dj hj dk hk:ℝ) (p:Fin 3→ℝ×ℝ) :
    groupMul (reserveSuffixInvDot e dj hj dk hk p) (reserveSuffixDot e dj hj dk hk p)=groupOne := by
  simp only [reserveSuffixDot,reserveSuffixInvDot,groupMul_assoc]
  rw [←groupMul_assoc (gammaInv e dk hk (p 0).1 (p 0).2),gamma_inverse',one_groupMul]
  rw [←groupMul_assoc (gamma e dk hk (p 1).1 (p 1).2),gamma_inverse,one_groupMul,
    gamma_inverse']

def actualNormalizedGammaAdDot (e δ η d h x y:ℝ) (pick:Fin 5→GI) : M5 :=
  normalizedGammaAdDot (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1)
    d h (d/δ) (h/η) x y

def reserveSuffixInvAdDot (e δ η dj hj dk hk:ℝ) (pick:Fin 5→GI)
    (p:Fin 3→ℝ×ℝ) : M5 :=
  actualNormalizedGammaAdDot e δ η dj hj (-(p 2).1) (-(p 2).2) pick*
  actualNormalizedGammaAdDot e δ η dk hk (p 1).1 (p 1).2 pick*
  actualNormalizedGammaAdDot e δ η dk hk (-(p 0).1) (-(p 0).2) pick

theorem compose_physicalConjugation_dot (G H Gi Hi V:Aug) :
    physicalConjugation G Gi (physicalConjugation H Hi V)=
      physicalConjugation (groupMul G H) (groupMul Hi Gi) V := by
  apply Prod.ext
  · simp [physicalConjugation,groupMul,mul_assoc]
  · rfl

theorem reserveSuffixInvAd_reconstruct_dot (e δ η dj hj dk hk:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0)
    (p:Fin 3→ℝ×ℝ) (v:V5) :
    reconstruct e δ η pick (reserveSuffixInvAdDot e δ η dj hj dk hk pick p*ᵥv)=
      physicalConjugation (reserveSuffixInvDot e dj hj dk hk p) (reserveSuffixDot e dj hj dk hk p)
        (reconstruct e δ η pick v) := by
  unfold reserveSuffixInvAdDot actualNormalizedGammaAdDot
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    normalizedGammaAd_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn,
    normalizedGammaAd_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn,
    normalizedGammaAd_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn]
  rw [compose_physicalConjugation_dot,compose_physicalConjugation_dot]
  simp [reserveSuffixDot,reserveSuffixInvDot,gammaInv,groupMul_assoc]

theorem reserveSuffixInvAd_uniform_dot (e:ℝ) :
    ∃ K:ℝ,1≤K∧∀ δ η:ℝ,δ∈Set.Ioc (0:ℝ) 1→η∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e δ η pick→(frameMatrix e δ η pick).det≠0→
      ∀ dj hj dk hk:ℝ,
        0≤dj→dj≤δ→0≤hj→hj≤η→0≤dk→dk≤δ→0≤hk→hk≤η→
      ∀ p:Fin 3→ℝ×ℝ,(∀ i,|(p i).1|≤1∧|(p i).2|≤1)→∀ v:V5,
      ‖reserveSuffixInvAdDot e δ η dj hj dk hk pick p*ᵥv‖≤K*‖v‖ := by
  obtain ⟨K,hK,hU⟩:=normalizedGammaAd_uniform_action_dot e
  refine ⟨K^3,one_le_pow₀ hK,?_⟩
  intro δ η hδ hη pick hm hn dj hj dk hk hdj hdj1 hhj hhj1 hdk hdk1 hhk hhk1 p hp v
  let A:=actualNormalizedGammaAdDot e δ η dj hj (-(p 2).1) (-(p 2).2) pick
  let B:=actualNormalizedGammaAdDot e δ η dk hk (p 1).1 (p 1).2 pick
  let C:=actualNormalizedGammaAdDot e δ η dk hk (-(p 0).1) (-(p 0).2) pick
  have hA(z:V5):‖A*ᵥz‖≤K*‖z‖:=hU δ η hδ hη pick hm hn dj hj _ _
    hdj hdj1 hhj hhj1 (by simpa using (hp 2).1) (by simpa using (hp 2).2) z
  have hB(z:V5):‖B*ᵥz‖≤K*‖z‖:=hU δ η hδ hη pick hm hn dk hk _ _
    hdk hdk1 hhk hhk1 (hp 1).1 (hp 1).2 z
  have hC(z:V5):‖C*ᵥz‖≤K*‖z‖:=hU δ η hδ hη pick hm hn dk hk _ _
    hdk hdk1 hhk hhk1 (by simpa using (hp 0).1) (by simpa using (hp 0).2) z
  change ‖(A*B*C)*ᵥv‖≤_
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  calc
    _≤K*‖B*ᵥ(C*ᵥv)‖:=hA _
    _≤K*(K*‖C*ᵥv‖):=mul_le_mul_of_nonneg_left (hB _) (by linarith)
    _≤K*(K*(K*‖v‖)):=by gcongr;exact hC _
    _=_:=by ring

#print axioms normalizedGammaAd_uniform_action_dot
#print axioms reserveSuffix_inverse_dot
#print axioms reserveSuffix_inverse'_dot
#print axioms reserveSuffixInvAd_reconstruct_dot
#print axioms reserveSuffixInvAd_uniform_dot
end WignerPaperISteinStreet
