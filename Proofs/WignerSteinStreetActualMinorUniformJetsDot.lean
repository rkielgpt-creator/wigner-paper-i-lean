module
public import WignerSteinStreetActualFullTangentMinorDot
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section
/-! The explicit normalized tangent minor is jointly C∞ in bounded
coarse-generator coordinates, coarse ad matrices, fine scales,
fine/coarse ratios, and chosen parameter directions. Thus all
parameter derivatives have uniform bounds on compact sets, even
when the actual adapted frame itself degenerates at zero scale.
Nothing about the smooth choice of a max-volume frame is assumed. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

abbrev MinorDataDot :=
  GenCoordDataDot × (Fin 2→M5) × V5 × (Fin 4→Bool→ℝ) × (Fin 5→FullParam)

-- V5 stores coarse scales in coordinates 0,1; other entries zero.
def minorModelDot (e:ℝ) (D:MinorDataDot) (p:FullParam) : M5 :=
  Matrix.of (fun i j=>normalizedSpecWordDirectionDot e D.1 (D.2.1 0)
    (D.2.1 1) (D.2.2.1 0) (D.2.2.1 1)
    (D.2.2.2.1 0) (D.2.2.2.1 1) (D.2.2.2.1 2) (D.2.2.2.1 3)
    p (D.2.2.2.2 j) fullSpecsDot i)

theorem minorModel_contDiff_dot (e:ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (minorModelDot e)) := by
  apply matrix_smooth_of_entries
  intro i j
  have hC:ContDiff ℝ ∞ (fun z:MinorDataDot×FullParam=>z.1.1):=contDiff_fst.comp contDiff_fst
  have hA:ContDiff ℝ ∞ (fun z:MinorDataDot×FullParam=>z.1.2.1):=by fun_prop
  have hS:ContDiff ℝ ∞ (fun z:MinorDataDot×FullParam=>z.1.2.2.1):=by fun_prop
  have hR:ContDiff ℝ ∞ (fun z:MinorDataDot×FullParam=>z.1.2.2.2.1):=by fun_prop
  have hV:ContDiff ℝ ∞ (fun z:MinorDataDot×FullParam=>z.1.2.2.2.2):=by fun_prop
  let projA:=fun k:Fin 2=>contDiff_pi.mp hA k
  let projS:=fun k:Fin 5=>contDiff_pi.mp hS k
  let projR:=fun k:Fin 4=>fun b:Bool=>
    contDiff_pi.mp
      (contDiff_pi.mp hR k) b
  let projV:=contDiff_pi.mp hV j
  have H:=normalizedSpecWordDirection_contDiff_dot e hC (projA 0) (projA 1)
    (projS 0) (projS 1) (projR 0) (projR 1) (projR 2) (projR 3)
    contDiff_snd projV fullSpecsDot
  exact contDiff_pi.mp H i

def actualMinorDataDot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI) : MinorDataDot :=
  let δ:=max δj δk
  let η:=max ηj ηk
  (actualGenCoordsDot e δ η pick,
    ![coarseGenAdDot e δ η pick 0,coarseGenAdDot e δ η pick 1],![δ,η,0,0,0],
    ![twoScaleDot δj δk,twoScaleDot ηj ηk,
      fun i=>twoScaleDot δj δk i/δ,fun i=>twoScaleDot ηj ηk i/η],
    actualLoopDirectionDot δj ηj δk ηk pick)

theorem actualFullMinor_model_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI) :
    actualFullMinorDot e δj ηj δk ηk pick=
      minorModelDot e (actualMinorDataDot e δj ηj δk ηk pick) := by
  funext p
  ext i j
  simp [actualFullMinorDot,actualFullMinorColumnDot,minorModelDot,actualMinorDataDot]

theorem M5_norm_entry_bound_dot (A:M5) (K:ℝ) (hK:0≤K)
    (h:∀ i j,|A i j|≤K) :
    ‖A‖≤K*∑ i:Fin 5,∑ j:Fin 5,‖oneEntry i j‖ := by
  rw [matrix_expansion A]
  calc
    _ ≤ ∑ i:Fin 5,∑ j:Fin 5,‖A i j • oneEntry i j‖:=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>norm_sum_le _ _))
    _ ≤ ∑ i:Fin 5,∑ j:Fin 5,K*‖oneEntry i j‖:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    _ = _:=by simp [Finset.mul_sum]

/-- All actual compactification data are in a fixed ball. In
particular the coarse-frame inverse itself is NOT asserted bounded. -/
theorem actualMinorData_uniform_dot (e:ℝ) :
    ∃ K:ℝ,1≤K∧∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ‖actualMinorDataDot e δj ηj δk ηk pick‖≤K := by
  obtain ⟨C,hC,hU⟩:=coarseGenAd_uniform_dot e
  let K:=max 1 (C*∑ i:Fin 5,∑ j:Fin 5,‖oneEntry i j‖)
  refine ⟨K,le_max_left _ _,?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  let δ:=max δj δk
  let η:=max ηj ηk
  have hδ:δ∈Set.Ioc (0:ℝ) 1:=⟨hdj.1.trans_le (le_max_left _ _),max_le hdj.2 hdk.2⟩
  have hη:η∈Set.Ioc (0:ℝ) 1:=⟨hhj.1.trans_le (le_max_left _ _),max_le hhj.2 hhk.2⟩
  have hAd (i:GI):‖coarseGenAdDot e δ η pick i‖≤K:=
    (M5_norm_entry_bound_dot _ C hC
      (hU δ η ⟨hδ.1.le,hδ.2⟩ ⟨hη.1.le,hη.2⟩ pick hm hn i)).trans (le_max_right _ _)
  have hGen:‖actualGenCoordsDot e δ η pick‖≤1:=by
    simp only [pi_norm_le_iff_of_nonempty,Real.norm_eq_abs,actualGenCoordsDot]
    exact scaledGen_frameCoord_abs e δ η pick hm hn
  have hFine (b:Bool):twoScaleDot δj δk b∈Set.Ioc (0:ℝ) δ ∧
      twoScaleDot ηj ηk b∈Set.Ioc (0:ℝ) η:=by
    cases b
    · exact ⟨⟨hdj.1,le_max_left _ _⟩,⟨hhj.1,le_max_left _ _⟩⟩
    · exact ⟨⟨hdk.1,le_max_right _ _⟩,⟨hhk.1,le_max_right _ _⟩⟩
  have hRatioD (b:Bool):‖twoScaleDot δj δk b/δ‖≤1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hFine b).1.1.le hδ.1.le)]
    exact (div_le_iff₀ hδ.1).2 (by simpa using (hFine b).1.2)
  have hRatioH (b:Bool):‖twoScaleDot ηj ηk b/η‖≤1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hFine b).2.1.le hη.1.le)]
    exact (div_le_iff₀ hη.1).2 (by simpa using (hFine b).2.2)
  simp only [actualMinorDataDot,Prod.norm_def,max_le_iff]
  refine ⟨hGen.trans (le_max_left _ _),?_,?_,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · exact hAd 0
    · exact hAd 1
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · change ‖δ‖≤_
      rw [Real.norm_eq_abs,abs_of_pos hδ.1]
      exact hδ.2.trans (le_max_left _ _)
    · change ‖η‖≤_
      rw [Real.norm_eq_abs,abs_of_pos hη.1]
      exact hη.2.trans (le_max_left _ _)
    all_goals
      change ‖(0:ℝ)‖≤_
      rw [norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro b
    fin_cases i
    · exact le_trans (show ‖twoScaleDot δj δk b‖≤1 from by rw [Real.norm_eq_abs,abs_of_pos (hFine b).1.1]; exact (hFine b).1.2.trans hδ.2) (le_max_left _ _)
    · exact le_trans (show ‖twoScaleDot ηj ηk b‖≤1 from by rw [Real.norm_eq_abs,abs_of_pos (hFine b).2.1]; exact (hFine b).2.2.trans hη.2) (le_max_left _ _)
    · exact (hRatioD b).trans (le_max_left _ _)
    · exact (hRatioH b).trans (le_max_left _ _)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact (actualLoopDirection_norm_dot δj ηj δk ηk pick j).trans (le_max_left _ _)

section Sections
variable {P E F:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual section derivatives are jointly continuous even
though we differentiate only the second variable. -/
theorem section_iteratedFDeriv_continuous_dot (G:P×E→F)
    (hG:ContDiff ℝ ∞ G) (n:ℕ) :
    Continuous (fun q:P×E=>iteratedFDeriv ℝ n (fun p=>G (q.1,p)) q.2) := by
  let J:=ContinuousLinearMap.inr ℝ P E
  have hEq(q:P×E):
      iteratedFDeriv ℝ n (fun p=>G (q.1,p)) q.2=
        (iteratedFDeriv ℝ n G q).compContinuousLinearMap (fun _=>J):=by
    let H:=fun z:P×E=>G ((q.1,0)+z)
    have hH:ContDiff ℝ ∞ H:=hG.comp (contDiff_const.add contDiff_id)
    have hC:=J.iteratedFDeriv_comp_right hH q.2 (i:=n) (by norm_num)
    have he:(fun p:E=>G (q.1,p))=H∘J:=by
      funext p; simp [H,J,Function.comp_def]
    rw [he,hC]
    simp [H,J,iteratedFDeriv_comp_add_left]
  simp_rw [hEq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F:=F) (fun _=>J)).continuous.comp
    (hG.continuous_iteratedFDeriv (by norm_num))

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- Uniform compact derivative bound for all sections in a fixed
parameter ball. -/
theorem section_iteratedFDeriv_uniform_dot (G:P×E→F)
    (hG:ContDiff ℝ ∞ G) (K R:ℝ) (n:ℕ) :
    ∃ C:ℝ,1≤C∧∀ D:P,‖D‖≤K→∀ p:E,‖p‖≤R→
      ‖iteratedFDeriv ℝ n (fun z=>G (D,z)) p‖≤C := by
  let H:=fun q:P×E=>iteratedFDeriv ℝ n (fun z=>G (q.1,z)) q.2
  let S:=Metric.closedBall (0:P) K ×ˢ Metric.closedBall (0:E) R
  have hS:IsCompact S:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩:=hS.exists_bound_of_continuousOn
    (section_iteratedFDeriv_continuous_dot G hG n).continuousOn
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro D hD p hp
  exact (hC (D,p) ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hD,
    by simpa [Metric.mem_closedBall,dist_zero_right] using hp⟩).trans (le_max_left _ _)

end Sections

/-- Uniform derivatives of the actual normalized tangent matrix and
its determinant on every fixed parameter ball. -/
theorem actualFullMinor_uniform_derivatives_dot (e R:ℝ) (n:ℕ) :
    ∃ C:ℝ,1≤C∧∀ δj ηj δk ηk:ℝ,
      δj∈Set.Ioc (0:ℝ) 1→ηj∈Set.Ioc (0:ℝ) 1→
      δk∈Set.Ioc (0:ℝ) 1→ηk∈Set.Ioc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e (max δj δk) (max ηj ηk) pick→
      (frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0→
      ∀ p:FullParam,‖p‖≤R→
      ‖iteratedFDeriv ℝ n (actualFullMinorDot e δj ηj δk ηk pick) p‖≤C ∧
      ‖iteratedFDeriv ℝ n (fun z=>(actualFullMinorDot e δj ηj δk ηk pick z).det) p‖≤C := by
  obtain ⟨K,hK,hData⟩:=actualMinorData_uniform_dot e
  obtain ⟨C1,hC1,hU1⟩:=section_iteratedFDeriv_uniform_dot
    (Function.uncurry (minorModelDot e)) (minorModel_contDiff_dot e) K R n
  obtain ⟨C2,hC2,hU2⟩:=section_iteratedFDeriv_uniform_dot
    (fun q:MinorDataDot×FullParam=>(minorModelDot e q.1 q.2).det)
    (det_smooth_of_matrix (minorModel_contDiff_dot e)) K R n
  refine ⟨max C1 C2,hC1.trans (le_max_left _ _),?_⟩
  intro δj ηj δk ηk hdj hhj hdk hhk pick hm hn p hp
  have hD:=hData δj ηj δk ηk hdj hhj hdk hhk pick hm hn
  rw [actualFullMinor_model_dot]
  exact ⟨(hU1 _ hD p hp).trans (le_max_left _ _),
    (hU2 _ hD p hp).trans (le_max_right _ _)⟩

#print axioms minorModel_contDiff_dot
#print axioms actualMinorData_uniform_dot
#print axioms section_iteratedFDeriv_continuous_dot
#print axioms section_iteratedFDeriv_uniform_dot
#print axioms actualFullMinor_uniform_derivatives_dot
end WignerPaperISteinStreet
