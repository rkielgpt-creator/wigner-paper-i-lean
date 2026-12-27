module
public import WignerSupplementOneAxisAmplitudeDot

@[expose] public section

/-! # Exact normalized translations

The safe coordinate product has an actual local inverse because
the positive-branch matrix/time chart is genuine and injective.
This proves the derivative inverse used by the parameter IBP.
No global group law is asserted for the safe extension outside
the compact chart. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology

theorem lineSafeProduct_chart_dot {e σ k η : ℝ} {r s : LineRawPoint}
    (hσ : 1/4≤lineCubicScale σ)
    (h : 1/4<linePairScore e σ k η r s) :
    lineCorrectChart e σ k η (lineSafeProduct e σ k η r s)=
      lineModeProduct (lineCorrectChart e σ k η r) (lineCorrectChart e σ k η s) := by
  obtain ⟨hr,hs,hgood⟩ := linePairScore_guard_dot h
  rw [lineSafeProduct_eq_dot hσ hr hs]
  exact lineGoodPair_product_dot (ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hσ)) hgood

theorem lineSafeProduct_right_inverse_dot
    {e σ k η : ℝ} {r s : LineRawPoint}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : 1/4≤lineCubicScale σ)
    (h₁ : 1/4<linePairScore e σ k η r s)
    (h₂ : 1/4<linePairScore e σ k η (lineSafeProduct e σ k η r s) (-s)) :
    lineSafeProduct e σ k η (lineSafeProduct e σ k η r s) (-s)=r := by
  have hcn : lineCubicScale σ≠0 :=
    ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hc)
  apply lineCorrectChart_injective_dot he hσ hk hη hcn
  rw [lineSafeProduct_chart_dot hc h₂,lineSafeProduct_chart_dot hc h₁]
  obtain ⟨_,hs,_⟩ := linePairScore_guard_dot h₁
  have hs' : 0≤lineRad e σ k η (lineUncorrect σ s) :=
    (by norm_num : (0:ℝ)≤1/4).trans hs
  have hinv := lineCorrectChart_inverse_dot e σ k η s hs'
  apply Prod.ext
  · change (lineCorrectChart e σ k η r).1*(lineCorrectChart e σ k η s).1*
      (lineCorrectChart e σ k η (-s)).1=(lineCorrectChart e σ k η r).1
    rw [Matrix.mul_assoc,hinv.1,Matrix.mul_one]
  · change (lineCorrectChart e σ k η r).2+(lineCorrectChart e σ k η s).2+
      (lineCorrectChart e σ k η (-s)).2=(lineCorrectChart e σ k η r).2
    simp [lineCorrectChart,lineRawChart,lineUncorrect] <;> ring

theorem lineSafeProduct_left_inverse_dot
    {e σ k η : ℝ} {r s : LineRawPoint}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : 1/4≤lineCubicScale σ)
    (h₁ : 1/4<linePairScore e σ k η s r)
    (h₂ : 1/4<linePairScore e σ k η (-s) (lineSafeProduct e σ k η s r)) :
    lineSafeProduct e σ k η (-s) (lineSafeProduct e σ k η s r)=r := by
  have hcn : lineCubicScale σ≠0 :=
    ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hc)
  apply lineCorrectChart_injective_dot he hσ hk hη hcn
  rw [lineSafeProduct_chart_dot hc h₂,lineSafeProduct_chart_dot hc h₁]
  obtain ⟨hs,_,_⟩ := linePairScore_guard_dot h₁
  have hs' : 0≤lineRad e σ k η (lineUncorrect σ s) :=
    (by norm_num : (0:ℝ)≤1/4).trans hs
  have hinv := lineCorrectChart_inverse_dot e σ k η s hs'
  apply Prod.ext
  · change (lineCorrectChart e σ k η (-s)).1*
      ((lineCorrectChart e σ k η s).1*(lineCorrectChart e σ k η r).1)=
      (lineCorrectChart e σ k η r).1
    rw [←Matrix.mul_assoc,hinv.2,Matrix.one_mul]
  · change (lineCorrectChart e σ k η (-s)).2+
      ((lineCorrectChart e σ k η s).2+(lineCorrectChart e σ k η r).2)=
      (lineCorrectChart e σ k η r).2
    simp [lineCorrectChart,lineRawChart,lineUncorrect] <;> ring

def lineRightGuardScore (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  min (linePairScore e σ k η r s)
    (linePairScore e σ k η (lineSafeProduct e σ k η r s) (-s))

def lineLeftGuardScore (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  min (linePairScore e σ k η s r)
    (linePairScore e σ k η (-s) (lineSafeProduct e σ k η s r))

/-- A positive-chart tube for translations on any prescribed bounded
normalized coordinate sets, including the intermediate product. -/
theorem lineTranslationGuard_uniform_dot (e L : ℝ) :
    ∃ η₀ : ℝ, 0<η₀ ∧ ∀ σ k : ℝ, σ∈Icc (0:ℝ) 1 →
      k∈Icc (-(1/2:ℝ)) (1/2) →
      ∀ r s : LineRawPoint, ‖r‖≤L → ‖s‖≤L →
      ∀ η : ℝ, |η|≤η₀ →
        1/4<lineRightGuardScore e σ k η r s ∧
        1/4<lineLeftGuardScore e σ k η r s := by
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)) ×ˢ
    (Metric.closedBall (0:LineRawPoint) L ×ˢ Metric.closedBall (0:LineRawPoint) L)
  let F := fun z : (((ℝ×ℝ)×(LineRawPoint×LineRawPoint))×ℝ) =>
    min (lineRightGuardScore e z.1.1.1 z.1.1.2 z.2 z.1.2.1 z.1.2.2)
      (lineLeftGuardScore e z.1.1.1 z.1.1.2 z.2 z.1.2.1 z.1.2.2)
  have hF : Continuous F := by
    unfold F lineRightGuardScore lineLeftGuardScore
    fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨a,ha,h⟩ := compact_tube (p:=fun p=>1/4<F p) hK (by
    intro u hu
    have h0 : F (u,0)=1 := by
      simp [F,lineRightGuardScore,lineLeftGuardScore,linePairScore_eta_zero_dot]
    exact hF.continuousAt.eventually (isOpen_Ioi.mem_nhds
      (show 1/4<F (u,0) by rw [h0]; norm_num)))
  refine ⟨a,ha,?_⟩
  intro σ k hσ hk r s hr hs η hη
  have hh : ((σ,k),(r,s))∈K :=
    ⟨⟨hσ,hk⟩,⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hr,
      by simpa [Metric.mem_closedBall,dist_zero_right] using hs⟩⟩
  exact lt_min_iff.mp (h _ hh η hη)

def lineRightMap (e σ k η : ℝ) (h : LineRawPoint) (r : LineRawPoint) : LineRawPoint :=
  lineSafeProduct e σ k η r h

theorem lineRightMap_smooth_dot (e σ k η : ℝ) (h : LineRawPoint) :
    ContDiff ℝ ∞ (lineRightMap e σ k η h) := by
  unfold lineRightMap
  fun_prop

/-- Inverse derivative on the actual compact chart. The proof
differentiates the LOCAL right-inverse identity after establishing
an open neighborhood from the strict guard scores. -/
theorem lineRightMap_deriv_inverse_dot
    {e σ k η : ℝ} {r s : LineRawPoint}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : 1/4≤lineCubicScale σ)
    (h : 1/4<lineRightGuardScore e σ k η r s) :
    (fderiv ℝ (lineRightMap e σ k η s) r).comp
      (fderiv ℝ (lineRightMap e σ k η (-s)) (lineRightMap e σ k η s r))=
      ContinuousLinearMap.id ℝ LineRawPoint := by
  let F := lineRightMap e σ k η s
  let G := lineRightMap e σ k η (-s)
  let z := F r
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  have hg : G z=r := lineSafeProduct_right_inverse_dot he hσ hk hη hc h₁ h₂
  have hF : ContDiff ℝ ∞ F := lineRightMap_smooth_dot e σ k η s
  have hG : ContDiff ℝ ∞ G := lineRightMap_smooth_dot e σ k η (-s)
  have hP : Continuous (fun q : LineRawPoint=>linePairScore e σ k η q (-s)) := by fun_prop
  have hQ : Continuous (fun q : LineRawPoint=>linePairScore e σ k η (G q) s) := by fun_prop
  have hp : 1/4<linePairScore e σ k η z (-s) := h₂
  have hq : 1/4<linePairScore e σ k η (G z) s := by rw [hg]; exact h₁
  have hlocal : (fun q=>F (G q))=ᶠ[𝓝 z] (fun q=>q) := by
    filter_upwards [hP.continuousAt.eventually (isOpen_Ioi.mem_nhds hp),
      hQ.continuousAt.eventually (isOpen_Ioi.mem_nhds hq)] with q hp' hq'
    have hh := lineSafeProduct_right_inverse_dot he hσ hk hη hc hp'
      (show 1/4<linePairScore e σ k η
        (lineSafeProduct e σ k η q (-s)) (-(-s)) from by rw [neg_neg]; exact hq')
    simpa only [F,G,lineRightMap,neg_neg] using hh
  have hD := ((hF.differentiable (by simp) (G z)).hasFDerivAt).comp z
    ((hG.differentiable (by simp) z).hasFDerivAt)
  have hid := hD.congr_of_eventuallyEq hlocal.symm
  have hEq := hid.unique (hasFDerivAt_id z)
  rw [hg] at hEq
  exact hEq

#print axioms lineSafeProduct_chart_dot
#print axioms lineSafeProduct_right_inverse_dot
#print axioms lineSafeProduct_left_inverse_dot
#print axioms lineTranslationGuard_uniform_dot
#print axioms lineRightMap_smooth_dot
#print axioms lineRightMap_deriv_inverse_dot
end Wigner.SupplementLine
end
