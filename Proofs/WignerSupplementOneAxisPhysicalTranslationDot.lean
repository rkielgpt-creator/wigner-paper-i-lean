module
public import WignerSupplementOneAxisPhysicalWordDot
public import WignerSupplementOneAxisContinuousTestDot

@[expose] public section

/-! # Uniform actual coarse-word plus fine-factor translation

The small fine dyadic factor is described in the COARSE chart
by its true relative argument δz, with δ=scale_fine/scale_coarse.
The physical group element includes exactly the unscaled real
translation coordinate. No formal nilpotent limit is substituted
for the finite physical word. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter Metric
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal

theorem lineSafeCurve_actual_factor_dot (e:ℝ) (u:ℝ×ℝ) (η y t:ℝ)
    (hu:u≠0) (ha:u.1≠0)
    (hreg:IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u y).det)
    (hscale:η*t=2*Real.pi*y)
    (hsmall:|η*t|≤min (1/4) (1/(2*(1+|lineC e|)))) (flip:Bool) :
    let X:=2*Real.pi*(u.2/u.1)
    let σ:=lineSigma X
    let k:=lineK X
    lineUnconjugate e X (lineCorrectChart e σ k η
      (if flip then -lineSafeCurve e σ k η t else lineSafeCurve e σ k η t))=
      linePhysicalFactor e u y flip := by
  let X:=2*Real.pi*(u.2/u.1)
  let σ:=lineSigma X
  let k:=lineK X
  have hσ:1/4≤lineCubicScale σ:=(by norm_num : (1/4:ℝ)≤1/3).trans
    (lineCubicScale_lower_dot (lineSigma_le_dot X))
  have hc:=ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le hσ)
  have hden:=lineRawDen_lower_dot e (lineSigma_pos_dot X).le (lineK_abs_dot X)
    (hsmall.trans (min_le_right _ _))
  have hD:lineRawDen e σ k (η*t)≠0:=ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le hden)
  have hcurve:=lineSafeCurve_eq_dot hσ ((by norm_num : (1/4:ℝ)≤1/2).trans hden)
  have hr:0≤lineRad e σ k η (lineUncorrect σ (lineSafeCurve e σ k η t)) := by
    rw [hcurve]
    unfold lineCorrectCurve
    rw [lineUncorrect_correct_dot hc]
    exact lineRawCurve_rad_nonneg_dot e σ k η t (lineSigma_k_sq_dot X) hD
  have hbase:lineUnconjugate e X (lineCorrectChart e σ k η (lineSafeCurve e σ k η t))=
      (modeLift e u y,y) := by
    rw [hcurve]
    exact lineCorrectChart_actual_mode_dot e u y η t hu ha hreg hscale
      (by rw [←hscale];exact hsmall)
  cases flip
  · exact hbase
  · change lineUnconjugate e X (lineCorrectChart e σ k η (-lineSafeCurve e σ k η t))=
      lineModeInverse (modeLift e u y,y)
    rw [lineCorrectChart_inverse_exact_dot e σ k η _ hr,
      lineUnconjugate_inv_dot e X _ (lineCorrectChart_det_dot e σ k η _ hr),hbase]

/-- The actual finite word test inequality, uniform in all compact
axis parameters with nonzero coordinates. Degenerate parameters
are removed only later by actual continuity of the finite array. -/
theorem lineActualWordFine_translation_dot (e:ℝ) (he:e≠0) :
    ∃ a₀ lam₀ L C:ℝ,0<a₀∧0<lam₀∧1≤L∧0≤C∧lam₀≤1∧
    ∀ u∈sphere (0:ℝ×ℝ) 1,u.1≠0→u.2≠0→
    ∀ s:ℝ,0<s→s≤a₀→∀ flip:Bool,
    ∀ δ∈Icc (0:ℝ) 1,∀ lam:ℝ,0<lam→lam≤lam₀→L*δ≤lam^41→
    ∀ z:ℝ,|z|≤1→∀ inv:Bool,
    ∀ A M:ℝ,0≤A→0≤M→∀ b:LineRawPoint→ℂ,ContDiff ℝ 1 b→
      (∀ p,1<‖p‖→b p=0)→(∀ p,‖b p‖≤A)→
      (∀ p j,‖fderiv ℝ b p (Pi.single j 1)‖≤A)→
    ∀ f:WignerPaperISteinStreet.M×ℝ→ℂ,Continuous f→(∀ g,‖f g‖≤M)→
      ‖(∫ p,b p*f (lineModeProduct (linePhysicalWord e u s flip p)
        (linePhysicalFactor e u (s*δ*z) inv)))-
        (∫ p,b p*f (linePhysicalWord e u s flip p))‖≤C*A*M*lam := by
  obtain ⟨ηt,lam₀,C,hηt,hlam₀,hC,hlam₁,hη₁,hT⟩:=
    lineWord_translation_continuous_dot e he (show (0:ℝ)<1 by norm_num)
  obtain ⟨ηw,hηw,hW⟩:=lineWord_guard_uniform_dot e 1
  obtain ⟨Lw,hLw,hLW⟩:=lineWord_bound_uniform_dot e 1
  obtain ⟨ηg,hηg,hG⟩:=lineTranslationGuard_uniform_dot e Lw
  obtain ⟨L,hL,hS⟩:=lineSafeCurve_small_uniform_dot e
  obtain ⟨r,hr,hR⟩:=lineMode_regular_uniform_dot e
  let τ:=min (1/4) (1/(2*(1+|lineC e|)))
  have hτ:0<τ:=lt_min (by norm_num) (by positivity)
  let a₀:=min r ((min τ (min 1 (min ηt (min ηw ηg))))/(2*Real.pi))
  have ha₀:0<a₀:=lt_min hr (div_pos (lt_min hτ
    (lt_min one_pos (lt_min hηt (lt_min hηw hηg)))) (by positivity))
  refine ⟨a₀,lam₀,L,C,ha₀,hlam₀,hL,hC,hlam₁,?_⟩
  intro u hu hu₀ hu₁ s hs hsa flip δ hδ lam hlam hlamlam hδlam z hz inv A M hA hM b hb hbs hb0 hb1 f hf hfB
  let X:=2*Real.pi*(u.2/u.1)
  let σ:=lineSigma X
  let k:=lineK X
  let η:=2*Real.pi*s
  have hσ:σ∈Icc (0:ℝ) 1:=⟨(lineSigma_pos_dot X).le,lineSigma_le_dot X⟩
  have hk:k∈Icc (-(1/2:ℝ)) (1/2):=abs_le.mp (lineK_abs_dot X)
  have hσn:σ≠0:=(lineSigma_pos_dot X).ne'
  have hX:X≠0:=mul_ne_zero (by positivity) (div_ne_zero hu₁ hu₀)
  have hkn:k≠0:=mul_ne_zero hσn hX
  have hη:0<η:=by positivity
  have hηB:η≤min τ (min 1 (min ηt (min ηw ηg))):=
    (mul_comm (2*Real.pi) s).trans_le ((le_div_iff₀ (by positivity : 0<2*Real.pi)).mp (hsa.trans (min_le_right _ _)))
  have hητ:η≤τ:=hηB.trans (min_le_left _ _)
  have hηone:|η|≤1:=by rw [abs_of_pos hη];exact hηB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηt':|η|≤ηt:=by rw [abs_of_pos hη];exact hηB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηw':|η|≤ηw:=by rw [abs_of_pos hη];exact hηB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηg':|η|≤ηg:=by rw [abs_of_pos hη];exact hηB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hc:1/4≤lineCubicScale σ:=(by norm_num : (1/4:ℝ)≤1/3).trans
    (lineCubicScale_lower_dot hσ.2)
  have hreg(t:ℝ)(ht:|t|≤1):IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u (s*t)).det := by
    apply hR u hu
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_of_le_one_right hs.le ht).trans (hsa.trans (min_le_left _ _))
  have hsmall(t:ℝ)(ht:|t|≤1):|η*t|≤τ:=by
    rw [abs_mul,abs_of_pos hη]
    exact (mul_le_of_le_one_right hη.le ht).trans hητ
  have hz':|δ*z|≤1:=by
    rw [abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_right hδ.1 hz).trans hδ.2
  let h:=if inv then -lineSafeCurve e σ k η (δ*z) else lineSafeCurve e σ k η (δ*z)
  have hh:‖h‖≤lam^41:=by
    have hS' := hS σ k η hσ hk hηone (δ*z) hz'
    rw [abs_mul,abs_of_nonneg hδ.1] at hS'
    have hD:(L*(δ*|z|))≤L*δ:=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.1 hz) (by positivity)
    have hh':‖h‖=‖lineSafeCurve e σ k η (δ*z)‖:=by cases inv <;> simp [h]
    exact (hh'.trans_le hS').trans (hD.trans hδlam)
  have hh1:‖h‖≤1:=hh.trans (pow_le_one₀ hlam.le (hlamlam.trans hlam₁))
  let g:=f ∘ lineUnconjugate e X ∘ lineCorrectChart e σ k η
  have hg:Continuous g:=hf.comp ((lineUnconjugate_continuous_dot e X).comp
    (lineCorrectChart_continuous_dot e σ k η))
  have hgB(q:LineRawPoint):‖g q‖≤M:=hfB _
  have hF:=hT σ k η hσ hk hσn hkn hη.ne' hηt' flip lam hlam hlamlam h hh A M hA hM b hb hbs hb0 hb1 g hg hgB
  have hfactor:lineUnconjugate e X (lineCorrectChart e σ k η h)=
      linePhysicalFactor e u (s*δ*z) inv:=
    lineSafeCurve_actual_factor_dot e u η (s*δ*z) (δ*z) (sphere_ne_zero hu) hu₀
      (by rw [mul_assoc];exact hreg (δ*z) hz')
      (by dsimp [η];ring) (hsmall _ hz') inv
  have hEq(t:Bool)(p:LineRawPoint)(hp:‖p‖≤1):
      lineMovingTest e σ k η flip h g (if t then 1 else 0) p=
        (if t then f (lineModeProduct (linePhysicalWord e u s flip p)
          (linePhysicalFactor e u (s*δ*z) inv)) else f (linePhysicalWord e u s flip p)) := by
    let w:=lineSafeWord e σ k η flip p
    have hw:=hLW flip σ k η hσ hk hηone p hp
    have hword:lineUnconjugate e X (lineCorrectChart e σ k η w)=linePhysicalWord e u s flip p:=by
      apply lineSafeWord_actual_dot e u η s (sphere_ne_zero hu) hu₀ rfl p
      · intro j
        exact hreg _ ((norm_le_pi_norm p j).trans hp)
      · intro j
        exact hsmall _ ((norm_le_pi_norm p j).trans hp)
      · exact hW σ k p hσ hk hp η hηw' flip
    cases t
    · rw [ite_eq_right (by decide : false≠true),ite_eq_right (by decide : false≠true)]
      have hP:1/4<linePairScore e σ k η w 0:=
        (lt_min_iff.mp (hG σ k hσ hk w 0 hw (by simp;linarith [hLw]) η hηg').1).1
      change g (lineSafeProduct e σ k η w (linePathTime 0 • h))=f _
      rw [linePathTime_plateau_dot (by norm_num : (0:ℝ)∈Icc 0 1),zero_smul]
      unfold g
      rw [Function.comp_apply,Function.comp_apply,lineSafeProduct_chart_dot hc hP,
        lineUnconjugate_mul_dot,hword,lineCorrectChart_zero_dot,lineUnconjugate_one_dot]
      simp [lineModeProduct]
    · rw [ite_eq_left rfl,ite_eq_left rfl]
      have hP:1/4<linePairScore e σ k η w h:=
        (lt_min_iff.mp (hG σ k hσ hk w h hw (hh1.trans (by linarith [hLw])) η hηg').1).1
      change g (lineSafeProduct e σ k η w (linePathTime 1 • h))=f _
      rw [linePathTime_plateau_dot (by norm_num : (1:ℝ)∈Icc 0 1),one_smul]
      unfold g
      rw [Function.comp_apply,Function.comp_apply,lineSafeProduct_chart_dot hc hP,
        lineUnconjugate_mul_dot,hword,hfactor]
  have hE1:(∫ p,b p*lineMovingTest e σ k η flip h g 1 p)=
     ∫ p,b p*f (lineModeProduct (linePhysicalWord e u s flip p)
        (linePhysicalFactor e u (s*δ*z) inv)) :=by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp:‖p‖≤1
    · rw [show lineMovingTest e σ k η flip h g 1 p=_ from hEq true p hp]; simp
    · simp [hbs p (lt_of_not_ge hp)]
  have hE0:(∫ p,b p*lineMovingTest e σ k η flip h g 0 p)=
      ∫ p,b p*f (linePhysicalWord e u s flip p):=by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp:‖p‖≤1
    · rw [show lineMovingTest e σ k η flip h g 0 p=_ from hEq false p hp]; simp
    · simp [hbs p (lt_of_not_ge hp)]
  rwa [hE1,hE0] at hF

#print axioms lineSafeCurve_actual_factor_dot
#print axioms lineActualWordFine_translation_dot
end Wigner.SupplementLine
end
