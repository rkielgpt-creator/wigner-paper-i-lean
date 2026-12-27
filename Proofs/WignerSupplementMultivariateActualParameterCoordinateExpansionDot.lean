module
public import WignerSupplementMultivariateActualOriginalTimeTaylorExpansionDot
public import WignerSupplementOrdinaryTaylorCoefficientDot
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Classical ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def paperMultiRealParameterCLMDot (n : ℕ) : (Fin (1+n)→ℝ) →L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.natAdd 1 i))

def paperMultiRealTimeCLMDot (n : ℕ) : (Fin (1+n)→ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.castAdd n (0:Fin 1))

def paperMultiCoordinateJointFunctionDot {n m : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (eE : E ≃L[ℝ] (Fin m→ℝ))
    (p : X) (F : X→ℝ→E) (z : Fin (1+n)→ℝ) : Fin m→ℝ :=
  eE (F (p+eX.symm (paperMultiParameterPointDot z)) (paperMultiRealTimeCLMDot n z))

def paperMultiActualJointEncodeDot {n : ℕ} (eX : X ≃L[ℝ] (Fin n→ℝ))
    (p : X) (q : X×ℝ) : Fin (1+n)→ℝ :=
  Fin.append (fun _ : Fin 1 => q.2) (eX (q.1-p))

theorem paperMultiCoordinateJointFunction_analyticAt_dot {n m : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (eE : E ≃L[ℝ] (Fin m→ℝ))
    (p : X) (F : X→ℝ→E) (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    AnalyticAt ℝ (paperMultiCoordinateJointFunctionDot eX eE p F) 0 := by
  let P := fun z : Fin (1+n)→ℝ => p+eX.symm (paperMultiParameterPointDot z)
  let T := paperMultiRealTimeCLMDot n
  have hp0 : P 0=p := by
    have h : paperMultiParameterPointDot (0:(Fin (1+n)→ℝ))=0 := rfl
    change p+eX.symm (paperMultiParameterPointDot (0:(Fin (1+n)→ℝ)))=p
    rw [h,map_zero,add_zero]
  have hLin : AnalyticAt ℝ (fun z : Fin (1+n)→ℝ => eX.symm (paperMultiParameterPointDot z)) 0 :=
    (eX.symm.toContinuousLinearMap.comp (paperMultiRealParameterCLMDot n)).analyticAt 0
  have hConst : AnalyticAt ℝ (fun _ : Fin (1+n)→ℝ => p) 0 := analyticAt_const
  have hP : AnalyticAt ℝ P 0 := hConst.add hLin
  have hT : AnalyticAt ℝ T 0 := T.analyticAt 0
  have hF' : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (P 0,T 0) := by
    rw [hp0,map_zero]
    exact hF
  exact (eE.toContinuousLinearMap.analyticAt (F (P 0) (T 0))).comp (f:=fun z=>F (P z) (T z)) (x:=0) (hF'.comp₂ hP hT)

theorem paperMultiActualJointEncode_analyticAt_dot {n : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (p : X) (q : X×ℝ) :
    AnalyticAt ℝ (paperMultiActualJointEncodeDot eX p) q := by
  have hA : AnalyticAt ℝ (fun z : X×ℝ => z.1-p) q :=
    ((ContinuousLinearMap.fst ℝ X ℝ).analyticAt q).sub analyticAt_const
  have hX : AnalyticAt ℝ (fun z : X×ℝ => eX (z.1-p)) q :=
    (eX.toContinuousLinearMap.analyticAt (q.1-p)).comp (f:=fun z : X×ℝ=>z.1-p) (x:=q) hA
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he : (fun z : X×ℝ => paperMultiActualJointEncodeDot eX p z (Fin.castAdd n j))=
        fun z => z.2 := by funext z; exact Fin.append_left _ _ j
    rw [he]
    exact (ContinuousLinearMap.snd ℝ X ℝ).analyticAt q
  · have he : (fun z : X×ℝ => paperMultiActualJointEncodeDot eX p z (Fin.natAdd 1 j))=
        fun z => eX (z.1-p) j := by funext z; exact Fin.append_right _ _ j
    rw [he]
    exact ((ContinuousLinearMap.proj j : (Fin n→ℝ) →L[ℝ] ℝ).analyticAt
      (eX (q.1-p))).comp (f:=fun z : X×ℝ=>eX (z.1-p)) (x:=q) hX

theorem paperMultiActualJointEncode_center_dot {n : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (p : X) :
    paperMultiActualJointEncodeDot eX p (p,0)=0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · change Fin.append (fun _ : Fin 1 => (0:ℝ)) (eX (p-p)) (Fin.natAdd 1 j)=0
    simp only [Fin.append_right,sub_self,map_zero,Pi.zero_apply]

theorem paperMultiCoordinateJointFunction_append_dot {n m : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (eE : E ≃L[ℝ] (Fin m→ℝ))
    (p : X) (F : X→ℝ→E) (t : ℝ) (y : Fin n→ℝ) :
    paperMultiCoordinateJointFunctionDot eX eE p F (Fin.append (fun _ : Fin 1 => t) y)=
      eE (F (p+eX.symm y) t) := by
  have hP : paperMultiParameterPointDot (Fin.append (fun _ : Fin 1 => t) y)=y :=
    funext (Fin.append_right _ y)
  have hT : paperMultiRealTimeCLMDot n (Fin.append (fun _ : Fin 1 => t) y)=t :=
    Fin.append_left (fun _ : Fin 1=>t) y 0
  unfold paperMultiCoordinateJointFunctionDot
  rw [hP,hT]

/-- At every actual time-smooth parameter point, the coordinate ordinary
coefficient is the genuine vector-valued ordinary derivative mapped by the
fixed coordinate equivalence. This uses the exact verified Taylor CLM
composition theorem, not a componentwise postulate. -/
theorem paperMultiCoordinateJointFunction_timeCoeff_dot {n m : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (eE : E ≃L[ℝ] (Fin m→ℝ))
    (p : X) (F : X→ℝ→E) (y : Fin n→ℝ) (d : ℕ)
    (hF : ContDiffAt ℝ ∞ (F (p+eX.symm y)) 0) :
    paperMultiOriginalTimeTaylorCoeffDot (paperMultiCoordinateJointFunctionDot eX eE p F) d y =
      eE (ordinaryTaylorCoeffDot (F (p+eX.symm y)) d) := by
  funext j
  let L := (ContinuousLinearMap.proj j : (Fin m→ℝ) →L[ℝ] ℝ).comp eE.toContinuousLinearMap
  have hfun : (fun t : ℝ => paperMultiCoordinateJointFunctionDot eX eE p F
      (Fin.append (fun _ : Fin 1 => t) y) j) = fun t => L (F (p+eX.symm y) t) := by
    funext t
    exact congrArg (fun z : Fin m→ℝ => z j) (paperMultiCoordinateJointFunction_append_dot eX eE p F t y)
  change ordinaryTaylorCoeffDot
    (fun t : ℝ => paperMultiCoordinateJointFunctionDot eX eE p F (Fin.append (fun _ : Fin 1 => t) y) j) d =
      L (ordinaryTaylorCoeffDot (F (p+eX.symm y)) d)
  rw [hfun]
  exact ordinaryTaylorCoeff_clm_comp_dot L _ d hF

/-- Any finite-dimensional real parameter and target, in their fixed true
linear coordinates. The result is a local actual finite expansion of F
at a parameter center, with AN actual joint analytic scalar coefficient
for each ORIGINAL ordinary Taylor coefficient, before selecting a compact
cover. No ambient rank regularity assumption. -/
theorem paperMultiActualParameterizedTime_finite_local_expansion_dot {n m : ℕ}
    (eX : X ≃L[ℝ] (Fin n→ℝ)) (eE : E ≃L[ℝ] (Fin m→ℝ))
    (p : X) (F : X→ℝ→E) (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    ∃ (ρ : ℝ) (L : List (((X×ℝ)→ℝ)×ℕ)), 0<ρ ∧
      (∀ a∈L,AnalyticAt ℝ a.1 (p,0)) ∧
      ∀ (u : X) (t : ℝ),‖eX (u-p)‖<ρ → ‖t‖<ρ →
        F u t=(L.map (fun a => a.1 (u,t) • (t^a.2 • ordinaryTaylorCoeffDot (F u) a.2))).sum := by
  have : FiniteDimensional ℝ E := eE.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let g := paperMultiCoordinateJointFunctionDot eX eE p F
  have hg : AnalyticAt ℝ g 0 := paperMultiCoordinateJointFunction_analyticAt_dot eX eE p F hF
  obtain ⟨ρ₀,L₀,hρ₀,hL₀,_,hExp⟩ :=
    paperMultiAnalyticJoint_finite_actual_timeTaylor_expansion_dot g hg
  let c (y : Fin n→ℝ) : X×ℝ := (p+eX.symm y,0)
  have hc : Continuous c := (continuous_const.add eX.symm.continuous).prodMk continuous_const
  have hc₀ : c 0=(p,0) := by simp [c]
  have htend : Tendsto c (𝓝 0) (𝓝 (p,0)) := hc₀ ▸ hc.continuousAt
  have hAna : ∀ᶠ y in 𝓝 (0:(Fin n→ℝ)),
      AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (c y) :=
    htend.eventually hF.eventually_analyticAt
  obtain ⟨R,hR,hAll⟩ := Metric.mem_nhds_iff.mp hAna
  let ρ := min ρ₀ R
  let C (a : (PaperMultiExponentDot (1+n)→ℝ)×PaperMultiExponentDot 1) :
      ((X×ℝ)→ℝ)×ℕ :=
    ((fun q => paperMultiScalarEvalDot a.1 (paperMultiActualJointEncodeDot eX p q)),a.2 0)
  let L := L₀.map C
  refine ⟨ρ,L,lt_min hρ₀ hR,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have h := hL₀ b hb
    have h' : AnalyticAt ℝ (paperMultiScalarEvalDot b.1) (paperMultiActualJointEncodeDot eX p (p,0)) := by
      rw [paperMultiActualJointEncode_center_dot]
      exact h
    exact h'.comp (paperMultiActualJointEncode_analyticAt_dot eX p (p,0))
  · intro u t hu ht
    let y := eX (u-p)
    have hy : ‖y‖<ρ := hu
    have hU : p+eX.symm y=u := by rw [show y=eX (u-p) from rfl,eX.symm_apply_apply,add_comm,sub_add_cancel]
    have hyR : y∈Metric.ball 0 R := by
      simpa only [Metric.mem_ball,dist_zero_right] using hy.trans_le (min_le_right _ _)
    have hJoint : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p+eX.symm y,0) := hAll hyR
    have hTime : AnalyticAt ℝ (F (p+eX.symm y)) 0 :=
      hJoint.comp₂ (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => p+eX.symm y) 0) analyticAt_id
    have hCoeff (d : ℕ) := paperMultiCoordinateJointFunction_timeCoeff_dot
      eX eE p F y d hTime.contDiffAt
    have h := hExp t y (ht.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))
    change paperMultiCoordinateJointFunctionDot eX eE p F (Fin.append (fun _ : Fin 1 => t) y)=
      (L₀.map (fun b => paperMultiScalarEvalDot b.1 (Fin.append (fun _ : Fin 1 => t) y) •
        (t^(b.2 0) • paperMultiOriginalTimeTaylorCoeffDot
          (paperMultiCoordinateJointFunctionDot eX eE p F) (b.2 0) y))).sum at h
    rw [paperMultiCoordinateJointFunction_append_dot,hU] at h
    simp_rw [hCoeff,hU] at h
    apply eE.injective
    simp only [L,List.map_map,Function.comp_def,C,map_list_sum,map_smul]
    exact h

#print axioms paperMultiCoordinateJointFunction_analyticAt_dot
#print axioms paperMultiActualJointEncode_analyticAt_dot
#print axioms paperMultiActualJointEncode_center_dot
#print axioms paperMultiCoordinateJointFunction_append_dot
#print axioms paperMultiCoordinateJointFunction_timeCoeff_dot
#print axioms paperMultiActualParameterizedTime_finite_local_expansion_dot

end Wigner.SupplementPV.AnalyticGerms
