module
public import WignerSupplementGenericParameterActualAdjointCollarDot
public import WignerSupplementOneParameterActualNormalizedAdjointInverseDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Ring BigOperators ContDiff

section CompactUpgrade
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Common time reduction and true inverse upgrade for every
one of the actual finite-rank normalized line adjoints of source26.
The same σ is chosen before all physical parameters, scaled words,
finite ranks, and synthesis maps. Its only quantitative inputs
are the common normalized ODE interval and coefficient cap.
The genuine conjugations of both signs are differentiable on
this actual compact-family collar. -/
theorem oneParamGenericLine_uniform_inverse_upgrade_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (K : Set X) (hK : IsCompact K)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (ε L : ℝ) (hε : 0<ε) (hL : 0≤L) :
    ∃ σ : ℝ,0<σ ∧ σ<ε ∧
      ∀ u∈K,∀ δ∈Icc (0:ℝ) 1,∀ n : ℕ,
      ∀ (S : (Fin n→ℝ)→L[ℝ](Fin m→ℝ)) (R D : ℝ→(Fin n→ℝ)→L[ℝ](Fin n→ℝ)),
        R 0=ContinuousLinearMap.id ℝ _ →
        (∀ t∈Ioo (-ε) ε,‖R t-ContinuousLinearMap.id ℝ _‖≤1 ∧
          HasDerivAt R ((R t).comp (D t)) t) →
        (∀ t∈Ioo (-ε) ε,‖D t‖≤L) →
        (∀ t∈Ioo (-ε) ε,(oneParamActualCoordinateAdDot C e (g u (δ*t))).comp S=S.comp (R t)) →
        let U := fun t=>Ring.inverse (R t)
        U 0=ContinuousLinearMap.id ℝ _ ∧
        ∀ t∈Ioo (-σ) σ,
          (U t).comp (R t)=ContinuousLinearMap.id ℝ _ ∧
          (R t).comp (U t)=ContinuousLinearMap.id ℝ _ ∧
          ‖U t‖≤2 ∧ ‖R t‖≤2 ∧ HasDerivAt U (-((D t).comp (U t))) t ∧
          DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g u (δ*t))) 0 ∧
          DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g u (δ*t))⁻¹)) 0 ∧
          (oneParamActualCoordinateAdDot C e (g u (δ*t))).comp S=S.comp (R t) ∧
          (oneParamActualCoordinateAdDot C e ((g u (δ*t))⁻¹)).comp S=S.comp (U t) := by
  obtain ⟨R₀,hR₀,hReg⟩ := oneParamGenericLine_adjoint_regularity_collar_dot C g K hK hg
  let σ₀ := oneParamAdInverseTimeDot ε L
  have hσ₀ := oneParamAdInverseTime_pos_lt_dot hε hL
  let σ := min σ₀ R₀
  have hσ : 0<σ := lt_min hσ₀.1 hR₀
  have hσ₁ : σ≤σ₀ := min_le_left _ _
  have hσ₂ : σ≤R₀ := min_le_right _ _
  have hσε : σ<ε := hσ₁.trans_lt hσ₀.2
  have hsub : Ioo (-σ) σ⊆Ioo (-σ₀) σ₀ := Ioo_subset_Ioo (neg_le_neg hσ₁) hσ₁
  have hsub' : Ioo (-σ) σ⊆Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hσε.le) hσε.le
  refine ⟨σ,hσ,hσε,?_⟩
  intro u hu δ hδ n S R D h₀ hR hD hForward
  let U := fun t=>Ring.inverse (R t)
  have hInv := oneParamActualOperatorODE_inverse_dot R D ε L hε hL h₀ hR hD
  refine ⟨hInv.1,?_⟩
  intro t ht
  obtain ⟨hLeft,hRight,hU,hR',hDeriv⟩ := hInv.2 t (hsub ht)
  have hδt : |δ*t|≤R₀ := by
    rw [abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans ((abs_lt.mpr ht).le.trans hσ₂)
  have h := hReg u hu (δ*t) hδt
  have ha := h.2.2.2.1
  have hi := h.2.2.2.2.1
  have hf := hForward t (hsub' ht)
  have hBack := oneParamActualCoordinateAd_inverse_reconstruct_dot C e ha hi S (R t) (U t) hf hRight
  exact ⟨hLeft,hRight,hU,hR',hDeriv,ha,hi,hf,hBack⟩

end CompactUpgrade

/-- A bound on the actual translated ordinary time coefficient
is exactly a factorial bound on the genuine time Fréchet jet.
The fixed original parameter and scale are not differentiated. -/
theorem oneParamFrozen_timeJet_from_coeff_dot (f : ℝ→ℝ) (t : ℝ) (n : ℕ) (M : ℝ)
    (h : ‖ordinaryTaylorCoeffDot (fun s : ℝ=>f (t+s)) n‖≤M) :
    ‖iteratedFDeriv ℝ n f t‖≤(n.factorial:ℝ)*M := by
  have hfac : 0<(n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  unfold ordinaryTaylorCoeffDot at h
  rw [iteratedDeriv_comp_const_add] at h
  simp only [add_zero,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hfac.le)] at h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,mul_comm (n.factorial:ℝ)]
  apply (div_le_iff₀ hfac).mp
  simpa only [Real.norm_eq_abs,div_eq_mul_inv,mul_comm] using h

section LocalFrame
variable {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ}
  {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
  (A : OneParamWordBodyChartDot f 0 B) (δ : ℝ) (F : oneParamWordPointFrameDot A δ 0)

/-- Actual scalar time jets of the same frozen chart control the
actual normalized held-body jets, using only the true maximal
frame coordinates bounded by one. No moving-frame or total
parameter derivative is required. -/
theorem oneParamFrozen_normalizedBody_timeJet_bound_dot
    (n : ℕ) (hδ : δ∈Icc (0:ℝ) 1) (t : ℝ) (ht : |t|≤A.radius)
    (M : ℝ)
    (h : ∀ k : A.table.indices,
      ‖iteratedFDeriv ℝ n (fun s : ℝ=>A.coeff k δ s 0) t‖≤M) :
    ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot A δ 0 F) t‖≤
      (Fintype.card A.table.indices:ℝ)*M := by
  classical
  have hm : (δ,(t,(0:ℝ)))∈Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) A.radius := by
    refine ⟨hδ,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_zero]
    exact max_le ht A.radius_pos.le
  have hScalar (k : A.table.indices) :
      ContDiffAt ℝ ∞ (fun s : ℝ=>A.coeff k δ s 0) t :=
    ((A.analytic_neighborhood k _ hm).comp (f:= fun s : ℝ => (δ,s,(0:ℝ))) (x:=t)
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))).contDiffAt
  let a (k : A.table.indices) (s : ℝ) := A.coeff k δ s 0 • F.coord k
  have ha (k : A.table.indices) : ContDiffAt ℝ n (a k) t :=
    ((hScalar k).of_le (by simp)).smul contDiffAt_const
  have hEach (k : A.table.indices) : ‖iteratedFDeriv ℝ n (a k) t‖≤M := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (F.coord k)
    have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro s
      change ‖s • F.coord k‖≤1*‖s‖
      rw [norm_smul,one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (F.coord_bound k))
    have h' : ‖iteratedFDeriv ℝ n (a k) t‖ ≤
        ‖L‖*‖iteratedFDeriv ℝ n (fun s : ℝ=>A.coeff k δ s 0) t‖ :=
      L.norm_iteratedFDeriv_comp_left (hScalar k) (by simp)
    exact h'.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (h k))
  unfold oneParamNormalizedBodyInFrameDot
  simp only [sub_self]
  change ‖iteratedFDeriv ℝ n (fun s : ℝ=>∑ k : A.table.indices,a k s) t‖≤_
  rw [iteratedFDeriv_fun_sum_apply (f:=a) (u:=Finset.univ) (n:=n) (x:=t) (fun k _=>ha k)]
  calc
    _≤∑ k : A.table.indices,‖iteratedFDeriv ℝ n (a k) t‖:=norm_sum_le _ _
    _≤∑ _k : A.table.indices,M:=Finset.sum_le_sum (fun k _=>hEach k)
    _=_:=by simp [nsmul_eq_mul]

end LocalFrame

section Charts
variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E≃L[ℝ](Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)

/-- A common collection of actual frozen charts before choosing
any normalized frame or ODE interval. This is the exact shape
constructed from the original finite analytic compact chart
cover. Both the bracket coefficient bound and the ordinary
time-coefficient bound are properties of that SAME chart at
each original parameter. -/
structure OneParamIndexedFrozenAnalyticChartsDot where
  tag : K→I
  words : I→Finset OneParamBracketWordDot
  chart : (u : K)→OneParamWordBodyChartDot
    (oneParamLineBodyCoordinateDot C (oneParamFreezeActualFamilyDot g u.1) e.toContinuousLinearMap)
    0 (oneParamActualChartCoordinateBracketDot C e)
  selected_eq : ∀ u : K,(chart u).table.indices=words (tag u)
  radius : ℝ
  radius_pos : 0<radius
  radius_le : ∀ u : K,radius≤(chart u).radius
  bracketConstant : ℝ
  bodyConstant : ℝ
  bodyBase : ℝ
  bracket_nonneg : 0≤bracketConstant
  body_nonneg : 0≤bodyConstant
  base_ge : 1≤bodyBase
  bracket_bound : ∀ u : K,∀ i j k : (chart u).table.indices,
    |(chart u).table.coeff i j k 0|≤bracketConstant
  body_geometric : ∀ u : K,∀ δ∈Icc (0:ℝ) 1,∀ t : ℝ,|t|≤radius→
    ∀ k : (chart u).table.indices,∀ n : ℕ,
      ‖ordinaryTaylorCoeffDot (fun s : ℝ=>(chart u).coeff k δ (t+s) 0) n‖≤
        bodyConstant*bodyBase^n

end Charts

#check oneParamGenericLine_uniform_inverse_upgrade_dot
#print axioms oneParamGenericLine_uniform_inverse_upgrade_dot
#check oneParamFrozen_timeJet_from_coeff_dot
#print axioms oneParamFrozen_timeJet_from_coeff_dot
#check oneParamFrozen_normalizedBody_timeJet_bound_dot
#print axioms oneParamFrozen_normalizedBody_timeJet_bound_dot
#check OneParamIndexedFrozenAnalyticChartsDot
#print axioms OneParamIndexedFrozenAnalyticChartsDot

end Wigner.Supplement51.Parametric
