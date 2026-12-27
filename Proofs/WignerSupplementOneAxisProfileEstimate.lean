module
public import WignerSupplementActualOneAxisLineEstimateDot
public import SupplementGraphStripOdd

@[expose] public section

/-! # Small dyadic subsets and arbitrary local amplitudes on the actual one-axis family

This applies to the compactified matrix curve for each nonzero shear.
The amplitude need only be jointly C¹ near the parameter sphere at time zero.
Every finite subset of dyadic scales and every real character are allowed.
-/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet Wigner.SupplementPV
  MeasureTheory Set Filter Metric Complex Flandrin.InverseCutoff
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet Topology ENNReal BigOperators

theorem lineProfile_c1_window (A : ℝ×ℝ → ℝ → ℂ)
    (hA : ∀ u ∈ sphere (0:ℝ×ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry A) (u,0)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ u ∈ sphere (0:ℝ×ℝ) 1,
      ContinuousOn (A u) (Icc (-r) r) ∧ ‖A u 0‖ ≤ C ∧
      ∀ y : ℝ, |y| ≤ r → ‖A u y - A u 0‖ ≤ C*|y| := by
  let F : (ℝ×ℝ)×ℝ → ℂ := Function.uncurry A
  obtain ⟨r,hr,hR⟩ := compact_tube (p := fun z => ContDiffAt ℝ 1 F z)
    (isCompact_sphere (0:ℝ×ℝ) 1) (fun u hu => (hA u hu).eventually (by simp))
  let K := sphere (0:ℝ×ℝ) 1 ×ˢ Icc (-r) r
  have hK : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  have hF (z : (ℝ×ℝ)×ℝ) (hz:z∈K) : ContDiffAt ℝ 1 F z := hR _ hz.1 _ (abs_le.mpr hz.2)
  have hD : ContinuousOn (fderiv ℝ F) K := fun z hz =>
    ((hF z hz).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn F K from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
  let M := max C (max B 0)
  have hM : 0≤M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r,M,hr,hM,?_⟩
  intro u hu
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have hp : ContinuousAt (fun t:ℝ => (u,t)) y := by fun_prop
    exact ((hR u hu y (abs_le.mpr hy)).continuousAt.comp hp).continuousWithinAt
  · exact (hB (u,0) ⟨hu,neg_nonpos.mpr hr.le,hr.le⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro y hy
  let f := A u
  let D := fun t : ℝ=>fderiv ℝ F (u,t) ((0:ℝ×ℝ),1)
  have hd (t : ℝ) (ht : |t|≤r) : HasDerivAt f (D t) t := by
    have hg : HasDerivAt (fun s : ℝ=>(u,s)) ((0:ℝ×ℝ),1) t :=
      (hasDerivAt_const t u).prodMk (hasDerivAt_id' t)
    have hh := (hR u hu t ht).differentiableAt (by simp)
    exact hh.hasFDerivAt.comp_hasDerivAt t hg
  have hb (t : ℝ) (ht : |t|≤r) : ‖D t‖≤M := by
    have hnorm := hC (u,t) (show (u,t)∈K from ⟨hu,abs_le.mp ht⟩)
    unfold D
    calc
      _≤‖fderiv ℝ F (u,t)‖*‖((0:ℝ×ℝ),(1:ℝ))‖ :=
        (fderiv ℝ F (u,t)).le_opNorm _
      _=‖fderiv ℝ F (u,t)‖ := by simp [Prod.norm_def]
      _≤C := hnorm
      _≤M := le_max_left _ _
  change ‖f y-f 0‖≤M*|y|
  by_cases hy0 : 0≤y
  · have hu' (t : ℝ) (ht : t∈Icc (0:ℝ) y) : |t|≤r := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (by simpa [abs_of_nonneg hy0] using hy)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=f) (f':=D) (a:=0) (b:=y)
      (fun s hs => (hd s (hu' s hs)).hasDerivWithinAt)
      (fun s hs => hb s (hu' s (Ico_subset_Icc_self hs))) y ⟨hy0,le_rfl⟩
    simpa [abs_of_nonneg hy0] using h
  · have hy' : y≤0 := le_of_not_ge hy0
    have hu' (t : ℝ) (ht : t∈Icc y (0:ℝ)) : |t|≤r := by
      rw [abs_of_nonpos ht.2]
      linarith only [ht.1,show -y≤r by simpa [abs_of_nonpos hy'] using hy]
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=f) (f':=D) (a:=y) (b:=0)
      (fun s hs => (hd s (hu' s hs)).hasDerivWithinAt)
      (fun s hs => hb s (hu' s (Ico_subset_Icc_self hs))) 0 ⟨hy',le_rfl⟩
    rw [norm_sub_rev]
    simpa [abs_of_nonpos hy'] using h

theorem lineProfile_residual {a r C:ℝ}
    (ha:0<a) (hC:0≤C) (har:a≤r)
    (A:ℝ→ℂ) (hAm : Measurable A) (hA:∀ t,|t|≤r→‖A t-A 0‖≤C*|t|)
    {J:ℕ→ℝ} (m n:ℕ) (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) :
    Integrable (fun t=>(A t-A 0)*lineArray m n ψ t) volume ∧
    (∫ t,‖(A t-A 0)*lineArray m n ψ t‖)≤
      2*C*a*lineBumpJetBound a J := by
  let R:=fun t=>(A t-A 0)*lineArray m n ψ t
  have hRm:Measurable R:=(hAm.sub measurable_const).mul
    (lineArray_measurable_dot m n ψ hψ)
  have hQ : 0 ≤ lineBumpJetBound a J := zero_le_one.trans (lineBumpJetBound_pos_dot a J)
  have hI(j:ℕ):Integrable (fun t=>|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖) volume :=
    linePhysicalAtom_moment_integrable_dot ha (by positivity) (hψ j)
  have hB:Integrable (fun t=>|t| * ‖lineArray m n ψ t‖) volume:=by
    apply (integrable_finsetSum (Finset.range n) (fun j _=>hI j)).mono'
      (continuous_abs.measurable.mul (lineArray_measurable_dot m n ψ hψ).norm).aestronglyMeasurable
    filter_upwards with t
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_abs,abs_norm]
    simp_rw [←Finset.mul_sum]
    rw [lineArray_eq_atom_dot]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
  have hbound(t:ℝ):‖R t‖≤C*(|t| * ‖lineArray m n ψ t‖):=by
    by_cases ht:|t|≤r
    · unfold R
      rw [norm_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)
    · have hz:=lineArray_support_dot ha m n ψ hψ (t:=t)
        (by linarith [lt_of_not_ge ht,le_of_lt ha])
      simp [R,hz]
  have hi:Integrable R volume:=(hB.const_mul C).mono' hRm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hi,?_⟩
  calc
    _≤∫ t,C*(|t| * ‖lineArray m n ψ t‖):=integral_mono hi.norm (hB.const_mul C) hbound
    _=C*(∫ t,|t| * ‖lineArray m n ψ t‖):=integral_const_mul _ _
    _≤C*(2*a*lineBumpJetBound a J):=mul_le_mul_of_nonneg_left (lineArray_moment_bound_dot ha m n ψ hψ) hC
    _=_:=by ring

theorem lineProfile_street (e : ℝ) (he:e≠0) (A : ℝ×ℝ → ℝ → ℂ)
    (hA : ∀ u ∈ sphere (0:ℝ×ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry A) (u,0)) :
    ∃ a : ℝ, 0<a ∧ a≤1 ∧ ∀ J : ℕ→ℝ, ∃ L : ℝ, 0≤L ∧
      ∀ u ∈ sphere (0:ℝ×ℝ) 1, ∀ (m n:ℕ) (ψ:ℕ→ℝ→ℂ),
        (∀ j, StreetBump a J (ψ j)) →
        StreetEstimate Measure.addHaar volume (closedBall (1:M) 1) (closedBall (1:M) 1)
          (closedBall (0:ℝ) 1) (closedBall 0 2) volume
          (modeLift e u) id (fun t => A u t * lineArray m n ψ t) L := by
  classical
  obtain ⟨a₀,ha₀,hreg,hU⟩:=lineActualArray_all_modes_dot e he
  obtain ⟨r,C,hr,hC,hamp⟩:=lineProfile_c1_window A hA
  let a:=min a₀ (min r 1)
  have ha:0<a:=lt_min ha₀ (lt_min hr one_pos)
  have har:a≤r:=(min_le_right _ _).trans (min_le_left _ _)
  refine ⟨a,ha,(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro J
  obtain ⟨B,hB,hArray⟩:=hU J
  let L:=C*B+2*C*a*lineBumpJetBound a J
  have hQ : 0≤lineBumpJetBound a J := zero_le_one.trans (lineBumpJetBound_pos_dot a J)
  have hL:0≤L:=by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro u hu m n ψ hψ
  obtain ⟨hcont,hzero,hamp'⟩ := hamp u hu
  let b : ℝ → ℂ := (Icc (-r) r).piecewise (A u) (fun _ => 0)
  have hbm : Measurable b := hcont.measurable_piecewise continuousOn_const measurableSet_Icc
  have hb(t:ℝ)(ht:|t|≤r) : b t=A u t := piecewise_eq_of_mem _ _ _ (abs_le.mp ht)
  have hb0 : b 0=A u 0 := hb _ (by simpa using hr.le)
  have hbC : ‖b 0‖≤C := by rwa [hb0]
  have hbs (t:ℝ) (ht:|t|≤r) : ‖b t-b 0‖≤C*|t| := by rw [hb0,hb _ ht]; exact hamp' _ ht
  have htrim : (fun t => A u t*lineArray m n ψ t)=(fun t => b t*lineArray m n ψ t) := by
    funext t
    by_cases ht:|t|≤r
    · rw [hb _ ht]
    · simp [lineArray_support_dot ha m n ψ hψ (t:=t) (by linarith [lt_of_not_ge ht])]
  rw [htrim]
  let U:sphere (0:ℝ×ℝ) 1:=⟨u,hu⟩
  have hψ₀(j:ℕ):StreetBump a₀ J (ψ j):=lineBump_enlarge_support_dot (min_le_left _ _) (hψ j)
  let K₀:=lineArray m n ψ
  let R:=fun t=>(b t-b 0)*K₀ t
  let K:=fun t=>b t*K₀ t
  have hK₀:Integrable K₀ volume:=lineArray_integrable_dot ha m n ψ hψ
  have hKm:Measurable K:=hbm.mul (lineArray_measurable_dot m n ψ hψ)
  obtain ⟨hR,hRbound⟩:=lineProfile_residual ha hC har b hbm hbs m n ψ hψ
  have hKR:K=fun t=>b 0*K₀ t+R t:=by funext t;unfold K R;ring
  have hK:Integrable K volume:=by rw [hKR];exact (hK₀.const_mul (b 0)).add hR
  have h0:‖lineRawCLM e a₀ ha₀.le hreg U K₀ hK₀‖≤B:=by
    rw [lineRawArray_eq_sum_dot e a₀ ha₀.le hreg U ha₀ m n ψ hψ₀]
    exact hArray U m n ψ hψ₀
  have hRawBound:‖lineRawCLM e a₀ ha₀.le hreg U K hK‖≤L:=by
    simp only [hKR]
    rw [lineRawCLM_add_smul_dot e a₀ ha₀.le hreg U (b 0) K₀ R hK₀ hR]
    calc
      _≤‖b 0 • lineRawCLM e a₀ ha₀.le hreg U K₀ hK₀‖+
          ‖lineRawCLM e a₀ ha₀.le hreg U R hR‖:=norm_add_le _ _
      _≤C*B+2*C*a*lineBumpJetBound a J:=by
        rw [norm_smul]
        exact add_le_add (mul_le_mul hbC h0 (norm_nonneg _) hC)
          ((lineRawCLM_norm_dot e a₀ ha₀.le hreg U R hR).trans hRbound)
  let T:=lineRawRightMap e a₀ ha₀.le hreg U
  let G:=fun t (x:LineAmbient)=>(x.1*modeLift e u t,x.2+t)
  have hTG:∀ t,K t≠0→∀ x,T t x=G t x:=by
    intro t ht x
    have hKne:K₀ t≠0:=right_ne_zero_of_mul ht
    have ht':|t|<a/2:=lt_of_not_ge (fun h=>hKne (lineArray_support_dot ha m n ψ hψ h))
    have hsmall:|t|≤a₀:=by linarith [show a ≤ a₀ from min_le_left _ _]
    unfold T lineRawRightMap G
    rw [lineActualCurveUnit_literal_dot e a₀ ha₀.le hreg U hsmall]
    rfl
  have hEq(F:LineAmbient→ℂ):
      rawRightShiftDot volume K T F=streetShift volume (modeLift e u) id K F := by
    apply (rawRightShift_congr_on_weight_dot (ν:=(volume:Measure ℝ)) (F:=F) hTG).trans
    rfl
  intro F hFm hSupp hMass
  let S:=closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 2
  let O:=closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 1
  have hS:MeasurableSet S:=(matrix_window_meas _).prod measurableSet_closedBall
  have hsm:lineAmbientMeasure S<∞:=by
    unfold S
    change ((Measure.addHaar:Measure M).prod (volume:Measure ℝ))
      (closedBall (1:M) 1 ×ˢ closedBall (0:ℝ) 2)<∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (matrix_window_finite _).lt_top
      (isCompact_closedBall _ _).measure_lt_top
  have hSupp':Function.support F⊆S:=by simpa [S] using hSupp
  have hIn:rawL2MassDot (lineAmbientMeasure.restrict S) F≠∞:=by
    simpa [rawL2MassDot,localL2MassDot,lineAmbientMeasure,S,Measure.prod_restrict] using hMass
  have hBound:=rawRightShift_window_bound_dot lineAmbientMeasure volume hKm hK T
    (lineRawRightMap_measurable_dot e a₀ ha₀.le hreg U)
    (lineRawRightMap_preserves_dot e a₀ ha₀.le hreg U)
    (lineRawRightAction_strong_dot e a₀ ha₀.le hreg U) hL hRawBound hFm
    (o:=O) hS hsm hSupp' hIn
  rw [hEq F] at hBound
  simpa [rawL2MassDot,localL2MassDot,lineAmbientMeasure,S,O,Measure.prod_restrict] using hBound

theorem actualOddLines_of_nonzero {d:ℕ} {ε:ℝ} (hd:0<d) (he:ε≠0) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ (flip : Bool) (X : Leg),
      LineEstimate d ε flip X (oddLeg w) := by
  apply odd_lines hd
  intro flip
  exact actualScalarOddLine_nonzero_dot d ε flip (by cases flip <;> simp [signedShear,he])


/-- The selected scales are r·2⁻ʲ. Omitted indices require no hypotheses. -/
def lineProfileSum (r:ℝ) (S : Finset ℕ) (ψ:ℕ→ℝ→ℂ) (t:ℝ) : ℂ :=
  ∑ j ∈ S, (scale r j : ℂ)⁻¹ * ψ j (t / scale r j)

theorem lineProfile_rebase {a r:ℝ} (ha:0<a) (hr:0<r) (hra:r≤a/4)
    {J : ℕ → ℝ} (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (hψ : ∀ j ∈ S, StreetProfile J (ψ j)) :
    ∃ m n : ℕ, ∃ φ : ℕ → ℝ → ℂ,
      (∀ j, StreetBump a (shrinkJet a J) (φ j)) ∧
      lineProfileSum r S ψ = lineArray m n φ := by
  obtain ⟨m,σ,h₀,h₁,he⟩ := rebase_dyadic hr hra
  let φ := fun j : ℕ => if j ∈ S then shrinkBump σ (ψ j) else (fun _ : ℝ => (0:ℂ))
  let n := S.sup id + 1
  have hsub : S ⊆ Finset.range n := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
  refine ⟨m,n,φ,?_,?_⟩
  · intro j
    by_cases hj : j ∈ S
    · simpa only [φ,ite_eq_left hj] using (hψ j hj).shrink ha h₀ h₁
    · simp only [φ,ite_eq_right hj]
      refine ⟨contDiff_const, fun _ _ => rfl, by simp, ?_⟩
      intro k t
      simp only [iteratedDeriv_const,ite_self,norm_zero,shrinkJet]
      positivity
  · funext t
    unfold lineProfileSum lineArray
    rw [←Finset.sum_subset hsub (f:=fun j => (scale 1 (m+j):ℂ)⁻¹ * φ j (t / scale 1 (m+j)))
      (fun j _ hj => by simp [φ,hj])]
    apply Finset.sum_congr rfl
    intro j hj
    have hs : scale r j=σ*scale 1 (m+j) := by
      unfold scale
      rw [he,pow_add]
      ring
    simp only [φ,ite_eq_left hj,shrinkBump,Complex.real_smul,hs,
      Complex.ofReal_inv,Complex.ofReal_mul,_root_.mul_inv_rev,←mul_assoc]
    rw [show σ⁻¹ * (t / scale 1 (m+j)) = t / (σ * scale 1 (m+j)) from by
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring]

/-- Uniform scalar L² estimate for every selected finite dyadic subset.
The threshold is chosen before the derivative bounds. The bound is uniform
in the character frequency, compact parameter, scale set and profiles. -/
theorem lineProfile_modulated (e : ℝ) (he:e≠0) (A : ℝ×ℝ → ℝ → ℂ)
    (hA : ∀ u ∈ sphere (0:ℝ×ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0<r₀ ∧ ∀ J : ℕ→ℝ, ∃ C : ℝ, 0≤C ∧
      ∀ u ∈ sphere (0:ℝ×ℝ) 1, ∀ r : ℝ, 0<r → r≤r₀ →
      ∀ (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ), (∀ j ∈ S, StreetProfile J (ψ j)) →
      ∀ N : ℝ, LineScalar Measure.addHaar (closedBall (1:M) 1) (closedBall (1:M) 1)
        (modeLift e u) (fun t => A u t * lineProfileSum r S ψ t * plusPhase t N) C := by
  obtain ⟨a,ha,ha1,hU⟩ := lineProfile_street e he A hA
  refine ⟨a/4,by positivity,?_⟩
  intro J
  obtain ⟨L,_,hL⟩ := hU (shrinkJet a J)
  refine ⟨lineCost 1 L,Real.sqrt_nonneg _,?_⟩
  intro u hu r hr hra S ψ hψ N
  obtain ⟨m,n,φ,hφ,heq⟩ := lineProfile_rebase ha hr hra S ψ hψ
  rw [heq]
  refine line_modulate (R:=1) (L:=L) ?_ one_pos N ?_
  · simpa only [mul_one] using hL u hu m n φ hφ
  · intro t hne
    by_contra! hgt
    exact hne (by simp [lineArray_support_dot ha m n φ hφ (t:=t) (by linarith)])

#print axioms lineProfile_rebase
#print axioms lineProfile_modulated

#print axioms lineProfile_c1_window
#print axioms lineProfile_residual
#print axioms lineProfile_street
#print axioms actualOddLines_of_nonzero

end Wigner.SupplementLine
end
