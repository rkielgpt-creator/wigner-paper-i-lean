module
public import WignerSupplementOneParameterActualIndexedFrozenChartConstructionDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Ring BigOperators ContDiff

section Held
variable {G E X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Fintype I]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E≃L[ℝ](Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)

/-- Construct the actual indexed held-frame family on the SAME
finite chart data, using genuine common physical adjoint and
inverse ODE collars. Every constant is chosen before original
physical parameters, scales, frame ranks and derivatives. The
actual finite normalized ODE reconstructs the true physical
adjoint and its inverse by uniqueness; no inverse frame norm or
rank hypothesis. The output retains exact identical selected
chart and word data and actual scalar time geometric bounds. -/
theorem oneParamActualIndexedFrozenHeldFamily_of_charts_dot
    (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g)
    (A : OneParamIndexedFrozenAnalyticChartsDot (I:=I) C e g K) :
    ∃ P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K,
      P.tag=A.tag ∧ P.words=A.words ∧ P.chart=A.chart ∧
      Nonempty (OneParamIndexedFrozenCoeffGeometryDot P) := by
  classical
  obtain ⟨R₀,hR₀,hActual⟩ := oneParamGenericLine_adjoint_ODE_on_collar_dot C g e K hK hg
  obtain ⟨R₁,hR₁,hReg⟩ := oneParamGenericLine_adjoint_regularity_collar_dot C g K hK hg
  let T := min A.radius R₀
  have hT : 0<T := lt_min A.radius_pos hR₀
  have hTA : T≤A.radius := min_le_left _ _
  have hTR : T≤R₀ := min_le_right _ _
  let N : ℝ := ∑ i : I,((A.words i).card:ℝ)
  have hN : 0≤N := Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
  have hCard (u : K) : (Fintype.card (A.chart u).table.indices:ℝ)≤N := by
    rw [Fintype.card_coe,A.selected_eq u]
    exact Finset.single_le_sum (f:=fun i : I=>((A.words i).card:ℝ)) (fun i _=>Nat.cast_nonneg _) (Finset.mem_univ (A.tag u))
  let M (n : ℕ) := (n.factorial:ℝ)*(A.bodyConstant*A.bodyBase^n)
  have hM (n : ℕ) : 0≤M n :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg A.body_nonneg (pow_nonneg (zero_le_one.trans A.base_ge) _))
  let J (n : ℕ) := N*(A.bracketConstant+M n)
  have hJ (n : ℕ) : 0≤J n:=mul_nonneg hN (add_nonneg A.bracket_nonneg (hM n))
  let L := (m:ℝ)^2*(J 0)^2
  have hL : 0≤L := by positivity
  let ε := oneParamOperatorODETimeDot T L
  have hε := oneParamOperatorODETime_pos_dot hT hL
  obtain ⟨σ,hσ,hσε,hUp⟩ :=
    oneParamGenericLine_uniform_inverse_upgrade_dot C g e K hK hg ε L hε.1 hL
  let r := min σ R₁
  have hr : 0<r := lt_min hσ hR₁
  have hrσ : r≤σ := min_le_left _ _
  have hrR : r≤R₁ := min_le_right _ _
  have hrε : r≤ε := hrσ.trans hσε.le
  have hrT : r≤T := hrε.trans hε.2
  have hsub : Ioo (-r) r⊆Ioo (-σ) σ := Ioo_subset_Ioo (neg_le_neg hrσ) hrσ
  have hsub' : Ioo (-r) r⊆Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hrε) hrε
  have hHeld (u : K) (δ : ℝ) (hδ : δ∈Icc (0:ℝ) 1) :
      ∃ F : oneParamWordPointFrameDot (A.chart u) δ 0,
        Nonempty (OneParamActualLineHeldFrameDataDot C e (oneParamFreezeActualFamilyDot g u.1)
          (A.chart u) δ 0 F J T r) := by
    let B := A.chart u
    have hTB : T≤B.radius := hTA.trans (A.radius_le u)
    have hNear : |(0:ℝ)-0|≤B.radius := by
      simpa only [sub_self,abs_zero] using B.radius_pos.le
    obtain ⟨F⟩ := oneParamWordBodyChart_pointwise_frame_dot B δ 0
    have hBracket (i j : Fin (oneParamWordPointRankDot B δ 0)) :
        ‖oneParamNormalizedBracketInFrameDot B δ 0 F i j‖≤J 0 := by
      have hCoeff (k : B.table.indices) :
          ‖oneParamBracketScaledCoeffDot B.table δ (F.pick i) (F.pick j) k 0‖≤A.bracketConstant := by
        let s := oneParamBracketWordDegreeDot (F.pick i).1+
          oneParamBracketWordDegreeDot (F.pick j).1-oneParamBracketWordDegreeDot k.1
        change ‖δ^s*B.table.coeff (F.pick i) (F.pick j) k 0‖≤_
        rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hδ.1]
        have hp : δ^s≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hδ.1 hδ.2 s
        exact ((mul_le_of_le_one_left (abs_nonneg _) hp).trans
          (A.bracket_bound u (F.pick i) (F.pick j) k))
      calc
        _≤(Fintype.card B.table.indices:ℝ)*A.bracketConstant :=
          oneParamNormalizedBracketInFrame_norm_le_dot B δ 0 F i j A.bracket_nonneg hCoeff
        _≤N*A.bracketConstant := mul_le_mul_of_nonneg_right (hCard u) A.bracket_nonneg
        _≤J 0 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hM 0)) hN
    have hJet (n : ℕ) (t : ℝ) (ht : |t|≤T) :
        ‖iteratedFDeriv ℝ n (oneParamNormalizedBodyInFrameDot B δ 0 F) t‖≤J n := by
      have hCoeff (k : B.table.indices) :
          ‖iteratedFDeriv ℝ n (fun s : ℝ=>B.coeff k δ s 0) t‖≤M n :=
        oneParamFrozen_timeJet_from_coeff_dot _ t n _
          (A.body_geometric u δ hδ t (ht.trans hTA) k n)
      calc
        _≤(Fintype.card B.table.indices:ℝ)*M n :=
          oneParamFrozen_normalizedBody_timeJet_bound_dot B δ F n hδ t (ht.trans hTB) _ hCoeff
        _≤N*M n := mul_le_mul_of_nonneg_right (hCard u) (hM n)
        _≤J n := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left A.bracket_nonneg) hN
    let Z := fun t : ℝ=>oneParamActualCoordinateAdDot C e (g u.1 (δ*t))
    have hZero : Z 0=ContinuousLinearMap.id ℝ _ := (hActual u.1 u.2 δ hδ).1
    have hBodyBound (t : ℝ) (ht : t∈Icc (-T) T) :
        ‖oneParamNormalizedBodyInFrameDot B δ 0 F t‖≤J 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hJet 0 t (abs_le.mpr ht)
    have hPhys (t : ℝ) (ht : t∈Ioo (-T) T) :
        HasDerivAt Z ((Z t).comp (oneParamActualChartCoordinateBracketDot C e
          (δ • oneParamLineBodyCoordinateDot C (oneParamFreezeActualFamilyDot g u.1)
            e.toContinuousLinearMap (δ*t) 0))) t :=
      (hActual u.1 u.2 δ hδ).2 t ((abs_lt.mpr ht).le.trans hTR)
    obtain ⟨R,hR₀',hR⟩ := oneParamNormalizedFrameAd_reconstruct_ODE_dot B δ 0 F Z T (J 0)
      hT hTB (hJ 0) hδ hNear hBodyBound hBracket hZero hPhys
    let S := oneParamNormalizedFrameReconstructDot B δ 0 F
    let D := oneParamNormalizedFrameAdFieldDot B δ 0 F
    have hBound (t : ℝ) (ht : t∈Ioo (-ε) ε) : ‖D t‖≤L := by
      have hBody : ‖oneParamNormalizedBodyInFrameDot B δ 0 F t‖≤J 0 := by
        simpa only [norm_iteratedFDeriv_zero] using hJet 0 t ((abs_lt.mpr ht).le.trans hε.2)
      exact oneParamNormalizedFrameAdField_norm_le_dot B δ 0 F (hJ 0) hBody hBracket
    have hForw (t : ℝ) (ht : t∈Ioo (-ε) ε) :
        ‖R t-ContinuousLinearMap.id ℝ _‖≤1 ∧ HasDerivAt R ((R t).comp (D t)) t :=
      ⟨(hR t ht).1,(hR t ht).2.1⟩
    have hAd (t : ℝ) (ht : t∈Ioo (-ε) ε) :
        (oneParamActualCoordinateAdDot C e (g u.1 (δ*t))).comp S=S.comp (R t) :=
      (hR t ht).2.2
    have hInv := hUp u.1 u.2 δ hδ (oneParamWordPointRankDot B δ 0) S R D hR₀' hForw hBound hAd
    have hBody (t : ℝ) (ht : |t|≤T) :
        e (δ • oneParamLineBodyDot C (oneParamFreezeActualFamilyDot g u.1) (δ*t) 0)=
          S (oneParamNormalizedBodyInFrameDot B δ 0 F t) := by
      rw [map_smul]
      exact (oneParamNormalizedBodyInFrame_reconstruct_dot B δ 0 F hδ (ht.trans hTB) hNear).symm
    have hInc (t : ℝ) (ht : t∈Ioo (-r) r) :
        HasDerivAt (fun s : ℝ=>C.chart ((g u.1 (δ*t))⁻¹*g u.1 (δ*(t+s))))
          (δ • oneParamLineBodyDot C (oneParamFreezeActualFamilyDot g u.1) (δ*t) 0) 0 := by
      have hδt : |δ*t|≤R₁ := by
        rw [abs_mul,abs_of_nonneg hδ.1]
        exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans ((abs_lt.mpr ht).le.trans hrR)
      exact oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C (oneParamFreezeActualFamilyDot g u.1) 0 δ t
        (oneParamGenericLine_frozenIncrement_analytic_dot C g u.1 (δ*t) 0 (hReg u.1 u.2 (δ*t) hδt).2.2.2.2.2)
    have hCont : Continuous (fun t : ℝ=>g u.1 (δ*t)) :=
      (hg.continuous u.1 u.2).comp (continuous_const.mul continuous_id)
    refine ⟨F,⟨{
      radius_pos:=hr
      radius_le_time:=hrT
      time_le_chart:=hTB
      parameter_near:=hNear
      scale_mem:=hδ
      nonnegative:=hJ
      body_jets:=hJet
      bracket_bound:=hBracket
      body_reconstruct:=hBody
      continuous_line:=hCont
      true_increment:=hInc
      R:=R
      R_zero:=hR₀'
      inverse_zero:=hInv.1
      forward_ODE:=fun t ht=>(hForw t (hsub' ht)).2
      inverse_ODE:=?_
      inverse_left:=?_
      inverse_right:=?_
      norm_both:=?_
      conjugation_both:=?_
      adjoint_both:=?_ }⟩⟩
    · intro t ht
      exact (hInv.2 t (hsub ht)).2.2.2.2.1
    · intro t ht
      exact (hInv.2 t (hsub ht)).1
    · intro t ht
      exact (hInv.2 t (hsub ht)).2.1
    · intro t ht
      have h:=hInv.2 t (hsub ht)
      exact ⟨h.2.2.2.1,h.2.2.1⟩
    · intro t ht
      have h:=hInv.2 t (hsub ht)
      exact ⟨h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
    · intro t ht
      exact (hInv.2 t (hsub ht)).2.2.2.2.2.2.2
  let P : OneParamIndexedFrozenHeldFamilyDot (I:=I) C e g K :=
    {tag:=A.tag
     words:=A.words
     chart:=A.chart
     selected_eq:=A.selected_eq
     J:=J
     T:=T
     r:=r
     time_pos:=hT
     radius_pos:=hr
     radius_le_time:=hrT
     time_le_chart:=fun u=>hTA.trans (A.radius_le u)
     jet_nonnegative:=hJ
     held:=hHeld}
  refine ⟨P,rfl,rfl,rfl,⟨{
    C₀:=A.bodyConstant
    K₀:=A.bodyBase
    nonnegative:=A.body_nonneg
    geometric:=A.base_ge
    bound:=?_ }⟩⟩
  intro u δ hδ k n
  simpa only [zero_add] using A.body_geometric u δ hδ 0
    (by simpa only [abs_zero] using A.radius_pos.le) k n

end Held

/-- Actual arbitrary finite-dimensional compact original parameter
family admits true pointwise frozen normalized frames of variable
rank, common all-order body bounds and physical forward/inverse
adjoint ODEs, together with uniform genuine geometric coefficients.
This is the exact same indexed family consumed by the actual
positive-word sampled Gram. No conditional chart, rank, inverse
or analytic division premise remains. -/
theorem oneParamActualIndexedFrozenHeldFamily_exists_dot
    {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [T2Space G]
    (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E≃L[ℝ](Fin m→ℝ))
    (g : X→ℝ→G) (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ tags : Finset K,∃ P : OneParamIndexedFrozenHeldFamilyDot (I:=tags) C e g K,
      Nonempty (OneParamIndexedFrozenCoeffGeometryDot P) := by
  obtain ⟨tags,⟨A⟩⟩ := oneParamActualIndexedFrozenAnalyticCharts_exists_dot C e g K hK hg
  obtain ⟨P,_,_,_,hQ⟩ := oneParamActualIndexedFrozenHeldFamily_of_charts_dot C e g K hK hg A
  exact ⟨tags,P,hQ⟩

#check oneParamActualIndexedFrozenHeldFamily_of_charts_dot
#print axioms oneParamActualIndexedFrozenHeldFamily_of_charts_dot
#check oneParamActualIndexedFrozenHeldFamily_exists_dot
#print axioms oneParamActualIndexedFrozenHeldFamily_exists_dot

end Wigner.Supplement51.Parametric
