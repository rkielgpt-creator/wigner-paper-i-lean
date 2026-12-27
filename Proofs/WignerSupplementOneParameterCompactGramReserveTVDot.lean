module
public import WignerSupplementOneParameterActualCompactLiteralMovingGeometryDot
public import WignerSupplementGeneralRectangularLocalAnalyticColumnsDot
public import WignerSupplementGeneralRectangularActualFiberBadDot
public import WignerSupplementGeneralStreetReserveMotionDot
public import WignerSupplementGeneralRectangularMovingTranslationDot
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix MeasureTheory MeasureTheory.Measure Wigner.SupplementPV
open WignerPaperISteinStreet Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators ContDiff ENNReal

section Compact
variable {G Z P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [TopologicalSpace P]
  (C : PaperLocalAnalyticGroupChartDot G Z)
variable {d M : ℕ}

/-- For a fixed numerical rank, the genuine joint directional
analytic compact Gram family gives one uniform rectangular TV
bound for every actual literal reserve realization. The columns
are extended by the existing real smooth cutoff on a neighborhood
of the support cube; all first jets there are exactly unchanged.
The determinant threshold is obtained on the actual compact
parameter subtype, with genuine local analytic nonzero fibers.

The actual decoder transports the bounded continuous group test
on the true compact chart image; ordinary Tietze extension costs
at most a factor two, then the existing actual continuous-test
TV receiver applies. Neither differential nor norm bound of
the decoder enters the estimate. The constants are independent
of the actual realization and test or amplitude. -/
theorem oneParamCompactGram_actualReserve_TV_dot
    (A : Set P) (hA : IsCompact A)
    (W : P→(Fin M→ℝ)→Matrix (Fin d) (Fin M) ℝ)
    (D : P→(Fin M→ℝ)→ℝ)
    (hEntry : ∀ i j,PaperJointDirectionalAnalyticDot
      (fun θ x=>W θ x i j) A (ball (0:Fin M→ℝ) 4))
    (hGram : PaperJointDirectionalAnalyticDot D A (ball (0:Fin M→ℝ) 4))
    (hNonzero : ∀ θ∈A,∃ x∈ball (0:Fin M→ℝ) 4,D θ x≠0)
    (hDet : ∀ θ∈A,∀ x∈closedBall (0:Fin M→ℝ) 3,
      D θ x=generalRectangularDetDot (W θ) x)
    (U₀ : ℝ) (hU₀ : 0≤U₀) :
    ∃ N : ℕ,0<N ∧ ∃ «λ₀» Ctv : ℝ,0<«λ₀» ∧ «λ₀»≤1 ∧ 0≤Ctv ∧
      ∀ θ∈A,∀ «λ» : ℝ,0<«λ»→«λ»≤«λ₀»→∀ ρ : ℝ,0≤ρ→ρ≤«λ»^(8*N+1)→
      ∀ (motion : ℝ→G) (word : (Fin M→ℝ)→G),
      ∀ _H : OneParamActualLiteralReserveRealizationDot C motion word (W θ) (U₀*ρ),
      ∀ (a : (Fin M→ℝ)→ℂ) (B : ℝ),1≤B→ContDiff ℝ 1 a→
        tsupport a⊆closedBall (0:Fin M→ℝ) 3→
        (∀ x∈closedBall (0:Fin M→ℝ) 3,‖a x‖≤B)→
        (∀ x∈closedBall (0:Fin M→ℝ) 3,∀ j : Fin M,
          ‖fderiv ℝ a x (Pi.single j (1:ℝ))‖≤B)→
      ∀ (f : G→ℂ) (L : ℝ),0≤L→Continuous f→(∀ q,‖f q‖≤L)→
      ‖(∫ x,a x*f (motion 1*word x))-(∫ x,a x*f (motion 0*word x))‖≤
        Ctv*B*L*«λ» := by
  classical
  let X := Fin M→ℝ
  let S := closedBall (0:X) 3
  let U := ball (0:X) 4
  let v : Fin M→X := fun j=>Pi.single j (1:ℝ)
  have hSU : S⊆U := fun x hx=>Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx).trans_lt (by norm_num))
  have hSub : A×ˢS⊆A×ˢU := fun z hz=>⟨hz.1,hSU hz.2⟩
  have hValue (i : Fin d) (j : Fin M) :
      ContinuousOn (fun z : P×X=>W z.1 z.2 i j) (A×ˢS) := by
    have hu := ((hEntry i j).jets 0 (0:X)).mono hSub
    unfold paperDirectionalJetDot at hu
    simpa only [iteratedDeriv_zero,zero_smul,add_zero] using! hu
  have hLine (i : Fin d) (j b : Fin M) :
      ContinuousOn (fun z : P×X=>deriv (fun t : ℝ=>W z.1 (z.2+t•v b) i j) 0) (A×ˢS) := by
    have hu := ((hEntry i j).jets 1 (v b)).mono hSub
    unfold paperDirectionalJetDot at hu
    simpa only [iteratedDeriv_one] using! hu
  obtain ⟨W',B₀,hB₀,hSmooth,hSame,_,hBValue,hBDeriv⟩ :=
    generalRectangularLocalAnalyticColumns_extend_dot W A U 3 (by norm_num) hA isOpen_ball hSU v
      (fun θ hθ i j x hx=>(hEntry i j).analytic θ hθ x hx) hValue hLine
  obtain ⟨K,hK,hCost⟩ :=
    generalRectangularUniformFirstJet_cost_dot W' A S v B₀ hB₀ hSmooth hBValue hBDeriv
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let phi : A×X→P×X := fun z=>(z.1.val,z.2)
  have hphi : Continuous phi := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hDJ (j : ℕ) (e : X) :
      ContinuousOn (fun z : P×X=>analyticLineDerivativeDot j (D z.1) z.2 e) (A×ˢU) := by
    simpa only [paperDirectionalJetDot,analyticLineDerivativeDot] using! hGram.jets j e
  have hJetA (j : ℕ) (e : X) (z : A×X) (hz : z∈(univ : Set A)×ˢS) :
      ContinuousAt (fun y : A×X=>analyticLineDerivativeDot j (D y.1.val) y.2 e) z := by
    have hMap : MapsTo phi ((univ : Set A)×ˢU) (A×ˢU) :=
      fun y hy=>⟨y.1.property,hy.2⟩
    have hC := (hDJ j e).comp hphi.continuousOn hMap
    have hN : (univ : Set A)×ˢU∈𝓝 z :=
      (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hSU hz.2⟩
    simpa only [Function.comp_def,phi] using hC.continuousAt hN
  have hReal (p : A) (_hp : p∈(univ : Set A)) (x : X) (hx : x∈S) :
      D p.val x=generalRectangularDetDot (W' p.val) x := by
    unfold generalRectangularDetDot
    rw [hSame p.val p.property x hx]
    exact hDet p.val p.property x hx
  have hConn : IsPreconnected U := (convex_ball (0:X) 4).isPreconnected
  obtain ⟨N,hN,«λ₀»,Cbad,«hλ₀»,«hλ₀1»,hCbad,hBad⟩ :=
    generalRectangularBad_of_actual_analyticFiber_dot (fun p : A=>W' p.val) (fun p : A=>D p.val)
      univ U S ((univ : Set A)×ˢS) (isCompact_univ.prod (isCompact_closedBall _ _))
      (fun z hz=>⟨hz.1,hSU hz.2⟩) (fun _ hz=>hz) isOpen_ball hConn
      (fun p _ x hx=>hGram.analytic p.val p.property x hx)
      (fun p _=>hNonzero p.val p.property) hJetA hReal
  let Vol := (volume S).toReal
  let Ct := (3*(M:ℝ)*K^2*U₀*Vol+2*(Cbad+Vol))*6
  have hCt : 0≤Ct := by
    have hVol : 0≤Vol := ENNReal.toReal_nonneg
    have hK0 : 0≤K := zero_le_one.trans hK
    dsimp [Ct]
    positivity
  refine ⟨N,hN,«λ₀»,Ct,«hλ₀»,«hλ₀1»,hCt,?_⟩
  intro θ hθ «λ» «hλ» hsmall ρ _hρ hRatio motion word H a B hB ha hSupp ha0 ha1 f L hL hf hfB
  let Q := H.Q
  let Kimg := (Function.uncurry Q) '' oneParamActualMovingCompactDomainDot M
  let fK : C(Kimg,ℂ) := ⟨fun z=>f (C.chart.symm z),
    continuousOn_iff_continuous_domRestrict.mp (hf.comp_continuousOn H.continuous_decode)⟩
  obtain ⟨f',hf',hf'B,hf'Eq⟩ := generalStreet_bounded_closed_test_extension_dot
    H.compact_image.isClosed fK hL (fun z=>hfB _)
  have hIntegral (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      (∫ x,a x*f' (Q s x))=∫ x,a x*f (motion s*word x) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈S
    · have hz : (s,x)∈oneParamActualMovingCompactDomainDot M := ⟨hs,hx⟩
      have hImg : Q s x∈Kimg := ⟨(s,x),hz,rfl⟩
      have he := hf'Eq ⟨Q s x,hImg⟩
      change f' (Q s x)=f (C.chart.symm (Q s x)) at he
      rw [he,H.actual_decode (s,x) hz]
    · have ha0' : a x=0 := image_eq_zero_of_notMem_tsupport (fun hx'=>hx (hSupp hx'))
      simp only [ha0',zero_mul]
  have hColumns (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (x : X) (hx : x∈tsupport a) (b : Fin M) :
      fderiv ℝ (Q s) x (v b)=H.V s x (W' θ x *ᵥ Pi.single b 1) := by
    rw [hSame θ hθ x (hSupp hx)]
    exact H.physical_columns s hs x (hSupp hx) b
  have hSpeed (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖H.vel s‖≤U₀*«λ»^(8*N+1) :=
    (H.velocity_bound s hs).trans (mul_le_mul_of_nonneg_left hRatio hU₀)
  have hTV := generalRectangularMovingTV_uniform_continuous_dot Q H.V (W' θ) H.vel v a f' S
    (isCompact_closedBall _ _) N hN «hλ» (hsmall.trans «hλ₀1») hB hK hU₀
    (by positivity : 0≤2*L) hCbad H.smooth (hSmooth θ) ha hSupp hf' hf'B
    (fun s hs x hx=>H.motion_derivative s hs x (hSupp hx)) hColumns ha0 ha1
    (fun x hx b=>(hCost θ hθ x hx b).1)
    (fun s _ x hx b=>((hCost θ hθ x hx b).2 (H.vel s)).1)
    (fun s _ x hx b=>((hCost θ hθ x hx b).2 (H.vel s)).2)
    hSpeed (hBad ⟨θ,hθ⟩ (mem_univ _) «λ» «hλ» hsmall)
  rw [←hIntegral 1 (by norm_num),←hIntegral 0 (by norm_num)]
  exact hTV.trans_eq (by dsimp [Ct,Vol]; ring)

end Compact

#check oneParamCompactGram_actualReserve_TV_dot
#print axioms oneParamCompactGram_actualReserve_TV_dot

end Wigner.Supplement51.Parametric
