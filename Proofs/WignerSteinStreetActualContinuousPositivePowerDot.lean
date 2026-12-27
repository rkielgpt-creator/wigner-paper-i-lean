module
public import WignerSteinStreetActualReserveReindexDot
public import WignerSteinStreetMaskCotlarClosureDot

@[expose] public section
/-! Passing from smooth bounded tests to the actual arbitrary L²
matrix coefficient on the compact physical word image. This does not
assume a smooth or norm-continuous regular representation. The exact
positive 21st power is then converted to the 42nd pair-operator norm. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option synthInstance.maxSize 8192
attribute [local instance] realPlaneHaar
open Matrix NormedSpace Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate BigOperators ContDiff InnerProductSpace InnerProduct

def actualCombinedIntegralDot (e dj hj dk hk : ℝ) (ψj χj ψk χk : ℝ→ℂ)
    (f : Aug→ℂ) : ℂ :=
  ∫ pq : BlockParam×FullParam,actualCombinedWeightDot ψj χj ψk χk pq *
    f (actualCombinedWordDot e dj hj dk hk pq)

/-- Uniform continuous-test extension of a bound already proved for
smooth tests. The full combined support is compact; the approximation
is on this support's actual word image, not on an invented chart. -/
theorem actualCombinedIntegral_continuous_bound_dot
    {r A : ℝ} {ψj χj ψk χk : ℝ→ℂ}
    (hψj : ScalarCancellationProfileDot r A ψj) (hχj : ScalarCancellationProfileDot r A χj)
    (hψk : ScalarCancellationProfileDot r A ψk) (hχk : ScalarCancellationProfileDot r A χk)
    (e dj hj dk hk : ℝ) {f : Aug→ℂ} (hf : Continuous f) {M B : ℝ}
    (hM : 0≤M) (hfB : ∀ G,‖f G‖≤M)
    (hSmooth : ∀ g : Aug→ℂ,ContDiff ℝ 1 g → (∀ G,‖g G‖≤3*M) →
      ‖actualCombinedIntegralDot e dj hj dk hk ψj χj ψk χk g‖≤B) :
    ‖actualCombinedIntegralDot e dj hj dk hk ψj χj ψk χk f‖≤B := by
  let a := actualCombinedWeightDot ψj χj ψk χk
  let Φ := actualCombinedWordDot e dj hj dk hk
  let I := actualCombinedIntegralDot e dj hj dk hk ψj χj ψk χk
  let mass := ∫ pq : BlockParam×FullParam,‖a pq‖
  have hmass : 0≤mass := integral_nonneg (fun _=>norm_nonneg _)
  have hac : Continuous a := actualCombinedWeight_continuous_dot hψj hχj hψk hχk
  have hsa : HasCompactSupport a := actualCombinedWeight_compact_dot hψj hχj hψk hχk
  have hI : Integrable a volume := hac.integrable_of_hasCompactSupport hsa
  have hΦ : Continuous Φ := actualCombinedWord_continuous_dot e dj hj dk hk
  let K := Φ '' combinedParamCubeDot r
  have hK : IsCompact K := (combinedParamCube_compact_dot r).image hΦ
  by_contra! hBad
  change B<‖I f‖ at hBad
  let δ := (‖I f‖-B)/(2*(mass+1))
  have hδ : 0<δ := div_pos (sub_pos.mpr hBad) (by positivity)
  obtain ⟨g,hg,hgB,hApprox⟩ :=
    boundedContinuous_smoothApprox_compact_dot hf hM hfB hK hδ
  have hGB : ‖I g‖≤B := hSmooth g (hg.of_le (by simp)) hgB
  have hIf := combinedWordIntegrable_dot hψj hχj hψk hχk e dj hj dk hk hf
  have hIg := combinedWordIntegrable_dot hψj hχj hψk hχk e dj hj dk hk hg.continuous
  have hErr : ‖I f-I g‖≤δ*mass := by
    change ‖(∫ pq,a pq*f (Φ pq))-(∫ pq,a pq*g (Φ pq))‖≤_
    rw [←integral_sub hIf hIg]
    calc
      _≤∫ pq : BlockParam×FullParam,δ*‖a pq‖ := by
        apply norm_integral_le_of_norm_le (hI.norm.const_mul δ)
        filter_upwards with pq
        rw [←mul_sub,norm_mul,mul_comm δ]
        by_cases hp : pq∈combinedParamCubeDot r
        · have hh := hApprox (Φ pq) ⟨pq,hp,rfl⟩
          rw [norm_sub_rev] at hh
          exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        · have ha0 : a pq=0 := image_eq_zero_of_notMem_tsupport (fun he=>
            hp (actualCombinedWeight_support_dot hψj hχj hψk hχk he))
          unfold a at ha0
          simp [a,ha0]
      _=_ := integral_const_mul δ _
  have hδmass : δ*mass≤(‖I f‖-B)/2 := by
    calc
      _≤δ*(mass+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _=_ := by dsimp [δ]; field_simp [show mass+1≠0 by linarith]
  have hTri : ‖I f‖≤‖I f-I g‖+‖I g‖ := by
    simpa only [sub_add_cancel] using norm_add_le (I f-I g) (I g)
  linarith

/-- The complete genuine positive power of the actual two dyadic
atoms. Both scales may vary independently; the only relative
hypothesis is that the selected j-axis is fine at the claimed ratio. -/
theorem actualDyadicPairPow42_fine_dot (e : ℝ) (he : 0<e) :
    ∃ r lam₀ : ℝ,0<r ∧ r≤1 ∧ 0<lam₀ ∧ lam₀≤1 ∧
      ∀ A : ℝ,1≤A → ∃ C : ℝ,1≤C ∧
      ∀ dj hj dk hk : ℝ,
      dj∈Set.Ioc (0:ℝ) 1 → hj∈Set.Ioc (0:ℝ) 1 →
      dk∈Set.Ioc (0:ℝ) 1 → hk∈Set.Ioc (0:ℝ) 1 →
      ∀ axis : Bool,∀ ψj χj ψk χk : ℝ→ℂ,
      ∀ hψj : ScalarCancellationProfileDot r A ψj,
      ∀ hχj : ScalarCancellationProfileDot r A χj,
      ∀ hψk : ScalarCancellationProfileDot r A ψk,
      ∀ hχk : ScalarCancellationProfileDot r A χk,
      ∀ c lam : ℝ,0<lam → lam≤lam₀ →
      reserveFineRatioDot axis (max dj dk) (max hj hk) dj hj≤lam^41 →
      ‖(integratedKernelDot (actualAtomKernelDot hψj hχj false c e dj hj)).adjoint *
        integratedKernelDot (actualAtomKernelDot hψk hχk false c e dk hk)‖^42 ≤ C*lam := by
  obtain ⟨r,lam₀,K,hr,hr1,hlam₀,hlam₀1,hK,hSmooth⟩:=reserveWordCoefficient_bound_dot e
  refine ⟨r,lam₀,hr,hr1,hlam₀,hlam₀1,?_⟩
  intro A hA
  let D := K*(160*A^161)*(2*r*A)*A^7*
    (volume (Metric.closedBall (0:ReservedOtherParamDot) r)).toReal
  let C := max 1 (3*D)
  have hD : 0≤D := by dsimp [D]; positivity
  have hC : 1≤C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro dj hj dk hk hdj hhj hdk hhk axis ψj χj ψk χk hψj hχj hψk hχk c lam hlam hlam1 hRatio
  obtain ⟨pick,hpick,hn⟩ := exists_max_frame e (max dj dk) (max hj hk) he
    (hdj.1.trans_le (le_max_left _ _)) (hhj.1.trans_le (le_max_left _ _))
  let Tj := integratedKernelDot (actualAtomKernelDot hψj hχj false c e dj hj)
  let Tk := integratedKernelDot (actualAtomKernelDot hψk hχk false c e dk hk)
  let P := Tj.adjoint*Tk
  let U := (P*(Tk.adjoint*Tj))^21
  have hU : ‖U‖≤C*lam := by
    apply operator_norm_of_all_inner_bound_dot U (mul_nonneg (by linarith) hlam.le)
    intro v x
    let f := actualWordCoefficientTestDot c v x
    let M := ‖v‖*‖x‖
    have hM : 0≤M := by positivity
    have hf : Continuous f := actualWordCoefficientTest_continuous_dot c v x
    have hfB : ∀ G,‖f G‖≤M := actualWordCoefficientTest_bound_dot c v x
    have hI : ‖actualCombinedIntegralDot e dj hj dk hk ψj χj ψk χk f‖≤C*lam*M := by
      apply actualCombinedIntegral_continuous_bound_dot hψj hχj hψk hχk e dj hj dk hk hf hM hfB
      intro g hg hgB
      rw [actualCombinedIntegralDot,←reserveWordCoefficient_eq_combined_dot
        hψj hχj hψk hχk axis e dj hj dk hk hg.continuous]
      have hh := hSmooth dj hj dk hk hdj hhj hdk hhk pick hpick hn axis
        ψj χj ψk χk A hA hψj hχj hψk hχk g (3*M) lam (by positivity) hlam hlam1 hRatio hg hgB
      change ‖reserveWordCoefficientDot axis e dj hj dk hk ψj χj ψk χk g‖≤D*(3*M)*lam at hh
      exact hh.trans (calc
        D*(3*M)*lam=(3*D)*lam*M := by ring
        _≤C*lam*M := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le) hM)
    have hEq := actualBlockFull_positive_power_inner_dot hψj hχj hψk hχk c e dj hj dk hk v x
    change ⟪v,U x⟫_ℂ=actualCombinedIntegralDot e dj hj dk hk ψj χj ψk χk f at hEq
    rw [hEq]
    exact hI.trans_eq (by dsimp [M]; ring)
  have hStar : star P=Tk.adjoint*Tj := by
    simp [P,star_mul,ContinuousLinearMap.star_eq_adjoint]
  change ‖P‖^42≤C*lam
  rcases subsingleton_or_nontrivial AmbientL2Dot with htriv | hnon
  · have hp : P = 0 := by exact ContinuousLinearMap.ext (fun _ => htriv.elim _ _)
    rw [hp,norm_zero,zero_pow (by decide)]
    exact mul_nonneg (zero_le_one.trans hC) hlam.le
  rw [←pair_positive_power_norm_dot P,hStar]
  exact hU

#print axioms actualCombinedIntegral_continuous_bound_dot
#print axioms actualDyadicPairPow42_fine_dot
end WignerPaperISteinStreet
