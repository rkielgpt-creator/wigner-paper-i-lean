module
public import WignerSupplementOneParameterActualReserveMotionFubiniDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open MeasureTheory Set Metric Filter Complex WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal InnerProductSpace BigOperators ComplexConjugate ContDiff

section Cancellation
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (g : ℝ→G) (hg : Continuous g) (τ ρ : ℝ)
  (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ)
include hg

/-- Cancel the first actual fine scalar profile, with the other
three actual signed reserve profiles fixed. Their absolute mass
cost is the true radius-three cube cost. The smoothing input is
only an actual bounded continuous group-test difference. -/
theorem oneParamReserveMoment_bound_dot {A : ℝ} (hA : 1≤A)
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    {f : G→ℂ} (hf : Continuous f) {M L : ℝ} (hM : 0≤M) (hL : 0≤L)
    (hfB : ∀ a,‖f a‖≤M)
    (hSmooth : ∀ z∈closedBall (0:Fin 3→ℝ) 3,∀ t∈closedBall (0:ℝ) 3,
      ‖oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z t-
        oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z 0‖≤L*M) :
    ‖oneParamReserveMomentDot g τ ρ ψ χ flip n f‖≤
      L*M*(6*A)*A^3*(volume (closedBall (0:Fin 3→ℝ) 3)).toReal := by
  let a := oneParamReserveSuffixWeightDot ψ χ flip
  let b := oneParamSignedScalarProfileDot (!flip) ψ
  let H := oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f
  let κ := oneParamReserveSuffixProfileDot ψ χ flip
  have hA0 : 0≤A := zero_le_one.trans hA
  have hbi : ScalarCancellationProfileDot 3 A b := oneParamSignedScalarProfile_good_dot hψ (!flip)
  have hκ := oneParamReserveSuffixProfile_good_dot hψ hχ flip
  have ha : Continuous a := (oneParamProductProfile_smooth_dot κ hκ).continuous
  have hs : tsupport a⊆closedBall (0:Fin 3→ℝ) 3 := oneParamProductProfile_support_dot κ hκ
  have hsa : HasCompactSupport a := oneParamProductProfile_compact_dot κ hκ
  have hmass := compact_amplitude_mass_dot (isCompact_closedBall (0:Fin 3→ℝ) 3)
    measurableSet_closedBall ha hs (pow_nonneg hA0 3)
    (fun z _=>oneParamProductProfile_norm_dot κ hκ z)
  have hInner := (oneParamReserveInnerWeight_actual_budget_dot hA hψ hχ flip n).2.2.2.2.2
  have hcont := oneParamReserveInnerCoeff_continuous_dot g hg τ ρ ψ χ flip n hInner hf hfB
  let K := L*M*(6*A)
  have hK : 0≤K := by dsimp [K]; positivity
  have hCancel (z : Fin 3→ℝ) (hz : z∈closedBall (0:Fin 3→ℝ) 3) :
      ‖∫ t,b t*H z t‖≤K := by
    have hc : Continuous (H z) := hcont.comp (continuous_const.prodMk continuous_id)
    have hB := compact_profile_cancellation_bound_dot hbi hc (mul_nonneg hL hM) (hSmooth z hz)
    exact hB.trans (mul_le_mul_of_nonneg_left
      (by simpa only [show 2*(3:ℝ)=6 by norm_num] using hbi.mass_bound (by norm_num) hA0)
      (mul_nonneg hL hM))
  have hI : Integrable (fun z : Fin 3→ℝ=>K*‖a z‖) volume :=
    (ha.norm.integrable_of_hasCompactSupport hsa.norm).const_mul K
  change ‖∫ z,a z*(∫ t,b t*H z t)‖≤_
  calc
    _≤∫ z : Fin 3→ℝ,K*‖a z‖ := by
      apply norm_integral_le_of_norm_le hI
      filter_upwards with z
      rw [norm_mul,mul_comm K]
      by_cases hz : z∈closedBall (0:Fin 3→ℝ) 3
      · exact mul_le_mul_of_nonneg_left (hCancel z hz) (norm_nonneg _)
      · have ha0 : a z=0 := image_eq_zero_of_notMem_tsupport (fun hz'=>hz (hs hz'))
        simp only [ha0,norm_zero,zero_mul,le_rfl]
    _=K*(∫ z,‖a z‖) := integral_const_mul K _
    _≤K*(A^3*(volume (closedBall (0:Fin 3→ℝ) 3)).toReal) :=
      mul_le_mul_of_nonneg_left hmass hK
    _=_ := by dsimp [K]; ring

end Cancellation

section Word
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : OneParamStrongUnitaryActionDot G H) (g : ℝ→G) (hg : Continuous g)
  (τ ρ : ℝ) (ψ χ : ℝ→ℂ) (flip : Bool) (n : ℕ)

/-- Actual alternating positive word operator norm, obtained by
testing every genuine scalar Hilbert matrix coefficient and
cancelling the first fine profile. -/
theorem oneParamPositiveWord_from_reserve_difference_dot {A : ℝ} (hA : 1≤A)
    (hψ : ScalarCancellationProfileDot 3 A ψ) (hχ : ScalarCancellationProfileDot 3 A χ)
    {L : ℝ} (hL : 0≤L)
    (hSmooth : ∀ (f : G→ℂ) M,Continuous f→0≤M→(∀ a,‖f a‖≤M)→
      ∀ z∈closedBall (0:Fin 3→ℝ) 3,∀ t∈closedBall (0:ℝ) 3,
      ‖oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z t-
        oneParamReserveInnerCoeffDot g τ ρ ψ χ flip n f z 0‖≤L*M) :
    let T := oneParamUnitaryAtomDot U g hg (τ*ρ) ψ hψ.integrable
    let S := oneParamUnitaryAtomDot U g hg τ χ hχ.integrable
    let P := generalAOSignedPairDot (!flip) T S
    ‖(P*star P)^(n+1)‖≤L*(6*A)*A^3*(volume (closedBall (0:Fin 3→ℝ) 3)).toReal := by
  dsimp only
  have hA0 : 0≤A := zero_le_one.trans hA
  apply operator_norm_of_all_inner_bound_dot _ (by positivity)
  intro v x
  let f := U.coefficient v x
  let M := ‖v‖*‖x‖
  have hM : 0≤M := by dsimp [M]; positivity
  have hf := U.coefficient_continuous v x
  have hfB := U.coefficient_bound v x
  rw [oneParamPositive_reserved_moment_dot U g hg τ ρ ψ χ hψ.integrable hχ.integrable flip n v x]
  rw [←oneParamReserveMoment_eq_word_dot g hg τ ρ ψ χ flip n hA hψ hχ hf hfB]
  exact (oneParamReserveMoment_bound_dot g hg τ ρ ψ χ flip n hA hψ hχ hf hM hL hfB
    (hSmooth f M hf hM hfB)).trans_eq (by dsimp [M]; ring)

end Word

section Actual
variable {G E H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)
  (U : OneParamStrongUnitaryActionDot G H)

/-- True small-fine-ratio alternating positive word bound for
the actual arbitrary strongly continuous unitary action and
compact real parameter analytic curve family. It follows from
the actual rank-free normalized compact geometry and literal
one-coordinate cancellation. Both alternating adjoint orders
are represented, with the explicit opposite flip convention.
The physical clock and word length precede the profile budget. -/
theorem oneParamActualLine_small_ratio_positiveWord_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ w N : ℕ,0<w ∧ 0<N ∧ ∃ τ «λ₀» : ℝ,0<τ ∧ τ≤1 ∧ 0<«λ₀» ∧ «λ₀»≤1 ∧
      ∀ A : ℝ,1≤A→∃ Cword : ℝ,1≤Cword ∧
      ∀ (u : ℝ) (hu : u∈K),∀ δ∈Icc (0:ℝ) 1,∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
      ∀ «λ» : ℝ,0<«λ»→«λ»≤«λ₀»→ρ≤«λ»^(8*N+1)→
      ∀ (ψ χ : ℝ→ℂ) (hψ : ScalarCancellationProfileDot 3 A ψ)
        (hχ : ScalarCancellationProfileDot 3 A χ),
      let h₀ := fun q : ℝ=>g u (δ*q)
      let hCont : Continuous h₀ := (hg.continuous u hu).comp (continuous_const.mul continuous_id)
      let T := oneParamUnitaryAtomDot U h₀ hCont (τ*ρ) ψ hψ.integrable
      let S := oneParamUnitaryAtomDot U h₀ hCont τ χ hχ.integrable
      let P := generalAOSignedPairDot (!flip) T S
      ‖(P*star P)^(2^w)‖≤Cword*«λ» := by
  obtain ⟨w,N,hw,hN,τ,«λ₀»,Ctv,hτ,hτ1,«hλ₀»,«hλ₀1»,hCtv,hTV⟩ :=
    oneParamActualLine_literalReserve_uniformTV_dot C g K hK hg
  let n : ℕ := 2^w-1
  have hp : (0:ℕ)<2^w := by positivity
  have hn : n+1=2^w := by dsimp [n]; omega
  refine ⟨w,N,hw,hN,τ,«λ₀»,hτ,hτ1,«hλ₀»,«hλ₀1»,?_⟩
  intro A hA
  let B := oneParamReserveInnerAmplitudeBudgetDot A n
  let V := (volume (closedBall (0:Fin 3→ℝ) 3)).toReal
  let Cword := max 1 (Ctv*B*(6*A)*A^3*V)
  refine ⟨Cword,le_max_left _ _,?_⟩
  intro u hu δ hδ ρ hρ flip «λ» «hλ» hsmall hRatio ψ χ hψ hχ
  let h₀ := fun q : ℝ=>g u (δ*q)
  have hCont : Continuous h₀ := (hg.continuous u hu).comp (continuous_const.mul continuous_id)
  let a := oneParamReserveInnerWeightDot ψ χ flip n
  obtain ⟨hB,ha,hSupp,ha0,ha1,_⟩ := oneParamReserveInnerWeight_actual_budget_dot hA hψ hχ flip n
  let L := Ctv*B*«λ»
  have hL : 0≤L := by
    exact mul_nonneg (mul_nonneg hCtv (zero_le_one.trans hB)) «hλ».le
  have hUnit (i : Fin (n*4)) : ‖(Pi.single i (1:ℝ) : Fin (n*4)→ℝ)‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j=i
    · subst j
      simp
    · simp [h]
  have hSmooth (f : G→ℂ) (M : ℝ) (hf : Continuous f) (hM : 0≤M) (hfB : ∀ a,‖f a‖≤M)
      (z : Fin 3→ℝ) (hz : z∈closedBall (0:Fin 3→ℝ) 3)
      (t : ℝ) (ht : t∈closedBall (0:ℝ) 3) :
      ‖oneParamReserveInnerCoeffDot h₀ τ ρ ψ χ flip n f z t-
        oneParamReserveInnerCoeffDot h₀ τ ρ ψ χ flip n f z 0‖≤L*M := by
    let f₀ := fun q=>f ((oneParamActualLiteralReserveAtomDot h₀ τ ρ flip 0*
      oneParamActualLiteralReserveSuffixDot h₀ τ ρ flip z)*q)
    have hf₀ : Continuous f₀ := hf.comp (continuous_const.mul continuous_id)
    have hf₀B : ∀ q,‖f₀ q‖≤M := fun _=>hfB _
    have hz' : ‖z‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have ht' : |t|≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
    have h := hTV u hu δ hδ ρ hρ flip z hz' t ht' «λ» «hλ» hsmall hRatio a B hB ha hSupp
      (fun x _=>ha0 x) (fun x _ j=>ha1 x (Pi.single j (1:ℝ)) (hUnit j)) f₀ M hM hf₀ hf₀B
    have h1 := oneParamReserveInnerCoeff_motion_dot h₀ τ ρ ψ χ flip n f z t 1
    have h0 := oneParamReserveInnerCoeff_motion_dot h₀ τ ρ ψ χ flip n f z t 0
    rw [one_mul] at h1
    rw [zero_mul] at h0
    rw [h1,h0]
    exact h.trans_eq (by dsimp [L]; ring)
  have hWord := oneParamPositiveWord_from_reserve_difference_dot U h₀ hCont
    τ ρ ψ χ flip n hA hψ hχ hL hSmooth
  rw [hn] at hWord
  calc
    _≤L*(6*A)*A^3*V := hWord
    _=(Ctv*B*(6*A)*A^3*V)*«λ» := by dsimp [L]; ring
    _≤Cword*«λ» := mul_le_mul_of_nonneg_right (le_max_right _ _) «hλ».le

end Actual

#check oneParamReserveMoment_bound_dot
#print axioms oneParamReserveMoment_bound_dot
#check oneParamPositiveWord_from_reserve_difference_dot
#print axioms oneParamPositiveWord_from_reserve_difference_dot
#check oneParamActualLine_small_ratio_positiveWord_dot
#print axioms oneParamActualLine_small_ratio_positiveWord_dot

end Wigner.Supplement51.Parametric
