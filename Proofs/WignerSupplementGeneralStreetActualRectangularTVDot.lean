module
public import WignerSupplementGeneralStreetReserveMotionDot
public import WignerSupplementGeneralRectangularMovingTranslationDot

@[expose] public section

/-! The actual inner signed word's geometric test difference
from the rectangular moving-translation estimate. The literal
product amplitude bounds are derived from the original profiles.
A true chart/ambient realization of the two endpoints on their
actual compact image is sufficient to extend the bounded group
test; no uniformly conditioned ambient inverse or derivative
bound on the test is used.

The still-needed geometric premises are the true common-word
column reconstruction, its uniform Gram/numerator derivative
bounds, the actual normalized fine speed and the actual Gram
sublevel bound. These are stated on the literal independent
inner word, not on an abstract scalar estimate. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory MeasureTheory.Measure Set Metric Complex Matrix
open scoped ENNReal ContDiff BigOperators Matrix
attribute [local instance] realPlaneHaar

set_option synthInstance.maxSize 8192 in
local instance generalStreetInnerHaarDot (N : ℕ) :
    IsAddHaarMeasure (volume : Measure (GeneralStreetInnerParamDot N)) := by
  unfold GeneralStreetInnerParamDot GeneralStreetBlockParamDot GeneralStreetAtomParamDot
  infer_instance

variable {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The actual common support cube includes every independent
inner factor, including N=0, and has no dyadic-scale dependence. -/
abbrev generalStreetInnerCubeDot (N : ℕ) : Set (GeneralStreetInnerParamDot N) :=
  closedBall 0 3

/-- Actual compact endpoint image in the chosen finite-dimensional
chart or ambient coordinate space, not a proxy for a group rank. -/
def generalStreetEndpointImageDot {N : ℕ} (Q : ℝ→GeneralStreetInnerParamDot N→Z) : Set Z :=
  Q 0 '' generalStreetInnerCubeDot N ∪ Q 1 '' generalStreetInnerCubeDot N

omit [FiniteDimensional ℝ Z] in
theorem generalStreetEndpointImage_compact_dot {N : ℕ}
    (Q : ℝ→GeneralStreetInnerParamDot N→Z)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q)) :
    IsCompact (generalStreetEndpointImageDot Q) := by
  have hc (s : ℝ) : Continuous (Q s) :=
    (hQ.comp (contDiff_const.prodMk contDiff_id)).continuous
  exact ((isCompact_closedBall _ _).image (hc 0)).union ((isCompact_closedBall _ _).image (hc 1))

omit [Group G] [IsTopologicalGroup G] [FiniteDimensional ℝ Z] in
/-- A genuine continuous decoder on the two compact endpoint
images transports the actual bounded group test exactly there.
The decoder can be arbitrarily ill-conditioned as a function of
the frame: only continuity at this fixed instance is needed. -/
theorem generalStreetEndpointTest_extension_dot {N : ℕ}
    (Q : ℝ→GeneralStreetInnerParamDot N→Z) (hQ : ContDiff ℝ 1 (Function.uncurry Q))
    (decode : Z→GeneralStreetSpaceDot G)
    (hDec : ContinuousOn decode (generalStreetEndpointImageDot Q))
    {f : GeneralStreetSpaceDot G→ℂ} (hf : Continuous f) {M : ℝ}
    (hM : 0≤M) (hfB : ∀ x,‖f x‖≤M) :
    ∃ F : Z→ℂ,Continuous F ∧ (∀ x,‖F x‖≤2*M) ∧
      ∀ x∈generalStreetEndpointImageDot Q,F x=f (decode x) := by
  let K := generalStreetEndpointImageDot Q
  have hK := generalStreetEndpointImage_compact_dot Q hQ
  let fK : C(K,ℂ) := ⟨fun x=>f (decode x),
    continuousOn_iff_continuous_domRestrict.mp (hf.comp_continuousOn hDec)⟩
  obtain ⟨F,hF,hFB,hEq⟩ := generalStreet_bounded_closed_test_extension_dot
    hK.isClosed fK hM (fun x=>hfB _)
  refine ⟨F,hF,hFB,?_⟩
  intro x hx
  exact hEq ⟨x,hx⟩

/-- Specialization of the genuine rectangular moving-word TV
receiver to the exact reserve difference. For this fixed physical
parameter/frame, Q and decode must realize the true two word
endpoints. The test extension contributes the explicit factor two
to its bound. All other factors are the actual amplitude budget,
Gram and normalized left-log speed from the geometric lane. -/
theorem generalStreetReserveDifference_rectangularTV_dot
    (g : ℝ×ℝ→G) (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) (i j : MaskIndex) (flip : Bool)
    (N : ℕ) (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ)
    {A : ℝ} (hA : 1≤A)
    (hψi : ScalarCancellationProfileDot 3 A (ψ i)) (hχi : ScalarCancellationProfileDot 3 A (χ i))
    (hψj : ScalarCancellationProfileDot 3 A (ψ j)) (hχj : ScalarCancellationProfileDot 3 A (χ j))
    {n k : ℕ} (Q : ℝ→GeneralStreetInnerParamDot N→Z)
    (V : ℝ→GeneralStreetInnerParamDot N→(Fin n→ℝ)→L[ℝ] Z)
    (W : GeneralStreetInnerParamDot N→Matrix (Fin n) (Fin k) ℝ)
    (u : ℝ→Fin n→ℝ) (v : Fin k→GeneralStreetInnerParamDot N)
    (decode : Z→GeneralStreetSpaceDot G)
    (hDec : ContinuousOn decode (generalStreetEndpointImageDot Q))
    (hDec₀ : ∀ p∈generalStreetInnerCubeDot N, decode (Q 0 p) =
      generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 0)
        (generalStreetInnerWordDot g r i j flip N p))
    (hDec₁ : ∀ p∈generalStreetInnerCubeDot N, decode (Q 1 p) =
      generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 1)
        (generalStreetInnerWordDot g r i j flip N p))
    (D : ℕ) (hD : 0<D) {«λ» K U Cbad M : ℝ}
    («hλ» : 0<«λ») («hλ1» : «λ»≤1) (hK : 1≤K) (hU : 0≤U) (hCbad : 0≤Cbad) (hM : 0≤M)
    (hQ : ContDiff ℝ 1 (Function.uncurry Q))
    (hW : ∀ a b,ContDiff ℝ 1 (fun p=>W p a b))
    (hv : ∀ b,‖v b‖≤1)
    (hPath : ∀ s∈Icc (0:ℝ) 1, ∀ p∈tsupport (generalStreetInnerWeightDot r ψ χ i j flip N),
      HasDerivAt (fun y=>Q y p) (V s p (u s)) s)
    (hColumns : ∀ s∈Icc (0:ℝ) 1, ∀ p∈tsupport (generalStreetInnerWeightDot r ψ χ i j flip N), ∀ b,
      fderiv ℝ (Q s) p (v b)=V s p (W p *ᵥ Pi.single b 1))
    (hD1 : ∀ p∈generalStreetInnerCubeDot N, ∀ b,
      |fderiv ℝ (generalRectangularDetDot W) p (v b)|≤K)
    (hN0 : ∀ s∈Icc (0:ℝ) 1, ∀ p∈generalStreetInnerCubeDot N, ∀ b,
      |generalRectangularAdjActionDot (W p) (u s) b|≤K*‖u s‖)
    (hN1 : ∀ s∈Icc (0:ℝ) 1, ∀ p∈generalStreetInnerCubeDot N, ∀ b,
      |fderiv ℝ (fun p=>generalRectangularAdjActionDot (W p) (u s) b) p (v b)|≤K*‖u s‖)
    (hSpeed : ∀ s∈Icc (0:ℝ) 1,‖u s‖≤U*«λ»^(8*D+1))
    (hBad : (volume (generalStreetInnerCubeDot N ∩
      {p | |generalRectangularDetDot W p|≤«λ»^(2*D)})).toReal≤Cbad*«λ»)
    (f : GeneralStreetSpaceDot G→ℂ) (hf : Continuous f) (hfB : ∀ a,‖f a‖≤M) :
    let B := generalStreetInnerAmplitudeBudgetDot A N
    let V₀ := (volume (generalStreetInnerCubeDot N)).toReal
    ‖generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z t -
      generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z 0‖ ≤
      (3*(k:ℝ)*B*K^2*U*V₀+2*B*(Cbad+V₀))*(6*M)*«λ» := by
  dsimp only
  let S := generalStreetInnerCubeDot N
  let a := generalStreetInnerWeightDot r ψ χ i j flip N
  let B := generalStreetInnerAmplitudeBudgetDot A N
  have hB : 1≤B := generalStreetInnerAmplitudeBudget_ge_one_dot hA N
  have ha : ContDiff ℝ 1 a :=
    (generalStreetInnerWeight_contDiff_dot (r:=r) hψi hχi hψj hχj flip N).of_le (by simp)
  have hsa : tsupport a⊆S :=
    generalStreetInnerWeight_support_dot (r:=r) hψi hχi hψj hχj flip N (by norm_num)
  have hA0 : 0≤A := by linarith
  have hb0 : ∀ p∈S,‖a p‖≤B := by
    intro p _
    apply (generalStreetInnerWeight_pointwise_bound_dot (r:=r) hψi hχi hψj hχj flip N hA p).trans
    dsimp [B,generalStreetInnerAmplitudeBudgetDot]
    have h : 0≤((8*N:ℕ):ℝ)*A^(8*N+1) := by positivity
    linarith
  have hb1 : ∀ p∈S, ∀ b,‖fderiv ℝ a p (v b)‖≤B := by
    intro p _ b
    apply (generalStreetInnerWeight_directional_bound_dot (r:=r)
      hψi hχi hψj hχj flip N hA p (v b) (hv b)).trans
    dsimp [B,generalStreetInnerAmplitudeBudgetDot]
    have h : 0≤A^(8*N) := by positivity
    linarith
  let f₀ := generalStreetActualShiftedTestDot g r i j flip axis z f
  have hf₀ : Continuous f₀ := generalStreetReserveShiftedTest_continuous_dot _ _ hf
  have hf₀B : ∀ x,‖f₀ x‖≤M := generalStreetReserveShiftedTest_bound_dot _ _ hfB
  obtain ⟨F,hF,hFB,hEq⟩ := generalStreetEndpointTest_extension_dot Q hQ decode hDec hf₀ hM hf₀B
  have h0 (p : GeneralStreetInnerParamDot N) (hp : p∈S) :
      F (Q 0 p)=f₀ (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 0)
        (generalStreetInnerWordDot g r i j flip N p)) := by
    rw [hEq _ (Or.inl ⟨p,hp,rfl⟩),hDec₀ p hp]
  have h1 (p : GeneralStreetInnerParamDot N) (hp : p∈S) :
      F (Q 1 p)=f₀ (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 1)
        (generalStreetInnerWordDot g r i j flip N p)) := by
    rw [hEq _ (Or.inr ⟨p,hp,rfl⟩),hDec₁ p hp]
  have hI₀ : (∫ p,a p*F (Q 0 p)) =
      ∫ p,a p*f₀ (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 0)
        (generalStreetInnerWordDot g r i j flip N p)) := by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p∈S
    · rw [h0 p hp]
    · have h0a : a p=0 := image_eq_zero_of_notMem_tsupport (fun he=>hp (hsa he))
      simp [h0a]
  have hI₁ : (∫ p,a p*F (Q 1 p)) =
      ∫ p,a p*f₀ (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t 1)
        (generalStreetInnerWordDot g r i j flip N p)) := by
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p∈S
    · rw [h1 p hp]
    · have h0a : a p=0 := image_eq_zero_of_notMem_tsupport (fun he=>hp (hsa he))
      simp [h0a]
  have hmove0 := generalStreetReserveInnerCoeff_motion_dot g r ψ χ i j flip N axis z t f 0
  have hmove1 := generalStreetReserveInnerCoeff_motion_dot g r ψ χ i j flip N axis z t f 1
  rw [zero_mul] at hmove0
  rw [one_mul] at hmove1
  rw [hmove1,hmove0,←hI₁,←hI₀]
  have hTV := generalRectangularMovingTV_uniform_continuous_dot Q V W u v a F S
    (isCompact_closedBall _ _) D hD «hλ» «hλ1» hB hK hU (by positivity : 0≤2*M) hCbad
    hQ hW ha hsa hF hFB hPath hColumns hb0 hb1 hD1 hN0 hN1 hSpeed hBad
  exact hTV.trans_eq (by dsimp [B,S]; ring)

#print axioms generalStreetEndpointImage_compact_dot
#print axioms generalStreetEndpointTest_extension_dot
#print axioms generalStreetReserveDifference_rectangularTV_dot

end Wigner.SupplementPV
