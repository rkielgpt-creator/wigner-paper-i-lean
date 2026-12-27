module
public import WignerSupplementOneParameterActualUniformActionCotlarDot
public import WignerSupplementGenericActualUniformLiteralReserveTVDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set MeasureTheory Filter Complex Flandrin.Graph WignerPaperISteinStreet Wigner.SupplementPV
open Metric
open scoped ENNReal InnerProductSpace BigOperators ComplexConjugate ContDiff

section Actual
variable {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)


/-- Stronger quantifier order of the already constructed actual
positive-word estimate. The geometry, word length, clock and
profile constant are chosen before the strongly continuous
unitary action. The proof body is the earlier exact proof with
the action introduced only after these choices. -/
theorem oneParamGenericActualLine_small_ratio_positiveWord_uniformAction_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ w N : ℕ,0<w ∧ 0<N ∧ ∃ τ «λ₀» : ℝ,0<τ ∧ τ≤1 ∧ 0<«λ₀» ∧ «λ₀»≤1 ∧
      ∀ A : ℝ,1≤A→∃ Cword : ℝ,1≤Cword ∧
      ∀ U : OneParamStrongUnitaryActionDot G H,
      ∀ (u : X) (hu : u∈K),∀ δ∈Icc (0:ℝ) 1,∀ ρ∈Icc (0:ℝ) 1,∀ flip : Bool,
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
    oneParamGenericActualLine_literalReserve_uniformTV_dot C g K hK hg
  let n : ℕ := 2^w-1
  have hp : (0:ℕ)<2^w := by positivity
  have hn : n+1=2^w := by dsimp [n]; omega
  refine ⟨w,N,hw,hN,τ,«λ₀»,hτ,hτ1,«hλ₀»,«hλ₀1»,?_⟩
  intro A hA
  let B := oneParamReserveInnerAmplitudeBudgetDot A n
  let V := (volume (closedBall (0:Fin 3→ℝ) 3)).toReal
  let Cword := max 1 (Ctv*B*(6*A)*A^3*V)
  refine ⟨Cword,le_max_left _ _,?_⟩
  intro U u hu δ hδ ρ hρ flip «λ» «hλ» hsmall hRatio ψ χ hψ hχ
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


/-- Stronger quantifier order of the actual finite dyadic Cotlar
estimate. With Hilbert type fixed, all constants precede the
arbitrary strongly continuous unitary action. This is essential
for a uniform arbitrary character frequency, since the lifted
action depends on that frequency. No extra math or estimate
beyond the earlier positive-word proof is used. -/
theorem oneParamGenericActualLine_unitary_finiteAtomSum_uniformAction_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ r₀ : ℝ,0<r₀ ∧ r₀≤1 ∧ ∀ J : ℕ→ℝ,∃ B : ℝ,0≤B ∧
      ∀ U : OneParamStrongUnitaryActionDot G H,
      ∀ (u : X) (hu : u∈K),∀ r : ℝ,0<r → r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) (hψ : ∀ i∈s,PaperDyadicBumpDot J (ψ i)),
      let T := fun i : ↥s=>oneParamUnitaryAtomDot U (g u) (hg.continuous u hu)
        (scale r i.val) (ψ i.val) (generalStreetPaperProfile_three_dot J (hψ i i.property)).integrable
      ‖∑ i,T i‖≤B := by
  classical
  obtain ⟨w,N,_,_,τ,«λ₀»,hτ,hτ1,«hλ₀»,_,hWord⟩ :=
    oneParamGenericActualLine_small_ratio_positiveWord_uniformAction_dot (H:=H) C g K hK hg
  let L : ℕ := 8*N+1
  have hL : 0<L := by dsimp [L]; omega
  refine ⟨τ,hτ,hτ1,?_⟩
  intro J
  let A := max 1 (paperDyadicBudgetDot J)
  have hA : 1≤A := le_max_left _ _
  have hA0 : 0≤A := zero_le_one.trans hA
  obtain ⟨Cword,hCword,hSmall⟩ := hWord A hA
  let M := 6*A
  have hM : 0≤M := mul_nonneg (by norm_num) hA0
  let B := max Cword ((M^2)^(generalAOPositivePowerDot w)/«λ₀») *
    (4*(generalAOCotlarBinDot (generalAOPositivePowerDot w) L : ℝ))^2
  have hB : 0≤B := mul_nonneg
    ((zero_le_one.trans hCword).trans (le_max_left _ _)) (sq_nonneg _)
  refine ⟨B,hB,?_⟩
  intro U u hu r hr hrr s ψ hψ
  let T := fun i : ↥s=>oneParamUnitaryAtomDot U (g u) (hg.continuous u hu)
    (scale r i.val) (ψ i.val) (generalStreetPaperProfile_three_dot J (hψ i i.property)).integrable
  let ι := fun i : ↥s=>(i.val,(0:ℕ))
  have hι : Function.Injective ι := fun i j he=>Subtype.ext (congrArg Prod.fst he)
  have hProf (i : ↥s) : ScalarCancellationProfileDot 3 A (ψ i.val) :=
    generalStreetCancellationProfile_mono_dot
      (generalStreetPaperProfile_three_dot J (hψ i i.property)) (le_max_right _ _)
  have hAtom (i : ↥s) : ‖T i‖≤M :=
    oneParamUnitaryAtom_norm_dot U (g u) (hg.continuous u hu) hA0 (scale r i.val)
      (ψ i.val) (hProf i)
  have hfine (i j : ↥s) (axis flip : Bool) (hf : generalAOFineAxisDot axis (ι i) (ι j))
      («λ» : ℝ) («hλ» : 0<«λ») (hsmall : «λ»≤«λ₀»)
      (hRatio : (1/2:ℝ)^(Nat.dist (generalAOAxisCoordDot axis (ι i))
        (generalAOAxisCoordDot axis (ι j)))≤«λ»^L) :
      ‖(generalAOSignedPairDot flip (T i) (T j) *
          star (generalAOSignedPairDot flip (T i) (T j)))^(2^w)‖≤Cword*«λ» := by
    obtain ⟨hij,hDist⟩ := oneParamFineAxis_oneAxis_dot i.val j.val axis hf
    let δ := scale r j.val/τ
    let ρ := scale r i.val/scale r j.val
    obtain ⟨hδ,hρ,hCoarse,hFine,hRatioEq⟩ :=
      oneParamPhysicalDyadicClock_dot hr hτ hrr i.val j.val hij
    have hRatio' : ρ≤«λ»^(8*N+1) := by dsimp only [ρ]; rw [hRatioEq,←hDist]; exact hRatio
    let h₀ := fun q : ℝ=>g u (δ*q)
    have hCont : Continuous h₀ := (hg.continuous u hu).comp (continuous_const.mul continuous_id)
    have hTi : oneParamUnitaryAtomDot U h₀ hCont (τ*ρ) (ψ i.val) (hProf i).integrable=T i := by
      apply oneParamUnitaryAtom_clock_congr_dot U h₀ hCont (g u) (hg.continuous u hu)
      intro t
      change g u (δ*((τ*ρ)*t))=g u (scale r i.val*t)
      rw [←mul_assoc,hFine]
    have hTj : oneParamUnitaryAtomDot U h₀ hCont τ (ψ j.val) (hProf j).integrable=T j := by
      apply oneParamUnitaryAtom_clock_congr_dot U h₀ hCont (g u) (hg.continuous u hu)
      intro t
      change g u (δ*(τ*t))=g u (scale r j.val*t)
      rw [←mul_assoc,hCoarse]
    have h := hSmall U u hu δ hδ ρ hρ (!flip) «λ» «hλ» hsmall hRatio'
      (ψ i.val) (ψ j.val) (hProf i) (hProf j)
    rw [←hTi,←hTj]
    simpa only [Bool.not_not] using! h
  change ‖∑ i, T i‖ ≤ B
  rcases subsingleton_or_nontrivial H with hsub | hnon
  · let : Subsingleton H := hsub
    rw [show (∑ i,T i)=0 from Subsingleton.elim _ _,norm_zero]
    exact hB
  · let : Nontrivial H := hnon
    exact generalAOMask_from_small_ratio_word_dot ι hι T w L hL Cword M «λ₀» hCword
      hM hAtom «hλ₀» hfine


end Actual

#check oneParamGenericActualLine_small_ratio_positiveWord_uniformAction_dot
#print axioms oneParamGenericActualLine_small_ratio_positiveWord_uniformAction_dot
#check oneParamGenericActualLine_unitary_finiteAtomSum_uniformAction_dot
#print axioms oneParamGenericActualLine_unitary_finiteAtomSum_uniformAction_dot

end Wigner.Supplement51.Parametric
