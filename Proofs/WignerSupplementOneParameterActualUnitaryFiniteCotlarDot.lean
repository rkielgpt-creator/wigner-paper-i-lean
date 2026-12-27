module
public import WignerSupplementOneParameterActualUniformSmallPositiveWordDot
public import WignerSupplementGeneralStreetReservedDifferenceInputDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set MeasureTheory Flandrin.Graph Wigner.SupplementPV WignerPaperISteinStreet
open scoped BigOperators ENNReal InnerProductSpace

section Scale
/-- The one-axis index is embedded in the first coordinate of the
existing general finite Cotlar receiver. If its selected fine
axis is the second coordinate, both indices must coincide. -/
theorem oneParamFineAxis_oneAxis_dot (i j : ℕ) (axis : Bool)
    (h : generalAOFineAxisDot axis (i,0) (j,0)) :
    j ≤ i ∧ Nat.dist (generalAOAxisCoordDot axis (i,0))
      (generalAOAxisCoordDot axis (j,0))=Nat.dist i j := by
  have hd : maskMaxDistDot (i,0) (j,0)=Nat.dist i j := by simp [maskMaxDistDot]
  refine ⟨?_,h.2.trans hd⟩
  cases axis
  · exact h.1
  · have h0 : Nat.dist i j=0 := by
      simpa [generalAOAxisCoordDot,maskMaxDistDot] using h.2.symm
    exact (Nat.eq_of_dist_eq_zero h0).ge

/-- True physical normalized coarse clock and fine/coarse ratio.
Both clocks lie in their actual allowed ranges and reconstruct
the two original literal dyadic scales exactly. -/
theorem oneParamPhysicalDyadicClock_dot {r τ : ℝ} (hr : 0<r) (hτ : 0<τ) (hrr : r≤τ)
    (i j : ℕ) (hij : j ≤ i) :
    let δ := scale r j/τ
    let ρ := scale r i/scale r j
    δ∈Icc (0:ℝ) 1 ∧ ρ∈Icc (0:ℝ) 1 ∧
      δ*τ=scale r j ∧ δ*(τ*ρ)=scale r i ∧
      ρ=(1/2:ℝ)^(Nat.dist i j) := by
  let δ := scale r j/τ
  let ρ := scale r i/scale r j
  have hi := scale_pos hr i
  have hj := scale_pos hr j
  have hle : scale r i≤scale r j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hr.le
  have hjr : scale r j≤r := by
    unfold scale
    have hp : (1/2:ℝ)^j≤1 := by
      simpa only [pow_zero] using
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
          (Nat.zero_le j))
    exact (mul_le_mul_of_nonneg_left hp hr.le).trans_eq (mul_one r)
  have hδ : δ∈Icc (0:ℝ) 1 := ⟨div_nonneg hj.le hτ.le,(div_le_one hτ).mpr (hjr.trans hrr)⟩
  have hρ : ρ∈Icc (0:ℝ) 1 := ⟨div_nonneg hi.le hj.le,(div_le_one hj).mpr hle⟩
  have hδeq : δ*τ=scale r j := div_mul_cancel₀ _ hτ.ne'
  have hFine : δ*(τ*ρ)=scale r i := by
    rw [←mul_assoc,hδeq]
    exact (mul_comm (scale r j) ρ).trans (div_mul_cancel₀ _ hj.ne')
  have hR := generalStreet_scale_fine_ratio_dot hr i j hij
  rw [max_eq_right hle,abs_of_nonneg (div_nonneg hi.le hj.le)] at hR
  exact ⟨hδ,hρ,hδeq,hFine,hR⟩

end Scale

section Actual
variable {G E H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)
  (U : OneParamStrongUnitaryActionDot G H)

/-- Uniform actual finite dyadic atom sum for a compact real
parameter analytic group family and every actual strongly
continuous unitary action. Use the exact generic finite Cotlar
receiver after embedding the single scale index as (i,0).
The physical clocks are the original scales r·2^(-i), without
a dyadic gap or sign error. Arbitrary finite masks and profiles
are allowed; no consecutive-index or nontrivial-Hilbert premise. -/
theorem oneParamActualLine_unitary_finiteAtomSum_dot
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ r₀ : ℝ,0<r₀ ∧ r₀≤1 ∧ ∀ J : ℕ→ℝ,∃ B : ℝ,0≤B ∧
      ∀ (u : ℝ) (hu : u∈K),∀ r : ℝ,0<r → r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) (hψ : ∀ i∈s,PaperDyadicBumpDot J (ψ i)),
      let T := fun i : ↥s=>oneParamUnitaryAtomDot U (g u) (hg.continuous u hu)
        (scale r i.val) (ψ i.val) (generalStreetPaperProfile_three_dot J (hψ i i.property)).integrable
      ‖∑ i,T i‖≤B := by
  classical
  obtain ⟨w,N,_,_,τ,«λ₀»,hτ,hτ1,«hλ₀»,_,hWord⟩ :=
    oneParamActualLine_small_ratio_positiveWord_dot C g U K hK hg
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
  intro u hu r hr hrr s ψ hψ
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
    have h := hSmall u hu δ hδ ρ hρ (!flip) «λ» «hλ» hsmall hRatio'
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

#check oneParamFineAxis_oneAxis_dot
#print axioms oneParamFineAxis_oneAxis_dot
#check oneParamPhysicalDyadicClock_dot
#print axioms oneParamPhysicalDyadicClock_dot
#check oneParamActualLine_unitary_finiteAtomSum_dot
#print axioms oneParamActualLine_unitary_finiteAtomSum_dot

end Wigner.Supplement51.Parametric
