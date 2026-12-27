module

public import WignerSupplementOneParameterActualIntrinsicUniformSampleRankDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff BigOperators Ring

/-- A thin two-axis receiver for actual normalized smooth fields.
The genuine recurrence and original selected word identities are
explicit inputs, and are discharged separately by the intrinsic
generated-frame construction. Actual ordinary derivative bounds on
one common collar give the finite coefficient and finite Taylor
remainder bounds through the already proved real Taylor theorem.
The already proved generic all-small sample theorem then gives a
positive lower Gram bound for every sufficiently small common mesh.
There is no compact-limit group, ambient full rank or supplied
sampled rank hypothesis. The word degree N is fixed before the
positive mesh cutoff, so physical word lengths and analytic
collars can be selected before the eventual sampled mesh. -/
theorem twoAxisActualUniformJetSampledRank_forAllSmallSteps_dot
    {d N : ℕ} {P Q : Type*} [Fintype Q]
    (a : P→Bool→ℝ→(Fin d→ℝ)→L[ℝ](Fin d→ℝ))
    (v : P→Bool→ℝ→Fin d→ℝ)
    (B : P→(Fin d→ℝ)→ₗ[ℝ](Fin d→ℝ)→ₗ[ℝ](Fin d→ℝ))
    (ad : P→(Fin d→ℝ)→L[ℝ]((Fin d→ℝ)→L[ℝ](Fin d→ℝ)))
    (hApply : ∀ p x y,ad p x y=B p x y)
    (hComm : ∀ p x y,ad p (B p x y)=ad p x*ad p y-ad p y*ad p x)
    (hRad : ∀ p (axis : Bool),FormalRadialAdjointDot (B p)
      (ordinaryTaylorCoeffDot (v p axis))
      (fun k=>(ordinaryTaylorCoeffDot (a p axis) k).toLinearMap))
    (w : Q→PureBigradedBracketWordDot)
    (hDegree : ∀ q,(pureWordDegreeDot (w q)).1+(pureWordDegreeDot (w q)).2≤N)
    (hSelected : ∀ p (j : Fin d),∃ q : Q,
      pureWordEvalDot (B p) (ordinaryTaylorCoeffDot (v p true))
        (ordinaryTaylorCoeffDot (v p false)) (w q)=(Pi.single j (1:ℝ) : Fin d→ℝ))
    (ε : ℝ) (hε : 0<ε)
    (hAs : ∀ (p : P×Bool) t,t∈Ioo (-ε) ε→ContDiffAt ℝ ∞ (a p.1 p.2) t)
    (hVs : ∀ (p : P×Bool) t,t∈Ioo (-ε) ε→ContDiffAt ℝ ∞ (v p.1 p.2) t)
    (hAb : paperUniformDerivativeBoundDot (fun p : P×Bool=>a p.1 p.2) (Ioo (-ε) ε))
    (hVb : paperUniformDerivativeBoundDot (fun p : P×Bool=>v p.1 p.2) (Ioo (-ε) ε)) :
    ∃ h₀ : ℝ,0<h₀ ∧ h₀≤1 ∧ h₀*((N+1:ℕ):ℝ)≤ε/2 ∧
      ∀ h : ℝ,0<h→h≤h₀→∃ c : ℝ,0<c ∧
        ∀ p : P,c≤sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N) (a p) (v p) h) := by
  let I := Ioo (-ε) ε
  let r := ε/2
  let A (p : P) (axis : Bool) := ordinaryTaylorCoeffDot (a p axis)
  let L (p : P) (axis : Bool) := ordinaryTaylorCoeffDot (v p axis)
  let aP := fun p : P×Bool=>a p.1 p.2
  let vP := fun p : P×Bool=>v p.1 p.2
  have hr : 0<r := div_pos hε zero_lt_two
  have hI₀ : (0:ℝ)∈I := ⟨neg_lt_zero.mpr hε,hε⟩
  have hI (t : ℝ) (ht : |t|≤r) : t∈I :=
    abs_lt.mp (ht.trans_lt (by dsimp [r]; linarith))
  obtain ⟨RA,hRA,hCA⟩ := oneParamUniformFiniteOrdinaryCoeff_bound_dot aP I hI₀ hAb N
  obtain ⟨RL,hRL,hCL⟩ := oneParamUniformFiniteOrdinaryCoeff_bound_dot vP I hI₀ hVb N
  obtain ⟨MA,hMA,hBA⟩ := hAb 0
  obtain ⟨ML,hML,hBL⟩ := hVb 0
  obtain ⟨CA,hCA₀,hRemA⟩ := paperUniformFiniteTaylorRemainder_dot aP I r hr hI hAs hAb N
  obtain ⟨CL,_,hRemL⟩ := paperUniformFiniteTaylorRemainder_dot vP I r hr hI hVs hVb N
  let e : ℝ := 1/(2*((d:ℝ)+1))
  have he : 0<e := by dsimp [e]; positivity
  have hSmall : (d:ℝ)*e<1 := by
    dsimp [e]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : 0<2*((d:ℝ)+1))).mpr (by nlinarith)
  have hCoeff : ∀ p∈(Set.univ : Set P),
      ‖actualAxisCoefficientArrayDot (N:=N) (A p) (L p)‖≤max RA RL := by
    intro p _
    rw [Prod.norm_def,max_le_iff]
    constructor
    · exact (pi_norm_le_iff_of_nonneg (hRA.trans (le_max_left _ _))).mpr
        (fun k=>(hCA (p,k.1) k.2).trans (le_max_left _ _))
    · exact (pi_norm_le_iff_of_nonneg (hRL.trans (le_max_right _ _))).mpr
        (fun k=>(hCL (p,k.1) k.2).trans (le_max_right _ _))
  have hField : ∀ p∈(Set.univ : Set P),∀ axis : Bool,∀ t : ℝ,|t|≤r→
      ‖a p axis t‖≤max MA ML ∧ ‖v p axis t‖≤max MA ML := by
    intro p _ axis t ht
    have hA : ‖a p axis t‖≤MA := by simpa only [aP,iteratedDeriv_zero] using hBA (p,axis) t (hI t ht)
    have hL : ‖v p axis t‖≤ML := by simpa only [vP,iteratedDeriv_zero] using hBL (p,axis) t (hI t ht)
    exact ⟨hA.trans (le_max_left _ _),hL.trans (le_max_right _ _)⟩
  have hAR : ∀ p∈(Set.univ : Set P),∀ axis : Bool,∀ t : ℝ,|t|≤r→
      ‖a p axis t-finiteTaylorPolynomialDot (fun k : Fin (N+1)=>A p axis k.val) t‖≤max CA CL*|t|^(N+1) := by
    intro p _ axis t ht
    exact (hRemA (p,axis) t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hLR : ∀ p∈(Set.univ : Set P),∀ axis : Bool,∀ t : ℝ,|t|≤r→
      ‖v p axis t-finiteTaylorPolynomialDot (fun k : Fin (N+1)=>L p axis k.val) t‖≤max CA CL*|t|^(N+1) := by
    intro p _ axis t ht
    exact (hRemL (p,axis) t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨h₀,hh₀,hh₁,hhR,hGood⟩ :=
    actual_pure_axis_sampled_orbit_for_all_small_steps_dot (Set.univ : Set P) a v A L B ad
      (fun p _=>hApply p) (fun p _=>hComm p) (fun p _=>hRad p) w hDegree
      (fun p _=>hSelected p) hr (hCA₀.trans (le_max_left _ _))
      (hMA.trans (le_max_left _ _)) he hSmall hCoeff hField hAR hLR
  refine ⟨h₀,hh₀,hh₁,hhR,?_⟩
  intro h hh hle
  obtain ⟨c,hc,hRank⟩ := hGood h hh hle
  exact ⟨c,hc,fun p=>hRank p (Set.mem_univ p)⟩

#print axioms twoAxisActualUniformJetSampledRank_forAllSmallSteps_dot

end Wigner.Supplement51.Parametric
