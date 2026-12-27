module
public import WignerSupplementOneParameterActualCompactAdjointODEFrameDot
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Wigner.SupplementPV
open scoped Topology Ring

/-- The short interval for actual normalized inverses. The two
terms ensure respectively that it is strictly within the known
solution interval, and that the true mean-value displacement from
identity is at most one half. -/
def oneParamAdInverseTimeDot (ε L : ℝ) : ℝ := min (ε/2) (1/(4*(1+L)))

theorem oneParamAdInverseTime_pos_lt_dot {ε L : ℝ} (hε : 0<ε) (hL : 0≤L) :
    0<oneParamAdInverseTimeDot ε L ∧ oneParamAdInverseTimeDot ε L<ε :=
  ⟨lt_min (div_pos hε zero_lt_two) (div_pos zero_lt_one (by positivity)),
    (min_le_left _ _).trans_lt (by linarith)⟩

section Operator
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The true operator norm displacement gives an actual unit of
endomorphisms (including the zero-dimensional space). The inverse
norm estimate follows directly by applying the near-identity
lower bound to the inverse image, not from a frame inverse or
from a lower bound on the ambient determinant. -/
theorem oneParamNearIdentityOperator_inverse_dot (A : F→L[ℝ]F)
    (hA : ‖A-ContinuousLinearMap.id ℝ F‖≤(1:ℝ)/2) :
    IsUnit A ∧
      (Ring.inverse A).comp A=ContinuousLinearMap.id ℝ F ∧
      A.comp (Ring.inverse A)=ContinuousLinearMap.id ℝ F ∧
      ‖Ring.inverse A‖≤2 := by
  let Op := F→L[ℝ]F
  have hA' : ‖A-(1:Op)‖≤(1:ℝ)/2 := hA
  have hOneSub : ‖(1:Op)-A‖<1 := by
    rw [norm_sub_rev]
    exact hA'.trans_lt (by norm_num)
  let u := Units.oneSub (1-A) hOneSub
  have hu : (u:Op)=A := by simp only [u,Units.val_oneSub,sub_sub_self]
  have hUnit : IsUnit A := ⟨u,hu⟩
  have hLeft : (Ring.inverse A).comp A=ContinuousLinearMap.id ℝ F :=
    Ring.inverse_mul_cancel A hUnit
  have hRight : A.comp (Ring.inverse A)=ContinuousLinearMap.id ℝ F :=
    Ring.mul_inverse_cancel A hUnit
  refine ⟨hUnit,hLeft,hRight,?_⟩
  have hLower (v : F) : ‖v‖≤2*‖A v‖ := by
    have hEq : A v-(A-ContinuousLinearMap.id ℝ F) v=v := by simp
    have h := calc
      ‖v‖=‖A v-(A-ContinuousLinearMap.id ℝ F) v‖ := by rw [hEq]
      _≤‖A v‖+‖(A-ContinuousLinearMap.id ℝ F) v‖ := norm_sub_le _ _
      _≤‖A v‖+‖A-ContinuousLinearMap.id ℝ F‖*‖v‖ :=
        add_le_add le_rfl ((A-ContinuousLinearMap.id ℝ F).le_opNorm v)
      _≤‖A v‖+(1:ℝ)/2*‖v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have h : A (Ring.inverse A v)=v := DFunLike.congr_fun hRight v
  simpa only [h] using hLower (Ring.inverse A v)

omit [CompleteSpace F] in
/-- On an actual interval of the true normalized right-operator
ODE, the uniform ‖R−I‖ cap and the coefficient cap imply an
actual derivative norm bound and a common smaller interval on
which the normalized operator is a genuine uniformly bounded
unit. This uses the true ordinary mean-value theorem. -/
theorem oneParamActualOperatorODE_near_identity_dot
    (R D : ℝ→F→L[ℝ]F) (ε L : ℝ) (hε : 0<ε) (hL : 0≤L)
    (h₀ : R 0=ContinuousLinearMap.id ℝ F)
    (hR : ∀ t∈Ioo (-ε) ε,‖R t-ContinuousLinearMap.id ℝ F‖≤1 ∧
      HasDerivAt R ((R t).comp (D t)) t)
    (hD : ∀ t∈Ioo (-ε) ε,‖D t‖≤L) :
    ∀ t∈Ioo (-oneParamAdInverseTimeDot ε L) (oneParamAdInverseTimeDot ε L),
      ‖R t-ContinuousLinearMap.id ℝ F‖≤(1:ℝ)/2 := by
  let σ := oneParamAdInverseTimeDot ε L
  have hσ : 0<σ ∧ σ<ε := oneParamAdInverseTime_pos_lt_dot hε hL
  have hsub : Ioo (-σ) σ⊆Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hσ.2.le) hσ.2.le
  have hNorm (t : ℝ) (ht : t∈Ioo (-ε) ε) : ‖R t‖≤2 := by
    calc
      _=‖(R t-ContinuousLinearMap.id ℝ F)+ContinuousLinearMap.id ℝ F‖ := by rw [sub_add_cancel]
      _≤‖R t-ContinuousLinearMap.id ℝ F‖+‖ContinuousLinearMap.id ℝ F‖ := norm_add_le _ _
      _≤2 := by linarith [(hR t ht).1,(ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=F))]
  have hDeriv (t : ℝ) (ht : t∈Ioo (-ε) ε) : ‖deriv R t‖≤2*L := by
    rw [(hR t ht).2.deriv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hNorm t ht) (hD t ht) (norm_nonneg _) (by norm_num))
  intro t ht
  have hzero : (0:ℝ)∈Ioo (-ε) ε := ⟨by linarith,hε⟩
  have hMv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx=>(hR x hx).2.differentiableAt) hDeriv (convex_Ioo (-ε) ε) hzero (hsub ht)
  rw [h₀,sub_zero,Real.norm_eq_abs] at hMv
  calc
    _≤(2*L)*|t| := hMv
    _≤(2*L)*σ := mul_le_mul_of_nonneg_left (abs_lt.mpr ht).le (by positivity)
    _≤(2*L)*(1/(4*(1+L))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _≤(1:ℝ)/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<4*(1+L))).mpr
      nlinarith

/-- The inverse is the *actual* Ring.inverse of a true operator
solution, not a separate assumed operator. On the new interval it
has a genuine derivative U′=−D∘U, both inverse identities, and
norm at most two. -/
theorem oneParamActualOperatorODE_inverse_dot
    (R D : ℝ→F→L[ℝ]F) (ε L : ℝ) (hε : 0<ε) (hL : 0≤L)
    (h₀ : R 0=ContinuousLinearMap.id ℝ F)
    (hR : ∀ t∈Ioo (-ε) ε,‖R t-ContinuousLinearMap.id ℝ F‖≤1 ∧
      HasDerivAt R ((R t).comp (D t)) t)
    (hD : ∀ t∈Ioo (-ε) ε,‖D t‖≤L) :
    let U := fun t=>Ring.inverse (R t)
    U 0=ContinuousLinearMap.id ℝ F ∧
    ∀ t∈Ioo (-oneParamAdInverseTimeDot ε L) (oneParamAdInverseTimeDot ε L),
      (U t).comp (R t)=ContinuousLinearMap.id ℝ F ∧
      (R t).comp (U t)=ContinuousLinearMap.id ℝ F ∧
      ‖U t‖≤2 ∧ ‖R t‖≤2 ∧
      HasDerivAt U (-((D t).comp (U t))) t := by
  let Op := F→L[ℝ]F
  let U := fun t=>Ring.inverse (R t)
  let σ := oneParamAdInverseTimeDot ε L
  have hσ := oneParamAdInverseTime_pos_lt_dot hε hL
  have hsub : Ioo (-σ) σ⊆Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hσ.2.le) hσ.2.le
  have hNear := oneParamActualOperatorODE_near_identity_dot R D ε L hε hL h₀ hR hD
  refine ⟨?_,?_⟩
  · change Ring.inverse (R 0)=ContinuousLinearMap.id ℝ F
    rw [h₀]
    change Ring.inverse (1:Op)=1
    exact Ring.inverse_one Op
  · intro t ht
    obtain ⟨hUnit,hLeft,hRight,hInvNorm⟩ := oneParamNearIdentityOperator_inverse_dot (R t) (hNear t ht)
    have hNorm : ‖R t‖≤2 := by
      calc
        _=‖(R t-ContinuousLinearMap.id ℝ F)+ContinuousLinearMap.id ℝ F‖ := by rw [sub_add_cancel]
        _≤‖R t-ContinuousLinearMap.id ℝ F‖+‖ContinuousLinearMap.id ℝ F‖ := norm_add_le _ _
        _≤2 := by linarith [(hR t (hsub ht)).1,(ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=F))]
    refine ⟨hLeft,hRight,hInvNorm,hNorm,?_⟩
    obtain ⟨u,hu⟩ := hUnit
    have hInv : HasFDerivAt (Ring.inverse : Op→Op)
        (-ContinuousLinearMap.mulLeftRight ℝ Op (↑u⁻¹:Op) (↑u⁻¹:Op)) (R t) := by
      rw [←hu]
      exact hasFDerivAt_ringInverse (𝕜:=ℝ) u
    have hDeriv : HasDerivAt R (R t*D t) t := (hR t (hsub ht)).2
    have hd := hInv.comp_hasDerivAt t hDeriv
    have he : (-ContinuousLinearMap.mulLeftRight ℝ Op (↑u⁻¹:Op) (↑u⁻¹:Op)) (R t*D t) =
        -(D t*U t) := by
      change -((↑u⁻¹:Op)*(R t*D t)*(↑u⁻¹:Op))=-(D t*Ring.inverse (R t))
      have huInv : (↑u⁻¹:Op)=Ring.inverse (R t) := by
        rw [←hu,Ring.inverse_unit]
      have hL' : Ring.inverse (R t)*R t=1 := hLeft
      rw [huInv,←mul_assoc (Ring.inverse (R t)) (R t) (D t),hL',one_mul]
    have hd' : HasDerivAt U
        ((-ContinuousLinearMap.mulLeftRight ℝ Op (↑u⁻¹:Op) (↑u⁻¹:Op)) (R t*D t)) t := hd
    rw [he] at hd'
    exact hd'

end Operator

section ActualGroup
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The exact ordered adjoint group law survives the *fixed*
ambient coordinate equivalence. -/
theorem oneParamActualCoordinateAd_mul_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) {a b : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hb : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C b) 0) :
    oneParamActualCoordinateAdDot C e (a*b)=
      (oneParamActualCoordinateAdDot C e a).comp (oneParamActualCoordinateAdDot C e b) := by
  apply ContinuousLinearMap.ext
  intro v
  change e (oneParamActualGroupAdDot C (a*b) (e.symm v)) =
    e (oneParamActualGroupAdDot C a (e.symm (e (oneParamActualGroupAdDot C b (e.symm v)))))
  rw [oneParamActualGroupAd_mul_dot C ha hb,e.symm_apply_apply,ContinuousLinearMap.comp_apply]

theorem oneParamActualCoordinateAd_inv_left_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) {a : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0) :
    (oneParamActualCoordinateAdDot C e a⁻¹).comp (oneParamActualCoordinateAdDot C e a) =
      ContinuousLinearMap.id ℝ (Fin m→ℝ) := by
  rw [←oneParamActualCoordinateAd_mul_dot C e hi ha,inv_mul_cancel,oneParamActualCoordinateAd_one_dot]

/-- The actual inverse group element reconstructs through the true
normalized operator inverse on the very same generated frame. This
uses only the actual group adjoint law and previously proved forward
reconstruction. No inverse on the ambient generated frame is supplied. -/
theorem oneParamActualCoordinateAd_inverse_reconstruct_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) {a : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F→L[ℝ](Fin m→ℝ)) (R U : F→L[ℝ]F)
    (hForward : (oneParamActualCoordinateAdDot C e a).comp S=S.comp R)
    (hRight : R.comp U=ContinuousLinearMap.id ℝ F) :
    (oneParamActualCoordinateAdDot C e a⁻¹).comp S=S.comp U := by
  apply ContinuousLinearMap.ext
  intro v
  have hf : oneParamActualCoordinateAdDot C e a (S (U v))=S (R (U v)) :=
    DFunLike.congr_fun hForward (U v)
  have hr : R (U v)=v := DFunLike.congr_fun hRight v
  have hLeft := oneParamActualCoordinateAd_inv_left_dot C e ha hi
  have hl : oneParamActualCoordinateAdDot C e a⁻¹
      (oneParamActualCoordinateAdDot C e a (S (U v)))=S (U v) :=
    DFunLike.congr_fun hLeft (S (U v))
  rw [hf,hr] at hl
  exact hl

end ActualGroup


section CompactUpgrade
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ→ℝ→G)

/-- Common time reduction and true inverse upgrade for every
one of the actual finite-rank normalized line adjoints of source26.
The same σ is chosen before all physical parameters, scaled words,
finite ranks, and synthesis maps. Its only quantitative inputs
are the common normalized ODE interval and coefficient cap.
The genuine conjugations of both signs are differentiable on
this actual compact-family collar. -/
theorem oneParamActualLine_uniform_inverse_upgrade_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (K : Set ℝ) (hK : IsCompact K)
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
  obtain ⟨R₀,hR₀,hReg⟩ := oneParamActualLine_adjoint_regularity_collar_dot C g K hK hg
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

#check oneParamAdInverseTimeDot
#print axioms oneParamAdInverseTimeDot
#check oneParamAdInverseTime_pos_lt_dot
#print axioms oneParamAdInverseTime_pos_lt_dot
#check oneParamNearIdentityOperator_inverse_dot
#print axioms oneParamNearIdentityOperator_inverse_dot
#check oneParamActualOperatorODE_near_identity_dot
#print axioms oneParamActualOperatorODE_near_identity_dot
#check oneParamActualOperatorODE_inverse_dot
#print axioms oneParamActualOperatorODE_inverse_dot
#check oneParamActualCoordinateAd_mul_dot
#print axioms oneParamActualCoordinateAd_mul_dot
#check oneParamActualCoordinateAd_inv_left_dot
#print axioms oneParamActualCoordinateAd_inv_left_dot
#check oneParamActualCoordinateAd_inverse_reconstruct_dot
#print axioms oneParamActualCoordinateAd_inverse_reconstruct_dot

#check oneParamActualLine_uniform_inverse_upgrade_dot
#print axioms oneParamActualLine_uniform_inverse_upgrade_dot

end Wigner.Supplement51.Parametric
