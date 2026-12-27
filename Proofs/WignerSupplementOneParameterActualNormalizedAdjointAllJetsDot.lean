module
public import WignerSupplementOneParameterActualCompactHeldFrameWordDataDot
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology ContDiff BigOperators Ring

/-- The actual homogeneous ODE may multiply its coefficient
on either side in the genuine noncommutative operator algebra. -/
def oneParamODEProductDot {R : Type*} [Mul R] (rightMul : Bool) (a b : R) : R :=
  if rightMul then a*b else b*a

/-- An explicit envelope for every derivative order, independent
of the concrete operator space or its dimension. Use the same
Leibniz finite sum as the Jia generic homogeneous ODE lemma.
At order n+1 it adds to the previous common envelope rather
than presuming a monotonic sequence of unspecified constants. -/
def oneParamODEJetEnvelopeDot (B : ℕ→ℝ) : ℕ→ℝ :=
  Nat.rec (2:ℝ) (fun n C=>C+
    ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*C*(∑ j∈Finset.range (n+1),B j))

theorem oneParamODEJetEnvelope_nonneg_dot (B : ℕ→ℝ) (hB : ∀ n,0≤B n) :
    ∀ n,0≤oneParamODEJetEnvelopeDot B n := by
  intro n
  induction n with
  | zero => change (0:ℝ)≤2; norm_num
  | succ n ih =>
    change 0≤oneParamODEJetEnvelopeDot B n+
      ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*oneParamODEJetEnvelopeDot B n*
        (∑ j∈Finset.range (n+1),B j)
    exact add_nonneg ih (Finset.sum_nonneg (fun i _=>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ih) (Finset.sum_nonneg (fun j _=>hB j))))

/-- Smoothness is not supplied as an additional premise.
A true first-order solution and the smooth ODE coefficient bootstrap
to C∞ on the actual open solution interval. -/
theorem oneParamActualLinearODE_contDiffOn_dot {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A B : ℝ→R) (rightMul : Bool) (I : Set ℝ) (hI : IsOpen I)
    (hB : ContDiffOn ℝ ∞ B I)
    (hODE : ∀ t∈I,HasDerivAt A (oneParamODEProductDot rightMul (A t) (B t)) t) :
    ContDiffOn ℝ ∞ A I := by
  have hDiff : DifferentiableOn ℝ A I :=
    fun t ht=>(hODE t ht).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hDiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨hDiff,by simp,?_⟩
    have hP : ContDiffOn ℝ n (fun t=>oneParamODEProductDot rightMul (A t) (B t)) I := by
      cases rightMul with
      | false => exact (hB.of_le (by simp)).mul ih
      | true => exact ih.mul (hB.of_le (by simp))
    exact hP.congr (fun t ht=>(hODE t ht).deriv)

/-- Ordinary Leibniz major for the two true differentiable functions.
This is the finite-sum estimate of Jia's generic homogeneous ODE
source, with explicit derivative caps through the requested order. -/
theorem oneParamOrdinaryProductJet_le_dot {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (f g : ℝ→R) (n : ℕ) (t M N : ℝ) (hM : 0≤M) (_hN : 0≤N)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t)
    (hF : ∀ k≤n,‖iteratedDeriv k f t‖≤M)
    (hG : ∀ k≤n,‖iteratedDeriv k g t‖≤N) :
    ‖iteratedDeriv n (fun s=>f s*g s) t‖≤∑ i∈Finset.range (n+1),(n.choose i:ℝ)*M*N := by
  rw [iteratedDeriv_fun_mul hf hg]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc,←nsmul_eq_mul]
  calc
    _≤(n.choose i:ℝ)*‖iteratedDeriv i f t*iteratedDeriv (n-i) g t‖ := norm_nsmul_le
    _≤(n.choose i:ℝ)*(M*N) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hF i hi') (hG (n-i) (Nat.sub_le _ _)) (norm_nonneg _) hM)
    _=_ := by ring

/-- All fixed-order actual derivative caps of a true homogeneous
linear ODE, for either ordered multiplication. The envelope is
literal and independent of the normed algebra or frame rank. -/
theorem oneParamActualLinearODE_all_jets_dot {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (A B : ℝ→R) (rightMul : Bool) (I : Set ℝ) (hI : IsOpen I)
    (K : ℕ→ℝ) (hK : ∀ n,0≤K n)
    (hB : ContDiffOn ℝ ∞ B I)
    (hBJ : ∀ n t,t∈I→‖iteratedDeriv n B t‖≤K n)
    (hODE : ∀ t∈I,HasDerivAt A (oneParamODEProductDot rightMul (A t) (B t)) t)
    (hA₀ : ∀ t∈I,‖A t‖≤2) :
    ContDiffOn ℝ ∞ A I ∧
    ∀ n k : ℕ,k≤n→∀ t∈I,‖iteratedDeriv k A t‖≤oneParamODEJetEnvelopeDot K n := by
  have hA := oneParamActualLinearODE_contDiffOn_dot A B rightMul I hI hB hODE
  refine ⟨hA,?_⟩
  intro n
  induction n with
  | zero =>
    intro k hk t ht
    have hk' : k=0 := Nat.eq_zero_of_le_zero hk
    subst k
    change ‖iteratedDeriv 0 A t‖≤2
    rw [iteratedDeriv_zero]
    exact hA₀ t ht
  | succ n ih =>
    let C := oneParamODEJetEnvelopeDot K n
    let M := ∑ j∈Finset.range (n+1),K j
    let Q := ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*C*M
    have hC : 0≤C := oneParamODEJetEnvelope_nonneg_dot K hK n
    have hM : 0≤M := Finset.sum_nonneg (fun j _=>hK j)
    have hQ : 0≤Q := Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hM)
    have hNext : oneParamODEJetEnvelopeDot K (n+1)=C+Q := rfl
    intro k hk t ht
    rw [hNext]
    by_cases hkn : k≤n
    · exact (ih k hkn t ht).trans (le_add_of_nonneg_right hQ)
    have hkEq : k=n+1 := le_antisymm hk (Nat.succ_le_of_lt (lt_of_not_ge hkn))
    subst k
    have hEq : deriv A=ᶠ[𝓝 t] (fun s=>oneParamODEProductDot rightMul (A s) (B s)) :=
      Filter.Eventually.mono (hI.mem_nhds ht) fun s hs=>(hODE s hs).deriv
    rw [iteratedDeriv_succ',hEq.iteratedDeriv_eq n]
    have hCA : ContDiffAt ℝ n A t := (hA.of_le (by simp)).contDiffAt (hI.mem_nhds ht)
    have hCB : ContDiffAt ℝ n B t := (hB.of_le (by simp)).contDiffAt (hI.mem_nhds ht)
    have hAJ (j : ℕ) (hj : j≤n) : ‖iteratedDeriv j A t‖≤C := ih j hj t ht
    have hBJ' (j : ℕ) (hj : j≤n) : ‖iteratedDeriv j B t‖≤M :=
      (hBJ j t ht).trans (Finset.single_le_sum (fun a _=>hK a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    have hProd : ‖iteratedDeriv n (fun s=>oneParamODEProductDot rightMul (A s) (B s)) t‖≤Q := by
      cases rightMul with
      | false =>
        have h := oneParamOrdinaryProductJet_le_dot B A n t M C hM hC hCB hCA hBJ' hAJ
        change ‖iteratedDeriv n (fun s=>B s*A s) t‖≤Q
        unfold Q
        simpa only [mul_assoc,mul_comm M C] using h
      | true =>
        exact oneParamOrdinaryProductJet_le_dot A B n t C M hC hM hCA hCB hAJ hBJ'
    exact hProd.trans (le_add_of_nonneg_left hC)

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : Wigner.SupplementPV.PaperLocalAnalyticGroupChartDot G E) {m : ℕ}
  (e : E ≃L[ℝ] (Fin m→ℝ)) (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- The normalized dAd field is smooth and all its jets have
caps depending only on ambient dimension and already uniform
body/bracket caps. This is a fixed continuous linear operation
on the true body, not differentiation of a moving frame. -/
theorem oneParamHeldFrame_ad_field_all_jets_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r) :
    ContDiffOn ℝ ∞ (oneParamNormalizedFrameAdFieldDot A δ u F) (Ioo (-r) r) ∧
    ∀ n t,t∈Ioo (-r) r→
      ‖iteratedDeriv n (oneParamNormalizedFrameAdFieldDot A δ u F) t‖≤(m:ℝ)^2*J 0*J n := by
  let B := oneParamNormalizedFrameBilinearDot A δ u F
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let D := oneParamNormalizedFrameAdFieldDot A δ u F
  have hB₀ := oneParamFrameBilinearFromCoeffs_norm_le_dot
    (oneParamNormalizedBracketInFrameDot A δ u F) (P.nonnegative 0) P.bracket_bound
  have hRank : (oneParamWordPointRankDot A δ u:ℝ)≤m := by
    exact_mod_cast oneParamFiniteSpanRank_le_fin_dot (oneParamWordBodyChartScaledColumnDot A δ u)
  have hB : ‖B‖≤(m:ℝ)^2*J 0 :=
    hB₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hRank _) (P.nonnegative 0))
  have hSmooth (t : ℝ) (ht : t∈Ioo (-r) r) : ContDiffAt ℝ ∞ v t :=
    (oneParamNormalizedBodyInFrame_analytic_dot A δ u F P.scale_mem
      (((abs_lt.mpr ht).le.trans P.radius_le_time).trans P.time_le_chart) P.parameter_near).contDiffAt
  have hDs (t : ℝ) (ht : t∈Ioo (-r) r) : ContDiffAt ℝ ∞ D t :=
    B.contDiff.contDiffAt.comp t (hSmooth t ht)
  refine ⟨fun t ht=>(hDs t ht).contDiffWithinAt,?_⟩
  intro n t ht
  have hV := P.body_jets n t ((abs_lt.mpr ht).le.trans P.radius_le_time)
  rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hD := B.norm_iteratedFDeriv_comp_left (hSmooth t ht) (by simp : (n:ℕ∞ω)≤∞)
  exact hD.trans (mul_le_mul hB hV (norm_nonneg _) (mul_nonneg (sq_nonneg _) (P.nonnegative 0)))

/-- True normalized forward and inverse adjoints are smooth with
one common every-order numerical envelope, before the varying
physical parameter, scale, selected frame or generated rank.
Both ODE directions are actual and all operator products retain
their correct noncommutative order. -/
theorem oneParamHeldFrame_actual_adjoint_all_jets_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r) :
    let K := fun n : ℕ=>(m:ℝ)^2*J 0*J n
    ContDiffOn ℝ ∞ P.R (Ioo (-r) r) ∧
    ContDiffOn ℝ ∞ (fun s=>Ring.inverse (P.R s)) (Ioo (-r) r) ∧
    ∀ n t,t∈Ioo (-r) r→
      ‖iteratedDeriv n P.R t‖≤oneParamODEJetEnvelopeDot K n ∧
      ‖iteratedDeriv n (fun s=>Ring.inverse (P.R s)) t‖≤oneParamODEJetEnvelopeDot K n := by
  let K := fun n : ℕ=>(m:ℝ)^2*J 0*J n
  let D := oneParamNormalizedFrameAdFieldDot A δ u F
  let U := fun s=>Ring.inverse (P.R s)
  have hK (n : ℕ) : 0≤K n := mul_nonneg (mul_nonneg (sq_nonneg _) (P.nonnegative 0)) (P.nonnegative n)
  obtain ⟨hDs,hDj⟩ := oneParamHeldFrame_ad_field_all_jets_dot C e g A δ u F J T r P
  have hR (t : ℝ) (ht : t∈Ioo (-r) r) :
      HasDerivAt P.R (oneParamODEProductDot true (P.R t) (D t)) t := P.forward_ODE t ht
  have hU (t : ℝ) (ht : t∈Ioo (-r) r) :
      HasDerivAt U (oneParamODEProductDot false (U t) (-D t)) t := by
    change HasDerivAt U ((-D t).comp (U t)) t
    rw [ContinuousLinearMap.neg_comp]
    exact P.inverse_ODE t ht
  have hNeg (n : ℕ) (t : ℝ) (ht : t∈Ioo (-r) r) :
      ‖iteratedDeriv n (fun s=> -D s) t‖≤K n := by
    rw [iteratedDeriv_fun_neg,norm_neg]
    exact hDj n t ht
  obtain ⟨hRs,hRj⟩ := oneParamActualLinearODE_all_jets_dot P.R D true (Ioo (-r) r)
    isOpen_Ioo K hK hDs hDj hR (fun t ht=>(P.norm_both t ht).1)
  obtain ⟨hUs,hUj⟩ := oneParamActualLinearODE_all_jets_dot U (fun s=> -D s) false (Ioo (-r) r)
    isOpen_Ioo K hK hDs.neg hNeg hU (fun t ht=>(P.norm_both t ht).2)
  exact ⟨hRs,hUs,fun n t ht=>⟨hRj n n le_rfl t ht,hUj n n le_rfl t ht⟩⟩

end Actual

#check oneParamODEProductDot
#print axioms oneParamODEProductDot
#check oneParamODEJetEnvelopeDot
#print axioms oneParamODEJetEnvelopeDot
#check oneParamODEJetEnvelope_nonneg_dot
#print axioms oneParamODEJetEnvelope_nonneg_dot
#check oneParamActualLinearODE_contDiffOn_dot
#print axioms oneParamActualLinearODE_contDiffOn_dot
#check oneParamOrdinaryProductJet_le_dot
#print axioms oneParamOrdinaryProductJet_le_dot
#check oneParamActualLinearODE_all_jets_dot
#print axioms oneParamActualLinearODE_all_jets_dot
#check oneParamHeldFrame_ad_field_all_jets_dot
#print axioms oneParamHeldFrame_ad_field_all_jets_dot
#check oneParamHeldFrame_actual_adjoint_all_jets_dot
#print axioms oneParamHeldFrame_actual_adjoint_all_jets_dot

end Wigner.Supplement51.Parametric
