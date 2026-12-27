module
public import WignerSupplementOneParameterNormalizedFrameBilinearAdDot
public import WignerSupplementUniformActualCoordinateODEDot
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric ODE Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology NNReal

/-- Explicit common time for the normalized operator equation,
depending only on the interval and uniform operator coefficient cap,
not on the rank or a frame inverse. -/
def oneParamOperatorODETimeDot (T L : ℝ) : ℝ := min T (1/(1+2*L))

theorem oneParamOperatorODETime_pos_dot {T L : ℝ} (hT : 0<T) (hL : 0≤L) :
    0<oneParamOperatorODETimeDot T L ∧ oneParamOperatorODETimeDot T L≤T :=
  ⟨lt_min hT (div_pos zero_lt_one (by positivity)),min_le_left _ _⟩

section Existence
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A normalized operator equation R'=R∘D with initial identity.
Use the existing Jia/Mathlib ball-preserving Picard receiver on
R−Id with a uniform coefficient cap. The returned explicit interval
is common even when the finite-dimensional state space changes from
one physical parameter to another. In the returned interval the
operator norm of R−Id is at most one. -/
theorem oneParamOperatorRightODE_solution_dot (D : ℝ→F→L[ℝ]F)
    (T L : ℝ) (hT : 0<T) (hL : 0≤L)
    (hD : ContinuousOn D (Icc (-T) T))
    (hBound : ∀ t∈Icc (-T) T, ‖D t‖≤L) :
    ∃ R : ℝ→F→L[ℝ]F, R 0=ContinuousLinearMap.id ℝ F ∧
      ∀ t∈Ioo (-oneParamOperatorODETimeDot T L) (oneParamOperatorODETimeDot T L),
        ‖R t-ContinuousLinearMap.id ℝ F‖≤1 ∧ HasDerivAt R ((R t).comp (D t)) t := by
  let E := F→L[ℝ]F
  let I : E := ContinuousLinearMap.id ℝ F
  let ε := oneParamOperatorODETimeDot T L
  have hε : 0<ε := (oneParamOperatorODETime_pos_dot hT hL).1
  have hεT : ε≤T := (oneParamOperatorODETime_pos_dot hT hL).2
  have hεL : ε≤1/(1+2*L) := min_le_right _ _
  have hsub : Icc (-ε) ε⊆Icc (-T) T := Icc_subset_Icc (neg_le_neg hεT) hεT
  let L₁ : ℝ≥0 := ⟨2*L,by positivity⟩
  let K : ℝ≥0 := ⟨L,hL⟩
  let f := fun (t : ℝ) (z : E) => (I+z).comp (D t)
  let t₀ : Icc (-ε) ε := ⟨0,⟨by linarith,by linarith⟩⟩
  have hLip (t : ℝ) (ht : t∈Icc (-ε) ε) : LipschitzOnWith K (f t) (closedBall 0 1) := by
    suffices h : LipschitzWith K (f t) from h.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm,dist_eq_norm]
    let P : E→L[ℝ]E := ContinuousLinearMap.precomp F (D t)
    change ‖P (I+z)-P (I+w)‖≤L*‖z-w‖
    rw [←map_sub]
    have he : I+z-(I+w)=z-w := by
      rw [add_sub_add_left_eq_sub]
    rw [he]
    change ‖(z-w).comp (D t)‖≤L*‖z-w‖
    calc
      _≤‖z-w‖*‖D t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖z-w‖*L := mul_le_mul_of_nonneg_left (hBound t (hsub ht)) (norm_nonneg _)
      _=_ := mul_comm _ _
  have hCont (z : E) (_hz : z∈closedBall (0:E) 1) :
      ContinuousOn (fun t=>f t z) (Icc (-ε) ε) :=
    (ContinuousLinearMap.postcomp F (I+z)).continuous.comp_continuousOn (hD.mono hsub)
  have hNorm (t : ℝ) (ht : t∈Icc (-ε) ε) (z : E) (hz : z∈closedBall (0:E) 1) :
      ‖f t z‖≤(L₁:ℝ) := by
    have hz' : ‖z‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right,NNReal.coe_one] using hz
    have hIz : ‖I+z‖≤2 :=
      (norm_add_le _ _).trans ((add_le_add ContinuousLinearMap.norm_id_le hz').trans_eq (by norm_num))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hIz (hBound t (hsub ht)) (norm_nonneg _) (by norm_num))
  have htime : (L₁:ℝ)*max (ε-(t₀:ℝ)) ((t₀:ℝ)-(-ε)) ≤ (1:ℝ)-0 := by
    change (2*L)*max (ε-0) (0-(-ε)) ≤ (1:ℝ)-0
    simp only [sub_zero,sub_neg_eq_add,zero_add,max_self]
    calc
      _≤(2*L)*(1/(1+2*L)) := mul_le_mul_of_nonneg_left hεL (by positivity)
      _≤1 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0<1+2*L)).mpr
        nlinarith
  have hpl : IsPicardLindelof f t₀ (0:E) 1 0 L₁ K :=
    ⟨hLip,hCont,hNorm,htime⟩
  obtain ⟨c,hc,hd⟩ := paperPicard_solution_inClosedBall_dot hpl
    (mem_closedBall_self (show (0:ℝ)≤0 from le_rfl))
  let R := fun t=>I+c t
  refine ⟨R,?_,?_⟩
  · change I+c 0=I
    rw [show c 0=0 from hc,add_zero]
  · intro t ht
    obtain ⟨hb,hcD⟩ := hd t (Ioo_subset_Icc_self ht)
    have hc' : HasDerivAt c (f t (c t)) t := hcD.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hnorm : ‖R t-I‖≤1 := by
      have he : R t-I=c t := by simp [R]
      rw [he]
      simpa only [Metric.mem_closedBall,dist_zero_right,NNReal.coe_one] using hb
    exact ⟨hnorm,hc'.const_add I⟩

end Existence

section Uniqueness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary linear right-operator ODE uniqueness in the *actual*
space of continuous linear maps F→E. This is the same real
Picard uniqueness mechanism as the verified matrix-body route,
with precomposition rather than a square matrix product. -/
theorem oneParamOperatorRightODE_unique_dot (Z U : ℝ→F→L[ℝ]E)
    (D : ℝ→F→L[ℝ]F) (T : ℝ) (hT : 0<T)
    (hD : ContinuousOn D (Icc (-T) T))
    (hZ : ∀ t∈Ioo (-T) T,HasDerivAt Z ((Z t).comp (D t)) t)
    (hU : ∀ t∈Ioo (-T) T,HasDerivAt U ((U t).comp (D t)) t)
    (h₀ : Z 0=U 0) : EqOn Z U (Ioo (-T) T) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  let K : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  let V := fun t (z : F→L[ℝ]E)=>z.comp (D t)
  have hLip (t : ℝ) (ht : t∈Ioo (-T) T) : LipschitzWith K (V t) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm,dist_eq_norm]
    let P : (F→L[ℝ]E)→L[ℝ](F→L[ℝ]E) := ContinuousLinearMap.precomp E (D t)
    change ‖P z-P w‖≤(K:ℝ)*‖z-w‖
    rw [←map_sub]
    change ‖(z-w).comp (D t)‖≤(K:ℝ)*‖z-w‖
    calc
      _≤‖z-w‖*‖D t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖z-w‖*(K:ℝ) := mul_le_mul_of_nonneg_left
        ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _)) (norm_nonneg _)
      _=_ := mul_comm _ _
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _=>Set.univ) (v:=V) (t₀:=0)
    (fun t ht=>(hLip t ht).lipschitzOnWith) ⟨by linarith,by linarith⟩
    (fun t ht=>⟨hZ t ht,mem_univ _⟩) (fun t ht=>⟨hU t ht,mem_univ _⟩) h₀

/-- Actual reconstruction of the adjoint on a fixed subspace from
a true ambient operator ODE and a normalized operator ODE. The two
continuous linear map-valued functions solve the identical equation
by the exact column intertwiner. Uniqueness proves invariance;
no inverse of the synthesis map or norm condition on it is used. -/
theorem oneParamOperatorRightODE_intertwine_reconstruct_dot [CompleteSpace F]
    (S : F→L[ℝ]E) (A B : ℝ→E→L[ℝ]E) (D : ℝ→F→L[ℝ]F)
    (T L : ℝ) (hT : 0<T) (hL : 0≤L)
    (hD : ContinuousOn D (Icc (-T) T))
    (hBound : ∀ t∈Icc (-T) T,‖D t‖≤L)
    (hA₀ : A 0=ContinuousLinearMap.id ℝ E)
    (hA : ∀ t∈Ioo (-T) T,HasDerivAt A ((A t).comp (B t)) t)
    (hCompat : ∀ t∈Ioo (-T) T,(B t).comp S=S.comp (D t)) :
    ∃ R : ℝ→F→L[ℝ]F,R 0=ContinuousLinearMap.id ℝ F ∧
      ∀ t∈Ioo (-oneParamOperatorODETimeDot T L) (oneParamOperatorODETimeDot T L),
        ‖R t-ContinuousLinearMap.id ℝ F‖≤1 ∧ HasDerivAt R ((R t).comp (D t)) t ∧
        (A t).comp S=S.comp (R t) := by
  let ε := oneParamOperatorODETimeDot T L
  have hε : 0<ε := (oneParamOperatorODETime_pos_dot hT hL).1
  have hεT : ε≤T := (oneParamOperatorODETime_pos_dot hT hL).2
  have hsub : Icc (-ε) ε⊆Icc (-T) T := Icc_subset_Icc (neg_le_neg hεT) hεT
  have hsub' : Ioo (-ε) ε⊆Ioo (-T) T := Ioo_subset_Ioo (neg_le_neg hεT) hεT
  obtain ⟨R,hR₀,hR⟩ := oneParamOperatorRightODE_solution_dot D T L hT hL hD hBound
  let Z := fun t=>(A t).comp S
  let U := fun t=>S.comp (R t)
  let P : (E→L[ℝ]E)→L[ℝ](F→L[ℝ]E) := ContinuousLinearMap.precomp E S
  let Q : (F→L[ℝ]F)→L[ℝ](F→L[ℝ]E) := ContinuousLinearMap.postcomp F S
  have hZ (t : ℝ) (ht : t∈Ioo (-ε) ε) : HasDerivAt Z ((Z t).comp (D t)) t := by
    have hd := P.hasFDerivAt.comp_hasDerivAt t (hA t (hsub' ht))
    have he : P ((A t).comp (B t)) = (Z t).comp (D t) := by
      change ((A t).comp (B t)).comp S=((A t).comp S).comp (D t)
      apply ContinuousLinearMap.ext
      intro y
      change A t (B t (S y))=A t (S (D t y))
      exact congrArg (A t) (DFunLike.congr_fun (hCompat t (hsub' ht)) y)
    simpa only [he] using! hd
  have hU (t : ℝ) (ht : t∈Ioo (-ε) ε) : HasDerivAt U ((U t).comp (D t)) t := by
    have hd := Q.hasFDerivAt.comp_hasDerivAt t (hR t ht).2
    have he : Q ((R t).comp (D t))=(U t).comp (D t) := by
      change S.comp ((R t).comp (D t))=(S.comp (R t)).comp (D t)
      apply ContinuousLinearMap.ext
      intro y
      rfl
    simpa only [he] using! hd
  have h₀ : Z 0=U 0 := by simp [Z,U,hA₀,hR₀]
  have he := oneParamOperatorRightODE_unique_dot Z U D ε hε (hD.mono hsub) hZ hU h₀
  exact ⟨R,hR₀,fun t ht=>⟨(hR t ht).1,(hR t ht).2,he ht⟩⟩

end Uniqueness

section Frame
variable {m : ℕ} {f : ℝ→ℝ→Fin m→ℝ} {p : ℝ}
    {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ x : ℝ)
    (F : oneParamWordPointFrameDot A δ x)

/-- The actual source24 normalized field now produces a genuine
normalized adjoint ODE solution and exact reconstruction of the
ambient physical adjoint on the fixed generated frame. The ambient
ODE has precisely the actual scaled body dAd, as in source23;
only this physical differential identity is a caller hypothesis.
The selected frame's inverse norm plays no part in uniqueness. -/
theorem oneParamNormalizedFrameAd_reconstruct_ODE_dot
    (Z : ℝ→(Fin m→ℝ)→L[ℝ](Fin m→ℝ))
    (T M : ℝ) (hT : 0<T) (hTR : T≤A.radius) (hM : 0≤M)
    (hδ : δ∈Icc (0:ℝ) 1) (hx : |x-p|≤A.radius)
    (hBody : ∀ t∈Icc (-T) T, ‖oneParamNormalizedBodyInFrameDot A δ x F t‖≤M)
    (hBracket : ∀ i j,‖oneParamNormalizedBracketInFrameDot A δ x F i j‖≤M)
    (hZ₀ : Z 0=ContinuousLinearMap.id ℝ (Fin m→ℝ))
    (hPhys : ∀ t∈Ioo (-T) T,HasDerivAt Z ((Z t).comp (B (δ • f (δ*t) x))) t) :
    ∃ R : ℝ→(Fin (oneParamWordPointRankDot A δ x)→ℝ) →L[ℝ]
        (Fin (oneParamWordPointRankDot A δ x)→ℝ),
      R 0=ContinuousLinearMap.id ℝ _ ∧
      ∀ t∈Ioo (-oneParamOperatorODETimeDot T ((m:ℝ)^2*M^2))
          (oneParamOperatorODETimeDot T ((m:ℝ)^2*M^2)),
        ‖R t-ContinuousLinearMap.id ℝ _‖≤1 ∧
        HasDerivAt R ((R t).comp (oneParamNormalizedFrameAdFieldDot A δ x F t)) t ∧
        (Z t).comp (oneParamNormalizedFrameReconstructDot A δ x F) =
          (oneParamNormalizedFrameReconstructDot A δ x F).comp (R t) := by
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let D := oneParamNormalizedFrameAdFieldDot A δ x F
  let L := (m:ℝ)^2*M^2
  have hD : ContinuousOn D (Icc (-T) T) :=
    (oneParamNormalizedFrameAdField_continuousOn_dot A δ x F hδ hx).mono
      (Icc_subset_Icc (neg_le_neg hTR) hTR)
  have hBound (t : ℝ) (ht : t∈Icc (-T) T) : ‖D t‖≤L :=
    oneParamNormalizedFrameAdField_norm_le_dot A δ x F hM (hBody t ht) hBracket
  have hCompat (t : ℝ) (ht : t∈Ioo (-T) T) :
      (B (δ • f (δ*t) x)).comp S=S.comp (D t) :=
    oneParamNormalizedFrameAdField_intertwine_dot A δ x F hδ
      ((abs_lt.mpr ht).le.trans hTR) hx
  exact oneParamOperatorRightODE_intertwine_reconstruct_dot S Z (fun t=>B (δ • f (δ*t) x))
    D T L hT (by positivity) hD hBound hZ₀ hPhys hCompat

end Frame

#check oneParamOperatorODETimeDot
#print axioms oneParamOperatorODETimeDot
#check oneParamOperatorODETime_pos_dot
#print axioms oneParamOperatorODETime_pos_dot
#check oneParamOperatorRightODE_solution_dot
#print axioms oneParamOperatorRightODE_solution_dot
#check oneParamOperatorRightODE_unique_dot
#print axioms oneParamOperatorRightODE_unique_dot
#check oneParamOperatorRightODE_intertwine_reconstruct_dot
#print axioms oneParamOperatorRightODE_intertwine_reconstruct_dot
#check oneParamNormalizedFrameAd_reconstruct_ODE_dot
#print axioms oneParamNormalizedFrameAd_reconstruct_ODE_dot

end Wigner.Supplement51.Parametric
