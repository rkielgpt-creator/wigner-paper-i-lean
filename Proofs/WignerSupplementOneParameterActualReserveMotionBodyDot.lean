module
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot
public import WignerSupplementOneParameterActualCompactHeldFrameWordDataDot
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology Ring

/-- Literal reserve translation for a signed physical line factor
and a frozen ordered suffix. The base factor is retained exactly,
even though for the present one-axis curve it is identity. -/
def oneParamActualReserveMotionDot {G : Type*} [Group G] (a : ℝ→G) (B : G) (t s : ℝ) : G :=
  B⁻¹*((a 0)⁻¹*a (s*t))*B

theorem oneParamActualReserveMotion_zero_dot {G : Type*} [Group G]
    (a : ℝ→G) (B : G) (t : ℝ) : oneParamActualReserveMotionDot a B t 0=1 := by
  simp [oneParamActualReserveMotionDot]

/-- True literal left increment of the reserve motion. The base
factor cancels by the actual group law, and conjugation is by the
inverse of the frozen outside suffix, not by the variable inner
word. -/
theorem oneParamActualReserveMotion_increment_dot {G : Type*} [Group G]
    (a : ℝ→G) (B : G) (t s z : ℝ) :
    (oneParamActualReserveMotionDot a B t s)⁻¹*oneParamActualReserveMotionDot a B t (s+z) =
      (B⁻¹*((a (s*t))⁻¹*a ((s+z)*t)))*B := by
  unfold oneParamActualReserveMotionDot
  group

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ x : ℝ) (F : oneParamWordPointFrameDot A δ x) (J : ℕ→ℝ) (T r : ℝ)

/-- Both actual signs of the coarse-normalized physical line have
the true left-body derivative in the same held frame. For the
inverse sign it is the literal −Ad(h(t)) body, with actual
normalized coordinate −R(t)v(t). -/
theorem oneParamHeldFrame_actual_signed_line_body_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)
    (b : Bool) (t : ℝ) (ht : t∈Ioo (-r) r) :
    let h := fun q : ℝ=>g x (δ*q)
    let a := fun q : ℝ=>oneParamSignedLineFactorDot h (b,q)
    let w := δ • oneParamLineBodyDot C g (δ*t) x
    let v := oneParamNormalizedBodyInFrameDot A δ x F t
    let wb := if b then w else -(oneParamActualGroupAdDot C (h t) w)
    let vb := if b then v else -(P.R t v)
    Continuous a ∧
    HasDerivAt (fun z : ℝ=>C.chart ((a t)⁻¹*a (t+z))) wb 0 ∧
    e wb=oneParamNormalizedFrameReconstructDot A δ x F vb ∧
    ‖vb‖≤2*J 0 := by
  let h := fun q : ℝ=>g x (δ*q)
  let a := fun q : ℝ=>oneParamSignedLineFactorDot h (b,q)
  let w := δ • oneParamLineBodyDot C g (δ*t) x
  let v := oneParamNormalizedBodyInFrameDot A δ x F t
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  have htT : |t|≤T := (abs_lt.mpr ht).le.trans P.radius_le_time
  have hv : e w=S v := P.body_reconstruct t htT
  have hV : ‖v‖≤J 0 := by simpa only [norm_iteratedFDeriv_zero] using P.body_jets 0 t htT
  have hBody : HasDerivAt (fun z : ℝ=>C.chart ((h t)⁻¹*h (t+z))) w 0 := P.true_increment t ht
  cases b with
  | false =>
    have hAd : e (oneParamActualGroupAdDot C (h t) w)=S (P.R t v) :=
      oneParamActualCoordinateAd_reconstruct_vector_dot C e (h t) S (P.R t) (P.adjoint_both t ht).1 w v hv
    refine ⟨P.continuous_line.inv,oneParamActualInverse_leftIncrement_hasDerivAt_dot C h t w
      P.continuous_line.continuousAt (P.conjugation_both t ht).1 hBody,?_,?_⟩
    · change e (-(oneParamActualGroupAdDot C (h t) w))=S (-(P.R t v))
      simp only [map_neg,hAd]
    · change ‖-(P.R t v)‖≤2*J 0
      rw [norm_neg]
      exact ((P.R t).le_opNorm v).trans
        (mul_le_mul (P.norm_both t ht).1 hV (norm_nonneg _) (by norm_num))
  | true =>
    refine ⟨P.continuous_line,hBody,hv,?_⟩
    exact hV.trans (by linarith [P.nonnegative 0])

/-- Actual fine-scale signed line factor, with fine/coarse ratio
ρ. The literal real reserve interpolation y=s*t has derivative
ρ*t in the coarse-normalized physical time variable. This is a
true ordinary chain rule on the actual increment chart. -/
theorem oneParamHeldFrame_actual_fine_signed_increment_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)
    (b : Bool) (ρ t s : ℝ) (hτ : ρ*(s*t)∈Ioo (-r) r) :
    let h := fun q : ℝ=>g x (δ*q)
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    let τ := ρ*(s*t)
    let w := δ • oneParamLineBodyDot C g (δ*τ) x
    let vb := if b then w else -(oneParamActualGroupAdDot C (h τ) w)
    Continuous a ∧
    HasDerivAt (fun z : ℝ=>C.chart ((a (s*t))⁻¹*a ((s+z)*t))) ((ρ*t) • vb) 0 := by
  let h := fun q : ℝ=>g x (δ*q)
  let a₀ := fun q : ℝ=>oneParamSignedLineFactorDot h (b,q)
  let a := fun y : ℝ=>a₀ (ρ*y)
  let τ := ρ*(s*t)
  let w := δ • oneParamLineBodyDot C g (δ*τ) x
  let wb := if b then w else -(oneParamActualGroupAdDot C (h τ) w)
  have hSigned := oneParamHeldFrame_actual_signed_line_body_dot C e g A δ x F J T r P b τ hτ
  have hA : Continuous a₀ := hSigned.1
  have hBody : HasDerivAt (fun z : ℝ=>C.chart ((a₀ τ)⁻¹*a₀ (τ+z))) wb 0 := hSigned.2.1
  have hScale : HasDerivAt (fun z : ℝ=>(ρ*t)*z) (ρ*t) 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (ρ*t)
  have hd := hBody.scomp_of_eq 0 hScale (by simp)
  have hEq : ((fun z : ℝ=>C.chart ((a₀ τ)⁻¹*a₀ (τ+z)))∘(fun z=>(ρ*t)*z)) =
      fun z=>C.chart ((a (s*t))⁻¹*a ((s+z)*t)) := by
    funext z
    change C.chart ((a₀ (ρ*(s*t)))⁻¹*a₀ (ρ*(s*t)+(ρ*t)*z)) =
      C.chart ((a₀ (ρ*(s*t)))⁻¹*a₀ (ρ*((s+z)*t)))
    rw [show ρ*(s*t)+(ρ*t)*z=ρ*((s+z)*t) by ring]
  rw [hEq] at hd
  exact ⟨hA.comp (continuous_const.mul continuous_id),hd⟩

/-- Exact normalized left body of the actual reserve motion in
the held coarse frame. The clock of the fine factor is
ρ*(s*t); its derivative contributes precisely ρ*t. True inverse
suffix adjoint is the ordered normalized inverse word, with
norm cap 2^length. Both signed line factors are included and the
body cap is genuinely proportional to the fine/coarse ratio,
without an ambient frame inverse.

All suffix times and the retained fine clock are on the actual
common collar from the compact family. The output is precisely
the actual reserve-left-body input of the matrix-free shared
insertion derivative receiver. -/
theorem oneParamHeldFrame_actual_reserve_motion_body_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)
    (suf : List (Bool×ℝ)) (hSuf : ∀ a∈suf,a.2∈Ioo (-r) r)
    (b : Bool) (ρ t s : ℝ) (hρ : 0≤ρ) (hτ : ρ*(s*t)∈Ioo (-r) r) :
    let h := fun q : ℝ=>g x (δ*q)
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    let B := oneParamSignedLineWordDot h suf
    let M := oneParamActualReserveMotionDot a B t
    let τ := ρ*(s*t)
    let w := δ • oneParamLineBodyDot C g (δ*τ) x
    let v := oneParamNormalizedBodyInFrameDot A δ x F τ
    let wb := if b then w else -(oneParamActualGroupAdDot C (h τ) w)
    let vb := if b then v else -(P.R τ v)
    let QI := oneParamSignedOperatorWordDot P.R (fun q=>Ring.inverse (P.R q))
      (oneParamSignedWordInverseDot suf)
    let u := QI ((ρ*t) • vb)
    let wU := oneParamActualGroupAdDot C B⁻¹ ((ρ*t) • wb)
    Continuous M ∧ M 0=1 ∧
    HasDerivAt (fun z : ℝ=>C.chart ((M s)⁻¹*M (s+z))) wU 0 ∧
    e wU=oneParamNormalizedFrameReconstructDot A δ x F u ∧
    ‖u‖≤(2:ℝ)^suf.length*(ρ*|t| *(2*J 0)) := by
  let h := fun q : ℝ=>g x (δ*q)
  let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
  let B := oneParamSignedLineWordDot h suf
  let M := oneParamActualReserveMotionDot a B t
  let τ := ρ*(s*t)
  let w := δ • oneParamLineBodyDot C g (δ*τ) x
  let v := oneParamNormalizedBodyInFrameDot A δ x F τ
  let wb := if b then w else -(oneParamActualGroupAdDot C (h τ) w)
  let vb := if b then v else -(P.R τ v)
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let QI := oneParamSignedOperatorWordDot P.R (fun q=>Ring.inverse (P.R q)) (oneParamSignedWordInverseDot suf)
  let u := QI ((ρ*t) • vb)
  let wU := oneParamActualGroupAdDot C B⁻¹ ((ρ*t) • wb)
  have hI := oneParamHeldFrame_actual_signed_word_adjoint_dot C e g A δ x F J T r P
    (oneParamSignedWordInverseDot suf) (oneParamSignedWordInverse_times_dot suf (Ioo (-r) r) hSuf)
  have hB : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C B⁻¹) 0 := by
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((oneParamSignedLineWordDot h suf)⁻¹)) 0
    rw [←oneParamSignedLineWord_inverse_dot h suf]
    exact hI.1
  have hAd : (oneParamActualCoordinateAdDot C e B⁻¹).comp S=S.comp QI := by
    change (oneParamActualCoordinateAdDot C e ((oneParamSignedLineWordDot h suf)⁻¹)).comp S=S.comp QI
    rw [←oneParamSignedLineWord_inverse_dot h suf]
    exact hI.2.1
  have hQnorm : ‖QI‖≤(2:ℝ)^suf.length := by
    simpa only [oneParamSignedWordInverse_length_dot] using hI.2.2
  have hSigned := oneParamHeldFrame_actual_signed_line_body_dot C e g A δ x F J T r P b τ hτ
  obtain ⟨ha,hD⟩ := oneParamHeldFrame_actual_fine_signed_increment_dot C e g A δ x F J T r P b ρ t s hτ
  have haS : Continuous (fun y : ℝ=>a (y*t)) := ha.comp (continuous_id.mul continuous_const)
  have hM : Continuous M := (continuous_const.mul (continuous_const.mul haS)).mul continuous_const
  let H := fun z : ℝ=>(a (s*t))⁻¹*a ((s+z)*t)
  have hH₀ : H 0=1 := by simp [H]
  have hHc : ContinuousAt H 0 :=
    continuousAt_const.mul (haS.continuousAt.comp (continuousAt_const.add continuousAt_id))
  have hC := oneParamActualConjugatedIncrement_hasDerivAt_dot C B⁻¹ H ((ρ*t) • wb) hB hH₀ hHc hD
  have hC' : HasDerivAt (fun z : ℝ=>C.chart ((B⁻¹*H z)*B)) wU 0 := by
    simpa only [inv_inv] using hC
  have hEq : (fun z : ℝ=>C.chart ((B⁻¹*H z)*B)) =
      fun z=>C.chart ((M s)⁻¹*M (s+z)) := by
    funext z
    rw [oneParamActualReserveMotion_increment_dot]
  rw [hEq] at hC'
  have hVel : e ((ρ*t) • wb)=S ((ρ*t) • vb) := by
    rw [map_smul,map_smul]
    exact congrArg (fun y=> (ρ*t) • y) hSigned.2.2.1
  have hCoord : e wU=S u :=
    oneParamActualCoordinateAd_reconstruct_vector_dot C e B⁻¹ S QI hAd ((ρ*t) • wb) ((ρ*t) • vb) hVel
  refine ⟨hM,oneParamActualReserveMotion_zero_dot a B t,hC',hCoord,?_⟩
  have hu : ‖(ρ*t) • vb‖≤ρ*|t| *(2*J 0) := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left hSigned.2.2.2 (mul_nonneg hρ (abs_nonneg _))
  exact (QI.le_opNorm ((ρ*t) • vb)).trans
    (mul_le_mul hQnorm hu (norm_nonneg _) (by positivity))

end Actual

#check oneParamActualReserveMotionDot
#print axioms oneParamActualReserveMotionDot
#check oneParamActualReserveMotion_zero_dot
#print axioms oneParamActualReserveMotion_zero_dot
#check oneParamActualReserveMotion_increment_dot
#print axioms oneParamActualReserveMotion_increment_dot
#check oneParamHeldFrame_actual_signed_line_body_dot
#print axioms oneParamHeldFrame_actual_signed_line_body_dot
#check oneParamHeldFrame_actual_fine_signed_increment_dot
#print axioms oneParamHeldFrame_actual_fine_signed_increment_dot
#check oneParamHeldFrame_actual_reserve_motion_body_dot
#print axioms oneParamHeldFrame_actual_reserve_motion_body_dot

end Wigner.Supplement51.Parametric
