module

public import WignerSupplementOneParameterActualCompactHeldFrameWordDataDot
public import WignerSupplementActualSampledPositiveReserveAffineDirectionsDot
public import WignerSupplementOneParameterActualSignedWordColumnsDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open WignerPaperISteinStreet Set Filter Finset Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Ring

/-- Exact inverse prefix, using the existing finite sample indices.
Both intrinsic Bool labels refer to the same actual single line;
the index is kept only to preserve the exact sampled matrix. -/
def oneParamIntrinsicSamplePrefixDot {d N : ℕ} (h : ℝ)
    (col : PureAxisColumnDot d N) : List (Bool×ℝ) :=
  (List.ofFn col.1.2).map (fun k=>(false,sampledPureAxisTimeDot h k))

/-- True actual identity loop with one active original sample
time. The inverse uses the group inverse, not a reflected argument. -/
def oneParamIntrinsicSampleColumnLoopDot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) (col : PureAxisColumnDot d N) (u : ℝ) : G :=
  let s := sampledPureAxisTimeDot h col.2
  let P := oneParamSignedLineWordDot g (oneParamIntrinsicSamplePrefixDot h col)
  ((P*(g s)⁻¹)*g (s+s*u))*P⁻¹

theorem oneParamIntrinsicSampleColumnLoop_zero_dot {G : Type*} [Group G] {d N : ℕ}
    (g : ℝ→G) (h : ℝ) (col : PureAxisColumnDot d N) :
    oneParamIntrinsicSampleColumnLoopDot g h col 0=1 := by
  simp only [oneParamIntrinsicSampleColumnLoopDot,mul_zero,add_zero]
  group

/-- The exact sampled radial column time stays in the genuine held
ordinary collar. The sample mesh is positive and has been chosen
before any frame. -/
theorem oneParamIntrinsicSampleTime_mem_dot {N : ℕ} {h r : ℝ}
    (hh : 0≤h) (hr : 0<r) (hhr : h*((N+1:ℕ):ℝ)≤r/2)
    (k : PureAxisSampleDot N) :
    sampledPureAxisTimeDot h k∈Ioo (-r) r := by
  apply abs_lt.mp
  exact (sampled_pure_axis_time_bound_dot h hh k).trans_lt (hhr.trans_lt (by linarith))

theorem oneParamIntrinsicSamplePrefix_times_dot {d N : ℕ} {h r : ℝ}
    (hh : 0≤h) (hr : 0<r) (hhr : h*((N+1:ℕ):ℝ)≤r/2)
    (col : PureAxisColumnDot d N) :
    ∀ a∈oneParamIntrinsicSamplePrefixDot h col,a.2∈Ioo (-r) r := by
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  exact oneParamIntrinsicSampleTime_mem_dot hh hr hhr k

theorem oneParamSignedOperatorWord_append_dot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (a b : List (Bool×ℝ)) :
    oneParamSignedOperatorWordDot R U (a++b)=
      (oneParamSignedOperatorWordDot R U a).comp (oneParamSignedOperatorWordDot R U b) := by
  induction a with
  | nil =>
    apply ContinuousLinearMap.ext
    intro v
    rfl
  | cons z a ih =>
    change (oneParamSignedOperatorFactorDot R U z).comp (oneParamSignedOperatorWordDot R U (a++b)) =
      ((oneParamSignedOperatorFactorDot R U z).comp (oneParamSignedOperatorWordDot R U a)).comp
        (oneParamSignedOperatorWordDot R U b)
    rw [ih]
    apply ContinuousLinearMap.ext
    intro v
    rfl

/-- Actual signed normalized inverse prefix applied to a vector is
the very same finite sampled orbit action from the rank theorem,
with literal list order and no matrix representation of the group. -/
theorem oneParamIntrinsicSamplePrefix_operator_apply_dot {n N : ℕ}
    (R U : ℝ→(Fin n→ℝ)→L[ℝ](Fin n→ℝ)) (h : ℝ)
    (w : List (PureAxisSampleDot N)) (v : Fin n→ℝ) :
    oneParamSignedOperatorWordDot R U
      (w.map (fun k=>(false,sampledPureAxisTimeDot h k))) v =
      linearOrbitApplyDot (w.map (fun k=>(U (sampledPureAxisTimeDot h k)).toLinearMap)) v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change U (sampledPureAxisTimeDot h a)
        (oneParamSignedOperatorWordDot R U (w.map (fun k=>(false,sampledPureAxisTimeDot h k))) v) =
      U (sampledPureAxisTimeDot h a)
        (linearOrbitApplyDot (w.map (fun k=>(U (sampledPureAxisTimeDot h k)).toLinearMap)) v)
    rw [ih]

section Held
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ x : ℝ) (F : oneParamWordPointFrameDot A δ x) (J : ℕ→ℝ) (T r : ℝ)
  (D : OneParamActualLineHeldFrameDataDot C e g A δ x F J T r)

/-- The actual signed sample identity loop has its true original
coordinate derivative equal to synthesis of the exact sampled
inverse adjoint/radial orbit column. Source29 differentiates its
literal one varying physical factor, giving at ordinary shift
the true right-log column. U(s)R(s)=I cancels the active
inverse prefix and current positive adjoint. The affine sample
time s+s*u contributes precisely the radial scalar s once. -/
theorem oneParamHeldFrame_actual_sample_identity_loop_column_dot {N : ℕ}
    (h : ℝ) (hh : 0<h) (hhr : h*((N+1:ℕ):ℝ)≤r/2)
    (col : PureAxisColumnDot (oneParamWordPointRankDot A δ x) N) :
    let g₀ := fun t=>g x (δ*t)
    let U := fun t=>Ring.inverse (D.R t)
    let v := oneParamNormalizedBodyInFrameDot A δ x F
    let S := oneParamNormalizedFrameReconstructDot A δ x F
    let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>U) (fun _ : Bool=>fun t=>t • v t) h
    oneParamIntrinsicSampleColumnLoopDot g₀ h col 0=1 ∧
      HasDerivAt (fun u : ℝ=>e (C.chart (oneParamIntrinsicSampleColumnLoopDot g₀ h col u)))
        (S (sampledOrbitColumnDot a col)) 0 := by
  let g₀ := fun t=>g x (δ*t)
  let U := fun t=>Ring.inverse (D.R t)
  let v := oneParamNormalizedBodyInFrameDot A δ x F
  let S := oneParamNormalizedFrameReconstructDot A δ x F
  let a := actualAxisSampleArrayDot (N:=N) (fun _ : Bool=>U) (fun _ : Bool=>fun t=>t • v t) h
  let s := sampledPureAxisTimeDot h col.2
  let pre₀ := oneParamIntrinsicSamplePrefixDot h col
  let pre := pre₀++[(false,s)]
  let suf := oneParamSignedWordInverseDot pre₀
  let P₀ := oneParamSignedLineWordDot g₀ pre₀
  let P := oneParamSignedLineWordDot g₀ pre
  let Q := oneParamSignedLineWordDot g₀ suf
  let op₀ := oneParamSignedOperatorWordDot D.R U pre₀
  let V := oneParamSignedOperatorWordDot D.R U pre (D.R s (v s))
  have hs : s∈Ioo (-r) r := oneParamIntrinsicSampleTime_mem_dot hh.le D.radius_pos hhr col.2
  have hPre₀ : ∀ b∈pre₀,b.2∈Ioo (-r) r :=
    oneParamIntrinsicSamplePrefix_times_dot hh.le D.radius_pos hhr col
  have hPre : ∀ b∈pre,b.2∈Ioo (-r) r := by
    intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact hPre₀ b hb
    · simp only [List.mem_singleton] at hb
      rw [hb]
      exact hs
  have hSuf : ∀ b∈suf,b.2∈Ioo (-r) r :=
    oneParamSignedWordInverse_times_dot pre₀ _ hPre₀
  have hP : P=P₀*(g₀ s)⁻¹ := by
    change oneParamSignedLineWordDot g₀ (pre₀++[(false,s)])=_
    rw [oneParamSignedLineWord_append_dot]
    simp [P₀,oneParamSignedLineWordDot,oneParamSignedLineFactorDot]
  have hQ : Q=P₀⁻¹ := oneParamSignedLineWord_inverse_dot g₀ pre₀
  have hBase : (P*g₀ s)*Q=1 := by
    rw [hP,hQ]
    group
  have hBoth := oneParamHeldFrame_actual_signed_word_columns_dot
    C e g A δ x F J T r D pre suf hPre hSuf true s hs
  have hRight : HasDerivAt (fun z : ℝ=>e
      (C.chart (((P*g₀ (s+z))*Q)*((P*g₀ s)*Q)⁻¹))) (S V) 0 := hBoth.2.1
  let H := fun z : ℝ=>e (C.chart ((P*g₀ (s+z))*Q))
  have hH : HasDerivAt H (S V) 0 := by
    simpa only [H,hBase,inv_one,mul_one] using hRight
  have hScale : HasDerivAt (fun u : ℝ=>s*u) s 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul s
  have hD := hH.scomp_of_eq 0 hScale (by simp)
  have hOpPre : oneParamSignedOperatorWordDot D.R U pre=op₀.comp (U s) := by
    change oneParamSignedOperatorWordDot D.R U (pre₀++[(false,s)])=_
    rw [oneParamSignedOperatorWord_append_dot]
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have hCancel : U s (D.R s (v s))=v s :=
    DFunLike.congr_fun (D.inverse_left s hs) (v s)
  have hV : V=op₀ (v s) := by
    change oneParamSignedOperatorWordDot D.R U pre (D.R s (v s))=_
    rw [hOpPre]
    change op₀ (U s (D.R s (v s)))=_
    rw [hCancel]
  have hVCol : s • V=sampledOrbitColumnDot a col := by
    rw [hV,←map_smul]
    exact oneParamIntrinsicSamplePrefix_operator_apply_dot D.R U h (List.ofFn col.1.2) (s • v s)
  have hDeriv : s • S V=S (sampledOrbitColumnDot a col) := by rw [←map_smul,hVCol]
  have hFn : H ∘ (fun u : ℝ=>s*u)=
      fun u=>e (C.chart (oneParamIntrinsicSampleColumnLoopDot g₀ h col u)) := by
    funext u
    change e (C.chart ((P*g₀ (s+s*u))*Q))=_
    rw [hP,hQ]
    rfl
  rw [hFn,hDeriv] at hD
  exact ⟨oneParamIntrinsicSampleColumnLoop_zero_dot g₀ h col,hD⟩

end Held

#print axioms oneParamIntrinsicSampleColumnLoop_zero_dot
#print axioms oneParamIntrinsicSampleTime_mem_dot
#print axioms oneParamIntrinsicSamplePrefix_times_dot
#print axioms oneParamSignedOperatorWord_append_dot
#print axioms oneParamIntrinsicSamplePrefix_operator_apply_dot
#print axioms oneParamHeldFrame_actual_sample_identity_loop_column_dot

end Wigner.Supplement51.Parametric
