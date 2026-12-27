module
public import WignerSupplementOneParameterActualCanonicalCoefficientWordJoinDot
public import WignerSupplementActualCompactGramAnalyticFamilyDot
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology Matrix BigOperators

/-- The actual coefficient-generated real rectangular Gram
determinant, with no ambient rank assertion. -/
def oneParamCanonicalCoefficientGramDot {d M : ℕ} (τ : ℝ)
    (θ : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ)) (x : Fin M→ℝ) : ℝ :=
  let W := oneParamCanonicalCoefficientWordMatrixDot τ θ x
  (W*Wᵀ).det

/-- The literal coefficient word columns and the Gram determinant
have genuine real analyticity and joint continuous directional
jets of all orders on the entire compact coefficient box.
The fixed affine scale τ places the complete radius-four open
cube inside the common analytic interval of all atom series.
This is exactly the existing generic coefficient grammar
specialized to the actual canonical directions and word. -/
theorem oneParamCanonicalCoefficientWord_box_grammar_dot (d M : ℕ) (τ C K : ℝ)
    (hτ : 0≤τ) (hC : 0≤C) (hK : 1≤K) (hRange : 4*τ<1/(2*K)) :
    let B := paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C K C K
    let U := ball (0:Fin M→ℝ) 4
    (∀ i j,PaperJointDirectionalAnalyticDot
      (fun θ x=>oneParamCanonicalCoefficientWordMatrixDot τ θ x i j) B U) ∧
    PaperJointDirectionalAnalyticDot (oneParamCanonicalCoefficientGramDot τ) B U := by
  let Θ := PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ)
  let B := paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C K C K
  let U := ball (0:Fin M→ℝ) 4
  let A := fun i (θ : Θ)=>θ.1 i
  let w := fun i (θ : Θ)=>θ.2 i
  let L := fun i : Fin M=>τ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin M=>ℝ) i)
  let s := List.ofFn (fun i : Fin M=>i)
  have hR (i : Fin M) (x : Fin M→ℝ) (hx : x∈U) : |0+L i x|<1/(2*K) := by
    have hx' := Metric.mem_ball.mp hx
    rw [dist_zero_right] at hx'
    change |0+τ*x i|<_
    rw [zero_add,abs_mul,abs_of_nonneg hτ]
    have hi : |x i|≤4 := by
      rw [←Real.norm_eq_abs]
      exact ((norm_le_pi_norm x i).trans_lt hx').le
    exact (mul_le_mul_of_nonneg_left hi hτ).trans_lt (by rw [mul_comm τ 4]; exact hRange)
  have hAc (i : Fin M) : ContinuousOn (A i) B :=
    ((continuous_apply i).comp continuous_fst).continuousOn
  have hwc (i : Fin M) : ContinuousOn (w i) B :=
    ((continuous_apply i).comp continuous_snd).continuousOn
  have hAB (i : Fin M) (θ : Θ) (hθ : θ∈B) :
      A i θ∈paperGeometricCoefficientBoxDot ((Fin d→ℝ)→L[ℝ](Fin d→ℝ)) C K := hθ.1 i
  have hwB (i : Fin M) (θ : Θ) (hθ : θ∈B) :
      w i θ∈paperGeometricCoefficientBoxDot (Fin d→ℝ) C K := hθ.2 i
  have hEntry (i : Fin d) (j : Fin M) :
      PaperJointDirectionalAnalyticDot (fun θ x=>oneParamCanonicalCoefficientWordMatrixDot τ θ x i j) B U :=
    paperJointDirectionalAnalytic_clm_dot (ContinuousLinearMap.proj i)
      (paperCoefficientWordColumn_jointDirectionalAnalytic_dot A w (fun _=>0) L s
        (τ • Pi.single j (1:ℝ)) B U C K C K hC hK hC hK
        (fun k _=>hAc k) (fun k _=>hwc k) (fun k _=>hAB k) (fun k _=>hwB k)
        (fun k _=>hR k) (fun k _=>hR k))
  exact ⟨hEntry,paperJointDirectionalAnalytic_gramDet_dot
    (oneParamCanonicalCoefficientWordMatrixDot τ) B U hEntry⟩

/-- A true compact coefficient family at one fixed numerical
rank and one fixed common sampled point. It includes every
bounded coefficient array with the actual positive sample Gram,
and preserves the positive sample at every limit array by
joint continuity, not by an assumption of a limit group. -/
def oneParamCanonicalCoefficientPositiveSetDot {d M : ℕ}
    (τ C K c : ℝ) (x₀ : Fin M→ℝ) :
    Set (PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ)) :=
  closure {θ | θ∈paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C K C K ∧
    c≤oneParamCanonicalCoefficientGramDot τ θ x₀}

theorem oneParamCanonicalCoefficientPositiveSet_grammar_dot (d M : ℕ)
    (τ C K c : ℝ) (hτ : 0≤τ) (hC : 0≤C) (hK : 1≤K) (hc : 0<c)
    (hRange : 4*τ<1/(2*K)) (x₀ : Fin M→ℝ) (hx₀ : x₀∈ball (0:Fin M→ℝ) 4) :
    let B := paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C K C K
    let U := ball (0:Fin M→ℝ) 4
    let P := oneParamCanonicalCoefficientPositiveSetDot (d:=d) τ C K c x₀
    IsCompact P ∧ P⊆B ∧
      (∀ θ∈B,c≤oneParamCanonicalCoefficientGramDot τ θ x₀→θ∈P) ∧
      (∀ i j,PaperJointDirectionalAnalyticDot
        (fun θ x=>oneParamCanonicalCoefficientWordMatrixDot τ θ x i j) P U) ∧
      PaperJointDirectionalAnalyticDot (oneParamCanonicalCoefficientGramDot τ) P U ∧
      (∀ θ∈P,c≤oneParamCanonicalCoefficientGramDot τ θ x₀) ∧
      ∀ θ∈P,∃ x∈U,oneParamCanonicalCoefficientGramDot τ θ x≠0 := by
  let Θ := PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ)
  let B := paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C K C K
  let U := ball (0:Fin M→ℝ) 4
  let S : Set Θ := {θ | θ∈B ∧ c≤oneParamCanonicalCoefficientGramDot τ θ x₀}
  let P := oneParamCanonicalCoefficientPositiveSetDot (d:=d) τ C K c x₀
  have hB : IsCompact B := paperWordCoefficientBox_isCompact_dot C K C K
  have hSB : S⊆B := fun θ hθ=>hθ.1
  have hPB : P⊆B := closure_minimal hSB hB.isClosed
  obtain ⟨hEntry,hGram⟩ := oneParamCanonicalCoefficientWord_box_grammar_dot d M τ C K hτ hC hK hRange
  obtain ⟨hPc,hGramP,hPositive⟩ :=
    paperCoefficientGram_closure_positive_dot (oneParamCanonicalCoefficientGramDot τ) B U S
      hB hSB hGram x₀ hx₀ c (fun θ hθ=>hθ.2)
  refine ⟨hPc,hPB,fun θ hθ hRank=>subset_closure (show θ∈S from ⟨hθ,hRank⟩),
    fun i j=>paperJointDirectionalAnalytic_monoParameter_dot (hEntry i j) hPB,hGramP,hPositive,?_⟩
  intro θ hθ
  exact ⟨x₀,hx₀,ne_of_gt (hc.trans_le (hPositive θ hθ))⟩

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)
  (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)

/-- The genuine same-held-frame coefficient array belongs to
the fixed geometric box and its coefficient-generated matrix
equals the literal physical canonical right matrix on the
complete open enlarged cube. The actual inverse identity is
used only at the true physical clock inside the held collar. -/
theorem oneParamHeldFrame_actualCoefficientArray_box_matrix_dot {M : ℕ}
    (s C₀ K₀ τ : ℝ) (hτ : 0<τ) (hτs : 4*τ<s) (hsr : s≤r)
    (hAtoms : ∀ b : Bool,∀ a∈Icc (0:ℝ) 1,
      let U := fun t=>Ring.inverse (D.R t)
      let v := oneParamNormalizedBodyInFrameDot A δ u F
      let A₀ := oneParamContractedAdjointAtomDot D.R U b a
      let w₀ := oneParamContractedRightBodyAtomDot D.R v b a
      (∀ n,‖ordinaryTaylorCoeffDot A₀ n‖≤C₀*K₀^n ∧ ‖ordinaryTaylorCoeffDot w₀ n‖≤C₀*K₀^n) ∧
      ∀ t∈Ioo (-s) s,
        (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A₀)).sum t=A₀ t ∧
        (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w₀)).sum t=w₀ t)
    (b : Fin M→Bool) (rates a : Fin M→ℝ) (ha : ∀ i,a i∈Icc (0:ℝ) 1)
    (hRates : ∀ i,rates i=τ*a i) :
    let U := fun t=>Ring.inverse (D.R t)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
    let d := oneParamWordPointRankDot A δ u
    θ∈paperWordCoefficientBoxDot (Fin M) (Fin d→ℝ) C₀ K₀ C₀ K₀ ∧
    ∀ x∈ball (0:Fin M→ℝ) 4,
      oneParamCanonicalCoefficientWordMatrixDot τ θ x=
        oneParamCanonicalNormalizedRightMatrixDot D.R U v b rates x := by
  let U := fun t=>Ring.inverse (D.R t)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let θ := oneParamCanonicalAtomCoefficientArrayDot D.R U v b a
  have hBox : θ∈paperWordCoefficientBoxDot (Fin M)
      (Fin (oneParamWordPointRankDot A δ u)→ℝ) C₀ K₀ C₀ K₀ := by
    exact ⟨fun i n=>((hAtoms (b i) (a i) (ha i)).1 n).1,
      fun i n=>((hAtoms (b i) (a i) (ha i)).1 n).2⟩
  refine ⟨hBox,?_⟩
  intro x hx
  have hx' := Metric.mem_ball.mp hx
  rw [dist_zero_right] at hx'
  have hArg (i : Fin M) : τ*x i∈Ioo (-s) s := by
    have hi : |x i|≤4 := by
      rw [←Real.norm_eq_abs]
      exact ((norm_le_pi_norm x i).trans_lt hx').le
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left hi hτ.le).trans_lt (by rw [mul_comm τ 4]; exact hτs)
  have hInv (i : Fin M) :
      (U (rates i*x i)).comp (D.R (rates i*x i))=ContinuousLinearMap.id ℝ _ := by
    apply D.inverse_left
    apply abs_lt.mp
    rw [hRates i,show τ*a i*x i=a i*(τ*x i) by ring,abs_mul,abs_of_nonneg (ha i).1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (ha i).2).trans_lt (abs_lt.mpr (hArg i))).trans_le hsr
  exact oneParamCanonicalCoefficientWordMatrix_actual_eq_dot D.R U v b rates a x τ hRates hInv
    (fun i=>((hAtoms (b i) (a i) (ha i)).2 _ (hArg i)).1)
    (fun i=>((hAtoms (b i) (a i) (ha i)).2 _ (hArg i)).2)

end Actual

/-- For real matrices the actual canonical Gram using conjugate
transpose is the same literal coefficient Gram using transpose. -/
theorem oneParamCanonicalCoefficientGram_matrix_eq_dot {d M : ℕ}
    (τ : ℝ) (θ : PaperWordCoefficientArrayDot (Fin M) (Fin d→ℝ))
    (x : Fin M→ℝ) (W : Matrix (Fin d) (Fin M) ℝ)
    (h : oneParamCanonicalCoefficientWordMatrixDot τ θ x=W) :
    oneParamCanonicalCoefficientGramDot τ θ x=(W*Wᴴ).det := by
  unfold oneParamCanonicalCoefficientGramDot
  rw [h,Matrix.conjTranspose_eq_transpose_of_trivial]

#check oneParamCanonicalCoefficientGramDot
#print axioms oneParamCanonicalCoefficientGramDot
#check oneParamCanonicalCoefficientWord_box_grammar_dot
#print axioms oneParamCanonicalCoefficientWord_box_grammar_dot
#check oneParamCanonicalCoefficientPositiveSetDot
#print axioms oneParamCanonicalCoefficientPositiveSetDot
#check oneParamCanonicalCoefficientPositiveSet_grammar_dot
#print axioms oneParamCanonicalCoefficientPositiveSet_grammar_dot
#check oneParamHeldFrame_actualCoefficientArray_box_matrix_dot
#print axioms oneParamHeldFrame_actualCoefficientArray_box_matrix_dot
#check oneParamCanonicalCoefficientGram_matrix_eq_dot
#print axioms oneParamCanonicalCoefficientGram_matrix_eq_dot

end Wigner.Supplement51.Parametric
