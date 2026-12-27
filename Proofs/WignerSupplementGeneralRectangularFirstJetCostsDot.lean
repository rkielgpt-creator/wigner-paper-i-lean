module
public import WignerSupplementGeneralRectangularRegularizationDot
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Uniform first directional costs of the true rectangular Gram
regularizer from bounded actual column entries and first entry jets.
All polynomial maps are continuous and C¹ on a fixed finite-dimensional
matrix space. Compactness of bounded arrays supplies the constants.
No rank, inverse matrix bound, normalized group limit, or scalar
operator estimate is assumed. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff BigOperators

section Polynomial
variable {n k : ℕ}
abbrev GeneralRectMatrixDot (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ

def generalRectDetPolyDot (X : GeneralRectMatrixDot n k) : ℝ := (X*Xᴴ).det

def generalRectNumEntryDot (X : GeneralRectMatrixDot n k) (b : Fin k) (a : Fin n) : ℝ :=
  (Xᴴ*(X*Xᴴ).adjugate) b a

theorem generalRectEntry_contDiff_dot (a : Fin n) (b : Fin k) :
    ContDiff ℝ 1 (fun X : GeneralRectMatrixDot n k=>X a b) :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k=>ℝ) b).comp
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Fin k→ℝ) a)).contDiff

theorem generalRectDetPoly_contDiff_dot : ContDiff ℝ 1
    (generalRectDetPolyDot : GeneralRectMatrixDot n k→ℝ) :=
  generalRectangularDet_contDiff_dot (fun a b=>generalRectEntry_contDiff_dot a b)

theorem generalRectNumEntry_contDiff_dot (b : Fin k) (a : Fin n) :
    ContDiff ℝ 1 (fun X : GeneralRectMatrixDot n k=>generalRectNumEntryDot X b a) := by
  have hG := generalRectangularGram_entry_contDiff_dot
    (W:=fun X : GeneralRectMatrixDot n k=>X) (fun i l=>generalRectEntry_contDiff_dot i l)
  simp only [generalRectNumEntryDot,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
  exact ContDiff.sum (fun l _ => (generalRectEntry_contDiff_dot l b).mul
    (generalSquareAdj_entry_contDiff_dot hG l a))

/-- The actual adjugate numerator is a finite real linear sum in
the very same normalized velocity u. -/
theorem generalRectNumAction_sum_dot (X : GeneralRectMatrixDot n k) (u : Fin n→ℝ) (b : Fin k) :
    generalRectangularAdjActionDot X u b = ∑ a : Fin n,generalRectNumEntryDot X b a*u a := by
  rw [generalRectangularAdjActionDot, Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  rfl

/-- Bounding the true coordinate numerator by an entrywise
coefficient cap, uniformly for all actual normalized velocities. -/
theorem generalRect_dot_abs_bound_dot (a u : Fin n→ℝ) {C : ℝ} (hC : 0≤C)
    (ha : ∀ i,|a i|≤C) : |∑ i,a i*u i|≤(n:ℝ)*C*‖u‖ := by
  calc
    _ ≤ ∑ i : Fin n,|a i*u i| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.univ) (fun i : Fin n=>a i*u i)
    _ ≤ ∑ i : Fin n,C*‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i)
        (abs_nonneg _) hC
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- Simultaneous uniform bounds for the true Gram determinant
first derivative and all actual numerator matrix entries and
their first derivatives on bounded arrays X,Y. There is no
assumption on the rank of X or on the sign of its determinant. -/
theorem generalRectPoly_bounded_arrays_dot (B : ℝ) (_hB : 0≤B) :
    ∃ C : ℝ, 1≤C ∧
      ∀ X Y : GeneralRectMatrixDot n k, ‖X‖≤B → ‖Y‖≤B →
        |fderiv ℝ generalRectDetPolyDot X Y|≤C ∧
        ∀ b a, |generalRectNumEntryDot X b a|≤C ∧
          |fderiv ℝ (fun X=>generalRectNumEntryDot X b a) X Y|≤C := by
  classical
  let R := Metric.closedBall (0:GeneralRectMatrixDot n k) B
  let S := R×ˢR
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hD : Continuous (fun z : GeneralRectMatrixDot n k×GeneralRectMatrixDot n k =>
      fderiv ℝ generalRectDetPolyDot z.1 z.2) :=
    (((generalRectDetPoly_contDiff_dot (n:=n) (k:=k)).continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd
  obtain ⟨CD,hCD⟩ := hS.exists_bound_of_continuousOn hD.continuousOn
  have hEach (b : Fin k) (a : Fin n) : ∃ C : ℝ,0≤C ∧ ∀ z∈S,
      |generalRectNumEntryDot z.1 b a|≤C ∧
      |fderiv ℝ (fun X=>generalRectNumEntryDot X b a) z.1 z.2|≤C := by
    let F := fun z : GeneralRectMatrixDot n k×GeneralRectMatrixDot n k =>
      (generalRectNumEntryDot z.1 b a,fderiv ℝ (fun X=>generalRectNumEntryDot X b a) z.1 z.2)
    have hN := generalRectNumEntry_contDiff_dot (n:=n) (k:=k) b a
    have hF : Continuous F := (hN.continuous.comp continuous_fst).prodMk
      (((hN.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd)
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    intro z hz
    constructor
    · simpa only [F, Real.norm_eq_abs] using (norm_fst_le (F z)).trans
        ((hC z hz).trans (le_max_right _ _))
    · simpa only [F, Real.norm_eq_abs] using (norm_snd_le (F z)).trans
        ((hC z hz).trans (le_max_right _ _))
  choose CN hCN hN using hEach
  let C := max 1 CD+∑ b : Fin k,∑ a : Fin n,CN b a
  have hs0 : 0≤∑ b : Fin k,∑ a : Fin n,CN b a :=
    Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun a _=>hCN b a))
  have hC : 1≤C := (le_max_left _ _).trans (le_add_of_nonneg_right hs0)
  refine ⟨C,hC,?_⟩
  intro X Y hX hY
  have hz : (X,Y)∈S := ⟨by simpa only [R,Metric.mem_closedBall,dist_zero_right] using hX,
    by simpa only [R,Metric.mem_closedBall,dist_zero_right] using hY⟩
  constructor
  · simpa only [Real.norm_eq_abs] using (hCD (X,Y) hz).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right hs0))
  · intro b a
    have hNC : CN b a≤C := by
      have h₁ : CN b a≤∑ a : Fin n,CN b a :=
        Finset.single_le_sum (fun a _=>hCN b a) (Finset.mem_univ a)
      have h₂ : (∑ a : Fin n,CN b a)≤∑ b : Fin k,∑ a : Fin n,CN b a :=
        Finset.single_le_sum (fun b _=>Finset.sum_nonneg (fun a _=>hCN b a)) (Finset.mem_univ b)
      exact h₁.trans (h₂.trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _))))
    exact ⟨(hN b a (X,Y) hz).1.trans hNC,(hN b a (X,Y) hz).2.trans hNC⟩

end Polynomial

section Family
variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n k : ℕ}

/-- Actual rectangular entries with uniform first scalar direction
jets give exactly the three generic regularizer cost hypotheses.
The direction family is arbitrary, and the output is simultaneous
in all normalized velocities u (hence a moving velocity can vary
freely along the actual path). No scale, profile or test dependence
enters the constant. -/
theorem generalRectangularUniformFirstJet_cost_dot (W : P→E→GeneralRectMatrixDot n k)
    (A : Set P) (S : Set E) (v : Fin k→E) (B : ℝ) (hB : 0≤B)
    (hW : ∀ p a b,ContDiff ℝ 1 (fun x=>W p x a b))
    (h0 : ∀ p∈A, ∀ x∈S, ∀ a b, |W p x a b|≤B)
    (h1 : ∀ p∈A, ∀ x∈S, ∀ a b j,
      |fderiv ℝ (fun x=>W p x a b) x (v j)|≤B) :
    ∃ K : ℝ,1≤K ∧
      ∀ p∈A, ∀ x∈S, ∀ j : Fin k,
        |fderiv ℝ (generalRectangularDetDot (W p)) x (v j)|≤K ∧
        ∀ u : Fin n→ℝ,
          |generalRectangularAdjActionDot (W p x) u j|≤K*‖u‖ ∧
          |fderiv ℝ (fun x=>generalRectangularAdjActionDot (W p x) u j) x (v j)|≤K*‖u‖ := by
  obtain ⟨C,hC,hPoly⟩ := generalRectPoly_bounded_arrays_dot (n:=n) (k:=k) B hB
  let K := C+(n:ℝ)*C
  have hC0 : 0≤C := zero_le_one.trans hC
  have hNC : 0≤(n:ℝ)*C := by positivity
  have hCK : C≤K := le_add_of_nonneg_right hNC
  have hNK : (n:ℝ)*C≤K := le_add_of_nonneg_left hC0
  refine ⟨K,hC.trans hCK,?_⟩
  intro p hp x hx j
  have hw : ContDiff ℝ 1 (W p) := by
    change ContDiff ℝ 1 (fun x a b=>W p x a b)
    exact contDiff_pi.2 (fun a=>contDiff_pi.2 (fun b=>hW p a b))
  have hdw := (hw.differentiable (by norm_num) x).hasFDerivAt
  have hValue : ‖W p x‖≤B := (Matrix.norm_le_iff hB).2
    (fun a b=>by simpa only [Real.norm_eq_abs] using h0 p hp x hx a b)
  have hJet : ‖fderiv ℝ (W p) x (v j)‖≤B := by
    apply (Matrix.norm_le_iff hB).2
    intro a b
    let L : GeneralRectMatrixDot n k→L[ℝ]ℝ :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k=>ℝ) b).comp
        (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>Fin k→ℝ) a)
    have hh := (L.hasFDerivAt.comp x hdw).fderiv
    change fderiv ℝ (fun x=>W p x a b) x = L.comp (fderiv ℝ (W p) x) at hh
    have he := congrArg (fun M : E→L[ℝ]ℝ=>M (v j)) hh
    change fderiv ℝ (fun x=>W p x a b) x (v j)=(fderiv ℝ (W p) x (v j)) a b at he
    rw [←he,Real.norm_eq_abs]
    exact h1 p hp x hx a b j
  obtain ⟨hDet,hNum⟩ := hPoly (W p x) (fderiv ℝ (W p) x (v j)) hValue hJet
  have hDetEq : fderiv ℝ (generalRectangularDetDot (W p)) x (v j) =
      fderiv ℝ generalRectDetPolyDot (W p x) (fderiv ℝ (W p) x (v j)) := by
    change fderiv ℝ (generalRectDetPolyDot ∘ W p) x (v j)=_
    rw [fderiv_comp x ((generalRectDetPoly_contDiff_dot (n:=n) (k:=k)).differentiable
      (by norm_num) _) (hw.differentiable (by norm_num) x),ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨by rw [hDetEq]; exact hDet.trans hCK,?_⟩
  intro u
  have h0' : |generalRectangularAdjActionDot (W p x) u j|≤K*‖u‖ := by
    rw [generalRectNumAction_sum_dot]
    exact (generalRect_dot_abs_bound_dot (fun a=>generalRectNumEntryDot (W p x) j a)
      u hC0 (fun a=>(hNum j a).1)).trans (mul_le_mul_of_nonneg_right hNK (norm_nonneg _))
  refine ⟨h0',?_⟩
  let f := fun a : Fin n => fun y : E => generalRectNumEntryDot (W p y) j a
  have hf (a : Fin n) : DifferentiableAt ℝ (f a) x :=
    (((generalRectNumEntry_contDiff_dot j a).comp hw).differentiable (by norm_num) x)
  have hF1 (a : Fin n) : |fderiv ℝ (f a) x (v j)|≤C := by
    change |fderiv ℝ ((fun X=>generalRectNumEntryDot X j a) ∘ W p) x (v j)|≤C
    rw [fderiv_comp x ((generalRectNumEntry_contDiff_dot j a).differentiable (by norm_num) _)
      (hw.differentiable (by norm_num) x),ContinuousLinearMap.comp_apply]
    exact (hNum j a).2
  have hEq : (fun y=>generalRectangularAdjActionDot (W p y) u j) =
      fun y=>∑ a : Fin n,f a y*u a := by
    funext y
    exact generalRectNumAction_sum_dot (W p y) u j
  rw [hEq,fderiv_fun_sum (fun a _=>(hf a).mul_const (u a))]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  simp_rw [fderiv_mul_const (hf _),FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  have hComm : (∑ a : Fin n,u a*fderiv ℝ (f a) x (v j)) =
      ∑ a : Fin n,fderiv ℝ (f a) x (v j)*u a := by
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  rw [hComm]
  exact (generalRect_dot_abs_bound_dot (fun a=>fderiv ℝ (f a) x (v j))
    u hC0 hF1).trans (mul_le_mul_of_nonneg_right hNK (norm_nonneg _))

end Family

#print axioms generalRectDetPoly_contDiff_dot
#print axioms generalRectNumAction_sum_dot
#print axioms generalRectPoly_bounded_arrays_dot
#print axioms generalRectangularUniformFirstJet_cost_dot

end WignerPaperISteinStreet
