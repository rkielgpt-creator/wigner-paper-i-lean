module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Actual ordered products of conjugated identity loops

For literal differentiable curves in a real normed algebra, the
conjugated left/right body loop has identity value and the actual
conjugated radial tangent as derivative. Ordered noncommutative list
products realize these tangents as separate coordinate columns of one
Fréchet derivative. The conclusion is range inclusion of the span of
the actual columns, also for a proper generated subspace, not an
assumption of ambient full rank.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open scoped Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def conjugatedLeftBodyLoopDot (P U : Aˣ) (f : ℝ → A) (s t : ℝ) : A :=
  (↑P : A) * ((↑(U⁻¹) : A) * f (s+s*t)) * (↑(P⁻¹) : A)

def conjugatedRightBodyLoopDot (P U : Aˣ) (f : ℝ → A) (s t : ℝ) : A :=
  (↑P : A) * (f (s+s*t) * (↑(U⁻¹) : A)) * (↑(P⁻¹) : A)

theorem conjugated_left_body_loop_actual_dot (P U : Aˣ) (f : ℝ → A) {s : ℝ} {d : A}
    (hval : f s = (↑U : A)) (hd : HasDerivAt f d s) :
    conjugatedLeftBodyLoopDot P U f s 0 = 1 ∧
      HasDerivAt (conjugatedLeftBodyLoopDot P U f s)
        ((↑P : A) * ((↑(U⁻¹) : A) * (s • d)) * (↑(P⁻¹) : A)) 0 := by
  constructor
  · simp [conjugatedLeftBodyLoopDot, hval]
  · have ht : HasDerivAt (fun t : ℝ => s+s*t) s 0 :=
      (hasDerivAt_const_mul (x := (0:ℝ)) s).const_add s
    have hf : HasDerivAt (fun t => f (s+s*t)) (s • d) 0 := by
      simpa only [Function.comp_def] using hd.scomp_of_eq 0 ht (by simp : s = s+s*0)
    exact (((hf.const_mul (↑(U⁻¹) : A)).const_mul (↑P : A)).mul_const (↑(P⁻¹) : A))

theorem conjugated_right_body_loop_actual_dot (P U : Aˣ) (f : ℝ → A) {s : ℝ} {d : A}
    (hval : f s = (↑U : A)) (hd : HasDerivAt f d s) :
    conjugatedRightBodyLoopDot P U f s 0 = 1 ∧
      HasDerivAt (conjugatedRightBodyLoopDot P U f s)
        ((↑P : A) * ((s • d) * (↑(U⁻¹) : A)) * (↑(P⁻¹) : A)) 0 := by
  constructor
  · simp [conjugatedRightBodyLoopDot, hval]
  · have ht : HasDerivAt (fun t : ℝ => s+s*t) s 0 :=
      (hasDerivAt_const_mul (x := (0:ℝ)) s).const_add s
    have hf : HasDerivAt (fun t => f (s+s*t)) (s • d) 0 := by
      simpa only [Function.comp_def] using hd.scomp_of_eq 0 ht (by simp : s = s+s*0)
    exact (((hf.mul_const (↑(U⁻¹) : A)).const_mul (↑P : A)).mul_const (↑(P⁻¹) : A))

variable {J : Type*}

def orderedIdentityLoopProductDot (w : List J) (loops : J → ℝ → A) (z : J → ℝ) : A :=
  (w.map (fun i => loops i (z i))).prod

omit [NormedAlgebra ℝ A] in
theorem ordered_identity_loop_product_zero_dot (w : List J) (loops : J → ℝ → A)
    (hzero : ∀ j, loops j 0 = 1) : orderedIdentityLoopProductDot w loops 0 = 1 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change loops j 0 * orderedIdentityLoopProductDot w loops 0 = 1
    rw [hzero, ih, one_mul]

omit [NormedAlgebra ℝ A] in
theorem ordered_identity_loop_product_axis_notmem_dot [DecidableEq J] (w : List J)
    (loops : J → ℝ → A) (hzero : ∀ j, loops j 0 = 1) (i : J) (t : ℝ)
    (hi : i ∉ w) : orderedIdentityLoopProductDot w loops (Pi.single i t) = 1 := by
  revert hi
  induction w with
  | nil =>
    intro _
    rfl
  | cons j w ih =>
    intro hi
    have hji : j ≠ i := by
      intro h
      exact hi (List.mem_cons.mpr (Or.inl h.symm))
    have hiw : i ∉ w := fun h => hi (List.mem_cons_of_mem _ h)
    change loops j ((Pi.single i t : J → ℝ) j) * orderedIdentityLoopProductDot w loops (Pi.single i t) = 1
    rw [Pi.single_eq_of_ne hji, hzero, ih hiw, one_mul]

omit [NormedAlgebra ℝ A] in
/-- On the actual coordinate axis, every other loop is exactly the
identity. No pairwise commutativity of the other possible loop values
is assumed: this is the original ordered list product. -/
theorem ordered_identity_loop_product_axis_dot [DecidableEq J] (w : List J)
    (loops : J → ℝ → A) (hzero : ∀ j, loops j 0 = 1) (i : J) (t : ℝ)
    (hnd : w.Nodup) (hi : i ∈ w) :
    orderedIdentityLoopProductDot w loops (Pi.single i t) = loops i t := by
  revert hnd hi
  induction w with
  | nil =>
    intro _ h
    exact (List.not_mem_nil h).elim
  | cons j w ih =>
    intro hnd hi
    obtain ⟨hjw, hw⟩ := List.nodup_cons.mp hnd
    by_cases hji : j = i
    · subst j
      change loops i ((Pi.single i t : J → ℝ) i) * orderedIdentityLoopProductDot w loops (Pi.single i t) = loops i t
      rw [Pi.single_eq_same, ordered_identity_loop_product_axis_notmem_dot w loops hzero i t hjw, mul_one]
    · have hiw : i ∈ w := by
        rcases List.mem_cons.mp hi with h | h
        · exact (hji h.symm).elim
        · exact h
      change loops j ((Pi.single i t : J → ℝ) j) * orderedIdentityLoopProductDot w loops (Pi.single i t) = loops i t
      rw [Pi.single_eq_of_ne hji, hzero, ih hw hiw, one_mul]

theorem ordered_identity_loop_product_differentiableAt_zero_dot [Fintype J]
    (w : List J) (loops : J → ℝ → A) (hd : ∀ j, DifferentiableAt ℝ (loops j) 0) :
    DifferentiableAt ℝ (orderedIdentityLoopProductDot w loops) 0 := by
  induction w with
  | nil =>
    change DifferentiableAt ℝ (fun _ : J → ℝ => (1 : A)) 0
    exact differentiableAt_const _
  | cons j w ih =>
    have hp : DifferentiableAt ℝ (fun z : J → ℝ => z j) 0 :=
      differentiableAt_apply j (0 : J → ℝ)
    have hh : DifferentiableAt ℝ (fun z : J → ℝ => loops j (z j)) 0 :=
      (hd j).comp (0 : J → ℝ) hp
    change DifferentiableAt ℝ
      (fun z : J → ℝ => loops j (z j) * orderedIdentityLoopProductDot w loops z) 0
    exact hh.mul ih

/-- The Fréchet derivative of the actual ordered product on a coordinate
unit vector is the corresponding literal ordinary loop derivative. -/
theorem ordered_identity_loop_product_fderiv_axis_dot [Fintype J] [DecidableEq J]
    (w : List J) (loops : J → ℝ → A) (d : J → A)
    (hzero : ∀ j, loops j 0 = 1) (hd : ∀ j, HasDerivAt (loops j) (d j) 0)
    (hnd : w.Nodup) (i : J) (hi : i ∈ w) :
    fderiv ℝ (orderedIdentityLoopProductDot w loops) 0 (Pi.single i (1:ℝ)) = d i := by
  have hDiff := ordered_identity_loop_product_differentiableAt_zero_dot w loops
    (fun j => (hd j).differentiableAt)
  have hline : HasDerivAt (fun t : ℝ => t • (Pi.single i (1:ℝ) : J → ℝ))
      (Pi.single i (1:ℝ)) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ) : J → ℝ)
  have hcomp : HasDerivAt (fun t : ℝ =>
      orderedIdentityLoopProductDot w loops (t • Pi.single i (1:ℝ)))
      (fderiv ℝ (orderedIdentityLoopProductDot w loops) 0 (Pi.single i (1:ℝ))) 0 := by
    simpa only [Function.comp_def] using
      hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp : (0 : J → ℝ) = (0:ℝ) • Pi.single i (1:ℝ))
  have haxis (t : ℝ) : t • (Pi.single i (1:ℝ) : J → ℝ) = Pi.single i t := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hji, smul_zero]
  have heq : (fun t : ℝ => orderedIdentityLoopProductDot w loops (t • Pi.single i (1:ℝ))) =
      loops i := by
    funext t
    rw [haxis t]
    exact ordered_identity_loop_product_axis_dot w loops hzero i t hnd hi
  rw [heq] at hcomp
  exact hcomp.deriv.symm.trans (hd i).deriv

/-- The actual selected tangent span is contained in the derivative
range of one ordered product. In particular a full basis of a proper
generated subspace gives that entire subspace in the derivative range. -/
theorem ordered_identity_loop_product_fderiv_span_range_dot [Fintype J] [DecidableEq J]
    (w : List J) (loops : J → ℝ → A) (d : J → A)
    (hzero : ∀ j, loops j 0 = 1) (hd : ∀ j, HasDerivAt (loops j) (d j) 0)
    (hnd : w.Nodup) (hall : ∀ i : J, i ∈ w) :
    Submodule.span ℝ (Set.range d) ≤
      LinearMap.range (fderiv ℝ (orderedIdentityLoopProductDot w loops) 0).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i (1:ℝ),
    ordered_identity_loop_product_fderiv_axis_dot w loops d hzero hd hnd i (hall i)⟩

/-- Literal left-body identity loops for actual differentiable
normed-algebra curves, with actual unit prefixes and inverses. The
selected conjugated body span is realized in the derivative of their
ordered product; neither the ambient algebra nor the tangent space of
a larger group is assumed to have full rank. -/
theorem finite_conjugated_left_body_loops_range_dot [Fintype J] [DecidableEq J]
    (w : List J) (hnd : w.Nodup) (hall : ∀ i : J, i ∈ w)
    (P U : J → Aˣ) (f : J → ℝ → A) (s : J → ℝ) (d : J → A)
    (hval : ∀ i, f i (s i) = (↑(U i) : A)) (hd : ∀ i, HasDerivAt (f i) (d i) (s i)) :
    let loops := fun i => conjugatedLeftBodyLoopDot (P i) (U i) (f i) (s i)
    let tangents := fun i => (↑(P i) : A) * ((↑((U i)⁻¹) : A) * (s i • d i)) * (↑((P i)⁻¹) : A)
    orderedIdentityLoopProductDot w loops 0 = 1 ∧
      DifferentiableAt ℝ (orderedIdentityLoopProductDot w loops) 0 ∧
      Submodule.span ℝ (Set.range tangents) ≤
        LinearMap.range (fderiv ℝ (orderedIdentityLoopProductDot w loops) 0).toLinearMap := by
  let loops := fun i => conjugatedLeftBodyLoopDot (P i) (U i) (f i) (s i)
  let tangents := fun i => (↑(P i) : A) * ((↑((U i)⁻¹) : A) * (s i • d i)) * (↑((P i)⁻¹) : A)
  have hzero : ∀ i, loops i 0 = 1 := fun i =>
    (conjugated_left_body_loop_actual_dot (P i) (U i) (f i) (hval i) (hd i)).1
  have hLoop : ∀ i, HasDerivAt (loops i) (tangents i) 0 := fun i =>
    (conjugated_left_body_loop_actual_dot (P i) (U i) (f i) (hval i) (hd i)).2
  exact ⟨ordered_identity_loop_product_zero_dot w loops hzero,
    ordered_identity_loop_product_differentiableAt_zero_dot w loops (fun i => (hLoop i).differentiableAt),
    ordered_identity_loop_product_fderiv_span_range_dot w loops tangents hzero hLoop hnd hall⟩

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.conjugated_left_body_loop_actual_dot
#print axioms WignerPaperISteinStreet.conjugated_right_body_loop_actual_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_zero_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_axis_notmem_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_axis_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_differentiableAt_zero_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_fderiv_axis_dot
#print axioms WignerPaperISteinStreet.ordered_identity_loop_product_fderiv_span_range_dot
#print axioms WignerPaperISteinStreet.finite_conjugated_left_body_loops_range_dot
