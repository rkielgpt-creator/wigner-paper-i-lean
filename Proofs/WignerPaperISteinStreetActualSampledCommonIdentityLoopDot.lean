module

public import WignerPaperISteinStreetUniformSampledPolynomialRankDot
public import WignerPaperISteinStreetActualNormedAlgebraLoopRangeDot

@[expose] public section
noncomputable section
open Set
open scoped BigOperators Matrix

namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Actual conjugation by a unit, with its exact ordered inverse. -/
def sampledUnitConjugateDot (P : Rˣ) (x : R) : R :=
  (↑P : R) * x * (↑(P⁻¹) : R)

omit [NormedAlgebra ℝ R] in
theorem sampled_unit_conjugate_mul_dot (P Q : Rˣ) (x : R) :
    sampledUnitConjugateDot (P*Q) x =
      sampledUnitConjugateDot P (sampledUnitConjugateDot Q x) := by
  simp [sampledUnitConjugateDot,mul_assoc]

/-- The sampled adjoint of a pure curve is conjugation by its actual
inverse value. The prefix is formed in the same literal order as
the foldr defining an orbit column. -/
def sampledInversePrefixDot {S : Type*} (U : S → Rˣ) (w : List S) : Rˣ :=
  (w.map fun s => (U s)⁻¹).prod

theorem sampled_inverse_prefix_orbit_dot {d : ℕ} {S : Type*}
    (U : S → Rˣ) (a : S → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (C : R →L[ℝ] (Fin d → ℝ)) (H : Submodule ℝ R)
    (hPreserve : ∀ s x, x ∈ H → sampledUnitConjugateDot (U s)⁻¹ x ∈ H)
    (hCoord : ∀ s x, x ∈ H →
      C (sampledUnitConjugateDot (U s)⁻¹ x) = a s (C x))
    (w : List S) (x : R) (hx : x ∈ H) :
    sampledUnitConjugateDot (sampledInversePrefixDot U w) x ∈ H ∧
      C (sampledUnitConjugateDot (sampledInversePrefixDot U w) x) =
        linearOrbitApplyDot (w.map fun s => (a s).toLinearMap) (C x) := by
  induction w with
  | nil =>
    change sampledUnitConjugateDot (1:Rˣ) x ∈ H ∧ C (sampledUnitConjugateDot (1:Rˣ) x) = C x
    simp [sampledUnitConjugateDot,hx]
  | cons s w ih =>
    change sampledUnitConjugateDot ((U s)⁻¹ * sampledInversePrefixDot U w) x ∈ H ∧
      C (sampledUnitConjugateDot ((U s)⁻¹ * sampledInversePrefixDot U w) x) =
        a s (linearOrbitApplyDot (w.map fun r => (a r).toLinearMap) (C x))
    rw [sampled_unit_conjugate_mul_dot]
    exact ⟨hPreserve s _ ih.1,(hCoord s _ ih.1).trans (congrArg (a s) ih.2)⟩

/-- One actual conjugated identity loop for every literal sampled orbit
column. It uses precisely the sample inverse prefix, the sample unit,
and the true shifted original curve with derivative multiplied by s. -/
def sampledColumnLoopDot {d : ℕ} {S T : Type*}
    (U : S → Rˣ) (V : T → Rˣ) (f : T → ℝ → R) (s : T → ℝ)
    (j : SampledOrbitColumnIndexDot d S T) : ℝ → R :=
  conjugatedLeftBodyLoopDot (sampledInversePrefixDot U (List.ofFn j.1.2))
    (V j.2) (f j.2) (s j.2)

def sampledColumnAmbientTangentDot {d : ℕ} {S T : Type*}
    (U : S → Rˣ) (V : T → Rˣ) (s : T → ℝ) (df : T → R)
    (j : SampledOrbitColumnIndexDot d S T) : R :=
  sampledUnitConjugateDot (sampledInversePrefixDot U (List.ofFn j.1.2))
    ((↑((V j.2)⁻¹) : R) * (s j.2 • df j.2))

/-- The common ordered product contains every actual sampled column
loop once. It is identity at zero, not an abstract word with an
assumed derivative. -/
def sampledCommonIdentityLoopWordDot {d : ℕ} {S T : Type*} [Fintype S] [Fintype T]
    (U : S → Rˣ) (V : T → Rˣ) (f : T → ℝ → R) (s : T → ℝ)
    (z : SampledOrbitColumnIndexDot d S T → ℝ) : R :=
  orderedIdentityLoopProductDot (Finset.univ : Finset (SampledOrbitColumnIndexDot d S T)).toList
    (sampledColumnLoopDot U V f s) z

/-- Actual Fréchet derivative of the common ordered identity-loop
product, in every original coordinate axis. Each coordinate is the
genuine differentiated original sample loop. -/
theorem sampled_common_identity_loop_derivatives_dot {d : ℕ} {S T : Type*}
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (U : S → Rˣ) (V : T → Rˣ) (f : T → ℝ → R) (s : T → ℝ) (df : T → R)
    (hValue : ∀ t, f t (s t) = (↑(V t):R))
    (hDeriv : ∀ t, HasDerivAt (f t) (df t) (s t)) :
    let W := sampledCommonIdentityLoopWordDot (d:=d) U V f s
    W 0 = 1 ∧ DifferentiableAt ℝ W 0 ∧
      ∀ j : SampledOrbitColumnIndexDot d S T,
        fderiv ℝ W 0 (Pi.single j (1:ℝ) : SampledOrbitColumnIndexDot d S T → ℝ) =
          sampledColumnAmbientTangentDot U V s df j := by
  classical
  dsimp only
  let w := (Finset.univ : Finset (SampledOrbitColumnIndexDot d S T)).toList
  let loops := sampledColumnLoopDot (d:=d) U V f s
  let tangents := sampledColumnAmbientTangentDot (d:=d) U V s df
  have hZero (j : SampledOrbitColumnIndexDot d S T) : loops j 0 = 1 :=
    (conjugated_left_body_loop_actual_dot (sampledInversePrefixDot U (List.ofFn j.1.2))
      (V j.2) (f j.2) (hValue j.2) (hDeriv j.2)).1
  have hLoop (j : SampledOrbitColumnIndexDot d S T) :
      HasDerivAt (loops j) (tangents j) 0 :=
    (conjugated_left_body_loop_actual_dot (sampledInversePrefixDot U (List.ofFn j.1.2))
      (V j.2) (f j.2) (hValue j.2) (hDeriv j.2)).2
  have hnd : w.Nodup := Finset.nodup_toList _
  have hall : ∀ j : SampledOrbitColumnIndexDot d S T, j ∈ w := by
    intro j
    simp [w]
  exact ⟨ordered_identity_loop_product_zero_dot w loops hZero,
    ordered_identity_loop_product_differentiableAt_zero_dot w loops (fun j => (hLoop j).differentiableAt),
    fun j => ordered_identity_loop_product_fderiv_axis_dot w loops tangents hZero hLoop hnd j (hall j)⟩

/-- The true coordinate columns of the common right logarithmic
derivative at its identity point are precisely the literal finite
sampled orbit columns. The generated submodule alone is used for
actual conjugation invariance. -/
theorem sampled_common_identity_loop_coordinate_columns_dot {d : ℕ} {S T : Type*}
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (p : SampledOrbitDataDot d S T)
    (U : S → Rˣ) (V : T → Rˣ) (f : T → ℝ → R) (s : T → ℝ) (df : T → R)
    (C : R →L[ℝ] (Fin d → ℝ)) (H : Submodule ℝ R)
    (hValue : ∀ t, f t (s t) = (↑(V t):R))
    (hDeriv : ∀ t, HasDerivAt (f t) (df t) (s t))
    (hPreserve : ∀ s x, x ∈ H → sampledUnitConjugateDot (U s)⁻¹ x ∈ H)
    (hCoord : ∀ s x, x ∈ H →
      C (sampledUnitConjugateDot (U s)⁻¹ x) = p.1 s (C x))
    (hBody : ∀ t, (↑((V t)⁻¹):R)*(s t • df t) ∈ H)
    (hBodyCoord : ∀ t, C ((↑((V t)⁻¹):R)*(s t • df t)) = p.2 t) :
    let W := sampledCommonIdentityLoopWordDot (d:=d) U V f s
    W 0 = 1 ∧ DifferentiableAt ℝ W 0 ∧
      ∀ j : SampledOrbitColumnIndexDot d S T,
        C (fderiv ℝ W 0 (Pi.single j (1:ℝ) : SampledOrbitColumnIndexDot d S T → ℝ)) =
          sampledOrbitColumnDot p j := by
  obtain ⟨hZero,hDiff,hD⟩ := sampled_common_identity_loop_derivatives_dot (d:=d)
    U V f s df hValue hDeriv
  refine ⟨hZero,hDiff,?_⟩
  intro j
  rw [hD j]
  change C (sampledUnitConjugateDot (sampledInversePrefixDot U (List.ofFn j.1.2))
    ((↑((V j.2)⁻¹):R)*(s j.2 • df j.2))) =
      linearOrbitApplyDot ((List.ofFn j.1.2).map fun i => (p.1 i).toLinearMap) (p.2 j.2)
  have h := (sampled_inverse_prefix_orbit_dot U p.1 C H hPreserve hCoord
    (List.ofFn j.1.2) ((↑((V j.2)⁻¹):R)*(s j.2 • df j.2)) (hBody j.2)).2
  rw [hBodyCoord j.2] at h
  exact h

/-- No approximate minor selection: the entire common right-log
matrix of these actual derivative directions at the identity point is
exactly the sampled orbit matrix. Consequently its true Gram
determinant is exactly the uniform rank quantity already proved. -/
theorem sampled_common_identity_loop_gram_eq_dot {d : ℕ} {S T : Type*}
    [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T] (p : SampledOrbitDataDot d S T)
    (U : S → Rˣ) (V : T → Rˣ) (f : T → ℝ → R) (s : T → ℝ)
    (C : R →L[ℝ] (Fin d → ℝ))
    (hCols : ∀ j : SampledOrbitColumnIndexDot d S T,
      C (fderiv ℝ (sampledCommonIdentityLoopWordDot (d:=d) U V f s) 0
        (Pi.single j (1:ℝ) : SampledOrbitColumnIndexDot d S T → ℝ)) =
          sampledOrbitColumnDot p j) :
    let M : Matrix (Fin d) (SampledOrbitColumnIndexDot d S T) ℝ :=
      Matrix.of (fun i j => C (fderiv ℝ (sampledCommonIdentityLoopWordDot (d:=d) U V f s) 0
        (Pi.single j (1:ℝ) : SampledOrbitColumnIndexDot d S T → ℝ)) i)
    (M*Mᴴ).det = sampledOrbitGramDetDot p := by
  dsimp only
  have h : (Matrix.of (fun i j => C (fderiv ℝ (sampledCommonIdentityLoopWordDot (d:=d) U V f s) 0
        (Pi.single j (1:ℝ) : SampledOrbitColumnIndexDot d S T → ℝ)) i) :
        Matrix (Fin d) (SampledOrbitColumnIndexDot d S T) ℝ) = sampledOrbitMatrixDot p := by
    ext i j
    exact congrFun (hCols j) i
  exact congrArg (fun M => (M*Mᴴ).det) h

#print axioms sampled_unit_conjugate_mul_dot
#print axioms sampled_inverse_prefix_orbit_dot
#print axioms sampled_common_identity_loop_derivatives_dot
#print axioms sampled_common_identity_loop_coordinate_columns_dot
#print axioms sampled_common_identity_loop_gram_eq_dot

end Wigner.SupplementPV.AnalyticWordControlDot
