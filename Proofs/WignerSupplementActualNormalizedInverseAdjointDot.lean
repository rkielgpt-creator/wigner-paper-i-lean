module
public import WignerSupplementUniformActualTaylorRemainderDot

@[expose] public section

/-! True normalized inverse adjoints on a common smaller
interval, without assuming a uniform ambient matrix inverse
or frame condition number. Uniform derivative control of
the actual adjoint gives a common near-identity ball of
units; finite-dimensional compactness bounds actual inverse
operators there. Higher derivatives follow by differentiating
the actual inverse product A·B=1. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set Metric Ring
open scoped Topology ContDiff BigOperators

variable {P R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [ProperSpace R]

theorem paperUniformNearIdentity_inverse_dot (A : P→ℝ→R) (T : ℝ) (hT : 0<T)
    (h₀ : ∀ p,A p 0=1)
    (hA : ∀ p t, t∈Ioo (-T) T → AnalyticAt ℝ (A p) t)
    (hD : ∃ D : ℝ, 0≤D ∧ ∀ p t, t∈Ioo (-T) T → ‖deriv (A p) t‖≤D) :
    ∃ r M : ℝ, 0<r ∧ r≤T/2 ∧ 0≤M ∧ ∀ p t, |t|≤r →
      IsUnit (A p t) ∧ ‖Ring.inverse (A p t)‖≤M := by
  obtain ⟨D,hD₀,hD'⟩ := hD
  obtain ⟨a,ha,haU⟩ := Metric.mem_nhds_iff.mp
    (Units.isOpen.mem_nhds (show IsUnit (1:R) by exact isUnit_one))
  let K : Set R := closedBall 1 (a/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU (x : R) (hx : x∈K) : IsUnit x := by
    apply haU
    rw [Metric.mem_ball]
    have hh := Metric.mem_closedBall.mp hx
    linarith
  have hI : ContinuousOn (Ring.inverse : R→R) K := by
    intro x hx
    have h := hKU x hx
    have he : AnalyticAt ℝ Ring.inverse x := by
      simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) h.unit)
    exact he.continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hI
  let r := min (T/2) (a/(2*(1+D)))
  have hr : 0<r := lt_min (by positivity) (by positivity)
  have hrT : r≤T/2 := min_le_left _ _
  have hrA : r*(2*(1+D))≤a :=
    (le_div_iff₀ (by positivity : 0<2*(1+D))).mp (min_le_right _ _)
  refine ⟨r,max 0 M,hr,hrT,le_max_left _ _,?_⟩
  intro p t ht
  have hSub (u : ℝ) (hu : u∈Icc (-r) r) : u∈Ioo (-T) T := by
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hzero : (0:ℝ)∈Icc (-r) r := ⟨by linarith,hr.le⟩
  have ht' : t∈Icc (-r) r := abs_le.mp ht
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=A p) (s:=Icc (-r) r)
    (fun u hu => (hA p u (hSub u hu)).differentiableAt)
    (fun u hu => hD' p u (hSub u hu)) (convex_Icc _ _) hzero ht'
  rw [h₀,sub_zero,Real.norm_eq_abs] at hh
  have hMem : A p t∈K := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    calc
      _ ≤ D*|t| := hh
      _ ≤ D*r := mul_le_mul_of_nonneg_left ht hD₀
      _ ≤ a/2 := by nlinarith only [hrA,hr.le]
  exact ⟨hKU _ hMem,(hM _ hMem).trans (le_max_right _ _)⟩

omit [ProperSpace R] in
/-- Uniform derivative bounds of actual inverse curves via
the actual product identity, not a formal inverse sequence.
All derivatives exist on the same open unit interval. -/
theorem paperUniformActualInverse_derivatives_dot (A : P→ℝ→R) (I : Set ℝ) (hI : IsOpen I)
    (hA : ∀ p t, t∈I → AnalyticAt ℝ (A p) t)
    (hU : ∀ p t, t∈I → IsUnit (A p t))
    (hAB : paperUniformDerivativeBoundDot A I)
    (hB₀ : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I → ‖Ring.inverse (A p t)‖≤M) :
    paperUniformDerivativeBoundDot (fun p t=>Ring.inverse (A p t)) I := by
  classical
  let B := fun p t => Ring.inverse (A p t)
  have hBa (p : P) (t : ℝ) (ht : t∈I) : AnalyticAt ℝ (B p) t := by
    have hi : AnalyticAt ℝ Ring.inverse (A p t) := by
      simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) (hU p t ht).unit)
    exact hi.comp (hA p t ht)
  obtain ⟨M₀,hM₀,hB⟩ := hB₀
  choose MA hMA hAJ using hAB
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact ⟨M₀,hM₀,fun p t ht=>by simpa only [iteratedDeriv_zero] using hB p t ht⟩
    | succ n =>
      have hPrev (i : Fin (n+1)) : ∃ M : ℝ, 0≤M ∧ ∀ p t, t∈I →
          ‖iteratedDeriv (i:ℕ) (B p) t‖≤M := ih i i.isLt
      choose MB hMB hBJ using hPrev
      let C := ∑ i∈Finset.range (n+2), MA i
      let D := ∑ i : Fin (n+1), MB i
      have hC : 0≤C := Finset.sum_nonneg (fun i _=>hMA i)
      have hD : 0≤D := Finset.sum_nonneg (fun i _=>hMB i)
      let S := ∑ i∈Finset.range (n+1), ((n+1).choose (i+1):ℝ)*C*D
      have hS : 0≤S := Finset.sum_nonneg (fun i _=>by positivity)
      refine ⟨M₀*S,mul_nonneg hM₀ hS,?_⟩
      intro p t ht
      have he : (fun u=>A p u*B p u) =ᶠ[𝓝 t] (fun _=>1) :=
        Filter.Eventually.mono (show ∀ᶠ u in 𝓝 t, u ∈ I from hI.mem_nhds ht) fun u hu=>Ring.mul_inverse_cancel _ (hU p u hu)
      have hz : iteratedDeriv (n+1) (fun u=>A p u*B p u) t=0 := by
        rw [he.iteratedDeriv_eq (n+1)]
        simp [iteratedDeriv_const]
      rw [iteratedDeriv_fun_mul (hA p t ht).contDiffAt (hBa p t ht).contDiffAt,
        Finset.sum_range_succ'] at hz
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,iteratedDeriv_zero] at hz
      let V := ∑ i∈Finset.range (n+1), ((n+1).choose (i+1):R) *
        iteratedDeriv (i+1) (A p) t * iteratedDeriv ((n+1)-(i+1)) (B p) t
      have hNeg : A p t * iteratedDeriv (n+1) (B p) t= -V := by
        have hh : V + A p t * iteratedDeriv (n+1) (B p) t=0 := hz
        calc
          _ = (V+A p t*iteratedDeriv (n+1) (B p) t)-V := by abel
          _ = -V := by rw [hh,zero_sub]
      have hSolve : iteratedDeriv (n+1) (B p) t= -(B p t*V) := by
        calc
          _ = B p t*(A p t*iteratedDeriv (n+1) (B p) t) := by
            rw [←mul_assoc,Ring.inverse_mul_cancel _ (hU p t ht),one_mul]
          _ = _ := by rw [hNeg,mul_neg]
      have hV : ‖V‖≤S := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i+1∈Finset.range (n+2) := Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hi))
        let k : Fin (n+1) := ⟨(n+1)-(i+1),by omega⟩
        have ha : ‖iteratedDeriv (i+1) (A p) t‖≤C :=
          (hAJ (i+1) p t ht).trans (Finset.single_le_sum (fun j _=>hMA j) hi')
        have hb : ‖iteratedDeriv ((n+1)-(i+1)) (B p) t‖≤D :=
          (hBJ k p t ht).trans (Finset.single_le_sum (fun j _=>hMB j) (Finset.mem_univ k))
        rw [mul_assoc,←nsmul_eq_mul]
        calc
          _ ≤ ((n+1).choose (i+1):ℝ) * ‖iteratedDeriv (i+1) (A p) t *
              iteratedDeriv ((n+1)-(i+1)) (B p) t‖ := norm_nsmul_le
          _ ≤ ((n+1).choose (i+1):ℝ)*(C*D) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) hC)
          _ = _ := by ring
      rw [hSolve,norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul (hB p t ht) hV (norm_nonneg _) hM₀)

#print axioms paperUniformNearIdentity_inverse_dot
#print axioms paperUniformActualInverse_derivatives_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Ring Filter Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- If the true normalized inverse adjoint is a unit, the
opposite actual matrix conjugation preserves G too, and is
exactly its normalized operator inverse. No ambient rank:
the actual inverse normalized coordinate is lifted back into
G via the genuine basis. -/
theorem paperActualBasisAdjoint_inverse_conj_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : ℝ→Mat d) (t : ℝ)
    (hu : IsUnit (Z t))
    (hAd : ∀ v∈G,paperMatrixAdjointDot Z t v∈G)
    (hA : IsUnit (paperActualBasisAdjointDot G b q Z t)) (v : Mat d) (hv : v∈G) :
    Z t*v*(Z t)⁻¹∈G ∧
    paperBasisAmbientCoordinateDot G b q (Z t*v*(Z t)⁻¹) =
      Ring.inverse (paperActualBasisAdjointDot G b q Z t)
        (paperBasisAmbientCoordinateDot G b q v) := by
  let C := paperBasisAmbientCoordinateDot G b q
  let E := paperBasisAmbientEmbeddingDot G b
  let A := paperActualBasisAdjointDot G b q Z t
  let a := Ring.inverse A (C v)
  let w := E a
  have hw : w∈G := (b.equivFun.symm a).property
  have hAw : C (paperMatrixAdjointDot Z t w)=C v := by
    change A a=C v
    have h := congrArg (fun L : (Fin m→ℝ)→L[ℝ] (Fin m→ℝ)=>L (C v)) (Ring.mul_inverse_cancel A hA)
    exact h
  have hConj : paperMatrixAdjointDot Z t w=v := by
    calc
      _ = E (C (paperMatrixAdjointDot Z t w)) :=
        (paperBasisEmbedding_coordinate_mem_dot G b q hq _ (hAd w hw)).symm
      _ = E (C v) := by rw [hAw]
      _ = _ := paperBasisEmbedding_coordinate_mem_dot G b q hq v hv
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he : Z t*v*(Z t)⁻¹=w := by
    rw [←hConj,paperMatrixAdjoint_apply_dot]
    calc
      _ = (Z t*(Z t)⁻¹)*w*(Z t*(Z t)⁻¹) := by noncomm_ring
      _ = w := by rw [Matrix.mul_nonsing_inv _ hd,Matrix.one_mul,Matrix.mul_one]
  refine ⟨he.symm ▸ hw,?_⟩
  rw [he]
  exact paperBasisCoordinate_embedding_dot G b q hq a

#print axioms paperActualBasisAdjoint_inverse_conj_dot
end Flandrin.Graph
