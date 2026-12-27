module
public import CompareChart

@[expose] public section

/-! The Cayley-chart body coefficient of a symplectic path
S' = S X is the constant matrix J X / 2. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Matrix Wigner.SupplementPV
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {L D X : Mat d}

def lieQuadratic (X : Mat d) := (1/2:ℝ) • (paperJ d * X)

theorem body_lieQuadratic (hs : L.IsSymm) (hi : IsUnit (1-paperJ d * L).det)
    (h : let R := (1-paperJ d * L)⁻¹
         R * (paperJ d * D) * R + R * (paperJ d * D) * R = cayley L * X) :
    body D L = lieQuadratic X := by
  let J := paperJ d
  let R := (1-J*L)⁻¹
  let T := (1+J*L)⁻¹
  have hR : (1-J*L)*R = 1 := Matrix.mul_nonsing_inv _ hi
  have ht : IsUnit (1+J*L).det := by
    unfold J
    rw [←cayley_det_sign hs]
    exact hi
  have hT : T*(1+J*L) = 1 := Matrix.nonsing_inv_mul _ ht
  have hV : Rᵀ*(1+L*J) = 1 := by
    have hj : Jᵀ = -J := by simp [J,paperJ_eq,Matrix.J_transpose]
    have hv := congrArg Matrix.transpose hR
    rwa [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_mul,hs.eq,hj,Matrix.mul_neg,sub_neg_eq_add] at hv
  have h₁ : T*(1-J*L)*cayley L = 1 := by
    change T*(1-J*L)*(R*(1+J*L)) = 1
    rw [←Matrix.mul_assoc,Matrix.mul_assoc T,hR,Matrix.mul_one,hT]
  have h₂ := cayley_body_derivative_algebra_dot (J*L) (J*D) R T hR
  change R*(J*D)*R + R*(J*D)*R = cayley L * X at h
  rw [h,←Matrix.mul_assoc,h₁,Matrix.one_mul] at h₂
  have h₃ : J * (T*(J*D)*R) = body D L := by
    have ha := cayley_generator_symmetric_formula_dot J L D R T Rᵀ
      (paperJ_sq d) (Matrix.mul_nonsing_inv _ ht) hV rfl
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc T,←Matrix.mul_assoc,
      ←Matrix.mul_assoc,ha]
    unfold body R J
    rw [Matrix.neg_mul,Matrix.neg_mul]
  change body D L = (1/2:ℝ) • (J*X)
  rw [h₂,Matrix.mul_add,h₃,smul_add,←add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem chart_body {S : ℝ → Mat d} {t : ℝ}
    (hS : HasDerivAt S (S t * X) t)
    (hs : S t ∈ Matrix.symplecticGroup (Fin d) ℝ) (hi : IsUnit (S t + 1).det) :
    ∃ D, HasDerivAt (fun u => cayleyChart (S u)) D t ∧
      body D (cayleyChart (S t)) = lieQuadratic X := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr hi
  have h₁ := ((hS.sub_const 1).const_mul (-paperJ d)).mul (inv_deriv (hS.add_const 1) hu)
  let f := fun u => cayleyChart (S u)
  have h₂ : HasDerivAt f (deriv f t) t := h₁.differentiableAt.hasDerivAt
  refine ⟨_,h₂,body_lieQuadratic (cayleyChart_symmetric hi hs) (cayleyChart_regular hi) ?_⟩
  have h₃ := cayley_hasDerivAt_dot (fun u => paperJ d * f u) t _
    (h₂.const_mul _) ((Matrix.isUnit_iff_isUnit_det _).mpr (cayleyChart_regular hi))
  simp only [←Matrix.nonsing_inv_eq_ringInverse] at h₃
  have he : (fun u => cayley (f u)) =ᶠ[𝓝 t] S := by
    have ht : ∀ᶠ u in 𝓝 t, IsUnit (S u + 1) :=
      (hS.add_const 1).continuousAt.eventually (Units.isOpen.eventually_mem hu)
    filter_upwards [ht] with u hu' using
      cayleyChart_right ((Matrix.isUnit_iff_isUnit_det _).mp hu')
  rw [cayleyChart_right hi]
  exact h₃.unique (hS.congr_of_eventuallyEq he)

#print axioms body_lieQuadratic
#print axioms chart_body
end Flandrin.Graph
