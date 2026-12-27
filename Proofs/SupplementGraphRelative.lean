module
public import SupplementGraphArc

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
open Set

theorem cayley_plus_unit {L : Mat d} (hi : IsUnit (1-paperJ d * L).det) :
    IsUnit (cayley L + 1).det := by
  have h₁ : IsUnit (1+1 : Mat d) := by
    have h' : IsUnit ((1:ℝ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using h'.map (algebraMap ℝ (Mat d))
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply isUnit_of_mul_isUnit_right (x := 1-paperJ d * L)
  rw [Matrix.mul_add,cayley,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul,
    Matrix.mul_one,show (1:Mat d) + paperJ d * L + (1 - paperJ d * L) = 1+1 by abel]
  exact h₁

theorem chart_cayley {L : Mat d} (hi : IsUnit (1-paperJ d * L).det) :
    chartLift (cayley L) = physical L := by
  rw [chartLift,cayleyChart_left hi (cayley_plus_unit hi)]

variable {P Q : Mat d} {x y : ℝ}

def relativeAxis (P Q : Mat d) (x y : ℝ) := (coeffC P Q x 0)⁻¹ * coeffC P Q x y

theorem axis_factor (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm)
    (hg : ∀ t ∈ uIcc (0:ℝ) y, good P Q t x)
    (hr : ∀ t ∈ uIcc (0:ℝ) y, IsUnit (relativeAxis P Q x t + 1).det) :
    physical (mix P Q x y) =
      (chartLift (relativeAxis P Q x y)).trans (physical (x • P)) := by
  let S := coeffC P Q x 0
  have hg' := hg 0 left_mem_uIcc
  have hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ := cayley_symplectic (mix_symm hp hq _ _) hg'
  have hu := SymplecticGroup.symplectic_det hs
  have he (t : ℝ) : S * relativeAxis P Q x t = coeffC P Q x t := by
    change S * (S⁻¹ * _) = _
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  have h₀ : relativeAxis P Q x 0 = 1 := Matrix.nonsing_inv_mul _ hu
  have hc (t : ℝ) (ht : t ∈ uIcc (0:ℝ) y) :
      ∀ᶠ v in 𝓝 t, relativeAxis P Q x v ∈ Matrix.symplecticGroup (Fin d) ℝ := by
    have ht' : good Q P x t := by simpa [good,mix,add_comm] using hg t ht
    filter_upwards [good_near ht'] with v hv
    have hv' : good P Q v x := by simpa [good,mix,add_comm] using hv
    exact mul_mem (inv_sympl hs) (cayley_symplectic (mix_symm hp hq _ _) hv')
  have hD (t : ℝ) (ht : t ∈ uIcc (0:ℝ) y) :
      DifferentiableAt ℝ (relativeAxis P Q x) t := by
    have h := (((hasDerivAt_id t).smul_const Q).const_add (x • P)).const_mul (paperJ d)
    have hw := inv_deriv (h.const_sub 1) ((Matrix.isUnit_iff_isUnit_det _).mpr (hg t ht))
    exact ((hw.mul (h.const_add 1)).const_mul S⁻¹).differentiableAt
  have hh (t : ℝ) (ht : t ∈ uIcc (0:ℝ) y) : IsUnit (relativeAxis P Q x t + 1).det ∧
      IsUnit (S * relativeAxis P Q x t + 1).det := by
    rw [he]
    exact ⟨hr t ht,cayley_plus_unit (hg t ht)⟩
  have hl := chart_path hd hs h₀ hc hD hh
  rw [he,coeffC,chart_cayley (hg _ right_mem_uIcc),show chartLift S = physical (x • P) by
    rw [show S = cayley (mix P Q x 0) from rfl,chart_cayley hg']
    simp [mix]] at hl
  exact hl

#print axioms axis_factor
end Flandrin.Graph
