module
public import ShearVacuumUniform
@[expose] public section
/-! Exact dyadic expansion of the odd part, with a second smooth cutoff. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Wigner.SupplementPV Set Filter
open scoped Topology
variable {a r v : ℝ}

def oddRegular (a r v x : ℝ) : ℂ := (inverseBump (x/r)*inverseBump (v*x)*oddPart a x : ℝ)
def oddProfile (a r v : ℝ) (j : ℕ) :=
  profile (scale r j/(scale r j+a)) (v*scale r j)
def partialOdd (a r v : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, ((scale r j : ℂ)⁻¹ * oddProfile a r v j (x / scale r j))

theorem oddProfile_params (ha : 0 < a) (hr : 0 < r) (hv : 0 ≤ v) (hvr : v*r ≤ 1) (j : ℕ) :
    scale r j/(scale r j+a) ∈ Icc (0:ℝ) 1 ∧ v*scale r j ∈ Icc (0:ℝ) 1 := by
  have hs := scale_pos hr j
  exact ⟨⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,
    by positivity,(mul_le_mul_of_nonneg_left (scale_le hr.le j) hv).trans hvr⟩

theorem oddProfile_family :
    ∃ P : ℝ, ∀ a r v : ℝ, 0 < a → 0 < r → 0 ≤ v → v*r ≤ 1 → ∀ j : ℕ,
      LocalBump (oddProfile a r v j) P ∧ (∫ t, oddProfile a r v j t) = 0 ∧
      (∀ t : ℝ, |t| ≤ 1/2 ∨ 2 ≤ |t| → oddProfile a r v j t = 0) := by
  obtain ⟨P,hP⟩ := profile_local
  refine ⟨P, fun a r v ha hr hv hvr j => ?_⟩
  obtain ⟨hu,hw⟩ := oddProfile_params ha hr hv hvr j
  exact ⟨hP _ hu _ hw,profile_cancel _ _,fun _ => profile_support _ _⟩

theorem oddProfile_difference (ha : 0 < a) (hr : 0 < r) (v : ℝ) (j : ℕ) (x : ℝ) :
    (scale r j:ℂ)⁻¹ * oddProfile a r v j (x / scale r j) =
    oddRegular a (scale r j) v x - oddRegular a (scale r (j+1)) v x := by
  have hs := scale_pos hr j
  have hh : scale r (j+1) = scale r j/2 := by unfold scale; rw [pow_succ]; ring
  unfold oddProfile
  rw [profile_scale ha hs]
  have h₀ : v*scale r j*(x/scale r j) = v*x := by field_simp
  rw [h₀,mul_div_cancel₀ _ hs.ne',hh]
  unfold oddRegular annulus
  rw [show x/(scale r j/2) = 2*(x/scale r j) by ring]
  push_cast
  field_simp

theorem partialOdd_formula (ha : 0 < a) (hr : 0 < r) (v : ℝ) (n : ℕ) (x : ℝ) :
    partialOdd a r v n x = oddRegular a r v x - oddRegular a (scale r n) v x := by
  unfold partialOdd
  simp_rw [oddProfile_difference ha hr]
  rw [Finset.sum_range_sub' (fun j => oddRegular a (scale r j) v x)]
  simp [scale]

#print axioms oddProfile_family
#print axioms partialOdd_formula
end Flandrin.InverseCutoff
