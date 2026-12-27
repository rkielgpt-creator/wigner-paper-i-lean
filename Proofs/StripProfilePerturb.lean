module
public import StripProfileGain

@[expose] public section

/-! Section 8. An arbitrary phase is allowed in the admissible perturbations. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Strip.Generic Wigner.Fock Wigner.Strip.Chord
open scoped Pointwise
variable {s : ℝ} {symm boundary : Prop}

private theorem phase_cos_bound (z : ℂ) :
    ‖Complex.cos z‖ ≤ exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg] at h
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have ha := exp_le_exp.mpr (neg_le_abs z.im)
  have hb := exp_le_exp.mpr (le_abs_self z.im)
  linarith

theorem phase_perturbation (P : StripProfile s symm boundary) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, (symm → Even n) → ∀ β d : ℝ,
      |d| * exp (s*n) ≤ δ → ∃ Q : StripProfile s symm boundary,
        dist P Q ≤ |d| * exp (s*n) ∧ ∀ t : ℝ, (Q.F t).re = (P.F t).re + d*cos (n*t + β) := by
  obtain ⟨c,δ,hc,hδ,hopen⟩ := generic_polar_open hs P.periodic P.holomorphic P.polar
  refine ⟨δ,hδ,?_⟩
  intro n hn β d hd
  let g : ℂ → ℂ := fun z => d * Complex.cos (n*z + β)
  let f := fun z => P.F z + g z
  have hreal (t : ℝ) : g t = ↑(d*cos (n*t + β)) := by
    unfold g
    push_cast
    rfl
  have hdiff : Differentiable ℂ g := by unfold g; fun_prop
  have hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < s} :=
    P.holomorphic.add hdiff.differentiableOn
  have hnorm (z : ℂ) (hz : |z.im| < s) : ‖f z - P.F z‖ ≤ |d| * exp (s*n) := by
    simp only [f,add_sub_cancel_left,g,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (phase_cos_bound _).trans
    refine exp_le_exp.mpr ?_
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,add_zero,abs_mul,Nat.abs_cast]
    rw [mul_comm s]
    exact mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg _)
  have hp : GenericPolarMargin f 0 :=
    (hopen f hf fun z hz => (hnorm z hz).trans hd).mono hc.le
  obtain ⟨M,hM⟩ := P.bounded
  have hb := fun z hz => (norm_le_norm_sub_add (f z) (P.F z)).trans
    (add_le_add (hnorm z hz) (hM z hz))
  have hperiod (z : ℂ) (hz : |z.im| < s) : f (z + 2*π) = f z := by
    unfold f g
    rw [P.periodic z hz,mul_add,add_right_comm (_ * z),Complex.cos_add_nat_mul_two_pi]
  have hhalf (h : symm) (t : ℝ) : f (t + (π:ℂ)) = f t := by
    obtain ⟨j,hj⟩ := hn h
    unfold f g
    rw [P.half h t,mul_add,add_right_comm (_ * _ : ℂ),
      show (n:ℂ) * π = (j:ℂ) * (2*π) by rw [hj]; push_cast; ring,Complex.cos_add_nat_mul_two_pi]
  let Q : StripProfile s symm boundary := ⟨f,⟨_,hb⟩,hperiod,hf,
    fun t => by simp only [f,hreal,Complex.add_im,Complex.ofReal_im,P.real_on_real,add_zero],
    hp,hhalf,fun h => (P.extend h).add hdiff.continuous.continuousOn⟩
  refine ⟨Q,?_,fun t => ?_⟩
  · rw [dist_comm]
    change dist Q.restriction P.restriction ≤ _
    apply (BoundedContinuousFunction.dist_le (by positivity : 0 ≤ |d| * exp (s*n))).mpr
    intro z
    rw [dist_eq_norm]
    exact hnorm z z.property
  · change (f t).re = _
    unfold f
    rw [hreal,Complex.add_re,Complex.ofReal_re]

/-- In physical coordinates the test uses precisely the prescribed dilation. -/
def physicalMask (P : StripProfile s symm boundary) (hs : 0 < s) {R : ℝ} (hR : 0 < R) :
    TestMask where
  K := R • radialBody P.F
  r := fun t => R * (P.F t).re
  compact := (generic_admissible_body hs P.periodic P.holomorphic P.polar).1.smul R
  radial := (generic_admissible_body hs P.periodic P.holomorphic P.polar).2.2.2.1.smul hR
  continuous := continuous_const.mul (generic_trace_continuous hs P.holomorphic)

theorem physicalMask_error (P : StripProfile s symm boundary) (hs : 0 < s)
    {R : ℝ} (hR : 0 < R) : (P.physicalMask hs hR).error = P.excess hs R := rfl

#print axioms phase_perturbation
#print axioms physicalMask_error
end Wigner.Oval.StripProfile

