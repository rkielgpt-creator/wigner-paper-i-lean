module
public import StripProfilePerturb
public import RateScaling

@[expose] public section

/-! Perturbation of the disk by entire symmetric profiles in the strip norm. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Strip.Generic Wigner.Fock Wigner.Strip.Chord
open scoped Pointwise
variable {s : ℝ} {symm boundary : Prop}

private theorem disk_cos_bound (z : ℂ) :
    ‖Complex.cos z‖ ≤ exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg] at h
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have ha := exp_le_exp.mpr (neg_le_abs z.im)
  have hb := exp_le_exp.mpr (le_abs_self z.im)
  linarith

private theorem entire_perturbation (P : StripProfile s symm boundary) (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, (symm → Even n) → ∀ β d : ℝ,
      |d| * exp (s*n) ≤ δ → ∃ Q : StripProfile s symm boundary,
        (Differentiable ℂ P.F → Differentiable ℂ Q.F) ∧ dist P Q ≤ |d| * exp (s*n) ∧ ∀ t : ℝ, (Q.F t).re = (P.F t).re + d*cos (n*t + β) := by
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
    apply (disk_cos_bound _).trans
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
  refine ⟨Q,fun h => h.add hdiff,?_,fun t => ?_⟩
  · rw [dist_comm]
    change dist Q.restriction P.restriction ≤ _
    apply (BoundedContinuousFunction.dist_le (by positivity : 0 ≤ |d| * exp (s*n))).mpr
    intro z
    rw [dist_eq_norm]
    exact hnorm z z.property
  · change (f t).re = _
    unfold f
    rw [hreal,Complex.add_re,Complex.ofReal_re]


theorem disk_perturbation (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, ∀ hR : 0 < R, ∀ n : ℕ, Even n → ∀ β b : ℝ,
      |b| / R * exp (s*n) ≤ δ → ∃ Q : StripProfile s True True,
        Differentiable ℂ Q.F ∧ dist Q diskProfile ≤ |b| / R * exp (s*n) ∧
        (Q.physicalMask hs hR).r = (fun θ => R + b*cos (n*θ+β)) ∧
        0 ∈ (Q.physicalMask hs hR).K := by
  obtain ⟨δ,hδ,h⟩ := entire_perturbation (diskProfile (symm:=True) (boundary:=True)) hs
  refine ⟨δ,hδ,?_⟩
  intro R hR n hn β b hb
  have hq : |b / R| = |b| / R := by rw [abs_div,abs_of_pos hR]
  obtain ⟨Q,hd,hdist,htrace⟩ := h n (fun _ => hn) β (b/R) (by rwa [hq])
  rw [hq,dist_comm] at hdist
  refine ⟨Q,hd (differentiable_const 1),hdist,?_,?_⟩
  · ext θ
    change R * (Q.F θ).re = _
    rw [htrace]
    simp only [diskProfile,Complex.one_re]
    field_simp
  · have hm := interior_subset (generic_admissible_body hs Q.periodic Q.holomorphic Q.polar).2.2.1
    exact ⟨0,hm,smul_zero R⟩

#print axioms disk_perturbation
end Wigner.Oval.StripProfile
