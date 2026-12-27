module
public import StripProfileRate
public import RateFormula

@[expose] public section

/-! The endpoint of Theorem 5.6. Positive dilations preserve the admissible
strip class. They give exactly the same physical mask after adjusting the
observation radius. The input for the endpoint is the strict-rate example
at each exponent above the crossing. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock Wigner.Strip.Chord
open scoped Pointwise

variable {s a : ℝ} {symm boundary : Prop}

/-- The reference disk in the strip metric. -/
def diskProfile : StripProfile s symm boundary where
  F := fun _ => 1
  bounded := ⟨1,fun _ _ => by simp⟩
  periodic := fun _ _ => rfl
  holomorphic := differentiableOn_const _
  real_on_real := fun _ => rfl
  polar := by simp
  half := fun _ _ => rfl
  extend := fun _ => continuousOn_const

/-- A positive homothety preserves the strict curvature inequality, with the
curvature numerator acquiring the square of the scale factor. -/
def scaleProfile (P : StripProfile s symm boundary) (ha : 0 < a) :
    StripProfile s symm boundary where
  F := fun z => (a:ℂ) * P.F z
  bounded := by
    obtain ⟨M,hM⟩ := P.bounded
    refine ⟨a*M,fun z hz => ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hM z hz) ha.le
  periodic := fun z hz => congrArg ((a:ℂ) * ·) (P.periodic z hz)
  holomorphic := (differentiableOn_const _).mul P.holomorphic
  real_on_real := fun t => by simp [Complex.mul_im,P.real_on_real]
  polar := by
    let r := fun t : ℝ => (P.F t).re
    have he : (fun t : ℝ => ((a:ℂ) * P.F t).re) = fun t => a * r t := by
      ext t
      simp [r,Complex.mul_re]
    dsimp only
    intro t
    have hp : 0 < r t ∧ 0 < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t :=
      P.polar t
    rw [he,deriv_const_mul_field',deriv_const_mul_field',congrFun he t]
    refine ⟨mul_pos ha hp.1,?_⟩
    convert mul_pos (sq_pos_of_pos ha) hp.2 using 1
    ring
  half := fun h t => congrArg ((a:ℂ) * ·) (P.half h t)
  extend := fun h => continuousOn_const.mul (P.extend h)

theorem radialBody_scaleProfile (P : StripProfile s symm boundary) (ha : 0 < a) :
    radialBody (P.scaleProfile ha).F = a • radialBody P.F := by
  have he (θ u : ℝ) : (u:ℂ) * polarPoint (P.scaleProfile ha).F θ =
      a • ((u:ℂ) * polarPoint P.F θ) := by
    simp [polarPoint,scaleProfile,Complex.mul_re,Complex.real_smul]
    ring
  ext z
  constructor
  · rintro ⟨θ,u,hu,rfl⟩
    rw [he]
    exact smul_mem_smul_set ⟨θ,u,hu,rfl⟩
  · rintro ⟨_,⟨θ,u,hu,rfl⟩,rfl⟩
    exact ⟨θ,u,hu,(he θ u).symm⟩

theorem excess_scaleProfile (P : StripProfile s symm boundary) (hs : 0 < s)
    (ha : 0 < a) (R : ℝ) : (P.scaleProfile ha).excess hs (R/a) = P.excess hs R := by
  have he : (R/a) • radialBody (P.scaleProfile ha).F = R • radialBody P.F := by
    rw [radialBody_scaleProfile,← mul_smul,div_mul_cancel₀ _ ha.ne']
  unfold excess
  congr 1

theorem dist_scaleProfile_disk (P : StripProfile s symm boundary)
    (ha : 0 < a) (ha' : a ≤ 1) :
    dist (P.scaleProfile ha) diskProfile ≤ dist P diskProfile + (1-a) := by
  have hb := sub_nonneg.mpr ha'
  apply (BoundedContinuousFunction.dist_le (add_nonneg dist_nonneg hb)).mpr
  intro z
  have h : dist (P.F z) 1 ≤ dist P diskProfile :=
    BoundedContinuousFunction.dist_coe_le_dist (f := P.restriction)
      (g := (diskProfile (s:=s) (symm:=symm) (boundary:=boundary)).restriction) z
  change dist ((a:ℂ)*P.F z) 1 ≤ _
  rw [dist_eq_norm] at h ⊢
  calc
    _ = ‖(a:ℂ) * (P.F z - 1) + ((a:ℂ)-1)‖ := by congr 1; ring
    _ ≤ ‖(a:ℂ) * (P.F z - 1)‖ + ‖(a:ℂ)-1‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
        ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ha'),neg_sub,Complex.ofReal_one]
      exact add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) ha').trans h) _

/-- The strict-rate input to the last paragraph of the proof. Its witnesses
are centrally symmetric, have positive curvature and are entire. -/
def StrictRateExamples (hs : 0 < s) : Prop :=
  ∀ g : ℝ, Rate.gamma s < g → ∀ ε : ℝ, 0 < ε → ∀ M : ℝ,
    ∃ (P : StripProfile s True True) (R : ℝ),
      Differentiable ℂ P.F ∧ dist P diskProfile < ε ∧ M < R ∧
      exp (-g * R^2) < P.excess hs R

/-- At the endpoint the ratio is unbounded in every strip neighborhood,
even with an arbitrary lower cutoff on the observation radius. -/
theorem endpoint_large_ratio (hs : 0 < s) (hc : s ≤ critical)
    (h : StrictRateExamples hs) {ε : ℝ} (hε : 0 < ε) (M C : ℝ) :
    ∃ (P : StripProfile s True True) (R : ℝ),
      Differentiable ℂ P.F ∧ dist P diskProfile < ε ∧ M < R ∧
      C * exp (-Rate.gamma s * R^2) < P.excess hs R := by
  have hg : 0 < Rate.gamma s := by
    rcases hc.eq_or_lt with e | e
    · rw [e,Rate.gamma_critical]
      exact zero_lt_one
    · exact (Rate.gamma_bound hs e).1
  obtain ⟨a,ha',ha1⟩ := exists_between (max_lt zero_lt_one
    (show 1-ε/2 < 1 by linarith))
  obtain ⟨ha,haε⟩ := max_lt_iff.mp ha'
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hpos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hgap : Rate.gamma s < Rate.gamma s / a^2 :=
    (lt_div_iff₀ hpos).mpr (mul_lt_of_lt_one_right hg ha2)
  obtain ⟨g,hg',hg''⟩ := exists_between hgap
  have ht : Tendsto (fun R : ℝ => exp ((Rate.gamma s / a^2 - g) * R^2)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
      (sub_pos.mpr hg''))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop C))
  obtain ⟨P,R,hP,hPd,hR,hE⟩ := h g hg' (ε/2) (half_pos hε) (max N (M*a))
  obtain ⟨hRN,hRM⟩ := max_lt_iff.mp hR
  refine ⟨P.scaleProfile ha,R/a,differentiable_const _ |>.mul hP,
    (P.dist_scaleProfile_disk ha ha1.le).trans_lt (by linarith only [haε,hPd]),
    (lt_div_iff₀ ha).mpr hRM,?_⟩
  rw [excess_scaleProfile]
  apply lt_trans _ hE
  calc
    _ < exp ((Rate.gamma s / a^2 - g) * R^2) * exp (-Rate.gamma s * (R/a)^2) :=
      mul_lt_mul_of_pos_right (hN R hRN.le) (exp_pos _)
    _ = _ := by
      rw [← exp_add]
      congr 1
      rw [div_pow]
      ring

/-- A single sequence realizes failure simultaneously for all rates at
or above the endpoint. Its profiles converge to the disk in the strip norm. -/
theorem endpoint_sequence (hs : 0 < s) (hc : s ≤ critical)
    (h : StrictRateExamples hs) :
    ∃ (P : ℕ → StripProfile s True True) (R : ℕ → ℝ),
      (∀ n, Differentiable ℂ (P n).F ∧ 1 ≤ R n) ∧
      Tendsto P atTop (𝓝 diskProfile) ∧ Tendsto R atTop atTop ∧
      ∀ g, Rate.gamma s ≤ g →
        Tendsto (fun n => (P n).excess hs (R n) / exp (-g * R n ^ 2)) atTop atTop := by
  choose P R hp hd hr he using fun n : ℕ =>
    endpoint_large_ratio hs hc h (show 0 < 1 / ((n:ℝ)+1) by positivity) (n+1) n
  refine ⟨P,R,fun n => ⟨hp n,by linarith [hr n, Nat.cast_nonneg (α:=ℝ) n]⟩,?_,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · exact tendsto_atTop_mono (fun n => by linarith [hr n]) tendsto_natCast_atTop_atTop
  intro g hg
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
  rw [le_div_iff₀ (exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (sq_nonneg _)))
      (Nat.cast_nonneg n)) (he n).le

/-- Even after restricting to centrally symmetric, entire profiles with positive
curvature, no constants in the uniform estimate can work at or above the endpoint. -/
theorem no_uniform_rate_at_or_above (hs : 0 < s) (hc : s ≤ critical)
    (h : StrictRateExamples hs) {g : ℝ} (hg : Rate.gamma s ≤ g) :
    ¬ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ P : StripProfile s True True,
      Differentiable ℂ P.F → dist P diskProfile < ε → ∀ R : ℝ, 1 ≤ R →
      P.excess hs R ≤ C * exp (-g * R^2) := by
  rintro ⟨ε,C,hε,hC,hu⟩
  obtain ⟨P,R,hP,hD,hR,hE⟩ := endpoint_large_ratio hs hc h hε 1 C
  exact hE.not_ge ((hu P hP hD R hR.le).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) (sq_nonneg _))) hC.le))

#print axioms excess_scaleProfile
#print axioms dist_scaleProfile_disk
#print axioms endpoint_large_ratio
#print axioms endpoint_sequence
#print axioms no_uniform_rate_at_or_above
end Wigner.Oval.StripProfile
