module
public import OvalJumpInversion
public import OvalStripReflection

@[expose] public section

/-! Quantitative inversion of the normalized squared-radius jump.
The only complex size estimate required is on the inner circle. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Set Filter Topology Complex NormedSpace

variable {q r : ℂ → ℝ} {R η b L δ α A : ℝ} {J : ℂ → ℂ} {w u z : ℂ}

/-- The normalized moment radius corresponding to the original radius. -/
def momentRadius (r : ℂ → ℝ) (u : ℂ) := r u * Real.exp (1 - r u ^ 2)

/-- The periodic extension includes the closed strip and the bound there.
The derivatives are estimated on the original open strip. -/
def StripEstimate (r : ℂ → ℝ) (b L η : ℝ) : Prop :=
  ∃ f : ℂ → ℂ,
    Function.Periodic f (2 * (Real.pi : ℂ)) ∧
    ContinuousOn f {z | |z.im| ≤ b + 1/(8*L)} ∧
    AnalyticOnNhd ℂ f {z | |z.im| < b + 1/(8*L)} ∧
    (∀ x : ℝ, f x = ↑(r (Complex.exp (x * I)))) ∧
    (∀ z : ℂ, |z.im| ≤ b + 1/(8*L) → ‖f z - 1‖ ≤ η) ∧
    ∀ (n : ℕ) (z : ℂ), |z.im| < b →
      ‖iteratedDeriv n (fun w => f w - 1) z‖ ≤ n.factorial * (8*L) ^ n * η

theorem JumpData.strip_estimate (H : JumpData q r R η (b + 1/(8*L)) J)
    (hb : 0 < b) (hL : 0 < L) : StripEstimate r b L η := by
  obtain ⟨f,hp,hc,ha,ht,he⟩ := H.upper_strip
  have hr (x : ℝ) : (starRingEnd ℂ) (f x) = f x := by rw [ht,conj_ofReal]
  have hδ : 0 < 1 / (8 * L) := by positivity
  have hA := angularReflection_analytic_strip (add_pos hb hδ) hc ha hr
  have hP : Function.Periodic (angularReflection f) (2 * (Real.pi : ℂ)) := by
    have h' : Function.Periodic f ↑(2 * Real.pi) := by push_cast; exact hp
    simpa using angularReflection_periodic h'
  refine ⟨angularReflection f,hP,angularReflection_continuous_strip hc hr,hA,
    fun x => by simp [angularReflection,ht],fun _ hz => angularReflection_close he hz,?_⟩
  intro n z hz
  have h := strip_derivatives hδ hA (fun _ hu => angularReflection_close he hu.le) n hz
  rw [one_div, inv_pow, div_inv_eq_mul, mul_right_comm] at h
  exact h

/-- The margin in the radial inversion has a strict inequality even when
the budget bound is attained. -/
theorem inversion_gap (hL : 1 ≤ L) (hη : L * η ≤ Real.exp (-b) / 32) :
    Real.exp (-b - 1/L) + 12 * η < Real.exp (-(b + 1/(8*L))) := by
  let h := 1 / L
  have hL' : 0 < L := by linarith
  have hp : 0 < h := one_div_pos.mpr hL'
  have hu : h ≤ 1 := (div_le_one hL').mpr hL
  have h1 : Real.exp (-h) < 1 - h/2 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    exact lt_of_le_of_lt (by nlinarith) (mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp hp.ne') (show 0 < 1 - h/2 by linarith))
  have h2 : 1 - h/8 ≤ Real.exp (-(h/8)) := by linarith [Real.add_one_le_exp (-(h/8))]
  have he : η ≤ h * (Real.exp (-b)/32) := by
    rw [show h = 1/L from rfl, one_div, inv_mul_eq_div]
    exact (le_div_iff₀' hL').mpr hη
  rw [show -b - 1 / L = -b + -h by rfl, show -(b + 1/(8*L)) = -b + -(h/8) by
    unfold h; ring, Real.exp_add, Real.exp_add]
  linarith [mul_lt_mul_of_pos_left h1 (Real.exp_pos (-b)),
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-b)).le]

private theorem direction_continuous (hq : ContinuousOn q {u | ‖u‖ = 1}) (hw : 0 < ‖w‖) :
    ContinuousAt (fun z : ℂ => q (NormedSpace.normalize z)) w := by
  have hc : ContinuousOn (fun z : ℂ => NormedSpace.normalize z) {z | 0 < ‖z‖} :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (show 0 < ‖z‖ from hz).ne').smul
      continuousOn_id
  exact (hq.comp hc fun z hz => norm_normalize (norm_pos_iff.mp hz)).continuousAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)

/-- The shell geometry used to reduce a frontier bound to a single circle
and the real trace, before constructing the angular map. -/
theorem shell_cases (hR : 0 < R) (hq : ContinuousOn q {u | ‖u‖ = 1})
    (hw : w ∈ closure (shell q R)) :
    R ≤ ‖w‖ ∧ (‖w‖ < q (NormedSpace.normalize w) ∨
      ∃ u : ℂ, ‖u‖ = 1 ∧ w = q u • u) := by
  have ha : R ≤ ‖w‖ := closure_minimal
    (show shell q R ⊆ {z : ℂ | R ≤ ‖z‖} from fun _ hz => hz.1.le)
    (isClosed_le continuous_const continuous_norm) hw
  have hq' := direction_continuous hq (hR.trans_le ha)
  have := mem_closure_iff_nhdsWithin_neBot.mp hw
  have hh : ‖w‖ ≤ q (NormedSpace.normalize w) := le_of_tendsto_of_tendsto
    (b := 𝓝[shell q R] w) continuous_norm.continuousAt.continuousWithinAt
    hq'.continuousWithinAt (eventually_mem_nhdsWithin.mono fun _ hz => hz.2.le)
  refine ⟨ha,hh.lt_or_eq.imp_right fun he => ⟨NormedSpace.normalize w,
    norm_normalize (norm_pos_iff.mp (hR.trans_le ha)),?_⟩⟩
  rw [← he, norm_smul_normalize]

theorem shell_frontier (hR : 0 < R) (hq : ContinuousOn q {u | ‖u‖ = 1})
    (hw : w ∈ frontier (shell q R)) :
    ‖w‖ = R ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ w = q u • u := by
  obtain ⟨ha,hb⟩ := shell_cases hR hq (frontier_subset_closure hw)
  rcases ha.eq_or_lt with he | ht
  · exact .inl he.symm
  rcases hb with hb | hb
  · have hq' := direction_continuous hq (hR.trans ht)
    exact (hw.2 (mem_interior_iff_mem_nhds.mpr
      (inter_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds ht : {x : ℂ | R < ‖x‖} ∈ 𝓝 w)
        (continuous_norm.continuousAt.eventually_lt hq' hb)))).elim
  · exact .inr hb

theorem momentRadius_range (hr : 1 ≤ r u) :
    1 - (r u ^ 2 - 1) ≤ momentRadius r u ∧ momentRadius r u ≤ 1 := by
  unfold momentRadius
  constructor
  · exact le_trans (by linarith [Real.add_one_le_exp (1 - r u ^ 2)] :
      1 - (r u ^ 2 - 1) ≤ Real.exp (1 - r u ^ 2))
      (le_mul_of_one_le_left (Real.exp_pos _).le hr)
  · rw [← neg_sub (r u ^ 2) 1,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (r u ^ 2 - 1)]

theorem momentRadius_continuous (hr : ContinuousOn r {u | ‖u‖ = 1}) :
    ContinuousOn (momentRadius r) {u | ‖u‖ = 1} :=
  hr.mul ((continuousOn_const.sub (hr.pow 2)).rexp)

/-- A real near-disk radius with a controlled squared-radius jump extends to
the wider strip. The jump bound is only needed on the inner circle. -/
theorem near_disk_inversion (hb : 0 < b) (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hsmall : L * η ≤ Real.exp (-b) / 32)
    (hc : ContinuousOn r {u | ‖u‖ = 1})
    (hr : ∀ u, ‖u‖ = 1 → 1 ≤ r u ∧ r u ^ 2 - 1 ≤ η ∧
      r u ^ 2 - 1 ≤ (1 - Real.exp (-b))/2)
    (hJ : DiffContOnCl ℂ J (shell (momentRadius r) (Real.exp (-b - 1/L))))
    (ht : ∀ u, ‖u‖ = 1 → J (momentRadius r u • u) = (r u : ℂ)^2 - 1)
    (hi : ∀ w : ℂ, ‖w‖ = Real.exp (-b - 1/L) → ‖J w‖ ≤ η) :
    StripEstimate r b L η := by
  have hL' : 0 < L := by linarith
  have hd := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)
  have hq := momentRadius_continuous hc
  have hη' : η ≤ 1/4 := by nlinarith
  apply JumpData.strip_estimate (q := momentRadius r) (R := Real.exp (-b - 1/L)) (J := J) _ hb hL'
  refine ⟨Real.exp_pos _,hη,hη',inversion_gap hL hsmall,hq,?_,?_,hJ,ht,?_⟩
  · intro u hu
    obtain ⟨hra,_,hrb⟩ := hr u hu
    obtain ⟨hqa,hqb⟩ := momentRadius_range hra
    have h' : Real.exp (-(b + 1/(8*L))) < Real.exp (-b) :=
      Real.exp_lt_exp.mpr (neg_lt_neg (lt_add_of_pos_right _ (by positivity)))
    exact ⟨by linarith [Real.exp_pos (-b)],hqb,by linarith⟩
  · exact fun u hu => ⟨lt_of_lt_of_le zero_lt_one (hr u hu).1,rfl⟩
  · intro w hw
    rcases shell_frontier (Real.exp_pos _) hq hw with h | ⟨u,hu,rfl⟩
    · exact hi _ h
    obtain ⟨hra,hrb,_⟩ := hr u hu
    rw [ht _ hu, ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith : 0 ≤ r u ^ 2 - 1)]
    exact hrb

#print axioms JumpData.strip_estimate
#print axioms inversion_gap
#print axioms shell_cases
#print axioms shell_frontier
#print axioms momentRadius_range
#print axioms momentRadius_continuous
#print axioms near_disk_inversion

end Wigner.Oval.BoundaryQuotient
