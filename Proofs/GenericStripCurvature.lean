module
public import GenericStripWitness
public import ChordCurvature

@[expose] public section

/-! Account 5. Uniform openness of the two polar inequalities of PR #1,
generic.tex, and their preservation by both signed perturbations. The
Cauchy bounds are PR #4's ChordCauchy and ChordCurvature applied to 1 + G − F. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Metric Wigner.Strip.Chord

/-- A common strict lower bound for the real radius and its polar curvature
numerator. At zero these are exactly the two requirements defining V_s in H_s. -/
def GenericPolarMargin (F : ℂ → ℂ) (c : ℝ) : Prop :=
  let r := fun t : ℝ => (F t).re
  ∀ t : ℝ, c < r t ∧ c < r t ^ 2 + 2 * deriv r t ^ 2 - r t * deriv (deriv r) t

theorem GenericPolarMargin.mono {F : ℂ → ℂ} {b c : ℝ}
    (h : GenericPolarMargin F c) (hbc : b ≤ c) : GenericPolarMargin F b :=
  fun t => ⟨hbc.trans_lt (h t).1, hbc.trans_lt (h t).2⟩

private theorem real_trace_deriv {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}) :
    let r := fun t : ℝ => (F t).re
    Differentiable ℝ r ∧ deriv r = (fun t : ℝ => (deriv F t).re) := by
  intro r
  have ho : IsOpen {z : ℂ | |z.im| < s} := isOpen_lt Complex.continuous_im.abs continuous_const
  have h (t : ℝ) : HasDerivAt r (deriv F t).re t :=
    (hf.differentiableAt (ho.mem_nhds (show (t:ℂ) ∈ {z : ℂ | |z.im| < s} by
      simpa using hs))).hasDerivAt.real_of_complex
  exact ⟨fun t => (h t).differentiableAt, funext fun t => (h t).deriv⟩

theorem generic_trace_smooth {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s}) :
    let r := fun t : ℝ => (F t).re
    Differentiable ℝ r ∧ Differentiable ℝ (deriv r) ∧ Continuous (deriv (deriv r)) := by
  have ha := hf.analyticOnNhd (isOpen_lt Complex.continuous_im.abs continuous_const)
  obtain ⟨h₁,e₁⟩ := real_trace_deriv hs hf
  obtain ⟨h₂,e₂⟩ := real_trace_deriv hs ha.deriv.differentiableOn
  refine ⟨h₁, ?_⟩
  rw [e₁, e₂]
  exact ⟨h₂, generic_trace_continuous hs ha.deriv.deriv.differentiableOn⟩

private def radialJet (r : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (r t, deriv r t, deriv (deriv r) t)

private def polarMinimum (p : ℝ × ℝ × ℝ) : ℝ :=
  min p.1 (p.1 ^ 2 + 2 * p.2.1 ^ 2 - p.1 * p.2.2)

private theorem periodic_deriv {r : ℝ → ℝ} (hp : Function.Periodic r (2*π)) :
    Function.Periodic (deriv r) (2*π) := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => r (x + 2*π)) = r from funext hp]

/-- Compactness of the range of the two-jet over one period gives a common
positive lower bound that persists throughout an open tube about this range. -/
private theorem radial_jet_margin {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hc : GenericPolarMargin F 0) :
    let r := fun t : ℝ => (F t).re
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ t p, dist p (radialJet r t) < ρ → c < polarMinimum p := by
  intro r
  obtain ⟨h₁,h₂,h₃⟩ := generic_trace_smooth hs hf
  have hr : Function.Periodic r (2*π) := generic_trace_periodic hs hp
  have hj : Function.Periodic (radialJet r) (2*π) := by
    intro x
    rw [radialJet, radialJet, hr x, periodic_deriv hr x, periodic_deriv (periodic_deriv hr) x]
  have hK := hj.compact_of_continuous two_pi_pos.ne'
    (h₁.continuous.prodMk (h₂.continuous.prodMk h₃))
  have hm : Continuous polarMinimum := by unfold polarMinimum; fun_prop
  obtain ⟨x,⟨t,rfl⟩,hmin⟩ := hK.exists_isMinOn (range_nonempty _) hm.continuousOn
  have ht : 0 < polarMinimum (radialJet r t) := lt_min (hc t).1 (hc t).2
  let c := polarMinimum (radialJet r t) / 2
  have hsub : range (radialJet r) ⊆ {p | c < polarMinimum p} :=
    fun _ hy => (half_lt_self ht).trans_le (hmin hy)
  obtain ⟨ρ,hρ,hth⟩ := hK.exists_thickening_subset_open (isOpen_lt continuous_const hm) hsub
  exact ⟨c,ρ,half_pos ht,hρ,fun u p h => hth (mem_thickening_iff.mpr
    ⟨radialJet r u,mem_range_self u,h⟩)⟩

private theorem strip_jet_bound {s ε d : ℝ} {F G : ℂ → ℂ}
    (hd : 0 < d) (hgap : d + d < s)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hg : DifferentiableOn ℂ G {z : ℂ | |z.im| < s})
    (he : ∀ z : ℂ, |z.im| < s → ‖G z - F z‖ ≤ ε) (t : ℝ) :
    let r := fun u : ℝ => (F u).re
    let q := fun u : ℝ => (G u).re
    dist (radialJet q t) (radialJet r t) ≤ max ε (max (ε/d) (ε/d/d)) := by
  intro r q
  have hs := (add_pos hd hd).trans hgap
  have ho : IsOpen {z : ℂ | |z.im| < s} := isOpen_lt Complex.continuous_im.abs continuous_const
  let H := G - F
  have hH : DifferentiableOn ℂ H {z : ℂ | |z.im| < s} := hg.sub hf
  have hA := (hH.add_const 1).analyticOnNhd ho
  have hB (z : ℂ) (hz : |z.im| < s) : ‖H z + 1 - 1‖ ≤ ε := by
    rw [add_sub_cancel_right]; exact he z hz
  have h₁ : ‖deriv H t‖ ≤ ε / d := by
    rw [← deriv_add_const 1]
    exact strip_deriv_le hA hB hd (by simpa using (lt_add_of_pos_right d hd).trans hgap)
  have h₂ : ‖deriv (deriv H) t‖ ≤ ε / d / d := by
    rw [← show deriv (fun z => H z + 1) = deriv H from funext fun _ => deriv_add_const 1]
    exact strip_second_deriv_le hA hB hd hgap t
  obtain ⟨hf₁,hf₂,_⟩ := generic_trace_smooth hs hf
  obtain ⟨hg₁,hg₂,_⟩ := generic_trace_smooth hs hg
  have e₁ : deriv q - deriv r = fun u : ℝ => (deriv H u).re := by
    rw [← show deriv (q - r) = deriv q - deriv r from
      funext fun u => deriv_sub (hg₁ u) (hf₁ u)]
    exact (real_trace_deriv hs hH).2
  have e₂ : deriv (deriv q) - deriv (deriv r) = fun u : ℝ => (deriv (deriv H) u).re := by
    rw [← show deriv (deriv q - deriv r) = deriv (deriv q) - deriv (deriv r) from
      funext fun u => deriv_sub (hg₂ u) (hf₂ u), e₁]
    exact (real_trace_deriv hs (hH.analyticOnNhd ho).deriv.differentiableOn).2
  have h₀ := (Complex.abs_re_le_norm (G t - F t)).trans (he t (by simpa using hs))
  simp only [radialJet, Prod.dist_eq, Real.dist_eq]
  refine max_le_max h₀ (max_le_max ?_ ?_)
  · rw [← Pi.sub_apply, e₁]
    exact (Complex.abs_re_le_norm _).trans h₁
  · rw [← Pi.sub_apply, e₂]
    exact (Complex.abs_re_le_norm _).trans h₂

/-- Openness at every positive strip width, with a common positive lower bound
for both inequalities on every nearby holomorphic real trace. -/
theorem generic_polar_open {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hc : GenericPolarMargin F 0) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖G z - F z‖ ≤ ε) → GenericPolarMargin G c := by
  obtain ⟨c,ρ,hc',hρ,hnear⟩ := radial_jet_margin hs hp hf hc
  let d := s/3
  have hd : 0 < d := by unfold d; positivity
  have hgap : d + d < s := by unfold d; linarith
  let ε := min ρ (min (ρ*d) (ρ*d*d)) / 2
  have hmin : ε < min ρ (min (ρ*d) (ρ*d*d)) := half_lt_self (by positivity)
  obtain ⟨h₀,hrest⟩ := lt_min_iff.mp hmin
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hrest
  have hsmall : max ε (max (ε/d) (ε/d/d)) < ρ :=
    max_lt h₀ (max_lt ((div_lt_iff₀ hd).mpr h₁)
      ((div_lt_iff₀ hd).mpr ((div_lt_iff₀ hd).mpr h₂)))
  refine ⟨c,ε,hc',by unfold ε; positivity,?_⟩
  intro G hg he t
  have h := hnear t (radialJet (fun u : ℝ => (G u).re) t)
    ((strip_jet_bound hd hgap hf hg he t).trans_lt hsmall)
  simpa only [polarMinimum, radialJet, lt_min_iff] using h

/-- Simultaneous control throughout the signed amplitude interval. -/
theorem generic_eventual_signed_close (F : ℂ → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, |a| ≤ genericAmplitude k →
      ∀ z : ℂ, |z.im| ≤ log 2 / 2 → ‖genericPerturbation F k a z - F z‖ < ε := by
  filter_upwards [generic_critical_uniform_eventually hε] with k hk a ha z hz
  apply lt_of_le_of_lt _ (hk z hz)
  rw [genericPerturbation, add_sub_cancel_left, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha.trans (le_abs_self _)) (norm_nonneg _)

theorem generic_signed_amplitude_le {k : ℕ} {a : ℝ}
    (ha : a = -genericAmplitude k ∨ a = genericAmplitude k) :
    |a| ≤ genericAmplitude k := by
  have h : 0 ≤ genericAmplitude k := by unfold genericAmplitude; positivity
  rcases ha with rfl | rfl <;> simp [abs_of_nonneg h]

/-- In particular, the two signed modes preserve both strict inequalities at
every real angle for all sufficiently large k. Even if s is larger than the
critical width, it suffices to apply Cauchy estimates in the smaller strip. -/
theorem generic_eventual_polar_margin {s : ℝ} {F : ℂ → ℂ} (hs : 0 < s)
    (hp : ∀ z : ℂ, |z.im| < s → F (z + 2*π) = F z)
    (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < s})
    (hc : GenericPolarMargin F 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∀ a : ℝ, |a| ≤ genericAmplitude k → GenericPolarMargin (genericPerturbation F k a) c := by
  have hs' : 0 < min s (log 2 / 2) :=
    lt_min hs (half_pos (log_pos (by norm_num : (1:ℝ) < 2)))
  have hf' : DifferentiableOn ℂ F {z : ℂ | |z.im| < min s (log 2 / 2)} :=
    hf.mono (fun z hz => (show |z.im| < min s (log 2 / 2) from hz).trans_le (min_le_left _ _))
  obtain ⟨c,ε,hc',hε,hstab⟩ := generic_polar_open hs'
    (fun z hz => hp z (lt_min_iff.mp hz).1) hf' hc
  refine ⟨c,hc',?_⟩
  filter_upwards [generic_eventual_signed_close F hε] with k hk a ha
  exact hstab _ (generic_perturbation_holomorphic hf' k a)
    (fun z hz => (hk a ha z (lt_min_iff.mp hz).2.le).le)

#print axioms generic_trace_smooth
#print axioms generic_polar_open
#print axioms generic_eventual_signed_close
#print axioms generic_eventual_polar_margin

end Wigner.Oval
