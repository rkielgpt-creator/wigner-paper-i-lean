module
public import ChordContacts

@[expose] public section

/-!
# Reading the analytic moments at real contacts

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex at 5c22cd01, lines 91-115. The estimate is uniform in
the choice of the two contacts, including a stationary double contact.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

def momentAt (η : ℝ) (f : ℂ → ℂ) (t : ℂ) :=
  annulusMoment (Real.exp (-η)) (Real.exp η) (polarX f t) (polarY f t)

def ContactLaw (η : ℝ) (f : ℂ → ℂ) (t : ℂ) : Prop :=
  ∀ {u v x : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 → polarX f t u = x → polarX f t v = x →
    (u = v → deriv (polarX f t) u = 0) →
    ∀ j : ℕ, momentAt η f t j x = polarY f t u ^ j + polarY f t v ^ j

theorem radial_contact_law {σ η s : ℝ} (hη : 0 < η) (hs : σ + η < s) :
    ∃ e : ℝ, 0 < e ∧ ∀ {ε : ℝ} {f : ℂ → ℂ}, 0 ≤ ε → ε < e →
      Function.Periodic f (2 * Real.pi) →
      AnalyticOnNhd ℂ f {z : ℂ | |z.im| < s} →
      (∀ z : ℂ, |z.im| < s → ‖f z - 1‖ ≤ ε) →
      ∀ t : ℂ, |t.im| < σ → ContactLaw η f t := by
  let r := Real.exp (-η)
  let R := Real.exp η
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr hη
  obtain ⟨M,hM,hcoord⟩ := radial_coordinates hs
  have hc := remainderConst_pos hr' hR
  have hR' : 0 < R := zero_lt_one.trans hR
  refine ⟨1 / (remainderConst r R * (2 * R * M)), by positivity, ?_⟩
  intro ε f hε hsmall hp hf he t ht u v x hu hv hxu hxv hd
  have hb : remainderConst r R * (2 * R * (M * ε)) < 1 := by
    rw [lt_div_iff₀ (by positivity), mul_comm] at hsmall
    simpa only [mul_assoc] using hsmall
  have sub : ringRegion r R ⊆ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
    intro w hw
    exact ⟨by simpa using hw.2,mem_closedBall_zero_iff.mp hw.1⟩
  obtain ⟨hx,hy,hest⟩ := hcoord hε hp hf he
  exact contact_moments hr hr' hR
    ((hx.curry_right (x := t)).mono (fun _ hw => ⟨ht,sub hw⟩))
    ((hy.curry_right (x := t)).mono (fun _ hw => ⟨ht,sub hw⟩))
    (fun w hw => (hest t ht w (sub (boundary_ring (hr'.trans hR).le hw))).1)
    hb hu hv hxu hxv hd

#print axioms radial_contact_law
end Wigner.Strip.Chord
