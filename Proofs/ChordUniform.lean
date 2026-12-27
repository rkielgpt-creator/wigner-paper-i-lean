module
public import ChordReference
public import ChordMoment

@[expose] public section

/-!
# From boundary coordinates to uniform power-sum estimates
OUR-ADAPTATION of the planar team's strip.tex at 917b7d15. The neighborhood
and error constant are chosen before the projection and direction.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord
variable {r R : ℝ}

def rims (r R : ℝ) := sphere (0:ℂ) r ∪ sphere 0 R

def diskError (r R ε : ℝ) (X Y : ℂ → ℂ) : Prop :=
  ∀ w ∈ rims r R, ‖X w - diskX w‖ ≤ ε ∧ ‖Y w - diskY w‖ ≤ ε ∧
    ‖deriv X w - deriv diskX w‖ ≤ ε

theorem uniform_power_sums (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ (V : Set ℂ) (K ε₀ : ℝ), IsOpen V ∧ Bornology.IsBounded V ∧
      Complex.ofReal '' Icc (-1) 1 ⊆ V ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ {ε : ℝ}, ε < ε₀ → ∀ {X Y : ℂ → ℂ},
        AnalyticOnNhd ℂ X (rims r R) → AnalyticOnNhd ℂ Y (rims r R) →
        diskError r R ε X Y →
        (∀ x ∈ closure V, ∀ w ∈ rims r R, X w - x ≠ 0) ∧
        (∀ j, DifferentiableOn ℂ (annulusMoment r R X Y j) (closure V)) ∧
        ∀ x ∈ closure V, ‖annulusMoment r R X Y 1 x‖ ≤ K*ε ∧
          ‖annulusMoment r R X Y 2 x - 2*(1-x^2)‖ ≤ K*ε := by
  obtain ⟨V, δ, ho, hb, hi, hδ, roots, gap⟩ := disk_separation hr hr' hR
  have hne (w : ℂ) (hw : w ∈ rims r R) : w ≠ 0 :=
    ring_ne_zero hr (boundary_ring (hr'.trans hR).le hw)
  have hx : AnalyticOnNhd ℂ diskX (rims r R) := by
    intro w hw
    exact (analyticAt_id.add (analyticAt_id.inv (hne w hw))).div_const
  have hy : AnalyticOnNhd ℂ diskY (rims r R) := by
    intro w hw
    exact (analyticAt_id.sub (analyticAt_id.inv (hne w hw))).div_const
  have hk : IsCompact (rims r R) := (isCompact_sphere _ _).union (isCompact_sphere _ _)
  obtain ⟨A, ha⟩ := hk.exists_bound_of_continuousOn hy.continuousOn
  obtain ⟨B, hd⟩ := hk.exists_bound_of_continuousOn hx.deriv.continuousOn
  let M := max 0 (max A B)
  have hM : 0 ≤ M := le_max_left _ _
  have hm (w : ℂ) (hw : w ∈ rims r R) : ‖diskY w‖ ≤ M ∧ ‖deriv diskX w‖ ≤ M :=
    ⟨(ha w hw).trans ((le_max_left A B).trans (le_max_right _ _)),
      (hd w hw).trans ((le_max_right A B).trans (le_max_right _ _))⟩
  have hp := zero_lt_one.trans hR
  refine ⟨V, contourConstant r R M δ, min 1 δ, ho, hb, hi,
    by unfold contourConstant; positivity, by positivity, ?_⟩
  intro ε hε X Y hX hY hclose
  obtain ⟨hε₁,hεδ⟩ := lt_min_iff.mp hε
  have hn (x : ℂ) (hs : x ∈ closure V) (w : ℂ) (hw : w ∈ rims r R) : X w - x ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (projection_gap hεδ.le (hclose w hw).1 (gap x hs w hw)))
  refine ⟨hn, annulusMoment_differentiableOn hr.le hp.le hX.continuousOn
    hY.continuousOn hX.deriv.continuousOn hn, ?_⟩
  intro x hs
  obtain ⟨u,v,hp',hs',h1,h2,h3,h4⟩ := roots x hs
  obtain ⟨e1,e2⟩ := disk_moments hr hp' hs' ⟨h1,h2⟩ ⟨h3,h4⟩
  have bound (j : ℕ) (hj : j = 1 ∨ j = 2) :=
    annulusMoment_close hr.le hp.le hM hδ hε₁.le hεδ.le hX.continuousOn hY.continuousOn
      hX.deriv.continuousOn hx.continuousOn hy.continuousOn hx.deriv.continuousOn hm hclose
      (gap x hs) hj
  simpa only [e1, e2, sub_zero] using And.intro (bound 1 (.inl rfl)) (bound 2 (.inr rfl))

#print axioms uniform_power_sums
end Wigner.Strip.Chord
