module
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Supporting lines from a strictly increasing normal angle

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's strip.tex at 5c22cd01, lines 68-72. During one turn the
projection onto the normal at θ first decreases and then increases back
to its starting value.
-/

open Set Real
namespace Wigner.Strip.Chord

/-- The projection onto the normal at θ reaches its maximum only at θ
modulo a full turn. Any periodic parametrization then returns to its value at θ. -/
theorem normal_maximum_eq {g α : ℝ → ℝ} {θ : ℝ} (hp : Function.Periodic g (2 * Real.pi))
    (ha : StrictMono α) (hper : ∀ x, α (x + 2 * Real.pi) = α x + 2 * Real.pi)
    (hg : ∀ x, ∃ c : ℝ, 0 < c ∧ HasDerivAt g (-c * Real.sin (α x - α θ)) x)
    (y : ℝ) : g y ≤ g θ ∧
      (g y = g θ → ∀ p : ℝ → ℂ, Function.Periodic p (2 * Real.pi) → p y = p θ) := by
  have hd : Differentiable ℝ g := by
    intro x
    obtain ⟨_, _, hx⟩ := hg x
    exact hx.differentiableAt
  have hstrict (z : ℝ) (hl : θ < z) (hr : z < θ + 2 * π) : g z < g θ := by
    rcases le_total (α z - α θ) π with hz | hz
    · have hanti : StrictAntiOn g (Icc θ z) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hd.continuous.continuousOn
        rw [interior_Icc]
        intro x hx
        obtain ⟨c, hc, hdx⟩ := hg x
        rw [hdx.deriv]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc)
          (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (ha hx.1))
            (by linarith only [ha hx.2, hz]))
      exact hanti (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
    · have hmono : StrictMonoOn g (Icc z (θ + 2 * π)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hd.continuous.continuousOn
        rw [interior_Icc]
        intro x hx
        obtain ⟨c, hc, hdx⟩ := hg x
        rw [hdx.deriv, ← sin_sub_two_pi (α x - α θ)]
        refine mul_pos_of_neg_of_neg (neg_neg_of_pos hc)
          (sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
        · linarith only [ha hx.2, hper θ]
        · linarith only [ha hx.1, hz]
      exact (hmono (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr).trans_eq (hp θ)
  constructor
  · obtain ⟨z, ⟨hl, hr⟩, hy⟩ := hp.exists_mem_Ico two_pi_pos y θ
    rw [hy]
    rcases hl.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hstrict z h hr).le
  · intro he p hpp
    have hpair : Function.Periodic (fun x => (g x, p x)) (2 * π) :=
      fun x => Prod.ext (hp x) (hpp x)
    obtain ⟨z, ⟨hl, hr⟩, hy⟩ := hpair.exists_mem_Ico two_pi_pos y θ
    rcases hl.eq_or_lt with rfl | h
    · exact congrArg Prod.snd hy
    · exact ((hstrict z h hr).ne ((congrArg Prod.fst hy).symm.trans he)).elim

/-- The supporting projection at θ is maximal there. -/
theorem normal_maximum {g α : ℝ → ℝ} {θ : ℝ} (hp : Function.Periodic g (2 * Real.pi))
    (ha : StrictMono α) (hper : ∀ x, α (x + 2 * Real.pi) = α x + 2 * Real.pi)
    (hg : ∀ x, ∃ c : ℝ, 0 < c ∧ HasDerivAt g (-c * Real.sin (α x - α θ)) x)
    (y : ℝ) : g y ≤ g θ :=
  (normal_maximum_eq hp ha hper hg y).1

#print axioms normal_maximum_eq
#print axioms normal_maximum

end Wigner.Strip.Chord
