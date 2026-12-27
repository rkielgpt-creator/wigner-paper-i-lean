module
public import ChordTrace
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# The filled radial body and its boundary

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's `research/manuscript/planar/strip.tex` at 5c22cd01, lines 3-6
and 112-115. Convexity is an explicit geometric hypothesis for the boundary
argument. Compactness and the inner disk follow from the radius alone.
-/

open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

/-- Fill every ray up to the prescribed polar point. -/
def radialBody (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ θ : ℝ, ∃ u ∈ Icc (0 : ℝ) 1, z = (u : ℂ) * polarPoint f θ}

lemma polarPoint_mem_radialBody (f : ℂ → ℂ) (θ : ℝ) : polarPoint f θ ∈ radialBody f :=
  ⟨θ, 1, right_mem_Icc.mpr zero_le_one, by simp⟩

variable {f : ℂ → ℂ} {c : ℝ} {z : ℂ}

lemma periodic_polarPoint (hp : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (polarPoint f) (2 * Real.pi) := by
  intro θ
  rw [polarPoint, polarPoint, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    hp, periodic_circleMap]

lemma continuous_polarPoint (hf : Continuous (fun t : ℝ => (f t).re)) :
    Continuous (polarPoint f) :=
  (Complex.continuous_ofReal.comp hf).mul (continuous_circleMap 0 1)

theorem isCompact_radialBody (hp : Function.Periodic f (2 * Real.pi))
    (hf : Continuous (fun t : ℝ => (f t).re)) : IsCompact (radialBody f) := by
  have hk := (periodic_polarPoint hp).compact_of_continuous
    (by positivity) (continuous_polarPoint hf)
  let scale := fun p : ℝ × ℂ => (p.1 : ℂ) * p.2
  have he : radialBody f = scale '' (Icc (0 : ℝ) 1 ×ˢ range (polarPoint f)) := by
    ext w
    constructor
    · rintro ⟨θ, u, hu, rfl⟩
      exact ⟨(u, polarPoint f θ), ⟨hu, θ, rfl⟩, rfl⟩
    · rintro ⟨⟨u, x⟩, ⟨hu, θ, hx⟩, rfl⟩
      exact ⟨θ, u, hu, congrArg ((u : ℂ) * ·) hx.symm⟩
  rw [he]
  exact (isCompact_Icc.prod hk).image (by unfold scale; fun_prop)

/-- The radius lower bound supplies a disk, including its center. -/
theorem closedBall_subset_radialBody (hc : 0 < c) (hl : ∀ t : ℝ, c ≤ (f t).re) :
    closedBall (0 : ℂ) c ⊆ radialBody f := by
  intro w hw
  have hr := hc.trans_le (hl w.arg)
  have hw' : ‖w‖ ≤ c := by simpa using hw
  refine ⟨w.arg, ‖w‖ / (f w.arg).re, ⟨div_nonneg (norm_nonneg _) hr.le,
    (div_le_one hr).mpr (hw'.trans (hl w.arg))⟩, ?_⟩
  rw [polarPoint, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne',
    circleMap_zero, Complex.ofReal_one, one_mul, Complex.norm_mul_exp_arg_mul_I]

theorem zero_mem_interior_radialBody (hc : 0 < c) (hl : ∀ t : ℝ, c ≤ (f t).re) :
    (0 : ℂ) ∈ interior (radialBody f) :=
  mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ hc) (closedBall_subset_radialBody hc hl))

/-- Scaling a polar point by any factor in [0,1) takes it into the interior.
Thus a point of the frontier has scale one. -/
theorem exists_polarPoint_of_mem_frontier (hp : Function.Periodic f (2 * Real.pi))
    (hf : Continuous (fun t : ℝ => (f t).re)) (hc : 0 < c) (hl : ∀ t : ℝ, c ≤ (f t).re)
    (hconv : Convex ℝ (radialBody f)) (hz : z ∈ frontier (radialBody f)) :
    ∃ θ : ℝ, polarPoint f θ = z := by
  obtain ⟨θ, u, hu, he⟩ := (isCompact_radialBody hp hf).isClosed.frontier_subset hz
  rcases hu.2.eq_or_lt with h | h
  · exact ⟨θ, by simpa [h] using he.symm⟩
  · exfalso
    apply hz.2
    rw [he]
    simpa only [smul_zero, zero_add, Complex.real_smul] using
      hconv.combo_interior_self_mem_interior (zero_mem_interior_radialBody hc hl)
        (polarPoint_mem_radialBody f θ) (sub_pos.mpr h) hu.1 (sub_add_cancel 1 u)

#print axioms isCompact_radialBody
#print axioms zero_mem_interior_radialBody
#print axioms exists_polarPoint_of_mem_frontier
end Wigner.Strip.Chord
