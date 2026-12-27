module
public import PlaneChart
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-!
# Rotation of an unbounded convex set to an upward closed set

Paper I, Theorem 3.1. Normalized points escaping to infinity have a
subsequence converging to a unit recession direction. The rotation
is the same plane rotation used for the physical Wigner covariance.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Topology Metric Wigner.Fock

variable {K : Set ℂ}

/-- A limit of vanishing rescalings of points of the set supplies
a recession direction at every point. -/
theorem recession_of_limit (hk : IsClosed K) (hc : Convex ℝ K)
    {p : ℕ → ℂ} {d : ℕ → ℝ} {v : ℂ}
    (hp : ∀ n, p n ∈ K) (hd : ∀ n, 0 ≤ d n)
    (hd0 : Tendsto d atTop (𝓝 0))
    (hv : Tendsto (fun n => d n • p n) atTop (𝓝 v)) :
    ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • v ∈ K := by
  intro z hz t ht
  have ht0 := hd0.const_mul t
  rw [mul_zero] at ht0
  have hl : Tendsto (fun n => (1-t*d n) • z + t • (d n • p n))
      atTop (𝓝 (z + t • v)) := by
    simpa only [sub_zero,one_smul] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub ht0).smul
        (tendsto_const_nhds (x := z)) |>.add (hv.const_smul t)
  apply hk.mem_of_tendsto hl
  filter_upwards [ht0.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [smul_smul]
  exact hc hz (hp n) (sub_nonneg.mpr hn) (mul_nonneg ht (hd n)) (sub_add_cancel _ _)

/-- A closed unbounded convex subset of the plane admits a unit
recession direction. -/
theorem exists_unit_recession (hk : IsClosed K) (hc : Convex ℝ K)
    (hu : ¬ Bornology.IsBounded K) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → z + t • v ∈ K := by
  rw [isBounded_iff_forall_norm_le] at hu
  push Not at hu
  choose p hp hb using fun n : ℕ => hu (n+1)
  let d := fun n => ‖p n‖⁻¹
  have hn (n) : 0 < ‖p n‖ := lt_trans (by positivity) (hb n)
  have htop : Tendsto (fun n => ‖p n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hb n).le) (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hunit (n) : d n • p n ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hn n)).le]
    exact inv_mul_cancel₀ (hn n).ne'
  obtain ⟨v,hv,j,hj,hl⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq hunit
  refine ⟨v, by simpa [mem_sphere] using hv, ?_⟩
  exact recession_of_limit hk hc (p := p ∘ j) (d := d ∘ j)
    (fun n => hp _) (fun n => (inv_pos.mpr (hn _)).le)
    (htop.inv_tendsto_atTop.comp hj.tendsto_atTop) hl

/-- The inverse image under a physical rotation is vertically upward
closed. The original set may be translated arbitrarily. -/
theorem exists_upward_rotation (hk : IsClosed K) (hc : Convex ℝ K)
    (hu : ¬ Bornology.IsBounded K) :
    ∃ θ : ℝ, ∀ z ∈ planeRotation θ ⁻¹' K, ∀ t : ℝ, 0 ≤ t →
      z + t • Complex.I ∈ planeRotation θ ⁻¹' K := by
  obtain ⟨v,hv,hr⟩ := exists_unit_recession hk hc hu
  let w := v * (-Complex.I)
  let θ := w.arg
  have hw : ‖w‖ = 1 := by simp [w,hv]
  have he : planeRotation θ Complex.I = v := by
    change circleMap 0 1 w.arg * Complex.I = v
    rw [← hw, circleMap_zero_norm_arg]
    simp [w,mul_assoc]
  refine ⟨θ,fun z hz t ht => ?_⟩
  rw [mem_preimage,map_add,map_smul,he]
  exact hr _ hz _ ht

#print axioms exists_unit_recession
#print axioms exists_upward_rotation
end Wigner.NegativeCorrection
