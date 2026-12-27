module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Theorem 6.2. The radial parametrization about an arbitrary interior point
has one positive radius per direction and covers the entire frontier. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology

variable {K : Set ℂ} {c z : ℂ}

/-- Every point strictly before a positive endpoint lies in the interior. -/
theorem interior_before_endpoint (hc : Convex ℝ K) (hi : c ∈ interior K)
    {v : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hlt : r < R)
    (hx : c + (R : ℂ) * v ∈ closure K) :
    c + (r : ℂ) * v ∈ interior K := by
  have hR := hr.trans_lt hlt
  have hm := hc.combo_interior_closure_mem_interior hi hx
    (sub_pos.mpr ((div_lt_one hR).mpr hlt)) (div_nonneg hr hR.le)
    (sub_add_cancel (1:ℝ) (r/R))
  have he : (1-r/R) • c + (r/R) • (c + (R:ℂ)*v) = c + (r:ℂ)*v := by
    have hn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    rw [Complex.real_smul,Complex.real_smul]
    push_cast
    field_simp
    ring
  rwa [he] at hm

/-- Compactness gives a last point of the section. Convexity excludes
every smaller nonnegative radius from the frontier. -/
theorem unique_frontier_radius (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : c ∈ interior K) (θ : ℝ) :
    ∃! r : ℝ, 0 < r ∧ c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ frontier K := by
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let f := fun r : ℝ => c + (r:ℂ) * v
  let S := f ⁻¹' K
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ∈ interior K := by simpa [f] using hi
  have hn : S.Nonempty := ⟨0,show f 0 ∈ K from interior_subset h₀⟩
  have hS : IsCompact S := by
    obtain ⟨A,hA⟩ := hk.isBounded.exists_norm_le
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -(A + ‖c‖)) (b := A + ‖c‖))
      (hk.isClosed.preimage hf)
    intro r hr
    have h := (norm_sub_le (f r) c).trans (add_le_add_left (hA _ hr) ‖c‖)
    rw [show f r - c = (r:ℂ) * v from add_sub_cancel_left _ _,norm_mul,
      show ‖v‖ = 1 from Complex.norm_exp_ofReal_mul_I θ,mul_one,
      Complex.norm_real,Real.norm_eq_abs] at h
    exact abs_le.mp h
  have hlt (r : ℝ) (hr : f r ∈ interior K) : r < sSup S := by
    have h : ∀ᶠ t in 𝓝 r, t ∈ S :=
      hf.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hr)
    obtain ⟨t,ht,hrt⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi r))).and
      eventually_mem_nhdsWithin).exists
    exact lt_of_lt_of_le hrt (le_csSup hS.bddAbove ht)
  have he : f (sSup S) ∈ closure K := subset_closure (hS.sSup_mem hn)
  refine ⟨sSup S,⟨hlt 0 h₀,he,fun h => (hlt _ h).false⟩,?_⟩
  rintro r ⟨hr,hx⟩
  have hle : r ≤ sSup S := le_csSup hS.bddAbove (hk.isClosed.closure_subset hx.1)
  exact hle.eq_or_lt.resolve_right fun h => hx.2 (interior_before_endpoint hc hi hr.le h he)

/-- Polar coordinates about the chosen interior point cover the frontier. -/
theorem frontier_polar (hi : c ∈ interior K) (hz : z ∈ frontier K) :
    ∃ (θ r : ℝ), 0 < r ∧ c + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
  have hne : z ≠ c := fun h => hz.2 (h.symm ▸ hi)
  refine ⟨(z-c).arg,‖z-c‖,norm_pos_iff.mpr (sub_ne_zero.mpr hne),?_⟩
  rw [Complex.norm_mul_exp_arg_mul_I,add_sub_cancel]

#print axioms unique_frontier_radius
#print axioms frontier_polar
end Wigner.Oval
