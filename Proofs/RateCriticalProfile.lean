module
public import RateScaling
public import EndpointStrip
public import PolarShape

@[expose] public section

/-! The critical examples of Theorem 5.6, realized in the exact strip
metric. The input is the spectral inequality for the physical endpoint
masks. Only the even subsequence is needed. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Endpoint
open scoped Pointwise

/-- The Cartesian and radial descriptions agree, including at the origin. -/
theorem critical_radialBody {k : ℕ} (P : StripProfile critical True True)
    (hP : P.F = radiusExt k) : radialBody P.F = shape k := by
  obtain ⟨_,_,hi,hm,_⟩ := generic_admissible_body Rate.crit_pos P.periodic
    P.holomorphic P.polar
  have he (t : ℝ) : (P.F t).re = radius k t := by
    rw [hP,radiusExt_real,Complex.ofReal_re]
  ext z
  change z ∈ radialBody P.F ↔ ‖z‖ ≤ radius k z.arg
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (interior_subset hi) (by rw [norm_zero,← he]; exact hm.1 _)
  have hh := hm.2 z.arg ‖z‖ (norm_pos_iff.mpr hz)
  rw [← he]
  rwa [circleMap_zero,Complex.norm_mul_exp_arg_mul_I] at hh

/-- Even harmonics eventually give entire, centrally symmetric profiles
with strict polar curvature in any critical strip ball. -/
theorem critical_profiles {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Even k →
    ∃ P : StripProfile critical True True,
      P.F = radiusExt k ∧ dist P diskProfile < ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp radiusExt_uniform (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop 1,curvature_small,positive_curvature,hu]
    with k hk hsmall hpos hun
  intro hev
  have hclose (z : ℂ) (hz : |z.im| < critical) : dist (radiusExt k z) 1 ≤ ε/2 := by
    rw [dist_comm]
    exact (hun z hz.le).le
  have hpolar : GenericPolarMargin (radiusExt k) 0 := by
    have he : (fun t : ℝ => (radiusExt k t).re) = radius k := by
      ext t
      rw [radiusExt_real,Complex.ofReal_re]
    unfold GenericPolarMargin
    rw [he]
    exact fun t => ⟨(hpos t).1,curvature_numerator hk hsmall t⟩
  let P : StripProfile critical True True := {
    F := radiusExt k
    bounded := by
      refine ⟨ε/2+1,fun z hz => ?_⟩
      have h := dist_triangle (radiusExt k z) 1 0
      rw [dist_zero_right,dist_zero_right,norm_one] at h
      exact h.trans (add_le_add_left (hclose z hz) _)
    periodic := fun z _ => radiusExt_periodic k z
    holomorphic := (radiusExt_entire k).differentiableOn
    real_on_real := fun t => by rw [radiusExt_real,Complex.ofReal_im]
    polar := hpolar
    half := fun _ t => generic_perturbation_half_period (F:=fun _ => 1) hev
      (amplitude k) t rfl
    extend := fun _ => (radiusExt_entire k).continuous.continuousOn }
  refine ⟨P,rfl,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  exact fun z => hclose z z.property

theorem critical_strictRateExamples
    (hspec : ∀ᶠ k : ℕ in atTop, ∃ hk : IsCompact (shape k),
      exp (-(k:ℝ)) < localizationExcess zero_lt_one (hk.smul (√(k:ℝ)))) :
    StrictRateExamples Rate.crit_pos := by
  intro g hg ε hε M
  rw [Rate.gamma_critical] at hg
  have ht : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ M < √(k:ℝ) ∧
      (∃ hk : IsCompact (shape k),
        exp (-(k:ℝ)) < localizationExcess zero_lt_one (hk.smul (√(k:ℝ)))) ∧
      (Even k → ∃ P : StripProfile critical True True,
        P.F = radiusExt k ∧ dist P diskProfile < ε) :=
    (eventually_ge_atTop 1).and ((ht.eventually (eventually_gt_atTop M)).and
      (hspec.and (critical_profiles hε)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp hev
  obtain ⟨hk,hM,⟨hK,hE⟩,hp⟩ := hn (n+n) (Nat.le_add_right _ _)
  obtain ⟨P,hP,hd⟩ := hp ⟨n,rfl⟩
  refine ⟨P,√((n+n:ℕ):ℝ),(by rw [hP]; exact radiusExt_entire _),hd,hM,?_⟩
  have hpos : 0 < ((n+n:ℕ):ℝ) := by exact_mod_cast hk
  rw [Real.sq_sqrt hpos.le]
  have hlt := exp_lt_exp.mpr (show -g * ((n+n:ℕ):ℝ) < -((n+n:ℕ):ℝ) by
    nlinarith only [hg,hpos])
  refine hlt.trans (hE.trans_eq ?_)
  unfold excess
  have he : √((n+n:ℕ):ℝ) • shape (n+n) = √((n+n:ℕ):ℝ) • radialBody P.F := by
    rw [critical_radialBody P hP]
  congr 1

#print axioms critical_radialBody
#print axioms critical_profiles
#print axioms critical_strictRateExamples
end Wigner.Oval.StripProfile
