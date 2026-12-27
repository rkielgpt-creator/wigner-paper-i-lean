module
public import OpposingLowTools

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {β δ μ η : ℝ}

/-- Use the larger z interval [1/4,3] so the entire dyadic shell [1/2,2]
has an open collar. -/
structure Band (β δ μ : ℝ) : Prop where
  base : 1 ≤ β
  radius : 0 < δ
  small : δ ≤ 1
  lower : 0 < μ
  domain : disk δ ×ˢ times ⊆ normalizedDomain β
  slopes : ∀ p ∈ disk δ ×ˢ times, μ < bandDz (lowA β) p ∧ μ < bandDz (lowC β) p

def timeA (β : ℝ) (p : Plane) (z : ℝ) := lowA β (p,z)
def timeC (β : ℝ) (p : Plane) (z : ℝ) := lowC β (p,z)

theorem band_exists (hb : 1 ≤ β) : ∃ δ μ, Band β δ μ := by
  have hb' := zero_lt_one.trans_le hb
  let m := min (1/8:ℝ) (1/(16*β))
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  let D := {p : BandPoint | p ∈ normalizedDomain β ∧
    m < bandDz (lowA β) p ∧ m < bandDz (lowC β) p}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hn := (normalizedDomain_open β).mem_nhds hp.1
    have ha : ContinuousAt (bandDz (lowA β)) p :=
      (bandDz_continuousOn hb' .lowFirst).continuousAt hn
    have hc : ContinuousAt (bandDz (lowC β)) p :=
      (bandDz_continuousOn hb' .lowSecond).continuousAt hn
    filter_upwards [hn,ha.eventually (lt_mem_nhds hp.2.1),
      hc.eventually (lt_mem_nhds hp.2.2)] with x hx h₁ h₂
    exact ⟨hx,h₁,h₂⟩
  have hh : ∀ z ∈ times, ((0:Plane),z) ∈ D := by
    intro z hz
    have hz' := times_pos hz
    have h₂ : z^2 ≤ 9 := by nlinarith [hz.2]
    have h₃ : 1/(16*β) < 1/(β*z^2) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left h₂ hb'.le,hb']
    have hd := bandDz_base hb' hz'
    refine ⟨normalizedDomain_base hb' hz',?_,?_⟩
    · exact (min_le_left _ _).trans_lt ((by norm_num : (1/8:ℝ) < 1/4).trans_eq hd.1.symm)
    · exact (min_le_right _ _).trans_lt (h₃.trans_eq hd.2.1.symm)
  obtain ⟨r,hr,hd⟩ := tube ho hh
  have hs : disk (min r 1) ×ˢ times ⊆ D :=
    (Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _)) Subset.rfl).trans hd
  exact ⟨min r 1,m,hb,lt_min hr one_pos,min_le_right _ _,hm,fun _ hx => (hs hx).1,
    fun _ hx => (hs hx).2⟩

theorem low_second {p : Plane} {z : ℝ} (hp : (p,z) ∈ normalizedDomain β) :
    deriv (deriv (timeA β p)) z = bandDz (bandDz (lowA β)) (p,z) := by
  apply seconds
  have hm : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  filter_upwards [hm.continuousAt ((normalizedDomain_open β).mem_nhds hp)] with t ht
  exact (lowA_smooth β).contDiffAt ((normalizedDomain_open β).mem_nhds ht)

theorem curvature_tube (hb : 0 < β) (he : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ p ∈ disk δ, ∀ z ∈ times, |deriv (deriv (timeA β p)) z| < η := by
  let D := {p : BandPoint | p ∈ normalizedDomain β ∧ |bandDz (bandDz (lowA β)) p| < η}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hn := (normalizedDomain_open β).mem_nhds hp.1
    have hs := (lowA_smooth β).contDiffAt hn
    have hs' : ContDiffAt ℝ ∞ (bandDz (lowA β)) p :=
      (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
    have hs'' : ContDiffAt ℝ ∞ (bandDz (bandDz (lowA β))) p :=
      (hs'.fderiv_right (by simp)).clm_apply contDiffAt_const
    filter_upwards [hn,hs''.continuousAt.abs.eventually (gt_mem_nhds hp.2)] with x hx h₁
    exact ⟨hx,h₁⟩
  have hh : ∀ z ∈ times, ((0:Plane),z) ∈ D := by
    intro z hz
    have hz' := times_pos hz
    have hn : ((0:Plane),z) ∈ normalizedDomain β := normalizedDomain_base hb hz'
    have heq : deriv (timeA β 0) =ᶠ[𝓝 z] (fun _ => (1/4:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hz'] with t ht
      exact (bandDz_actual hb .lowFirst (normalizedDomain_base hb ht)).deriv.trans
        (bandDz_base hb ht).1
    refine ⟨hn,?_⟩
    rw [← low_second hn,heq.deriv_eq,deriv_const',abs_zero]
    exact he
  obtain ⟨r,hr,hd⟩ := tube ho hh
  refine ⟨r,hr,fun p hp z hz => ?_⟩
  have h := hd (show (p,z) ∈ disk r ×ˢ times from ⟨hp,hz⟩)
  rw [low_second h.1]
  exact h.2

namespace Band

variable (h : Band β δ μ)
include h

theorem alpha : Control times (fun p : ↥(disk δ) => timeA β p) :=
  sections (f:=lowA β) isCompact_Icc (disk_compact δ)
    (fun _ hx => (lowA_smooth β).contDiffAt ((normalizedDomain_open β).mem_nhds (h.domain hx)))
    (fun p => p.property)

theorem gammaC : Control times (fun p : ↥(disk δ) => timeC β p) :=
  sections (f:=lowC β) isCompact_Icc (disk_compact δ)
    (fun _ hx => (lowC_smooth (zero_lt_one.trans_le h.base)).contDiffAt
      ((normalizedDomain_open β).mem_nhds (h.domain hx))) (fun p => p.property)

theorem slopes_actual {p : Plane} (hp : p ∈ disk δ) {z : ℝ} (hz : z ∈ times) :
    μ ≤ deriv (timeA β p) z ∧ μ ≤ deriv (timeC β p) z := by
  have hb := zero_lt_one.trans_le h.base
  have hs := h.slopes (p,z) ⟨hp,hz⟩
  have hn := h.domain (show (p,z) ∈ disk δ ×ˢ times from ⟨hp,hz⟩)
  exact ⟨hs.1.le.trans_eq (bandDz_actual hb .lowFirst hn).deriv.symm,
    hs.2.le.trans_eq (bandDz_actual hb .lowSecond hn).deriv.symm⟩

end Band

end Flandrin.OpposingTemporal.Stationary.Low
