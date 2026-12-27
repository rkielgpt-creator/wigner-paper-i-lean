module
public import OpposingLowScalar

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {e β δ μ : ℝ}

abbrev WeightArgs := Plane × (ℝ × ℝ × ℝ)
abbrev WeightPoint := WeightArgs × ℝ

def weightSet (β δ : ℝ) :=
  (disk δ ∩ (Icc (0:ℝ) (1/(8*β)) ×ˢ univ)) ×ˢ
    (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) (1/8) ×ˢ {g : ℝ | |g| ∈ Icc (1/2:ℝ) 2}))

theorem weight_compact (β δ : ℝ) : IsCompact (weightSet β δ) := by
  have hg : IsCompact {g : ℝ | |g| ∈ Icc (1/2:ℝ) 2} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage continuous_abs)
      (fun _ hg => abs_le.mp hg.2)
  exact ((disk_compact δ).inter_right (isClosed_Icc.prod isClosed_univ)).prod
    (isCompact_Icc.prod (isCompact_Icc.prod hg))

def weightTime (β : ℝ) (p : WeightPoint) := 2*lowRoot β (p.1.1,p.2)
def sFreq (p : WeightPoint) := frequency (p.1.1.1*p.1.2.1) (p.1.1.1*p.2)
def omega (p : WeightPoint) := frequency p.1.2.1 p.2
def weightMix (p : WeightPoint) := mix p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2
def wDelta (e : ℝ) (p : WeightPoint) := delta (shearB e) (sFreq p) (weightTime (shearB e) p)
def wDen (e : ℝ) (p : WeightPoint) :=
  Wigner.Opposing.Tube.denominator e (sFreq p) (weightTime (shearB e) p)

def spectator (e : ℝ) (j : ℕ) (p : WeightPoint) :=
  ((e:ℂ)*Complex.exp 1 * (wDelta e p)^((j:ℂ)/2)) * ((Real.pi:ℂ)*wDen e p)⁻¹
def jacobian (β : ℝ) (p : WeightPoint) :=
  4*(β:ℂ)*(p.2:ℂ) * ((weightTime β p:ℂ))⁻¹ *
    (((4:ℂ)*Real.pi*β*omega p)^2)⁻¹
def reciprocal (p : WeightPoint) := -2*omega p*(weightMix p)⁻¹
def weight (e : ℝ) (j : ℕ) (p : WeightPoint) :=
  spectator e j p * jacobian (shearB e) p * reciprocal p

variable {p : WeightPoint}

theorem weight_time_smooth (hb : Band β δ μ) (hp : p ∈ weightSet β δ ×ˢ Icc (1/2:ℝ) 2) :
    ContDiffAt ℝ ∞ (weightTime β) p ∧ 0 < weightTime β p ∧
    (weightTime β p)^2/4 = 1+β*(p.1.1.1*p.2)^2+2*β*(p.1.1.1*p.2)*p.1.1.2 := by
  have hz : p.2 ∈ times := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hn := hb.domain (show (p.1.1,p.2) ∈ disk δ ×ˢ times from ⟨hp.1.1.1,hz⟩)
  have hs := (lowRoot_smooth β).contDiffAt ((normalizedDomain_open β).mem_nhds hn)
  have ht : ContDiffAt ℝ ∞ (fun x : WeightPoint => (x.1.1,x.2)) p := by fun_prop
  refine ⟨contDiffAt_const.mul (hs.comp (g:=lowRoot β) (f:=fun x : WeightPoint => (x.1.1,x.2)) p ht),mul_pos (by norm_num) (sqrt_pos.mpr hn.2.1),?_⟩
  unfold weightTime lowRoot
  rw [mul_pow,Real.sq_sqrt hn.2.1.le]
  unfold lowRad
  ring

theorem weight_positive (hb : Band (shearB e) δ μ)
    (hp : p ∈ weightSet (shearB e) δ ×ˢ Icc (1/2:ℝ) 2) :
    0 < (wDelta e p).re ∧ 0 < (wDen e p).re := by
  have hg : |p.1.1.2| ≤ 1 := by
    have h₁ := Metric.mem_closedBall.mp hp.1.1.1
    rw [dist_zero_right,Prod.norm_def] at h₁
    rw [← Real.norm_eq_abs]
    exact (le_max_right _ _).trans (h₁.trans hb.small)
  exact principal (mul_nonneg hp.1.1.2.1.1 hp.1.2.1.1)
    (weight_time_smooth hb hp).2.2 (detune_small hb.base hp.1.1.2.1.1 hp.1.1.2.1.2 hp.2 hg)

end Flandrin.OpposingTemporal.Stationary.Low
