module
public import OpposingLowChartIdentity

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ}

def arena (δ₀ K : ℝ) : Set Inputs :=
  ((Icc 0 δ₀ ×ˢ Icc 0 δ₀) ×ˢ Icc 0 δ₀) ×ˢ auxBox K

theorem arena_compact (δ₀ K : ℝ) : IsCompact (arena δ₀ K) :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod (aux_compact K)

def gBand := {g : ℝ | |g| ∈ Icc (1/2:ℝ) 2}

def Scene (s : Params) (K : ℝ) := s.q ≤ K*s.eta ∧ s.rho ≤ s.eta

structure Domain (e a b c d r δ μ δ₀ K V : ℝ) : Prop where
  panel : Panel a b c d r
  band : Band (shearB e) δ μ
  small : 2*δ₀ ≤ δ
  upper : δ₀ ≤ 1/(8*shearB e)
  pos : 0 < V
  cover : ∀ u ∈ arena δ₀ K, ∀ p ∈ basicBox a b c d,
    atCore u p ∈ reachable (shearB e) V

theorem domain_exists (hp : Panel a b c d r) (e K : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ δ μ δ₀ V, 0 < δ₀ ∧ δ₀ ≤ R ∧ Domain e a b c d r δ μ δ₀ K V := by
  have hs := shear_pos e
  obtain ⟨δ,μ,hb⟩ := band_exists hs
  obtain ⟨u,V,hu,hV,hc⟩ := hp.reachable (zero_lt_one.trans_le hs) K
  let δ₀ := min (min u (δ/2)) (min R (1/(8*shearB e)))
  have h₁ : δ₀ ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ₀ ≤ δ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ₀ ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ₀ ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ₀ :=
    lt_min (lt_min hu (half_pos hb.radius)) (lt_min hR (by positivity))
  refine ⟨δ,μ,δ₀,V,hδ,h₃,hp,hb,by linarith,h₄,hV,?_⟩
  intro v hv p hp'
  have hn : v.1 ∈ Metric.closedBall (0:Size) u := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    simp only [Real.norm_eq_abs,abs_of_nonneg hv.1.1.1.1,abs_of_nonneg hv.1.1.2.1,
      abs_of_nonneg hv.1.2.1]
    exact (max_le (max_le hv.1.1.1.2 hv.1.1.2.2) hv.1.2.2).trans h₁
  exact hc ⟨hn,hv.2,hp'⟩

def weightArg (x : Coordinates) : WeightPoint :=
  (((x.1.1.1.1,x.1.1.2*x.2.2),x.1.2.2.1.1,x.1.2.2.1.2,x.2.2),x.2.1.2.1)

def polarArg (x : Coordinates) : PolarPoint :=
  (((x.1.2.2.1.1,(x.1.1.1.1,x.1.1.2*x.2.2)),x.1.1.1.2,x.1.2.2.2),x.2.1)

namespace Domain

variable (h : Domain e a b c d r δ μ δ₀ K V)
include h

theorem le_one : δ₀ ≤ 1 := by linarith [h.small,h.band.small]

theorem params {s : Params} (hs : Shell δ₀ L s) (hc : Scene s K) : Pars s ∈ arena δ₀ K := by
  have ht := hs.arg_mem h.band h.small h.upper
  exact ⟨⟨⟨⟨hs.q.le,hs.upper⟩,hs.rho.le,hc.2.trans hs.small⟩,hs.eta.le,hs.small⟩,
    ⟨⟨(div_pos hs.q hs.eta).le,(div_le_iff₀ hs.eta).mpr hc.1⟩,(div_pos hs.rho hs.eta).le,
      (div_le_one hs.eta).mpr hc.2⟩,⟨ht.2.1,ht.2.2.1⟩,s.angles⟩

theorem args {u : Inputs} {p : Physical} {g : ℝ} (hu : u ∈ arena δ₀ K)
    (hp : p ∈ basicBox a b c d) (hg : g ∈ gBand) :
    weightArg (u,p,g) ∈ weightSet (shearB e) δ ×ˢ Icc (1/2:ℝ) 2 ∧
    polarBase (polarArg (u,p,g)) ∈ lowResidualDomain (shearB e) := by
  have h₀ := hu.1.1.1
  have h₁ := hu.1.2
  have hq : u.1.1.1 ≤ δ := by linarith [h₀.2,h.small,h.band.radius]
  have ht : |u.1.2*g| ≤ δ := by
    rw [abs_mul,abs_of_nonneg h₁.1,mul_comm]
    exact (mul_le_mul hg.2 h₁.2 h₁.1 (by norm_num)).trans h.small
  have hz := h.panel.box hp
  have hd := disk_mem h₀.1 hq ht
  exact ⟨⟨⟨⟨hd,⟨h₀.1,h₀.2.trans h.upper⟩,mem_univ _⟩,hu.2.2.1.1,hu.2.2.1.2,hg⟩,hp.2.1⟩,
    h.band.domain ⟨hd,hz.2.1⟩⟩

end Domain

end Flandrin.OpposingTemporal.Stationary.Low
