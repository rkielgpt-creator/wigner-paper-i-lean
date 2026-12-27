module
public import OpposingLowSmooth

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {e β δ μ L : ℝ} {s : Params}

/-- Dyadic low-shell inequalities, with L the lower detuning cutoff.
The endpoints for g account for either sign. -/
structure Shell (δ L : ℝ) (s : Params) : Prop where
  big : 1 ≤ L
  R : 1 ≤ s.R
  q : 0 < s.q
  upper : s.q ≤ δ
  eta : 0 < s.eta
  small : s.eta ≤ δ
  inner : L*(1/s.R) ≤ s.q*s.eta
  g : |s.g| ∈ Icc (1/2:ℝ) 2
  rho : 0 < s.rho
  rho_le : s.rho ≤ 1

def Params.args (s : Params) : WeightArgs := (s.freq,(1/s.R)/s.q,(1/s.R)/s.eta,s.g)
def Params.weight (s : Params) (e : ℝ) (j : ℕ) (z : ℝ) := Low.weight e j (s.args,z)

namespace Shell

variable (h : Shell δ L s)
include h

theorem lower : 1/s.R ≤ s.q*s.eta :=
  (le_mul_of_one_le_left (one_div_pos.mpr (zero_lt_one.trans_le h.R)).le h.big).trans h.inner

theorem valid (hd : δ ≤ 1) : Valid (2*δ) s := by
  have hx := h.q.trans_le h.upper
  refine ⟨h.R,h.lower.trans (mul_le_of_le_one_right h.q.le (h.small.trans hd)),by linarith [h.upper],
    ?_,h.rho,h.rho_le⟩
  rw [Params.detune,abs_mul,abs_of_pos h.eta,mul_comm]
  exact mul_le_mul h.g.2 h.small h.eta.le (by norm_num)

theorem arg_mem {ν : ℝ} (hb : Band β μ ν) (h₁ : 2*δ ≤ μ) (h₂ : δ ≤ 1/(8*β)) :
    s.args ∈ weightSet β μ := by
  have hδ : δ ≤ 1 := by linarith [hb.small]
  have hv := h.valid hδ
  have ha := (hv.jet_point (z:=1) (by constructor <;> norm_num)).1
  have h₀ := one_div_pos.mpr (zero_lt_one.trans_le h.R)
  have hq : s.q ≤ 1/8 := h.upper.trans (h₂.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [hb.base])))
  have hc : (1/s.R)/s.eta ≤ 1/8 :=
    ((div_le_iff₀ h.eta).mpr h.lower).trans hq
  exact ⟨⟨(hv.mono h₁).member,⟨h.q.le,h.upper.trans h₂⟩,mem_univ _⟩,ha,
    ⟨(div_pos h₀ h.eta).le,hc⟩,h.g⟩

theorem time_size : L ≤ s.lambda*s.eta := by
  have hl : L/s.R ≤ s.q*s.eta := by simpa only [← mul_div_assoc,mul_one] using h.inner
  have hu := (div_le_iff₀ (zero_lt_one.trans_le h.R)).mp hl
  exact hu.trans_eq (by unfold Params.lambda; ring)

theorem kappa_pos : 0 < s.kappa :=
  mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le h.R) h.q) h.eta) h.rho

end Shell

theorem weight_control {ι : Type} {f : ι → Params} {δ₀ : ℝ}
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀ ≤ δ) (hs : δ₀ ≤ 1/(8*shearB e))
    (hv : ∀ i, Shell δ₀ L (f i)) (j : ℕ) :
    Control (Icc (1/2:ℝ) 2) (fun i => (f i).weight e j) :=
  sections (f:=weight e j) (v:=fun i => (f i).args) isCompact_Icc (weight_compact _ _)
    (fun _ hx => weight_smooth hb hx j) (fun i => (hv i).arg_mem hb hd hs)

end Flandrin.OpposingTemporal.Stationary.Low
