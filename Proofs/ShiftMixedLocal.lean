module
public import ShiftMixedFactor

@[expose] public section

/-! Extension by a smooth multiplier localizes the corner calculation. -/
noncomputable section
namespace Flandrin.Graph.ShiftArgs
open Filter Set Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ShiftArgs → E}

def flatNear (F : ShiftArgs → E) : Prop :=
  ∀ᶠ p in 𝓝 (0 : ShiftArgs), p.2.2.1 * p.2.2.2 = 0 → F p = 0

theorem extend_flat (hf : ContDiffAt ℝ 3 F 0) (ha : flatNear F) :
    ∃ G : ShiftArgs → E, ContDiff ℝ 3 G ∧ flat G ∧ G =ᶠ[𝓝 0] F := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hf.eventually (by simp)).and ha)
  let φ : ContDiffBump (0 : ShiftArgs) := ⟨r/2,r,by linarith,by linarith⟩
  let G := fun p => φ p • F p
  have hz : ∀ p : ShiftArgs, p.2.2.1 * p.2.2.2 = 0 → G p = 0 := by
    intro p hp
    by_cases h : p ∈ closedBall 0 r
    · simp [G,(he h).2 hp]
    · have h' : r ≤ dist p 0 := le_of_not_ge (fun h' => h (mem_closedBall.mpr h'))
      simp [G,φ.zero_of_le_dist h']
  refine ⟨G,?_,⟨fun x y h => hz (x,y,h,0) (mul_zero _),
    fun x y k => hz (x,y,0,k) (zero_mul _)⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h : p ∈ closedBall 0 r
    · exact φ.contDiffAt.smul (he h).1
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
      have h' : r ≤ dist z 0 := le_of_not_ge (fun h' => hz (mem_closedBall.mpr h'))
      simp [G,φ.zero_of_le_dist h']
  · filter_upwards [φ.eventuallyEq_one] with p hp
    change φ p = 1 at hp
    simp [G,hp]

theorem corner_eq (h : G =ᶠ[𝓝 0] F) : corner G = corner F := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  apply EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with k hk
  apply EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  apply he (y := (0,0,t,k))
  simp [dist_zero_right,Prod.norm_def,show |k| < r by simpa [mem_ball] using hk,
    show |t| < r by simpa [mem_ball] using ht]

variable [CompleteSpace E]

theorem average_deriv (hf : ContDiff ℝ 3 F) (ha : flat F) (x y h k : ℝ)
    (hne : h*k ≠ 0) :
    HasDerivAt (fun t => average F (t,y,h,k)) (average (dx F) (x,y,h,k)) x := by
  have hb : ContDiff ℝ 2 F := hf.of_le (by norm_num)
  have hd := dx_deriv hf x y h k
  have he : (fun t => average F (t,y,h,k)) = fun t => (h*k)⁻¹ • F (t,y,h,k) := by
    funext t
    rw [average_factor hb ha,inv_smul_smul₀ hne]
  rw [he]
  have h₁ := hd.const_smul (h*k)⁻¹
  rw [average_factor (smooth_dx hf) (dx_flat hf ha),inv_smul_smul₀ hne] at h₁
  exact h₁

#print axioms extend_flat
#print axioms average_deriv
end Flandrin.Graph.ShiftArgs
