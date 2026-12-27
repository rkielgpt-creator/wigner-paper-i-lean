module
public import OvalAffineExcess
public import OvalContactDisk

@[expose] public section

/-! Placing an arbitrary contact in the coordinates of the planar converse. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric Wigner.Fock

theorem exists_contact_triangle {K : Set ℂ} (hK : IsCompact K)
    (hInt : (interior K).Nonempty) {P : ℂ} (hP : P ∈ frontier K) :
    ∃ t s l : ℝ, 0 < s ∧ 0 < l ∧
      let H := affinePhase P t s ⁻¹' K
      (0:ℂ) ∈ H ∧ (0:ℂ) ∉ interior H ∧ (l:ℂ) ∈ interior H ∧
      (⟨l,2*l⟩:ℂ) ∈ H ∧ (⟨l,-(2*l)⟩:ℂ) ∈ H := by
  obtain ⟨Q,hQ⟩ := hInt
  have hP' : P ∉ interior K := hP.2
  have hPQ : Q ≠ P := by
    intro h
    exact hP' (h ▸ hQ)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hQ)
  let L := ‖Q-P‖
  let t := (Q-P).arg
  let a := ε/2
  let s := √(2*L/a)
  let l := L/s
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hl : 0 < l := div_pos hL hs
  have hsl : s*l = L := by dsimp [l]; field_simp
  have hsa : s⁻¹*(2*l) = a := by
    have hS : s^2 = 2*L/a := Real.sq_sqrt (by positivity)
    dsimp [l]
    field_simp [hs.ne']
    nlinarith [mul_div_cancel₀ (2*L) ha.ne']
  have hDir : planeRotation t (L:ℂ) = Q-P := by
    change circleMap 0 1 t * (L:ℂ) = Q-P
    rw [mul_comm]
    simp [circleMap,L,t]
  let A := affinePhaseHomeomorph hs P t
  have h0 : A 0 = P := by
    have hz : phaseSqueeze s 0 = 0 := by
      apply Complex.ext <;> simp [phaseSqueeze]
    change P + planeRotation t (phaseSqueeze s 0) = P
    rw [hz,map_zero,add_zero]
  have hAxis : A (l:ℂ) = Q := by
    change P + planeRotation t (phaseSqueeze s (l:ℂ)) = Q
    have he : phaseSqueeze s (l:ℂ) = (L:ℂ) := by
      apply Complex.ext <;> simp [phaseSqueeze,hsl]
    rw [he,hDir]
    abel
  have hend (u : ℝ) : A (⟨l,u⟩:ℂ) =
      Q + planeRotation t (⟨0,s⁻¹*u⟩:ℂ) := by
    change P + planeRotation t (phaseSqueeze s (⟨l,u⟩:ℂ)) = _
    have he : phaseSqueeze s (⟨l,u⟩:ℂ) = (L:ℂ) + (⟨0,s⁻¹*u⟩:ℂ) := by
      apply Complex.ext <;> simp [phaseSqueeze,hsl]
    rw [he,map_add,hDir]
    abel
  have hBall' {z : ℂ} (hz : ‖z‖ < ε) : Q + planeRotation t z ∈ K := by
    apply interior_subset (hBall ?_)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
    exact hz
  refine ⟨t,s,l,hs,hl,?_⟩
  change 0 ∈ A ⁻¹' K ∧ 0 ∉ interior (A ⁻¹' K) ∧ (l:ℂ) ∈ interior (A ⁻¹' K) ∧
    (⟨l,2*l⟩:ℂ) ∈ A ⁻¹' K ∧ (⟨l,-(2*l)⟩:ℂ) ∈ A ⁻¹' K
  rw [← A.preimage_interior K]
  simp only [mem_preimage,h0,hAxis,hP',hQ,hK.isClosed.frontier_subset hP,true_and,not_false_eq_true]
  rw [hend,hend,hsa,mul_neg,hsa]
  constructor <;> apply hBall'
  · simpa [Complex.norm_def,Real.sqrt_mul_self ha.le] using (show a < ε by dsimp [a]; linarith)
  · simpa [Complex.norm_def,Real.sqrt_mul_self ha.le] using (show a < ε by dsimp [a]; linarith)

#print axioms exists_contact_triangle
end Wigner.Oval
