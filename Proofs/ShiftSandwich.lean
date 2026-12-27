module
public import ShiftLocalMatrix
public import ShiftMixedFactor

@[expose] public section

/-! A continuous family with positive central matrix has uniform
quadratic upper and lower bounds in a whole neighborhood. -/
noncomputable section
namespace Flandrin.Graph
open Set Filter Metric Matrix
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {c C : ℝ}
abbrev PhaseVector (d : ℕ) := EuclideanSpace ℝ (JIx d)

def quadValue (Q : ShiftMatrix d) (u : PhaseVector d) :=
  qdot Q (WithLp.ofLp u) (WithLp.ofLp u)

theorem sandwich_of_sphere {Q : ShiftMatrix d}
    (h : ∀ u ∈ sphere (0 : PhaseVector d) 1, c < quadValue Q u ∧ quadValue Q u < C) :
    Sandwich Q c C := by
  intro x
  by_cases hx : x = 0
  · simp [hx,qdot]
  have hp := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0 : PhaseVector d) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have he : qdot Q x.ofLp x.ofLp = quadValue Q u * ‖x‖^2 := by
    have ht : qdot Q ((‖x‖ • u).ofLp) ((‖x‖ • u).ofLp) =
        quadValue Q u * ‖x‖^2 := by
      rw [WithLp.ofLp_smul,qdot_smulL,qdot_smulR,quadValue]
      ring
    rwa [show ‖x‖ • u = x from smul_inv_smul₀ hp.ne' x] at ht
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (h u hu).1.le (sq_nonneg _),
    mul_le_mul_of_nonneg_right (h u hu).2.le (sq_nonneg _)⟩

theorem Sandwich.posDef {Q : ShiftMatrix d} (h : Sandwich Q c C)
    (hc : 0 < c) (hs : Q.IsHermitian) : Q.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro x hx
  have hx' : WithLp.toLp 2 x ≠ (0:PhaseVector d) := by simpa using hx
  have hp := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx'))).trans_le
    (h (WithLp.toLp 2 x)).1
  simpa [qdot] using hp

theorem sandwich_near (hd : 0 < d) {Q : ShiftArgs → ShiftMatrix d} (hq : Continuous Q)
    (hp : (Q 0).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ p in 𝓝 0, Sandwich (Q p) c C := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let f := fun z : ShiftArgs × PhaseVector d => quadValue (Q z.1) z.2
  have hf : Continuous f := by
    unfold f quadValue qdot
    simp only [dotProduct,Matrix.mulVec]
    fun_prop
  let S := sphere (0 : PhaseVector d) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hq₀ : Continuous (quadValue (Q 0)) :=
    hf.comp (f := fun x => (0,x)) (by fun_prop)
  obtain ⟨a,ha,hm⟩ := hS.exists_isMinOn hne hq₀.continuousOn
  obtain ⟨b,hb,hM⟩ := hS.exists_isMaxOn hne hq₀.continuousOn
  have ha₀ : a.ofLp ≠ 0 := by
    intro hz
    have he : a = 0 := by simpa using congrArg (WithLp.toLp 2) hz
    simp [S,he] at ha
  have hpos : 0 < quadValue (Q 0) a := by
    simpa [quadValue,qdot] using hp.dotProduct_mulVec_pos ha₀
  let c := quadValue (Q 0) a / 2
  let C := quadValue (Q 0) b + 1
  have hc : 0 < c := half_pos hpos
  have hl : c < quadValue (Q 0) a := half_lt_self hpos
  have hL : quadValue (Q 0) b < C := lt_add_one _
  let N := f ⁻¹' Ioo c C
  have hN : IsOpen N := isOpen_Ioo.preimage hf
  have ht : ({(0 : ShiftArgs)} ×ˢ S) ⊆ N := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hx' : x = 0 := hx
    subst x
    exact ⟨hl.trans_le (hm hy),(hM hy).trans_lt hL⟩
  obtain ⟨u,v,hu,_,hz,hs,hin⟩ := generalized_tube_lemma isCompact_singleton hS hN ht
  refine ⟨c,C,hc,((hl.trans_le (hm hb)).trans hL).le,?_⟩
  filter_upwards [hu.mem_nhds (hz (mem_singleton _))] with p hpu
  exact sandwich_of_sphere (fun w hw => hin (show (p,w) ∈ u ×ˢ v from ⟨hpu,hs hw⟩))

#print axioms Sandwich.posDef
#print axioms sandwich_near
end Flandrin.Graph
