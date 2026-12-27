module
public import SupplementGraphTranslation

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {U : Lift d} {M : Mat d}

theorem Covers.inverse (h : Covers U M) (hi : IsUnit M.det) : Covers U.symm M⁻¹ := by
  intro F G x
  have he := h (U.symm F) (U.symm G) (M⁻¹ *ᵥ x)
  rwa [U.apply_symm_apply,U.apply_symm_apply,Matrix.mulVec_mulVec,
    M.mul_nonsing_inv hi,Matrix.one_mulVec,eq_comm] at he

theorem Covers.weak (h : Covers U M) (s : Phase d) (z w : Fin d → ℂ) (t : ℝ) :
    ⟪trail z (param (M *ᵥ s)) t,U.symm (packetLp w)⟫ =
      ⟪U (packetLp z),trail w (param s) (-t)⟫ := by
  calc
    _ = ⟪displace (t • s) (U (packetLp z)),packetLp w⟫ := by
      rw [←U.inner_map_eq_flip,←displace_packet]
      change ⟪U (refl (t • M *ᵥ s) (refl 0 (packetLp z))),packetLp w⟫ =
        ⟪refl (t • s) (refl 0 (U (packetLp z))),packetLp w⟫
      rw [h.refl_map,h.refl_map,
        Matrix.mulVec_smul,Matrix.mulVec_zero]
    _ = _ := by
      rw [←(displace (t • s)).inner_map_map (U (packetLp z)),displace_back]

def square (hd : 0 < d) (s : Phase d) := pair hd (weight (param s)) (weight (param s))

theorem Covers.second (h : Covers U M) (hd : 0 < d) (s : Phase d) (z w : Fin d → ℂ) :
    ⟪U (synth d (square hd (M *ᵥ s) (xPacket z))),packetLp w⟫ =
    ⟪U (packetLp z),synth d (square hd s (xPacket w))⟫ := by
  let f := trail z (param (M *ᵥ s))
  let g := trail w (param s)
  let v := U.symm (packetLp w)
  let u := U (packetLp z)
  have hd1 (t : ℝ) : ⟪deriv f t,v⟫ = ⟪u,-deriv g (-t)⟫ := by
    have hf : Differentiable ℝ f := (trail_smooth _ _).differentiable (by decide)
    have hg : Differentiable ℝ g := (trail_smooth _ _).differentiable (by decide)
    have hg' := ((hg (-t)).hasDerivAt.scomp t (hasDerivAt_id' t).neg)
    have hf' := (hf t).hasDerivAt.inner ℂ (hasDerivAt_const _ v)
    have he : (fun t => ⟪f t,v⟫) = (fun t => ⟪u,g (-t)⟫) := funext (h.weak s z w)
    rw [he] at hf'
    simpa using hf'.unique ((hasDerivAt_const t u).inner ℂ hg')
  rw [U.inner_map_eq_flip]
  have hf' := (trail_twice hd z (param (M *ᵥ s))).inner ℂ (hasDerivAt_const _ v)
  have hg : HasDerivAt (deriv g) (synth d (square hd s (xPacket w))) (-0) := by
    rw [neg_zero]; exact trail_twice hd w (param s)
  have hg' := (hasDerivAt_const (0:ℝ) u).inner ℂ
    ((hg.scomp 0 (show HasDerivAt (fun t : ℝ => -t) (-1) 0 from (hasDerivAt_id' _).neg)).neg)
  change HasDerivAt (fun t => ⟪deriv f t,v⟫) _ _ at hf'
  rw [funext hd1] at hf'
  simpa [square,u,v] using hf'.unique hg'

#print axioms Covers.second
end Flandrin.Graph
