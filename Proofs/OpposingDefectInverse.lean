module
public import OpposingDefectGap

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {β a b c d z : ℝ}

theorem uniform_gap (hb : 0 < β) (ha : 0 < a) (b c d : ℝ) :
    ∃ r, 0 < r ∧ (disk r ×ˢ frame β a b c d) ×ˢ times ⊆ good β := by
  let F : Plane × (Position × ℝ) → Point := fun x => ((x.1,x.2.1),x.2.2)
  have ho : IsOpen (F ⁻¹' good β) := (good_open hb).preimage (by unfold F; fun_prop)
  have hi : {(0:Plane)} ×ˢ (frame β a b c d ×ˢ times) ⊆ F ⁻¹' good β := by
    intro x hx
    change ((x.1,x.2.1),x.2.2) ∈ good β
    rw [mem_singleton_iff.mp hx.1]
    exact good_base hb ha hx.2.1 hx.2.2
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    ((frame_compact _ _ _ _ _).prod isCompact_Icc) ho hi
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton _)))
  refine ⟨r/2,half_pos hr,?_⟩
  intro x hx
  have h := hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.1.1).trans_lt (half_lt_self hr)))
  exact hUV (show (x.1.1,x.1.2,x.2) ∈ U ×ˢ V from ⟨h,hV ⟨hx.1.2,hx.2⟩⟩)

theorem uniform_inverse (hb : 0 < β) (ha : 0 < a) (b c d : ℝ) :
    ∃ r, 0 < r ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ u ∈ disk r ×ˢ frame β a b c d,
        Wide.UniformInverse N D times (fun z => slope β (u,z)) := by
  obtain ⟨r,hr,hi⟩ := uniform_gap hb ha b c d
  have hk := (disk_compact r).prod (frame_compact β a b c d)
  let v (p : Point) : ℂ := ((slope β p)⁻¹ : ℝ)
  have hv : ContDiffOn ℝ ∞ v (good β) := by
    intro p hp
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((slope_smooth hb hp.1).inv hp.2)).contDiffWithinAt
  obtain ⟨F,hF,U,_,hU,_,hu⟩ := separated_smooth_extension_dot (good_open hb)
    (hk.prod isCompact_Icc) hi hv
  refine ⟨r,hr,fun N => ?_⟩
  obtain ⟨D,hD,hjet⟩ := Wide.compact_slices hF hk (show IsCompact times from isCompact_Icc) N
  refine ⟨D,hD,fun u hm => ⟨fun z => F (u,z),hF.comp (contDiff_const.prodMk contDiff_id),
    ?_,hjet u hm⟩⟩
  intro z hz
  have hh : (u,z) ∈ (disk r ×ˢ frame β a b c d) ×ˢ times := ⟨hm,hz⟩
  dsimp only
  rw [hu (u,z) (hU hh)]
  unfold v
  rw [← Complex.ofReal_mul,inv_mul_cancel₀ (hi hh).2,Complex.ofReal_one]

#print axioms uniform_gap
#print axioms uniform_inverse

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
