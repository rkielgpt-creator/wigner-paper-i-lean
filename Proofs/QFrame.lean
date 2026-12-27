module
public import SkewFrames
public import FrameData

@[expose] public section
namespace Flandrin
open Matrix Module
open scoped Matrix RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000 in
theorem metric_frame_exists {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (h:Q.PosDef) : Nonempty (MetricFrame Q) := by
  let N : NormedAddCommGroup (JIx d→ℝ) := Q.toNormedAddCommGroup h
  let P : @InnerProductSpace ℝ (JIx d→ℝ) _ N.toSeminormedAddCommGroup := Q.toInnerProductSpace h.posSemidef
  have hd : finrank ℝ (JIx d→ℝ)=2*d := by simp [JIx,two_mul]
  have he (x y:JIx d→ℝ) : @inner ℝ (JIx d→ℝ) P.toInner x y=qdot Q x y := by
    change (Q *ᵥ y) ⬝ᵥ star x = x ⬝ᵥ Q *ᵥ y
    simp only [star_trivial]; exact dotProduct_comm _ _
  obtain ⟨t⟩:=@skew_frames d (JIx d→ℝ) N P (inferInstance) hd (metricHam Q).mulVecLin
    (fun u v=>by rw [he,he]; exact metricHamiltonian_skew Q h u v)
    (metricHam_injective Q h)
  exact ⟨⟨t.q,t.p,t.rate,t.positive,
    (fun i j=>(he _ _).symm.trans (t.qq i j)),(fun i j=>(he _ _).symm.trans (t.pp i j)),
    (fun i j=>(he _ _).symm.trans (t.qp i j)),t.Aq,t.Ap⟩⟩
#print axioms metric_frame_exists
end
end Flandrin
