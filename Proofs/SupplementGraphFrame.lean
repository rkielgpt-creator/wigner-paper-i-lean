module
public import SupplementGraphMoving
public import FixedSchwartzLift
public import FixedSchwartzTurn

@[expose] public section

/-! # The physical Williamson frame and the graph-norm reduction -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount FixedCount.Oscillator
open scoped Matrix

variable {d : ℕ} {c C K : ℝ}
  {Q : Matrix (JIx d) (JIx d) ℝ}

/-- The symplectic basis maps diagonal coordinates to the original ones.
Its unitary takes a physical vector to its diagonal-coordinate vector. -/
structure Frame (Q : Matrix (JIx d) (JIx d) ℝ) where
  data : MetricFrame Q
  unitary : Lift d
  symplectic : frameMat data ∈ Matrix.symplecticGroup (Fin d) ℝ
  diagonal : (frameMat data)ᵀ * Q * frameMat data = frameDiag data.r
  schwartz : ∀ {F}, IsSchwartzWave F → IsSchwartzWave (unitary F)
  covariance : ∀ F G x, wg (unitary F) (unitary G) x = wg F G (frameMat data *ᵥ x)

theorem frame_exists (hQ : Q.PosDef) : Nonempty (Frame Q) := by
  obtain ⟨f⟩ := metric_frame_exists Q hQ
  have hm := frame_symplectic f hQ
  obtain ⟨U,hU,he⟩ := FixedCount.all_symplectic_hasLift (fun hf => hf.quarterTurn) (frameMat f) hm
  exact ⟨⟨f,U,hm,frame_diagonal f hQ,fun hf => hU hf,he⟩⟩

def Frame.rates (f : Frame Q) (i : Fin d) : ℝ := (f.data.r i)⁻¹

theorem Frame.pullback (f : Frame Q) (x : JIx d → ℝ) :
    qdot Q (frameMat f.data *ᵥ x) (frameMat f.data *ᵥ x) =
      ∑ i, f.rates i * (x (Sum.inl i)^2 + x (Sum.inr i)^2) := by
  rw [← qdot_pullback,f.diagonal,diag_energy]
  rfl

def Sandwich (Q : Matrix (JIx d) (JIx d) ℝ) (c C : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (JIx d),
    c*‖x‖^2 ≤ qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ∧
      qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ≤ C*‖x‖^2

theorem Frame.uniform (f : Frame Q) (hQ : Q.PosDef) (hc : 0 < c) (hC : c ≤ C)
    (hq : Sandwich Q c C) :
    (∀ i, c ≤ f.rates i ∧ f.rates i ≤ C) ∧
    ‖supplementEuclideanMatrixDot (frameMat f.data)‖ ≤ Real.sqrt (C/c) ∧
    ‖supplementEuclideanMatrixDot (frameMat f.data)⁻¹‖ ≤ Real.sqrt (C/c) :=
  ⟨supplement_author_Williamson_frequency_dot Q hQ f.data c C hc hC hq,
    supplement_author_Williamson_frame_norm_dot Q hQ f.data c C hc hC hq⟩

theorem CoreBounds.symm {hd : 0 < d} {U : Lift d} (h : CoreBounds hd U K) :
    CoreBounds hd U.symm K := by
  obtain ⟨hk,C,hC,F,G,hF,hG,hf,hg⟩ := h
  exact ⟨hk,C,hC,G,F,hG,hF,hg,hf⟩

theorem Frame.graph (f : Frame Q) (hd : 0 < d) (hQ : Q.PosDef)
    (hc : 0 < c) (hC : c ≤ C) (hq : Sandwich Q c C)
    (hu : CoreBounds hd f.unitary K) :
    ∃ B : GraphEquiv d, Resolves hd B (K*c⁻¹) ∧ ∀ x : FockH d, ∃ y : FockH d,
      embed hd y = f.unitary.symm (embed hd x) ∧
      ∀ k, bargmann d (f.unitary (B y)) k = (ratio f.rates k:ℂ) * x k := by
  have h : Elliptic (ratio f.rates) c C :=
    ⟨hc,hC,ratio_bounds hd (f.uniform hQ hc hC hq).1⟩
  exact h.conjugate hu.symm

#print axioms frame_exists
#print axioms Frame.uniform
#print axioms Frame.graph
end Flandrin.Graph
