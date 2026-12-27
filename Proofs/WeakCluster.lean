module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Filter Set Complex
open scoped ComplexInnerProductSpace Topology
noncomputable section
def tailUltra : Ultrafilter ℕ := Ultrafilter.of atTop
theorem tailUltra_le : (tailUltra:Filter ℕ)≤atTop := Ultrafilter.of_le _
theorem boundedUltraAny (v:Ultrafilter ℕ) {f:ℕ→ℂ} (B:ℝ) (hf:∀n,‖f n‖≤B) :
    Tendsto f (v:Filter ℕ) (𝓝 (limUnder (v:Filter ℕ) f)) := by
  let u:=v.map f
  have hs : Metric.closedBall (0:ℂ) B ∈ u := by
    apply Ultrafilter.mem_map.mpr; apply Filter.Eventually.of_forall
    intro n; change f n∈Metric.closedBall (0:ℂ) B; simpa [Metric.mem_closedBall] using hf n
  obtain ⟨z,_,hz⟩:=(isCompact_closedBall (0:ℂ) B).ultrafilter_le_nhds' u hs
  exact tendsto_nhds_limUnder ⟨z,hz⟩
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Simultaneous weak operator cluster choice for closed-ball contractions.
The ultrafilter is common to every pair of physical wavefunctions. -/
theorem contraction_cluster_any (v:Ultrafilter ℕ) (A:ℕ→H→L[ℂ]H) (hA:∀n,‖A n‖≤1) :
    ∃L:H→L[ℂ]H,‖L‖≤1 ∧ ∀F G,Tendsto (fun n=>⟪G,A n F⟫) (v:Filter ℕ) (𝓝 ⟪G,L F⟫) := by
  let k (F G:H) := limUnder (v:Filter ℕ) (fun n=>⟪A n F,G⟫)
  have h0 (n:ℕ) (F G:H) : ‖⟪A n F,G⟫‖≤‖F‖*‖G‖ := by
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg G)
    exact ((A n).le_opNorm F).trans ((mul_le_mul_of_nonneg_right (hA n) (norm_nonneg F)).trans_eq (one_mul _))
  have hk (F G:H) : Tendsto (fun n=>⟪A n F,G⟫) (v:Filter ℕ) (𝓝 (k F G)) := boundedUltraAny v _ (fun n=>h0 n F G)
  have hnorm (F G:H) : ‖k F G‖≤‖F‖*‖G‖ := le_of_tendsto (hk F G).norm (Eventually.of_forall fun n=>h0 n F G)
  let B:H→ₗ⋆[ℂ]H→ₗ[ℂ]ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) k
    (fun f j g=>tendsto_nhds_unique (hk (f+j) g) (by simpa [inner_add_left] using (hk f g).add (hk j g)))
    (fun c f g=>tendsto_nhds_unique (hk (c•f) g) (by simpa [inner_smul_left,smul_eq_mul] using (hk f g).const_mul (star c)))
    (fun f g j=>tendsto_nhds_unique (hk f (g+j)) (by simpa [inner_add_right] using (hk f g).add (hk f j)))
    (fun c f g=>tendsto_nhds_unique (hk f (c•g)) (by simpa [inner_smul_right,smul_eq_mul] using (hk f g).const_mul c))
  have hb (f g:H) : ‖B f g‖≤1*‖f‖*‖g‖ := by change ‖k f g‖≤1*‖f‖*‖g‖; simpa using hnorm f g
  let C:=B.mkContinuous₂ 1 hb
  let L:=InnerProductSpace.continuousLinearMapOfBilin C
  have he (f g:H): ⟪L f,g⟫=k f g := InnerProductSpace.continuousLinearMapOfBilin_apply C f g
  refine ⟨L,?_,?_⟩
  · calc
      ‖L‖=‖C‖ := ContinuousLinearMap.opNorm_linearIsometryEquiv_comp (InnerProductSpace.toDual ℂ H).symm C
      _≤1 := B.mkContinuous₂_norm_le zero_le_one hb
  · intro F G
    have hh:=(Complex.continuous_conj.tendsto (k F G)).comp (hk F G)
    simpa [Function.comp_def,←he,inner_conj_symm] using hh
theorem contraction_cluster (A:ℕ→H→L[ℂ]H) (hA:∀n,‖A n‖≤1) :
    ∃L:H→L[ℂ]H,‖L‖≤1 ∧ ∀F G,Tendsto (fun n=>⟪G,A n F⟫) (tailUltra:Filter ℕ) (𝓝 ⟪G,L F⟫) :=
  contraction_cluster_any tailUltra A hA
#print axioms contraction_cluster_any
#print axioms contraction_cluster
end
end Flandrin
