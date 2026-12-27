module
public import SupplementGraphStrong

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

theorem lin_deriv (w : Mode d → ℂ) {u : ℝ → Seq d} {v : Seq d} {t : ℝ}
    (h : ∀ k, HasDerivAt (fun s => u s k) (v k) t) (k : OccupationDot d) :
    HasDerivAt (fun s => lin w (u s) k) (lin w v k) t := by
  unfold lin
  apply HasDerivAt.fun_sum
  intro p _
  apply HasDerivAt.const_mul
  unfold raw
  by_cases hp : ladderValidDot p.1 p.2 k
  · simp only [hp,ite_true]
    exact (h _).const_mul _
  · simp only [hp,ite_false]
    exact hasDerivAt_const _ _

theorem trail_twice (hd : 0 < d) (z b : Fin d → ℂ) :
    HasDerivAt (deriv (trail z b)) (synth d
      (pair hd (weight b) (weight b) (xPacket z))) 0 := by
  have hs : ContDiff ℝ (1+1) (trail z b) := trail_smooth z b
  have h := ((hs.deriv'.differentiable (by decide)) 0).hasDerivAt
  convert h using 1
  apply (synth d).symm.injective
  rw [(synth d).symm_apply_apply]
  ext k
  symm
  change coordB k _ = _
  apply (((coordB k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h).unique
  change HasDerivAt (fun s => coordB k (deriv (trail z b) s)) _ 0
  simp_rw [trail_deriv,pair_apply]
  have hq : ⇑(oscillatorGraphEmbeddingDot d hd (xPacket z)) =
      fun j => coordB j (trail z b 0) := by
    rw [trail_zero,←embed_packet hd z,embed_apply]
    change _ = ⇑((synth d).symm (synth d _))
    rw [(synth d).symm_apply_apply]
  rw [hq]
  apply lin_deriv
  intro j
  rw [←trail_deriv]
  exact ((coordB j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    ((hs.differentiable (by decide)) 0).hasDerivAt

#print axioms trail_twice
end Flandrin.Graph
