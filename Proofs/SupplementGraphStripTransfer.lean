module
public import SupplementGraphStripOrbit

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ENNReal
variable {P Q : Mat d} {r δ ρ C : ℝ} {π : Mat d → Lift d} {κ : ℝ → ℂ}

theorem StripData.weyl (h : StripData P Q π δ r)
    (hp : P.PosDef) (hq : Q.IsSymm) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hm : ∀ S ∈ spWindow d δ, ∀ T ∈ spWindow d δ, S*T ∈ spWindow d ρ)
    (x : ℝ) (hκ : Integrable κ) (hs : Function.support κ ⊆ Icc (-r) r)
    (hC : 0 ≤ C) (hscalar : StripScalar P Q (axisParameter x) κ δ ρ C) (v : PhysicalH d) :
    ‖∫ y, κ y • totalOp (mix P Q x y) v‖ ≤
      (factor (x • P))⁻¹ * (C * stripVolume d δ ρ * ‖v‖) := by
  obtain ⟨hu,ha,hx⟩ := axis_param x
  obtain ⟨_,_,hf⟩ := factor_decay hp
  have he (y : ℝ) (hy : y ∈ Function.support κ) :
      physical (mix P Q x y) = (chartLift (stripCurve P Q (axisParameter x) y)).trans
        (physical (x • P)) := by
    have he' := ((h.window _ hu y (abs_le.mpr (hs hy))).2.2.2.2.1 ha).2
    rwa [hx] at he'
  rw [strip_integral hp hq ha hx v he,norm_smul,LinearIsometryEquiv.norm_map,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (hf x).1.le]
  exact mul_le_mul_of_nonneg_left (h.transfer hu hδ hρ hm hκ hs hC hscalar v)
    (inv_nonneg.mpr (hf x).1.le)

theorem strip_transfer (hd : 0 < d) (hp : P.PosDef) (hq : Q.IsSymm) :
    ∃ δ ρ r K : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ (x : ℝ) (κ : ℝ → ℂ) (C : ℝ), Integrable κ →
      Function.support κ ⊆ Icc (-r) r → 0 ≤ C →
      StripScalar P Q (axisParameter x) κ δ ρ C →
      ∀ v : PhysicalH d, ‖∫ y, κ y • totalOp (mix P Q x y) v‖ ≤
        K * C / (1+|x|)^d * ‖v‖ := by
  obtain ⟨π,ρ,hρ,h⟩ := strip_data hd hp hq
  obtain ⟨δ,hδ,hd',hm⟩ := spWindow_product d hρ
  obtain ⟨r,hr,hh⟩ := h δ hδ hd'
  obtain ⟨B,hB,hf⟩ := factor_decay hp
  have ht : 0 ≤ stripVolume d δ ρ := Real.sqrt_nonneg _
  refine ⟨δ,ρ,r,B * stripVolume d δ ρ,hδ,hρ,hr,by positivity,?_⟩
  intro x κ C hκ hs hC hscalar v
  apply (hh.weyl hp hq hδ hρ hm x hκ hs hC hscalar v).trans
  exact (mul_le_mul_of_nonneg_right (hf x).2 (show 0 ≤ C * stripVolume d δ ρ * ‖v‖ by
    positivity)).trans_eq (by ring)

#print axioms strip_transfer
end Flandrin.Graph

