module
public import SupplementGraphLocal

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix Matrix.Norms.Operator
variable {P Q : Mat d}

theorem chart_axis (P Q : Mat d) : ∀ᶠ x in 𝓝 (0:ℝ),
    chartLift (coeffC P Q x 0) = physical (x • P) := by
  have ht : Tendsto (fun x => coeffC P Q x 0) (𝓝 (0:ℝ)) (𝓝 1) := by
    simpa only [coeffC_zero] using! (coeffC_jet P Q).first.continuousAt.tendsto
  have hr : Tendsto (fun x => (x,(0:ℝ))) (𝓝 (0:ℝ)) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have h₁ : IsUnit (1+1 : Mat d) := by
    have h' : IsUnit ((1:ℝ) + 1) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa using h'.map (algebraMap ℝ (Mat d))
  have hw := (ht.add (tendsto_const_nhds (x := (1:Mat d)))).eventually
    (Units.isOpen.eventually_mem h₁)
  filter_upwards [hw, hr.eventually (physical_regular P Q)] with x hc hi
  have hz := cayleyChart_left (L := mix P Q x 0) hi ((Matrix.isUnit_iff_isUnit_det _).mp hc)
  rw [chartLift,coeffC,hz]
  simp [mix]

theorem half_square (hd : 0 < d) (hq : Q.IsSymm) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ v : PhysicalH d,
      chartLift (halfCayley Q y) (chartLift (halfCayley Q y) v) = physical (y • Q) v := by
  have ht : Tendsto (halfCayley Q) (𝓝 0) (𝓝 1) := by
    simpa only [halfCayley_zero] using! (halfCayley_smooth Q).continuousAt.tendsto
  filter_upwards [(ht.prodMk_nhds ht).eventually (chart_product hd),
    halfCayley_symplectic hq,halfCayley_square Q,chart_axis Q Q] with y hp hs hh ha
  intro v
  have he := hp hs hs
  rw [hh,ha] at he
  exact congrArg (fun U : Lift d => U v) he.symm

theorem comparison_product (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), ∀ v : PhysicalH d,
      comparisonPair P Q p.1 p.2 v = chartLift (halfCayley Q p.2)
        (physical (p.1 • P) (chartLift (halfCayley Q p.2) v)) := by
  have hx : Tendsto Prod.fst (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_fst.tendsto 0
  have hy : Tendsto Prod.snd (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_snd.tendsto 0
  have hs : Tendsto (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).tendsto 0
  have hh : Tendsto (fun p : ℝ × ℝ => halfCayley Q p.2) (𝓝 0) (𝓝 1) := by
    simpa only [halfCayley_zero] using! ((halfCayley_smooth Q).continuousAt.tendsto.comp hy)
  have hc : Tendsto (fun p : ℝ × ℝ => coeffC P Q p.1 0) (𝓝 0) (𝓝 1) := by
    simpa only [coeffC_zero] using! ((coeffC_jet P Q).first.continuousAt.tendsto.comp hx)
  have ht := hh.mul hc
  rw [Matrix.one_mul] at ht
  filter_upwards [hs.eventually (coeffC_symplectic hp hq),hy.eventually (halfCayley_symplectic hq),
     (hh.prodMk_nhds hc).eventually (chart_product hd),
     (ht.prodMk_nhds hh).eventually (chart_product hd),hx.eventually (chart_axis P Q)]
    with p h₁ h₂ h₃ h₄ h₅
  intro v
  have he := h₄ (mul_mem h₂ h₁) h₂
  have he' := h₃ h₂ h₁
  rw [he',h₅] at he
  exact congrArg (fun U : Lift d => U v) he

#print axioms comparison_product
end Flandrin.Graph
