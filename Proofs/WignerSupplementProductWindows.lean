module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import CompareLift

@[expose] public section

/-!
The local analytic product estimate provides two measurable Haar windows.
The metaplectic comparison uses the same prescribed window on both sides.
We pass between them by compact restriction and left translation averaging.
-/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Filter Metric
open scoped Topology ENNReal Pointwise

theorem ScalarMaskEstimate.restrictInput {G : Type*} [MeasurableSpace G] [Mul G]
    {μ : Measure G} {S T U : Set G} {g : ℝ × ℝ → G}
    {s : Finset MaskIndex} {ψ χ : MaskIndex → ℝ → ℂ} {a b r L : ℝ}
    (h : ScalarMaskEstimate μ S T g s ψ χ a b r L) (hT : MeasurableSet T)
    (hU : MeasurableSet U) (hu : U ⊆ T) :
    ScalarMaskEstimate μ S U g s ψ χ a b r L := by
  intro f hf hs hi
  have he := (local_mass_support (ν := μ) hT (hs.trans hu)).symm.trans
    (local_mass_support hU hs)
  rw [←he] at hi ⊢
  exact h f hf (hs.trans hu) hi

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] {μ : Measure G} [μ.IsHaarMeasure]
  {S T W : Set G} {g g' : ℝ × ℝ → G}

/-- A positive compact subset of the output window and all its
translates over the closed parameter square give two compact windows.
They lie inside the respective original windows. -/
theorem productCompactWindows (hST : PaperHaarWindowsDot μ S T)
    (hg : Continuous g) (h₀ : g 0 = 1) {r : ℝ} (hr : 0 < r)
    (htr : ∀ h ∈ S, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ T) :
    ∃ U V : Set G, U ⊆ S ∧ V ⊆ T ∧ IsCompact U ∧ IsCompact V ∧
      μ U ≠ 0 ∧ μ V ≠ 0 ∧
      ∀ h ∈ U, ∀ z : ℝ × ℝ, |z.1| ≤ 2*r → |z.2| ≤ 2*r → h*g z ∈ V := by
  obtain ⟨U,hUS,hU,hpos⟩ := hST.measurableS.exists_lt_isCompact
    (pos_iff_ne_zero.mpr hST.nonzeroS)
  let B := closedBall (0 : ℝ × ℝ) (2*r)
  let V := U * (g '' B)
  have hB (z : ℝ × ℝ) : z ∈ B ↔ |z.1| ≤ 2*r ∧ |z.2| ≤ 2*r := by
    rw [show B = closedBall (0 : ℝ × ℝ) (2*r) from rfl,mem_closedBall,
      dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have htr' (h : G) (hh : h ∈ U) (z : ℝ × ℝ) (hz : z ∈ B) : h * g z ∈ V :=
    ⟨h,hh,g z,⟨z,hz,rfl⟩,rfl⟩
  have hUV : U ⊆ V := by
    intro h hh
    simpa only [h₀,mul_one] using
      htr' h hh 0 (mem_closedBall_self (by positivity : 0 ≤ 2*r))
  have hVT : V ⊆ T := by
    rintro _ ⟨h,hh,_,⟨z,hz,rfl⟩,rfl⟩
    exact htr h (hUS hh) z ((hB z).mp hz).1 ((hB z).mp hz).2
  exact ⟨U,V,hUS,hVT,hU,hU.mul ((isCompact_closedBall _ _).image hg),hpos.ne',
    (hpos.trans_le (measure_mono hUV)).ne',
    fun h hh z hx hy => htr' h hh z ((hB z).mpr ⟨hx,hy⟩)⟩

/-- The estimate passes to any compact positive-measure window W.
Only the germ of the new product g' at zero matters. The proof applies
the Haar ratio formula to the identity homomorphism, which does not
require any unimodularity or interior assumption on the input windows. -/
theorem productScalarOnCompactWindow (hST : PaperHaarWindowsDot μ S T)
    (hg : Continuous g) (h₀ : g 0 = 1) (hW : IsCompact W) (hw : μ W ≠ 0)
    (he : g' =ᶠ[𝓝 0] g) (h : GeneralOrderedProductScalarInputDot μ S T g) :
    GeneralOrderedScalarEstimateDot μ W W g' := by
  obtain ⟨r₀,hr₀,htr,hb⟩ := h
  obtain ⟨U,V,hUS,hVT,hU,hV,hup,hvp,htr'⟩ :=
    productCompactWindows hST hg h₀ hr₀ htr
  obtain ⟨R,hR,heq⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  obtain ⟨hu₀,hu₁⟩ := windowRatio_bounds μ μ hW hw (continuous_id : Continuous (id : G → G))
    hU hU.measurableSet hup hU.measure_ne_top
  have hv₁ := (windowRatio_bounds μ μ hW hw (continuous_id : Continuous (id : G → G))
    hV hV.measurableSet hvp hV.measure_ne_top).2
  refine ⟨min r₀ (R/2),by positivity,?_⟩
  intro J
  obtain ⟨L,_,hL⟩ := hb J
  have hfin : ENNReal.ofReal (L^2)+1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  obtain ⟨C,hC,hc⟩ := absorb_window hu₀ hu₁ (ENNReal.mul_ne_top hfin hv₁)
  refine ⟨C,hC,?_⟩
  intro r hr hr' s ψ χ hψ hχ a b f hf hsupport _
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  have hK : Measurable (maskKernel s ψ χ a b r) :=
    measurable_from_prod_countable_right fun p =>
      (maskWeight_cont (hψ p p.2).localBump (hχ p p.2).localBump a b r).measurable
  have hsmall (x : MaskPoint s) (hx : maskKernel s ψ χ a b r x ≠ 0) :=
    maskArgs_small hr x.1 (maskWeight_support (hψ x.1 x.1.2).localBump
      (hχ x.1 x.1.2).localBump a b r (z := x.2) hx)
  have hlocal : ScalarMaskEstimate μ U V g s ψ χ a b r L :=
    ((hL r hr hr₁ s ψ χ hψ hχ a b).shrink hUS).restrictInput
      hST.measurableT hV.measurableSet hVT
  have ha := weighted_scalar_lift μ μ (measurable_id : Measurable (id : G → G))
    hV.measurableSet hU.measurableSet hW.measurableSet hw hW.measure_ne_top
    hg.measurable hK hf
    (fun y hy x hx => ⟨htr' y hy _
      ((hsmall x hx).1.trans (by linarith)) ((hsmall x hx).2.trans (by linarith)),rfl⟩) hlocal
  rw [←local_mass_support hW.measurableSet hsupport]
  refine le_trans ?_ (hc _ _ ha)
  refine le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
  apply lintegral_mono
  intro y
  dsimp only
  suffices localScalarTranslationDot (maskMeasure s) (maskMap s g' r)
      (maskKernel s ψ χ a b r) f y =
      localScalarTranslationDot (maskMeasure s) (id ∘ maskMap s g r)
        (maskKernel s ψ χ a b r) f y by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : maskKernel s ψ χ a b r x = 0
  · simp [hx]
  have hz : maskArgs r x.1 x.2 ∈ closedBall (0 : ℝ × ℝ) R := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le (hsmall x hx).1 (hsmall x hx).2).trans (by linarith)
  simp only [Function.comp_apply,id_eq,maskMap,heq hz]

#print axioms productCompactWindows
#print axioms productScalarOnCompactWindow
end Flandrin.Graph
