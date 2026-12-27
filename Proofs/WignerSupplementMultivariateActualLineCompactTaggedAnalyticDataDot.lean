module
public import WignerSupplementMultivariateActualLineLocalCompactBoundsDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite cover of the compact parameter set. Each chart records a
single selection of pure words, local bracket coefficients and scaled
velocity coefficients. The bounds are uniform in the scale, derivative
order, rank, frame and sampling mesh. -/
structure PaperMultiLineCompactAnalyticDataDot
    (B : E→L[ℝ] E→L[ℝ] E) (F : X→ℝ→E) (K : Set X) where
  tags : Finset K
  chart : ∀ a : tags,PaperMultiLineLocalAnalyticDataDot B F a.1.1
  timeRadius : ℝ
  timeRadius_pos : 0<timeRadius
  timeRadius_le : ∀ a : tags,timeRadius≤(chart a).radius
  wordCountCap : ℕ
  degreeCap : ℕ
  wordCount_le : ∀ a : tags,(chart a).degreeData.selected.card≤wordCountCap
  degree_le : ∀ a : tags,∀ w : PaperMultiLineSelectedWordDot (chart a),
    paperMultiLineWordWeightDot w.1≤degreeCap
  bracketConstant : ℝ
  bracketConstant_nonneg : 0≤bracketConstant
  bodyConstant : ℝ
  bodyBase : ℝ
  bodyConstant_nonneg : 0≤bodyConstant
  bodyBase_ge : 1≤bodyBase
  cover : ∀ u∈K,∃ a : tags,u∈Metric.ball a.1.1 (chart a).radius
  bracketBound : ∀ a : tags,∀ i j k : PaperMultiLineSelectedWordDot (chart a),
    ∀ u∈Metric.closedBall a.1.1 (chart a).radius,
      |paperMultiLineBracketCoeffDot (chart a) i j k u|≤bracketConstant
  bodyGeom : ∀ a : tags,∀ w : PaperMultiLineSelectedWordDot (chart a),
    ∀ q∈paperMultiLinePhysicalCollarDot (chart a),∀ n : ℕ,
      ‖ordinaryTaylorCoeffDot (fun t : ℝ =>
        paperMultiLineBodyScalarCoeffDot (chart a) w (q.1,q.2+t)) n‖≤bodyConstant*bodyBase^n

/-- Choose finitely many charts after shrinking each neighborhood to
control the required velocity and bracket identities. Taking the minimum
of their radii and sums of their bounds also handles the empty set. -/
theorem paperMultiLineCompactAnalyticData_exists_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (B : E→L[ℝ] E→L[ℝ] E) (F : X→ℝ→E) (K : Set X) (hK : IsCompact K)
    (hF : ∀ p∈K,AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    Nonempty (PaperMultiLineCompactAnalyticDataDot B F K) := by
  classical
  let D (p : K) := Classical.choice (paperMultiLineLocalAnalyticData_exists_dot B F p.1 (hF p.1 p.2))
  have hBracket (p : K) := paperMultiLineBracketCoeff_uniform_bound_dot (D p)
  have hBody (p : K) := paperMultiLineBodyScalarCoeff_uniform_geometric_dot (D p)
  choose C hC hCb using hBracket
  choose M A hM hA hMb using hBody
  let U (p : K) := Metric.ball p.1 (D p).radius
  have hKU : K⊆⋃ p : K,U p := by
    intro u hu
    exact Set.mem_iUnion.mpr ⟨⟨u,hu⟩,Metric.mem_ball_self (D ⟨u,hu⟩).positive⟩
  obtain ⟨T,hCover⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hKU
  let R : Finset ℝ := insert 1 (T.image (fun p => (D p).radius))
  have hR : R.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let r := R.min' hR
  have hr : 0<r := by
    have hm : r∈R := Finset.min'_mem R hR
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]; norm_num
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp he
      exact hp ▸ (D p).positive
  have hrD (p : T) : r≤(D p.1).radius := Finset.min'_le R _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p.1,p.2,rfl⟩))
  let W : ℕ := ∑ p∈T,(D p).degreeData.selected.card
  let N : ℕ := 1+∑ p∈T,∑ w∈(D p).degreeData.selected,paperMultiLineWordWeightDot w
  let C₀ := ∑ p∈T,C p
  let M₀ := ∑ p∈T,M p
  let A₀ := 1+∑ p∈T,A p
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun p _ => hC p)
  have hM₀ : 0≤M₀ := Finset.sum_nonneg (fun p _ => hM p)
  have hAsum : 0≤∑ p∈T,A p := Finset.sum_nonneg (fun p _ => zero_le_one.trans (hA p))
  have hA₀ : 1≤A₀ := by dsimp [A₀]; linarith
  refine ⟨{
    tags:=T
    chart:=fun a => D a.1
    timeRadius:=r
    timeRadius_pos:=hr
    timeRadius_le:=hrD
    wordCountCap:=W
    degreeCap:=N
    wordCount_le:=?_
    degree_le:=?_
    bracketConstant:=C₀
    bracketConstant_nonneg:=hC₀
    bodyConstant:=M₀
    bodyBase:=A₀
    bodyConstant_nonneg:=hM₀
    bodyBase_ge:=hA₀
    cover:=?_
    bracketBound:=?_
    bodyGeom:=?_ }⟩
  · intro p
    exact Finset.single_le_sum (fun a _ => Nat.zero_le ((D a).degreeData.selected.card)) p.2
  · intro p w
    have h₁ : paperMultiLineWordWeightDot w.1≤
        ∑ z∈(D p.1).degreeData.selected,paperMultiLineWordWeightDot z :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (paperMultiLineWordWeightDot k)) w.2
    have h₂ : (∑ z∈(D p.1).degreeData.selected,paperMultiLineWordWeightDot z)≤
        ∑ a∈T,∑ z∈(D a).degreeData.selected,paperMultiLineWordWeightDot z :=
      Finset.single_le_sum
        (fun a _ => Nat.zero_le (∑ z∈(D a).degreeData.selected,paperMultiLineWordWeightDot z)) p.2
    change paperMultiLineWordWeightDot w.1≤1+∑ a∈T,∑ z∈(D a).degreeData.selected,
      paperMultiLineWordWeightDot z
    exact (h₁.trans h₂).trans (Nat.le_add_left _ _)
  · intro u hu
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hCover hu)
    obtain ⟨hpT,hpU⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p,hpT⟩,hpU⟩
  · intro p i j k u hu
    have hc : C p.1≤C₀ := Finset.single_le_sum (fun a _ => hC a) p.2
    exact (hCb p.1 i j k u hu).trans hc
  · intro p w q hq n
    have hm : M p.1≤M₀ := Finset.single_le_sum (fun a _ => hM a) p.2
    have ha : A p.1≤A₀ := by
      have h := Finset.single_le_sum (fun a _ => zero_le_one.trans (hA a)) p.2
      dsimp [A₀]
      linarith
    exact (hMb p.1 w q hq n).trans (mul_le_mul hm
      (pow_le_pow_left₀ (zero_le_one.trans (hA p.1)) ha _)
      (pow_nonneg (zero_le_one.trans (hA p.1)) _) hM₀)

#check paperMultiLineCompactAnalyticData_exists_dot
#print axioms paperMultiLineCompactAnalyticData_exists_dot

end Wigner.SupplementPV.AnalyticGerms
