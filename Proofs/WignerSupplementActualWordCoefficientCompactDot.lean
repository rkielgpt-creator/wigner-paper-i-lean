module
public import WignerSupplementCoefficientWordGramAnalyticDot

@[expose] public section

/-! Actual finite word coefficient compactification. The
coefficient closure, not a compact-limit Lie subgroup or
ambient full rank, is the compact parameter space. Literal
actual signed word columns agree with the coefficient sums
on the common analytic interval. A strictly positive
uniform actual sampled Gram lower bound passes to the
coefficient closure by the already proved genuine joint
zero-order continuity. Higher directional jets are jointly
continuous on that closure, giving the exact compact finite
type interface. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Set
open scoped Topology ContDiff

abbrev PaperWordCoefficientArrayDot (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (I→ℕ→(E→L[ℝ] E)) × (I→ℕ→E)

def paperWordCoefficientBoxDot (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CA KA Cw Kw : ℝ) : Set (PaperWordCoefficientArrayDot I E) :=
  {A | ∀ i,A i∈paperGeometricCoefficientBoxDot (E→L[ℝ] E) CA KA} ×ˢ
  {w | ∀ i,w i∈paperGeometricCoefficientBoxDot E Cw Kw}

theorem paperWordCoefficientBox_isCompact_dot {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    [ProperSpace (E→L[ℝ] E)] (CA KA Cw Kw : ℝ) :
    IsCompact (paperWordCoefficientBoxDot I E CA KA Cw Kw) :=
  (isCompact_pi_infinite (fun _ : I=>paperGeometricCoefficientBox_isCompact_dot (E:=E→L[ℝ] E) CA KA)).prod
    (isCompact_pi_infinite (fun _ : I=>paperGeometricCoefficientBox_isCompact_dot (E:=E) Cw Kw))

/-- The compact finite-type receiver may take the parameter
type to be the actual compact coefficient closure, as a
subtype. Joint continuity relative to K×U then becomes full
ContinuousAt in this subtype × parameter space when U is
open. No continuity for arbitrary unbounded coefficient
arrays is asserted. -/
theorem paperJointDirectionalAnalytic_subtype_continuousAt_dot {Θ V E : Type*}
    [TopologicalSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Θ→V→E} {K : Set Θ} {U : Set V} (hU : IsOpen U)
    (h : PaperJointDirectionalAnalyticDot f K U) (n : ℕ) (v : V) (z : K×V) (hz : z.2∈U) :
    ContinuousAt (fun y : K×V=>paperDirectionalJetDot f n v ((y.1:Θ),y.2)) z := by
  let F := fun y : K×V=>((y.1:Θ),y.2)
  have hF : Continuous F := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have hMap : MapsTo F ((univ : Set K)×ˢ U) (K×ˢ U) :=
    fun y hy=>⟨y.1.property,hy.2⟩
  have hc := (h.jets n v).comp hF.continuousOn hMap
  exact hc.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _,hz⟩)

theorem paperJointDirectionalAnalytic_monoParameter_dot {Θ V E : Type*}
    [TopologicalSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Θ→V→E} {K K' : Set Θ} {U : Set V}
    (h : PaperJointDirectionalAnalyticDot f K U) (hK : K'⊆K) :
    PaperJointDirectionalAnalyticDot f K' U :=
  ⟨fun θ hθ x hx=>h.analytic θ (hK hθ) x hx,
    fun n v=>(h.jets n v).mono (Set.prod_mono_left hK)⟩

#print axioms paperWordCoefficientBox_isCompact_dot
#print axioms paperJointDirectionalAnalytic_subtype_continuousAt_dot
#print axioms paperJointDirectionalAnalytic_monoParameter_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

/-- Actual signed right field and actual right adjoint are
genuinely analytic at every actual invertible curve point. -/
theorem paperActualRightFields_analyticAt_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : ℝ→Mat d) (t : ℝ) (hZ : AnalyticAt ℝ Z t) (hU : IsUnit (Z t)) :
    AnalyticAt ℝ (fun s=>paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot Z s)) t ∧
    AnalyticAt ℝ (fun s=>paperActualBasisRightAdjointDot G b q (Z s)) t := by
  have hInv := paperMatrixInverse_analyticAt_unit_dot Z t hZ hU
  exact ⟨((paperBasisAmbientCoordinateDot G b q).analyticAt _).comp (hZ.deriv.mul hInv),
    ((paperBasisAdjointTransportCLMDot G b q).analyticAt _).comp
      ((ContinuousLinearMap.mulLeftRight ℝ (Mat d)).analyticAt_bilinear _ |>.comp₂ hZ hInv)⟩

def paperActualWordCoefficientArrayDot {d m : ℕ} {I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : I→ℝ→Mat d) : PaperWordCoefficientArrayDot I (Fin m→ℝ) :=
  ((fun i=>ordinaryTaylorCoeffDot (fun t=>paperActualBasisRightAdjointDot G b q (Z i t))),
    (fun i=>ordinaryTaylorCoeffDot (fun t=>paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) t))))

/-- Literal actual word coefficients represent the actual
word columns wherever the true atom series sum to the actual
fields. This is a source identity, not a limit group claim. -/
theorem paperActualWordCoefficientColumn_eq_dot {d m : ℕ} {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : I→ℝ→Mat d) (c : I→ℝ) (L : I→V→L[ℝ] ℝ) (s : List I)
    (v : I→ℝ) (x : V)
    (hA : ∀ i∈s,HasSum (fun n=>(c i+L i x)^n • ordinaryTaylorCoeffDot
      (fun t=>paperActualBasisRightAdjointDot G b q (Z i t)) n)
      (paperActualBasisRightAdjointDot G b q (Z i (c i+L i x))))
    (hw : ∀ i∈s,HasSum (fun n=>(c i+L i x)^n • ordinaryTaylorCoeffDot
      (fun t=>paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) t)) n)
      (paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) (c i+L i x)))) :
    paperCoefficientWordColumnDot
      (fun i (θ : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>θ.1 i)
      (fun i (θ : PaperWordCoefficientArrayDot I (Fin m→ℝ))=>θ.2 i) c L s v
      (paperActualWordCoefficientArrayDot G b q Z) x =
    paperActualMatrixWordRightColumnsDot G b q s Z (fun i=>c i+L i x) v := by
  induction s with
  | nil =>
    rfl
  | cons i s ih =>
    have hAe : (paperScalarCoefficientFormalSeriesDot ((paperActualWordCoefficientArrayDot G b q Z).1 i)).sum
        (c i+L i x)=paperActualBasisRightAdjointDot G b q (Z i (c i+L i x)) := by
      simpa only [FormalMultilinearSeries.sum,paperScalarCoefficientFormalSeries_eval_dot,
        paperActualWordCoefficientArrayDot] using (hA i (by simp)).tsum_eq
    have hwe : (paperScalarCoefficientFormalSeriesDot ((paperActualWordCoefficientArrayDot G b q Z).2 i)).sum
        (c i+L i x)=paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot (Z i) (c i+L i x)) := by
      simpa only [FormalMultilinearSeries.sum,paperScalarCoefficientFormalSeries_eval_dot,
        paperActualWordCoefficientArrayDot] using (hw i (by simp)).tsum_eq
    simp only [paperCoefficientWordColumnDot,paperActualMatrixWordRightColumnsDot,paperNormalizedRightWordColumns_cons_dot]
    rw [hAe,hwe]
    exact congrArg (fun w=>v i • paperBasisAmbientCoordinateDot G b q
        (paperMatrixRightBodyDot (Z i) (c i+L i x))+
      paperActualBasisRightAdjointDot G b q (Z i (c i+L i x)) w)
      (ih (fun j hj=>hA j (List.mem_cons_of_mem _ hj)) (fun j hj=>hw j (List.mem_cons_of_mem _ hj)))

/-- Actual common geometric jet interval for the physical
right-field families, taken before all frame and letter
parameters. Parents supply true field analytic and geometric
bounds from35/40, and the output is the actual true series
identity needed by the word coefficient comparison. -/
theorem paperActualWordRightFields_common_series_dot {d m : ℕ} {P I : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (Z : P→I→ℝ→Mat d) (T : ℝ) (hT : 0<T)
    (hLocal : ∀ p i t,t∈Ioo (-T) T → AnalyticAt ℝ (Z p i) t ∧ IsUnit (Z p i t))
    (hA : paperUniformTaylorGeomBoundDot (fun p : P×I=>fun t=>paperActualBasisRightAdjointDot G (b p.1) q (Z p.1 p.2 t)))
    (hw : paperUniformTaylorGeomBoundDot (fun p : P×I=>fun t=>paperBasisAmbientCoordinateDot G (b p.1) q
      (paperMatrixRightBodyDot (Z p.1 p.2) t))) :
    ∃ CA KA Cw Kw r : ℝ, 0≤CA ∧ 1≤KA ∧ 0≤Cw ∧ 1≤Kw ∧ 0<r ∧
      2*r≤T ∧ 2*r≤KA⁻¹ ∧ 2*r≤Kw⁻¹ ∧
      (∀ p,paperActualWordCoefficientArrayDot G (b p) q (Z p)∈
        paperWordCoefficientBoxDot I (Fin m→ℝ) CA KA Cw Kw) ∧
      ∀ p i t,|t|<2*r →
        HasSum (fun n=>t^n • (paperActualWordCoefficientArrayDot G (b p) q (Z p)).1 i n)
          (paperActualBasisRightAdjointDot G (b p) q (Z p i t)) ∧
        HasSum (fun n=>t^n • (paperActualWordCoefficientArrayDot G (b p) q (Z p)).2 i n)
          (paperBasisAmbientCoordinateDot G (b p) q (paperMatrixRightBodyDot (Z p i) t)) := by
  let A := fun p : P×I=>fun t=>paperActualBasisRightAdjointDot G (b p.1) q (Z p.1 p.2 t)
  let w := fun p : P×I=>fun t=>paperBasisAmbientCoordinateDot G (b p.1) q (paperMatrixRightBodyDot (Z p.1 p.2) t)
  have hAc (p : P×I) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (A p) t :=
    (paperActualRightFields_analyticAt_dot G (b p.1) q (Z p.1 p.2) t
      (hLocal p.1 p.2 t ht).1 (hLocal p.1 p.2 t ht).2).2
  have hwc (p : P×I) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (w p) t :=
    (paperActualRightFields_analyticAt_dot G (b p.1) q (Z p.1 p.2) t
      (hLocal p.1 p.2 t ht).1 (hLocal p.1 p.2 t ht).2).1
  obtain ⟨CA,KA,rA,hCA,hKA,hrA,hrAT,hrAK,hAg,hAs⟩ :=
    paperUniformActualTaylorSeries_common_interval_dot A T hT hAc hA
  obtain ⟨Cw,Kw,rW,hCw,hKw,hrw,hrwT,hrwK,hwg,hws⟩ :=
    paperUniformActualTaylorSeries_common_interval_dot w T hT hwc hw
  let r := min rA rW
  have hr : 0<r := lt_min hrA hrw
  have hr₁ : r≤rA := min_le_left _ _
  have hr₂ : r≤rW := min_le_right _ _
  refine ⟨CA,KA,Cw,Kw,r,hCA,hKA,hCw,hKw,hr,by linarith,by linarith,by linarith,?_,?_⟩
  · intro p
    exact ⟨fun i n=>hAg (p,i) n,fun i n=>hwg (p,i) n⟩
  · intro p i t ht
    exact ⟨hAs (p,i) t (lt_of_lt_of_le ht (by linarith)),
      hws (p,i) t (lt_of_lt_of_le ht (by linarith))⟩

#print axioms paperActualRightFields_analyticAt_dot
#print axioms paperActualWordCoefficientColumn_eq_dot
#print axioms paperActualWordRightFields_common_series_dot
end Flandrin.Graph
