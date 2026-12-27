module
public import WignerSupplementOneParameterActualLineBodyDot
public import WignerSupplementOneParameterSelectedNormalizedBodyDot
public import WignerSupplementOneParameterBasisRealizationDot
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

/-- The actual ordinary time Taylor coefficients of a jointly analytic
body are analytic in the real parameter at its base point. Translation
of that parameter changes neither the time derivative nor its degree. -/
theorem oneParamLineTaylor_coefficient_analytic_dot {m : ℕ}
    (f : ℝ → ℝ → Fin m → ℝ) (p : ℝ)
    (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2 k) (0,p))
    (j : ℕ) (k : Fin m) :
    AnalyticAt ℝ (fun y => ordinaryTaylorCoeffDot (fun t => f t y k) j) p := by
  let F (t y : ℝ) := f t (y+p) k
  let L := fun z : ℝ×ℝ => z+(0,p)
  have hL : AnalyticAt ℝ L 0 := analyticAt_id.add analyticAt_const
  have h : AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2 k) (L 0) := by
    simpa only [L,zero_add] using hf k
  have hF : AnalyticAt ℝ (fun z : ℝ×ℝ => F z.1 z.2) 0 := by
    simpa only [Function.comp_def,L,F,Prod.fst_add,Prod.snd_add,add_zero] using h.comp hL
  have hc := oneParamBiv_coefficient_analytic_dot F hF j
  have hs : AnalyticAt ℝ (fun y : ℝ => y-p) p := analyticAt_id.sub analyticAt_const
  have hc' : AnalyticAt ℝ (fun y => ordinaryTaylorCoeffDot (fun t => F t y) j) (p-p) := by
    rw [sub_self]
    exact hc
  simpa only [Function.comp_def,F,sub_add_cancel] using hc'.comp (f := fun y : ℝ => y - p) (x := p) hs

-- Skip the optional native constructor-index optimization for this binary
-- type so every generated declaration is eligible for strict kernel replay.
set_option genCtorIdx false in
/-- All finite binary bracket words in the actual coefficient leaves.
Indices never refer to a foreign basis or an arbitrary formal
replacement of the original body. -/
inductive OneParamBracketWordDot where
  | leaf : ℕ → OneParamBracketWordDot
  | bracket : OneParamBracketWordDot → OneParamBracketWordDot → OneParamBracketWordDot

/-- A time body coefficient of order j carries degree j+1, because the
left velocity of the scaled curve includes one additional scale. -/
def oneParamBracketWordDegreeDot : OneParamBracketWordDot → ℕ :=
  OneParamBracketWordDot.rec (fun j => j+1) (fun _ _ a b => a+b)

/-- Actual recursive evaluation under a specified constant continuous
bilinear bracket in the fixed real coordinate system. The theorem
does not assert that an arbitrary such map is the intrinsic Lie
bracket of an external local chart. -/
def oneParamBracketWordValueDot {m : ℕ}
    (a : ℕ → ℝ → Fin m→ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) :
    OneParamBracketWordDot → ℝ → Fin m→ℝ :=
  OneParamBracketWordDot.rec a (fun _ _ u v y => B (u y) (v y))

theorem oneParamBracketWord_analytic_dot {m : ℕ}
    (a : ℕ → ℝ → Fin m→ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
    (p : ℝ) (ha : ∀ j, AnalyticAt ℝ (a j) p) (w : OneParamBracketWordDot) :
    AnalyticAt ℝ (oneParamBracketWordValueDot a B w) p := by
  induction w with
  | leaf j => exact ha j
  | bracket u v hu hv =>
    change AnalyticAt ℝ (fun y => B (oneParamBracketWordValueDot a B u y)
      (oneParamBracketWordValueDot a B v y)) p
    exact (B.analyticAt_bilinear _).comp₂ hu hv

def oneParamLineTaylorLeafDot {m : ℕ} (f : ℝ → ℝ → Fin m → ℝ)
    (j : ℕ) (y : ℝ) (k : Fin m) : ℝ :=
  ordinaryTaylorCoeffDot (fun t => f t y k) j

def oneParamLineBracketWordDot {m : ℕ} (f : ℝ → ℝ → Fin m → ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) :
    OneParamBracketWordDot → ℝ → Fin m→ℝ :=
  oneParamBracketWordValueDot (oneParamLineTaylorLeafDot f) B

theorem oneParamLineBracketWord_coordinate_analytic_dot {m : ℕ}
    (f : ℝ → ℝ → Fin m → ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) (p : ℝ)
    (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2 k) (0,p))
    (w : OneParamBracketWordDot) (k : Fin m) :
    AnalyticAt ℝ (fun y => oneParamLineBracketWordDot f B w y k) p := by
  have ha (j : ℕ) : AnalyticAt ℝ (oneParamLineTaylorLeafDot f j) p :=
    AnalyticAt.pi (fun k => oneParamLineTaylor_coefficient_analytic_dot f p hf j k)
  have hw : AnalyticAt ℝ (oneParamLineBracketWordDot f B w) p :=
    oneParamBracketWord_analytic_dot (oneParamLineTaylorLeafDot f) B p ha w
  let P : (Fin m→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact (P.analyticAt _).comp hw

/-- A single actual normalized local body chart and its selected
graded bracket table. The finite body coefficients reconstruct the
whole analytic function, not just a Taylor polynomial. All selected
generators come from evaluating the original finite bracket words. -/
structure OneParamWordBodyChartDot {m : ℕ} (f : ℝ → ℝ → Fin m → ℝ) (p : ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)) where
  table : OneParamBracketTableDot p (oneParamLineBracketWordDot f B)
    oneParamBracketWordDegreeDot OneParamBracketWordDot.bracket
  bodyChart : OneParamWeightedChartDot f p
  radius : ℝ
  coeff : table.indices → ℝ → ℝ → ℝ → ℝ
  radius_pos : 0 < radius
  radius_table : radius ≤ table.radius
  radius_body : radius ≤ bodyChart.radius
  identity : ∀ δ ∈ Icc (0:ℝ) 1, ∀ t y : ℝ, |t| ≤ radius → |y| ≤ radius → ∀ l : Fin m,
    δ*f (δ*t) (y+p) l = ∑ k : table.indices, coeff k δ t y*
      (δ^(oneParamBracketWordDegreeDot k.1)*oneParamLineBracketWordDot f B k.1 (y+p) l)
  analytic_neighborhood : ∀ k : table.indices,
    ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) radius,
      AnalyticAt ℝ (fun z : ℝ×(ℝ×ℝ) => coeff k z.1 z.2.1 z.2.2) x
  jets : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k : table.indices,
    ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) radius,
      ‖iteratedFDeriv ℝ n (fun z : ℝ×(ℝ×ℝ) => coeff k z.1 z.2.1 z.2.2) x‖ ≤ M

theorem oneParamWordBodyChart_exists_dot {m : ℕ}
    (f : ℝ → ℝ → Fin m → ℝ) (p : ℝ)
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
    (hf : ∀ k, AnalyticAt ℝ (fun z : ℝ×ℝ => f z.1 z.2 k) (0,p)) :
    Nonempty (OneParamWordBodyChartDot f p B) := by
  let a := oneParamLineBracketWordDot f B
  let d := oneParamBracketWordDegreeDot
  let join := OneParamBracketWordDot.bracket
  let leaf := OneParamBracketWordDot.leaf
  have ha : ∀ w k, AnalyticAt ℝ (fun y => a w y k) p :=
    oneParamLineBracketWord_coordinate_analytic_dot f B p hf
  have hd : ∀ i j, d (join i j) ≤ d i+d j := fun _ _ => le_rfl
  obtain ⟨T⟩ := oneParamBracketTable_exists_dot p a d join ha hd
  obtain ⟨C⟩ := oneParamWeightedChart_exists_dot f p hf
  have hleaf : ∀ j y l, a (leaf j) y l = ordinaryTaylorCoeffDot (fun t => f t y l) j :=
    fun _ _ _ => rfl
  have hdegree : ∀ j, d (leaf j) = j+1 := fun _ => rfl
  obtain ⟨r,b,hr,hRT,hRC,hEq,hAnal,hJet⟩ :=
    oneParamWeightedChart_selected_normalized_body_dot T C leaf hleaf hdegree
  exact ⟨⟨T,C,r,b,hr,hRT,hRC,hEq,hAnal,hJet⟩⟩

/-- The chosen actual scaled words obey the very same supplied
bilinear bracket, with the finite analytic scaled structure
coefficients of their selected table. -/
theorem oneParamWordBodyChart_scaled_bracket_dot {m : ℕ}
    {f : ℝ → ℝ → Fin m → ℝ} {p : ℝ}
    {B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ)}
    (A : OneParamWordBodyChartDot f p B) (δ : ℝ)
    (i j : A.table.indices) {x : ℝ} (hx : x ∈ Metric.closedBall p A.table.radius) :
    B (δ^(oneParamBracketWordDegreeDot i.1) • oneParamLineBracketWordDot f B i.1 x)
      (δ^(oneParamBracketWordDegreeDot j.1) • oneParamLineBracketWordDot f B j.1 x) =
    ∑ k : A.table.indices, oneParamBracketScaledCoeffDot A.table δ i j k x •
      (δ^(oneParamBracketWordDegreeDot k.1) • oneParamLineBracketWordDot f B k.1 x) := by
  have hW : B (oneParamLineBracketWordDot f B i.1 x) (oneParamLineBracketWordDot f B j.1 x) =
      oneParamLineBracketWordDot f B (OneParamBracketWordDot.bracket i.1 j.1) x := rfl
  rw [B.map_smul,smul_apply,map_smul,smul_smul,←pow_add,hW]
  funext l
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    oneParamBracket_scaled_identity_dot A.table δ i j hx l

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → ℝ → G)

/-- Instantiate the finite original graded word/body chart with the
actual one-real-parameter group family and its actual left increment
derivative. The supplied constant coordinate bracket is to be the
actual Lie bracket for the eventual Lie-group application; that
intrinsic identification is not a premise discharged here. -/
theorem oneParamLine_actual_word_bodyChart_dot {m : ℕ}
    (coord : E →L[ℝ] (Fin m→ℝ))
    (B : (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ))
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g) (p : ℝ) (hp : p ∈ K) :
    Nonempty (OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g coord) p B) :=
  oneParamWordBodyChart_exists_dot (oneParamLineBodyCoordinateDot C g coord) p B
    (fun k => oneParamLine_body_coordinate_analytic_dot C g coord K hg p hp k)

end Actual

#check oneParamLineTaylor_coefficient_analytic_dot
#print axioms oneParamLineTaylor_coefficient_analytic_dot
#check OneParamBracketWordDot
#print axioms OneParamBracketWordDot
#check oneParamBracketWordDegreeDot
#print axioms oneParamBracketWordDegreeDot
#check oneParamBracketWordValueDot
#print axioms oneParamBracketWordValueDot
#check oneParamBracketWord_analytic_dot
#print axioms oneParamBracketWord_analytic_dot
#check oneParamLineTaylorLeafDot
#print axioms oneParamLineTaylorLeafDot
#check oneParamLineBracketWordDot
#print axioms oneParamLineBracketWordDot
#check oneParamLineBracketWord_coordinate_analytic_dot
#print axioms oneParamLineBracketWord_coordinate_analytic_dot
#check OneParamWordBodyChartDot
#print axioms OneParamWordBodyChartDot
#check oneParamWordBodyChart_exists_dot
#print axioms oneParamWordBodyChart_exists_dot
#check oneParamWordBodyChart_scaled_bracket_dot
#print axioms oneParamWordBodyChart_scaled_bracket_dot
#check oneParamLine_actual_word_bodyChart_dot
#print axioms oneParamLine_actual_word_bodyChart_dot

end Wigner.Supplement51.Parametric
