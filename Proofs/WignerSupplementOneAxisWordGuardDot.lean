module
public import WignerSupplementOneAxisSafeChartDot

@[expose] public section

/-! # Uniform positive-chart guard for the actual alternating word

The globally smooth safe formulas give a continuous guard on compact
parameters and all four atom coordinates. At η=0 every raw denominator,
radicand and product scalar equals 1, while the cubic scale is ≥1/3.
A genuine common positive tube is selected before any dyadic atom.
On that tube the safe word is EXACTLY the actual normalized word. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology

abbrev LineJoint := ((ℝ × ℝ) × LineRawPoint) × ℝ

-- The explicit seeds avoid any hidden condition on the dyadic signs.
def lineSeed0 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  if flip then -lineSafeCurve e σ k η (t 0) else lineSafeCurve e σ k η (t 0)
def lineSeed1 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  if flip then lineSafeCurve e σ k η (t 1) else -lineSafeCurve e σ k η (t 1)
def lineSeed2 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  if flip then -lineSafeCurve e σ k η (t 2) else lineSafeCurve e σ k η (t 2)
def lineSeed3 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  if flip then lineSafeCurve e σ k η (t 3) else -lineSafeCurve e σ k η (t 3)

def lineSafe01 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  lineSafeProduct e σ k η (lineSeed0 e σ k η flip t) (lineSeed1 e σ k η flip t)

def lineSafe012 (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  lineSafeProduct e σ k η (lineSafe01 e σ k η flip t) (lineSeed2 e σ k η flip t)

def lineSafeWord (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :=
  lineSafeProduct e σ k η (lineSafe012 e σ k η flip t) (lineSeed3 e σ k η flip t)

def lineSafeWordJoint (e : ℝ) (flip : Bool) (p : LineJoint) : LineRawPoint :=
  lineSafeWord e p.1.1.1 p.1.1.2 p.2 flip p.1.2

@[fun_prop]
theorem lineSafeWordJoint_smooth_dot (e : ℝ) (flip : Bool) :
    ContDiff ℝ ∞ (lineSafeWordJoint e flip) := by
  cases flip <;>
    unfold lineSafeWordJoint lineSafeWord lineSafe012 lineSafe01
      lineSeed0 lineSeed1 lineSeed2 lineSeed3 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    fun_prop

def linePairScore (e σ k η : ℝ) (r s : LineRawPoint) : ℝ :=
  min (lineRad e σ k η (lineUncorrect σ r))
    (min (lineRad e σ k η (lineUncorrect σ s))
      (lineRawProductScalar e σ k η (lineUncorrect σ r) (lineUncorrect σ s)))

def lineCurveScore (e σ k η : ℝ) (t : LineRawPoint) : ℝ :=
  min (lineCubicScale σ)
    (min (lineRawDen e σ k (η*t 0))
      (min (lineRawDen e σ k (η*t 1))
        (min (lineRawDen e σ k (η*t 2)) (lineRawDen e σ k (η*t 3)))))

def lineWordScore (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) : ℝ :=
  min (lineCurveScore e σ k η t)
    (min (linePairScore e σ k η (lineSeed0 e σ k η flip t) (lineSeed1 e σ k η flip t))
      (min (linePairScore e σ k η (lineSafe01 e σ k η flip t) (lineSeed2 e σ k η flip t))
        (linePairScore e σ k η (lineSafe012 e σ k η flip t) (lineSeed3 e σ k η flip t))))

@[fun_prop]
theorem linePairScore_continuous_dot (e : ℝ) :
    Continuous (fun p : LineSafePairInput =>
      linePairScore e p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold linePairScore lineRad lineUncorrect lineCubicScale
    lineRawProductScalar lineRawA lineTrace lineV
    lineBasisX lineBasisY lineBasisW lineBasisZ
  simp_rw [Matrix.det_fin_two,lineH]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  fun_prop

theorem lineWordScore_continuous_dot (e : ℝ) (flip : Bool) :
    Continuous (fun p : LineJoint =>
      lineWordScore e p.1.1.1 p.1.1.2 p.2 flip p.1.2) := by
  cases flip <;>
    unfold lineWordScore lineCurveScore lineCubicScale lineRawDen
      lineSafe012 lineSafe01 lineSeed0 lineSeed1 lineSeed2 lineSeed3 <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem linePairScore_eta_zero_dot (e σ k : ℝ) (r s : LineRawPoint) :
    linePairScore e σ k 0 r s=1 := by
  norm_num [linePairScore,lineRad,lineRawProductScalar,lineRawA,lineTrace,lineV,
    lineBasisX,lineBasisY,lineBasisW,lineBasisZ]

theorem lineWordScore_eta_zero_dot (e σ k : ℝ) (flip : Bool) (t : LineRawPoint) :
    lineWordScore e σ k 0 flip t=min (lineCubicScale σ) 1 := by
  simp [lineWordScore,lineCurveScore,lineRawDen,linePairScore_eta_zero_dot]

/-- A common actual guard for all parameters and both orientations,
not separate constants selected after the annular truncation. -/
theorem lineWord_guard_uniform_dot (e L : ℝ) :
    ∃ η₀ : ℝ, 0<η₀ ∧
      ∀ (σ k : ℝ) (t : LineRawPoint), σ∈Icc (0:ℝ) 1 →
        k∈Icc (-(1/2:ℝ)) (1/2) → ‖t‖≤L →
      ∀ η : ℝ, |η|≤η₀ → ∀ flip : Bool,
        1/4<lineWordScore e σ k η flip t := by
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)) ×ˢ
    Metric.closedBall (0:LineRawPoint) L
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have h (flip : Bool) :
      ∃ a : ℝ, 0<a ∧ ∀ p∈K, ∀ η : ℝ, |η|≤a →
        1/4<lineWordScore e p.1.1 p.1.2 η flip p.2 := by
    let F := fun p : LineJoint=>lineWordScore e p.1.1.1 p.1.1.2 p.2 flip p.1.2
    have hc : Continuous F := lineWordScore_continuous_dot e flip
    apply compact_tube (p:=fun z : LineJoint=>1/4<F z) hK
    intro p hp
    have hpσ : p.1.1≤1 := hp.1.1.2
    have h0 : 1/4<F (p,0) := by
      change 1/4<lineWordScore e p.1.1 p.1.2 0 flip p.2
      rw [lineWordScore_eta_zero_dot]
      exact lt_min ((by norm_num : (1/4:ℝ)<1/3).trans_le
        (lineCubicScale_lower_dot hpσ)) (by norm_num)
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
  obtain ⟨a,ha,h₁⟩ := h false
  obtain ⟨b,hb,h₂⟩ := h true
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro σ k t hσ hk ht η hη flip
  have hp : ((σ,k),t)∈K :=
    ⟨⟨hσ,hk⟩,by simpa [Metric.mem_closedBall,dist_zero_right] using ht⟩
  cases flip
  · exact h₁ _ hp η (hη.trans (min_le_left _ _))
  · exact h₂ _ hp η (hη.trans (min_le_right _ _))

theorem linePairScore_guard_dot {e σ k η : ℝ} {r s : LineRawPoint}
    (h : 1/4<linePairScore e σ k η r s) :
    (1/4≤lineRad e σ k η (lineUncorrect σ r)) ∧
      (1/4≤lineRad e σ k η (lineUncorrect σ s)) ∧ lineGoodPair e σ k η r s := by
  unfold linePairScore at h
  obtain ⟨hr,hs⟩ := lt_min_iff.mp h
  obtain ⟨ht,hp⟩ := lt_min_iff.mp hs
  exact ⟨hr.le,ht.le,(by positivity : (0:ℝ)≤1/4).trans hr.le,
    (by positivity : (0:ℝ)≤1/4).trans ht.le,
    (by positivity : (0:ℝ)≤1/4).trans hp.le⟩

theorem lineSafeWord_exact_dot {e σ k η : ℝ} {flip : Bool} {t : LineRawPoint}
    (h : 1/4<lineWordScore e σ k η flip t) :
    lineSafeWord e σ k η flip t=if flip then lineMinusWord e σ k η t
      else linePlusWord e σ k η t := by
  unfold lineWordScore at h
  obtain ⟨hc,hp⟩ := lt_min_iff.mp h
  obtain ⟨h₁,hq⟩ := lt_min_iff.mp hp
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hq
  unfold lineCurveScore at hc
  obtain ⟨hσ,hd⟩ := lt_min_iff.mp hc
  obtain ⟨hd₀,hd⟩ := lt_min_iff.mp hd
  obtain ⟨hd₁,hd⟩ := lt_min_iff.mp hd
  obtain ⟨hd₂,hd₃⟩ := lt_min_iff.mp hd
  obtain ⟨h₁r,h₁s,_⟩ := linePairScore_guard_dot h₁
  obtain ⟨h₂r,h₂s,_⟩ := linePairScore_guard_dot h₂
  obtain ⟨h₃r,h₃s,_⟩ := linePairScore_guard_dot h₃
  unfold lineSafeWord
  rw [lineSafeProduct_eq_dot hσ.le h₃r h₃s]
  unfold lineSafe012
  rw [lineSafeProduct_eq_dot hσ.le h₂r h₂s]
  unfold lineSafe01
  rw [lineSafeProduct_eq_dot hσ.le h₁r h₁s]
  unfold lineSeed0 lineSeed1 lineSeed2 lineSeed3
  rw [lineSafeCurve_eq_dot hσ.le hd₀.le,lineSafeCurve_eq_dot hσ.le hd₁.le,
    lineSafeCurve_eq_dot hσ.le hd₂.le,lineSafeCurve_eq_dot hσ.le hd₃.le]
  cases flip <;> rfl

#print axioms lineSafeWordJoint_smooth_dot
#print axioms linePairScore_continuous_dot
#print axioms lineWordScore_continuous_dot
#print axioms linePairScore_eta_zero_dot
#print axioms lineWordScore_eta_zero_dot
#print axioms lineWord_guard_uniform_dot
#print axioms linePairScore_guard_dot
#print axioms lineSafeWord_exact_dot
end Wigner.SupplementLine
end
