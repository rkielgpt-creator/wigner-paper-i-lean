module
public import WignerSupplementCompactCoefficientDerivativeContinuityDot

@[expose] public section

/-! Joint continuity of actual directional jets under a small
grammar of analytic operations. The external coefficient
parameter has only product topology. For each parameter, the
function is genuinely analytic in the finite word parameter.
For every fixed direction and finite derivative order, its
actual line derivative is jointly continuous in parameter and
base point. This is the input to the compact analytic finite
type witness, not the rank or TV estimate itself. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Set
open scoped Topology ContDiff BigOperators

variable {Θ V E F : Type*} [TopologicalSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def paperDirectionalJetDot (f : Θ→V→E) (n : ℕ) (v : V) (z : Θ×V) : E :=
  iteratedDeriv n (fun t : ℝ=>f z.1 (z.2+t•v)) 0

structure PaperJointDirectionalAnalyticDot (f : Θ→V→E) (K : Set Θ) (U : Set V) : Prop where
  analytic : ∀ θ∈K,∀ x∈U,AnalyticAt ℝ (f θ) x
  jets : ∀ (n : ℕ) (v : V),ContinuousOn (paperDirectionalJetDot f n v) (K×ˢ U)

theorem paperJointDirectionalAnalytic_line_dot {f : Θ→V→E} {K : Set Θ} {U : Set V}
    (h : PaperJointDirectionalAnalyticDot f K U) (θ : Θ) (hθ : θ∈K) (x v : V) (hx : x∈U) :
    AnalyticAt ℝ (fun t : ℝ=>f θ (x+t•v)) 0 := by
  have hL : AnalyticAt ℝ (fun t : ℝ=>x+t•v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hAt : AnalyticAt ℝ (f θ) (x+(0:ℝ)•v) := by simpa only [zero_smul,add_zero] using h.analytic θ hθ x hx
  exact hAt.comp (f := fun t : ℝ => x+t•v) (x := 0) hL

theorem paperJointDirectionalAnalytic_const_dot (K : Set Θ) (U : Set V) (c : E) :
    PaperJointDirectionalAnalyticDot (fun _ : Θ=>fun _ : V=>c) K U := by
  refine ⟨fun _ _ _ _=>analyticAt_const,?_⟩
  intro n v
  cases n with
  | zero =>
    have he : paperDirectionalJetDot (fun _ : Θ => fun _ : V => c) 0 v =
        (fun _ : Θ×V => c) := by funext z; simp [paperDirectionalJetDot]
    rw [he]
    exact continuousOn_const
  | succ n =>
    have he : paperDirectionalJetDot (fun _ : Θ=>fun _ : V=>c) (n+1) v =
        (fun _ : Θ×V=>0) := by
      funext z
      simp [paperDirectionalJetDot,iteratedDeriv_const]
    rw [he]
    exact continuousOn_const

theorem paperJointDirectionalAnalytic_add_dot [CompleteSpace E] {f g : Θ→V→E} {K : Set Θ} {U : Set V}
    (hf : PaperJointDirectionalAnalyticDot f K U) (hg : PaperJointDirectionalAnalyticDot g K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>f θ x+g θ x) K U := by
  refine ⟨fun θ hθ x hx=>(hf.analytic θ hθ x hx).add (hg.analytic θ hθ x hx),?_⟩
  intro n v
  apply ((hf.jets n v).add (hg.jets n v)).congr
  intro z hz
  unfold paperDirectionalJetDot
  exact iteratedDeriv_fun_add
    (paperJointDirectionalAnalytic_line_dot hf z.1 hz.1 z.2 v hz.2).contDiffAt
    (paperJointDirectionalAnalytic_line_dot hg z.1 hz.1 z.2 v hz.2).contDiffAt

theorem paperJointDirectionalAnalytic_clm_dot [CompleteSpace E] (L : E→L[ℝ] F) {f : Θ→V→E} {K : Set Θ} {U : Set V}
    (hf : PaperJointDirectionalAnalyticDot f K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>L (f θ x)) K U := by
  refine ⟨fun θ hθ x hx=>(L.analyticAt _).comp (hf.analytic θ hθ x hx),?_⟩
  intro n v
  apply (L.continuous.comp_continuousOn (hf.jets n v)).congr
  intro z hz
  unfold paperDirectionalJetDot
  exact paperIteratedDeriv_clm_comp_dot L n (fun t : ℝ=>f z.1 (z.2+t•v)) 0
    (paperJointDirectionalAnalytic_line_dot hf z.1 hz.1 z.2 v hz.2).contDiffAt

theorem paperJointDirectionalAnalytic_smul_dot {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [CompleteSpace E] [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    {f : Θ→V→R} {g : Θ→V→E} {K : Set Θ} {U : Set V}
    (hf : PaperJointDirectionalAnalyticDot f K U) (hg : PaperJointDirectionalAnalyticDot g K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>f θ x • g θ x) K U := by
  refine ⟨fun θ hθ x hx=>(hf.analytic θ hθ x hx).smul (hg.analytic θ hθ x hx),?_⟩
  intro n v
  have hC : ContinuousOn (fun z : Θ×V => ∑ i∈Finset.range (n+1),n.choose i •
      (paperDirectionalJetDot f i v z • paperDirectionalJetDot g (n-i) v z)) (K×ˢ U) := by
    apply continuousOn_finsetSum
    intro i _
    exact ((hf.jets i v).smul (hg.jets (n-i) v)).const_smul (n.choose i)
  apply hC.congr
  intro z hz
  unfold paperDirectionalJetDot
  have he :
      iteratedDeriv n (fun t : ℝ=>f z.1 (z.2+t•v) • g z.1 (z.2+t•v)) 0 =
        ∑ i∈Finset.range (n+1),n.choose i •
          (iteratedDeriv i (fun t : ℝ=>f z.1 (z.2+t•v)) 0 •
            iteratedDeriv (n-i) (fun t : ℝ=>g z.1 (z.2+t•v)) 0) := by
    change iteratedDeriv n ((fun t : ℝ=>f z.1 (z.2+t•v)) • (fun t : ℝ=>g z.1 (z.2+t•v))) 0=_
    simpa only [iteratedDerivWithin_univ] using
      (iteratedDerivWithin_smul (hx:=Set.mem_univ (0:ℝ)) (h:=uniqueDiffOn_univ)
        (paperJointDirectionalAnalytic_line_dot hf z.1 hz.1 z.2 v hz.2).contDiffAt.contDiffWithinAt
        (paperJointDirectionalAnalytic_line_dot hg z.1 hz.1 z.2 v hz.2).contDiffAt.contDiffWithinAt)
  exact he

theorem paperJointDirectionalAnalytic_mul_dot {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {f g : Θ→V→R} {K : Set Θ} {U : Set V}
    (hf : PaperJointDirectionalAnalyticDot f K U) (hg : PaperJointDirectionalAnalyticDot g K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>f θ x*g θ x) K U := by
  simpa only [smul_eq_mul] using paperJointDirectionalAnalytic_smul_dot hf hg

theorem paperJointDirectionalAnalytic_finsetSum_dot [CompleteSpace E] {I : Type*} (s : Finset I)
    (f : I→Θ→V→E) (K : Set Θ) (U : Set V)
    (hf : ∀ i∈s,PaperJointDirectionalAnalyticDot (f i) K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>∑ i∈s,f i θ x) K U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (paperJointDirectionalAnalytic_const_dot K U (0:E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact paperJointDirectionalAnalytic_add_dot (hf i (by simp))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

theorem paperJointDirectionalAnalytic_finsetProd_dot {I R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (s : Finset I) (f : I→Θ→V→R) (K : Set Θ) (U : Set V)
    (hf : ∀ i∈s,PaperJointDirectionalAnalyticDot (f i) K U) :
    PaperJointDirectionalAnalyticDot (fun θ x=>∏ i∈s,f i θ x) K U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      (paperJointDirectionalAnalytic_const_dot K U (1:R))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact paperJointDirectionalAnalytic_mul_dot (hf i (by simp))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

/-- Actual affine reparameterization of the analytic scalar
series, at an arbitrary base point, all finite derivative
orders, including the zero scale factor. -/
theorem paperAffineScalarComposition_iteratedDeriv_dot [CompleteSpace E] (f : ℝ→E)
    (x s : ℝ) (hf : AnalyticAt ℝ f x) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ=>f (x+s*t)) 0 = s^n • iteratedDeriv n f x := by
  let g := fun t : ℝ=>f (x+t)
  have hAt : AnalyticAt ℝ f (x+(0:ℝ)) := by simpa only [add_zero] using hf
  have hg : AnalyticAt ℝ g 0 := hAt.comp (analyticAt_const.add analyticAt_id)
  have hScale := ordinaryTaylorCoeff_actual_scale_dot g hg s n
  have hFac : (n.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hFactor (w : ℝ→E) : (n.factorial:ℝ) • ordinaryTaylorCoeffDot w n=iteratedDeriv n w 0 := by
    rw [ordinaryTaylorCoeffDot,smul_smul,mul_inv_cancel₀ hFac,one_smul]
  calc
    _ = (n.factorial:ℝ) • ordinaryTaylorCoeffDot (fun t=>g (s*t)) n := (hFactor _).symm
    _ = (n.factorial:ℝ) • (s^n • ordinaryTaylorCoeffDot g n) := by rw [hScale]
    _ = s^n • iteratedDeriv n g 0 := by rw [smul_comm,hFactor]
    _ = _ := by simp only [g,iteratedDeriv_comp_const_add,add_zero]

/-- Atomic scalar-parameter analytic series whose actual
coefficients vary continuously in product topology. Fixed
affine parameter map may freeze a letter (zero linear part).
Joint actual arbitrary directional derivatives follow from
42 and the affine derivative identity. -/
theorem paperJointDirectionalAnalytic_coeffAffine_dot [CompleteSpace E]
    (a : Θ→ℕ→E) (K : Set Θ) (U : Set V) (C B : ℝ)
    (hC : 0≤C) (hB : 1≤B)
    (ha : ContinuousOn a K) (hBox : ∀ θ∈K,a θ∈paperGeometricCoefficientBoxDot E C B)
    (c : ℝ) (L : V→L[ℝ] ℝ) (hRange : ∀ x∈U,|c+L x|<1/(2*B)) :
    PaperJointDirectionalAnalyticDot
      (fun θ x=>(paperScalarCoefficientFormalSeriesDot (a θ)).sum (c+L x)) K U := by
  let g := fun x : V=>c+L x
  let F := fun θ x=>(paperScalarCoefficientFormalSeriesDot (a θ)).sum (g x)
  have hG (x : V) : AnalyticAt ℝ g x := analyticAt_const.add (L.analyticAt x)
  have hF (θ : Θ) (hθ : θ∈K) (x : V) (hx : x∈U) :
      AnalyticAt ℝ (paperScalarCoefficientFormalSeriesDot (a θ)).sum (g x) :=
    paperScalarCoefficientFormalSeries_analyticAt_dot (a θ) C B hC hB (hBox θ hθ) (g x)
      ((hRange x hx).trans (by
        have hpos : 0<B := zero_lt_one.trans_le hB
        rw [one_div,mul_inv_rev]
        have hh := inv_pos.mpr hpos
        nlinarith only [hh]))
  refine ⟨fun θ hθ x hx=>(hF θ hθ x hx).comp (hG x),?_⟩
  intro n v
  let Φ := fun z : Θ×V=>(a z.1,g z.2)
  have hΦ₁ : ContinuousOn (fun z : Θ×V=>a z.1) (K×ˢ U) :=
    ha.comp continuous_fst.continuousOn (fun z hz=>hz.1)
  have hΦ₂ : ContinuousOn (fun z : Θ×V=>g z.2) (K×ˢ U) :=
    ((continuous_const.add L.continuous).comp continuous_snd).continuousOn
  have hΦ : ContinuousOn Φ (K×ˢ U) := hΦ₁.prodMk hΦ₂
  have hMap : MapsTo Φ (K×ˢ U)
      (paperGeometricCoefficientBoxDot E C B ×ˢ Ioo (-(1/(2*B))) (1/(2*B))) :=
    fun z hz=>⟨hBox z.1 hz.1,abs_lt.mp (hRange z.2 hz.2)⟩
  have hJet := (paperScalarCoefficientSeries_iteratedDeriv_joint_continuousOn_dot (E:=E) C B hC hB n).comp hΦ hMap
  have hCont := (continuousOn_const : ContinuousOn (fun _ : Θ×V=>(L v)^n) (K×ˢ U)).smul hJet
  apply hCont.congr
  intro z hz
  have he : (fun t : ℝ=>F z.1 (z.2+t•v)) =
      (fun t : ℝ=>(paperScalarCoefficientFormalSeriesDot (a z.1)).sum (g z.2+(L v)*t)) := by
    funext t
    dsimp only [F,g]
    rw [map_add,map_smul,smul_eq_mul]
    congr 1
    ring
  unfold paperDirectionalJetDot
  rw [show (fun t : ℝ=>(paperScalarCoefficientFormalSeriesDot (a z.1)).sum
      (c+L (z.2+t•v)))=(fun t : ℝ=>F z.1 (z.2+t•v)) from rfl,he]
  exact paperAffineScalarComposition_iteratedDeriv_dot _ (g z.2) (L v)
    (hF z.1 hz.1 z.2 hz.2) n

#print axioms paperJointDirectionalAnalytic_line_dot
#print axioms paperJointDirectionalAnalytic_add_dot
#print axioms paperJointDirectionalAnalytic_clm_dot
#print axioms paperJointDirectionalAnalytic_smul_dot
#print axioms paperJointDirectionalAnalytic_mul_dot
#print axioms paperJointDirectionalAnalytic_finsetSum_dot
#print axioms paperJointDirectionalAnalytic_finsetProd_dot
#print axioms paperAffineScalarComposition_iteratedDeriv_dot
#print axioms paperJointDirectionalAnalytic_coeffAffine_dot
end Wigner.SupplementPV.AnalyticWordControlDot
