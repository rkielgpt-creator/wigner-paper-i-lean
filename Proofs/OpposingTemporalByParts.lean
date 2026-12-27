module
public import OpposingTemporalField

@[expose] public section

/-!
An exact integration-by-parts identity and its iteration. The integrations
are over the plane, so there is no boundary term. Each step transfers one
derivative, lowers the growth order by one, and preserves compact support.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

variable {S : Set Plane} {W : Plane → ℝ} {d : ℤ} {B C : ℝ} {n : ℕ}
    {f g E : Scalar} {X : Field E}

def Field.step (X : Field E) (f : Scalar) : Scalar :=
  X.a * f - dir true (X.b * f) - dir false (X.c * f)

theorem Field.step_support (X : Field E) (f : Scalar) : tsupport (X.step f) ⊆ tsupport f := by
  have hd (i : Bool) (g : Scalar) : tsupport (dir i (g*f)) ⊆ tsupport f :=
    (tsupport_fderiv_apply_subset ℝ (f:=g*f) (axis i)).trans tsupport_mul_subset_right
  exact (tsupport_sub _ _).trans (union_subset ((tsupport_sub _ _).trans
    (union_subset tsupport_mul_subset_right (hd true X.b))) (hd false X.c))

theorem Field.step_compact (X : Field E) (hf : HasCompactSupport f) : HasCompactSupport (X.step f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact
    ((subset_tsupport _).trans (X.step_support f))

theorem Field.bounded.restrict (hX : X.bounded S W B (n+1)) : X.bounded S W B n :=
  ⟨hX.1.restrict,hX.2.1.restrict,hX.2.2.restrict⟩

theorem Field.bounded.step (hX : X.bounded S W B (n+1))
    (hw : ∀ z ∈ S, 1 ≤ W z) (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : Sym S W d C (n+1) f) :
    Sym S W (d-1) (3*2^(n+1)*B*C) n (X.step f) := by
  have ha := (hX.1.mul hf hw hB hC).restrict
  have hb := (hX.2.1.mul hf hw hB hC).derivative true
  have hc := (hX.2.2.mul hf hw hB hC).derivative false
  rw [show d-1 = -1+d by ring, show 3*2^(n+1)*B*C =
    2^(n+1)*B*C + 2^(n+1)*B*C + 2^(n+1)*B*C by ring]
  exact (ha.sub hb).sub hc

theorem compact_integrable (hE : Continuous E) (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => E z * f z) :=
  (hE.mul hf).integrable_of_hasCompactSupport hs.mul_left

theorem dir_integral (hE : Differentiable ℝ E) (hf : Differentiable ℝ f) (hs : HasCompactSupport f)
    (i : Bool) (hcE : Continuous (dir i E)) (hcf : Continuous (dir i f)) :
    (∫ z, dir i E z * f z) = - ∫ z, E z * dir i f z := by
  let : (volume : Measure Plane).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=(volume : Measure Plane)) (f:=E) (g:=f) (v:=axis i)
    (compact_integrable hcE hf.continuous hs)
    (compact_integrable hE.continuous hcf (hs.fderiv_apply ℝ (axis i)))
    (compact_integrable hE.continuous hf.continuous hs) (fun z _ => hE z) (fun z _ => hf z)
  exact neg_eq_iff_eq_neg.mp h.symm

theorem Field.step_integral (hX : X.bounded S W B (n+1))
    (hw : ∀ z ∈ S, 1 ≤ W z) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hE : Differentiable ℝ E) (hcE : ∀ i, Continuous (dir i E))
    (hf : Sym S W d C (n+1) f) (hs : HasCompactSupport f) :
    (∫ z, E z * f z) = ∫ z, E z * X.step f z := by
  have ha := hX.1.mul hf hw hB hC
  have hb := hX.2.1.mul hf hw hB hC
  have hc := hX.2.2.mul hf hw hB hC
  have hs' (g : Scalar) : HasCompactSupport (g*f) := hs.mul_left
  have hb' := (hb.derivative true).cont
  have hc' := (hc.derivative false).cont
  have ia := compact_integrable hE.continuous ha.cont (hs' _)
  have ib := compact_integrable (hcE true) hb.cont (hs' _)
  have ic := compact_integrable (hcE false) hc.cont (hs' _)
  have ib' := compact_integrable hE.continuous hb' ((hs' X.b).fderiv_apply ℝ (axis true))
  have ic' := compact_integrable hE.continuous hc' ((hs' X.c).fderiv_apply ℝ (axis false))
  calc
    _ = ∫ z, (E z * (X.a*f) z + dir true E z * (X.b*f) z +
          dir false E z * (X.c*f) z) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact (congrArg (· * f z) (X.rule z)).trans (by simp only [Pi.mul_apply]; ring)
    _ = _ := by
      simp only [step, Pi.sub_apply, mul_sub]
      have iab := ia.fun_add ib
      have iab' : Integrable (fun z => E z * (X.a*f) z - E z * dir true (X.b*f) z) := ia.sub ib'
      rw [integral_add iab ic,integral_add ia ib,
        dir_integral hE hb.diff (hs' _) true (hcE true) hb',
        dir_integral hE hc.diff (hs' _) false (hcE false) hc',
        integral_sub iab' ic',integral_sub ia ib',sub_eq_add_neg,sub_eq_add_neg]

def iterCost (B : ℝ) : ℕ → ℝ := Nat.rec 1 (fun n k => k * (3*2^(n+1)*B))

theorem iterCost.nonneg (hB : 0 ≤ B) (n : ℕ) : 0 ≤ iterCost B n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (by positivity)

theorem Field.iterate (hX : X.bounded S W B n)
    (hw : ∀ z ∈ S, 1 ≤ W z) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hE : Differentiable ℝ E) (hcE : ∀ i, Continuous (dir i E))
    (hf : Sym S W d C n f) (hs : HasCompactSupport f) (ht : tsupport f ⊆ S) :
    ∃ g, Sym S W (d-n) (iterCost B n*C) 0 g ∧ tsupport g ⊆ S ∧
      (∫ z, E z * f z) = ∫ z, E z * g z := by
  induction n generalizing d C f with
  | zero =>
    rw [Nat.cast_zero,sub_zero,show iterCost B 0 = 1 from rfl,one_mul]
    exact ⟨f,hf,ht,rfl⟩
  | succ n ih =>
    obtain ⟨g,hg,htg,he⟩ := ih hX.restrict (show 0 ≤ 3*2^(n+1)*B*C by positivity)
      (hX.step hw hB hC hf) (X.step_compact hs) ((X.step_support f).trans ht)
    rw [show d-↑(n+1) = d-1-(n:ℤ) by push_cast; ring,
      show iterCost B (n+1)*C = iterCost B n * (3*2^(n+1)*B*C) from mul_assoc _ _ _]
    exact ⟨g,hg,htg,(Field.step_integral hX hw hB hC hE hcE hf hs).trans he⟩

end Flandrin.OpposingTemporal.Stationary
