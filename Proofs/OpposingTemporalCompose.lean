module
public import OpposingTemporalInverseJet

@[expose] public section

/-!
Two-jet estimates for substitution of U = U(z,w). The multiplier is
explicit and only uses the first two Fréchet derivatives before
substitution and those of the scalar function U.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

def liftGraph (g : RealMap) (p : Plane) : Plane := (g p,p.2)
def liftVector (g : RealMap) (v p : Plane) : Plane := (directional g v p,v.2)

variable {f g : RealMap} {A B : ℝ} {p : Plane}

theorem lift_derivative (hg : ContDiff ℝ ∞ g) (p : Plane) :
    HasFDerivAt (liftGraph g) ((fderiv ℝ g p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  ((hg.differentiable (by simp)) p).hasFDerivAt.prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

theorem directional.chain (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Plane) :
    directional (f ∘ liftGraph g) v = fun q =>
    fderiv ℝ f (liftGraph g q) (liftVector g v q) := by
  funext q
  rw [directional,(((hf.differentiable (by simp)) _).hasFDerivAt.comp q
    (lift_derivative hg q)).fderiv]
  rfl

theorem directional.chain₂ (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v u p : Plane) :
    directional (directional (f ∘ liftGraph g) v) u p =
    directional (directional f (liftVector g v p)) (liftVector g u p) (liftGraph g p) +
    directional f (directional (directional g v) u p,0) (liftGraph g p) := by
  have hd := (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp))
    _).hasFDerivAt.comp p (lift_derivative hg p)
  have hv := (((directional.smooth hg v).differentiable (by simp)) p).hasFDerivAt.prodMk
    (hasFDerivAt_const (𝕜:=ℝ) v.2 p)
  have he : fderiv ℝ (fun q => fderiv ℝ f (liftGraph g q) (liftVector g v q)) p =
      _ := (hd.clm_apply hv).fderiv
  rw [chain hf hg,directional.second hf]
  unfold directional
  rw [he]
  simp [liftVector,directional]
  exact add_comm _ _

theorem Envelope.lift (h : Envelope B p g) (v : Plane) :
    ‖liftVector g v p‖ ≤ (1+B)*‖v‖ := by
  have hb := h.nonneg
  rw [liftVector,Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    exact (h.grad v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right hb))

def composeCost (A B : ℝ) := A+A*(1+B)+A*(1+B)^2+A*B

theorem Envelope.compose (h : Envelope A (liftGraph g p) f) (k : Envelope B p g) :
    Envelope (composeCost A B) p (f ∘ liftGraph g) := by
  have ha := h.nonneg
  have hb := k.nonneg
  refine ⟨h.smooth.comp (k.smooth.prodMk contDiff_snd),h.value.trans ?_,fun v => ?_,fun v u => ?_⟩
  · unfold composeCost
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · rw [directional.chain h.smooth k.smooth]
    have he := (h.grad _).trans (mul_le_mul_of_nonneg_left (k.lift v) ha)
    rw [← mul_assoc] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold composeCost
    exact ((le_add_of_nonneg_left ha).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · rw [directional.chain₂ h.smooth k.smooth]
    have h₁ := (h.hess _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (k.lift v) ha) (k.lift u) (norm_nonneg _) (by positivity))
    have h₂ : ‖((directional (directional g v) u p,0):Plane)‖ ≤ B*‖v‖*‖u‖ := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
      exact k.hess v u
    have h₃ := (h.grad _).trans (mul_le_mul_of_nonneg_left h₂ ha)
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
    unfold composeCost
    nlinarith only [show 0 ≤ (A+A*(1+B))*‖v‖*‖u‖ by positivity]

end Flandrin.OpposingTemporal.Stationary
