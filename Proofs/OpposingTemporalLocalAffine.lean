module
public import OpposingTemporalLocalGuard

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {ι : Type} {a b c d z₀ z₁ : ℝ} {Θ : ι → Phase}

theorem Control.spatial_real {S : Set (ℝ × Plane)} {F : ι → RealFamily}
    (h : Control S (fun i => Function.uncurry (F i))) (j : Bool) :
    Control S (fun i => Function.uncurry (coord j (F i))) :=
  h.dir (0,axis j)

theorem Control.tail (h : Control (regionBox a b c d z₀ z₁) (fun i => phaseFunction (Θ i)))
    (hs : ∀ i, RegularFamily (view (Θ i))) (hz : z₀ ≤ z₁) (ht : c ≤ d) :
    ∃ R N, 1 ≤ R ∧ 0 ≤ N ∧ ∀ i, ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R N (Θ i z w) := by
  have h₁ := Control.spatial_real (F:=fun i => view (Θ i)) h false
  have h₂ := h₁.spatial_real false
  have h₃ := h₂.spatial_real false
  obtain ⟨A,hA,ha⟩ := h₁.value
  obtain ⟨B,hB,hb⟩ := h₂.value
  obtain ⟨D,hD,hd⟩ := h₃.value
  refine ⟨1+2*A,B+D,le_add_of_nonneg_right (by positivity),by positivity,?_⟩
  intro i w hw z hz'
  rw [uIcc_of_le hz] at hz'
  have g₁ := coord.smooth (hs i) false
  have g₂ := coord.smooth g₁ false
  have g₃ := coord.smooth g₂ false
  refine ⟨fun t => coord false (view (Θ i)) w (z,t),
    fun t => coord false (coord false (view (Θ i))) w (z,t),
    fun t => coord false (coord false (coord false (view (Θ i)))) w (z,t),
    ⟨fun t _ => coord.second (hs i) w z t,fun t _ => coord.second g₁ w z t,
      fun t _ => coord.second g₂ w z t,fun t _ =>
        (coord.second g₃ w z t).continuousAt.continuousWithinAt⟩,?_⟩
  intro t ht'
  rw [uIcc_of_le ht] at ht'
  have hp : (w,z,t) ∈ regionBox a b c d z₀ z₁ := ⟨hw,hz',ht'⟩
  simp only [Real.norm_eq_abs] at ha hb hd
  exact ⟨(ha i _ hp).trans (by linarith),(hb i _ hp).trans (le_add_of_nonneg_right hD),
    (hd i _ hp).trans (le_add_of_nonneg_left hB)⟩

theorem Control.gradient_general
    (h : Control (regionBox a b c d z₀ z₁) (fun i => phaseFunction (Θ i)))
    (hs : ∀ i, RegularFamily (view (Θ i))) {R : ℝ} (hR : 1 ≤ R) (j : Bool) :
    Control (Icc a b ×ˢ box c d z₀ z₁)
      (fun u : ι × ↥(band R) => Function.uncurry (generalGradient (Θ u.1) j u.2)) := by
  have hc := (Control.spatial_real (F:=fun i => view (Θ i)) h j).pre
    (fun u : ι × ↥(band R) => u.1)
  have hx := Control.const (regionBox a b c d z₀ z₁)
    (u:=fun u : ι × ↥(band R) => (u.2:ℝ) * (axis j).2)
    (show 0 ≤ (R+1)*|(axis j).2| by positivity) (fun u => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr u.2.property) (abs_nonneg _))
  have he (u : ι × ↥(band R)) : Function.uncurry (generalGradient (Θ u.1) j u.2) =
      fun p : ℝ × Plane => Complex.ofRealCLM
        (coord j (view (Θ u.1)) p.1 p.2 - (u.2:ℝ) * (axis j).2) := by
    funext p
    change (grad (phi (Θ u.1) u.2 p.1) j p.2 : ℂ) = _
    rw [phi_grad (hs u.1)]
    rfl
  simp_rw [he]
  exact (hc.sub hx).linear Complex.ofRealCLM

theorem Control.regular_general
    (h : Control (regionBox a b c d z₀ z₁) (fun i => phaseFunction (Θ i)))
    (hs : ∀ i, RegularFamily (view (Θ i))) (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ i, ∀ x ∈ band R, ∀ w ∈ [[a,b]], Stationary.regular (box c d z₀ z₁) B n (phi (Θ i) x w) := by
  obtain ⟨U,hu,hU⟩ := (h.gradient_general hs hR true).ordinary n
  obtain ⟨V,_,hV⟩ := (h.gradient_general hs hR false).ordinary n
  rw [uIcc_of_le hab]
  refine ⟨max U V,hu.trans (le_max_left _ _),fun i x hx w hw => ⟨phi_diff (hs i) x w,?_⟩⟩
  rintro (_|_)
  · exact ((hV (i,⟨x,hx⟩) w hw).increase (le_max_right _ _)).jet
      ((gradient_parametric (hs i) false).fixed x)
  · exact ((hU (i,⟨x,hx⟩) w hw).increase (le_max_left _ _)).jet
      ((gradient_parametric (hs i) true).fixed x)

end Flandrin.OpposingTemporal.Stationary.Local
