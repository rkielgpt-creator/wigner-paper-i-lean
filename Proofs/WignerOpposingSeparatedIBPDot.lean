module
public import WignerOpposingSeparatedReciprocalDot
public import WignerOpposingTubeArbitraryIBPDot

@[expose] public section

/-! Exact application of the existing arbitrary-order IBP recurrence to
the full separated physical detuning phase. The amplitude is left as an
explicit smooth compact-supported input in this module; its actual
Gaussian coefficient/jet derivation is separate. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Set MeasureTheory
open scoped Interval ContDiff

def separatedActualReciprocalDot (b τ₀ E : ℝ) (p : SeparatedRootPointDot) (g : ℝ) : ℂ :=
  separatedReciprocalDot b (separatedSlopeLowerDot τ₀*E/4)
    (p+separatedGLineMapDot g)

def separatedActualBracketDot (b τ : ℝ) (p : SeparatedRootPointDot) (g : ℝ) : ℝ :=
  separatedRootBracketDot (angularT b τ (p 1*g)) (p 3) (p 4) (p 5)

def separatedActualPhaseDot (b τ R K n : ℝ) (p : SeparatedRootPointDot) (g : ℝ) : ℝ :=
  separatedRootPhaseDot b τ R K (p 1) (p 3) (p 4) (p 5) n g

theorem separatedActualReciprocal_facts_dot {b τ τ₀ E r : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hE : 0 < E)
    (p : SeparatedRootPointDot) (hp0 : p 0=1/τ) (hp2 : p 2=0)
    (hXY : E ≤ (p 3)^2+(p 4)^2) (hr : 0 ≤ r)
    (hr' : r ≤ separatedSlopeLowerDot τ₀/2)
    (hRatio : |p 4| ≤ r*|p 3| ∨ |p 3| ≤ r*|p 4|) {g : ℝ}
    (hg : |p 1*g| ≤ τ/4) :
    separatedActualReciprocalDot b τ₀ E p g*(separatedActualBracketDot b τ p g : ℂ)=1 := by
  have h := separatedRootBracket_uniform_dot hb hτ₀ hτ hg hr hr' hE hXY hRatio (p 5)
  let P := p+separatedGLineMapDot g
  have h0 : P 0=1/τ := by
    simpa [P,separatedGLineMap_apply_dot,separatedGDirectionDot,Pi.single_apply] using hp0
  have h1 : P 1=p 1 := by
    simp [P,separatedGLineMap_apply_dot,separatedGDirectionDot]
  have h2 : P 2=g := by
    simp [P,separatedGLineMap_apply_dot,separatedGDirectionDot,hp2]
  have h3 : P 3=p 3 := by
    simp [P,separatedGLineMap_apply_dot,separatedGDirectionDot]
  have h4 : P 4=p 4 := by
    simp [P,separatedGLineMap_apply_dot,separatedGDirectionDot]
  have h5 : P 5=p 5 := by
    simp [P,separatedGLineMap_apply_dot,separatedGDirectionDot]
  have hd : 0 < separatedSlopeLowerDot τ₀*E/4 := by nlinarith only [h.1]
  have hD : 2*(separatedSlopeLowerDot τ₀*E/4) ≤
      separatedRootBracketDot (angularT b τ (P 1*P 2)) (P 3) (P 4) (P 5) := by
    rw [h1,h2,h3,h4,h5]
    nlinarith only [h.2]
  have hh := separatedReciprocal_actual_dot (zero_lt_one.trans_le hb) hd
    (hτ₀.trans_le hτ) P h0 (by simpa only [h1,h2] using hg) hD
  rw [h1,h2,h3,h4,h5] at hh
  exact hh

theorem separatedActualPhase_derivative_dot {b τ τ₀ R K n : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (p : SeparatedRootPointDot) {g : ℝ} (hg : |p 1*g| ≤ τ/4) :
    HasDerivAt (separatedActualPhaseDot b τ R K n p)
      ((K*p 1)*separatedActualBracketDot b τ p g) g := by
  exact separatedRootPhase_g_derivative_dot (by linarith : b≠0)
    (ne_of_gt (hτ₀.trans_le hτ)) (separatedT_lower_dot hb hτ₀ hτ hg).2.2

theorem separatedActualReciprocal_smooth_dot {b τ₀ E : ℝ}
    (hb : 0 < b) (hd : 0 < separatedSlopeLowerDot τ₀*E/4)
    (p : SeparatedRootPointDot) :
    ContDiff ℝ ∞ (separatedActualReciprocalDot b τ₀ E p) :=
  (separatedReciprocal_smooth_dot hb hd).comp
    (contDiff_const.add separatedGLineMapDot.contDiff)

theorem separatedActualReciprocal_uniform_g_jets_dot {b τ₀ E : ℝ}
    (hb : 0 < b) (hd : 0 < separatedSlopeLowerDot τ₀*E/4)
    (K : Set SeparatedRootPointDot) (hK : IsCompact K) (N : ℕ) :
    ∃ B > (0:ℝ), ∀ p g, p+separatedGLineMapDot g ∈ K → ∀ j ≤ N,
      ‖iteratedDeriv j (separatedActualReciprocalDot b τ₀ E p) g‖ ≤ B := by
  obtain ⟨B,hB,hJ⟩ := separatedReciprocal_uniform_jets_dot hb hd K hK N
  refine ⟨B,hB,?_⟩
  intro p g hg j hj
  apply (separatedG_line_jet_dot (separatedReciprocal_smooth_dot hb hd) p g j).trans
  exact hJ _ hg j hj

/-- The full interval integral is exactly replaced by N applications of
the actual reciprocal g derivative on the amplitude, with the entire
oscillatory phase still present on the right. -/
theorem separatedActual_g_ibp_identity_dot {b τ τ₀ R K E r n₀ a c : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hE : 0 < E) (hd : 0 < separatedSlopeLowerDot τ₀*E/4)
    (p : SeparatedRootPointDot) (hp0 : p 0=1/τ) (hp2 : p 2=0)
    (hXY : E ≤ (p 3)^2+(p 4)^2) (hr : 0 ≤ r)
    (hr' : r ≤ separatedSlopeLowerDot τ₀/2)
    (hRatio : |p 4| ≤ r*|p 3| ∨ |p 3| ≤ r*|p 4|)
    (hγ : ∀ g ∈ [[a,c]], |p 1*g| ≤ τ/4)
    {A : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S) (ha : a ∉ S) (hc : c ∉ S)
    (hA0 : ∀ g ∉ S, A g=0) (hA : ContDiff ℝ ∞ A) (N : ℕ) :
    (((K*p 1 : ℝ):ℂ)*Complex.I)^N *
      (∫ g in a..c, A g*Flandrin.OpposingCutoff.wave
        (separatedActualPhaseDot b τ R K n₀ p g)) =
    (-1:ℂ)^N*(∫ g in a..c,
      ibpAux (separatedActualReciprocalDot b τ₀ E p) A N g*
        Flandrin.OpposingCutoff.wave (separatedActualPhaseDot b τ R K n₀ p g)) := by
  let θ := separatedActualPhaseDot b τ R K n₀ p
  let D := separatedActualBracketDot b τ p
  let v := separatedActualReciprocalDot b τ₀ E p
  let L := K*p 1
  let F (x : ℝ) := Flandrin.OpposingCutoff.wave (θ x)
  let F' (x : ℝ) := F x*((L*D x:ℝ):ℂ)*Complex.I
  have hv : ContDiff ℝ ∞ v :=
    separatedActualReciprocal_smooth_dot (zero_lt_one.trans_le hb) hd p
  have hD (x : ℝ) (hx : x ∈ [[a,c]]) : v x*(D x:ℂ)=1 :=
    separatedActualReciprocal_facts_dot hb hτ₀ hτ hE p hp0 hp2 hXY hr hr'
      hRatio (hγ x hx)
  have hθ (x : ℝ) (hx : x ∈ [[a,c]]) : HasDerivAt θ (L*D x) x :=
    separatedActualPhase_derivative_dot hb hτ₀ hτ p (hγ x hx)
  have hF (x : ℝ) (hx : x ∈ [[a,c]]) : HasDerivAt F (F' x) x := by
    unfold F F' Flandrin.OpposingCutoff.wave
    convert ((hθ x hx).ofReal_comp.mul_const Complex.I).cexp using 1;
      simp [F,Flandrin.OpposingCutoff.wave,mul_comm,mul_assoc]
  have hv0 (x : ℝ) (hx : x ∈ [[a,c]]) : v x ≠ 0 := by
    intro h; simpa [h] using hD x hx
  have hi (x : ℝ) (hx : x ∈ [[a,c]]) : D x = (v x)⁻¹.re := by
    have hh : (D x:ℂ)=(v x)⁻¹ := by
      calc
        _ = (v x)⁻¹*(v x*(D x:ℂ)) := by rw [←mul_assoc,inv_mul_cancel₀ (hv0 x hx),one_mul]
        _ = _ := by rw [hD x hx,mul_one]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hh
  have hDc : ContinuousOn D [[a,c]] :=
    (Complex.continuous_re.comp_continuousOn
      (hv.continuous.continuousOn.inv₀ hv0)).congr hi
  have hθc : ContinuousOn θ [[a,c]] := fun x hx =>
    (hθ x hx).continuousAt.continuousWithinAt
  have hIc : ContinuousOn F' [[a,c]] := by
    unfold F' F
    exact ((Flandrin.OpposingCutoff.wave_continuous.comp_continuousOn hθc).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hDc))).mul
        continuousOn_const
  have hstep (x : ℝ) (hx : x ∈ [[a,c]]) :
      v x*F' x=(L:ℂ)*Complex.I*F x := by
    unfold F'
    push_cast
    calc
      _ = (v x*(D x:ℂ))*((L:ℂ)*Complex.I*F x) := by ring
      _ = _ := by rw [hD x hx,one_mul]
  exact ibpAux_identity hS ha hc hA0 hv hA hF hIc.intervalIntegrable hstep N

/-- Isolate the exact detuning factor μ⁻ᴺ. The uniform original amplitude
jets are an explicit premise here, not a bound of the completed kernel. -/
theorem separatedActual_g_nonstationary_dot {b τ τ₀ R K E r n₀ a c C B : ℝ}
    (hb : 1 ≤ b) (hτ₀ : 0 < τ₀) (hτ : τ₀ ≤ τ)
    (hE : 0 < E) (hd : 0 < separatedSlopeLowerDot τ₀*E/4)
    (p : SeparatedRootPointDot) (hp0 : p 0=1/τ) (hp2 : p 2=0)
    (hXY : E ≤ (p 3)^2+(p 4)^2) (hr : 0 ≤ r)
    (hr' : r ≤ separatedSlopeLowerDot τ₀/2)
    (hRatio : |p 4| ≤ r*|p 3| ∨ |p 3| ≤ r*|p 4|)
    (hγ : ∀ g ∈ [[a,c]], |p 1*g| ≤ τ/4)
    {A : ℝ → ℂ} {S : Set ℝ} (hS : IsClosed S) (ha : a ∉ S) (hc : c ∉ S)
    (hA0 : ∀ g ∉ S, A g=0) (hA : ContDiff ℝ ∞ A)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : K*p 1 ≠ 0) (N : ℕ)
    (hJ : ∀ g ∈ [[a,c]], ∀ j ≤ N, ‖iteratedDeriv j A g‖ ≤ C)
    (hR : ∀ g ∈ [[a,c]], ∀ j ≤ N,
      ‖iteratedDeriv j (separatedActualReciprocalDot b τ₀ E p) g‖ ≤ B) :
    ‖∫ g in a..c, A g*Flandrin.OpposingCutoff.wave
      (separatedActualPhaseDot b τ R K n₀ p g)‖ ≤
        C*(B*2^N)^N*|c-a|/|K*p 1|^N := by
  have hv := separatedActualReciprocal_smooth_dot (zero_lt_one.trans_le hb) hd p
  have hD (x : ℝ) (hx : x ∈ [[a,c]]) :=
    separatedActualReciprocal_facts_dot hb hτ₀ hτ hE p hp0 hp2 hXY hr hr'
      hRatio (hγ x hx)
  have hθ (x : ℝ) (hx : x ∈ [[a,c]]) :=
    separatedActualPhase_derivative_dot (R:=R) (K:=K) (n:=n₀) hb hτ₀ hτ p (hγ x hx)
  have hh := arbitrary_nonstationary hS ha hc hA0 hv hA hB hC
    (le_refl (1:ℝ)) hL hθ hD N hR (fun x hx j hj => by simpa using hJ x hx j hj)
  simpa only [one_pow,mul_one] using hh

#print axioms separatedActualReciprocal_facts_dot
#print axioms separatedActualPhase_derivative_dot
#print axioms separatedActualReciprocal_smooth_dot
#print axioms separatedActualReciprocal_uniform_g_jets_dot
#print axioms separatedActual_g_ibp_identity_dot
#print axioms separatedActual_g_nonstationary_dot

end Wigner.Opposing.Tube
