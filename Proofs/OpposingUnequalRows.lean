module
public import OpposingUnequalPhysicalCutoff

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory
open scoped ContDiff

variable {e : ℝ} (a : UnequalGeometry e)

private theorem unequal_small_threshold (hU : 2 ≤ a.U₀) {δi δh : ℝ}
    (hi : 0 < δi) (hh : 0 < δh) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δh ∧
      ∀ η : ℝ, 0 < η → η*a.G ≤ δ →
      η*a.G₀ ≤ a.z₀/(4*shearB e) ∧ shearB e*a.U₀*(η*a.G₀) ≤ 1/8 ∧
      ∀ g ∈ Icc (-a.G) a.G, |η*g| ≤ δi ∧ |η*g| ≤ δh ∧ |η*g| ≤ a.z₀/4 := by
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hU0 : 0 < a.U₀ := by linarith
  have hz := a.hz
  let δ := min δi (min δh (min (a.z₀/(4*b)) (1/(8*b*a.U₀))))
  refine ⟨δ,by unfold δ; positivity,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  intro η hη h
  obtain ⟨h1,h2⟩ := le_min_iff.mp h
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  obtain ⟨h5,h6⟩ := le_min_iff.mp h4
  have hG := mul_le_mul_of_nonneg_left (a.hMG.trans (a.hM.le.trans a.hG.le)) hη.le
  refine ⟨hG.trans h5,?_,?_⟩
  · have h7 := (le_div_iff₀ (by positivity : 0 < 8*b*a.U₀)).mp (hG.trans h6)
    change b*a.U₀*(η*a.G₀) ≤ 1/8
    linarith only [h7]
  · intro g hg
    have hg' : |η*g| ≤ η*a.G := by
      rw [abs_mul,abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hg) hη.le
    exact ⟨hg'.trans h1,hg'.trans h3,(hg'.trans h5).trans
      (div_le_div_of_nonneg_left hz.le (by norm_num) (by linarith))⟩

/-- The high chart uses only the product ηg. Take the unit-interval
witness once, then apply it at ηg and evaluate at 1. This keeps the
high-frequency threshold independent of the padded integration box. -/
theorem unequal_high_geometry {b : ℝ} (hb : 1 ≤ b) :
    ∃ m δ : ℝ, 0 < m ∧ 0 < δ ∧ ∀ (G q η : ℝ), 0 < q → 1/q ≤ δ →
      (∀ g ∈ Icc (-G) G, |η*g| ≤ δ) →
      (∀ g ∈ Icc (-G) G, ∀ z ∈ Icc (1/2:ℝ) 2,
        (((1/q,η*g),z):BandPoint) ∈ normalizedDomain b) ∧
      SeparatedBandSlopesDot true b q η (1/2) 2 G m := by
  obtain ⟨m,δ,hm,hδ,hS⟩ := separatedHigh_slopes_interface_dot (G:=1) hb
  refine ⟨m,δ,hm,hδ,?_⟩
  intro G q η hq hδq hγ
  have hone : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hChart (g : ℝ) (hg : g ∈ Icc (-G) G) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      (1/q,η*g*x) ∈ Metric.closedBall (0:ℝ×ℝ) δ := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/q),abs_mul (η*g)]
    exact max_le hδq ((mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans (hγ g hg))
  constructor
  · intro g hg z hz
    simpa only [mul_one] using (hS q (η*g) (hChart g hg)).1 1 hone z hz
  · intro g hg
    obtain ⟨A,C,dA,dC,hA,hC,hAC,hd⟩ := (hS q (η*g) (hChart g hg)).2 1 hone
    refine ⟨A,C,dA,dC,hA,hC,?_,hd⟩
    intro z hz
    simpa only [separatedBandADot,separatedBandCDot,mul_one] using hAC z hz

/-- Choose the high-frequency threshold before the intermediate interval
and padded box, then the detuning threshold before all smooth cutoffs. The
actual physical operator has output U and input V. Its weights use the
energy shell and either ratio cutoff, with no auxiliary parameter cutoff.
The constants absorb the angular factor π and are uniform in n. -/
theorem unequal_physical_rows (e : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : UnequalGeometry e) (l u : ℝ),
    a.τ₀ ≤ l → 2*a.z₀ ≤ l → l ≤ u → u ≤ a.U₀ → 2*a.z₀ ≤ 1/2 → 2 ≤ a.U₀ →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (j : ℕ) (left : Bool) (ε E₁ C₁ C₀ : ℝ),
      0 < ε → a.E < E₁ → C₁ < C₀ → C₀ ≤ a.M₀^2 →
    ∀ χTube ζ χI χH χg : ℝ → ℝ,
      ContDiff ℝ ∞ χTube → ContDiff ℝ ∞ ζ →
      (∀ x, |x| ≤ 1 → ζ x = 1) → (∀ x, 2 ≤ |x| → ζ x = 0) →
      ContDiff ℝ ∞ χI → ContDiff ℝ ∞ χH → ContDiff ℝ ∞ χg →
      (∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀) →
    ∃ Ci Ch : ℝ, 0 ≤ Ci ∧ 0 ≤ Ch ∧
      (∀ R η n : ℝ, 1 ≤ R → 0 < η → η ≤ 1 → 1 ≤ R*η → η*a.G ≤ δ →
        SeparatedPhysicalOutputRowBoundDot e a.L j χTube ζ χI χg
          (a.shellRatio left ε E₁ C₁ C₀) 1 R η n a.G l u a.W (Ci/(R*η)^2)) ∧
      (∀ q R η n : ℝ, 1 ≤ q → q^2 ≤ R → 0 < η → η ≤ 1 → 1 ≤ R*q^2*η →
        a.τ₀ ≤ q/2 → 1/q ≤ r → η*a.G ≤ δ →
        SeparatedPhysicalOutputRowBoundDot e a.L j χTube ζ χH χg
          (a.shellRatio left ε E₁ C₁ C₀) q R η n a.G (1/2) 2 a.W
          (Ch*q^((j:ℝ)/2-2)/(R*q^2*η)^2)) := by
  let b := shearB e
  have hb : 1 ≤ b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  obtain ⟨mh,δh,hmh,hδh,hSh⟩ := unequal_high_geometry hb
  refine ⟨δh,hδh,?_⟩
  intro a l u hτ hl hlu hu hl' hu'
  have hl0 := a.hτ.trans_le hτ
  obtain ⟨mi,δi,hmi,hδi,hSi⟩ :=
    separatedIntermediate_slopes_interface_dot (G:=a.G) hb hl0 hlu
  obtain ⟨δ,hδ,_,hsmall⟩ := unequal_small_threshold a hu' hδi hδh
  obtain ⟨χ,hχ,_,hcore,hsupp⟩ := separatedParameterCutoff_exists_dot a.hM hb0 a.hz a.hg
  refine ⟨δ,hδ,?_⟩
  intro j left ε E₁ C₁ C₀ hε hE hC hBox χTube ζ χI χH χg hTube hζ hζ1 hζ0 hI hH hg hγ
  let root := separatedRootBranchCutoffDot left a.ρ ε a.E E₁ C₁ C₀ χ
  have hroot := separatedRootBranchCutoff_smooth_dot left a.ρ ε a.E E₁ C₁ C₀ hχ
  have hroot0 := separatedRootBranchCutoff_support_dot left a.hρ hε hE hC hsupp
  have hzero : |(0:ℝ)| ≤ a.τ₀/4 := by rw [abs_zero]; exact div_nonneg a.hτ.le (by norm_num)
  have hT := (separatedT_lower_dot hb a.hτ le_rfl hzero).1
  have hd := div_pos (mul_pos (separated_coefficients_lower_dot hT le_rfl).1 a.hE)
    (show (0:ℝ) < 4 by norm_num)
  have hM0 := (zero_lt_one.trans_le a.hM1).trans a.hM
  obtain ⟨Ci,hCi,hi⟩ := separatedLiteralBandOperator_bound_dot (u:=u) j a.hL a.hτ a.hz a.hg
    a.hE hd a.hρ a.hρ₁ a.hρ₂ (hM0.trans a.hG) a.hG a.hW (hM0.trans a.hW)
    (show a.z₀ ≤ l by linarith only [hl,a.hz]) hmi hTube hζ hζ0 hI hg hroot hroot0
  obtain ⟨Ch,hCh,hh⟩ := separatedLiteralBandOperator_bound_dot (u:=2) j a.hL a.hτ a.hz a.hg
    a.hE hd a.hρ a.hρ₁ a.hρ₂ (hM0.trans a.hG) a.hG a.hW (hM0.trans a.hW)
    (show a.z₀ ≤ 1/2 by linarith only [hl',a.hz]) hmh hTube hζ hζ0 hH hg hroot hroot0
  refine ⟨Real.pi*Ci,Real.pi*Ch,mul_nonneg Real.pi_pos.le hCi,
    mul_nonneg Real.pi_pos.le hCh,?_,?_⟩
  · intro R η n hR hη hη1 hμ hδ'
    obtain ⟨hγ₀,hγ₁,hbound⟩ := hsmall η hη hδ'
    have hg' (g : ℝ) (h : g ∈ Icc (-a.G) a.G) : |η*g| ≤ 1*l/4 := by
      linarith only [(hbound g h).2.2,hl,a.hz]
    have hRad (g : ℝ) (h : g ∈ Icc (-a.G) a.G) (z : ℝ) (hz : z ∈ Icc l u) :
        0 < 1+b*z^2+2*b*z*(η*g) :=
      (separatedT_lower_dot hb a.hτ (hτ.trans hz.1) (by linarith only [hg' g h,hz.1])).2.2
    have hS := hSi η (fun g h => (hbound g h).1) hRad
    have h := hi false 1 R η n one_pos (zero_lt_one.trans_le hR) hη (by simpa using hμ)
      (fun _ => rfl) (by simpa using hτ) hg' (by intro _ _ _ _ h; contradiction) hS
    have hr : SeparatedPhysicalRowBoundDot e a.L j χTube ζ χI χg root
        1 R η n a.G l u a.W (Ci/(R*η)^2) := by
      simpa [SeparatedPhysicalRowBoundDot,separatedBandWeightDot,root] using h
    rw [mul_div_assoc]
    exact unequal_output_unmask a left hE hC hBox hζ1 hγ hcore le_rfl hR (by simpa using hR)
      hη hη1 hγ₀ hγ₁ hg' hl hu (separatedPhysicalOutputRow_of_transpose_dot hr)
  · intro q R η n hq hqR hη hη1 hμ hτ' hq' hδ'
    have hq0 := zero_lt_one.trans_le hq
    have hR : 1 ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hq hq0.le]
    obtain ⟨hγ₀,hγ₁,hbound⟩ := hsmall η hη hδ'
    have hg' (g : ℝ) (h : g ∈ Icc (-a.G) a.G) : |η*g| ≤ q*(1/2)/4 := by
      linarith only [(hbound g h).2.2,hl',hq]
    obtain ⟨hHigh,hS⟩ := hSh a.G q η hq0 hq' (fun g h => (hbound g h).2.1)
    have h := hh true q R η n hq0 (zero_lt_one.trans_le hR) hη hμ
      (by intro h; contradiction) (by linarith only [hτ']) hg'
      (fun g h z hz _ => hHigh g h z hz) hS
    have hr : SeparatedPhysicalRowBoundDot e a.L j χTube ζ χH χg root
        q R η n a.G (1/2) 2 a.W (Ch*q^((j:ℝ)/2-2)/(R*q^2*η)^2) := by
      simpa [SeparatedPhysicalRowBoundDot,separatedBandWeightDot,root] using h
    rw [mul_assoc Real.pi,mul_div_assoc]
    exact unequal_output_unmask a left hE hC hBox hζ1 hγ hcore hq hR hqR
      hη hη1 hγ₀ hγ₁ hg' hl' hu' (separatedPhysicalOutputRow_of_transpose_dot hr)

#print axioms unequal_high_geometry
#print axioms unequal_physical_rows
end Wigner.Opposing.Tube
