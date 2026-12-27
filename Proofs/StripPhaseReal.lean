module
public import StripHeight
public import StripPhaseDef
public import StripProfileResidual

@[expose] public section

/-! On the real axis the normalized logarithmic phase vanishes
precisely at the minimum radius. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology
variable {s : ℝ} {symm boundary : Prop} (P : StripProfile s symm boundary)

theorem gainPhase_real (hs : 0 < s) (x : ℝ) :
    P.gainPhase x =
      Complex.ofReal (1 - ((P.F x).re / P.minRadius)^2 +
        2*exp (-2*s) * log ((P.F x).re / P.minRadius)) := by
  have h : 0 < (P.F x).re / P.minRadius := div_pos (P.polar x).1 (P.minRadius_pos hs)
  have hr : ((P.F x).re : ℂ) = P.F x := by apply Complex.ext <;> simp [P.real_on_real]
  simp only [gainPhase]
  rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_mul (2*exp (-2*s)) (log _), Complex.ofReal_log h.le, Complex.ofReal_div, hr]

theorem gainPhase_real_upper (hs : 0 < s) (x : ℝ) :
    (P.gainPhase x).re ≤ -((P.F x).re / P.minRadius - 1)^2 := by
  rw [gainPhase_real P hs, Complex.ofReal_re]
  let u := (P.F x).re / P.minRadius
  have hu : 1 ≤ u := (one_le_div (P.minRadius_pos hs)).mpr
    ((P.minRadius_least hs).2 (mem_range_self x))
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le hu)) (show 0 ≤ 2*exp (-2*s) by positivity)
  have ha : 2*exp (-2*s) ≤ 2 := by linarith [exp_lt_one_iff.mpr (by linarith : -2*s < 0)]
  have hb := h.trans (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu))
  change 1-u^2+2*exp (-2*s)*log u ≤ -(u-1)^2
  linarith

theorem gainPhase_zero (hs : 0 < s) : ∃ x : ℝ, (P.gainPhase x).re = 0 := by
  obtain ⟨x,hx⟩ := (P.minRadius_least hs).1
  change (P.F x).re = P.minRadius at hx
  refine ⟨x,?_⟩
  rw [gainPhase_real P hs,Complex.ofReal_re,hx,div_self (P.minRadius_pos hs).ne',log_one]
  ring


theorem gainPhase_negative (hs : 0 < s) (hP : P.Varies) :
    ∃ x : ℝ, (P.gainPhase x).re < 0 := by
  obtain ⟨x,hx⟩ := hP
  have h : ∃ y : ℝ, (P.F y).re ≠ P.minRadius := by
    by_contra! h
    exact hx ((h x).trans (h 0).symm)
  obtain ⟨y,hy⟩ := h
  refine ⟨y,(gainPhase_real_upper P hs y).trans_lt (neg_neg_of_pos (sq_pos_of_ne_zero ?_))⟩
  exact sub_ne_zero.mpr (mt (div_eq_one_iff_eq (P.minRadius_pos hs).ne').mp hy)

#print axioms gainPhase_real
#print axioms gainPhase_real_upper
#print axioms gainPhase_zero
#print axioms gainPhase_negative
end Wigner.Oval.StripProfile

/-! The two heights used for the extraction of a positive Fourier mode. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology
variable {s : ℝ} {symm boundary : Prop} (P : StripProfile s symm boundary)

theorem phase_heights (hs : 0 < s) (hP : P.Varies) :
    ∃ t : ℝ, 0 < t ∧ 2*t < s ∧
      (∀ z : ℂ, |z.im| ≤ 2*t → P.minRadius/2 ≤ ‖P.F z‖) ∧
      (∀ x : ℝ, (P.gainPhase x).re ≤ 0) ∧
      (∃ x : ℝ, 0 < (P.gainPhase (x+(t:ℂ)*Complex.I)).re) ∧
      (∀ x : ℝ, (P.gainPhase (x+(↑(2*t):ℂ)*Complex.I)).re ≤ t/8) := by
  have hm := P.minRadius_pos hs
  have ha := P.holomorphic.analyticOnNhd (isOpen_lt Complex.continuous_im.abs continuous_const)
  obtain ⟨b,hb,hbs,hb'⟩ := period_tube hs (fun z => P.minRadius/2 < (P.F z).re)
    (fun x => (Complex.continuous_re.continuousAt.comp
      (ha (x:ℂ) (by simp [hs])).continuousAt).eventually (lt_mem_nhds
        ((half_lt_self hm).trans_le ((P.minRadius_least hs).2 (mem_range_self x)))))
    (fun z hz => by rw [P.periodic z hz])

  have hg : AnalyticOnNhd ℂ P.gainPhase {z | |z.im| < b} := by
    intro z hz
    have hF := ha z (lt_of_lt_of_le hz hbs)
    have hu : AnalyticAt ℂ (fun z => P.F z / (P.minRadius:ℂ)) z :=
      hF.fun_div analyticAt_const (Complex.ofReal_ne_zero.mpr hm.ne')
    have hl : P.F z / (P.minRadius:ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.div_ofReal_re]
      exact div_pos ((half_pos hm).trans (hb' z hz)) hm
    exact (analyticAt_const.fun_sub (hu.fun_pow 2)).fun_add
      (analyticAt_const.fun_mul (hu.clog hl))
  have hr (x : ℝ) : (P.gainPhase x).im = 0 := by rw [gainPhase_real P hs];rfl
  have hp (z : ℂ) (hz : |z.im| < b) : P.gainPhase (z+2*π) = P.gainPhase z := by
    unfold gainPhase
    rw [P.periodic z (hz.trans_le hbs)]
  have h0 (x : ℝ) : (P.gainPhase x).re ≤ 0 :=
    (P.gainPhase_real_upper hs x).trans (neg_nonpos.mpr (sq_nonneg _))
  obtain ⟨d,hd,hdb,hd'⟩ := phase_tube hb hg hr hp
  have hg' : AnalyticOnNhd ℂ P.gainPhase {z | |z.im| < d} :=
    fun z hz => hg z (lt_of_lt_of_le hz hdb)
  obtain ⟨t,ht,htd,h1⟩ := phase_positive hd hg' hr (fun z hz => hp z (hz.trans_le hdb))
    h0 (P.gainPhase_zero hs) (P.gainPhase_negative hs hP)
  refine ⟨t, ht, (htd.trans_le hdb).trans_le hbs, ?_, h0, h1, phase_upper hdb ht htd hg h0 hd'⟩
  exact fun z hz => (hb' z ((hz.trans_lt htd).trans_le hdb)).le.trans (Complex.re_le_norm _)

#print axioms phase_heights
end Wigner.Oval.StripProfile
