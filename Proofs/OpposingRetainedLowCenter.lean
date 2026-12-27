module
public import OpposingRetainedIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal

/-- The part of the low temporal window inside the smooth center cutoff. -/
def retainedLowCore (e L R l : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedLow R l p * retainedCore e L R p

/-- The exact low temporal window left after the center estimate. -/
def retainedLowOuter (e L R l : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedLow R l p * (1-retainedCore e L R p)

theorem retained_low_split_measurable (e L R l : ℝ) :
    Measurable (retainedLowCore e L R l) ∧ Measurable (retainedLowOuter e L R l) := by
  have ha := (retained_window_measurable e L R l 0 0).1
  have hb : Measurable (retainedCore e L R) := by
    have hc := retained_cut_smooth.continuous.measurable
    unfold retainedCore center
    fun_prop
  exact ⟨ha.mul hb,ha.mul (measurable_const.sub hb)⟩

theorem retained_low_split_range (e L R l : ℝ) (p : ℝ × ℝ) :
    retainedLowCore e L R l p ∈ Icc (0:ℝ) 1 ∧ retainedLowOuter e L R l p ∈ Icc (0:ℝ) 1 := by
  have ht : retainedTime R p.1 ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (retained_cut_range _).2,sub_le_self _ (retained_cut_range _).1⟩
  have hp := retained_cut_range (p.1/l)
  have ha : retainedLow R l p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1 hp.1,(mul_le_of_le_one_right ht.1 hp.2).trans ht.2⟩
  have hb : retainedCore e L R p ∈ Icc (0:ℝ) 1 := retained_cut_range _
  exact ⟨⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩,
    ⟨mul_nonneg ha.1 (sub_nonneg.mpr hb.2),
      (mul_le_of_le_one_right ha.1 (sub_le_self _ hb.1)).trans ha.2⟩⟩

theorem retained_low_integral_split {A : ℝ × ℝ → PhysOp 4} (hi : Integrable A volume)
    (e L R l : ℝ) :
    retainedIntegral A (retainedLow R l) = retainedIntegral A (retainedLowCore e L R l) +
      retainedIntegral A (retainedLowOuter e L R l) := by
  obtain ⟨hm,hn⟩ := retained_low_split_measurable e L R l
  have hrs := retained_low_split_range e L R l
  have hi₁ := retained_integrable_mask hi hm (fun p => (hrs p).1)
  have hi₂ := retained_integrable_mask hi hn (fun p => (hrs p).2)
  rw [← retained_integral_add hi₁ hi₂]
  congr 1
  ext1 p
  unfold retainedLowCore retainedLowOuter
  ring

#print axioms retained_low_split_measurable
#print axioms retained_low_split_range
#print axioms retained_low_integral_split
end Wigner.Opposing.Tube
