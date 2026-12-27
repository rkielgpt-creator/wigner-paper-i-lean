module
public import OpposingLowWideIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal

def retainedWideBox (q K : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (2*q) ×ˢ Icc (2-2*(K*q)) (2+2*(K*q))

theorem retained_wide_box_volume {q K : ℝ} (hq : 0 < q) (hK : 0 < K) :
    volume.real (retainedWideBox q K) = 8*K*q^2 := by
  rw [retainedWideBox,Measure.volume_eq_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by positivity : 0 ≤ 2*q),
    Real.volume_real_Icc_of_le (by linarith [mul_pos hK hq] : 2-2*(K*q) ≤ 2+2*(K*q))]
  ring

theorem retained_wide_box {e L R l c q K : ℝ} {p : ℝ × ℝ}
    (hR : 0 < R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hq : 0 < q) (hK : 0 < K) (hp : p ∈ retainedQuadrant)
    (hm : retainedWideBand e L R l c q K p ≠ 0) :
    p ∈ retainedWideBox q K ∧ K*q/4 ≤ |tubeCoordinate e p| ∧
      p.1/q ∈ Icc (1/2 : ℝ) 2 ∧ |(p.2-2)/(K*q)| ∈ Icc (1/2 : ℝ) 2 := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hm
  obtain ⟨hd,hz⟩ := mul_ne_zero_iff.mp ha
  have ht := retained_shell_support _ hz
  rw [abs_of_pos (div_pos hp.1 hq)] at ht
  have hk := retained_shell_support _ hb
  have hk' := hk
  rw [abs_div,abs_of_pos (mul_pos hK hq),le_div_iff₀ (mul_pos hK hq),
    div_le_iff₀ (mul_pos hK hq)] at hk'
  have hd' := (retained_wide_geometry hR hl hc hsmall hp hd).2.2
  have hu := abs_le.mp hk'.2
  exact ⟨⟨⟨hp.1.le,(div_le_iff₀ hq).mp ht.2⟩,by constructor <;> linarith only [hu.1,hu.2]⟩,
    by linarith only [hk'.1,hd'],ht,hk⟩

#print axioms retained_wide_box_volume
#print axioms retained_wide_box
end Wigner.Opposing.Tube
