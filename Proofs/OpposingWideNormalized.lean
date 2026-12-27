module
public import OpposingWideJacobian

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set Flandrin.OpposingCutoff.Small
open scoped Real

theorem kernel_from_normalized {e L l c : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hL : 1 ≤ L) (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (h : NormalizedBounds e L l c j χ) : WideKernelBounds e L l c j χ := by
  obtain ⟨D,m,hD,hF⟩ := h
  have hb : 0 < shearB e := by unfold shearB; positivity
  refine ⟨hole (c/8)/2,2*edge (shearB e),2*D,m+1,by unfold hole; positivity,
    by unfold edge; positivity,by positivity,?_⟩
  intro R q K hR hq hq' hK hlarge
  have hK' : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hR' := zero_lt_one.trans_le hR
  have s := setup_from_scales hL hc hc' hsmall hR hq hq' hK hlarge
  constructor
  · refine ⟨D*(2+K)^m,by positivity,?_⟩
    intro X Y p hp
    have ha := (hF s X Y).2.1 (p.1/q,(p.2-2)/(K*q))
    dsimp only at ha
    rw [mul_div_cancel₀ _ hq.ne',mul_div_cancel₀ _ (mul_pos hK' hq).ne',
      add_sub_cancel,Prod.mk.eta,indicator_of_mem hp] at ha
    exact ha
  · intro X Y hY
    obtain ⟨hw,_,hpost⟩ := hF s X Y
    have hpX := weight_pos X
    have hpY := weight_pos Y
    have hsum := integral_two_bands (by positivity) hw (hpost hY)
    rw [integral_chart hq hK']
    refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ K*q^2)).trans ?_
    change K*q^2*(2*(D*(2+K)^m/q^2/(R*q)^3*weight X*weight Y)) ≤
      2*D*(2+K)^(m+1)/(R*q)^3*weight X*weight Y
    rw [pow_succ (2+K)]
    calc
      _ = 2*D*((2+K)^m*K)/(R*q)^3*weight X*weight Y := by field_simp
      _ ≤ _ := by gcongr; linarith

#print axioms kernel_from_normalized
end Wigner.Opposing.Tube.Wide
