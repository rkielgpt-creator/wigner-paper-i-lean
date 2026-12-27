module
public import OpposingLowResidualEndpoint

@[expose] public section

/-! Freezing the auxiliary amplitude at z = 1 avoids introducing a
second transition in the actual dyadic partition. A smooth extension
turns off before the negative half of that partition. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open scoped ContDiff

def chartGuard (z : ℝ) := actualBump ((z-5/4)/(3/4))

theorem chartGuard_one {z : ℝ} (h : z ∈ Icc (1/2:ℝ) 2) : chartGuard z = 1 := by
  apply actualBump_plateau.one
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem chartGuard_off {z : ℝ} (h : z ∉ Icc (1/2:ℝ) 2) :
    chartGuard z * actualZ z = 0 := by
  by_cases hp : 0 < z
  · rw [show actualZ z = 0 from Classical.byContradiction fun hn => h (actualZ_support hp hn),mul_zero]
  by_cases hn : z ≤ -(1/2)
  · rw [chartGuard,actualBump_plateau.zero,zero_mul]
    linarith [neg_le_abs ((z-5/4)/(3/4))]
  rw [actualZ,actualBump_plateau.one _ (abs_le.mpr (by constructor <;> linarith)),
    actualBump_plateau.one _ (abs_le.mpr (by constructor <;> linarith)),sub_self,mul_zero]

def frozenProfile (H : VAmplitude) (x : VPoint) : ℂ :=
  H ((x.1.1,1,x.1.2.2),x.2) * (chartGuard x.1.2.1:ℂ)

theorem frozenProfile_chart {a b c d : ℝ} {H : VAmplitude} (hh : ChartMask a b c d H) :
    ChartMask a b c d (actualChart (frozenProfile H)) := by
  obtain ⟨S,hS,hs,hz⟩ := hh.space
  refine ⟨?_,?_,?_⟩
  · have hb := actualBump_plateau.smooth
    have H₀ := hh.smooth.comp (show ContDiff ℝ ∞ (fun x : VPoint =>
      ((x.1.1,(1:ℝ),x.1.2.2),x.2)) by fun_prop)
    change ContDiff ℝ ∞ (fun x : VPoint => H ((x.1.1,1,x.1.2.2),x.2) *
      (chartGuard x.1.2.1:ℂ) * (actualZ x.1.2.1:ℂ))
    refine (H₀.mul (Complex.ofRealCLM.contDiff.comp
      (f:=fun x : VPoint => chartGuard x.1.2.1) ?_)).mul
      (Complex.ofRealCLM.contDiff.comp (f:=fun x : VPoint => actualZ x.1.2.1) ?_)
    · unfold chartGuard; fun_prop
    · unfold actualZ; fun_prop
  · let Z := Icc (1/2:ℝ) 2
    let P (x : Physical) := (x.1,(1:ℝ),x.2.2)
    let Q (x : Physical) := x.2.1
    refine ⟨P ⁻¹' S ∩ Q ⁻¹' Z, (hS.preimage (by unfold P; fun_prop)).inter
      (isClosed_Icc.preimage (by unfold Q;fun_prop)),?_,?_⟩
    · intro x hx
      have he := hs hx.1
      exact ⟨he.1,hx.2,he.2.2⟩
    · intro x hx g
      by_cases h : P x ∈ S
      · have hn : x.2.1 ∉ Icc (1/2:ℝ) 2 := fun h' => hx ⟨h,h'⟩
        rw [actualChart,frozenProfile,mul_assoc,← Complex.ofReal_mul,chartGuard_off hn,
          Complex.ofReal_zero,mul_zero]
      · simp only [actualChart,frozenProfile,show H ((x.1,1,x.2.2),g) = 0 from hz _ h _,zero_mul]
  · intro x g hg
    simp only [actualChart,frozenProfile,hh.band _ _ hg,zero_mul]

theorem selectedWeight_frozen {e a₁ c₁ L c₀ : ℝ} {p : Params} {ψ : ℝ → ℝ}
    (hq : 0 < p.q) (ψE : ℝ → ℝ) (H : VAmplitude) (U V : ℝ) {x : ℝ × ℝ}
    (h : actualShell e p.R a₁ c₁ L c₀ ψ p.q x ≠ 0) :
    selectedWeight e ψE (frozenProfile H) p U V x =
      H ((V/inputScale p,1,U/p.R),gamma (shearB e) x.1 x.2/p.eta) *
        (ψE (U/p.R + p.rho^2*(V/inputScale p)):ℂ) := by
  obtain ⟨h₁,h₂⟩ := (actualShell_rectangle hq h).1
  have hz : x.1/p.q ∈ Icc (1/2:ℝ) 2 :=
    ⟨(le_div_iff₀ hq).mpr (by rwa [mul_comm]),(div_le_iff₀ hq).mpr (by rwa [mul_comm])⟩
  simp only [selectedWeight,frozenProfile,chartGuard_one hz,Complex.ofReal_one,mul_one]

end Flandrin.OpposingTemporal.Stationary.Low
