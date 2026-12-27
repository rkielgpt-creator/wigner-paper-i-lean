module
public import OpposingLowCroppedComparable
public import OpposingLowAfterStrip
public import OpposingProfilePair

@[expose] public section

/-! A single signed band occupies a translated time strip of width
proportional to qη. This estimate also applies when η exceeds q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e B C d₀ a₁ c₁ L c₀ : ℝ} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψE ψ : ℝ → ℝ} {m : ℝ × ℝ → ℂ} {p : Params}

def bandWidth (e : ℝ) (p : Params) := 32*shearB e*p.q*p.eta

theorem selected_band_support (hh : ChartMask a b c d H)
    (hr : 0 < p.R) (hq : 0 < p.q) (hρ : 0 < p.rho) (hη : 0 < p.eta)
    {x : ResidualPoint} (ht : 0 < x.1.2)
    (h : selectedWeight e ψE H p x.2.1 x.2.2 x.1 ≠ 0) :
    x.1 ∈ timeStrip e p.q (bandWidth e p) ∧
    x.2.1 ≤ d*p.R ∧ x.2.2 ∈ Icc (inputScale p*a) (inputScale p*b) := by
  have hs : 0 < inputScale p := by unfold inputScale; positivity
  have hx : (x.2.2/inputScale p,x.1.1/p.q,x.2.1/p.R) ∈ basicBox a b c d := by
    by_contra hn
    exact h (by rw [selectedWeight,hh.outside hn,zero_mul])
  have hg : gamma (shearB e) x.1.1 x.1.2/p.eta ∈ gBand := by
    by_contra hn
    exact h (by rw [selectedWeight,hh.band _ _ hn,zero_mul])
  have hτ := (div_pos_iff_of_pos_right hq).mp
    ((by norm_num : (0:ℝ) < 1/2).trans_le hx.2.1.1)
  have hτ' := (div_le_iff₀ hq).mp hx.2.1.2
  refine ⟨?_,(div_le_iff₀ hr).mp hx.2.2.2,
    by rw [mul_comm]; exact (le_div_iff₀ hs).mp hx.1.1,
    by rw [mul_comm]; exact (div_le_iff₀ hs).mp hx.1.2⟩
  have hb := shearB_one_le e
  have hb' := zero_lt_one.trans_le hb
  have hv : 1 ≤ x.1.2 + center (shearB e) x.1.1 := by linarith [(center_bounds hb hτ.le).1]
  have he := congrArg abs (angular_detuning_exact (t:=x.1.2) hb' hτ)
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hv),abs_mul,
    abs_of_pos (by positivity : 0 < 8*shearB e*x.1.1)] at he
  have hγ := hg.2
  rw [abs_div,abs_of_pos hη,div_le_iff₀ hη] at hγ
  refine ⟨⟨hτ.le,by change x.1.1 ≤ 3*p.q; linarith⟩,abs_le.mp ?_⟩
  calc
    |x.1.2-center (shearB e) x.1.1| ≤ _ := le_mul_of_one_le_right (abs_nonneg _) hv
    _ = _ := he
    _ ≤ 8*shearB e*(2*p.q)*(2*p.eta) := mul_le_mul
      (mul_le_mul_of_nonneg_left hτ' (by positivity)) hγ (abs_nonneg _) (by positivity)
    _ = bandWidth e p := by unfold bandWidth; ring

end Flandrin.OpposingTemporal.Stationary.Low
