module
public import OpposingCompUniform

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Comparable

variable {ι : Type} {a b c d v : ℝ} {H : ι → VAmplitude} {f : ι → Params}

def unitParams (s : Params) : Params := {s with rho:=1}

def rescaleCoord (ρ : ℝ) (x : VPoint) : VPoint := ((x.1.1/ρ^2,x.1.2),x.2)
def rescaleInput (s : Params) (H : VAmplitude) := H ∘ rescaleCoord s.rho

theorem rescale_support (ha : 0 < a) (hv : 0 < v)
    (hf : ∀ i, (f i).rho ∈ Icc v 1)
    (hh : UniformChartMaskDot a b c d H) :
    ∃ T : Set Physical, IsClosed T ∧ T ⊆ interiorBox (v^2*a) b c d ∧
      ∀ i p, p ∉ T → ∀ g, rescaleInput (f i) (H i) (p,g) = 0 := by
  obtain ⟨S,hS,hi,hz⟩ := hh.space
  have hs := (basic_compact a b c d).of_isClosed_subset hS (hi.trans interior_subset)
  let F : ℝ × Physical → Physical := fun x => (x.1^2*x.2.1,x.2.2)
  refine ⟨F '' (Icc v 1 ×ˢ S),((isCompact_Icc.prod hs).image
    (show Continuous F by unfold F; fun_prop)).isClosed,?_,?_⟩
  · rintro p ⟨⟨ρ,y⟩,⟨hρ,hy⟩,rfl⟩
    have hp := hi hy
    have h₀ := hv.trans_le hρ.1
    refine ⟨⟨?_,?_⟩,hp.2⟩
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (pow_le_pow_left₀ hv.le hρ.1 _) hp.1.1 ha.le (sq_pos_of_pos h₀)
    · exact (mul_le_of_le_one_left (ha.trans hp.1.1).le
        (pow_le_one₀ h₀.le hρ.2)).trans_lt hp.1.2
  · intro i p hp g
    apply hz i (p.1/(f i).rho^2,p.2) _ g
    intro he
    exact hp ⟨((f i).rho,p.1/(f i).rho^2,p.2),⟨hf i,he⟩,by
      simp [F,mul_div_cancel₀ _ (sq_pos_of_pos (hv.trans_le (hf i).1)).ne']⟩

#print axioms rescale_support

end Comparable
end Flandrin.OpposingTemporal.Stationary.Low
