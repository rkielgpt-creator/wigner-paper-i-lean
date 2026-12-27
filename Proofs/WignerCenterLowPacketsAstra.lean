module
public import WignerCenterFourierAstra

@[expose] public section
/-! Exact representation by the Gaussian packets controlled by the
two time-variable Gram estimates. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real OpposingCutoff OpposingCutoff.Small
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

def outLinear (b k σ : ℝ) (p : Params) (z : Aux) : Four :=
  (2*√σ) • (z.1 + √(remA b k p) • z.2.1)

def inLinear (b k σ τ : ℝ) (p : Params) (z : Aux) : Four :=
  -(2*√σ/τ) • (z.1 + (√(remA b k p)*slope b k p) • z.2.1 + √(remB b k p) • z.2.2)

theorem linear_split (b k σ τ : ℝ) (p : Params) (z : Aux) (x y : Four) :
    ⟪outLinear b k σ p z,x⟫ - ⟪inLinear b k σ τ p z,y⟫ =
    2*(⟪z.1,X σ x + Y σ τ y⟫ + ⟪z.2.1,lowX b k p (X σ x) (Y σ τ y)⟫ +
      ⟪z.2.2,lowY b k p (Y σ τ y)⟫) := by
  simp only [outLinear,inLinear,X,Y,lowX,lowY,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right]
  ring

theorem modulate (r a : ℝ) (w x : Four) :
    packet r a w x = (r:ℂ) * gaussian r a 0 x * wave ⟪w,x⟫ := by
  rw [packet,gaussian_eq,gaussian_eq,inner_zero_left,add_zero,wave_add,mul_assoc,mul_assoc]

theorem packet_product (r s a c : ℝ) (w v x y : Four) :
    packet r a w x * conj (packet s c v y) =
      ((r*s:ℝ):ℂ) * (gaussian r a 0 x * conj (gaussian s c 0 y)) *
        wave (⟪w,x⟫-⟪v,y⟫) := by
  rw [modulate,modulate, map_mul,map_mul,Complex.conj_ofReal,conj_wave,
    sub_eq_add_neg,wave_add,Complex.ofReal_mul]
  ring

theorem packet_norm {r : ℝ} (hr : 0 < r) (a : ℝ) (w x : Four) :
    ‖packet r a w x‖ = r * Real.exp (-r*‖x‖^2) := by
  rw [packet,norm_mul,Complex.norm_of_nonneg hr.le,norm_gaussian]

theorem packet_continuous {T : Type*} [TopologicalSpace T]
    {r a : T → ℝ} {w x : T → Four}
    (hr : Continuous r) (ha : Continuous a) (hw : Continuous w) (hx : Continuous x) :
    Continuous (fun t => packet (r t) (a t) (w t) (x t)) := by
  unfold packet gaussian; fun_prop

theorem linear_continuous {b k : ℝ} (hb : 0 < b) (hk : k ≤ 1/32) (σ h : ℝ)
    {S : Set ℝ} (hs : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ × Aux => outLinear b k σ (params b σ t.1 h t.1) t.2)
        (S ×ˢ Set.univ) ∧
    ContinuousOn (fun t : ℝ × Aux => inLinear b k σ t.1 (params b σ t.1 h t.1) t.2)
        (S ×ˢ Set.univ) := by
  have hm : MapsTo Prod.fst (S ×ˢ (Set.univ : Set Aux)) S := fun _ h => h.1
  have hp := (params_cont b σ h (m:=id) continuousOn_id hs).comp continuous_fst.continuousOn hm
  obtain ⟨ha,hd,hc⟩ := rem_cont hb hk
  have h₁ := ha.comp_continuousOn hp
  have h₂ := hd.comp_continuousOn hp
  have h₃ := hc.comp_continuousOn hp
  simp only [Function.comp_def,id_eq] at h₁ h₂ h₃
  unfold outLinear inLinear
  constructor <;> fun_prop (disch:= intro t ht; exact (hs t.1 ht.1).ne')

theorem low_packet_kernel {b σ τ h k : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hk₀ : 0 < k) (hk : k ≤ 1/32) (hrem : 0 ≤ remB b k (params b σ τ h τ)) (x y : Four) :
    let p := params b σ τ h τ
    let r := k*σ
    let s := k*σ/τ^2
    (∫ z : Aux, polarWeight k (errC b p/2) z *
      (packet r (outPhase b σ τ h τ) (outLinear b k σ p z) x *
      conj (packet s (inPhase b σ τ h τ) (inLinear b k σ τ p z) y))) =
    ((r*s:ℝ):ℂ) * Complex.exp (exponent b (frequency σ τ) (time b σ τ h) (coord x) (coord y)) := by
  intro p r s
  simp_rw [packet_product,linear_split]
  simp_rw [mul_left_comm (polarWeight k (errC b p/2) _) (((r*s:ℝ):ℂ) * _)]
  rw [integral_const_mul,polar_identity hk₀,low_core hb hσ hτ hk hrem]
  unfold r s p; ring


end Flandrin.OpposingCenter.Pure
