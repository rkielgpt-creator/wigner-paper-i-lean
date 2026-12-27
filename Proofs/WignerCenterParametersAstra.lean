module
public import OpposingCenterPhases
public import WignerOpposingTubeCoordinatesDot

@[expose] public section

/-! Compactification of the damped shear kernel on the central strip.
The low and high charts use m=τ and m=1, respectively. Coordinates
are (m, σ/τ, h, (1-w)/τ, m(1+w)/τ). -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open Real Set
open Wigner.Opposing.Tube hiding alpha beta

abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

def params (b σ τ h m : ℝ) : Params :=
  (m, σ/τ, h, (1-root b τ)/τ, m*(1+root b τ)/τ)

def time (b σ τ h : ℝ) : ℝ := center b τ + σ*h

def U (p : Params) := p.2.2.2.1-p.2.1*p.2.2.1/2
def V (p : Params) := p.2.2.2.2+p.1*p.2.1*p.2.2.1/2
def den (b : ℝ) (p : Params) := 4*b*(1+p.2.1^2)
def left (b : ℝ) (p : Params) := 1/4 + U p ^ 2 / den b p
def right (b : ℝ) (p : Params) := p.1^2/4 + V p ^ 2 / den b p
def cross (b : ℝ) (p : Params) := p.1/4 - U p * V p / den b p

def errA (b : ℝ) (p : Params) :=
  (p.2.1*p.2.2.2.1^2+p.2.2.1/2*(p.2.2.2.1+U p))/den b p

def errB (b : ℝ) (p : Params) :=
  (p.2.1*p.2.2.2.2^2-p.1*p.2.2.1/2*(p.2.2.2.2+V p))/den b p

def errC (b : ℝ) (p : Params) :=
  -(2*b*p.1*p.2.1+p.2.2.1*(p.1*U p-p.2.2.2.2))/den b p

theorem den_pos {b : ℝ} (hb : 0 < b) (p : Params) : 0 < den b p := by
  unfold den; positivity

theorem params_bound {b σ τ h m L : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ)
    (hτ : σ ≤ τ) (hh : |h| ≤ L) (hm : 0 < m) (hm1 : m ≤ 1) (hmτ : m ≤ τ) :
    ‖params b σ τ h m‖ ≤ 3+b+L := by
  have ht := hσ.trans_le hτ
  have hL := (abs_nonneg h).trans hh
  have h₁ : 1 ≤ root b τ := by
    unfold root
    exact one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have h₂ : root b τ ≤ 1+b*τ := by
    unfold root
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ b*τ^2 by positivity) (sub_nonneg.mpr hb),
      show 0 ≤ b*τ by positivity]
  simp only [params,Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨by rw [abs_of_pos hm]; linarith, ?_, hh.trans (by linarith), ?_, ?_⟩
  · rw [abs_of_pos (div_pos hσ ht)]
    exact ((div_le_one ht).mpr hτ).trans (by linarith)
  · rw [abs_div,abs_of_pos ht,abs_of_nonpos (sub_nonpos.mpr h₁),div_le_iff₀ ht]
    nlinarith only [h₂,ht,mul_nonneg hL ht.le]
  · rw [abs_of_pos (by positivity : 0 < m*(1+root b τ)/τ),div_le_iff₀ ht]
    nlinarith only [hmτ,ht,mul_le_mul_of_nonneg_left h₂ hm.le,
      mul_le_mul_of_nonneg_right hm1 (show 0 ≤ b*τ by positivity),mul_nonneg hL ht.le]

theorem err_cont {b : ℝ} (hb : 0 < b) :
    Continuous (errA b) ∧ Continuous (errB b) ∧ Continuous (errC b) := by
  have hd : Continuous (den b) := by unfold den; fun_prop
  unfold errA errB errC U V
  exact ⟨Continuous.div₀ (by fun_prop) hd (fun p => (den_pos hb p).ne'),
    Continuous.div₀ (by fun_prop) hd (fun p => (den_pos hb p).ne'),
    Continuous.div₀ (by fun_prop) hd (fun p => (den_pos hb p).ne')⟩

theorem err_bound {b : ℝ} (hb : 1 ≤ b) (L : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ σ τ h m : ℝ, 0 < σ → σ ≤ τ → |h| ≤ L →
      0 < m → m ≤ 1 → m ≤ τ →
      let p := params b σ τ h m
      |errA b p| ≤ H ∧ |errB b p| ≤ H ∧ |errC b p| ≤ H := by
  obtain ⟨hA,hB,hC⟩ := err_cont (zero_lt_one.trans_le hb)
  have hf := (hA.abs.add hB.abs).add hC.abs
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Params) (3+b+L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro σ τ h m hσ hτ hh hm hm1 hmτ p
  have hp : p ∈ Metric.closedBall (0:Params) (3+b+L) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact params_bound hb hσ hτ hh hm hm1 hmτ
  have hkp := (hK p hp).trans (le_max_right 1 K)
  simp only [Real.norm_eq_abs,Pi.add_apply] at hkp
  have hz : 0 ≤ |errA b p|+|errB b p|+|errC b p| := by positivity
  rw [abs_of_nonneg hz] at hkp
  exact ⟨by linarith [abs_nonneg (errB b p),abs_nonneg (errC b p)],
    by linarith [abs_nonneg (errA b p),abs_nonneg (errC b p)],
    by linarith [abs_nonneg (errA b p),abs_nonneg (errB b p)]⟩

theorem uv_formula (b σ τ h m : ℝ) :
    U (params b σ τ h m) = uMinus (time b σ τ h)/τ ∧
    V (params b σ τ h m) = m * uPlus (time b σ τ h)/τ := by
  unfold U V params uMinus uPlus time Wigner.Opposing.Tube.center root
  constructor <;> simp only [div_eq_mul_inv] <;> ring

theorem damping_parameters {b σ τ m : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hm : 0 < m) (h : ℝ) :
    let p := params b σ τ h m
    let t := time b σ τ h
    (coeffA b (frequency σ τ) t).re = σ*left b p ∧
    (coeffB b (frequency σ τ) t).re = σ/m^2*right b p ∧
    (coeffC b (frequency σ τ) t).re = -(2*σ/m)*cross b p := by
  intro p t
  have hd : den b p = 4*b*(σ^2+τ^2)/τ^2 := by
    simp only [den,p,params]; field_simp; ring
  have hu : U p = uMinus t/τ := (uv_formula _ _ _ _ _).1
  have hv : V p = m*uPlus t/τ := (uv_formula _ _ _ _ _).2
  rw [coeffA_re, coeffB_re, coeffC_re]
  unfold left right cross
  rw [hu,hv,hd,show p.1 = m by rfl]
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp; ring

theorem imag_formula (b σ τ t : ℝ) :
    (coeffA b (frequency σ τ) t).im = τ/4 - uMinus t^2/(4*b)*(τ/(σ^2+τ^2)) ∧
    (coeffB b (frequency σ τ) t).im = τ/4 - uPlus t^2/(4*b)*(τ/(σ^2+τ^2)) ∧
    (coeffC b (frequency σ τ) t).im = -τ/2 - uMinus t*uPlus t/(2*b)*(τ/(σ^2+τ^2)) := by
  have hs : Complex.normSq (frequency σ τ) = σ^2+τ^2 := by
    simp [frequency,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,sq]
  simp only [coeffA, coeffB, coeffC, Complex.add_im, Complex.div_im, Complex.mul_im,
    Complex.inv_im,hs,Complex.neg_im,Complex.ofReal_re, Complex.ofReal_im]
  norm_num [frequency,Complex.mul_re,Complex.mul_im]
  constructor <;> first | ring1 | constructor <;> ring1

theorem root_sq {b : ℝ} (hb : 0 < b) (τ : ℝ) : root b τ ^ 2 = 1+b*τ^2 := by
  unfold root; exact Real.sq_sqrt (by positivity)

theorem reference_phases {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    alpha b τ = τ/4 - (1-root b τ)^2/(4*b*τ) ∧
    beta b τ = τ/4 - (1+root b τ)^2/(4*b*τ) := by
  have hr := root_sq hb τ
  have hpos : 0 < root b τ := by unfold root; positivity
  constructor
  · unfold alpha
    field_simp
    nlinarith only [hr,congrArg (fun x => x * root b τ) hr]
  · unfold beta
    field_simp
    nlinarith only [hr]

theorem phases {b σ τ m : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hτ : 0 < τ)
    (hm : 0 < m) (h : ℝ) :
    let p := params b σ τ h m
    let t := time b σ τ h
    (coeffA b (frequency σ τ) t).im = alpha b τ + σ * errA b p ∧
    (coeffB b (frequency σ τ) t).im = beta b τ + σ/m^2 * errB b p ∧
    (coeffC b (frequency σ τ) t).im = σ/m * errC b p := by
  intro p t
  obtain ⟨ha,hb',hc⟩ := imag_formula b σ τ t
  obtain ⟨hα,hβ⟩ := reference_phases hb hτ
  have hd : den b p = 4*b*(σ^2+τ^2)/τ^2 := by
    simp only [den,p,params]; field_simp; ring
  have ht : t = 2*root b τ+σ*h := rfl
  rw [ha,hb',hc,hα,hβ]
  unfold errA errB errC
  rw [hd]
  simp only [p,params,U,V,ht,uMinus,uPlus]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · field_simp
    nlinarith only [root_sq hb τ]

theorem determinant (b : ℝ) (p : Params) :
    left b p * right b p - cross b p ^ 2 = (p.1*U p+V p)^2 / (4*den b p) := by
  unfold left right cross
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem low_determinant {b σ τ h : ℝ} (hτ : 0 < τ) :
    let p := params b σ τ h τ
    left b p * right b p - cross b p ^ 2 = 1 / den b p := by
  intro p
  have he : p.1*U p + V p = 2 := by
    simp only [U,V,p,params]; field_simp; ring
  rw [determinant, he]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

end Flandrin.OpposingCenter.Pure
