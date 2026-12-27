module
public import WignerSupplementVacuumLocalBranchDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
/-! Supplement (5.4): exact C² derivative Gaussian envelope.
The actual resolvent is a smooth finite matrix inverse on a
near-origin neighborhood. Its derivatives enter the homogeneous
quadratic exponent through a fixed bounded linear functional.
The final polynomial factors are absorbed in the strict Gaussian
margin. No bound on the full unbounded physical operator derivative
is postulated. -/
open Complex MeasureTheory Matrix Filter
open scoped ContDiff Matrix BigOperators Topology ComplexConjugate ComplexInnerProductSpace

noncomputable section
namespace Wigner.SupplementPV
open Flandrin
abbrev XYDot := ℝ×ℝ

def axisXDot : XYDot := (1,0)
def axisYDot : XYDot := (0,1)
def coherentPartialDot (v:XYDot) (f:XYDot→ℂ) (p:XYDot) : ℂ := fderiv ℝ f p v

theorem partial_mul_dot {f g:XYDot→ℂ} {p v:XYDot}
    (hf:DifferentiableAt ℝ f p) (hg:DifferentiableAt ℝ g p) :
    coherentPartialDot v (fun x=>f x*g x) p =
      coherentPartialDot v f p*g p+f p*coherentPartialDot v g p := by
  unfold coherentPartialDot
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  erw [h]
  simp [mul_comm,add_comm]

theorem partial_add_dot {f g:XYDot→ℂ} {p v:XYDot}
    (hf:DifferentiableAt ℝ f p) (hg:DifferentiableAt ℝ g p) :
    coherentPartialDot v (fun x=>f x+g x) p =
      coherentPartialDot v f p+coherentPartialDot v g p := by
  unfold coherentPartialDot
  erw [fderiv_add hf hg]
  rfl

theorem partial_exp_dot {f:XYDot→ℂ} {p v:XYDot} (hf:DifferentiableAt ℝ f p) :
    coherentPartialDot v (fun x=>Complex.exp (f x)) p =
      Complex.exp (f p)*coherentPartialDot v f p := by
  unfold coherentPartialDot
  rw [hf.hasFDerivAt.cexp.fderiv]
  rfl

theorem partial_diff_of_C2_dot {f:XYDot→ℂ} {p v:XYDot} (hf:ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (coherentPartialDot v f) p := by
  have h := hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)
  exact ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt.comp p h).differentiableAt (by norm_num)

theorem partial_mixed_eq_iterated_dot {f:XYDot→ℂ} {p v w:XYDot}
    (hf:ContDiffAt ℝ 2 f p) :
    coherentPartialDot v (coherentPartialDot w f) p =
      iteratedFDeriv ℝ 2 f p ![v,w] := by
  have h := hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)
  have h' := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp p
    (h.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  unfold coherentPartialDot
  erw [h',iteratedFDeriv_two_apply]
  rfl

theorem partial_norm_le_iterated_dot (f:XYDot→ℂ) (p v:XYDot) (hv:‖v‖≤1) :
    ‖coherentPartialDot v f p‖ ≤ ‖iteratedFDeriv ℝ 1 f p‖ := by
  rw [norm_iteratedFDeriv_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg (fderiv ℝ f p)))

theorem partial_mixed_norm_le_iterated_dot {f:XYDot→ℂ} {p v w:XYDot}
    (hf:ContDiffAt ℝ 2 f p) (hv:‖v‖≤1) (hw:‖w‖≤1) :
    ‖coherentPartialDot v (coherentPartialDot w f) p‖ ≤ ‖iteratedFDeriv ℝ 2 f p‖ := by
  rw [partial_mixed_eq_iterated_dot hf]
  apply ((iteratedFDeriv ℝ 2 f p).le_opNorm ![v,w]).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa [Fin.prod_univ_two] using mul_le_mul hv hw (norm_nonneg _) zero_le_one

theorem partial_product_exp_dot {c E:XYDot→ℂ} {p v:XYDot}
    (hc:DifferentiableAt ℝ c p) (hE:DifferentiableAt ℝ E p) :
    coherentPartialDot v (fun x=>c x*Complex.exp (E x)) p =
      (coherentPartialDot v c p+c p*coherentPartialDot v E p)*Complex.exp (E p) := by
  rw [partial_mul_dot hc hE.cexp,partial_exp_dot hE]
  ring

theorem partial_mixed_product_exp_dot {c E:XYDot→ℂ} {p v w:XYDot}
    (hc:ContDiffAt ℝ 2 c p) (hE:ContDiffAt ℝ 2 E p) :
    coherentPartialDot v (coherentPartialDot w (fun x=>c x*Complex.exp (E x))) p =
      (coherentPartialDot v (coherentPartialDot w c) p+
        coherentPartialDot v c p*coherentPartialDot w E p+
        c p*coherentPartialDot v (coherentPartialDot w E) p+
        coherentPartialDot w c p*coherentPartialDot v E p+
        c p*coherentPartialDot w E p*coherentPartialDot v E p)*Complex.exp (E p) := by
  have heq : coherentPartialDot w (fun x=>c x*Complex.exp (E x)) =ᶠ[𝓝 p]
      fun x=>(coherentPartialDot w c x+c x*coherentPartialDot w E x)*Complex.exp (E x) := by
    filter_upwards [hc.eventually (by norm_num),hE.eventually (by norm_num)] with x hcx hEx
    exact partial_product_exp_dot (hcx.differentiableAt (by norm_num))
      (hEx.differentiableAt (by norm_num))
  have hc0 := hc.differentiableAt (by norm_num)
  have hE0 := hE.differentiableAt (by norm_num)
  have hwc := partial_diff_of_C2_dot hc (v:=w)
  have hwE := partial_diff_of_C2_dot hE (v:=w)
  unfold coherentPartialDot at heq ⊢
  rw [heq.fderiv_eq]
  change coherentPartialDot v (fun x=>(coherentPartialDot w c x+
      c x*coherentPartialDot w E x)*Complex.exp (E x)) p=_
  erw [partial_mul_dot (hwc.add (hc0.mul hwE)) hE0.cexp,
    partial_add_dot hwc (hc0.mul hwE),partial_mul_dot hc0 hwE,partial_exp_dot hE0]
  simp only [Pi.add_apply,Pi.mul_apply]
  unfold coherentPartialDot
  ring

def coherentDerivativeDot (α:Fin 4) (f:XYDot→ℂ) (p:XYDot) : ℂ :=
  ![f p,coherentPartialDot axisXDot f p,coherentPartialDot axisYDot f p,
    coherentPartialDot axisYDot (coherentPartialDot axisXDot f) p] α

theorem polynomial_absorbed_by_exp_dot {lam:ℝ} (hlam:0<lam) :
    ∃ B:ℝ,0≤B ∧ ∀ R:ℝ,0≤R→(1+R)^2≤B*Real.exp (lam*R) := by
  let b:=min 1 (lam/2)
  have hb:0<b:=by dsimp [b]; positivity
  have hb1:b≤1:=min_le_left _ _
  have hblam:2*b≤lam:=by dsimp [b]; linarith [min_le_right (1:ℝ) (lam/2)]
  refine ⟨(1/b)^2,by positivity,?_⟩
  intro R hR
  have h : b*(1+R)≤Real.exp (b*R) := by
    calc
      _ ≤ 1+b*R := by nlinarith
      _ ≤ _ := by linarith [Real.add_one_le_exp (b*R)]
  have hh : 1+R ≤ (1/b)*Real.exp (b*R) := by
    calc
      _ ≤ Real.exp (b*R)/b := (le_div_iff₀ hb).2 (by simpa [mul_comm] using h)
      _ = _ := by ring
  calc
    _ ≤ ((1/b)*Real.exp (b*R))^2 := pow_le_pow_left₀ (by linarith) hh 2
    _ = (1/b)^2*Real.exp ((2*b)*R) := by rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hblam hR)) (sq_nonneg _)

/-- General exact four derivative envelope, using only actual C² facts
and coefficient derivative bounds, not a Fourier/Hilbert--Schmidt
assumption. Polynomial cost is absorbed by a slightly larger q'<1. -/
theorem four_coherent_derivative_envelope_dot {q C0 C1:ℝ} (hq:q<1) (hC0:0≤C0) (hC1:0≤C1) :
    ∃ q' C:ℝ,q<q' ∧ q'<1 ∧ 0≤C ∧
      ∀ (c E:XYDot→ℂ) (p:XYDot) (R:ℝ),0≤R→
      ContDiffAt ℝ 2 c p→ContDiffAt ℝ 2 E p→
      (∀ α:Fin 4,‖coherentDerivativeDot α c p‖≤C0) →
      (∀ α:Fin 4,α≠0→‖coherentDerivativeDot α E p‖≤C1*R) →
      (E p).re≤q*R/2 →
      ∀ α:Fin 4,‖coherentDerivativeDot α (fun x=>c x*Complex.exp (E x)) p‖≤
        C*Real.exp (q'*R/2) := by
  let q':=(1+q)/2
  have hq':q<q':=by dsimp [q']; linarith
  have hq'1:q'<1:=by dsimp [q']; linarith
  obtain ⟨B,hB,habs⟩ := polynomial_absorbed_by_exp_dot (show 0<(q'-q)/2 by linarith)
  let A:=C0*(1+3*C1+C1^2)
  have hA:0≤A:=by dsimp [A]; positivity
  refine ⟨q',A*B,hq',hq'1,mul_nonneg hA hB,?_⟩
  intro c E p R hR hc hE hcB hEB hRe α
  have hc0 : ‖c p‖≤C0 := hcB 0
  have hcx : ‖coherentPartialDot axisXDot c p‖≤C0 := hcB 1
  have hcy : ‖coherentPartialDot axisYDot c p‖≤C0 := hcB 2
  have hcxy : ‖coherentPartialDot axisYDot (coherentPartialDot axisXDot c) p‖≤C0 := hcB 3
  have hEx : ‖coherentPartialDot axisXDot E p‖≤C1*R := hEB 1 (by decide)
  have hEy : ‖coherentPartialDot axisYDot E p‖≤C1*R := hEB 2 (by decide)
  have hExy : ‖coherentPartialDot axisYDot (coherentPartialDot axisXDot E) p‖≤C1*R :=
    hEB 3 (by decide)
  have he : ‖Complex.exp (E p)‖≤Real.exp (q*R/2) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hRe
  have hpoly : C0*(1+3*(C1*R)+(C1*R)^2) ≤ A*(1+R)^2 := by
    dsimp [A]
    nlinarith [mul_nonneg hC0 hR,mul_nonneg hC0 (sq_nonneg R),
      mul_nonneg (mul_nonneg hC0 hC1) hR,mul_nonneg (mul_nonneg hC0 hC1) (sq_nonneg R),
      mul_nonneg (mul_nonneg hC0 (sq_nonneg C1)) hR]
  have hpoly' : C0*(1+C1*R)≤A*(1+R)^2 := by
    apply le_trans _ hpoly
    nlinarith [mul_nonneg hC0 (mul_nonneg hC1 hR),
      mul_nonneg hC0 (sq_nonneg (C1*R))]
  have hpoly0 : C0≤A*(1+R)^2 := (by
    nlinarith [mul_nonneg hC0 (mul_nonneg hC1 hR)] : C0≤C0*(1+C1*R)).trans hpoly'
  have hfinish : A*(1+R)^2*Real.exp (q*R/2) ≤ A*B*Real.exp (q'*R/2) := by
    calc
      _ ≤ A*(B*Real.exp ((q'-q)/2*R))*Real.exp (q*R/2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (habs R hR) hA) (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc A, mul_assoc B,←Real.exp_add,show (q'-q)/2*R + q*R/2 = q'*R/2 by ring]; ring
  apply le_trans _ hfinish
  fin_cases α
  · change ‖c p*Complex.exp (E p)‖≤_
    rw [norm_mul]
    exact mul_le_mul (hc0.trans hpoly0) he (norm_nonneg _) (by positivity)
  · change ‖coherentPartialDot axisXDot (fun x=>c x*Complex.exp (E x)) p‖≤_
    rw [partial_product_exp_dot (hc.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num)),
      norm_mul]
    apply mul_le_mul _ he (norm_nonneg _) (by positivity)
    exact ((norm_add_le _ _).trans
      (add_le_add hcx ((norm_mul _ _).le.trans (mul_le_mul hc0 hEx (norm_nonneg _) hC0)))).trans
      (by convert hpoly' using 1 <;> ring)
  · change ‖coherentPartialDot axisYDot (fun x=>c x*Complex.exp (E x)) p‖≤_
    rw [partial_product_exp_dot (hc.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num)),
      norm_mul]
    apply mul_le_mul _ he (norm_nonneg _) (by positivity)
    exact ((norm_add_le _ _).trans
      (add_le_add hcy ((norm_mul _ _).le.trans (mul_le_mul hc0 hEy (norm_nonneg _) hC0)))).trans
      (by convert hpoly' using 1 <;> ring)
  · change ‖coherentPartialDot axisYDot (coherentPartialDot axisXDot (fun x=>c x*Complex.exp (E x))) p‖≤_
    rw [partial_mixed_product_exp_dot hc hE,norm_mul]
    apply mul_le_mul _ he (norm_nonneg _) (by positivity)
    apply le_trans (norm_add_le _ _)
    apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
    apply le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
    apply le_trans (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl)
    simp only [norm_mul]
    calc
      _ ≤ C0+C0*(C1*R)+C0*(C1*R)+C0*(C1*R)+C0*(C1*R)*(C1*R) := by gcongr
      _ = C0*(1+3*(C1*R)+(C1*R)^2) := by ring
      _ ≤ _ := hpoly

#print axioms partial_mixed_eq_iterated_dot
#print axioms partial_mixed_product_exp_dot
#print axioms polynomial_absorbed_by_exp_dot
#print axioms four_coherent_derivative_envelope_dot

end Wigner.SupplementPV
