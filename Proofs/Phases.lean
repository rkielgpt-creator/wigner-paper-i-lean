module
public import Mehler
public import CutClock

@[expose] public section
namespace Flandrin
open Complex MeasureTheory ProbabilityTheory Set Finset
open scoped ComplexConjugate BigOperators
noncomputable section
def phasePlane (z w : ℂ) (x : ℝ × ℝ) := wigner1 (hermitePacket z) (hermitePacket w) x.1 x.2
theorem phasePlane_L1 (z w : ℂ) : Integrable (phasePlane z w) (volume.prod volume) := by
  let B : ℂ := 2*(z+conj w)
  let D : ℂ := 2*I*(conj w-z)
  let C : ℂ := (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)) * Complex.exp (-2*z*conj w)
  let g (b:ℂ) (x:ℝ) := Complex.exp ((-1:ℂ)*(x:ℂ)^2+b*x)
  have hi (b:ℂ) : Integrable (g b) := by
    simpa only [g,add_zero] using integrable_cexp_quadratic' (b:=(-1:ℂ)) (by norm_num) b 0
  have h (x:ℝ×ℝ) : phasePlane z w x = C*(g B x.1*g D x.2) := by
    unfold phasePlane C g
    rw [wigner1_packets]
    have he : -(x.1:ℂ)^2-(x.2:ℂ)^2+2*((x.1:ℂ)-I*x.2)*z+2*((x.1:ℂ)+I*x.2)*conj w-2*z*conj w =
      -2*z*conj w+((-1:ℂ)*(x.1:ℂ)^2+B*x.1)+((-1:ℂ)*(x.2:ℂ)^2+D*x.2) := by dsimp [B,D]; ring
    rw [he,Complex.exp_add,Complex.exp_add]; ring
  rw [funext h]
  exact ((hi B).mul_prod (hi D)).const_mul C
theorem phase_tilt_L1 (z w : ℂ) (δ : ℝ) (hd : 0≤δ) :
    Integrable (fun x:ℝ×ℝ => (Real.exp (-(δ*(x.1^2+x.2^2))):ℂ)*phasePlane z w x) (volume.prod volume) := by
  have hm : Measurable (phasePlane z w) := by unfold phasePlane; simp_rw [wigner1_packets]; fun_prop
  apply (phasePlane_L1 z w).norm.mono' (by fun_prop)
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd (add_nonneg (sq_nonneg _) (sq_nonneg _)))))
def phaseVolume (d : ℕ) := Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))
def quadraticWindow {d : ℕ} (rates : Fin d → ℝ) (x : Fin d → ℝ×ℝ) := ∑ i, rates i*((x i).1^2+(x i).2^2)
def packetCut {d : ℕ} (rates:Fin d→ℝ) (z w:Fin d→ℂ) (R:ℝ) :=
    ∫ x in {x | quadraticWindow rates x ≤ R},
      wignerN (packetTensor fun i => hermitePacket (z i)) (packetTensor fun i => hermitePacket (w i))
        (fun i => (x i).1) (fun i => (x i).2) ∂phaseVolume d
/-- Laplace pairing of the actual (not predefined Laguerre) d-dimensional
Wigner integral over the coupled anisotropic threshold window. -/
theorem packetCut_transform {d : ℕ} (rates : Fin d→ℝ) (hRates : ∀ i,0≤rates i) (z w : Fin d→ℂ)
    (s:ℝ) (hs:0<s) :
    (∫ R, packetCut rates z w R ∂expMeasure s) =
      ∏ i, (Real.sqrt Real.pi:ℂ)/(1+↑(s*rates i)) *
          Complex.exp (2*z i*conj (w i)*((1-↑(s*rates i))/(1+↑(s*rates i)))) := by
  let μ := phaseVolume d
  letI : SigmaFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  let f (i : Fin d) := phasePlane (z i) (w i)
  have hf : Integrable (fun x => ∏ i, f i (x i)) μ := Integrable.fintype_prod (fun i => phasePlane_L1 _ _)
  unfold packetCut
  simp_rw [wignerN_product]
  change (∫ R,(∫ x in {x |quadraticWindow rates x≤R},∏ i, f i (x i) ∂μ) ∂expMeasure s) = _
  have hpos (x : Fin d → ℝ×ℝ) : 0≤quadraticWindow rates x := Finset.sum_nonneg (fun i _ => mul_nonneg (hRates i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [cutoff_clock μ _ (by unfold quadraticWindow; fun_prop) (Filter.Eventually.of_forall hpos) _ hf s hs]
  have he (x : Fin d → ℝ×ℝ) : (Real.exp (-(s*quadraticWindow rates x)):ℂ) * (∏ i,f i (x i)) =
      ∏ i, ((Real.exp (-((s*rates i)*((x i).1^2+(x i).2^2))):ℂ)*f i (x i)) := by
    rw [Finset.prod_mul_distrib,←Complex.ofReal_prod,←Real.exp_sum]
    congr 2; unfold quadraticWindow
    simp [Finset.mul_sum,mul_assoc]
  simp_rw [he]
  change (∫ x, _ ∂Measure.pi (fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))) = _
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : Fin d => (volume:Measure ℝ).prod (volume:Measure ℝ))
      (fun (i:Fin d) (p:ℝ×ℝ) => (Real.exp (-((s*rates i)*(p.1^2+p.2^2))):ℂ)*f i p)]
  apply Finset.prod_congr rfl
  intro i _
  rw [integral_prod _ (phase_tilt_L1 (z i) (w i) (s*rates i) (mul_nonneg hs.le (hRates i)))]
  exact packet_wigner_tilt _ (mul_nonneg hs.le (hRates i)) (z i) (w i)
#print axioms packetCut_transform
end
end Flandrin
