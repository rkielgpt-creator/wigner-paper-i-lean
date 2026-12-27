module
public import SupplementGraphGamma

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

def trail (z b : Fin d → ℂ) (t : ℝ) :=
  Complex.exp (exponent z b t) • packetLp (affine z b t)

theorem trail_smooth (z b : Fin d → ℂ) : ContDiff ℝ 2 (trail z b) := by
  exact (Complex.contDiff_exp.comp (show ContDiff ℝ 2 (exponent z b) by
    have h : ContDiff ℝ 2 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    unfold exponent; fun_prop)).smul
    (packet_real (u := fun t i => z i + t*b i) (by fun_prop))

theorem trail_zero (z b : Fin d → ℂ) : trail z b 0 = packetLp z := by
  have h : affine z b 0 = z := by ext; simp [affine]
  simp [trail,h,exponent]

theorem trail_coord (z b : Fin d → ℂ) (t : ℝ) (k : OccupationDot d) :
    coordB k (trail z b t) =
      Complex.exp (exponent z b t) * ((Real.sqrt (gramMass d):ℂ) *
        gammaCoeff (affine z b t) k) := by
  rw [trail,map_smul,smul_eq_mul,coordB_apply,bargmann_packet]
  rfl

theorem lin_scale (w : Mode d → ℂ) (v : Seq d) (k : OccupationDot d) (c : ℂ) :
    lin w (fun k => c * v k) k = c * lin w v k := by
  rw [lin,lin,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold raw
  split <;> ring

theorem lin_of_packet (z b : Fin d → ℂ) (k : OccupationDot d) :
    lin (weight b) (gammaCoeff z) k =
    (∑ i, weight b (true,i) * raw (true,i) (gammaCoeff z) k) +
    (∑ i, -2*conj (b i)*z i) * gammaCoeff z k := by
  rw [lin,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [annihilate]
  simp only [weight,Bool.false_eq_true,ite_false]
  have hh : (Real.sqrt 2:ℂ)^2 = 2 := by
    rw [←ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination -conj (b i) * z i * gammaCoeff z k * hh

theorem trail_deriv (z b : Fin d → ℂ) (t : ℝ) (k : OccupationDot d) :
    coordB k (deriv (trail z b) t) =
      lin (weight b) (fun j => coordB j (trail z b t)) k := by
  have h := (((trail_smooth z b).differentiable (by decide)) t).hasDerivAt
  apply (((coordB k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h).unique
  change HasDerivAt (fun u => coordB k (trail z b u)) _ t
  simp_rw [trail_coord]
  rw [lin_scale,lin_scale,lin_of_packet]
  have hh := (exponent_diff z b t).cexp.fun_mul
    ((gamma_diff z b k t).const_mul (Real.sqrt (gramMass d):ℂ))
  convert hh using 1
  ring

#print axioms trail_deriv
end Flandrin.Graph
