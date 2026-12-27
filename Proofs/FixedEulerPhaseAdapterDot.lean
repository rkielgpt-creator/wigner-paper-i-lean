module
public import FixedEulerPhaseDifferentialDot
@[expose] public section

/-! Source-only actual phase adapter for Paper I supplement Lemma 1.5,
Eq. (1.12). The coordinate derivative is taken before evaluation at ty,
exactly as in the manuscript. The only lower bound is the Euler-ray
derivative supplied by fc:finite. The subsequent Stirling/polarization,
grid, dyadic and operator arguments are outside this module. -/

namespace WignerPaperIFixedEuler
namespace Augmented
open Finset Polynomial
open scoped BigOperators
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def delta (j k : κ) : ℝ := if k=j then 1 else 0

def coordShift (j : κ) (y : κ → ℝ) (x : ℝ) (k : κ) : ℝ :=
  y k + delta j k * x

def scaleRay (y : κ → ℝ) (t : ℝ) (k : κ) : ℝ := t*y k

theorem sum_delta (j : κ) (f : κ → ℝ) :
    ∑ k, f k * delta j k = f j := by
  simp [delta,mul_ite]

omit [Fintype ι] in
theorem rowArg_coordShift (b : ι → κ → ℝ) (y : κ → ℝ)
    (j : κ) (x : ℝ) (i : ι) :
    rowArg b (coordShift j y x) i = rowArg b y i + b i j*x := by
  unfold rowArg coordShift
  calc
    _ = (∑ k,b i k*y k) + ∑ k,(b i k*x)*delta j k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [sum_delta]

omit [Fintype ι] [DecidableEq κ] in
theorem rowArg_scaleRay (b : ι → κ → ℝ) (y : κ → ℝ) (t : ℝ) (i : ι) :
    rowArg b (scaleRay y t) i = t*rowArg b y i := by
  unfold rowArg scaleRay
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The literal rescaled cubic Pρ. T denotes T' in the manuscript. -/
def rescaledCubic (T : κ → κ → κ → ℝ) (y : κ → ℝ) : ℝ :=
  (1/12:ℝ) * ∑ a, ∑ b, ∑ c, T a b c * y a * y b * y c

def phase (T : κ → κ → κ → ℝ) (energy : ι → ℝ) (b : ι → κ → ℝ)
    (y : κ → ℝ) : ℝ :=
  rescaledCubic T y + ∑ i, energy i * phi (rowArg b y i)

def cubicLinePoly (T : κ → κ → κ → ℝ) (j : κ) (y : κ → ℝ) : P :=
  C (1/12:ℝ) * ∑ a, ∑ b, ∑ c,
    C (T a b c) * (affPoly (y a) (delta j a) *
      affPoly (y b) (delta j b) * affPoly (y c) (delta j c))

theorem cubicLinePoly_eval (T : κ → κ → κ → ℝ) (j : κ) (y : κ → ℝ)
    (x : ℝ) :
    (cubicLinePoly T j y).eval x = rescaledCubic T (coordShift j y x) := by
  simp [cubicLinePoly, rescaledCubic, coordShift, affPoly_eval,
    Polynomial.eval_finsetSum, mul_assoc]

theorem cubicLineThird (T : κ → κ → κ → ℝ) (j : κ) (y : κ → ℝ)
    (x : ℝ) :
    (cubicLinePoly T j y).derivative.derivative.derivative.eval x = T j j j/2 := by
  simp only [cubicLinePoly, Polynomial.derivative_C_mul, Polynomial.derivative_sum,
    affineTripleD3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hc (a b : κ) :
      (∑ c, T a b c*(6*delta j a*delta j b*delta j c)) =
        T a b j*(6*delta j a*delta j b) := by
    calc
      _ = ∑ c,(T a b c*(6*delta j a*delta j b))*delta j c := by
        apply Finset.sum_congr rfl
        intro c h
        ring
      _ = _ := sum_delta j (fun c => T a b c*(6*delta j a*delta j b))
  have hb (a : κ) :
      (∑ b, T a b j*(6*delta j a*delta j b)) = T a j j*(6*delta j a) := by
    calc
      _ = ∑ b,(T a b j*(6*delta j a))*delta j b := by
        apply Finset.sum_congr rfl
        intro b h
        ring
      _ = _ := sum_delta j (fun b => T a b j*(6*delta j a))
  have ha : (∑ a,T a j j*(6*delta j a)) = 6*T j j j := by
    calc
      _ = ∑ a,(T a j j*6)*delta j a := by
        apply Finset.sum_congr rfl
        intro a h
        ring
      _ = T j j j*6 := sum_delta j (fun a => T a j j*6)
      _ = _ := by ring
  simp_rw [hc,hb,ha]
  ring

/-- Three coordinate derivatives of the actual phase, evaluated at y.
The line parameter is evaluated at zero only after the three derivatives
are taken. -/
def phaseThird (T : κ → κ → κ → ℝ) (energy : ι → ℝ)
    (b : ι → κ → ℝ) (j : κ) (y : κ → ℝ) : ℝ :=
  deriv (deriv (deriv (fun x => phase T energy b (coordShift j y x)))) 0

theorem phaseThird_formula (T : κ → κ → κ → ℝ) (energy : ι → ℝ)
    (b : ι → κ → ℝ) (j : κ) (y : κ → ℝ) :
    phaseThird T energy b j y =
      T j j j/2 + ∑ i, (energy i*(b i j)^3)*phi3 (rowArg b y i) := by
  have hpoly := polynomialJet (cubicLinePoly T j y)
  have hosc : ScalarJet3
      (fun x => ∑ i, energy i*phi (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*b i j)*phi1 (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*(b i j)^2)*phi2 (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*(b i j)^3)*phi3 (rowArg b y i+b i j*x)) := by
    exact ScalarJet3.sum fun i => weightedPhiJet (energy i) (rowArg b y i) (b i j)
  have hsum := hpoly.add hosc
  have heq : (fun x => phase T energy b (coordShift j y x)) =
      fun x => (cubicLinePoly T j y).eval x +
        ∑ i, energy i*phi (rowArg b y i+b i j*x) := by
    funext x
    unfold phase
    rw [← cubicLinePoly_eval]
    simp_rw [rowArg_coordShift]
  unfold phaseThird
  rw [heq, hsum.third_eq]
  simp only [cubicLineThird,mul_zero,add_zero]

theorem node_one_mul (s t : ℝ) : node 1 (t*s) = node s t := by
  unfold node
  congr 1
  ring

/-- Literal Eq. (1.12), as an equality between functions of the ray
parameter. Here tau is T'_{jjj}; the normalized third derivative is
the actual one of the cubic plus arctangent remainder phase. -/
theorem phaseThird_scaled_eq112 (T : κ → κ → κ → ℝ) (energy : ι → ℝ)
    (b : ι → κ → ℝ) (j : κ) (y : κ → ℝ) (R : ℝ) :
    (fun t => phaseThird T energy b j (scaleRay y t) / R^3) =
      signedThirdForm energy b (T j j j) R j y := by
  funext t
  rw [phaseThird_formula]
  simp_rw [phi3,rowArg_scaleRay,node_one_mul]
  unfold signedThirdForm
  rw [add_div, Finset.sum_div, H_at_one, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Actual first consequence of fc:finite in the nonlinear-phase case
of Lemma 1.5. The assumptions are exactly the positive normalized
chosen column and the damping budget at y. No box estimate is claimed. -/
theorem actual_eq112_euler_lower (T : κ → κ → κ → ℝ) (energy : ι → ℝ)
    (b : ι → κ → ℝ) (j : κ) (y : κ → ℝ) (R h : ℝ)
    (hh : 1 ≤ h) (hE : ∀ i, 1 ≤ energy i)
    (hb : ∀ i k, 0 ≤ b i k) (htau : 0 ≤ T j j j) (hR : 0 < R)
    (hcol : cubicWeight energy b (T j j j) j = R^3)
    (hZ : damping b y ≤ 2*h) :
    ∃ l : Nat, (l:ℝ) ≤ 20010000*h ∧
      |(E^[l]) (fun t => phaseThird T energy b j (scaleRay y t) / R^3) 1| ≥
        Real.exp (-20010000*h^2*Real.log (2*h)) := by
  rw [phaseThird_scaled_eq112]
  exact augmented_euler_lower energy b (T j j j) R j y h hh hE hb htau hR hcol hZ

#print axioms rowArg_coordShift
#print axioms cubicLineThird
#print axioms phaseThird_formula
#print axioms phaseThird_scaled_eq112
#print axioms actual_eq112_euler_lower

end
end Augmented
end WignerPaperIFixedEuler
