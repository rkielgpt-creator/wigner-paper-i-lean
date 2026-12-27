module
public import FixedEulerAugmentedWeightsDot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section

/-! Source-only scalar differential pieces for the literal Eq. (1.12).
The third derivatives are actual derivatives, not assumed formulas.
No directional lower bound, polarization, box estimate or multiplier
bound is asserted here. -/

namespace WignerPaperIFixedEuler
namespace Augmented
open Polynomial Finset
open scoped BigOperators
noncomputable section

def phi (x : ℝ) : ℝ := x - Real.arctan x
def phi1 (x : ℝ) : ℝ := 1 - node 1 x
def phi2 (x : ℝ) : ℝ := 2*x*(node 1 x)^2
def phi3 (x : ℝ) : ℝ := 2*H (node 1 x)

theorem phi_hasDerivAt (x : ℝ) : HasDerivAt phi (phi1 x) x := by
  have ha : HasDerivAt Real.arctan (1+x^2)⁻¹ x := Real.hasDerivAt_arctan' x
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
  have h := hi.fun_sub ha
  have he : (1-(1+x^2)⁻¹) = phi1 x := by simp [phi1,node]
  rw [he] at h
  exact h

theorem phi1_hasDerivAt (x : ℝ) : HasDerivAt phi1 (phi2 x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).fun_sub (node_hasDerivAt 1 x)
  have he : (0:ℝ) - (-(2*x*(1:ℝ)^2)/(1+x^2*(1:ℝ)^2)^2) = phi2 x := by
    norm_num [phi2,node,div_eq_mul_inv,inv_pow]
  rw [he] at h
  exact h

theorem phi2_hasDerivAt (x : ℝ) : HasDerivAt phi2 (phi3 x) x := by
  have ha : HasDerivAt (fun t : ℝ => 2*t) 2 x := hasDerivAt_const_mul 2
  have hu := (node_hasDerivAt (1:ℝ) x).fun_pow 2
  have hm := ha.fun_mul hu
  have hv : 2*(node 1 x)^2 + (2*x)*
    ((2:ℕ)*(node 1 x)^(2-1)* (-(2*x*(1:ℝ)^2)/(1+x^2*(1:ℝ)^2)^2))
    = phi3 x := by
    unfold phi3 H node
    norm_num
    have hn : 1+x^2 ≠ 0 := by positivity
    field_simp [hn]; ring
  rw [hv] at hm
  exact hm

/-- Three successive actual scalar derivatives. -/
structure ScalarJet3 (f f1 f2 f3 : ℝ → ℝ) : Prop where
  h1 : ∀ x, HasDerivAt f (f1 x) x
  h2 : ∀ x, HasDerivAt f1 (f2 x) x
  h3 : ∀ x, HasDerivAt f2 (f3 x) x

theorem ScalarJet3.third_eq {f f1 f2 f3 : ℝ → ℝ}
    (h : ScalarJet3 f f1 f2 f3) :
    deriv (deriv (deriv f)) = f3 := by
  have e1 : deriv f = f1 := funext fun x => (h.h1 x).deriv
  have e2 : deriv f1 = f2 := funext fun x => (h.h2 x).deriv
  have e3 : deriv f2 = f3 := funext fun x => (h.h3 x).deriv
  rw [e1,e2,e3]

theorem ScalarJet3.add {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ}
    (hf : ScalarJet3 f f1 f2 f3) (hg : ScalarJet3 g g1 g2 g3) :
    ScalarJet3 (fun x => f x + g x) (fun x => f1 x + g1 x)
      (fun x => f2 x + g2 x) (fun x => f3 x + g3 x) := by
  exact ⟨fun x => (hf.h1 x).fun_add (hg.h1 x),
    fun x => (hf.h2 x).fun_add (hg.h2 x),
    fun x => (hf.h3 x).fun_add (hg.h3 x)⟩

theorem ScalarJet3.sum {ι : Type*} [Fintype ι] {f f1 f2 f3 : ι → ℝ → ℝ}
    (h : ∀ i, ScalarJet3 (f i) (f1 i) (f2 i) (f3 i)) :
    ScalarJet3 (fun x => ∑ i, f i x) (fun x => ∑ i, f1 i x)
      (fun x => ∑ i, f2 i x) (fun x => ∑ i, f3 i x) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact HasDerivAt.fun_sum fun i _ => (h i).h1 x
  · intro x
    exact HasDerivAt.fun_sum fun i _ => (h i).h2 x
  · intro x
    exact HasDerivAt.fun_sum fun i _ => (h i).h3 x

theorem affine_hasDerivAt (a b x : ℝ) :
    HasDerivAt (fun t => a + b*t) b x := by
  exact (hasDerivAt_const_mul (x:=x) b).const_add a

/-- The ordinary chain rule, including its exact coefficient b³. -/
theorem weightedPhiJet (w a b : ℝ) :
    ScalarJet3 (fun x => w*phi (a+b*x))
      (fun x => (w*b)*phi1 (a+b*x))
      (fun x => (w*b^2)*phi2 (a+b*x))
      (fun x => (w*b^3)*phi3 (a+b*x)) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have h := ((phi_hasDerivAt (a+b*x)).comp x (affine_hasDerivAt a b x)).const_mul w
    have e : w*(phi1 (a+b*x)*b) = (w*b)*phi1 (a+b*x) := by ring
    rw [e] at h
    exact h
  · intro x
    have h := ((phi1_hasDerivAt (a+b*x)).comp x (affine_hasDerivAt a b x)).const_mul (w*b)
    have e : (w*b)*(phi2 (a+b*x)*b) = (w*b^2)*phi2 (a+b*x) := by ring
    rw [e] at h
    exact h
  · intro x
    have h := ((phi2_hasDerivAt (a+b*x)).comp x (affine_hasDerivAt a b x)).const_mul (w*b^2)
    have e : (w*b^2)*(phi3 (a+b*x)*b) = (w*b^3)*phi3 (a+b*x) := by ring
    rw [e] at h
    exact h

def affPoly (a d : ℝ) : P := C a + C d*X

theorem affPoly_derivative (a d : ℝ) :
    (affPoly a d).derivative = C d := by simp [affPoly]

theorem affPoly_eval (a d x : ℝ) :
    (affPoly a d).eval x = a+d*x := by simp [affPoly]

/-- The third formal derivative of a product of three affine polynomials
    is the constant six times the product of their slopes. -/
theorem affineTripleD3 (a b c u v w : ℝ) :
    (affPoly a u * affPoly b v * affPoly c w).derivative.derivative.derivative
      = C (6*u*v*w) := by
  simp [Polynomial.derivative_mul, affPoly_derivative, Polynomial.C_ofNat]; ring

theorem polynomialJet (p : P) :
    ScalarJet3 (fun x => p.eval x) (fun x => p.derivative.eval x)
      (fun x => p.derivative.derivative.eval x)
      (fun x => p.derivative.derivative.derivative.eval x) :=
  ⟨fun x => p.hasDerivAt x, fun x => p.derivative.hasDerivAt x,
    fun x => p.derivative.derivative.hasDerivAt x⟩

#print axioms phi_hasDerivAt
#print axioms phi1_hasDerivAt
#print axioms phi2_hasDerivAt
#print axioms ScalarJet3.third_eq
#print axioms weightedPhiJet
#print axioms affineTripleD3
#print axioms ScalarJet3.add
#print axioms ScalarJet3.sum
#print axioms polynomialJet

end
end Augmented
end WignerPaperIFixedEuler
