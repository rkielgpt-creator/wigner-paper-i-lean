module
public import WignerSupplementAbsoluteBivariateTaylorDot
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! Genuine mixed derivatives of an arbitrary absolutely
derivative-summable coefficient array. Use the pinned uniform
limit theorem on the two real open intervals and actual finite
sum derivatives, rather than treating a formal differentiated
Taylor series as an actual derivative. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open Filter Finset Set
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def paperPowerMonomialDerivativeDot (n p : ℕ) (x : ℝ) : ℝ :=
  (n.descFactorial p:ℝ)*x^(n-p)

theorem paperPowerMonomial_hasDerivAt_dot (n p : ℕ) (x : ℝ) :
    HasDerivAt (paperPowerMonomialDerivativeDot n p)
      (paperPowerMonomialDerivativeDot n (p+1) x) x := by
  unfold paperPowerMonomialDerivativeDot
  convert ((hasDerivAt_pow (n-p) x).const_mul (n.descFactorial p:ℝ)) using 1
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
  ring

def paperMixedPowerTermDot (a : ℕ×ℕ → E) (p q : ℕ) (k : ℕ×ℕ) (x y : ℝ) : E :=
  (paperPowerMonomialDerivativeDot k.1 p x *
    paperPowerMonomialDerivativeDot k.2 q y) • a k

def paperMixedPowerSeriesDot (a : ℕ×ℕ → E) (p q : ℕ) (x y : ℝ) : E :=
  ∑' k : ℕ×ℕ, paperMixedPowerTermDot a p q k x y

@[simp] theorem paperMixedPowerTerm_zeroOrders_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : ℕ×ℕ → E) (k : ℕ×ℕ) (x y : ℝ) :
    paperMixedPowerTermDot a 0 0 k x y = (x^k.1*y^k.2) • a k := by
  simp [paperMixedPowerTermDot,paperPowerMonomialDerivativeDot]

theorem paperMixedPowerTerm_hasDerivAt_x_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : ℕ×ℕ → E)
    (p q : ℕ) (k : ℕ×ℕ) (x y : ℝ) :
    HasDerivAt (fun t => paperMixedPowerTermDot a p q k t y)
      (paperMixedPowerTermDot a (p+1) q k x y) x :=
  ((paperPowerMonomial_hasDerivAt_dot k.1 p x).mul_const
    (paperPowerMonomialDerivativeDot k.2 q y)).smul_const (a k)

theorem paperMixedPowerTerm_hasDerivAt_y_dot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a : ℕ×ℕ → E)
    (p q : ℕ) (k : ℕ×ℕ) (x y : ℝ) :
    HasDerivAt (fun t => paperMixedPowerTermDot a p q k x t)
      (paperMixedPowerTermDot a p (q+1) k x y) y :=
  ((paperPowerMonomial_hasDerivAt_dot k.2 q y).const_mul
    (paperPowerMonomialDerivativeDot k.1 p x)).smul_const (a k)

/-- For each mixed derivative order its own summable majorant on
one common open square. No differentiability conclusion is included
in this predicate. -/
def paperMixedPowerSeriesMajorDot (a : ℕ×ℕ → E) (T : ℝ) : Prop :=
  ∀ p q : ℕ, ∃ u : ℕ×ℕ → ℝ, Summable u ∧
    ∀ k : ℕ×ℕ, ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
      ‖paperMixedPowerTermDot a p q k x y‖ ≤ u k

theorem paperMixedPowerSeries_hasDerivAt_x_dot (a : ℕ×ℕ → E) (T : ℝ)
    (hMajor : paperMixedPowerSeriesMajorDot a T)
    (p q : ℕ) (x y : ℝ) (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    HasDerivAt (fun t => paperMixedPowerSeriesDot a p q t y)
      (paperMixedPowerSeriesDot a (p+1) q x y) x := by
  obtain ⟨u,hu,hU⟩ := hMajor p q
  obtain ⟨v,hv,hV⟩ := hMajor (p+1) q
  have hU' := tendstoUniformlyOn_tsum hu (s:=Ioo (-T) T)
    (fun k t ht => hU k t y ht hy)
  have hV' := tendstoUniformlyOn_tsum hv (s:=Ioo (-T) T)
    (fun k t ht => hV k t y ht hy)
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hV'
    (Eventually.of_forall (fun S t _ => HasDerivAt.fun_sum (fun k _ =>
      paperMixedPowerTerm_hasDerivAt_x_dot a p q k t y))) (fun t ht => hU'.tendsto_at ht) hx

theorem paperMixedPowerSeries_hasDerivAt_y_dot (a : ℕ×ℕ → E) (T : ℝ)
    (hMajor : paperMixedPowerSeriesMajorDot a T)
    (p q : ℕ) (x y : ℝ) (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    HasDerivAt (fun t => paperMixedPowerSeriesDot a p q x t)
      (paperMixedPowerSeriesDot a p (q+1) x y) y := by
  obtain ⟨u,hu,hU⟩ := hMajor p q
  obtain ⟨v,hv,hV⟩ := hMajor p (q+1)
  have hU' := tendstoUniformlyOn_tsum hu (s:=Ioo (-T) T)
    (fun k t ht => hU k x t hx ht)
  have hV' := tendstoUniformlyOn_tsum hv (s:=Ioo (-T) T)
    (fun k t ht => hV k x t hx ht)
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hV'
    (Eventually.of_forall (fun S t _ => HasDerivAt.fun_sum (fun k _ =>
      paperMixedPowerTerm_hasDerivAt_y_dot a p q k x t))) (fun t ht => hU'.tendsto_at ht) hy

theorem paperMixedPowerSeries_iteratedDeriv_x_dot (a : ℕ×ℕ → E) (T : ℝ)
    (hMajor : paperMixedPowerSeriesMajorDot a T)
    (p q : ℕ) (x y : ℝ) (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    iteratedDeriv p (fun t => paperMixedPowerSeriesDot a 0 q t y) x =
      paperMixedPowerSeriesDot a p q x y := by
  induction p generalizing x with
  | zero => simp only [iteratedDeriv_zero]
  | succ p ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv p (fun t => paperMixedPowerSeriesDot a 0 q t y) =ᶠ[𝓝 x]
        (fun t => paperMixedPowerSeriesDot a p q t y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact ih t ht
    rw [h.deriv_eq]
    exact (paperMixedPowerSeries_hasDerivAt_x_dot a T hMajor p q x y hx hy).deriv

theorem paperMixedPowerSeries_iteratedDeriv_y_dot (a : ℕ×ℕ → E) (T : ℝ)
    (hMajor : paperMixedPowerSeriesMajorDot a T)
    (p q : ℕ) (x y : ℝ) (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    iteratedDeriv q (fun t => paperMixedPowerSeriesDot a p 0 x t) y =
      paperMixedPowerSeriesDot a p q x y := by
  induction q generalizing y with
  | zero => simp only [iteratedDeriv_zero]
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv q (fun t => paperMixedPowerSeriesDot a p 0 x t) =ᶠ[𝓝 y]
        (fun t => paperMixedPowerSeriesDot a p q x t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact ih t ht
    rw [h.deriv_eq]
    exact (paperMixedPowerSeries_hasDerivAt_y_dot a T hMajor p q x y hx hy).deriv

/-- Identification with true iterated x then y derivatives of any
actual function which equals the undifferentiated series on the
open square. Each derivative identification is a genuine local
germ transport; no mixed-derivative commutation is needed. -/
theorem paperMixedPowerSeries_actualMixedDerivative_dot (f : ℝ → ℝ → E)
    (a : ℕ×ℕ → E) (T : ℝ) (hMajor : paperMixedPowerSeriesMajorDot a T)
    (hf : ∀ x y : ℝ, x ∈ Ioo (-T) T → y ∈ Ioo (-T) T →
      f x y = paperMixedPowerSeriesDot a 0 0 x y)
    (p q : ℕ) (x y : ℝ) (hx : x ∈ Ioo (-T) T) (hy : y ∈ Ioo (-T) T) :
    iteratedDeriv q (fun t => iteratedDeriv p (fun z => f z t) x) y =
      paperMixedPowerSeriesDot a p q x y := by
  have h : (fun t => iteratedDeriv p (fun z => f z t) x) =ᶠ[𝓝 y]
      (fun t => paperMixedPowerSeriesDot a p 0 x t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    have he : (fun z => f z t) =ᶠ[𝓝 x] (fun z => paperMixedPowerSeriesDot a 0 0 z t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact hf z t hz ht
    rw [he.iteratedDeriv_eq p]
    exact paperMixedPowerSeries_iteratedDeriv_x_dot a T hMajor p 0 x t hx ht
  rw [h.iteratedDeriv_eq q]
  exact paperMixedPowerSeries_iteratedDeriv_y_dot a T hMajor p q x y hx hy

#print axioms paperPowerMonomial_hasDerivAt_dot
#print axioms paperMixedPowerTerm_zeroOrders_dot
#print axioms paperMixedPowerTerm_hasDerivAt_x_dot
#print axioms paperMixedPowerTerm_hasDerivAt_y_dot
#print axioms paperMixedPowerSeries_hasDerivAt_x_dot
#print axioms paperMixedPowerSeries_hasDerivAt_y_dot
#print axioms paperMixedPowerSeries_iteratedDeriv_x_dot
#print axioms paperMixedPowerSeries_iteratedDeriv_y_dot
#print axioms paperMixedPowerSeries_actualMixedDerivative_dot
end Wigner.SupplementPV.AnalyticWordControlDot
