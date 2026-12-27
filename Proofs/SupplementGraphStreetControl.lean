module
public import SupplementGraphStreetAnalytic

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator Real

variable {d : ℕ}

open WignerPaperISteinStreet

/-- A sufficient form of the radial control condition (II.A) in §8 of
Stein--Street. The linear terms are pure coefficients. Each mixed term
contains a bracket at its own bidegree, times an analytic coefficient,
so all its Taylor monomials have componentwise larger or equal degrees. -/
structure RadialControl (F : ℝ → ℝ → M) : Prop where
  identity : F 0 0 = 1
  det : ∀ x y, (F x y).det = 1
  analytic : ∀ p, AnalyticAt ℝ (Function.uncurry F) p
  radial : ∃ X Y U V : Aug, ∃ a b : ℝ → ℝ, ∃ h j k : ℝ × ℝ → ℝ,
    (∀ t, AnalyticAt ℝ a t ∧ AnalyticAt ℝ b t) ∧
    (∀ p, AnalyticAt ℝ h p ∧ AnalyticAt ℝ j p ∧ AnalyticAt ℝ k p) ∧
    ∀ x y : ℝ,
      ((F x y)⁻¹ * deriv (fun t : ℝ => F (t*x) (t*y)) 1,(x,y)) =
        x • X + y • Y + (x^3*a x) • U + (y^3*b y) • V +
        (x*y*h (x,y)) • augBracket X Y +
        (x*y^2*j (x,y)) • augBracket Y (augBracket X Y) +
        (x^2*y*k (x,y)) • augBracket X (augBracket X Y)

theorem augBracket_smul (r : ℝ) (X Y : Aug) :
    augBracket X (r • Y) = r • augBracket X Y := by
  simp [augBracket,bracket,smul_sub]

theorem symmetric_control (e : ℝ) : RadialControl (symmetric e) := by
  refine ⟨?_,mode_det e,symmetric_analytic e,?_⟩
  · simp [symmetric,half,h1,h0,den,cx,u,v]
  refine ⟨X1 e,Y1 e,X3 e,Y3 e,fun x => (den x)⁻¹,fun y => (den y)⁻¹,
    fun p => -(mixed11 e (-p.1) (-p.2))/4,
    fun p => mixed12 e (-p.1) (-p.2)/32,
    fun p => -(mixed21 (-p.1) (-p.2))/32,?_,?_,?_⟩
  · intro t
    have hd : AnalyticAt ℝ den t := analyticAt_const.add (analyticAt_id.pow 2)
    exact ⟨hd.inv (den_pos _).ne',hd.inv (den_pos _).ne'⟩
  · intro p
    obtain ⟨h₁,h₂,h₃⟩ := mixed_analytic e p
    exact ⟨h₁.neg.div analyticAt_const (by norm_num),h₂.div analyticAt_const (by norm_num),
      h₃.neg.div analyticAt_const (by norm_num)⟩
  · intro x y
    have hi : (symmetric e x y)⁻¹ = symmetric e (-x) (-y) := by
      have hu : IsUnit (symmetric e x y).det := by rw [mode_det];exact isUnit_one
      rw [← Matrix.one_mul (symmetric e (-x) (-y)),←Matrix.nonsing_inv_mul _ hu,
        Matrix.mul_assoc,symmetric_inv,Matrix.mul_one]
    rw [hi,right_translation_augmented_control,C12,C21,C11,augBracket_smul,augBracket_smul]
    simp only [smul_smul,div_eq_mul_inv]
    module

#print axioms symmetric_control
end Flandrin.Graph
