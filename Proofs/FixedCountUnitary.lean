module
public import FixedCountAction
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! # The unitary weighted translations on the flat L² space -/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Topology Matrix
open scoped Matrix

abbrev FlatSpace (n : ℕ) := Lp ℂ 2 (volume : Measure (Vec n))

namespace FlatData

variable {ι : Type*} {n : ℕ} [Fintype ι] (D : FlatData ι n)

def phase (t : ι → ℝ) (x : Vec n) : ℂ := Complex.exp (D.action t x * Complex.I)

theorem phase_norm (t : ι → ℝ) (x : Vec n) : ‖D.phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (t s : ι → ℝ) (x : Vec n) :
    D.phase (t+s) x = D.phase t x * D.phase s (x - D.shift t) := by
  rw [phase,action_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem phase_zero (x : Vec n) : D.phase 0 x = 1 := by
  simp [phase,action,energy,form_sum,linear,base]

theorem shift_zero : D.shift 0 = 0 := by simp [shift]

theorem continuous_shift : Continuous D.shift := by unfold shift; fun_prop

theorem continuous_phase : Continuous (fun y : (ι → ℝ) × Vec n => D.phase y.1 y.2) := by
  simp only [phase, action, energy, form_sum, linear, base]
  have hs := D.continuous_shift
  fun_prop

def translate (t : ι → ℝ) (f : FlatSpace n) : FlatSpace n :=
  Lp.compMeasurePreserving _ (measurePreserving_sub_right volume (D.shift t)) f

theorem translate_ae (t : ι → ℝ) (f : FlatSpace n) :
    ∀ᵐ x, D.translate t f x = f (x - D.shift t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume _)

theorem translate_norm (t : ι → ℝ) (f : FlatSpace n) : ‖D.translate t f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume _)

theorem continuous_translate (f : FlatSpace n) : Continuous (fun t => D.translate t f) := by
  let T : C((ι → ℝ) × Vec n, Vec n) := ⟨fun y => y.2 - D.shift y.1,
    continuous_snd.sub (D.continuous_shift.comp continuous_fst)⟩
  have hm (t : ι → ℝ) : MeasurePreserving (T.curry t) volume volume :=
    measurePreserving_sub_right volume (D.shift t)
  exact (continuous_const (y := f)).compMeasurePreservingLp T.curry.continuous hm (by norm_num)

theorem continuous_phase_x (t : ι → ℝ) : Continuous (D.phase t) := by
  have h : Continuous (fun x : Vec n => (t,x)) := by fun_prop
  simpa only [Function.comp_def] using D.continuous_phase.comp h

theorem continuous_phase_t (x : Vec n) : Continuous (fun t => D.phase t x) := by
  have h : Continuous (fun t : ι → ℝ => (t,x)) := by fun_prop
  simpa only [Function.comp_def] using D.continuous_phase.comp h

theorem phase_memLp (t : ι → ℝ) (f : FlatSpace n) :
    MemLp (fun x => D.phase t x * f x) 2 volume := by
  have hφ := D.continuous_phase_x t
  exact (Lp.memLp f).of_le (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by simp [phase_norm])

def multiply (t : ι → ℝ) (f : FlatSpace n) : FlatSpace n :=
  (D.phase_memLp t f).toLp _

theorem multiply_ae (t : ι → ℝ) (f : FlatSpace n) :
    ∀ᵐ x, D.multiply t f x = D.phase t x * f x := (D.phase_memLp t f).coeFn_toLp

theorem multiply_norm (t : ι → ℝ) (f : FlatSpace n) : ‖D.multiply t f‖ = ‖f‖ := by
  rw [multiply, Lp.norm_toLp, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (D.phase_memLp t f).aestronglyMeasurable
    (Lp.aestronglyMeasurable f) (Eventually.of_forall fun _ => by simp [phase_norm]))

theorem multiply_sub (t : ι → ℝ) (f g : FlatSpace n) :
    D.multiply t f - D.multiply t g = D.multiply t (f-g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (D.multiply t f) (D.multiply t g), D.multiply_ae t f,
    D.multiply_ae t g, D.multiply_ae t (f-g), Lp.coeFn_sub f g] with x h h₁ h₂ h₃ h₄
  rw [h,h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,mul_sub]

def weighted (t : ι → ℝ) (f : FlatSpace n) : FlatSpace n :=
  D.multiply t (D.translate t f)

theorem weighted_ae (t : ι → ℝ) (f : FlatSpace n) :
    ∀ᵐ x, D.weighted t f x = D.phase t x * f (x - D.shift t) := by
  filter_upwards [D.multiply_ae t (D.translate t f),D.translate_ae t f] with x h h'
  rw [weighted,h,h']

theorem weighted_zero (f : FlatSpace n) : D.weighted 0 f = f := by
  apply Lp.ext
  filter_upwards [D.weighted_ae 0 f] with x h
  rw [h,D.phase_zero,D.shift_zero,sub_zero,one_mul]

theorem weighted_add (t s : ι → ℝ) (f : FlatSpace n) :
    D.weighted (t+s) f = D.weighted t (D.weighted s f) := by
  have hm := (measurePreserving_sub_right volume (D.shift t)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [D.weighted_ae (t+s) f,D.weighted_ae t (D.weighted s f),
    hm.ae (D.weighted_ae s f)] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,phase_add,shift_add,sub_add_eq_sub_sub,mul_assoc]

/-- The acting isometries are onto, with inverse at the negative parameter. -/
def U (t : ι → ℝ) : FlatSpace n ≃ₗᵢ[ℂ] FlatSpace n where
  toFun := D.weighted t
  invFun := D.weighted (-t)
  left_inv f := by rw [← D.weighted_add, neg_add_cancel, D.weighted_zero]
  right_inv f := by rw [← D.weighted_add, add_neg_cancel, D.weighted_zero]
  norm_map' f := (D.multiply_norm t _).trans (D.translate_norm t f)
  map_add' f g := by
    have hm := (measurePreserving_sub_right volume (D.shift t)).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [D.weighted_ae t (f+g),D.weighted_ae t f,D.weighted_ae t g,
      hm.ae (Lp.coeFn_add f g),Lp.coeFn_add (D.weighted t f) (D.weighted t g)]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃,mul_add]
  map_smul' a f := by
    have hm := (measurePreserving_sub_right volume (D.shift t)).quasiMeasurePreserving
    apply Lp.ext
    filter_upwards [D.weighted_ae t (a • f),D.weighted_ae t f,
      hm.ae (Lp.coeFn_smul a f),Lp.coeFn_smul a (D.weighted t f)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂,smul_eq_mul,smul_eq_mul]
    ring

theorem U_add (t s : ι → ℝ) (f : FlatSpace n) : D.U (t+s) f = D.U t (D.U s f) :=
  D.weighted_add t s f

theorem U_zero (f : FlatSpace n) : D.U 0 f = f := D.weighted_zero f

/-- Exact midpoint exponential equals the scalar cubic times the unitary. -/
theorem midpoint_U (t : ι → ℝ) (f : FlatSpace n) :
    ∀ᵐ x, Complex.exp (D.energy t (x - (1/2:ℝ) • D.shift t) * Complex.I) * f (x-D.shift t) =
      Complex.exp (-↑(D.cubic t) * Complex.I) * (D.U t f) x := by
  filter_upwards [D.weighted_ae t f] with x h
  change _ = _ * (D.weighted t f) x
  rw [h,D.action_midpoint,Complex.ofReal_sub,sub_eq_add_neg (↑(D.action t x) : ℂ),
    add_mul,Complex.exp_add,phase]
  ring

#print axioms U
#print axioms U_add
#print axioms midpoint_U
end FlatData
end Flandrin.FixedCount
