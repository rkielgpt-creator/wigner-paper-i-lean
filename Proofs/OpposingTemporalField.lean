module
public import OpposingTemporalReciprocal

@[expose] public section

/-!
A globally regular integrating factor for a two-dimensional oscillatory
integral. Its denominator avoids dividing by the gradient at a stationary
point. The cost of an arbitrary fixed number of integrations by parts
depends only on the symbol bounds for the two components of the gradient.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set

structure Field (E : Scalar) where
  a : Scalar
  b : Scalar
  c : Scalar
  rule : ∀ z, E z = a z * E z + b z * dir true E z + c z * dir false E z

def Field.bounded {E : Scalar} (X : Field E) (S : Set Plane) (W : Plane → ℝ) (B : ℝ) (n : ℕ) :=
  Sym S W (-1) B n X.a ∧ Sym S W (-1) B n X.b ∧ Sym S W (-1) B n X.c

def weight (u v : Plane → ℝ) (z : Plane) := 1 + |u z| + |v z|
def component (u : Plane → ℝ) : Scalar := fun z => u z
def denominator (u v : Plane → ℝ) : Scalar :=
  (fun _ => 1) + component u * component u + component v * component v
def coeff (u : Plane → ℝ) : Scalar := (fun _ => -Complex.I) * component u

variable {S : Set Plane} {C : ℝ} {n : ℕ} {u v : Plane → ℝ} {E : Scalar}

theorem weight.one_le (u v : Plane → ℝ) (z : Plane) : 1 ≤ weight u v z := by
  unfold weight
  linarith [abs_nonneg (u z),abs_nonneg (v z)]

theorem denominator.value (u v : Plane → ℝ) (z : Plane) :
    denominator u v z = ((1 + u z ^ 2 + v z ^ 2 : ℝ) : ℂ) := by
  simp [denominator,component,sq]

theorem denominator.nz (u v : Plane → ℝ) (z : Plane) : denominator u v z ≠ 0 := by
  rw [value]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem denominator.lower (u v : Plane → ℝ) (z : Plane) :
    ‖(denominator u v z)⁻¹‖ ≤ 3 * weight u v z ^ (-2:ℤ) := by
  have h : 0 < 1 + u z ^ 2 + v z ^ 2 := by positivity
  have hw : 0 < weight u v z := lt_of_lt_of_le zero_lt_one (weight.one_le u v z)
  rw [value,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,zpow_neg,zpow_ofNat,
    ← div_eq_mul_inv, inv_eq_one_div,div_le_div_iff₀ h (by positivity)]
  unfold weight
  nlinarith [sq_nonneg (1-|u z|),sq_nonneg (1-|v z|),sq_nonneg (|u z|-|v z|),
    sq_abs (u z),sq_abs (v z)]

def denCost (C : ℝ) (n : ℕ) : ℝ := 1 + 2^n*C*C + 2^n*C*C
def fieldCost (C : ℝ) (n : ℕ) : ℝ :=
  invCost (denCost C n) 3 n + 2^n*(2^n*1*C)*invCost (denCost C n) 3 n

theorem fieldCost.nonneg (hC : 0 ≤ C) (n : ℕ) : 0 ≤ fieldCost C n := by
  have hD : 0 ≤ denCost C n := by unfold denCost; positivity
  have hI := invCost.nonneg hD (show (0:ℝ) ≤ 3 by norm_num) n
  unfold fieldCost
  positivity

def oscillatoryField (E : Scalar) (u v : Plane → ℝ)
    (h₁ : ∀ z, dir true E z = Complex.I * u z * E z)
    (h₂ : ∀ z, dir false E z = Complex.I * v z * E z) : Field E where
  a := (denominator u v)⁻¹
  b := coeff u * (denominator u v)⁻¹
  c := coeff v * (denominator u v)⁻¹
  rule := by
    intro z
    rw [h₁,h₂]
    simp only [Pi.mul_apply, Pi.inv_apply, coeff, component]
    have hn := denominator.nz u v z
    field_simp
    simp only [denominator,component,Pi.add_apply,Pi.mul_apply]
    linear_combination (u z ^ 2 + v z ^ 2 : ℂ) * E z * Complex.I_sq

theorem oscillatoryField.bounded (hC : 0 ≤ C)
    (hu : Sym S (weight u v) 1 C n (component u))
    (hv : Sym S (weight u v) 1 C n (component v))
    (h₁ : ∀ z, dir true E z = Complex.I * u z * E z)
    (h₂ : ∀ z, dir false E z = Complex.I * v z * E z) :
    (oscillatoryField E u v h₁ h₂).bounded S (weight u v) (fieldCost C n) n := by
  have hw : ∀ z ∈ S, 1 ≤ weight u v z := fun z _ => weight.one_le _ _ z
  have hD : 0 ≤ denCost C n := by unfold denCost; positivity
  have hI := invCost.nonneg hD (show (0:ℝ) ≤ 3 by norm_num) n
  have hd : Sym S (weight u v) 2 (denCost C n) n (denominator u v) := by
    have hc := (sym_const S (weight u v) n 1 (C:=1) (by simp)).mono
      hw (e:=2) (by norm_num) zero_le_one le_rfl
    exact (hc.add (hu.mul hu hw hC hC)).add (hv.mul hv hw hC hC)
  have hi := hd.inv hw hD (show (0:ℝ) ≤ 3 by norm_num) (denominator.nz u v)
    (fun z _ => denominator.lower _ _ z)
  have hcomp (g : Plane → ℝ) (hg : Sym S (weight u v) 1 C n (component g)) :
      Sym S (weight u v) (-1) (fieldCost C n) n (coeff g * (denominator u v)⁻¹) := by
    have hc := sym_const S (weight u v) n (-Complex.I) (C:=1) (by simp)
    have hc' := (hc.mul hg hw zero_le_one hC).mul hi hw (by positivity) hI
    exact hc'.mono hw (by norm_num) (by positivity) (le_add_of_nonneg_left hI)
  exact ⟨hi.mono hw (by norm_num) hI (le_add_of_nonneg_right (by positivity)),hcomp _ hu,hcomp _ hv⟩

end Flandrin.OpposingTemporal.Stationary
