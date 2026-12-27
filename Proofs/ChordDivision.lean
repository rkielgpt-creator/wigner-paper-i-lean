module
public import ChordPowerSums
public import ChordRadial

@[expose] public section

/-!
# Dividing the perturbed projection at real boundary contacts

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team for the bounded planar
team's strip.tex at 5c22cd01, lines 91-115. For two given contacts the
linear interpolation remainder, with the derivative at a repeated point,
gives a way to check the multiplicity without a winding number.
-/
open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

def projError (X : ℂ → ℂ) (w : ℂ) := 2 * w * X w - (w ^ 2 + 1)

lemma projError_eq {X : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) :
    projError X w = 2 * w * (X w - diskX w) := by
  unfold projError diskX
  field_simp

variable {X : ℂ → ℂ} {x u v : ℂ}

private lemma contact_slope (hX : DifferentiableAt ℂ X u)
    (hu : X u = x) (hv : X v = x) (hd : u = v → deriv X u = 0) :
    dslope (projError X) u v = 2 * x - (u + v) := by
  by_cases he : u = v
  · subst v
    rw [dslope_same]
    have h := ((((hasDerivAt_id' u).const_mul (2 : ℂ)).fun_mul hX.hasDerivAt).fun_sub
      (((hasDerivAt_id' u).fun_pow 2).add_const 1))
    unfold projError
    rw [h.deriv,hu,hd rfl]
    norm_num
    ring
  · rw [dslope_of_ne _ (Ne.symm he)]
    simp only [slope, smul_eq_mul, vsub_eq_sub, projError, hu, hv]
    have hn := sub_ne_zero.mpr (Ne.symm he)
    field_simp
    ring

theorem contact_division (hX : DifferentiableAt ℂ X u)
    (hu : X u = x) (hv : X v = x) (hd : u = v → deriv X u = 0)
    (w : ℂ) :
    2 * w * (X w - x) = (w-u)*(w-v)*(1 + dslope (dslope (projError X) u) v w) := by
  have h₁ := sub_smul_dslope (projError X) u w
  have h₂ := sub_smul_dslope (dslope (projError X) u) v w
  rw [smul_eq_mul, contact_slope hX hu hv hd] at h₂
  rw [smul_eq_mul] at h₁
  conv_rhs =>
    rw [mul_add, mul_one, mul_assoc (w-u) (w-v), h₂, mul_sub (w-u) (dslope _ _ _), h₁]
  unfold projError
  rw [hu]
  ring

#print axioms contact_division
end Wigner.Strip.Chord
