module
public import FixedCountLag

@[expose] public section

/-! Physical midpoint pairing for the flat part of a quadratic pencil.
The Lean inner product is linear in the second argument. -/

noncomputable section
namespace Flandrin.FixedCount.FlatData
open MeasureTheory Filter Topology SchwartzMap Complex Matrix
open scoped SchwartzMap ComplexConjugate

variable {ι : Type*} [Fintype ι] {n : ℕ} (D : FlatData ι n)

/-- The modulation in the momentum variable evaluates the lag at -v. -/
theorem wignerN_momentum (t : ι → ℝ) (f g : 𝓢(Vec n,ℂ)) (q : Vec n) :
    (∫ p : Vec n, exp (↑(D.energy t q - D.shift t ⬝ᵥ p) * I) * wignerN f g q p) =
      exp (↑(D.energy t q) * I) *
        (f (q - (1/2:ℝ) • D.shift t) * conj (g (q + (1/2:ℝ) • D.shift t))) := by
  rw [← wignerN_lag_inversion, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [ofReal_sub,sub_eq_add_neg,add_mul,exp_add,mul_assoc]

/-- The unscaled angular Fourier integral of the physical cross-Wigner
function gives the weak matrix coefficient of the actual flat unitary,
with the negative cubic phase. -/
theorem wignerN_midpoint (t : ι → ℝ) (f g : 𝓢(Vec n,ℂ)) :
    (∫ q : Vec n, ∫ p : Vec n, exp (↑(D.energy t q - D.shift t ⬝ᵥ p) * I) *
      wignerN f g q p) =
      exp (-↑(D.cubic t) * I) * inner ℂ (g.toLp 2) (D.U t (f.toLp 2)) := by
  simp_rw [D.wignerN_momentum]
  rw [← integral_sub_right_eq_self _ ((1/2:ℝ) • D.shift t), L2.inner_def,
    ← integral_const_mul]
  have hf := f.coeFn_toLp (p := 2) (by norm_num) (volume : Measure (Vec n))
  have hg := g.coeFn_toLp (p := 2) (by norm_num) (volume : Measure (Vec n))
  have hm := (measurePreserving_sub_right volume (D.shift t)).quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [hm.ae hf,hg,D.midpoint_U t (f.toLp 2)] with x hx hy hU
  have he : x - (1/2:ℝ) • D.shift t - (1/2:ℝ) • D.shift t = x - D.shift t := by
    rw [sub_sub,← add_smul,add_halves,one_smul]
  rw [he,sub_add_cancel,← hx,← hy,RCLike.inner_apply,← mul_assoc,hU,mul_assoc]

#print axioms wignerN_momentum
#print axioms wignerN_midpoint
end Flandrin.FixedCount.FlatData
