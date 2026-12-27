module
public import SqueezeChirp
public import SqueezeWigner

@[expose] public section
namespace Flandrin
open MeasureTheory Complex
noncomputable section
def squeezeAmp (k l a c:ℝ) := k*l/(2*Real.pi)*Real.sqrt (8*Real.pi/(a+c))
def positiveFreq (A B C:ℝ) := Real.pi/Real.sqrt (A*B+C^2/4)
def dampChirp (s b v q p:ℝ) : ℂ := Complex.exp (-(s:ℂ)*(q^2+(b:ℂ)*p^2)-I*v*q*p)
theorem damp_squeeze_point (s b v k l a c q p:ℝ) (ha:0<a) (hc:0<c) :
  dampChirp s b v q p*wigner1 (squeezeG k a) (squeezeG l c) q p =
  (squeezeAmp k l a c:ℂ)*sqChirp (s+2*a*c/(a+c)) (s*b+2/(a+c)) (2*(a-c)/(a+c)-v) q p := by
  rw [squeeze_wigner _ _ _ _ _ _ ha hc,mul_left_comm]
  congr 1
  unfold dampChirp sqChirp squeezePhase;rw [←Complex.exp_add];congr 1;push_cast
  have hn:(a:ℂ)+c≠0 := by exact_mod_cast (show a+c≠0 by positivity)
  field_simp [hn];ring
theorem damp_squeeze_integral (s b v k l a c:ℝ) (hs:0<s) (hb:0<b) (ha:0<a) (hc:0<c) :
  (∫q:ℝ,∫p:ℝ,dampChirp s b v q p*wigner1 (squeezeG k a) (squeezeG l c) q p)=
  ((squeezeAmp k l a c*positiveFreq (s+2*a*c/(a+c)) (s*b+2/(a+c)) (2*(a-c)/(a+c)-v):ℝ):ℂ) := by
  simp_rw [damp_squeeze_point s b v k l a c _ _ ha hc,integral_const_mul]
  rw [integral_sqChirp _ _ _ (by positivity) (by positivity)]
  simp [positiveFreq]
theorem damp_squeeze_positive (s b v k l a c:ℝ) (hs:0<s) (hb:0<b) (hk:0<k) (hl:0<l) (ha:0<a) (hc:0<c) :
  0 < (∫q:ℝ,∫p:ℝ,dampChirp s b v q p*wigner1 (squeezeG k a) (squeezeG l c) q p).re := by
  rw [damp_squeeze_integral _ _ _ _ _ _ _ hs hb ha hc,Complex.ofReal_re]
  unfold squeezeAmp positiveFreq;positivity
#print axioms damp_squeeze_positive
end
end Flandrin