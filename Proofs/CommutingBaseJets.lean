module
public import CommutingTiltBaseline
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Flandrin
open Real
noncomputable section
def baseZ (E t:ℝ):ℝ:=exp (-(t/E))
def baseA (E b t:ℝ):ℝ:=1+b*(1-baseZ E t)
def baseSlope (E b t:ℝ):ℝ:=1-b*baseZ E t/baseA E b t
def baseCurvature (E b t:ℝ):ℝ:=(b*baseZ E t/baseA E b t+(b*baseZ E t/baseA E b t)^2)/E
theorem baseZ_hasDerivAt (E t:ℝ):HasDerivAt (baseZ E) (-baseZ E t/E) t:=by
 convert (((hasDerivAt_id t).div_const E).neg.exp) using 1
 · rfl
 · unfold baseZ;dsimp only [Pi.neg_apply,Pi.mul_apply,Pi.div_apply,id_eq];ring
theorem baseA_hasDerivAt (E b t:ℝ):HasDerivAt (baseA E b) (b*baseZ E t/E) t:=by
 convert ((((baseZ_hasDerivAt E t).const_sub 1).const_mul b).const_add 1) using 1
 · rfl
 · ring
theorem baseT_hasDerivAt {E b t:ℝ}(hp:0<E)(hn:baseA E b t≠0):
 HasDerivAt (logBasePotential E b) (baseSlope E b t) t:=by
 convert (hasDerivAt_id t).sub (((baseA_hasDerivAt E b t).log hn).const_mul E) using 1
 · rfl
 · unfold baseSlope;field_simp <;> ring
theorem baseSlope_hasDerivAt {E b t:ℝ}(hp:0<E)(hn:baseA E b t≠0):
 HasDerivAt (baseSlope E b) (baseCurvature E b t) t:=by
 convert (((baseZ_hasDerivAt E t).const_mul b).div (baseA_hasDerivAt E b t) hn).const_sub 1 using 1
 · rfl
 · unfold baseCurvature;field_simp <;> ring
theorem baseA_limits {E b t:ℝ}(hE:0<E)(hb:0≤b)(ht:0≤t):1≤baseA E b t∧baseA E b t≤1+b:=by
 have H:0<baseZ E t:=exp_pos _
 have U:baseZ E t≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hE.le))
 unfold baseA;constructor<;>nlinarith [mul_nonneg hb (sub_nonneg.mpr U),mul_nonneg hb H.le]
theorem baseSlope_limits {E b t:ℝ}(hE:0<E)(hb:0≤b)(ht:0≤t):1-b≤baseSlope E b t∧baseSlope E b t≤1:=by
 have H:=baseA_limits hE hb ht
 have hp:0<baseA E b t:=by linarith [H.1]
 have hz:0<baseZ E t:=exp_pos _
 have hu:baseZ E t≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht hE.le))
 unfold baseSlope
 have h0:0≤b*baseZ E t/baseA E b t:=div_nonneg (mul_nonneg hb hz.le) hp.le
 have h1:b*baseZ E t/baseA E b t≤b:=(div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left (hu.trans H.1) hb)
 exact ⟨by linarith,by linarith⟩
theorem baseCurvature_nonneg {E b t:ℝ}(hE:0<E)(hb:0≤b)(ht:0≤t):0≤baseCurvature E b t:=by
 have H:=baseA_limits hE hb ht
 exact div_nonneg (add_nonneg (div_nonneg (mul_nonneg hb (exp_pos _).le) (by linarith [H.1])) (sq_nonneg _)) hE.le
theorem baseCurvature_bulk {E b t:ℝ}(hE:0<E)(hb:0≤b)(hb1:b≤1)(ht:0≤t)(ht1:t≤E):
 b*exp (-1)/(2*E)≤baseCurvature E b t:=by
 have H:=baseA_limits hE hb ht
 have hA:0<baseA E b t:=by linarith [H.1]
 have hZ:exp (-1)≤baseZ E t:=
  exp_le_exp.mpr (neg_le_neg ((div_le_one hE).mpr ht1))
 have H2:b*exp (-1)/2≤b*baseZ E t/baseA E b t:=by
  apply (le_div_iff₀ hA).mpr
  have h1:=mul_le_mul_of_nonneg_left (show baseA E b t≤2 by linarith [H.2]) (show 0≤b*exp (-1)/2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hZ hb]
 unfold baseCurvature;rw [←div_div];exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (b*baseZ E t/baseA E b t)]) hE.le
#print axioms baseT_hasDerivAt
#print axioms baseSlope_hasDerivAt
#print axioms baseCurvature_bulk
end
end Flandrin