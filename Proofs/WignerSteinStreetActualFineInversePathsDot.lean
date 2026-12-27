module
public import WignerSteinStreetActualFullWordAmplitudeDot

@[expose] public section
/-! Genuine fine-axis left logarithmic derivatives of the actual
first inverse Cayley factor. The other parameter is frozen and may
be coarse: a small radial derivative is NOT substituted for a
small separate partial derivative. Fine ratio factors are retained
exactly in the normalized frame. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

def fineInverseXPathDot (e d h x y:ℝ) (t:ℝ) : Aug :=
  gammaInv e d h (t*x) y

def fineInverseYPathDot (e d h x y:ℝ) (t:ℝ) : Aug :=
  gammaInv e d h x (t*y)

def fineInverseXLogDot (e δ η d h x y:ℝ) (pick:Fin 5→GI) (t:ℝ):V5 :=
  (-x)•normalizedPartialXDot (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) (t*x) y

def fineInverseYLogDot (e δ η d h x y:ℝ) (pick:Fin 5→GI) (t:ℝ):V5 :=
  (-y)•normalizedPartialYDot e (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x (t*y)

private theorem gamma_restrict_path (G : ℝ → ℝ → Aug)
    (hg : ContDiff ℝ ∞ (fun z : ℝ × ℝ => G z.1 z.2))
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun t => G (-(f t)) (-(g t))) := by
  have h : ContDiff ℝ 1 (fun z : ℝ × ℝ => G z.1 z.2) := hg.of_le (by norm_num)
  exact h.comp (hf.neg.prodMk hh.neg)

theorem fineInverseXPath_contDiff_dot (e d h x y:ℝ) :
    ContDiff ℝ 1 (fineInverseXPathDot e d h x y) := by
  unfold fineInverseXPathDot gammaInv
  exact gamma_restrict_path (gamma e d h) (gamma_contDiff_dot e d h)
    (fun t => t*x) (fun _ => y) (contDiff_id.mul contDiff_const) contDiff_const

theorem fineInverseYPath_contDiff_dot (e d h x y:ℝ) :
    ContDiff ℝ 1 (fineInverseYPathDot e d h x y) := by
  unfold fineInverseYPathDot gammaInv
  exact gamma_restrict_path (gamma e d h) (gamma_contDiff_dot e d h)
    (fun _ => x) (fun t => t*y) contDiff_const (contDiff_id.mul contDiff_const)

/-- Exact left partial identity of the inverse γ curve, including
the central Euclidean coordinates. -/
theorem fineInverseXPath_actual_deriv_dot (e d h x y t:ℝ) :
    HasDerivAt (fineInverseXPathDot e d h x y)
      (actualLeftTangentDot (fineInverseXPathDot e d h x y t)
        ((-x)•physicalPartialXDot e d h (t*x) y)) t := by
  let X:= -(d*(t*x))
  let Y:= -(h*y)
  have hp:HasDerivAt (fun s:ℝ=> -(d*(s*x))) (-(d*x)) t:=by
    simpa [mul_comm,mul_left_comm,mul_assoc] using!
      (((hasDerivAt_id t).mul_const x).const_mul d).neg
  have hC:=symmetricX_hasDeriv e X Y
  have hL:=actual_left_partialXLog e X Y
  rw [hC.deriv] at hL
  have hR:half e Y*cxPrime e X*half e Y=
      symmetric e X Y*partialXLog e (-X) (-Y):=by
    rw [←hL,←mul_assoc,symmetric_inv,one_mul]
  have hM:=hC.scomp t hp
  rw [hR] at hM
  have hA:HasDerivAt (fun s:ℝ=> (-(d*(s*x)),-(h*y))) (-(d*x),0) t:=
    hp.prodMk (hasDerivAt_const t (-(h*y)))
  convert! hM.prodMk hA using 1
  · funext s
    simp [fineInverseXPathDot,gammaInv,gamma,Function.comp_def,X,Y,mul_neg]
  · apply Prod.ext
    · simp [fineInverseXPathDot,gammaInv,gamma,actualLeftTangent_apply_dot,
        physicalPartialXDot,X,Y,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul]
      ring_nf
    · simp [fineInverseXPathDot,actualLeftTangent_apply_dot,physicalPartialXDot,
        smul_smul,mul_comm]

theorem fineInverseYPath_actual_deriv_dot (e d h x y t:ℝ) :
    HasDerivAt (fineInverseYPathDot e d h x y)
      (actualLeftTangentDot (fineInverseYPathDot e d h x y t)
        ((-y)•physicalPartialYDot e d h x (t*y))) t := by
  let X:= -(d*x)
  let Y:= -(h*(t*y))
  have hp:HasDerivAt (fun s:ℝ=> -(h*(s*y))) (-(h*y)) t:=by
    simpa [mul_comm,mul_left_comm,mul_assoc] using!
      (((hasDerivAt_id t).mul_const y).const_mul h).neg
  have hC:=symmetricY_hasDeriv e X Y
  have hL:=actual_left_partialYLog e X Y
  rw [hC.deriv] at hL
  have hR:halfPrime e Y*cx e X*half e Y+half e Y*cx e X*halfPrime e Y=
      symmetric e X Y*partialYLog e (-X) (-Y):=by
    rw [←hL,←mul_assoc,symmetric_inv,one_mul]
  have hM:=hC.scomp t hp
  rw [hR] at hM
  have hA:HasDerivAt (fun s:ℝ=> (-(d*x),-(h*(s*y)))) (0,-(h*y)) t:=
    (hasDerivAt_const t (-(d*x))).prodMk hp
  convert! hM.prodMk hA using 1
  · funext s
    simp [fineInverseYPathDot,gammaInv,gamma,Function.comp_def,X,Y,mul_neg]
  · apply Prod.ext
    · simp [fineInverseYPathDot,gammaInv,gamma,actualLeftTangent_apply_dot,
        physicalPartialYDot,X,Y,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul]
      ring_nf
    · simp [fineInverseYPathDot,actualLeftTangent_apply_dot,physicalPartialYDot,
        smul_smul,mul_comm]

theorem fineInverseXPath_leftLog_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) (t:ℝ) :
    HasDerivAt (fineInverseXPathDot e d h x y)
      (actualLeftTangentDot (fineInverseXPathDot e d h x y t)
        (reconstruct e δ η pick (fineInverseXLogDot e δ η d h x y pick t))) t := by
  rw [fineInverseXLogDot,map_smul,normalizedPartialX_reconstruct_dot e δ η d h (t*x) y pick hδ hη hn]
  exact fineInverseXPath_actual_deriv_dot e d h x y t

theorem fineInverseYPath_leftLog_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) (t:ℝ) :
    HasDerivAt (fineInverseYPathDot e d h x y)
      (actualLeftTangentDot (fineInverseYPathDot e d h x y t)
        (reconstruct e δ η pick (fineInverseYLogDot e δ η d h x y pick t))) t := by
  rw [fineInverseYLogDot,map_smul,normalizedPartialY_reconstruct_dot e δ η d h x (t*y) pick hδ hη hn]
  exact fineInverseYPath_actual_deriv_dot e d h x y t

theorem normalizedPartialX_norm_uniform_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hm:IsMaxFrame e δ η pick) (hn:(frameMatrix e δ η pick).det≠0)
    (hx:|(d/δ)*x|≤1) (hy:|(h/η)*y|≤1) :
    ‖normalizedPartialXDot (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y‖≤
      |d/δ| * (7*partialBound e) := by
  rw [←normalizedPartialX_coords_dot e δ η d h x y pick hδ hη]
  apply (pi_norm_le_iff_of_nonneg (by unfold partialBound; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hX:δ*(d/δ*x)=d*x:=by field_simp
  have hY:η*(h/η*y)=h*y:=by field_simp
  simpa only [physicalPartialXDot,hX,hY] using
    finePartialX_bound_uniform e δ η d (d/δ*x) (h/η*y) hδ hx hy pick hm hn i

theorem normalizedPartialY_norm_uniform_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hδ1:|δ|≤1) (hη1:|η|≤1)
    (hm:IsMaxFrame e δ η pick) (hn:(frameMatrix e δ η pick).det≠0)
    (hx:|(d/δ)*x|≤1) (hy:|(h/η)*y|≤1) :
    ‖normalizedPartialYDot e (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y‖≤
      |h/η| * (7*partialBound e) := by
  rw [←normalizedPartialY_coords_dot e δ η d h x y pick hδ hη]
  apply (pi_norm_le_iff_of_nonneg (by unfold partialBound; positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hX:δ*(d/δ*x)=d*x:=by field_simp
  have hY:η*(h/η*y)=h*y:=by field_simp
  simpa only [physicalPartialYDot,hX,hY] using
    finePartialY_bound_uniform e δ η h (d/δ*x) (h/η*y) hη hδ1 hη1 hx hy pick hm hn i

theorem fineInverseXLog_norm_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hm:IsMaxFrame e δ η pick) (hn:(frameMatrix e δ η pick).det≠0)
    (hd:|d/δ|≤1) (hh:|h/η|≤1) (hx:|x|≤1) (hy:|y|≤1)
    (t:ℝ) (ht:t∈Set.Icc 0 1) :
    ‖fineInverseXLogDot e δ η d h x y pick t‖≤|d/δ| * (7*partialBound e) := by
  unfold fineInverseXLogDot
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  have htx:|(d/δ)*(t*x)|≤1:=by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mul_le_of_le_one_right ht.1 hx |>.trans ht.2)).trans hd
  have hhy:|(h/η)*y|≤1:=by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hh
  have hN:=normalizedPartialX_norm_uniform_dot e δ η d h (t*x) y pick hδ hη hm hn htx hhy
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hN

theorem fineInverseYLog_norm_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hδ1:|δ|≤1) (hη1:|η|≤1)
    (hm:IsMaxFrame e δ η pick) (hn:(frameMatrix e δ η pick).det≠0)
    (hd:|d/δ|≤1) (hh:|h/η|≤1) (hx:|x|≤1) (hy:|y|≤1)
    (t:ℝ) (ht:t∈Set.Icc 0 1) :
    ‖fineInverseYLogDot e δ η d h x y pick t‖≤|h/η| * (7*partialBound e) := by
  unfold fineInverseYLogDot
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  have htx:|(d/δ)*x|≤1:=by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hd
  have hhy:|(h/η)*(t*y)|≤1:=by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mul_le_of_le_one_right ht.1 hy |>.trans ht.2)).trans hh
  have hN:=normalizedPartialY_norm_uniform_dot e δ η d h x (t*y) pick hδ hη hδ1 hη1 hm hn htx hhy
  exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans hN

#print axioms fineInverseXPath_actual_deriv_dot
#print axioms fineInverseYPath_actual_deriv_dot
#print axioms fineInverseXPath_leftLog_dot
#print axioms fineInverseYPath_leftLog_dot
#print axioms fineInverseXLog_norm_dot
#print axioms fineInverseYLog_norm_dot
end WignerPaperISteinStreet
