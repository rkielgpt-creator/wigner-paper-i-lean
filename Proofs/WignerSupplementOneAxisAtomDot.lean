module
public import WignerSupplementOneAxisAmplitudeDot

@[expose] public section

/-! # The author's literal cancelling StreetBump weights

The one-dimensional zoom is precisely a ψ(a t); the original
scale factor and real time are retained. On the four independent
word parameters the weight is the alternating product of this
bump and its conjugate. Uniform value and first derivative costs
are polynomial in the two actual StreetBump jet controls, and
support lies in the fixed unit word ball. -/
noncomputable section
namespace Wigner.SupplementLine
open Flandrin.Graph Flandrin.Graph.MatrixStreet Wigner.SupplementPV
  MeasureTheory Set Filter Complex
open scoped ContDiff ENNReal Topology InnerProductSpace ComplexConjugate

def lineNormalizedBump (a:ℝ) (ψ:ℝ→ℂ) (t:ℝ) : ℂ :=
  (a:ℂ)*ψ (a*t)

def lineBumpJetBound (a:ℝ) (J:ℕ→ℝ) : ℝ :=
  max 1 (max (a*|J 0|) (a^2*|J 1|))

theorem lineBumpJetBound_pos_dot (a:ℝ) (J:ℕ→ℝ) : 1≤lineBumpJetBound a J :=
  le_max_left _ _

theorem lineNormalizedBump_smooth_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (h:StreetBump a J ψ) : ContDiff ℝ ∞ (lineNormalizedBump a ψ) :=
  contDiff_const.mul (h.smooth.comp (by fun_prop))

theorem lineNormalizedBump_support_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (ha:0<a) (h:StreetBump a J ψ) {t:ℝ} (ht:1/2≤|t|) :
    lineNormalizedBump a ψ t=0 := by
  unfold lineNormalizedBump
  rw [h.support _ (by rw [abs_mul,abs_of_pos ha];nlinarith only [mul_le_mul_of_nonneg_left ht ha.le]),
    mul_zero]

theorem lineNormalizedBump_cancel_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (h:StreetBump a J ψ) : (∫ t,lineNormalizedBump a ψ t)=0 := by
  change (∫ t,(a:ℝ) • ψ (a • t))=0
  rw [integral_smul,Measure.integral_comp_smul,h.cancel,smul_zero,smul_zero]

theorem lineNormalizedBump_value_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (ha:0<a) (h:StreetBump a J ψ) (t:ℝ) :
    ‖lineNormalizedBump a ψ t‖≤lineBumpJetBound a J := by
  unfold lineNormalizedBump
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hJ : ‖ψ (a*t)‖≤|J 0| := (by simpa using h.jets 0 (a*t) : ‖ψ (a*t)‖≤J 0).trans
    (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left hJ ha.le).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem lineNormalizedBump_deriv_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (ha:0<a) (h:StreetBump a J ψ) (t:ℝ) :
    ‖deriv (lineNormalizedBump a ψ) t‖≤lineBumpJetBound a J := by
  have hD:HasDerivAt (lineNormalizedBump a ψ) ((a:ℂ)*(a • deriv ψ (a*t))) t := by
    have hL:HasDerivAt (fun x:ℝ=>a*x) a t:=by simpa using (hasDerivAt_id t).const_mul a
    exact (((h.smooth.differentiable (by simp) (a*t)).hasDerivAt).scomp t hL).const_mul (a:ℂ)
  rw [hD.deriv,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,←mul_assoc]
  have hJ:‖deriv ψ (a*t)‖≤|J 1|:=
    (by simpa using h.jets 1 (a*t) : ‖deriv ψ (a*t)‖≤J 1).trans (le_abs_self _)
  rw [←pow_two]
  exact (mul_le_mul_of_nonneg_left hJ (by positivity)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem lineNormalizedBump_hasCompactSupport_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (ha:0<a) (h:StreetBump a J ψ) : HasCompactSupport (lineNormalizedBump a ψ) := by
  apply (isCompact_Icc (a:=(-(1/2):ℝ)) (b:=1/2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  apply abs_le.mp
  exact le_of_not_gt (fun hh=>ht (lineNormalizedBump_support_dot ha h hh.le))

theorem lineNormalizedBump_integral_norm_dot {a:ℝ} {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (ha:0<a) (h:StreetBump a J ψ) :
    (∫ t,‖lineNormalizedBump a ψ t‖)≤lineBumpJetBound a J := by
  let Q:=lineBumpJetBound a J
  have hQ:0≤Q:=(by norm_num : (0:ℝ)≤1).trans (lineBumpJetBound_pos_dot a J)
  let K:=Icc (-(1/2):ℝ) (1/2)
  have hK:IsCompact K:=isCompact_Icc
  have hI : Integrable (fun t => ‖lineNormalizedBump a ψ t‖) volume := ((lineNormalizedBump_smooth_dot h).continuous.norm).integrable_of_hasCompactSupport
    (lineNormalizedBump_hasCompactSupport_dot ha h).norm
  have hJ:Integrable (K.indicator (fun _:ℝ=>Q)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc
    _≤∫ t,K.indicator (fun _=>Q) t := by
      apply integral_mono hI hJ
      intro t
      by_cases ht:t∈K
      · rw [Set.indicator_of_mem ht]
        exact lineNormalizedBump_value_dot ha h t
      · dsimp only
        rw [Set.indicator_of_notMem ht,lineNormalizedBump_support_dot ha h
          (le_of_lt (lt_of_not_ge (fun hh=>ht (abs_le.mp hh)))),norm_zero]
    _=Q:=by
      rw [integral_indicator hK.measurableSet,integral_const]
      norm_num [K,Measure.real,Real.volume_Icc,smul_eq_mul]

def lineSignedBump (β:ℝ→ℂ) (inv:Bool) (t:ℝ) :=
  if inv then conj (β t) else β t

theorem lineSignedBump_norm_dot (β:ℝ→ℂ) (inv:Bool) (t:ℝ) :
    ‖lineSignedBump β inv t‖=‖β t‖ := by cases inv <;> simp [lineSignedBump]

theorem lineSignedBump_zero_dot (β:ℝ→ℂ) (inv:Bool) {t:ℝ} (h:β t=0) :
    lineSignedBump β inv t=0 := by cases inv <;> simp [lineSignedBump,h]

theorem lineSignedBump_smooth_dot (β:ℝ→ℂ) (h:ContDiff ℝ ∞ β) (inv:Bool) :
    ContDiff ℝ ∞ (lineSignedBump β inv) := by
  cases inv
  · exact h
  · exact Complex.conjCLE.contDiff.comp h

theorem lineSignedBump_deriv_norm_dot (β:ℝ→ℂ) (h:ContDiff ℝ ∞ β) (inv:Bool) (t:ℝ) :
    ‖deriv (lineSignedBump β inv) t‖=‖deriv β t‖ := by
  cases inv
  · rfl
  · have hD:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (h.differentiable (by simp) t).hasDerivAt
    rw [show deriv (lineSignedBump β true) t=conj (deriv β t) from hD.deriv]
    exact norm_conj _

theorem lineSignedBump_cancel_dot {β:ℝ→ℂ} (h:Integrable β volume) (hc:∫ t,β t=0)
    (inv:Bool) : (∫ t,lineSignedBump β inv t)=0 := by
  cases inv
  · exact hc
  · change (∫ t,conj (β t))=0
    rw [integral_conj,hc]
    simp

def lineWordAmplitude (β:ℝ→ℂ) (flip:Bool) (p:LineRawPoint) : ℂ :=
  lineSignedBump β flip (p 0)*lineSignedBump β (!flip) (p 1)*
    lineSignedBump β flip (p 2)*lineSignedBump β (!flip) (p 3)

theorem lineWordAmplitude_smooth_dot (β:ℝ→ℂ) (hβ:ContDiff ℝ ∞ β) (flip:Bool) :
    ContDiff ℝ ∞ (lineWordAmplitude β flip) := by
  unfold lineWordAmplitude
  have h₀:=lineSignedBump_smooth_dot β hβ flip
  have h₁:=lineSignedBump_smooth_dot β hβ (!flip)
  exact (((h₀.comp (by fun_prop)).mul (h₁.comp (by fun_prop))).mul
    (h₀.comp (by fun_prop))).mul (h₁.comp (by fun_prop))

theorem lineWordAmplitude_support_dot {β:ℝ→ℂ}
    (hβ:∀ t,1/2≤|t|→β t=0) (flip:Bool) {p:LineRawPoint} (hp:1<‖p‖) :
    lineWordAmplitude β flip p=0 := by
  have hi:∃ i:Fin 4,1<‖p i‖ := by
    by_contra! h
    exact not_lt_of_ge ((pi_norm_le_iff_of_nonneg zero_le_one).2 h) hp
  obtain ⟨i,hi⟩:=hi
  have hz:β (p i)=0:=hβ _ (by rw [←Real.norm_eq_abs];linarith)
  fin_cases i <;> simp [lineWordAmplitude,lineSignedBump,hz] at *

theorem lineWordAmplitude_value_dot {β:ℝ→ℂ} {Q:ℝ}
    (hQ:0≤Q) (hβ:∀ t,‖β t‖≤Q) (flip:Bool) (p:LineRawPoint) :
    ‖lineWordAmplitude β flip p‖≤Q^4 := by
  simp only [lineWordAmplitude,norm_mul,lineSignedBump_norm_dot]
  calc
    _≤Q*Q*Q*Q:=by gcongr <;> exact hβ _
    _=_:=by ring

theorem lineWordAmplitude_direction_dot {β:ℝ→ℂ} {Q:ℝ}
    (hQ:1≤Q) (hβ:ContDiff ℝ ∞ β) (hb:∀ t,‖β t‖≤Q)
    (hd:∀ t,‖deriv β t‖≤Q) (flip:Bool) (p:LineRawPoint) (j:Fin 4) :
    ‖fderiv ℝ (lineWordAmplitude β flip) p (Pi.single j 1)‖≤4*Q^4 := by
  let v:LineRawPoint:=Pi.single j 1
  let l:=fun t:ℝ=>p+t • v
  have hl:HasDerivAt l v 0:=by
    convert ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p using 1 <;> simp [l]
  have hl0:l 0=p:=by simp [l]
  let b:=fun inv i t=>lineSignedBump β inv (p i+t*v i)
  let d:=fun inv i=>(v i) • deriv (lineSignedBump β inv) (p i)
  have hB(inv:Bool)(i:Fin 4):HasDerivAt (b inv i) (d inv i) 0:=by
    have hl':HasDerivAt (fun t:ℝ=>p i+t*v i) (v i) 0:=by
      convert ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (p i) using 1 <;> simp
    have hcomp := ((lineSignedBump_smooth_dot β hβ inv).differentiable (by simp) (p i)).hasDerivAt.scomp_of_eq 0 hl' (by simp)
    simpa only [b,d,Function.comp_def] using hcomp
  have hbn(inv:Bool)(i:Fin 4):‖b inv i 0‖≤Q:=by
    simpa [b,lineSignedBump_norm_dot] using hb (p i)
  have hdn(inv:Bool)(i:Fin 4):‖d inv i‖≤Q:=by
    unfold d
    rw [norm_smul,lineSignedBump_deriv_norm_dot β hβ]
    have hi:‖v i‖≤1:=by by_cases hh:i=j <;> simp [v,Pi.single_apply,hh]
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans
      (by simpa using hd (p i))
  have hP:=(((hB flip 0).mul (hB (!flip) 1)).mul (hB flip 2)).mul (hB (!flip) 3)
  have hF: fderiv ℝ (lineWordAmplitude β flip) p v=
      deriv (fun t=>lineWordAmplitude β flip (l t)) 0 := by
    have h := ((lineWordAmplitude_smooth_dot β hβ flip).differentiable (by simp) p).hasFDerivAt
    rw [←hl0] at h
    simpa only [hl0,Function.comp_def] using (h.comp_hasDerivAt 0 hl).deriv.symm
  rw [hF,show (fun t=>lineWordAmplitude β flip (l t))=
    (b flip 0 * b (!flip) 1 * b flip 2 * b (!flip) 3) from rfl,hP.deriv]
  have hq:0≤Q:=(by norm_num : (0:ℝ)≤1).trans hQ
  calc
    _≤(((Q*Q+Q*Q)*Q+Q*Q*Q)*Q+Q*Q*Q*Q) := by
      simp only [Pi.mul_apply]
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      gcongr
      all_goals first | exact hdn _ _ | exact hbn _ _ | skip
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      gcongr
      all_goals first | exact hdn _ _ | exact hbn _ _ | skip
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      gcongr <;> first | exact hdn _ _ | exact hbn _ _
    _=_:=by ring

/-- Exact physical scalar change of variables for one original
dyadic term. The time scale is a δ, not η=2πaδ. -/
theorem lineAtom_rescale_dot {a δ:ℝ} (ha:0<a) (hδ:0<δ) (ψ f:ℝ→ℂ) :
    (∫ t,((δ:ℂ)⁻¹*ψ (t/δ))*f t)=
      ∫ z,lineNormalizedBump a ψ z*f (a*δ*z) := by
  let g:=fun t:ℝ=>((δ:ℂ)⁻¹*ψ (t/δ))*f t
  have h:=Measure.integral_comp_smul (f:=g) (R:=a*δ) (volume : Measure ℝ)
  have he:(fun z=>g ((a*δ) • z))=
      (fun z=>(a*δ)⁻¹ • (lineNormalizedBump a ψ z*f (a*δ*z))) := by
    funext z
    simp only [g,smul_eq_mul,lineNormalizedBump,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_mul]
    rw [show a*δ*z/δ=a*z by field_simp [hδ.ne']]
    field_simp [show (a:ℂ)≠0 by exact_mod_cast ha.ne',show (δ:ℂ)≠0 by exact_mod_cast hδ.ne']
  rw [he,integral_smul] at h
  rw [Module.finrank_self,pow_one,abs_of_pos (by positivity)] at h
  have h' := congrArg (fun z : ℂ => (a*δ) • z) h
  simpa only [smul_inv_smul₀ (mul_ne_zero ha.ne' hδ.ne')] using h'.symm

#print axioms lineNormalizedBump_smooth_dot
#print axioms lineNormalizedBump_support_dot
#print axioms lineNormalizedBump_cancel_dot
#print axioms lineNormalizedBump_value_dot
#print axioms lineNormalizedBump_deriv_dot
#print axioms lineNormalizedBump_hasCompactSupport_dot
#print axioms lineNormalizedBump_integral_norm_dot
#print axioms lineSignedBump_cancel_dot
#print axioms lineWordAmplitude_support_dot
#print axioms lineWordAmplitude_value_dot
#print axioms lineWordAmplitude_direction_dot
#print axioms lineAtom_rescale_dot
end Wigner.SupplementLine
end
