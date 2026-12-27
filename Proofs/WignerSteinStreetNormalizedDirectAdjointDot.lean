module
public import WignerSteinStreetActualRegularizedSmoothingDot

@[expose] public section

/-! Elementary normalized adjoints for the literal symmetric Cayley
factor. The exact half factor has a square-root denominator, but
conjugation cancels it. The resulting degree-two formula in the
bounded scaled ad-generators has uniformly smooth coefficients even
as either coarse scale approaches zero. This avoids requiring smooth
dependence of the Picard chart solution. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

def coarseGenAdDot (e δ η:ℝ) (pick:Fin 5→GI) (i:GI) : M5 :=
  Matrix.of fun a j=>frameCoords e δ η pick
    (augBracket (scaledGen e δ η i) (scaledGen e δ η (pick j))) a

theorem coarseGenAd_coords_dot (e δ η:ℝ) (pick:Fin 5→GI) (i:GI) (z:V5) :
    coarseGenAdDot e δ η pick i *ᵥ z =
      frameCoords e δ η pick (augBracket (scaledGen e δ η i)
        (reconstruct e δ η pick z)) := by
  ext a
  change _ = (frameCoords e δ η pick
    (adLin (scaledGen e δ η i) (reconstruct e δ η pick z))) a
  simp only [reconstruct,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,coarseGenAdDot,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  rfl

theorem coarseGenAd_reconstruct_dot (e δ η:ℝ) (pick:Fin 5→GI)
    (hn:(frameMatrix e δ η pick).det≠0) (i:GI) (z:V5) :
    reconstruct e δ η pick (coarseGenAdDot e δ η pick i *ᵥ z) =
      augBracket (scaledGen e δ η i) (reconstruct e δ η pick z) := by
  rw [coarseGenAd_coords_dot,reconstruct_frameCoords e δ η pick hn]
  exact bracket_traceless _ _

/-- Uniform entry bound for the ad-matrix of ANY of the seven
scaled generators, not only the five chosen frame vectors. -/
theorem coarseGenAd_uniform_dot (e:ℝ) :
    ∃ C:ℝ,0≤C∧∀ δ η:ℝ,δ∈Set.Icc (0:ℝ) 1→η∈Set.Icc (0:ℝ) 1→
      ∀ pick:Fin 5→GI,IsMaxFrame e δ η pick→(frameMatrix e δ η pick).det≠0→
      ∀ (i:GI) (a j:Fin 5),|coarseGenAdDot e δ η pick i a j|≤C := by
  obtain ⟨K,hK,hU⟩:=uniform_scaled_bracket e
  refine ⟨7*K,by positivity,?_⟩
  intro δ η hδ hη pick hm hn i a j
  change |frameCoords e δ η pick
    (augBracket (scaledGen e δ η i) (scaledGen e δ η (pick j))) a|≤_
  rw [scaled_bracket_table,map_sum,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k:GI,K:=by
      apply Finset.sum_le_sum
      intro k _
      rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left (scaledGen_frameCoord_abs e δ η pick hm hn k a)
        (abs_nonneg _)).trans (by simpa using hU δ η hδ hη i (pick j) k)
    _ = _:=by simp

def halfAdCoeff1Dot (h r y:ℝ) : ℝ := r*y/(2*den (h*y))
def halfAdCoeff2Dot (h r y:ℝ) : ℝ := (r*y)^2/(8*den (h*y))
def cayleyAdCoeff1Dot (d r x:ℝ) : ℝ := u (d*x)*(r*x)*a0 (d*x)/2
def cayleyAdCoeff2Dot (d r x:ℝ) : ℝ := ((r*x)*a0 (d*x))^2/8

def normalizedHalfAdDot (A0:M5) (h r y:ℝ) : M5 :=
  1+halfAdCoeff1Dot h r y • A0+halfAdCoeff2Dot h r y • (A0*A0)

def normalizedCayleyAdDot (A0:M5) (d r x:ℝ) : M5 :=
  1+cayleyAdCoeff1Dot d r x • A0+cayleyAdCoeff2Dot d r x • (A0*A0)

/-- Exact conjugation by the physical half factor, at arbitrary
coarse η ≠ 0. The coefficient ratio h/η is the only small-scale
ratio; the numerator is not an asymptotic expansion. -/
theorem actualHalfAd_bracket_dot (e δ η h y:ℝ) (hη:η≠0) (V:Aug) :
    (adY e (h*y) V.1,V.2) =
      V+halfAdCoeff1Dot h (h/η) y • augBracket (scaledGen e δ η 1) V+
      halfAdCoeff2Dot h (h/η) y • augBracket (scaledGen e δ η 1)
        (augBracket (scaledGen e δ η 1) V) := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adY,halfNumerator,halfAdCoeff1Dot,halfAdCoeff2Dot,scaledGen,
        degree,gen,Y1,augBracket,bracket,B_entries,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    all_goals
      field_simp [hη,(den_pos (h*y)).ne']
      <;> simp only [den,b]
      <;> ring
  · ext <;> simp [augBracket]

theorem actualCayleyAd_bracket_dot (e δ η d x:ℝ) (hδ:δ≠0) (V:Aug) :
    (adX e (d*x) V.1,V.2) =
      V+cayleyAdCoeff1Dot d (d/δ) x • augBracket (scaledGen e δ η 0) V+
      cayleyAdCoeff2Dot d (d/δ) x • augBracket (scaledGen e δ η 0)
        (augBracket (scaledGen e δ η 0) V) := by
  apply Prod.ext
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adX,cx,cayleyAdCoeff1Dot,cayleyAdCoeff2Dot,scaledGen,
        degree,gen,X1,augBracket,bracket,A_entries,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
        u,v,a0,den_neg]
    all_goals
      field_simp [hδ,(den_pos (d*x)).ne']
      <;> simp only [den,b]
      <;> ring
  · ext <;> simp [augBracket]

theorem normalizedHalfAd_reconstruct_dot (e δ η h y:ℝ) (pick:Fin 5→GI)
    (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) (z:V5) :
    reconstruct e δ η pick
      (normalizedHalfAdDot (coarseGenAdDot e δ η pick 1) h (h/η) y *ᵥ z) =
        (adY e (h*y) (reconstruct e δ η pick z).1,(reconstruct e δ η pick z).2) := by
  rw [actualHalfAd_bracket_dot e δ η h y hη]
  unfold normalizedHalfAdDot
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  simp only [map_add,map_smul,coarseGenAd_reconstruct_dot e δ η pick hn]

theorem normalizedCayleyAd_reconstruct_dot (e δ η d x:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hn:(frameMatrix e δ η pick).det≠0) (z:V5) :
    reconstruct e δ η pick
      (normalizedCayleyAdDot (coarseGenAdDot e δ η pick 0) d (d/δ) x *ᵥ z) =
        (adX e (d*x) (reconstruct e δ η pick z).1,(reconstruct e δ η pick z).2) := by
  rw [actualCayleyAd_bracket_dot e δ η d x hδ]
  unfold normalizedCayleyAdDot
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,←Matrix.mulVec_mulVec]
  simp only [map_add,map_smul,coarseGenAd_reconstruct_dot e δ η pick hn]

def normalizedGammaAdDot (AX AY:M5) (d h r s x y:ℝ) : M5 :=
  normalizedHalfAdDot AY h s y*normalizedCayleyAdDot AX d r x*
    normalizedHalfAdDot AY h s y

/-- Actual full γ conjugation in the chosen adapted frame. Both
adjoints of the 80-factor word simply negate its parameters. -/
theorem normalizedGammaAd_reconstruct_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) (z:V5) :
    reconstruct e δ η pick
      (normalizedGammaAdDot (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1)
        d h (d/δ) (h/η) x y *ᵥ z) =
      physicalConjugation (gamma e d h x y) (gammaInv e d h x y)
        (reconstruct e δ η pick z) := by
  unfold normalizedGammaAdDot
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    normalizedHalfAd_reconstruct_dot e δ η h y pick hη hn,
    normalizedCayleyAd_reconstruct_dot e δ η d x pick hδ hn,
    normalizedHalfAd_reconstruct_dot e δ η h y pick hη hn]
  apply Prod.ext
  · simp only [physicalConjugation,gamma,gammaInv,symmetric,adX,←adY_actual,Prod.fst,mul_neg]
    noncomm_ring
  · rfl

theorem normalizedGammaAd_coords_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0)
    {V:Aug} (hV:Traceless V) :
    frameCoords e δ η pick (physicalConjugation (gamma e d h x y)
      (gammaInv e d h x y) V) =
      normalizedGammaAdDot (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1)
        d h (d/δ) (h/η) x y *ᵥ frameCoords e δ η pick V := by
  let z:=frameCoords e δ η pick V
  have hR:reconstruct e δ η pick z=V:=reconstruct_frameCoords e δ η pick hn hV
  rw [←hR,←normalizedGammaAd_reconstruct_dot e δ η d h x y pick hδ hη hn]
  rw [frameCoords_reconstruct e δ η pick hn,frameCoords_reconstruct e δ η pick hn]

/-- All variables of the coefficient formula vary smoothly jointly,
including zero fine scales and zero scale ratios. This uniform
extension is central: there is no division by a coarse scale in
the function below. -/
theorem den_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:F→ℝ} (hf:ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun p=>den (f p)) := by
  exact contDiff_const.add (hf.pow 2)

theorem normalizedHalfAd_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A0:F→M5} {h r y:F→ℝ} (hA:ContDiff ℝ ∞ A0) (hh:ContDiff ℝ ∞ h)
    (hr:ContDiff ℝ ∞ r) (hy:ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p=>normalizedHalfAdDot (A0 p) (h p) (r p) (y p)) := by
  have hd:=den_contDiff_dot (hh.mul hy)
  have hc1:ContDiff ℝ ∞ (fun p=>halfAdCoeff1Dot (h p) (r p) (y p)):=
    (hr.mul hy).div (contDiff_const.mul hd) (fun p=>by positivity [den_pos (h p*y p)])
  have hc2:ContDiff ℝ ∞ (fun p=>halfAdCoeff2Dot (h p) (r p) (y p)):=
    ((hr.mul hy).pow 2).div (contDiff_const.mul hd) (fun p=>by positivity [den_pos (h p*y p)])
  exact (contDiff_const.add (hc1.smul hA)).add (hc2.smul (hA.mul hA))

theorem normalizedCayleyAd_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A0:F→M5} {d r x:F→ℝ} (hA:ContDiff ℝ ∞ A0) (hd:ContDiff ℝ ∞ d)
    (hr:ContDiff ℝ ∞ r) (hx:ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun p=>normalizedCayleyAdDot (A0 p) (d p) (r p) (x p)) := by
  have hu:=u_smooth.comp (hd.mul hx)
  have ha:=a0_smooth.comp (hd.mul hx)
  have hc1:ContDiff ℝ ∞ (fun p=>cayleyAdCoeff1Dot (d p) (r p) (x p)):=
    (((hu.mul (hr.mul hx)).mul ha).div_const 2)
  have hc2:ContDiff ℝ ∞ (fun p=>cayleyAdCoeff2Dot (d p) (r p) (x p)):=
    (((hr.mul hx).mul ha).pow 2).div_const 8
  exact (contDiff_const.add (hc1.smul hA)).add (hc2.smul (hA.mul hA))

theorem normalizedGammaAd_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {AX AY:F→M5} {d h r s x y:F→ℝ}
    (hAX:ContDiff ℝ ∞ AX) (hAY:ContDiff ℝ ∞ AY)
    (hd:ContDiff ℝ ∞ d) (hh:ContDiff ℝ ∞ h) (hr:ContDiff ℝ ∞ r)
    (hs:ContDiff ℝ ∞ s) (hx:ContDiff ℝ ∞ x) (hy:ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p=>normalizedGammaAdDot (AX p) (AY p) (d p) (h p)
      (r p) (s p) (x p) (y p)) := by
  have hY:=normalizedHalfAd_contDiff_dot hAY hh hs hy
  exact (hY.mul (normalizedCayleyAd_contDiff_dot hAX hd hr hx)).mul hY

#print axioms coarseGenAd_reconstruct_dot
#print axioms coarseGenAd_uniform_dot
#print axioms actualHalfAd_bracket_dot
#print axioms actualCayleyAd_bracket_dot
#print axioms normalizedHalfAd_reconstruct_dot
#print axioms normalizedCayleyAd_reconstruct_dot
#print axioms normalizedGammaAd_reconstruct_dot
#print axioms normalizedGammaAd_coords_dot
#print axioms normalizedGammaAd_contDiff_dot
end WignerPaperISteinStreet
