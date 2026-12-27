module
public import WignerSteinStreetNormalizedDirectAdjointDot

@[expose] public section
/-! Actual directional derivatives and compact-parameter smooth
normalized fields for the physical gamma factor, with separately
retained fine-axis ratios. The formula depends smoothly on bounded
generator-coordinate data even at zero coarse scales, whereas the
underlying actual positive-scale frame is never inverted at zero. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

abbrev GenCoordDataDot := GI→V5

def actualGenCoordsDot (e δ η:ℝ) (pick:Fin 5→GI) : GenCoordDataDot :=
  fun i=>frameCoords e δ η pick (scaledGen e δ η i)

def normalizedPartialXDot (C:GenCoordDataDot) (δ η r s x y:ℝ) : V5 :=
  r • ∑ k:GI,partialCoeffX δ η (r*x) (s*y) k • C k

def normalizedPartialYDot (e:ℝ) (C:GenCoordDataDot) (δ η r s x y:ℝ) : V5 :=
  s • ∑ k:GI,partialCoeffY e δ η (r*x) (s*y) k • C k

def physicalPartialXDot (e d h x y:ℝ) : Aug :=
  d • (partialXLog e (d*x) (h*y),(1,0))

def physicalPartialYDot (e d h x y:ℝ) : Aug :=
  h • (partialYLog e (d*x) (h*y),(0,1))

theorem physicalPartialX_traceless_dot (e δ η d h x y:ℝ)
    (hδ:δ≠0) (hη:η≠0) : Traceless (physicalPartialXDot e d h x y) := by
  have hx : δ*(d/δ*x)=d*x:=by field_simp
  have hy : η*(h/η*y)=h*y:=by field_simp
  have hP:physicalPartialXDot e d h x y =
    (d/δ) • ∑ i:GI,partialCoeffX δ η (d/δ*x) (h/η*y) i • scaledGen e δ η i := by
    rw [←scaledPartialX_sum,hx,hy,smul_smul]
    rw [show d/δ*δ=d by field_simp]
    rfl
  rw [hP]
  exact traceless_smul _ (traceless_sum _ _ (fun i _=>traceless_smul _
    (scaledGen_traceless e δ η i)))

theorem physicalPartialY_traceless_dot (e δ η d h x y:ℝ)
    (hδ:δ≠0) (hη:η≠0) : Traceless (physicalPartialYDot e d h x y) := by
  have hx : δ*(d/δ*x)=d*x:=by field_simp
  have hy : η*(h/η*y)=h*y:=by field_simp
  have hP:physicalPartialYDot e d h x y =
    (h/η) • ∑ i:GI,partialCoeffY e δ η (d/δ*x) (h/η*y) i • scaledGen e δ η i := by
    rw [←scaledPartialY_sum,hx,hy,smul_smul]
    rw [show h/η*η=h by field_simp]
    rfl
  rw [hP]
  exact traceless_smul _ (traceless_sum _ _ (fun i _=>traceless_smul _
    (scaledGen_traceless e δ η i)))

theorem normalizedPartialX_coords_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) :
    frameCoords e δ η pick (physicalPartialXDot e d h x y)=
      normalizedPartialXDot (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y := by
  have hX:δ*(d/δ*x)=d*x:=by field_simp
  have hY:η*(h/η*y)=h*y:=by field_simp
  simpa only [physicalPartialXDot,normalizedPartialXDot,actualGenCoordsDot,hX,hY] using
    finePartialX_general e δ η d (d/δ*x) (h/η*y) hδ pick

theorem normalizedPartialY_coords_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) :
    frameCoords e δ η pick (physicalPartialYDot e d h x y)=
      normalizedPartialYDot e (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y := by
  have hX:δ*(d/δ*x)=d*x:=by field_simp
  have hY:η*(h/η*y)=h*y:=by field_simp
  simpa only [physicalPartialYDot,normalizedPartialYDot,actualGenCoordsDot,hX,hY] using
    finePartialY_general e δ η h (d/δ*x) (h/η*y) hη pick

theorem normalizedPartialX_reconstruct_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) :
    reconstruct e δ η pick
      (normalizedPartialXDot (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y)=
      physicalPartialXDot e d h x y := by
  rw [←normalizedPartialX_coords_dot e δ η d h x y pick hδ hη,
    reconstruct_frameCoords e δ η pick hn (physicalPartialX_traceless_dot e δ η d h x y hδ hη)]

theorem normalizedPartialY_reconstruct_dot (e δ η d h x y:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0) :
    reconstruct e δ η pick
      (normalizedPartialYDot e (actualGenCoordsDot e δ η pick) δ η (d/δ) (h/η) x y)=
      physicalPartialYDot e d h x y := by
  rw [←normalizedPartialY_coords_dot e δ η d h x y pick hδ hη,
    reconstruct_frameCoords e δ η pick hn (physicalPartialY_traceless_dot e δ η d h x y hδ hη)]

theorem partialCoeffX_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ η x y:F→ℝ} (hd:ContDiff ℝ ∞ δ) (hh:ContDiff ℝ ∞ η)
    (hx:ContDiff ℝ ∞ x) (hy:ContDiff ℝ ∞ y) (k:GI) :
    ContDiff ℝ ∞ (fun p=>partialCoeffX (δ p) (η p) (x p) (y p) k) := by
  have hA:=a0_smooth.comp (hd.mul hx)
  have hB:ContDiff ℝ ∞ (fun p=>b0 (η p*y p)):=
    contDiff_const.div (den_contDiff_dot (hh.mul hy)) (fun p=>(den_pos _).ne')
  have hD:=den_contDiff_dot (hd.mul hx)
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact (hx.pow 2).div hD (fun p=>(den_pos _).ne')
  · exact contDiff_const
  · exact hy.mul (hA.neg.mul hB)
  · exact (hy.pow 2).mul ((contDiff_const.mul hA).mul hB)
  · exact contDiff_const

theorem partialCoeffY_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:ℝ) {δ η x y:F→ℝ} (hd:ContDiff ℝ ∞ δ) (hh:ContDiff ℝ ∞ η)
    (hx:ContDiff ℝ ∞ x) (hy:ContDiff ℝ ∞ y) (k:GI) :
    ContDiff ℝ ∞ (fun p=>partialCoeffY e (δ p) (η p) (x p) (y p) k) := by
  let X:=fun p=>δ p*x p
  let Y:=fun p=>η p*y p
  have hX:ContDiff ℝ ∞ X:=hd.mul hx
  have hY:ContDiff ℝ ∞ Y:=hh.mul hy
  have hAX:=a0_smooth.comp hX
  have hBY:ContDiff ℝ ∞ (fun p=>b0 (Y p)):=
    contDiff_const.div (den_contDiff_dot hY) (fun p=>(den_pos _).ne')
  have hUX:=u_smooth.comp hX
  have hUY:=u_smooth.comp hY
  have hq11:ContDiff ℝ ∞ (fun p=>q11 e (X p) (Y p)):=by
    unfold q11
    exact (((hBY.mul hUX).mul hAX).mul hUY).add
      ((((((contDiff_const.mul contDiff_const).mul hX).mul hY).mul (hBY.pow 2))).mul (hAX.pow 2))
  have hq12:ContDiff ℝ ∞ (fun p=>q12 e (X p) (Y p)):=by
    unfold q12
    exact (((contDiff_const.mul (hBY.pow 2)).mul hUX).mul hAX).add
      ((((((contDiff_const.mul contDiff_const).mul hX).mul hY).mul (hBY.pow 2))).mul (hAX.pow 2))
  have hq21:ContDiff ℝ ∞ (fun p=>q21 (X p) (Y p)):=by
    unfold q21
    exact (contDiff_const.mul hBY).mul (hAX.pow 2)
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact (hy.pow 2).div (den_contDiff_dot hY) (fun p=>(den_pos _).ne')
  · exact hx.mul hq11
  · exact (hx.mul hy).mul hq12
  · exact (hx.pow 2).mul hq21

theorem normalizedPartialX_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C:F→GenCoordDataDot} {δ η r s x y:F→ℝ}
    (hC:ContDiff ℝ ∞ C) (hd:ContDiff ℝ ∞ δ) (hh:ContDiff ℝ ∞ η)
    (hr:ContDiff ℝ ∞ r) (hs:ContDiff ℝ ∞ s)
    (hx:ContDiff ℝ ∞ x) (hy:ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p=>normalizedPartialXDot (C p) (δ p) (η p) (r p) (s p) (x p) (y p)) :=
  hr.smul (ContDiff.sum fun k _=>
    (partialCoeffX_contDiff_dot hd hh (hr.mul hx) (hs.mul hy) k).smul
      (contDiff_pi.mp hC k))

theorem normalizedPartialY_contDiff_dot {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:ℝ) {C:F→GenCoordDataDot} {δ η r s x y:F→ℝ}
    (hC:ContDiff ℝ ∞ C) (hd:ContDiff ℝ ∞ δ) (hh:ContDiff ℝ ∞ η)
    (hr:ContDiff ℝ ∞ r) (hs:ContDiff ℝ ∞ s)
    (hx:ContDiff ℝ ∞ x) (hy:ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun p=>normalizedPartialYDot e (C p) (δ p) (η p) (r p) (s p) (x p) (y p)) :=
  hs.smul (ContDiff.sum fun k _=>
    (partialCoeffY_contDiff_dot e hd hh (hr.mul hx) (hs.mul hy) k).smul
      (contDiff_pi.mp hC k))

#print axioms normalizedPartialX_reconstruct_dot
#print axioms normalizedPartialY_reconstruct_dot
#print axioms partialCoeffX_contDiff_dot
#print axioms partialCoeffY_contDiff_dot
#print axioms normalizedPartialX_contDiff_dot
#print axioms normalizedPartialY_contDiff_dot
end WignerPaperISteinStreet
