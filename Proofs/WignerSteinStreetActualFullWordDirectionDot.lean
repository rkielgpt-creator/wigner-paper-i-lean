module
public import WignerSteinStreetGammaDirectionDot

@[expose] public section
/-! Literal full independent 80-factor convolution word. Each
factor has a fixed linear parameter extractor, sign and scale
type, so right tangents can be evaluated by the exact normalized
adjoint matrix formula. All parameters of the normalized model
are jointly smooth, including zero scale ratios. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

structure ScalarFactorSpecDot (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  second : Bool
  extract : E→L[ℝ] (ℝ×ℝ)

section Word
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalSpecFactorDot (e:ℝ) (d h:Bool→ℝ) (p:E) (a:ScalarFactorSpecDot E) : Aug :=
  gamma e (d a.second) (h a.second) (a.extract p).1 (a.extract p).2

def physicalSpecInverseDot (e:ℝ) (d h:Bool→ℝ) (p:E) (a:ScalarFactorSpecDot E) : Aug :=
  gammaInv e (d a.second) (h a.second) (a.extract p).1 (a.extract p).2

def physicalSpecDirectionDot (e:ℝ) (d h:Bool→ℝ) (p v:E) (a:ScalarFactorSpecDot E) : Aug :=
  (a.extract v).1 • physicalPartialXDot e (d a.second) (h a.second)
    (a.extract p).1 (a.extract p).2+
  (a.extract v).2 • physicalPartialYDot e (d a.second) (h a.second)
    (a.extract p).1 (a.extract p).2

def physicalSpecWordDot (e:ℝ) (d h:Bool→ℝ) (p:E) : List (ScalarFactorSpecDot E)→Aug :=
  List.foldr (fun a acc => groupMul (physicalSpecFactorDot e d h p a) (acc)) groupOne

theorem physicalSpecWordDot_cons (e:ℝ) (d h:Bool→ℝ) (p:E)
    (a : ScalarFactorSpecDot E) (l : List (ScalarFactorSpecDot E)) :
    physicalSpecWordDot e d h p (a::l) = groupMul (physicalSpecFactorDot e d h p a) (physicalSpecWordDot e d h p l) := rfl

def physicalSpecWordDirectionDot (e:ℝ) (d h:Bool→ℝ) (p v:E) :
    List (ScalarFactorSpecDot E)→Aug :=
  List.foldr (fun a acc => physicalSpecDirectionDot e d h p v a+
    physicalConjugation (physicalSpecFactorDot e d h p a)
      (physicalSpecInverseDot e d h p a) (acc)) 0

theorem physicalSpecWordDirectionDot_cons (e:ℝ) (d h:Bool→ℝ) (p v:E)
    (a : ScalarFactorSpecDot E) (l : List (ScalarFactorSpecDot E)) :
    physicalSpecWordDirectionDot e d h p v (a::l) = physicalSpecDirectionDot e d h p v a+
    physicalConjugation (physicalSpecFactorDot e d h p a)
      (physicalSpecInverseDot e d h p a) (physicalSpecWordDirectionDot e d h p v l) := rfl

def normalizedSpecDirectionDot (e:ℝ) (C:GenCoordDataDot) (δ η:ℝ)
    (r s:Bool→ℝ) (p v:E) (a:ScalarFactorSpecDot E) : V5 :=
  (a.extract v).1 • normalizedPartialXDot C δ η (r a.second) (s a.second)
    (a.extract p).1 (a.extract p).2+
  (a.extract v).2 • normalizedPartialYDot e C δ η (r a.second) (s a.second)
    (a.extract p).1 (a.extract p).2

def normalizedSpecAdDot (AX AY:M5) (d h r s:Bool→ℝ) (p:E)
    (a:ScalarFactorSpecDot E) : M5 :=
  normalizedGammaAdDot AX AY (d a.second) (h a.second) (r a.second) (s a.second)
    (a.extract p).1 (a.extract p).2

def normalizedSpecWordDirectionDot (e:ℝ) (C:GenCoordDataDot) (AX AY:M5) (δ η:ℝ)
    (d h r s:Bool→ℝ) (p v:E) : List (ScalarFactorSpecDot E)→V5 :=
  List.foldr (fun a acc => normalizedSpecDirectionDot e C δ η r s p v a+
      normalizedSpecAdDot AX AY d h r s p a*ᵥ
        acc) 0

theorem normalizedSpecWordDirectionDot_cons (e:ℝ) (C:GenCoordDataDot) (AX AY:M5) (δ η:ℝ)
    (d h r s:Bool→ℝ) (p v:E)
    (a : ScalarFactorSpecDot E) (l : List (ScalarFactorSpecDot E)) :
    normalizedSpecWordDirectionDot e C AX AY δ η d h r s p v (a::l) = normalizedSpecDirectionDot e C δ η r s p v a+
      normalizedSpecAdDot AX AY d h r s p a*ᵥ
        normalizedSpecWordDirectionDot e C AX AY δ η d h r s p v l := rfl

theorem physicalSpecWord_contDiff_dot (e:ℝ) (d h:Bool→ℝ)
    (l:List (ScalarFactorSpecDot E)) :
    ContDiff ℝ ∞ (fun p:E=>physicalSpecWordDot e d h p l) := by
  induction l with
  | nil=>exact contDiff_const
  | cons a l ih=>
    exact (actualGroupMul_contDiff_dot ∞).comp
      (((gamma_contDiff_dot e (d a.second) (h a.second)).comp a.extract.contDiff).prodMk ih)

theorem physicalSpecFactor_direction_dot (e:ℝ) (d h:Bool→ℝ) (p v:E)
    (a:ScalarFactorSpecDot E) :
    RightVelocityWithinAt (fun t:ℝ=>physicalSpecFactorDot e d h (p+t•v) a)
      (physicalSpecDirectionDot e d h p v a) Set.univ 0 := by
  simpa [physicalSpecFactorDot,physicalSpecDirectionDot,map_add,map_smul,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
    gamma_direction_right_dot e (d a.second) (h a.second) (a.extract p) (a.extract v)

theorem physicalSpecWord_direction_dot (e:ℝ) (d h:Bool→ℝ) (p v:E)
    (l:List (ScalarFactorSpecDot E)) :
    RightVelocityWithinAt (fun t:ℝ=>physicalSpecWordDot e d h (p+t•v) l)
      (physicalSpecWordDirectionDot e d h p v l) Set.univ 0 := by
  induction l with
  | nil=>exact rightVelocity_const groupOne Set.univ 0
  | cons a l ih=>
    have hI:groupMul (physicalSpecInverseDot e d h p a)
        (physicalSpecFactorDot e d h (p+(0:ℝ)•v) a)=groupOne:=by
      simpa [physicalSpecInverseDot,physicalSpecFactorDot] using
        gamma_inverse' e (d a.second) (h a.second) (a.extract p).1 (a.extract p).2
    simpa [physicalSpecWordDot,physicalSpecWordDirectionDot] using
      rightVelocity_mul (physicalSpecFactor_direction_dot e d h p v a) ih hI

theorem normalizedSpecWord_reconstruct_dot (e δ η:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0)
    (d h:Bool→ℝ) (p v:E) (l:List (ScalarFactorSpecDot E)) :
    reconstruct e δ η pick
      (normalizedSpecWordDirectionDot e (actualGenCoordsDot e δ η pick)
        (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1) δ η
        d h (fun i=>d i/δ) (fun i=>h i/η) p v l)=
      physicalSpecWordDirectionDot e d h p v l := by
  induction l with
  | nil=>simp [normalizedSpecWordDirectionDot,physicalSpecWordDirectionDot]
  | cons a l ih=>
    simp only [normalizedSpecWordDirectionDot_cons,physicalSpecWordDirectionDot_cons,
      normalizedSpecDirectionDot,normalizedSpecAdDot,map_add,map_smul]
    rw [normalizedPartialX_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn,
      normalizedPartialY_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn,
      normalizedGammaAd_reconstruct_dot e δ η _ _ _ _ pick hδ hη hn,ih]
    rfl

theorem normalizedSpecWord_fderiv_dot (e δ η:ℝ) (pick:Fin 5→GI)
    (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0)
    (d h:Bool→ℝ) (p v:E) (l:List (ScalarFactorSpecDot E)) :
    fderiv ℝ (fun q=>physicalSpecWordDot e d h q l) p v=
      actualRightTangentDot (physicalSpecWordDot e d h p l) (reconstruct e δ η pick
        (normalizedSpecWordDirectionDot e (actualGenCoordsDot e δ η pick)
          (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1) δ η
          d h (fun i=>d i/δ) (fun i=>h i/η) p v l)) := by
  let G:=fun q=>physicalSpecWordDot e d h q l
  let L:=fun t:ℝ=>p+t•v
  have hL:HasDerivAt L v 0:=by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hG:HasFDerivAt G (fderiv ℝ G p) p:=
    ((physicalSpecWord_contDiff_dot e d h l).differentiable (by norm_num) p).hasFDerivAt
  have hD:HasDerivAt (G ∘ L) (fderiv ℝ G p v) 0:=
    hG.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hR:=physicalSpecWord_direction_dot e d h p v l
  have hR':HasDerivAt (G ∘ L)
      (actualRightTangentDot (G p) (physicalSpecWordDirectionDot e d h p v l)) 0:=by
    simpa [G,L,Function.comp_def,actualRightTangent_apply_dot] using!
      (hR.matrix.hasDerivAt Filter.univ_mem).prodMk (hR.center.hasDerivAt Filter.univ_mem)
  rw [normalizedSpecWord_reconstruct_dot e δ η pick hδ hη hn]
  exact hD.deriv.symm.trans hR'.deriv

/-- Smoothness through all admissible compactification data. The
four functions of the scale type are independent arguments, so
division by vanishing coarse scales never occurs here. -/
theorem normalizedSpecWordDirection_contDiff_dot {F:Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e:ℝ)
    {C:F→GenCoordDataDot} {AX AY:F→M5} {δ η:F→ℝ}
    {d h r s:Bool→F→ℝ} {p v:F→E}
    (hC:ContDiff ℝ ∞ C) (hAX:ContDiff ℝ ∞ AX) (hAY:ContDiff ℝ ∞ AY)
    (hδ:ContDiff ℝ ∞ δ) (hη:ContDiff ℝ ∞ η)
    (hd:∀ i,ContDiff ℝ ∞ (d i)) (hh:∀ i,ContDiff ℝ ∞ (h i))
    (hr:∀ i,ContDiff ℝ ∞ (r i)) (hs:∀ i,ContDiff ℝ ∞ (s i))
    (hp:ContDiff ℝ ∞ p) (hv:ContDiff ℝ ∞ v)
    (l:List (ScalarFactorSpecDot E)) :
    ContDiff ℝ ∞ (fun z=>normalizedSpecWordDirectionDot e (C z) (AX z) (AY z)
      (δ z) (η z) (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z)
      (p z) (v z) l) := by
  induction l with
  | nil=>exact contDiff_const
  | cons a l ih=>
    have hP:=a.extract.contDiff.comp hp
    have hV:=a.extract.contDiff.comp hv
    have hX:=normalizedPartialX_contDiff_dot hC hδ hη (hr a.second) (hs a.second)
      (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hY:=normalizedPartialY_contDiff_dot e hC hδ hη (hr a.second) (hs a.second)
      (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hA:=normalizedGammaAd_contDiff_dot hAX hAY (hd a.second) (hh a.second)
      (hr a.second) (hs a.second) (contDiff_fst.comp hP) (contDiff_snd.comp hP)
    have hAV:ContDiff ℝ ∞ (fun z=>(normalizedSpecAdDot (AX z) (AY z)
        (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z) (p z) a)*ᵥ
        normalizedSpecWordDirectionDot e (C z) (AX z) (AY z) (δ z) (η z)
          (fun i=>d i z) (fun i=>h i z) (fun i=>r i z) (fun i=>s i z) (p z) (v z) l):=
      (((matrixMulVecCLM.toContinuousLinearMap.contDiff).comp hA).clm_apply ih)
    exact (((contDiff_fst.comp hV).smul hX).add ((contDiff_snd.comp hV).smul hY)).add hAV

end Word

def twoScaleDot (j k:ℝ) : Bool→ℝ := fun b=>if b then k else j

def fullFactorExtractDot (i:Fin 5) (j k:Fin 4) : FullParam→L[ℝ] (ℝ×ℝ) :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ×ℝ) k).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>BlockParam) j).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>Fin 4→BlockParam) i))

def fullBlockSpecsDot (i:Fin 5) (j:Fin 4) : List (ScalarFactorSpecDot FullParam) :=
  [⟨false,-fullFactorExtractDot i j 0⟩,⟨true,fullFactorExtractDot i j 1⟩,
   ⟨true,-fullFactorExtractDot i j 2⟩,⟨false,fullFactorExtractDot i j 3⟩]

def fullSpecsLiteral : List (ScalarFactorSpecDot FullParam) :=
  (List.finRange 5).flatMap fun i=>(List.finRange 4).flatMap fun j=>fullBlockSpecsDot i j

/-- The equality below lets proofs expand the eighty factors only where needed.
Kernel reduction of individual matrix entries can otherwise expand the full
iterated product when comparing two definitions of the same column. -/
theorem fullSpecs_exists : ∃ l, l = fullSpecsLiteral :=
  ⟨fullSpecsLiteral, rfl⟩

def fullSpecsDot : List (ScalarFactorSpecDot FullParam) :=
  Classical.choose fullSpecs_exists

theorem fullSpecs_eq_literal : fullSpecsDot = fullSpecsLiteral :=
  Classical.choose_spec fullSpecs_exists

def specGammaFactorDot (d h:Bool→ℝ) (p:FullParam)
    (a:ScalarFactorSpecDot FullParam) : GammaFactor :=
  ⟨d a.second,h a.second,(a.extract p).1,(a.extract p).2⟩

theorem fullSpecs_length_dot : fullSpecsDot.length=80:=by
  simp [fullSpecs_eq_literal,fullSpecsLiteral,fullBlockSpecsDot,List.finRange_succ]

theorem fullSpecs_factors_dot (δj ηj δk ηk:ℝ) (p:FullParam) :
    fullSpecsDot.map (specGammaFactorDot (twoScaleDot δj δk) (twoScaleDot ηj ηk) p)=
      fullFactors δj ηj δk ηk p:=by
  simp [fullSpecs_eq_literal,fullSpecsLiteral,fullFactors,fullBlockSpecsDot,specGammaFactorDot,
    twoScaleDot,blockFactors,fullFactorExtractDot,List.map_flatMap,ContinuousLinearMap.comp_apply]

theorem physicalSpecWord_factorWord_dot (e:ℝ) (d h:Bool→ℝ) (p:FullParam)
    (l:List (ScalarFactorSpecDot FullParam)) :
    physicalSpecWordDot e d h p l=factorWord e 1 (l.map (specGammaFactorDot d h p)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [physicalSpecWordDot_cons,factorWord_cons_dot,specGammaFactorDot,
      physicalSpecFactorDot,factorAt,ih]

theorem actualFullWord_is_physicalSpecWord_dot (e δj ηj δk ηk:ℝ) (p:FullParam) :
    fullProduct e δj ηj δk ηk p =
      physicalSpecWordDot e (twoScaleDot δj δk) (twoScaleDot ηj ηk) p fullSpecsDot := by
  rw [physicalSpecWord_factorWord_dot,fullSpecs_factors_dot,factorWord_full_eq,one_smul]

/-- Actual tangent factorization for the full independent word. -/
theorem actualFullWord_fderiv_dot (e δj ηj δk ηk δ η:ℝ)
    (pick:Fin 5→GI) (hδ:δ≠0) (hη:η≠0) (hn:(frameMatrix e δ η pick).det≠0)
    (p v:FullParam) :
    fderiv ℝ (fullProduct e δj ηj δk ηk) p v=
      actualRightTangentDot (fullProduct e δj ηj δk ηk p) (reconstruct e δ η pick
        (normalizedSpecWordDirectionDot e (actualGenCoordsDot e δ η pick)
          (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1) δ η
          (twoScaleDot δj δk) (twoScaleDot ηj ηk)
          (fun i=>twoScaleDot δj δk i/δ) (fun i=>twoScaleDot ηj ηk i/η) p v fullSpecsDot)) := by
  rw [show fullProduct e δj ηj δk ηk = (fun q=>physicalSpecWordDot e
    (twoScaleDot δj δk) (twoScaleDot ηj ηk) q fullSpecsDot) by
      funext q;exact actualFullWord_is_physicalSpecWord_dot e δj ηj δk ηk q]
  exact normalizedSpecWord_fderiv_dot e δ η pick hδ hη hn
    (twoScaleDot δj δk) (twoScaleDot ηj ηk) p v fullSpecsDot

#print axioms physicalSpecWord_direction_dot
#print axioms normalizedSpecWord_reconstruct_dot
#print axioms normalizedSpecWord_fderiv_dot
#print axioms normalizedSpecWordDirection_contDiff_dot
#print axioms fullSpecs_eq_literal
#print axioms fullSpecs_factors_dot
#print axioms actualFullWord_fderiv_dot
end WignerPaperISteinStreet
