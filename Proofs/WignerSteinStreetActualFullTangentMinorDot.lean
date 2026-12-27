module
public import WignerSteinStreetActualFullWordDirectionDot

@[expose] public section
/-! Actual five-column right-tangent matrix over the entire 160
independent-parameter domain. The selected directions are the
linear restrictions from the genuine finite-type loops. A restriction
identity shows the already-computed mixed nonvanishing determinant
jet is a jet of this actual full-domain determinant, not merely of
an unrelated five-parameter auxiliary map. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

def actualLoopDirectionDot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (j:Fin 5) : FullParam :=
  restrictionLinear δj ηj δk ηk pick (Pi.single j 1,0)

def actualLoopBaseDot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (u:V5) : FullParam :=
  restrictionLinear δj ηj δk ηk pick (0,u)

def actualFullMinorColumnDot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (p:FullParam) (j:Fin 5) : V5 :=
  let δ:=max δj δk
  let η:=max ηj ηk
  normalizedSpecWordDirectionDot e (actualGenCoordsDot e δ η pick)
    (coarseGenAdDot e δ η pick 0) (coarseGenAdDot e δ η pick 1) δ η
    (twoScaleDot δj δk) (twoScaleDot ηj ηk)
    (fun i=>twoScaleDot δj δk i/δ) (fun i=>twoScaleDot ηj ηk i/η)
    p (actualLoopDirectionDot δj ηj δk ηk pick j) fullSpecsDot

def actualFullMinorDot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (p:FullParam) : M5 :=
  Matrix.of (fun i j=>actualFullMinorColumnDot e δj ηj δk ηk pick p j i)

theorem actualFullMinor_mulVec_single_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (p:FullParam) (j:Fin 5) :
    actualFullMinorDot e δj ηj δk ηk pick p*ᵥPi.single j 1=
      actualFullMinorColumnDot e δj ηj δk ηk pick p j := by
  rw [Matrix.mulVec_single_one]
  rfl

theorem actualFullMinor_fderiv_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (hδ:max δj δk≠0) (hη:max ηj ηk≠0)
    (hn:(frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0)
    (p:FullParam) (j:Fin 5) :
    fderiv ℝ (fullProduct e δj ηj δk ηk) p
      (actualLoopDirectionDot δj ηj δk ηk pick j)=
      actualRightTangentDot (fullProduct e δj ηj δk ηk p)
        ((reconstruct e (max δj δk) (max ηj ηk) pick).toContinuousLinearMap
          (actualFullMinorDot e δj ηj δk ηk pick p*ᵥPi.single j 1)) := by
  rw [actualFullMinor_mulVec_single_dot]
  exact actualFullWord_fderiv_dot e δj ηj δk ηk (max δj δk) (max ηj ηk)
    pick hδ hη hn p (actualLoopDirectionDot δj ηj δk ηk pick j)

theorem actualRestriction_affine_dot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (u:V5) (j:Fin 5) (s:ℝ) :
    actualLoopBaseDot δj ηj δk ηk pick u+s•actualLoopDirectionDot δj ηj δk ηk pick j=
      restriction δj ηj δk ηk pick (Pi.single j s) u := by
  let R:=restrictionLinear δj ηj δk ηk pick
  change R (0,u)+s•R (Pi.single j 1,0)=R (Pi.single j s,u)
  rw [←map_smul,←map_add]
  congr 1
  apply Prod.ext
  · ext a
    by_cases ha:a=j <;> simp [Pi.single_apply,ha]
  · simp

theorem actualFullMinor_path_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (u:V5) (j:Fin 5) (s:ℝ) :
    fullProduct e δj ηj δk ηk
      (actualLoopBaseDot δj ηj δk ηk pick u+s•actualLoopDirectionDot δj ηj δk ηk pick j)=
      tangentLoop e (max δj δk) (max ηj ηk) (pick j) s (u j) := by
  rw [actualRestriction_affine_dot,fullProduct_restriction,combinedLoops_single]

theorem actualFullMinor_base_identity_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (u:V5) :
    fullProduct e δj ηj δk ηk (actualLoopBaseDot δj ηj δk ηk pick u)=groupOne := by
  simpa [tangentLoop_zero] using actualFullMinor_path_dot e δj ηj δk ηk pick u 0 0

theorem actualFullProduct_contDiff_dot (e δj ηj δk ηk:ℝ) :
    ContDiff ℝ ∞ (fullProduct e δj ηj δk ηk) := by
  rw [show fullProduct e δj ηj δk ηk=(fun p=>physicalSpecWordDot e
    (twoScaleDot δj δk) (twoScaleDot ηj ηk) p fullSpecsDot) by
      funext p;exact actualFullWord_is_physicalSpecWord_dot e δj ηj δk ηk p]
  exact physicalSpecWord_contDiff_dot e _ _ fullSpecsDot

/-- Exact first derivative of the unrestricted physical product at
the base of each selected loop, after converting the actual tangent
to the adapted frame. -/
theorem actualFullMinorColumn_restricted_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (hδ:max δj δk≠0) (hη:max ηj ηk≠0)
    (hn:(frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0)
    (u:V5) (j:Fin 5) :
    actualFullMinorColumnDot e δj ηj δk ηk pick
      (actualLoopBaseDot δj ηj δk ηk pick u) j=
      tangentColumn e (max δj δk) (max ηj ηk) pick j (u j) := by
  let p:=actualLoopBaseDot δj ηj δk ηk pick u
  let v:=actualLoopDirectionDot δj ηj δk ηk pick j
  let G:=fullProduct e δj ηj δk ηk
  let L:=fun t:ℝ=>p+t•v
  have hL:HasDerivAt L v 0:=by
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hG:HasFDerivAt G (fderiv ℝ G p) p:=
    ((actualFullProduct_contDiff_dot e δj ηj δk ηk).differentiable (by norm_num) p).hasFDerivAt
  have hPath:HasDerivAt (G ∘ L) (fderiv ℝ G p v) 0:=
    hG.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  have hEq:G ∘ L=(fun s=>tangentLoop e (max δj δk) (max ηj ηk) (pick j) s (u j)):=by
    funext s
    exact actualFullMinor_path_dot e δj ηj δk ηk pick u j s
  change HasDerivAt (G ∘ L) (fderiv ℝ (fullProduct e δj ηj δk ηk) p
    (actualLoopDirectionDot δj ηj δk ηk pick j)) 0 at hPath
  rw [actualFullMinor_fderiv_dot e δj ηj δk ηk pick hδ hη hn,
    actualFullMinor_mulVec_single_dot,actualFullMinor_base_identity_dot,hEq] at hPath
  let z:=actualFullMinorColumnDot e δj ηj δk ηk pick p j
  let R:=reconstruct e (max δj δk) (max ηj ηk) pick
  have hP:HasDerivAt (fun s=>tangentLoop e (max δj δk) (max ηj ηk) (pick j) s (u j))
      (R z) 0:=by simpa [actualRightTangent_apply_dot,groupOne] using hPath
  have hT:tangent (fun s=>tangentLoop e (max δj δk) (max ηj ηk) (pick j) s (u j))=R z:=
    Prod.ext (HasDerivAt.deriv hP.fst) (Prod.ext (HasDerivAt.deriv hP.snd.fst) (HasDerivAt.deriv hP.snd.snd))
  change z=frameCoords e (max δj δk) (max ηj ηk) pick
    (tangent (fun s=>tangentLoop e (max δj δk) (max ηj ηk) (pick j) s (u j)))
  rw [hT,frameCoords_reconstruct e (max δj δk) (max ηj ηk) pick hn]

theorem actualFullMinor_restricted_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (hδ:max δj δk≠0) (hη:max ηj ηk≠0)
    (hn:(frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0) (u:V5) :
    actualFullMinorDot e δj ηj δk ηk pick (actualLoopBaseDot δj ηj δk ηk pick u)=
      columns (tangentColumn e (max δj δk) (max ηj ηk) pick) u := by
  ext i j
  exact congrFun (actualFullMinorColumn_restricted_dot e δj ηj δk ηk pick hδ hη hn u j) i

/-- The exact nonvanishing determinant jet is now a jet of the
actual full-domain right-tangent matrix. The restriction is linear
and its pure loop directions have uniformly bounded norms. -/
theorem actualFullMinor_mixed_jet_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (hδ:max δj δk≠0) (hη:max ηj ηk≠0)
    (hn:(frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0) :
    1≤|differentials (fun i=>jetOrder (pick i)) (List.finRange 5)
      (fun u=>(actualFullMinorDot e δj ηj δk ηk pick
        (actualLoopBaseDot δj ηj δk ηk pick u)).det) 0| := by
  simp_rw [actualFullMinor_restricted_dot e δj ηj δk ηk pick hδ hη hn]
  exact tangentDet_jet_lower e (max δj δk) (max ηj ηk) pick hn

theorem actualLoopDirection_norm_dot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (j:Fin 5) :
    ‖actualLoopDirectionDot δj ηj δk ηk pick j‖≤1 := by
  simp only [pi_norm_le_iff_of_nonempty,norm_prod_le_iff,Real.norm_eq_abs]
  intro i a b
  have h:=restriction_coeff_bound δj ηj δk ηk pick (Pi.single j 1) 0 i a b
  have hB:|(Pi.single j (1:ℝ):V5) i|+|(0:V5) i|≤1:=by
    by_cases hi:i=j <;> simp [Pi.single_apply,hi]
  exact ⟨h.1.trans hB,h.2.trans hB⟩

theorem actualLoopBase_norm_dot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (u:V5) :
    ‖actualLoopBaseDot δj ηj δk ηk pick u‖≤‖u‖ := by
  simp only [pi_norm_le_iff_of_nonempty,norm_prod_le_iff,Real.norm_eq_abs]
  intro i a b
  have h:=restriction_coeff_bound δj ηj δk ηk pick 0 u i a b
  have hB:|(0:V5) i|+|u i|≤‖u‖:=by simpa using norm_le_pi_norm u i
  exact ⟨h.1.trans hB,h.2.trans hB⟩

theorem actualFullMinor_contDiff_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI) :
    ContDiff ℝ ∞ (actualFullMinorDot e δj ηj δk ηk pick) := by
  apply matrix_smooth_of_entries
  intro i j
  exact (ContinuousLinearMap.proj (R:=ℝ) i).contDiff.comp
    (normalizedSpecWordDirection_contDiff_dot e contDiff_const contDiff_const contDiff_const
      contDiff_const contDiff_const (fun _=>contDiff_const) (fun _=>contDiff_const)
      (fun _=>contDiff_const) (fun _=>contDiff_const) contDiff_id contDiff_const fullSpecsDot)

#print axioms actualFullMinor_fderiv_dot
#print axioms actualFullMinorColumn_restricted_dot
#print axioms actualFullMinor_restricted_dot
#print axioms actualFullMinor_mixed_jet_dot
#print axioms actualLoopDirection_norm_dot
#print axioms actualLoopBase_norm_dot
#print axioms actualFullMinor_contDiff_dot
end WignerPaperISteinStreet
