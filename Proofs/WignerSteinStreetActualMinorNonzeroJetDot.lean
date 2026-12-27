module
public import WignerSteinStreetActualMinorAnalyticDot
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
/-! Exact relation between the loop mixed derivatives and ordinary
full-domain Fréchet jets. The source below exhibits a nonzero
actual full-domain derivative of order at most ten, with operator
norm at least one, before invoking any sublevel estimate. -/
noncomputable section
namespace WignerPaperISteinStreet
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

section Ordered
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def orderedDirectionJetDot (f:E→ℝ) : List E→E→ℝ :=
  List.foldr (fun v acc => fun x=>fderiv ℝ (acc) x v) f

theorem orderedDirectionJetDot_cons (f:E→ℝ)
    (v : E) (l : List (E)) :
    orderedDirectionJetDot f (v::l) = fun x=>fderiv ℝ (orderedDirectionJetDot f l) x v := rfl

theorem orderedDirectionJet_append_dot (f:E→ℝ) (l m:List E) :
    orderedDirectionJetDot f (l++m)=orderedDirectionJetDot (orderedDirectionJetDot f m) l:=by
  induction l with
  | nil=>rfl
  | cons v l ih=>simp only [List.cons_append,orderedDirectionJetDot_cons,ih]

theorem orderedDirectionJet_smooth_dot (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (l:List E) :
    ContDiff ℝ ∞ (orderedDirectionJetDot f l) := by
  induction l with
  | nil=>exact hf
  | cons v l ih=>
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (ih.fderiv_right (m:=∞) (by simp))

/-- Every ordered list of actual directional derivatives is the
ordinary iterated derivative evaluated on that list. -/
theorem orderedDirectionJet_iteratedFDeriv_dot (f:E→ℝ) (hf:ContDiff ℝ ∞ f)
    (l:List E) (x:E) :
    orderedDirectionJetDot f l x=
      iteratedFDeriv ℝ l.length f x (fun i=>l.get i) := by
  induction l generalizing x with
  | nil=>simp [orderedDirectionJetDot,iteratedFDeriv_zero_apply]
  | cons v l ih=>
    let m:Fin (l.length+1)→E:=fun i=>(v::l).get i
    have he:orderedDirectionJetDot f l =
        (fun x=>iteratedFDeriv ℝ l.length f x (Fin.tail m)):=by
      funext y
      rw [ih y]
      rfl
    change fderiv ℝ (orderedDirectionJetDot f l) x v=
      iteratedFDeriv ℝ (l.length+1) f x m
    rw [he]
    have hD: DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) x:=
      (hf.differentiable_iteratedFDeriv (by simp)) x
    simpa [m] using (hD.iteratedFDeriv_succ_apply_left' (m:=m)).symm

/-- Iterated directional derivatives of an actual affine line. -/
theorem line_iteratedDeriv_ordered_dot (f:E→ℝ) (hf:ContDiff ℝ ∞ f)
    (r:ℕ) (a v:E) (t:ℝ) :
    iteratedDeriv r (fun s=>f (a+s•v)) t=
      orderedDirectionJetDot f (List.replicate r v) (a+t•v) := by
  let L:ℝ→L[ℝ] E:=(ContinuousLinearMap.id ℝ ℝ).smulRight v
  let H:=fun z:E=>f (a+z)
  have hH:ContDiff ℝ ∞ H:=hf.comp (contDiff_const.add contDiff_id)
  have hE:(fun s:ℝ=>f (a+s•v))=H ∘ L:=by funext s; rfl
  rw [hE,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hH t (by simp),orderedDirectionJet_iteratedFDeriv_dot f hf]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,H,L,iteratedFDeriv_comp_add_left]
  exact (congrArg (fun n => iteratedFDeriv ℝ n f (a+t•v) (fun _=>v)) (show (List.replicate r v).length = r by simp)).symm

end Ordered

theorem coordDeriv_ordered_dot (f:V5→ℝ) (hf:ContDiff ℝ ∞ f)
    (r:ℕ) (j:Fin 5) :
    coordDeriv r j f=orderedDirectionJetDot f (List.replicate r (Pi.single j 1)) := by
  funext z
  let v:V5:=Pi.single j 1
  let a:=z-z j • v
  have he:(fun s:ℝ=>f (Function.update z j s))=(fun s:ℝ=>f (a+s•v)):=by
    funext s
    congr 1
    ext i
    by_cases hi:i=j
    · subst i
      simp [a,v]
    · simp [a,v,hi]
  have haz:a+z j•v=z:=sub_add_cancel _ _
  rw [coordDeriv,he,line_iteratedDeriv_ordered_dot f hf r a v (z j),haz]

def loopJetDirectionsDot (r:Fin 5→ℕ) : List (Fin 5)→List V5 :=
  List.foldr (fun j acc => acc++List.replicate (r j) (Pi.single j 1)) []

theorem loopJetDirectionsDot_cons (r:Fin 5→ℕ)
    (j : Fin 5) (js : List (Fin 5)) :
    loopJetDirectionsDot r (j::js) = loopJetDirectionsDot r js++List.replicate (r j) (Pi.single j 1) := rfl

theorem differentials_ordered_dot (f:V5→ℝ) (hf:ContDiff ℝ ∞ f)
    (r:Fin 5→ℕ) (js:List (Fin 5)) :
    differentials r js f=orderedDirectionJetDot f (loopJetDirectionsDot r js) := by
  induction js generalizing f with
  | nil=>rfl
  | cons j js ih=>
    rw [differentials_cons_dot,coordDeriv_ordered_dot f hf]
    rw [ih _ (orderedDirectionJet_smooth_dot f hf _)]
    rw [loopJetDirectionsDot_cons,orderedDirectionJet_append_dot]

theorem loopJetDirections_norm_dot (r:Fin 5→ℕ) (js:List (Fin 5)) :
    ∀ d∈loopJetDirectionsDot r js,‖d‖≤1 := by
  induction js with
  | nil=>simp [loopJetDirectionsDot]
  | cons j js ih=>
    intro d hd
    rw [loopJetDirectionsDot_cons,List.mem_append] at hd
    rcases hd with hd|hd
    · exact ih d hd
    · have he:d=(Pi.single j (1:ℝ):V5):=List.eq_of_mem_replicate hd
      rw [he]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      by_cases hj:i=j <;> simp [hj]

theorem loopJetDirections_length_le_dot (r:Fin 5→ℕ) (js:List (Fin 5))
    (hr:∀ j,r j≤2) : (loopJetDirectionsDot r js).length≤2*js.length := by
  induction js with
  | nil=>simp [loopJetDirectionsDot]
  | cons j js ih=>
    simp only [loopJetDirectionsDot_cons,List.length_append,List.length_replicate,List.length_cons]
    have h:=hr j
    omega

def actualLoopBaseLinearDot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) : V5→L[ℝ] FullParam :=
  (restrictionLinear δj ηj δk ηk pick).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V5 V5)

theorem actualLoopBaseLinear_apply_dot (δj ηj δk ηk:ℝ) (pick:Fin 5→GI) (u:V5) :
    actualLoopBaseLinearDot δj ηj δk ηk pick u=actualLoopBaseDot δj ηj δk ηk pick u:=rfl

/-- Nonvanishing of an actual unrestricted parameter derivative
in operator norm. This is the precise finite-type input. -/
theorem actualFullMinor_det_nonzero_jet_dot (e δj ηj δk ηk:ℝ) (pick:Fin 5→GI)
    (hδ:max δj δk≠0) (hη:max ηj ηk≠0)
    (hn:(frameMatrix e (max δj δk) (max ηj ηk) pick).det≠0) :
    ∃ n:ℕ,n≤10∧1≤‖iteratedFDeriv ℝ n
      (fun p=>(actualFullMinorDot e δj ηj δk ηk pick p).det) 0‖ := by
  let D:=fun p:FullParam=>(actualFullMinorDot e δj ηj δk ηk pick p).det
  let B:=actualLoopBaseLinearDot δj ηj δk ηk pick
  let r:=fun i=>jetOrder (pick i)
  let l:=loopJetDirectionsDot r (List.finRange 5)
  let n:=l.length
  have hD:ContDiff ℝ ∞ D:=det_smooth_of_matrix (actualFullMinor_contDiff_dot _ _ _ _ _ _)
  have hDB:ContDiff ℝ ∞ (D∘B):=hD.comp B.contDiff
  have hj:=actualFullMinor_mixed_jet_dot e δj ηj δk ηk pick hδ hη hn
  have hb : (fun u=>(actualFullMinorDot e δj ηj δk ηk pick
      (actualLoopBaseDot δj ηj δk ηk pick u)).det) = D ∘ B := by
    funext u
    dsimp only [Function.comp_apply, B, D,actualLoopBaseLinear_apply_dot]
  rw [hb] at hj
  rw [differentials_ordered_dot (D∘B) hDB,orderedDirectionJet_iteratedFDeriv_dot _ hDB] at hj
  change 1≤|iteratedFDeriv ℝ n (D∘B) 0 (fun i=>l.get i)| at hj
  rw [B.iteratedFDeriv_comp_right hD 0 (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply,
    map_zero] at hj
  have hB (i:Fin n):‖B (l.get i)‖≤1:=
    (actualLoopBase_norm_dot δj ηj δk ηk pick _).trans
      (loopJetDirections_norm_dot r (List.finRange 5) _ (List.get_mem _ _))
  have hN:n≤10:=by
    exact (loopJetDirections_length_le_dot r (List.finRange 5) (fun j=>jetOrder_le_two (pick j))).trans
      (by simp)
  refine ⟨n,hN,hj.trans ?_⟩
  rw [←Real.norm_eq_abs]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _=>norm_nonneg _) (fun i _=>hB i))

#print axioms orderedDirectionJet_iteratedFDeriv_dot
#print axioms line_iteratedDeriv_ordered_dot
#print axioms differentials_ordered_dot
#print axioms actualFullMinor_det_nonzero_jet_dot
end WignerPaperISteinStreet
