module
public import WignerSteinStreetLoopJetsDot
public import Mathlib.Data.List.FinRange
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! Finite type of the actual five independent loop tangents, uniformly
in the adapted max-volume coordinates. Determinant differentiation
uses the independence of the five auxiliary parameters, rather than
assuming a nonvanishing Jacobian for an unspecified map. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem iteratedDeriv_clm
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] H) {f : ℝ → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => L (f t)) x = L (iteratedDeriv n f x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hEq : iteratedDeriv n (fun t => L (f t)) = fun t => L (iteratedDeriv n f t) :=
      funext ih
    rw [iteratedDeriv_succ,iteratedDeriv_succ,hEq]
    have hd := hf.differentiable_iteratedDeriv n (by simp) x
    exact (L.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

theorem tangentLoop_smooth (e δ η : ℝ) (i : GI) :
    ContDiff ℝ ∞ (fun u => tangent (fun s => tangentLoop e δ η i s u)) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun _ : ℝ => tangent (pureX e δ))
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun _ : ℝ => tangent (pureY e η))
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun u=>tangent (fun s=>thirdXLoop e δ s u))
    rw [show (fun u=>tangent (fun s=>thirdXLoop e δ s u))=
      (fun u=>tcoef δ u • scaledGen e δ η 2) by
        funext u; exact thirdX_tangent e δ η u]
    exact (tcoef_smooth δ).smul contDiff_const
  · change ContDiff ℝ ∞ (fun u=>tangent (fun s=>thirdYLoop e η s u))
    rw [show (fun u=>tangent (fun s=>thirdYLoop e η s u))=
      (fun u=>tcoef η u • scaledGen e δ η 3) by
        funext u; exact thirdY_tangent e δ η u]
    exact (tcoef_smooth η).smul contDiff_const
  · change ContDiff ℝ ∞ (fun u=>tangent (fun s=>loopYX e δ η s u))
    rw [show (fun u=>tangent (fun s=>loopYX e δ η s u))=
      (fun u=>-(lcoef η u) • scaledGen e δ η 4-qcoef η u • scaledGen e δ η 5) by
        funext u; rw [loopYX_tangent]; unfold lcoef qcoef; module]
    exact (((lcoef_smooth η).neg).smul contDiff_const).sub
      ((qcoef_smooth η).smul contDiff_const)
  · change ContDiff ℝ ∞ (fun u=>tangent (fun s=>loopYX e δ η s u))
    rw [show (fun u=>tangent (fun s=>loopYX e δ η s u))=
      (fun u=>-(lcoef η u) • scaledGen e δ η 4-qcoef η u • scaledGen e δ η 5) by
        funext u; rw [loopYX_tangent]; unfold lcoef qcoef; module]
    exact (((lcoef_smooth η).neg).smul contDiff_const).sub
      ((qcoef_smooth η).smul contDiff_const)
  · change ContDiff ℝ ∞ (fun u=>tangent (fun s=>loopXY e δ η s u))
    rw [show (fun u=>tangent (fun s=>loopXY e δ η s u))=
      (fun u=>lcoef δ u • scaledGen e δ η 4-qcoef δ u • scaledGen e δ η 6) by
        funext u; rw [loopXY_tangent]; unfold lcoef qcoef; module]
    exact ((lcoef_smooth δ).smul contDiff_const).sub
      ((qcoef_smooth δ).smul contDiff_const)

def columns (f : Fin 5 → ℝ → V5) (z : V5) : M5 :=
  Matrix.of fun i j => f j (z j) i

def columnDeriv (r : ℕ) (j : Fin 5) (f : Fin 5 → ℝ → V5) : Fin 5 → ℝ → V5 :=
  Function.update f j (iteratedDeriv r (f j))

def coordDeriv (r : ℕ) (j : Fin 5) (F : V5 → ℝ) (z : V5) : ℝ :=
  iteratedDeriv r (fun s => F (Function.update z j s)) (z j)

theorem columns_update (f : Fin 5 → ℝ → V5) (z : V5) (j : Fin 5) (s : ℝ) :
    columns f (Function.update z j s) = (columns f z).updateCol j (f j s) := by
  ext i k
  by_cases hk : k = j
  · subst k
    simp [columns]
  · simp [columns,Matrix.updateCol_ne hk,Function.update_of_ne hk]

theorem columns_deriv_update (f : Fin 5 → ℝ → V5) (z : V5) (j : Fin 5) (r : ℕ) :
    columns (columnDeriv r j f) z =
      (columns f z).updateCol j (iteratedDeriv r (f j) (z j)) := by
  ext i k
  by_cases hk : k = j
  · subst k
    simp [columns,columnDeriv]
  · simp [columns,columnDeriv,Matrix.updateCol_ne hk,Function.update_of_ne hk]

def detColMap (F : M5) (j : Fin 5) : V5 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj j).comp (Matrix.cramer F))

theorem detColMap_apply (F : M5) (j : Fin 5) (v : V5) :
    detColMap F j v = (F.updateCol j v).det := by
  simp [detColMap,Matrix.cramer_apply]

theorem det_coordinate_derivative (f : Fin 5 → ℝ → V5) (j : Fin 5) (r : ℕ)
    (hf : ContDiff ℝ ∞ (f j)) :
    coordDeriv r j (fun z => (columns f z).det) =
      fun z => (columns (columnDeriv r j f) z).det := by
  funext z
  unfold coordDeriv
  simp_rw [columns_update,←detColMap_apply]
  rw [iteratedDeriv_clm (detColMap (columns f z) j) hf]
  rw [detColMap_apply,columns_deriv_update]

def differentials (r : Fin 5 → ℕ) (js : List (Fin 5)) (F : V5 → ℝ) : V5 → ℝ :=
  js.foldl (fun G j => coordDeriv (r j) j G) F

theorem differentials_cons_dot (r : Fin 5 → ℕ) (j : Fin 5) (js : List (Fin 5)) (F : V5 → ℝ) :
    differentials r (j::js) F = differentials r js (coordDeriv (r j) j F) := rfl

def differentiatedColumns (r : Fin 5 → ℕ) (js : List (Fin 5))
    (f : Fin 5 → ℝ → V5) (i : Fin 5) : ℝ → V5 :=
  if i ∈ js then iteratedDeriv (r i) (f i) else f i

theorem mixed_det_derivative (r : Fin 5 → ℕ) (js : List (Fin 5))
    (hn : js.Nodup) (f : Fin 5 → ℝ → V5)
    (hf : ∀ i ∈ js, ContDiff ℝ ∞ (f i)) :
    differentials r js (fun z => (columns f z).det) =
      fun z => (columns (differentiatedColumns r js f) z).det := by
  induction js generalizing f with
  | nil =>
    have he : differentiatedColumns r [] f=f := by
      funext i
      simp [differentiatedColumns]
    rw [he]
    rfl
  | cons j js ih =>
    have hj := List.nodup_cons.mp hn
    rw [differentials_cons_dot]
    rw [det_coordinate_derivative f j (r j) (hf j (by simp))]
    have hsm (i : Fin 5) (hi : i∈js) : ContDiff ℝ ∞ (columnDeriv (r j) j f i) := by
      have hij : i≠j := fun h=>hj.1 (h ▸ hi)
      simpa [columnDeriv,Function.update_of_ne hij] using hf i (by simp [hi])
    rw [ih hj.2 (columnDeriv (r j) j f) hsm]
    have he : differentiatedColumns r js (columnDeriv (r j) j f)=
        differentiatedColumns r (j::js) f := by
      funext i
      by_cases hi : i=j
      · subst i
        simp [differentiatedColumns,columnDeriv,hj.1]
      · by_cases hjs : i∈js
        · simp [differentiatedColumns,columnDeriv,hi,hjs]
        · simp [differentiatedColumns,columnDeriv,hi,hjs]
    rw [he]

theorem frameCoord_basis (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) (i : Fin 5) :
    frameCoords e δ η pick (scaledGen e δ η (pick i)) = Pi.single i 1 := by
  let F := frameMatrix e δ η pick
  have hcol : F *ᵥ Pi.single i 1 = coord (scaledGen e δ η (pick i)) := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [frameCoords_apply,←hcol,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]

def tangentColumn (e δ η : ℝ) (pick : Fin 5 → GI) (i : Fin 5) (u : ℝ) : V5 :=
  frameCoords e δ η pick (tangent (fun s => tangentLoop e δ η (pick i) s u))

theorem tangentColumn_smooth (e δ η : ℝ) (pick : Fin 5 → GI) (i : Fin 5) :
    ContDiff ℝ ∞ (tangentColumn e δ η pick i) := by
  let L := LinearMap.toContinuousLinearMap (frameCoords e δ η pick)
  exact L.contDiff.comp (tangentLoop_smooth e δ η (pick i))

set_option backward.isDefEq.respectTransparency false in
theorem tangentColumn_jet (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) (i : Fin 5) :
    iteratedDeriv (jetOrder (pick i)) (tangentColumn e δ η pick i) 0 =
      jetFactor (pick i) • Pi.single i 1 := by
  let L := LinearMap.toContinuousLinearMap (frameCoords e δ η pick)
  unfold tangentColumn
  change iteratedDeriv _ (fun u => L (tangent (fun s =>
    tangentLoop e δ η (pick i) s u))) 0 = _
  calc
    _=L (iteratedDeriv (jetOrder (pick i))
        (fun u=>tangent (fun s=>tangentLoop e δ η (pick i) s u)) 0) :=
      iteratedDeriv_clm L (tangentLoop_smooth e δ η (pick i)) _ _
    _=L (jetFactor (pick i) • scaledGen e δ η (pick i)) :=
      congrArg L (tangentLoop_jet e δ η (pick i))
    _=jetFactor (pick i) • L (scaledGen e δ η (pick i)) :=
      map_smul L _ _
    _=_ := congrArg (fun x : V5=>jetFactor (pick i) • x) (frameCoord_basis e δ η pick hn i)

/-- Nonvanishing mixed determinant jet of the actual five independent
loop tangent functions. Its absolute size is at least one, in every
scaled invertible selected frame, with total order at most ten. -/
theorem tangentDet_jet (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) :
    differentials (fun i => jetOrder (pick i)) (List.finRange 5)
      (fun z => (columns (tangentColumn e δ η pick) z).det) 0 =
      ∏ i : Fin 5, jetFactor (pick i) := by
  rw [mixed_det_derivative _ _ (List.nodup_finRange 5) _
    (fun i _ => tangentColumn_smooth e δ η pick i)]
  have hm : columns
      (differentiatedColumns (fun i => jetOrder (pick i)) (List.finRange 5)
        (tangentColumn e δ η pick)) 0 =
      Matrix.diagonal (fun i => jetFactor (pick i)) := by
    ext i j
    calc
      _=(iteratedDeriv (jetOrder (pick j)) (tangentColumn e δ η pick j) 0) i := by
        simp [columns,differentiatedColumns]
      _=(jetFactor (pick j) • Pi.single j (1:ℝ) : V5) i :=
        congrArg (fun v : V5=>v i) (tangentColumn_jet e δ η pick hn j)
      _=_ := by
        by_cases h : i=j
        · subst i; simp
        · simp [h]
  change (columns
      (differentiatedColumns (fun i => jetOrder (pick i)) (List.finRange 5)
        (tangentColumn e δ η pick)) 0).det=_
  rw [hm,Matrix.det_diagonal]

theorem tangentDet_jet_lower (e δ η : ℝ) (pick : Fin 5 → GI)
    (hn : (frameMatrix e δ η pick).det ≠ 0) :
    1 ≤ |differentials (fun i => jetOrder (pick i)) (List.finRange 5)
      (fun z => (columns (tangentColumn e δ η pick) z).det) 0| := by
  rw [tangentDet_jet e δ η pick hn,Finset.abs_prod]
  exact Finset.one_le_prod₀ (fun i _ => jetFactor_abs (pick i))

theorem tangentDet_jet_degree (pick : Fin 5 → GI) :
    ∑ i : Fin 5, jetOrder (pick i) ≤ 10 := by
  calc
    _ ≤ ∑ _ : Fin 5, 2 := Finset.sum_le_sum fun i _ => jetOrder_le_two (pick i)
    _ = 10 := by simp

#print axioms iteratedDeriv_clm
#print axioms tangentLoop_smooth
#print axioms columns_update
#print axioms det_coordinate_derivative
#print axioms mixed_det_derivative
#print axioms frameCoord_basis
#print axioms tangentColumn_jet
#print axioms tangentDet_jet
#print axioms tangentDet_jet_lower
#print axioms tangentDet_jet_degree

end WignerPaperISteinStreet
end
