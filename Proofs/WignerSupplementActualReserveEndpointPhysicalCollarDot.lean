module
public import WignerSupplementOneParameterActualCanonicalPhysicalWordRightColumnDot
public import WignerSupplementOneParameterActualReserveMotionBodyDot
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology ContDiff BigOperators

/-- Two actual physical times of the varying reserve factor,
the frozen outside-suffix clocks, and independent inner-word
clocks. The norm is the ordinary finite max product norm. -/
abbrev OneParamReservePhysicalLeafTimesDot (L N : ℕ) :=
  (ℝ×ℝ)×((Fin L→ℝ)×(Fin N→ℝ))

/-- Literal actual reserve motion as a finite original line-word
expression in its physical leaf times. -/
def oneParamReserveMotionWordExprDot {G X : Type*} [Group G] {L N : ℕ}
    (g : X→ℝ→G) (b : Bool) (bB : Fin L→Bool)
    (z : X×OneParamReservePhysicalLeafTimesDot L N) : G :=
  let B := oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bB) (z.1,z.2.2.1)
  let A₀ := oneParamSignedLineFactorDot (g z.1) (b,z.2.1.1)
  let A₁ := oneParamSignedLineFactorDot (g z.1) (b,z.2.1.2)
  B⁻¹*(A₀⁻¹*A₁)*B

def oneParamReserveInnerWordExprDot {G X : Type*} [Group G] {L N : ℕ}
    (g : X→ℝ→G) (bW : Fin N→Bool)
    (z : X×OneParamReservePhysicalLeafTimesDot L N) : G :=
  oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bW) (z.1,z.2.2.2)

section Expr
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Pull back a genuine analytic group expression through identity
by an actual analytic real map, preserving both actual group
continuity and true chart analyticity. -/
theorem oneParamChartExpr_comp_analytic_dot {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : X→G} {f : Y→X} {y : Y}
    (h : OneParamChartAnalyticExprDot C a (f y)) (hf : AnalyticAt ℝ f y) :
    OneParamChartAnalyticExprDot C (a∘f) y :=
  ⟨h.identity,h.continuous_at.comp hf.continuousAt,h.analytic.comp hf⟩

end Expr

section Compact
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

/-- Both actual reserve and inner word expressions are analytic
chart expressions through the true identity at the common zero
physical leaf vector. All factors use the literal group law;
the frozen outside suffix and its inverse remain exact. -/
theorem oneParamReserveWordPair_expr_dot {L N : ℕ}
    (K : Set X) (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K)
    (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool) :
    OneParamChartAnalyticExprDot C (oneParamReserveMotionWordExprDot g b bB :
      (X×OneParamReservePhysicalLeafTimesDot L N)→G) (u,0) ∧
    OneParamChartAnalyticExprDot C (oneParamReserveInnerWordExprDot g bW :
      (X×OneParamReservePhysicalLeafTimesDot L N)→G) (u,0) := by
  let Z := OneParamReservePhysicalLeafTimesDot L N
  let Y := X×Z
  let PX := ContinuousLinearMap.fst ℝ X Z
  let PZ := ContinuousLinearMap.snd ℝ X Z
  let Pa := (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ((Fin L→ℝ)×(Fin N→ℝ))).comp PZ
  let Pb := (ContinuousLinearMap.snd ℝ (ℝ×ℝ) ((Fin L→ℝ)×(Fin N→ℝ))).comp PZ
  let P₀ : Y→L[ℝ](X×ℝ) := PX.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp Pa)
  let P₁ : Y→L[ℝ](X×ℝ) := PX.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp Pa)
  let PB : Y→L[ℝ](X×(Fin L→ℝ)) := PX.prod ((ContinuousLinearMap.fst ℝ (Fin L→ℝ) (Fin N→ℝ)).comp Pb)
  let PW : Y→L[ℝ](X×(Fin N→ℝ)) := PX.prod ((ContinuousLinearMap.snd ℝ (Fin L→ℝ) (Fin N→ℝ)).comp Pb)
  have hLine : OneParamChartAnalyticExprDot C (fun z : X×ℝ=>g z.1 z.2) (u,0) := by
    refine ⟨hg.identity u hu,?_,hg.analytic u hu⟩
    change Tendsto _ _ (𝓝 (g u 0))
    rw [hg.identity u hu]
    exact oneParamActualFamily_group_tendsto_dot C g K hg u hu
  have hSigned : OneParamChartAnalyticExprDot C (fun z : X×ℝ=>oneParamSignedLineFactorDot (g z.1) (b,z.2)) (u,0) := by
    cases b with
    | false => exact oneParamChartExpr_inv_dot C hLine
    | true => exact hLine
  have hP₀ : P₀ (u,(0:Z))=(u,0) := rfl
  have hP₁ : P₁ (u,(0:Z))=(u,0) := rfl
  have hPB : PB (u,(0:Z))=(u,0) := rfl
  have hPW : PW (u,(0:Z))=(u,0) := rfl
  have hA₀ : OneParamChartAnalyticExprDot C
      (fun z : Y=>oneParamSignedLineFactorDot (g z.1) (b,z.2.1.1)) (u,0) := by
    have h : OneParamChartAnalyticExprDot C
        (fun z : X×ℝ=>oneParamSignedLineFactorDot (g z.1) (b,z.2)) (P₀ (u,0)) := by
      rw [hP₀]
      exact hSigned
    exact oneParamChartExpr_comp_analytic_dot C h (P₀.analyticAt (u,0))
  have hA₁ : OneParamChartAnalyticExprDot C
      (fun z : Y=>oneParamSignedLineFactorDot (g z.1) (b,z.2.1.2)) (u,0) := by
    have h : OneParamChartAnalyticExprDot C
        (fun z : X×ℝ=>oneParamSignedLineFactorDot (g z.1) (b,z.2)) (P₁ (u,0)) := by
      rw [hP₁]
      exact hSigned
    exact oneParamChartExpr_comp_analytic_dot C h (P₁.analyticAt (u,0))
  have hB : OneParamChartAnalyticExprDot C
      (fun z : Y=>oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bB)
        (z.1,z.2.2.1)) (u,0) := by
    have h : OneParamChartAnalyticExprDot C (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bB))
        (PB (u,0)) := by
      rw [hPB]
      exact oneParamActualLineCoordinateWord_expr_dot C g K hg u hu _
    exact oneParamChartExpr_comp_analytic_dot C h (PB.analyticAt (u,0))
  have hW : OneParamChartAnalyticExprDot C
      (fun z : Y=>oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bW)
        (z.1,z.2.2.2)) (u,0) := by
    have h : OneParamChartAnalyticExprDot C (oneParamActualLineCoordinateWordDot g (oneParamCanonicalWordIndicesDot bW))
        (PW (u,0)) := by
      rw [hPW]
      exact oneParamActualLineCoordinateWord_expr_dot C g K hg u hu _
    exact oneParamChartExpr_comp_analytic_dot C h (PW.analyticAt (u,0))
  exact ⟨oneParamChartExpr_mul_dot C
    (oneParamChartExpr_mul_dot C (oneParamChartExpr_inv_dot C hB)
      (oneParamChartExpr_mul_dot C (oneParamChartExpr_inv_dot C hA₀) hA₁)) hB,hW⟩

/-- A single actual compact physical leaf collar before *all*
positive/inverse sign patterns at the fixed outside/inner lengths.
The reserve expression, including its inverse suffix and two actual
factor clocks, and the entire inner word satisfy true local
endpoint/insertion chart data. Lengths can be fixed by an actual
finite word sample certificate before choosing the small radius
and mesh. This is only chart regularity, also for arbitrary
finite-dimensional compact parameter X. -/
theorem oneParamReserveWordPair_compact_collar_dot (L N : ℕ) (K : Set X)
    (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ r : ℝ,0<r ∧ ∀ u∈K,∀ y : OneParamReservePhysicalLeafTimesDot L N,‖y‖≤r→
      ∀ (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (u,y) := by
  classical
  apply oneParamCompactNormedTube_dot K hK (fun z : X×OneParamReservePhysicalLeafTimesDot L N=>
    ∀ (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) z)
  intro u hu
  let I := Bool×((Fin L→Bool)×(Fin N→Bool))
  have h : ∀ᶠ z in 𝓝 (u,(0:OneParamReservePhysicalLeafTimesDot L N)),∀ i∈(Finset.univ:Finset I),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g i.1 i.2.1)
        (oneParamReserveInnerWordExprDot g i.2.2) z := by
    apply (Filter.eventually_all_finset Finset.univ).mpr
    intro i _
    obtain ⟨ha,hb⟩ := oneParamReserveWordPair_expr_dot C g K hg u hu i.1 i.2.1 i.2.2
    exact oneParamActualEndpointPair_eventually_dot C ha hb
  exact h.mono (fun z hz b bB bW=>hz (b,(bB,bW)) (Finset.mem_univ _))

end Compact

/-- True physical leaf-time interpolation in the actual reserve
endpoint. Both frozen suffix and inner-word clocks are included;
the reserve clock is exactly δ*ρ*(s*t), and A0 is the actual
zero clock. -/
def oneParamMovingPhysicalLeafTimesDot {L N : ℕ} (δ ρ t : ℝ)
    (yB : Fin L→ℝ) (d : Fin N→ℝ) (s : ℝ) (x : Fin N→ℝ) :
    OneParamReservePhysicalLeafTimesDot L N :=
  ((0,δ*(ρ*(s*t))),((fun i=>δ*yB i),(fun i=>δ*(d i*x i))))

/-- The actual leaf-time map is genuinely analytic in the reserve
time and independent inner-word coordinates, with every scale
and frozen outside coordinate held fixed. -/
theorem oneParamMovingPhysicalLeafTimes_analytic_dot {L N : ℕ} (δ ρ t : ℝ)
    (yB : Fin L→ℝ) (d : Fin N→ℝ) (z : ℝ×(Fin N→ℝ)) :
    AnalyticAt ℝ (fun q : ℝ×(Fin N→ℝ)=>oneParamMovingPhysicalLeafTimesDot δ ρ t yB d q.1 q.2) z := by
  let P : (ℝ×(Fin N→ℝ))→L[ℝ](Fin N→ℝ) :=
    δ • ((oneParamCanonicalScaleMapDot d).comp (ContinuousLinearMap.snd ℝ ℝ (Fin N→ℝ)))
  have hS := (ContinuousLinearMap.fst ℝ ℝ (Fin N→ℝ)).analyticAt z
  have hA : AnalyticAt ℝ (fun q : ℝ×(Fin N→ℝ)=>δ*(ρ*(q.1*t))) z :=
    analyticAt_const.mul (analyticAt_const.mul (hS.mul analyticAt_const))
  have hW : AnalyticAt ℝ (fun q : ℝ×(Fin N→ℝ)=>fun i=>δ*(d i*q.2 i)) z := P.analyticAt z
  exact (analyticAt_const.prod hA).prod (analyticAt_const.prod hW)

/-- Explicit common small-clock bound. The reserve interpolation,
frozen suffix, and all independent inner clocks lie in the same
physical leaf collar for an open enlargement of the final cube.
The coarse scale is at most one; no ambient rank enters. -/
theorem oneParamMovingPhysicalLeafTimes_norm_le_dot {L N : ℕ} (δ ρ t τ : ℝ)
    (hτ : 0≤τ) (hδ : δ∈Icc (0:ℝ) 1) (ht : |ρ*t|≤τ)
    (yB : Fin L→ℝ) (hyB : ‖yB‖≤τ) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) τ)
    (s : ℝ) (hs : |s|≤2) (x : Fin N→ℝ) (hx : ‖x‖≤2) :
    ‖oneParamMovingPhysicalLeafTimesDot δ ρ t yB d s x‖≤2*τ := by
  have hFine : |ρ*(s*t)|≤2*τ := by
    rw [show ρ*(s*t)=s*(ρ*t) by ring,abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) (by norm_num)
  have hA : ‖δ*(ρ*(s*t))‖≤2*τ := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ.2).trans hFine
  have hB : ‖(fun i=>δ*yB i : Fin L→ℝ)‖≤2*τ := by
    change ‖δ • yB‖≤2*τ
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ.2).trans (hyB.trans (by linarith))
  have hW : ‖(fun i=>δ*(d i*x i) : Fin N→ℝ)‖≤2*τ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      ‖δ*(d i*x i)‖=δ*(d i*‖x i‖) := by rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg hδ.1,
        Real.norm_eq_abs,abs_of_nonneg (hd i).1]
      _≤d i*‖x i‖ := mul_le_of_le_one_left (mul_nonneg (hd i).1 (norm_nonneg _)) hδ.2
      _≤τ*2 := mul_le_mul (hd i).2 ((norm_le_pi_norm x i).trans hx) (norm_nonneg _) hτ
      _=2*τ := mul_comm _ _
  change max (max ‖(0:ℝ)‖ ‖δ*(ρ*(s*t))‖)
      (max ‖(fun i=>δ*yB i : Fin L→ℝ)‖ ‖(fun i=>δ*(d i*x i) : Fin N→ℝ)‖)≤2*τ
  rw [norm_zero]
  exact max_le (max_le (by positivity) hA) (max_le hB hW)

/-- Exact physical time scaling in any actual signed line word,
without changing its literal order and inverse signs. -/
theorem oneParamActualCoordinateWord_scaleEval_dot {G X : Type*} [Group G] {N : ℕ}
    (g : X→ℝ→G) (u : X) (δ : ℝ) (w : List (Bool×Fin N)) (x : Fin N→ℝ) :
    oneParamActualLineCoordinateWordDot g w (u,fun i=>δ*x i) =
      oneParamSignedLineWordDot (fun t=>g u (δ*t)) (oneParamCoordinateWordTimesDot w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change oneParamSignedLineFactorDot (g u) (a.1,δ*x a.2)*
        oneParamActualLineCoordinateWordDot g w (u,fun i=>δ*x i) =
      oneParamSignedLineFactorDot (fun t=>g u (δ*t)) (a.1,x a.2)*
        oneParamSignedLineWordDot (fun t=>g u (δ*t)) (oneParamCoordinateWordTimesDot w x)
    simp only [ih,oneParamSignedLineFactorDot]

/-- The abstract reserve expression evaluated at its actual leaf
map is exactly the physical reserve motion. -/
theorem oneParamReserveMotionWord_physical_dot {G X : Type*} [Group G] {L N : ℕ}
    (g : X→ℝ→G) (u : X) (δ ρ t : ℝ) (yB : Fin L→ℝ) (d : Fin N→ℝ)
    (b : Bool) (bB : Fin L→Bool) (s : ℝ) (x : Fin N→ℝ) :
    let h := fun q : ℝ=>g u (δ*q)
    let B := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    oneParamReserveMotionWordExprDot g b bB (u,oneParamMovingPhysicalLeafTimesDot δ ρ t yB d s x) =
      oneParamActualReserveMotionDot a B t s := by
  unfold oneParamReserveMotionWordExprDot oneParamMovingPhysicalLeafTimesDot
  dsimp only
  rw [oneParamActualCoordinateWord_scaleEval_dot]
  simp only [oneParamActualReserveMotionDot,oneParamSignedLineFactorDot,mul_zero]

theorem oneParamReserveInnerWord_physical_dot {G X : Type*} [Group G] {L N : ℕ}
    (g : X→ℝ→G) (u : X) (δ ρ t : ℝ) (yB : Fin L→ℝ) (d : Fin N→ℝ)
    (bW : Fin N→Bool) (s : ℝ) (x : Fin N→ℝ) :
    oneParamReserveInnerWordExprDot g bW (u,oneParamMovingPhysicalLeafTimesDot δ ρ t yB d s x) =
      oneParamCanonicalPhysicalWordDot (fun q=>g u (δ*q)) bW d x :=
  oneParamActualCoordinateWord_scaleEval_dot g u δ (oneParamCanonicalWordIndicesDot bW)
    (oneParamCanonicalScaleMapDot d x)

section Moving
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

/-- Discharge actual local chart, insertion, and whole endpoint
analyticity for the true reserve motion and true inner word,
on the open enlargement of the actual time×coordinate cube.
The compact collar is from the literal word family above, and
the true leaf interpolation is the analytic pullback; no
faithful representation or artificial chart extension is used. -/
theorem oneParamActualReserveEndpoint_pairAt_dot {L N : ℕ} {K : Set X}
    {R : ℝ}
    (hCollar : ∀ u∈K,∀ y : OneParamReservePhysicalLeafTimesDot L N,‖y‖≤R→
      ∀ (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (u,y))
    (u : X) (hu : u∈K) (δ ρ t τ : ℝ) (hτ : 0≤τ) (hδ : δ∈Icc (0:ℝ) 1)
    (hR : 2*τ≤R) (ht : |ρ*t|≤τ)
    (yB : Fin L→ℝ) (hyB : ‖yB‖≤τ) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) τ)
    (b : Bool) (bB : Fin L→Bool) (bW : Fin N→Bool)
    (s : ℝ) (hs : |s|≤2) (x : Fin N→ℝ) (hx : ‖x‖≤2) :
    let h := fun q : ℝ=>g u (δ*q)
    let B := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
    let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
    let M := oneParamActualReserveMotionDot a B t
    let W := oneParamCanonicalPhysicalWordDot h bW d
    OneParamActualEndpointPairAtDot C (fun z : ℝ×(Fin N→ℝ)=>M z.1) (fun z=>W z.2) (s,x) := by
  let f := fun z : ℝ×(Fin N→ℝ)=>
    (u,oneParamMovingPhysicalLeafTimesDot δ ρ t yB d z.1 z.2)
  let h := fun q : ℝ=>g u (δ*q)
  let B := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
  let a := fun y : ℝ=>oneParamSignedLineFactorDot h (b,ρ*y)
  let M := oneParamActualReserveMotionDot a B t
  let W := oneParamCanonicalPhysicalWordDot h bW d
  have hf : AnalyticAt ℝ f (s,x) := analyticAt_const.prod
    (oneParamMovingPhysicalLeafTimes_analytic_dot δ ρ t yB d (s,x))
  have hNorm := (oneParamMovingPhysicalLeafTimes_norm_le_dot δ ρ t τ hτ hδ ht yB hyB d hd s hs x hx).trans hR
  have hData := hCollar u hu _ hNorm b bB bW
  have hPair := oneParamActualEndpointPairAt_comp_dot C (f:=f) (y:=(s,x)) hData hf
  have hM : oneParamReserveMotionWordExprDot g b bB ∘ f =
      fun z : ℝ×(Fin N→ℝ)=>M z.1 := by
    funext z
    exact oneParamReserveMotionWord_physical_dot g u δ ρ t yB d b bB z.1 z.2
  have hW : oneParamReserveInnerWordExprDot g bW ∘ f =
      fun z : ℝ×(Fin N→ℝ)=>W z.2 := by
    funext z
    exact oneParamReserveInnerWord_physical_dot g u δ ρ t yB d bW z.1 z.2
  rw [hM,hW] at hPair
  exact hPair

end Moving

#check OneParamReservePhysicalLeafTimesDot
#print axioms OneParamReservePhysicalLeafTimesDot
#check oneParamReserveMotionWordExprDot
#print axioms oneParamReserveMotionWordExprDot
#check oneParamReserveInnerWordExprDot
#print axioms oneParamReserveInnerWordExprDot
#check oneParamChartExpr_comp_analytic_dot
#print axioms oneParamChartExpr_comp_analytic_dot
#check oneParamReserveWordPair_expr_dot
#print axioms oneParamReserveWordPair_expr_dot
#check oneParamReserveWordPair_compact_collar_dot
#print axioms oneParamReserveWordPair_compact_collar_dot
#check oneParamMovingPhysicalLeafTimesDot
#print axioms oneParamMovingPhysicalLeafTimesDot
#check oneParamMovingPhysicalLeafTimes_analytic_dot
#print axioms oneParamMovingPhysicalLeafTimes_analytic_dot
#check oneParamMovingPhysicalLeafTimes_norm_le_dot
#print axioms oneParamMovingPhysicalLeafTimes_norm_le_dot
#check oneParamActualCoordinateWord_scaleEval_dot
#print axioms oneParamActualCoordinateWord_scaleEval_dot
#check oneParamReserveMotionWord_physical_dot
#print axioms oneParamReserveMotionWord_physical_dot
#check oneParamReserveInnerWord_physical_dot
#print axioms oneParamReserveInnerWord_physical_dot
#check oneParamActualReserveEndpoint_pairAt_dot
#print axioms oneParamActualReserveEndpoint_pairAt_dot

end Wigner.Supplement51.Parametric
