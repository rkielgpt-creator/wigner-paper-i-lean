module
public import WignerSupplementGeneralRectangularFirstJetCostsDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Thin cutoff and compact first-jet receiver for an already
constructed analytic rectangular word family. The local analytic
columns agree with the global smooth extension on a neighborhood
of the exact support cube, and hence so do the true derivatives.
Uniform constants come only from compact value and first-line-jet
continuity and the finite list of coordinate directions. No new
rank, finite-type result or moving-word realization is asserted. -/
noncomputable section
namespace WignerPaperISteinStreet
open Set Metric Matrix Filter
open scoped Topology BigOperators ContDiff

section Bump
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A single genuine smooth bump has plateau on an open
neighborhood of a positive closed ball and support in an arbitrary
open neighborhood of that ball. This uses the actual norm and
works for the finite products of scalar word parameters. -/
theorem generalRectangularCube_bump_dot (R : ℝ) (hR : 0<R) (U : Set E)
    (hU : IsOpen U) (hSU : closedBall (0:E) R⊆U) :
    ∃ b : ContDiffBump (0:E), R<b.rIn ∧ closedBall (0:E) b.rOut⊆U := by
  obtain ⟨δ,hδ,hthick⟩ :=
    (isCompact_closedBall (0:E) R).exists_cthickening_subset_open hU hSU
  let d := R+δ/2
  have hd : 0<d := by dsimp [d]; positivity
  let b : ContDiffBump (0:E) :=
    { rIn := R+δ/4
      rOut := d
      rIn_pos := by positivity
      rIn_lt_rOut := by dsimp [d]; linarith }
  refine ⟨b,by dsimp [b]; linarith,?_⟩
  intro x hx
  have hxD : ‖x‖≤d := by
    simpa only [b,Metric.mem_closedBall,dist_zero_right] using hx
  let y : E := (R/d)•x
  have hRd : 0≤R/d := div_nonneg hR.le hd.le
  have hy : y∈closedBall (0:E) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(R/d)•x‖≤R
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hRd]
    calc
      _ ≤ (R/d)*d := mul_le_mul_of_nonneg_left hxD hRd
      _ = R := div_mul_cancel₀ _ hd.ne'
  have h1 : 0≤1-R/d := sub_nonneg.mpr ((div_le_one hd).2 (by dsimp [d]; linarith))
  have hxNear : x∈closedBall y δ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have he : x-y=(1-R/d)•x := by simp only [y,sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg h1]
    calc
      _ ≤ (1-R/d)*d := mul_le_mul_of_nonneg_left hxD h1
      _ = d-R := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']
      _ ≤ δ := by dsimp [d]; linarith
  exact hthick (closedBall_subset_cthickening hy δ hxNear)

/-- On the actual cube, multiplication by the chosen cutoff
is equality of germs, not just equality of function values. -/
theorem generalRectangularCube_cutoff_germ_dot {R : ℝ} {b : ContDiffBump (0:E)}
    (hRin : R<b.rIn) (x : E) (hx : x∈closedBall (0:E) R) (f : E→ℝ) :
    (fun y=>b y*f y)=ᶠ[𝓝 x]f := by
  have hxBall : x∈ball (0:E) b.rIn := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hRin
  filter_upwards [isOpen_ball.mem_nhds hxBall] with y hy
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

/-- Extend one actual local analytic entry by a genuine cutoff.
The outside germ is zero wherever local analyticity is unavailable. -/
theorem generalRectangularCube_cutoff_smooth_dot {b : ContDiffBump (0:E)}
    {U : Set E} (hCover : closedBall (0:E) b.rOut⊆U)
    (f : E→ℝ) (hf : AnalyticOnNhd ℝ f U) :
    ContDiff ℝ 1 (fun y=>b y*f y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈U
  · exact b.contDiffAt.mul (hf x hx).contDiffAt
  · have hxC : x∈(closedBall (0:E) b.rOut)ᶜ := fun hy=>hx (hCover hy)
    have hzero : (fun y=>b y*f y)=ᶠ[𝓝 x](fun _=> (0:ℝ)) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxC] with y hy
      have hy' : ¬ dist y (0:E)≤b.rOut := fun hd=>hy hd
      rw [b.zero_of_le_dist (lt_of_not_ge hy').le,zero_mul]
    exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E=>(0:ℝ)) x).congr_of_eventuallyEq hzero

end Bump

section FirstJets
variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A true first line derivative of a differentiable entry
is exactly its Fréchet derivative in the fixed direction. -/
theorem generalRectangularFirstLine_eq_dot (f : E→ℝ) (x v : E)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ=>f (x+t•v)) 0=fderiv ℝ f x v := by
  have hline : HasDerivAt (fun t : ℝ=>x+t•v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp) :
    HasDerivAt (fun t : ℝ=>f (x+t•v)) (fderiv ℝ f x v) 0).deriv

/-- This is the exact entry data of the uniform rectangular
regularizer. The compact parameter set need not be a set of groups.
Only actual local analytic entries and joint value/line derivative
continuity on its compact support fiber are used. Directions are
the fixed finite directions of the actual word. The extension also
agrees, including Fréchet derivatives, on the entire cube, so the
actual Gram, moving reconstruction and sampled rank are unchanged. -/
theorem generalRectangularLocalAnalyticColumns_extend_dot {n k : ℕ}
    (W : P→E→Matrix (Fin n) (Fin k) ℝ) (A : Set P) (U : Set E)
    (R : ℝ) (hR : 0<R) (hA : IsCompact A) (hU : IsOpen U)
    (hSU : closedBall (0:E) R⊆U) (v : Fin k→E)
    (hAnalytic : ∀ p∈A,∀ a b,AnalyticOnNhd ℝ (fun x=>W p x a b) U)
    (hValue : ∀ a b,ContinuousOn (fun z : P×E=>W z.1 z.2 a b) (A×ˢclosedBall (0:E) R))
    (hLine : ∀ a b j,ContinuousOn (fun z : P×E=>
      deriv (fun t : ℝ=>W z.1 (z.2+t•v j) a b) 0) (A×ˢclosedBall (0:E) R)) :
    ∃ W' : P→E→Matrix (Fin n) (Fin k) ℝ, ∃ B : ℝ,0≤B ∧
      (∀ p a b,ContDiff ℝ 1 (fun x=>W' p x a b)) ∧
      (∀ p∈A,∀ x∈closedBall (0:E) R,W' p x=W p x) ∧
      (∀ p∈A,∀ x∈closedBall (0:E) R,∀ a b,
        fderiv ℝ (fun y=>W' p y a b) x=fderiv ℝ (fun y=>W p y a b) x) ∧
      (∀ p∈A,∀ x∈closedBall (0:E) R,∀ a b,|W' p x a b|≤B) ∧
      (∀ p∈A,∀ x∈closedBall (0:E) R,∀ a b j,
        |fderiv ℝ (fun y=>W' p y a b) x (v j)|≤B) := by
  classical
  obtain ⟨b,hRin,hCover⟩ := generalRectangularCube_bump_dot R hR U hU hSU
  let W' : P→E→Matrix (Fin n) (Fin k) ℝ := fun p x a c =>
    if p∈A then b x*W p x a c else 0
  have hSmooth : ∀ p a c,ContDiff ℝ 1 (fun x=>W' p x a c) := by
    intro p a c
    by_cases hp : p∈A
    · simpa only [W',ite_eq_left hp] using
        generalRectangularCube_cutoff_smooth_dot hCover (fun x=>W p x a c) (hAnalytic p hp a c)
    · simpa only [W',ite_eq_right hp] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : E=>(0:ℝ)))
  have hGerm (p : P) (hp : p∈A) (x : E) (hx : x∈closedBall (0:E) R) (a : Fin n) (c : Fin k) :
      (fun y=>W' p y a c)=ᶠ[𝓝 x](fun y=>W p y a c) := by
    simpa only [W',ite_eq_left hp] using
      generalRectangularCube_cutoff_germ_dot hRin x hx (fun y=>W p y a c)
  have hEq (p : P) (hp : p∈A) (x : E) (hx : x∈closedBall (0:E) R) : W' p x=W p x := by
    ext a c
    exact (hGerm p hp x hx a c).self_of_nhds
  have hDer (p : P) (hp : p∈A) (x : E) (hx : x∈closedBall (0:E) R) (a : Fin n) (c : Fin k) :
      fderiv ℝ (fun y=>W' p y a c) x=fderiv ℝ (fun y=>W p y a c) x :=
    (hGerm p hp x hx a c).fderiv_eq
  let K := A×ˢclosedBall (0:E) R
  have hK : IsCompact K := hA.prod (isCompact_closedBall _ _)
  have hBound0 (a : Fin n) (c : Fin k) :
      ∃ C : ℝ,∀ p∈A,∀ x∈closedBall (0:E) R,|W p x a c|≤C := by
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn (hValue a c).abs).bddAbove
    exact ⟨C,fun p hp x hx=>hC (mem_image_of_mem _ (show (p,x)∈K from ⟨hp,hx⟩))⟩
  have hBound1 (a : Fin n) (c j : Fin k) :
      ∃ C : ℝ,∀ p∈A,∀ x∈closedBall (0:E) R,
        |deriv (fun t : ℝ=>W p (x+t•v j) a c) 0|≤C := by
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn (hLine a c j).abs).bddAbove
    exact ⟨C,fun p hp x hx=>hC (mem_image_of_mem _ (show (p,x)∈K from ⟨hp,hx⟩))⟩
  choose B0 hB0 using hBound0
  choose B1 hB1 using hBound1
  let C0 := ∑ q : Fin n×Fin k, |B0 q.1 q.2|
  let C1 := ∑ q : Fin n×Fin k×Fin k, |B1 q.1 q.2.1 q.2.2|
  have hC0 : 0≤C0 := by dsimp [C0]; positivity
  have hC1 : 0≤C1 := by dsimp [C1]; positivity
  let B := 1+C0+C1
  have hB : 0≤B := by dsimp [B]; positivity
  have hB0C (a : Fin n) (c : Fin k) : B0 a c≤B := by
    have hle : |B0 a c|≤C0 :=
      Finset.single_le_sum (f:=fun q : Fin n×Fin k=>|B0 q.1 q.2|)
        (fun _ _=>abs_nonneg _) (Finset.mem_univ (a,c))
    exact (le_abs_self _).trans (hle.trans (by dsimp [B]; linarith))
  have hB1C (a : Fin n) (c j : Fin k) : B1 a c j≤B := by
    have hle : |B1 a c j|≤C1 :=
      Finset.single_le_sum (f:=fun q : Fin n×Fin k×Fin k=>|B1 q.1 q.2.1 q.2.2|)
        (fun _ _=>abs_nonneg _) (Finset.mem_univ (a,c,j))
    exact (le_abs_self _).trans (hle.trans (by dsimp [B]; linarith))
  refine ⟨W',B,hB,hSmooth,hEq,hDer,?_,?_⟩
  · intro p hp x hx a c
    rw [hEq p hp x hx]
    exact (hB0 a c p hp x hx).trans (hB0C a c)
  · intro p hp x hx a c j
    rw [hDer p hp x hx a c,
      ←generalRectangularFirstLine_eq_dot (fun y=>W p y a c) x (v j)
        ((hAnalytic p hp a c x (hSU hx)).differentiableAt)]
    exact (hB1 a c j p hp x hx).trans (hB1C a c j)

end FirstJets

#print axioms generalRectangularCube_bump_dot
#print axioms generalRectangularCube_cutoff_germ_dot
#print axioms generalRectangularCube_cutoff_smooth_dot
#print axioms generalRectangularFirstLine_eq_dot
#print axioms generalRectangularLocalAnalyticColumns_extend_dot

end WignerPaperISteinStreet
