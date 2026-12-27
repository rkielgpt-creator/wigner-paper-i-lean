module
public import WignerSupplementMultivariateAnalyticModuleFiniteGenerationDot
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators Classical ENNReal

local instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

def paperMultiTimeExpDot {s n : ℕ} (a : PaperMultiExponentDot (s+n)) :
    PaperMultiExponentDot s := fun i => a (Fin.castAdd n i)

def paperMultiParameterExpDot {s n : ℕ} (a : PaperMultiExponentDot (s+n)) :
    PaperMultiExponentDot n := fun i => a (Fin.natAdd s i)

def paperMultiJoinExpDot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) : PaperMultiExponentDot (s+n) :=
  Fin.append a b

@[simp] theorem paperMultiTimeExp_join_dot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) : paperMultiTimeExpDot (paperMultiJoinExpDot a b)=a := by
  funext i
  exact Fin.append_left a b i

@[simp] theorem paperMultiParameterExp_join_dot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) : paperMultiParameterExpDot (paperMultiJoinExpDot a b)=b := by
  funext i
  exact Fin.append_right a b i

theorem paperMultiJoin_split_dot {s n : ℕ} (a : PaperMultiExponentDot (s+n)) :
    paperMultiJoinExpDot (paperMultiTimeExpDot a) (paperMultiParameterExpDot a)=a :=
  Fin.append_castAdd_natAdd

theorem paperMultiJoin_degree_dot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) :
    paperMultiTotalDegreeDot (paperMultiJoinExpDot a b)=
      paperMultiTotalDegreeDot a+paperMultiTotalDegreeDot b := by
  unfold paperMultiTotalDegreeDot
  rw [Fin.sum_univ_add]
  simp only [paperMultiJoinExpDot,Fin.append_left,Fin.append_right]

def paperMultiDegreePositionDot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (k : PaperMultiTermDot n m) : PaperMultiTermDot (s+n) m :=
  (paperMultiJoinExpDot a k.1,k.2)

theorem paperMultiDegreePosition_injective_dot {s n m : ℕ}
    (a : PaperMultiExponentDot s) : Function.Injective (paperMultiDegreePositionDot (n:=n) (m:=m) a) := by
  intro k l h
  apply Prod.ext
  · have he := congrArg (fun p : PaperMultiTermDot (s+n) m => paperMultiParameterExpDot p.1) h
    simpa only [paperMultiDegreePositionDot,paperMultiParameterExp_join_dot] using he
  · exact congrArg (fun p : PaperMultiTermDot (s+n) m => p.2) h

theorem paperMultiDegreePosition_range_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (k : PaperMultiTermDot (s+n) m) :
    k∈Set.range (paperMultiDegreePositionDot (n:=n) (m:=m) a) ↔
      paperMultiTimeExpDot k.1=a := by
  constructor
  · rintro ⟨p,rfl⟩
    exact paperMultiTimeExp_join_dot a p.1
  · intro h
    refine ⟨(paperMultiParameterExpDot k.1,k.2),Prod.ext ?_ rfl⟩
    change paperMultiJoinExpDot a (paperMultiParameterExpDot k.1)=k.1
    rw [← h,paperMultiJoin_split_dot]

/-- A literal fixed multi-degree parameter coefficient of a joint series. -/
def paperMultiTimeSliceArrayDot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot (s+n) m→ℝ) : PaperMultiTermDot n m→ℝ :=
  fun k => f (paperMultiDegreePositionDot a k)

/-- The coefficient array of the literal monomial z^a multiplying an
ordinary parameter coefficient vector. -/
noncomputable def paperMultiDegreeLiftDot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) : PaperMultiTermDot (s+n) m→ℝ := by
  classical
  exact fun k => if paperMultiTimeExpDot k.1=a then
    f (paperMultiParameterExpDot k.1,k.2) else 0

theorem paperMultiDegreeLift_position_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) (k : PaperMultiTermDot n m) :
    paperMultiDegreeLiftDot a f (paperMultiDegreePositionDot a k)=f k := by
  classical
  simp [paperMultiDegreeLiftDot,paperMultiDegreePositionDot]

theorem paperMultiDegreeLift_off_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) (k : PaperMultiTermDot (s+n) m)
    (h : paperMultiTimeExpDot k.1≠a) : paperMultiDegreeLiftDot a f k=0 := by
  classical
  exact ite_eq_right h

theorem paperMultiDegreeLift_slice_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot (s+n) m→ℝ) (k : PaperMultiTermDot (s+n) m) :
    paperMultiDegreeLiftDot a (paperMultiTimeSliceArrayDot a f) k=
      if paperMultiTimeExpDot k.1=a then f k else 0 := by
  classical
  unfold paperMultiDegreeLiftDot paperMultiTimeSliceArrayDot
  split_ifs with h
  · congr 1
    apply Prod.ext
    · change paperMultiJoinExpDot a (paperMultiParameterExpDot k.1)=k.1
      rw [← h,paperMultiJoin_split_dot]
    · rfl
  · rfl

/-- Each actual slice retains positive-radius absolute convergence; fixed
time degree is removed by division by one nonzero scalar. -/
theorem paperMultiDegreeSlice_convergent_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot (s+n) m→ℝ) (hf : paperMultiConvergentArrayDot f) :
    paperMultiConvergentArrayDot (paperMultiTimeSliceArrayDot a f) := by
  obtain ⟨r,hr,hs⟩ := hf
  have hS := hs.comp_injective (paperMultiDegreePosition_injective_dot (n:=n) (m:=m) a)
  refine ⟨r,hr,?_⟩
  have hEq (k : PaperMultiTermDot n m) :
      (|f (paperMultiDegreePositionDot a k)| *
        r^paperMultiTotalDegreeDot (paperMultiDegreePositionDot a k).1) *
          (r^paperMultiTotalDegreeDot a)⁻¹ =
      |paperMultiTimeSliceArrayDot a f k| *r^paperMultiTotalDegreeDot k.1 := by
    change (|f (paperMultiDegreePositionDot a k)| *
      r^paperMultiTotalDegreeDot (paperMultiJoinExpDot a k.1)) *
      (r^paperMultiTotalDegreeDot a)⁻¹ = _
    rw [paperMultiJoin_degree_dot,pow_add]
    unfold paperMultiTimeSliceArrayDot
    calc
      _ = (r^paperMultiTotalDegreeDot a*(r^paperMultiTotalDegreeDot a)⁻¹)*
          (|f (paperMultiDegreePositionDot a k)| *r^paperMultiTotalDegreeDot k.1) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hr _)),one_mul]
  have h := hS.mul_right (r^paperMultiTotalDegreeDot a)⁻¹
  exact h.congr hEq

/-- Monomial augmentation really preserves convergent arrays. We use an
actual injective zero-extension in the complete ℓ¹, with the exact
positive fixed-degree radius factor. -/
theorem paperMultiDegreeLift_convergent_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) (hf : paperMultiConvergentArrayDot f) :
    paperMultiConvergentArrayDot (paperMultiDegreeLiftDot a f) := by
  classical
  obtain ⟨r,hr,hS⟩ := hf
  let x : PaperRealL1Dot (PaperMultiTermDot n m) :=
    paperRealL1OfArrayDot (fun k => f k*r^paperMultiTotalDegreeDot k.1)
      (by simpa only [abs_mul,abs_of_pos (pow_pos hr _)] using hS)
  let y := paperRealL1PushDot (paperMultiDegreePositionDot a)
    ((r^paperMultiTotalDegreeDot a) • x)
  have he (k : PaperMultiTermDot (s+n) m) :
      |y k|=|paperMultiDegreeLiftDot a f k| *r^paperMultiTotalDegreeDot k.1 := by
    by_cases hk : k∈Set.range (paperMultiDegreePositionDot (n:=n) (m:=m) a)
    · obtain ⟨p,rfl⟩ := hk
      rw [paperMultiDegreeLift_position_dot]
      unfold y
      rw [paperRealL1Push_apply_at_dot _ (paperMultiDegreePosition_injective_dot a)]
      change |r^paperMultiTotalDegreeDot a*(f p*r^paperMultiTotalDegreeDot p.1)|=
        |f p| *r^paperMultiTotalDegreeDot (paperMultiJoinExpDot a p.1)
      rw [abs_mul,abs_mul,abs_of_pos (pow_pos hr _),abs_of_pos (pow_pos hr _),
        paperMultiJoin_degree_dot,pow_add]
      ring
    · have hne := fun h => hk ((paperMultiDegreePosition_range_dot a k).2 h)
      rw [paperMultiDegreeLift_off_dot a f k hne]
      unfold y
      rw [paperRealL1Push_apply_off_dot _ _ _ hk,abs_zero,zero_mul]
  exact ⟨r,hr,(paperRealL1_abs_summable_dot y).congr he⟩

theorem paperMultiScalarDegreeSlice_convergent_dot {s n : ℕ}
    (a : PaperMultiExponentDot s) (f : PaperMultiExponentDot (s+n)→ℝ)
    (hf : paperMultiConvergentScalarDot f) :
    paperMultiConvergentScalarDot (fun b => f (paperMultiJoinExpDot a b)) := by
  obtain ⟨r,hr,hs⟩ := hf
  have he : Function.Injective (paperMultiJoinExpDot (n:=n) a) := by
    intro b c h
    have h' := congrArg (paperMultiParameterExpDot (s:=s) (n:=n)) h
    simpa only [paperMultiParameterExp_join_dot] using h'
  have hS := hs.comp_injective he
  refine ⟨r,hr,?_⟩
  have hEq (b : PaperMultiExponentDot n) :
      (|f (paperMultiJoinExpDot a b)| *r^paperMultiTotalDegreeDot (paperMultiJoinExpDot a b))*
        (r^paperMultiTotalDegreeDot a)⁻¹ =
      |f (paperMultiJoinExpDot a b)| *r^paperMultiTotalDegreeDot b := by
    rw [paperMultiJoin_degree_dot,pow_add]
    calc
      _ = (r^paperMultiTotalDegreeDot a*(r^paperMultiTotalDegreeDot a)⁻¹)*
          (|f (paperMultiJoinExpDot a b)| *r^paperMultiTotalDegreeDot b) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hr _)),one_mul]
  exact (hS.mul_right (r^paperMultiTotalDegreeDot a)⁻¹).congr hEq

/-- Actual unconditional ℓ¹ reconstruction by the fibers of ANY
coefficient-position map. Each summand is the true coordinate mask.
This is norm convergence, not coefficientwise formal completion. -/
theorem paperRealL1_grouped_masks_hasSum_dot {I J : Type*} (c : I→J)
    (x : PaperRealL1Dot I) :
    HasSum (fun j => paperRealL1MaskDot (fun i => c i=j) x) x := by
  classical
  have hFull : HasSum (fun i : I => lp.single (1:ℝ≥0∞) i (x i)) x :=
    lp.hasSum_single (by norm_num : (1:ℝ≥0∞)≠⊤) x
  have hAll : HasSum (fun p : Σ j : J,{i : I // c i=j} =>
      lp.single (1:ℝ≥0∞) p.2.1 (x p.2.1)) x :=
    (Equiv.sigmaFiberEquiv c).hasSum_iff.mpr hFull
  have hFiber (j : J) :
      HasSum (fun i : {i : I // c i=j} => lp.single (1:ℝ≥0∞) i.1 (x i.1))
        (paperRealL1MaskDot (fun i => c i=j) x) := by
    let e : {i : I // c i=j}→I := Subtype.val
    have he : Function.Injective e := Subtype.val_injective
    let P := fun i : I => c i=j
    let y := paperRealL1PullMaskDot e he P x
    have hy (i : {i : I // c i=j}) : y i=x i.1 := by
      change paperRealL1PullMaskDot e he P x i=x i.1
      rw [paperRealL1PullMask_apply_dot]
      exact ite_eq_left i.2
    have hPush : paperRealL1PushDot e y=paperRealL1MaskDot P x :=
      paperRealL1Push_pullMask_dot e he P (fun i hi => ⟨⟨i,hi⟩,rfl⟩) x
    have hh := (paperRealL1Push_norm_summable_dot e y).of_norm.hasSum
    change HasSum (fun i => lp.single (1:ℝ≥0∞) (e i) (y i))
      (paperRealL1PushDot e y) at hh
    rw [hPush] at hh
    simpa only [hy,e,P] using hh
  exact hAll.sigma hFiber

#print axioms paperMultiTimeExp_join_dot
#print axioms paperMultiParameterExp_join_dot
#print axioms paperMultiJoin_split_dot
#print axioms paperMultiJoin_degree_dot
#print axioms paperMultiDegreePosition_injective_dot
#print axioms paperMultiDegreePosition_range_dot
#print axioms paperMultiDegreeLift_position_dot
#print axioms paperMultiDegreeLift_off_dot
#print axioms paperMultiDegreeLift_slice_dot
#print axioms paperMultiDegreeSlice_convergent_dot
#print axioms paperMultiDegreeLift_convergent_dot
#print axioms paperMultiScalarDegreeSlice_convergent_dot
#print axioms paperRealL1_grouped_masks_hasSum_dot

end Wigner.SupplementPV.AnalyticGerms
