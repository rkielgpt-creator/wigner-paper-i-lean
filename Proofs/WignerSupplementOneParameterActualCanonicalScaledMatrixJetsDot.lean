module
public import WignerSupplementOneParameterActualCanonicalPhysicalWordRightColumnDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology ContDiff BigOperators Ring Matrix Matrix.Norms.Operator

/-- True local Fréchet jet pullback by a fixed norm-one
continuous linear map, on the actual inverse image of the
open domain. No global extension or differentiating a frame
is involved. -/
theorem oneParamFDeriv_normOnePrecomp_caps_dot {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Y→V) (s : Set Y) (hs : IsOpen s) (L : X→L[ℝ]Y) (hL : ‖L‖≤1)
    (K : ℕ→ℝ) (hK : ∀ n,0≤K n) (hf : ContDiffOn ℝ ∞ f s)
    (hF : ∀ n x,x∈s→‖iteratedFDeriv ℝ n f x‖≤K n) :
    ContDiffOn ℝ ∞ (f ∘ L) (L ⁻¹' s) ∧
    ∀ n x,x∈L ⁻¹' s→‖iteratedFDeriv ℝ n (f ∘ L) x‖≤K n := by
  have hOpen : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
  refine ⟨hf.comp L.contDiff.contDiffOn (fun _ hx=>hx),?_⟩
  intro n x hx
  have hEq := L.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hOpen.uniqueDiffOn hx
    (by simp : (n:ℕ∞ω)≤∞)
  have hx' : L x∈s := hx
  rw [iteratedFDerivWithin_of_isOpen n hOpen hx,iteratedFDerivWithin_of_isOpen n hs hx'] at hEq
  have hProd : (∏ _j : Fin n,‖L‖)≤1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  rw [hEq]
  exact ((iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _=>L)).trans
    ((mul_le_mul (hF n (L x) hx) hProd (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) (hK n)).trans_eq (mul_one _))

/-- Multiplication of a varying vector by a fixed scalar in [0,1]
does not increase any of its true local Fréchet jet caps. -/
theorem oneParamFDeriv_constScale_caps_dot {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X→V) (s : Set X) (hs : IsOpen s) (d : ℝ) (hd : d∈Icc (0:ℝ) 1)
    (K : ℕ→ℝ) (hf : ContDiffOn ℝ ∞ f s)
    (hF : ∀ n x,x∈s→‖iteratedFDeriv ℝ n f x‖≤K n) :
    ContDiffOn ℝ ∞ (fun x=>d • f x) s ∧
    ∀ n x,x∈s→‖iteratedFDeriv ℝ n (fun y=>d • f y) x‖≤K n := by
  let L : V→L[ℝ]V := d • ContinuousLinearMap.id ℝ V
  have hL : ‖L‖≤1 := by
    change ‖d • ContinuousLinearMap.id ℝ V‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_right hd.1 ContinuousLinearMap.norm_id_le).trans hd.2
  refine ⟨L.contDiff.comp_contDiffOn hf,?_⟩
  intro n x hx
  have h := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hs.mem_nhds hx)) (by simp : (n:ℕ∞ω)≤∞)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hF n x hx))

/-- Matrix whose literal columns are the actual normalized
canonical right-logarithmic inner-word columns. -/
def oneParamCanonicalNormalizedRightMatrixDot {N n : ℕ}
    (R U : ℝ→(Fin n→ℝ)→L[ℝ](Fin n→ℝ)) (v : ℝ→Fin n→ℝ)
    (b : Fin N→Bool) (d x : Fin N→ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  fun j i=>oneParamCanonicalNormalizedRightColumnDot R U v b d x i j

theorem oneParamCanonicalNormalizedRightMatrix_single_dot {N n : ℕ}
    (R U : ℝ→(Fin n→ℝ)→L[ℝ](Fin n→ℝ)) (v : ℝ→Fin n→ℝ)
    (b : Fin N→Bool) (d x : Fin N→ℝ) (i : Fin N) :
    oneParamCanonicalNormalizedRightMatrixDot R U v b d x *ᵥ (Pi.single i (1:ℝ)) =
      oneParamCanonicalNormalizedRightColumnDot R U v b d x i := by
  classical
  funext j
  rw [Matrix.mulVec_apply_eq_sum,Finset.sum_eq_single i]
  · simp [oneParamCanonicalNormalizedRightMatrixDot]
  · intro k _ hk
    simp [hk]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- Actual canonical scaled word column jets on the physical
inverse-image box. This permits profile coordinates of unit size
and actual leaf clocks much smaller than the normalized time
collar, including the fine/coarse ratio. Constants are independent
of the particular scale vector and rank. -/
theorem oneParamHeldFrame_actual_canonical_rightColumn_jets_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {N : ℕ} (b : Fin N→Bool) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) 1)
    (i : Fin N) :
    let R := P.R
    let U := fun q=>Ring.inverse (R q)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let s := (oneParamCanonicalScaleMapDot d) ⁻¹' oneParamCoordinateWordBoxDot N r
    let col := fun x=>oneParamCanonicalNormalizedRightColumnDot R U v b d x i
    let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
    let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
    let cap := oneParamWordJetProductMajorDot
      (oneParamCoordinateWordJetMajorDot K (oneParamCanonicalWordPrefixDot b i).length)
      (oneParamWordJetProductMajorDot K B)
    ContDiffOn ℝ ∞ col s ∧
    ∀ n x,x∈s→‖iteratedFDeriv ℝ n col x‖≤cap n := by
  let R := P.R
  let U := fun q=>Ring.inverse (R q)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  let pre := oneParamCanonicalWordPrefixDot b i
  let suf := oneParamCanonicalWordSuffixDot b i
  let cap := oneParamWordJetProductMajorDot
    (oneParamCoordinateWordJetMajorDot K pre.length) (oneParamWordJetProductMajorDot K B)
  let L := oneParamCanonicalScaleMapDot d
  let s := oneParamCoordinateWordBoxDot N r
  let f := oneParamCoordinateRightColumnDot R U v pre (b i) i
  have hK : ∀ n,0≤K n := oneParamODEJetEnvelope_nonneg_dot _
    (fun n=>mul_nonneg (mul_nonneg (sq_nonneg _) (P.nonnegative 0)) (P.nonnegative n))
  have hB (n : ℕ) : 0≤B n := (P.nonnegative n).trans (le_max_left _ _)
  have hcap : ∀ n,0≤cap n := oneParamWordJetProductMajor_nonneg_dot _ _
    (oneParamCoordinateWordJetMajor_nonneg_dot K hK pre.length)
    (oneParamWordJetProductMajor_nonneg_dot K B hK hB)
  obtain ⟨_,hf,hJ,_⟩ := oneParamHeldFrame_actual_coordinate_word_column_jets_dot C e g A δ u F J T r P
    pre suf (b i) i
  have hF (n : ℕ) (x : Fin N→ℝ) (hx : x∈s) :
      ‖iteratedFDeriv ℝ n f x‖≤cap n := (hJ n x hx).2
  have hs := oneParamCoordinateWordBox_isOpen_dot N r
  have hComp := oneParamFDeriv_normOnePrecomp_caps_dot f s hs L
    (oneParamCanonicalScaleMap_norm_le_one_dot d hd) cap hcap hf hF
  exact oneParamFDeriv_constScale_caps_dot (f ∘ L) (L ⁻¹' s)
    (hs.preimage L.continuous) (d i) (hd i) cap hComp.1 hComp.2

/-- The actual canonical normalized right-logarithmic matrix is
smooth on the true scaled-time box, and every fixed-order
scalar entry has a common cap depending only on ambient m,
the common J, and total number of physical factors. The
physical parameter, scale vector, held frame, and rank are
not differentiated or used as cap inputs. -/
theorem oneParamHeldFrame_actual_canonical_rightMatrix_jets_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {N : ℕ} (b : Fin N→Bool) (d : Fin N→ℝ) (hd : ∀ i,d i∈Icc (0:ℝ) 1) :
    let R := P.R
    let U := fun q=>Ring.inverse (R q)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let s := (oneParamCanonicalScaleMapDot d) ⁻¹' oneParamCoordinateWordBoxDot N r
    let W := oneParamCanonicalNormalizedRightMatrixDot R U v b d
    let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
    let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
    let cap := fun n=>∑ l∈Finset.range (N+1),oneParamWordJetProductMajorDot
      (oneParamCoordinateWordJetMajorDot K l) (oneParamWordJetProductMajorDot K B) n
    (∀ n,0≤cap n) ∧ ContDiffOn ℝ ∞ W s ∧
    ∀ n x,x∈s→∀ a i,‖iteratedFDeriv ℝ n (fun y=>W y a i) x‖≤cap n := by
  let R := P.R
  let U := fun q=>Ring.inverse (R q)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let s := (oneParamCanonicalScaleMapDot d) ⁻¹' oneParamCoordinateWordBoxDot N r
  let W := oneParamCanonicalNormalizedRightMatrixDot R U v b d
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  let H := fun l=>oneParamWordJetProductMajorDot
    (oneParamCoordinateWordJetMajorDot K l) (oneParamWordJetProductMajorDot K B)
  let cap := fun n=>∑ l∈Finset.range (N+1),H l n
  have hK : ∀ n,0≤K n := oneParamODEJetEnvelope_nonneg_dot _
    (fun n=>mul_nonneg (mul_nonneg (sq_nonneg _) (P.nonnegative 0)) (P.nonnegative n))
  have hB (n : ℕ) : 0≤B n := (P.nonnegative n).trans (le_max_left _ _)
  have hH (l n : ℕ) : 0≤H l n := oneParamWordJetProductMajor_nonneg_dot _ _
    (oneParamCoordinateWordJetMajor_nonneg_dot K hK l)
    (oneParamWordJetProductMajor_nonneg_dot K B hK hB) n
  have hs : IsOpen s := (oneParamCoordinateWordBox_isOpen_dot N r).preimage
    (oneParamCanonicalScaleMapDot d).continuous
  have hj (i : Fin N) := oneParamHeldFrame_actual_canonical_rightColumn_jets_dot C e g A δ u F J T r P b d hd i
  refine ⟨fun n=>Finset.sum_nonneg (fun l _=>hH l n),?_,?_⟩
  · let I := Fin (oneParamWordPointRankDot A δ u)
    let W' : (Fin N→ℝ)→I→Fin N→ℝ := fun y a i=>
      oneParamCanonicalNormalizedRightColumnDot R U v b d y i a
    have hW' : ContDiffOn ℝ ∞ W' s := by
      apply contDiffOn_pi.mpr
      intro a
      apply contDiffOn_pi.mpr
      intro i
      exact (ContinuousLinearMap.proj a).contDiff.comp_contDiffOn (hj i).1
    let E' : (I→Fin N→ℝ) ≃L[ℝ] Matrix I (Fin N) ℝ :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    exact E'.contDiff.comp_contDiffOn hW'
  · intro n x hx a i
    let f := fun y=>oneParamCanonicalNormalizedRightColumnDot R U v b d y i
    let L : (Fin (oneParamWordPointRankDot A δ u)→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj a
    have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
      intro z
      rw [one_mul]
      exact norm_le_pi_norm z a)
    have hC : ContDiffAt ℝ ∞ f x := (hj i).1.contDiffAt (hs.mem_nhds hx)
    have hlen : (oneParamCanonicalWordPrefixDot b i).length≤N := by
      change ((List.ofFn (fun j : Fin N=>(b j,j))).take i.1).length≤N
      rw [List.length_take,List.length_ofFn]
      exact min_le_right _ _
    have hCol : ‖iteratedFDeriv ℝ n f x‖≤cap n :=
      ((hj i).2 n x hx).trans (Finset.single_le_sum (fun l _=>hH l n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)))
    have hD := L.norm_iteratedFDeriv_comp_left hC (by simp : (n:ℕ∞ω)≤∞)
    exact hD.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hCol)

end Actual

#check oneParamFDeriv_normOnePrecomp_caps_dot
#print axioms oneParamFDeriv_normOnePrecomp_caps_dot
#check oneParamFDeriv_constScale_caps_dot
#print axioms oneParamFDeriv_constScale_caps_dot
#check oneParamCanonicalNormalizedRightMatrixDot
#print axioms oneParamCanonicalNormalizedRightMatrixDot
#check oneParamCanonicalNormalizedRightMatrix_single_dot
#print axioms oneParamCanonicalNormalizedRightMatrix_single_dot
#check oneParamHeldFrame_actual_canonical_rightColumn_jets_dot
#print axioms oneParamHeldFrame_actual_canonical_rightColumn_jets_dot
#check oneParamHeldFrame_actual_canonical_rightMatrix_jets_dot
#print axioms oneParamHeldFrame_actual_canonical_rightMatrix_jets_dot

end Wigner.Supplement51.Parametric
