module
public import WignerSteinStreetTangentDetDot

@[expose] public section

/-! Actual independent-variable convolution product and its restricted
finite-type loop map. Each block contains one factor of each scale
type and both adjoints; zero parameters provide exact group identities.
The larger scale of each coordinate is selected independently. This
proves the product/loop identity and linear restriction, not the
remaining uniform minor estimate or measure smoothing. -/
noncomputable section
namespace WignerPaperISteinStreet
open Matrix
open scoped Matrix Matrix.Norms.Operator

theorem groupMul_assoc (F G H : Aug) :
    groupMul (groupMul F G) H = groupMul F (groupMul G H) := by
  simp [groupMul,mul_assoc,add_assoc]

theorem groupMul_one (F : Aug) : groupMul F groupOne = F := by
  rcases F with ⟨X,a,b⟩
  simp [groupMul,groupOne]
theorem one_groupMul (F : Aug) : groupMul groupOne F = F := by
  rcases F with ⟨X,a,b⟩
  simp [groupMul,groupOne]

theorem half_zero (e : ℝ) : half e 0 = (1:M) := by simp [half,h0,h1,den]

def gamma (e δ η x y : ℝ) : Aug :=
  (symmetric e (δ*x) (η*y),(δ*x,η*y))

def gammaInv (e δ η x y : ℝ) : Aug := gamma e δ η (-x) (-y)

theorem gamma_axisX (e δ η x : ℝ) : gamma e δ η x 0 = pureX e δ x := by
  simp [gamma,symmetric,half_zero,pureX]

theorem gamma_axisY (e δ η y : ℝ) : gamma e δ η 0 y = pureY e η y := by
  simp [gamma,symmetric,cx_zero,half_square,pureY]

theorem gamma_zero (e δ η : ℝ) : gamma e δ η 0 0 = groupOne := by
  simp [gamma_axisX,pureX,cx_zero,groupOne]

theorem gammaInv_zero (e δ η : ℝ) : gammaInv e δ η 0 0 = groupOne := by
  simp [gammaInv,gamma_zero]

theorem gamma_inverse (e δ η x y : ℝ) :
    groupMul (gamma e δ η x y) (gammaInv e δ η x y) = groupOne := by
  simp [gammaInv,gamma,groupMul,groupOne,mul_neg,symmetric_inv]

def product4 (F G H K : Aug) : Aug :=
  groupMul (groupMul (groupMul F G) H) K

def product5 (F G H K L : Aug) : Aug :=
  groupMul (product4 F G H K) L

def combinedLoops (e δ η : ℝ) (pick : Fin 5 → GI) (s u : V5) : Aug :=
  product5 (tangentLoop e δ η (pick 0) (s 0) (u 0))
    (tangentLoop e δ η (pick 1) (s 1) (u 1))
    (tangentLoop e δ η (pick 2) (s 2) (u 2))
    (tangentLoop e δ η (pick 3) (s 3) (u 3))
    (tangentLoop e δ η (pick 4) (s 4) (u 4))

theorem combinedLoops_single (e δ η : ℝ) (pick : Fin 5 → GI)
    (j : Fin 5) (s : ℝ) (u : V5) :
    combinedLoops e δ η pick (Pi.single j s) u =
      tangentLoop e δ η (pick j) s (u j) := by
  fin_cases j <;>
    simp [combinedLoops,product5,product4,tangentLoop_zero,
      groupMul_one,one_groupMul]

theorem pureX_zero_dot (e d : ℝ) : pureX e d 0=groupOne := by
  simp [pureX,cx_zero,groupOne]

theorem pureY_zero_dot (e d : ℝ) : pureY e d 0=groupOne := by
  simp [pureY,cy_zero,groupOne]

/-- False selects the first coordinate; true selects the second.
The other two numbers encode a fixed linear function of s and u. -/
abbrev Instruction := Bool × (ℝ×ℝ)
def instructions (i : GI) : Fin 4 → Instruction :=
  match i.val with
  | 0 => ![(false,(1,0)),(false,(0,0)),(false,(0,0)),(false,(0,0))]
  | 1 => ![(true,(1,0)),(false,(0,0)),(false,(0,0)),(false,(0,0))]
  | 2 => ![(false,(1,1)),(false,(0,-1)),(false,(-1,0)),(false,(0,0))]
  | 3 => ![(true,(1,1)),(true,(0,-1)),(true,(-1,0)),(false,(0,0))]
  | 4 => ![(true,(0,1)),(false,(1,0)),(true,(0,-1)),(false,(-1,0))]
  | 5 => ![(true,(0,1)),(false,(1,0)),(true,(0,-1)),(false,(-1,0))]
  | _ => ![(false,(0,1)),(true,(1,0)),(false,(0,-1)),(true,(-1,0))]

def instructionValue (a : Instruction) (s u : ℝ) : ℝ := a.2.1*s+a.2.2*u

def axisFactor (e δ η : ℝ) (a : Instruction) (s u : ℝ) : Aug :=
  if a.1 then pureY e η (instructionValue a s u)
    else pureX e δ (instructionValue a s u)

theorem instruction_product (e δ η : ℝ) (i : GI) (s u : ℝ) :
    product4 (axisFactor e δ η (instructions i 0) s u)
      (axisFactor e δ η (instructions i 1) s u)
      (axisFactor e δ η (instructions i 2) s u)
      (axisFactor e δ η (instructions i 3) s u) =
      tangentLoop e δ η i s u := by
  fin_cases i <;>
    simp [instructions,axisFactor,instructionValue,product4,tangentLoop,
      thirdXLoop,thirdYLoop,loopYX,loopXY,pureX_zero_dot,
      groupMul_one,add_comm]

abbrev BlockParam := Fin 4 → (ℝ×ℝ)
abbrev FullParam := Fin 5 → Fin 4 → BlockParam

/-- A full independent block, as in Street §15: j*,k,k*,j. The inverse
factors are the exact symmetric inverse map, not signed placeholders. -/
def blockProduct (e δj ηj δk ηk : ℝ) (t : BlockParam) : Aug :=
  product4 (gammaInv e δj ηj (t 0).1 (t 0).2)
    (gamma e δk ηk (t 1).1 (t 1).2)
    (gammaInv e δk ηk (t 2).1 (t 2).2)
    (gamma e δj ηj (t 3).1 (t 3).2)

def restrictBlock (δj ηj δk ηk : ℝ) (a : Instruction) (s u : ℝ) : BlockParam :=
  let v := instructionValue a s u
  if a.1 then
    if ηk ≤ ηj then ![(0,-v),(0,0),(0,0),(0,0)]
    else ![(0,0),(0,v),(0,0),(0,0)]
  else
    if δk ≤ δj then ![(-v,0),(0,0),(0,0),(0,0)]
    else ![(0,0),(v,0),(0,0),(0,0)]

theorem restricted_block (e δj ηj δk ηk : ℝ) (a : Instruction) (s u : ℝ) :
    blockProduct e δj ηj δk ηk (restrictBlock δj ηj δk ηk a s u) =
      axisFactor e (max δj δk) (max ηj ηk) a s u := by
  by_cases ha : a.1 = true
  · by_cases h : ηk ≤ ηj
    · simp [blockProduct,restrictBlock,axisFactor,ha,h,gammaInv,gamma_axisY,
        pureY_zero_dot,product4,groupMul_one]
    · have hk := le_of_lt (lt_of_not_ge h)
      simp [blockProduct,restrictBlock,axisFactor,ha,h,gammaInv,gamma_axisY,
        pureY_zero_dot,product4,one_groupMul,groupMul_one,max_eq_right hk]
  · have ha' : a.1 = false := Bool.eq_false_of_not_eq_true ha
    by_cases h : δk ≤ δj
    · simp [blockProduct,restrictBlock,axisFactor,ha',h,gammaInv,gamma_axisX,
        pureX_zero_dot,product4,groupMul_one]
    · have hk := le_of_lt (lt_of_not_ge h)
      simp [blockProduct,restrictBlock,axisFactor,ha',h,gammaInv,gamma_axisX,
        pureX_zero_dot,product4,one_groupMul,groupMul_one,max_eq_right hk]

def fourBlocks (e δj ηj δk ηk : ℝ) (t : Fin 4 → BlockParam) : Aug :=
  product4 (blockProduct e δj ηj δk ηk (t 0))
    (blockProduct e δj ηj δk ηk (t 1))
    (blockProduct e δj ηj δk ηk (t 2))
    (blockProduct e δj ηj δk ηk (t 3))

/-- 80 independent factors, 160 real parameters. They are kept
uncoupled in this full convolution map. -/
def fullProduct (e δj ηj δk ηk : ℝ) (t : FullParam) : Aug :=
  product5 (fourBlocks e δj ηj δk ηk (t 0))
    (fourBlocks e δj ηj δk ηk (t 1))
    (fourBlocks e δj ηj δk ηk (t 2))
    (fourBlocks e δj ηj δk ηk (t 3))
    (fourBlocks e δj ηj δk ηk (t 4))

def restriction (δj ηj δk ηk : ℝ) (pick : Fin 5 → GI)
    (s u : V5) : FullParam := fun i j =>
  restrictBlock δj ηj δk ηk (instructions (pick i) j) (s i) (u i)

theorem restricted_fourBlocks (e δj ηj δk ηk : ℝ) (i : GI) (s u : ℝ) :
    fourBlocks e δj ηj δk ηk
      (fun j => restrictBlock δj ηj δk ηk (instructions i j) s u) =
      tangentLoop e (max δj δk) (max ηj ηk) i s u := by
  simp only [fourBlocks,restricted_block,instruction_product]

/-- Exact identity of the actual unrestricted word on a linear
parameter subspace. It holds for all scales, including arbitrarily
different j/k scales and both possible mixed scale orderings. -/
theorem fullProduct_restriction (e δj ηj δk ηk : ℝ) (pick : Fin 5 → GI)
    (s u : V5) :
    fullProduct e δj ηj δk ηk (restriction δj ηj δk ηk pick s u) =
      combinedLoops e (max δj δk) (max ηj ηk) pick s u := by
  have h (i : Fin 5) : fourBlocks e δj ηj δk ηk (restriction δj ηj δk ηk pick s u i)=
      tangentLoop e (max δj δk) (max ηj ηk) (pick i) (s i) (u i) :=
    restricted_fourBlocks e δj ηj δk ηk (pick i) (s i) (u i)
  simp only [fullProduct,combinedLoops,h]

/-- The same fixed selected coordinate is used for both linear inputs.
Prove linearity per block, without expanding all five × four × four
actual nested parameter coordinates simultaneously. -/
theorem restrictBlock_add_dot (δj ηj δk ηk : ℝ) (a : Instruction) (s u t v : ℝ) :
    restrictBlock δj ηj δk ηk a (s+t) (u+v)=
      restrictBlock δj ηj δk ηk a s u+restrictBlock δj ηj δk ηk a t v := by
  by_cases ha : a.1=true
  · by_cases h : ηk≤ηj <;>
      ext i <;> fin_cases i <;> simp [restrictBlock,instructionValue,ha,h] <;> ring
  · have ha' := Bool.eq_false_of_not_eq_true ha
    by_cases h : δk≤δj <;>
      ext i <;> fin_cases i <;> simp [restrictBlock,instructionValue,ha',h] <;> ring

theorem restrictBlock_smul_dot (δj ηj δk ηk : ℝ) (a : Instruction) (r s u : ℝ) :
    restrictBlock δj ηj δk ηk a (r*s) (r*u)=r • restrictBlock δj ηj δk ηk a s u := by
  by_cases ha : a.1=true
  · by_cases h : ηk≤ηj <;>
      ext i <;> fin_cases i <;> simp [restrictBlock,instructionValue,ha,h] <;> ring
  · have ha' := Bool.eq_false_of_not_eq_true ha
    by_cases h : δk≤δj <;>
      ext i <;> fin_cases i <;> simp [restrictBlock,instructionValue,ha',h] <;> ring

def restrictionLinear (δj ηj δk ηk : ℝ) (pick : Fin 5 → GI) :
    (V5 × V5) →ₗ[ℝ] FullParam where
  toFun z := restriction δj ηj δk ηk pick z.1 z.2
  map_add' z w := by
    funext i j
    change restrictBlock δj ηj δk ηk (instructions (pick i) j)
      (z.1 i+w.1 i) (z.2 i+w.2 i)=
      restrictBlock δj ηj δk ηk (instructions (pick i) j) (z.1 i) (z.2 i)+
      restrictBlock δj ηj δk ηk (instructions (pick i) j) (w.1 i) (w.2 i)
    exact restrictBlock_add_dot _ _ _ _ _ _ _ _ _
  map_smul' r z := by
    funext i j
    change restrictBlock δj ηj δk ηk (instructions (pick i) j)
      (r*z.1 i) (r*z.2 i)=r •
      restrictBlock δj ηj δk ηk (instructions (pick i) j) (z.1 i) (z.2 i)
    exact restrictBlock_smul_dot _ _ _ _ _ _ _ _

theorem instructionCoeff_bound_dot (i : GI) (j : Fin 4) :
    |(instructions i j).2.1|≤1 ∧ |(instructions i j).2.2|≤1 := by
  fin_cases i <;> fin_cases j <;> norm_num [instructions]

theorem instructionValue_abs_bound_dot (i : GI) (j : Fin 4) (s u : ℝ) :
    |instructionValue (instructions i j) s u|≤|s|+|u| := by
  obtain ⟨h1,h2⟩ := instructionCoeff_bound_dot i j
  unfold instructionValue
  calc
    _≤|(instructions i j).2.1*s|+|(instructions i j).2.2*u| := abs_add_le _ _
    _≤|s|+|u| := by
      rw [abs_mul,abs_mul]
      exact add_le_add
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (abs_nonneg s))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (abs_nonneg u))

theorem restrictBlock_abs_bound_dot (δj ηj δk ηk : ℝ) (a : Instruction) (s u : ℝ) (l : Fin 4) :
    |(restrictBlock δj ηj δk ηk a s u l).1|≤|instructionValue a s u| ∧
    |(restrictBlock δj ηj δk ηk a s u l).2|≤|instructionValue a s u| := by
  by_cases ha : a.1=true
  · by_cases h : ηk≤ηj <;> fin_cases l <;> simp [restrictBlock,ha,h]
  · have ha' := Bool.eq_false_of_not_eq_true ha
    by_cases h : δk≤δj <;> fin_cases l <;> simp [restrictBlock,ha',h]

theorem restriction_coeff_bound (δj ηj δk ηk : ℝ) (pick : Fin 5 → GI)
    (s u : V5) (i : Fin 5) (j l : Fin 4) :
    |(restriction δj ηj δk ηk pick s u i j l).1| ≤ |s i|+|u i| ∧
      |(restriction δj ηj δk ηk pick s u i j l).2| ≤ |s i|+|u i| := by
  obtain ⟨h1,h2⟩ := restrictBlock_abs_bound_dot δj ηj δk ηk (instructions (pick i) j) (s i) (u i) l
  exact ⟨h1.trans (instructionValue_abs_bound_dot (pick i) j (s i) (u i)),
    h2.trans (instructionValue_abs_bound_dot (pick i) j (s i) (u i))⟩

#print axioms gamma_axisX
#print axioms gamma_axisY
#print axioms gamma_inverse
#print axioms combinedLoops_single
#print axioms instruction_product
#print axioms restricted_block
#print axioms fullProduct_restriction
#print axioms restrictBlock_add_dot
#print axioms restrictBlock_smul_dot
#print axioms instructionCoeff_bound_dot
#print axioms instructionValue_abs_bound_dot
#print axioms restrictBlock_abs_bound_dot
#print axioms restrictionLinear
#print axioms restriction_coeff_bound

end WignerPaperISteinStreet
end
