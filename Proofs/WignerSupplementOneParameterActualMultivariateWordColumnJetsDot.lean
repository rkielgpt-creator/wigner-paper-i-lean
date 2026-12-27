module
public import WignerSupplementOneParameterActualNormalizedAdjointAllJetsDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Basic

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology ContDiff BigOperators Ring

/-- The actual box of the independent word coordinates. All
derivatives below are in these coordinates with the physical
parameter, scale, selected chart and frame held fixed. -/
def oneParamCoordinateWordBoxDot (N : ℕ) (r : ℝ) : Set (Fin N→ℝ) :=
  {x | ∀ i : Fin N,x i∈Ioo (-r) r}

theorem oneParamCoordinateWordBox_isOpen_dot (N : ℕ) (r : ℝ) :
    IsOpen (oneParamCoordinateWordBoxDot N r) := by
  have he : oneParamCoordinateWordBoxDot N r =
      ⋂ i : Fin N,(fun x : Fin N→ℝ=>x i) ⁻¹' Ioo (-r) r := by
    ext x
    simp [oneParamCoordinateWordBoxDot]
  rw [he]
  exact isOpen_iInter_of_finite (fun i=>isOpen_Ioo.preimage (continuous_apply i))

/-- Exact universal Fréchet-Leibniz convolution of two nonnegative
derivative-cap sequences. The same convolution handles ordered
operator multiplication and actual operator application. -/
def oneParamWordJetProductMajorDot (A B : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ i∈Finset.range (n+1),(n.choose i:ℝ)*A i*B (n-i)

theorem oneParamWordJetProductMajor_nonneg_dot (A B : ℕ→ℝ)
    (hA : ∀ n,0≤A n) (hB : ∀ n,0≤B n) (n : ℕ) :
    0≤oneParamWordJetProductMajorDot A B n :=
  Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (n-i)))

/-- Open-box multiplication derivative estimate, preserving the
actual ordered noncommutative operator algebra. -/
theorem oneParamFDeriv_mul_caps_dot {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedRing R] [NormedAlgebra ℝ R] (f g : X→R) (s : Set X) (hs : IsOpen s)
    (A B : ℕ→ℝ) (hA : ∀ n,0≤A n)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hF : ∀ n x,x∈s→‖iteratedFDeriv ℝ n f x‖≤A n)
    (hG : ∀ n x,x∈s→‖iteratedFDeriv ℝ n g x‖≤B n) :
    ContDiffOn ℝ ∞ (fun x=>f x*g x) s ∧
    ∀ n x,x∈s→‖iteratedFDeriv ℝ n (fun y=>f y*g y) x‖≤oneParamWordJetProductMajorDot A B n := by
  refine ⟨hf.mul hg,?_⟩
  intro n x hx
  have h := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx (by simp : (n:ℕ∞ω)≤∞)
  have hEq (k : ℕ) (f₀ : X→R) : iteratedFDerivWithin ℝ k f₀ s x=iteratedFDeriv ℝ k f₀ x :=
    iteratedFDerivWithin_of_isOpen k hs hx
  simp only [hEq] at h
  apply h.trans
  unfold oneParamWordJetProductMajorDot
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF i x hx) (Nat.cast_nonneg _))
    (hG (n-i) x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))

/-- Actual operator application, with its true Fréchet Leibniz
bound on the same open box. -/
theorem oneParamFDeriv_apply_caps_dot {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X→F→L[ℝ]F) (g : X→F)
    (s : Set X) (hs : IsOpen s) (A B : ℕ→ℝ) (hA : ∀ n,0≤A n)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hF : ∀ n x,x∈s→‖iteratedFDeriv ℝ n f x‖≤A n)
    (hG : ∀ n x,x∈s→‖iteratedFDeriv ℝ n g x‖≤B n) :
    ContDiffOn ℝ ∞ (fun x=>f x (g x)) s ∧
    ∀ n x,x∈s→‖iteratedFDeriv ℝ n (fun y=>f y (g y)) x‖≤oneParamWordJetProductMajorDot A B n := by
  refine ⟨hf.clm_apply hg,?_⟩
  intro n x hx
  have h := norm_iteratedFDerivWithin_clm_apply hf hg hs.uniqueDiffOn hx (by simp : (n:ℕ∞ω)≤∞)
  have hEqF (k : ℕ) (f₀ : X→F) : iteratedFDerivWithin ℝ k f₀ s x=iteratedFDeriv ℝ k f₀ x :=
    iteratedFDerivWithin_of_isOpen k hs hx
  have hEqOp (k : ℕ) (f₀ : X→F→L[ℝ]F) : iteratedFDerivWithin ℝ k f₀ s x=iteratedFDeriv ℝ k f₀ x :=
    iteratedFDerivWithin_of_isOpen k hs hx
  simp only [hEqF,hEqOp] at h
  apply h.trans
  unfold oneParamWordJetProductMajorDot
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hF i x hx) (Nat.cast_nonneg _))
    (hG (n-i) x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA i))

/-- A single true scalar-time factor pulled back by the fixed
norm-one coordinate projection. This works on the actual open
box and makes no global extension or uniform inverse assumption. -/
theorem oneParamFDeriv_coordinate_caps_dot {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ→V) (N : ℕ) (r : ℝ) (i : Fin N) (K : ℕ→ℝ) (hK : ∀ n,0≤K n)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-r) r))
    (hF : ∀ n t,t∈Ioo (-r) r→‖iteratedDeriv n f t‖≤K n) :
    ContDiffOn ℝ ∞ (fun x : Fin N→ℝ=>f (x i)) (oneParamCoordinateWordBoxDot N r) ∧
    ∀ n x,x∈oneParamCoordinateWordBoxDot N r→
      ‖iteratedFDeriv ℝ n (fun y : Fin N→ℝ=>f (y i)) x‖≤K n := by
  let P : (Fin N→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
  let I := Ioo (-r) r
  let s := oneParamCoordinateWordBoxDot N r
  have hI : IsOpen I := isOpen_Ioo
  have hPopen : IsOpen (P ⁻¹' I) := hI.preimage P.continuous
  have hPnorm : ‖P‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x i)
  have hMaps : MapsTo P s I := fun x hx=>hx i
  refine ⟨hf.comp P.contDiff.contDiffOn hMaps,?_⟩
  intro n x hx
  have hPx : P x∈I := hMaps hx
  have hEq := P.iteratedFDerivWithin_comp_right hf hI.uniqueDiffOn hPopen.uniqueDiffOn hPx
    (by simp : (n:ℕ∞ω)≤∞)
  have hPre : x∈P ⁻¹' I := hPx
  rw [iteratedFDerivWithin_of_isOpen n hPopen hPre,iteratedFDerivWithin_of_isOpen n hI hPx] at hEq
  have hProd : (∏ _j : Fin n,‖P‖)≤1 := by
    simpa using (pow_le_one₀ (norm_nonneg P) hPnorm (n := n))
  have hF' : ‖iteratedFDeriv ℝ n f (P x)‖≤K n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hF n (P x) hPx
  change ‖iteratedFDeriv ℝ n (f∘P) x‖≤K n
  rw [hEq]
  exact ((iteratedFDeriv ℝ n f (P x)).norm_compContinuousLinearMap_le (fun _=>P)).trans
    ((mul_le_mul hF' hProd (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) (hK n)).trans_eq (mul_one _))

/-- A true numerical word derivative-cap sequence, indexed by
literal number of factors. The empty operator word is identity;
each additional factor uses the actual noncommutative Leibniz
convolution. -/
def oneParamCoordinateWordJetMajorDot (K : ℕ→ℝ) : ℕ→ℕ→ℝ :=
  Nat.rec (fun n=>if n=0 then 1 else 0) (fun _ H=>oneParamWordJetProductMajorDot K H)

theorem oneParamCoordinateWordJetMajor_nonneg_dot (K : ℕ→ℝ) (hK : ∀ n,0≤K n) :
    ∀ l n,0≤oneParamCoordinateWordJetMajorDot K l n := by
  intro l
  induction l with
  | zero =>
    intro n
    change 0≤(if n=0 then (1:ℝ) else 0)
    split <;> norm_num
  | succ l ih =>
    exact oneParamWordJetProductMajor_nonneg_dot K (oneParamCoordinateWordJetMajorDot K l) hK ih

def oneParamCoordinateWordTimesDot {N : ℕ} (w : List (Bool×Fin N)) (x : Fin N→ℝ) : List (Bool×ℝ) :=
  w.map (fun a=>(a.1,x a.2))

def oneParamCoordinateInverseWordDot {N : ℕ} (w : List (Bool×Fin N)) : List (Bool×Fin N) :=
  w.reverse.map (fun a=>(!a.1,a.2))

theorem oneParamCoordinateInverseWord_times_dot {N : ℕ} (w : List (Bool×Fin N)) (x : Fin N→ℝ) :
    oneParamCoordinateWordTimesDot (oneParamCoordinateInverseWordDot w) x =
      oneParamSignedWordInverseDot (oneParamCoordinateWordTimesDot w x) := by
  simp [oneParamCoordinateWordTimesDot,oneParamCoordinateInverseWordDot,oneParamSignedWordInverseDot,
    List.map_reverse,List.map_map,Function.comp_def]

theorem oneParamCoordinateInverseWord_length_dot {N : ℕ} (w : List (Bool×Fin N)) :
    (oneParamCoordinateInverseWordDot w).length=w.length := by simp [oneParamCoordinateInverseWordDot]

def oneParamCoordinateOperatorWordDot {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (w : List (Bool×Fin N)) (x : Fin N→ℝ) : F→L[ℝ]F :=
  oneParamSignedOperatorWordDot R U (oneParamCoordinateWordTimesDot w x)

/-- All multi-coordinate Fréchet jets of a genuine finite normalized
ordered operator word. Each original positive/inverse factor is
pulled back by the fixed coordinate projection. The true finite
product bounds are valid on the same actual box, with no
commutation or frame variation. -/
theorem oneParamCoordinateOperatorWord_all_jets_dot {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (r : ℝ) (K : ℕ→ℝ) (hK : ∀ n,0≤K n)
    (hR : ContDiffOn ℝ ∞ R (Ioo (-r) r)) (hU : ContDiffOn ℝ ∞ U (Ioo (-r) r))
    (hRJ : ∀ n t,t∈Ioo (-r) r→‖iteratedDeriv n R t‖≤K n)
    (hUJ : ∀ n t,t∈Ioo (-r) r→‖iteratedDeriv n U t‖≤K n)
    (w : List (Bool×Fin N)) :
    ContDiffOn ℝ ∞ (oneParamCoordinateOperatorWordDot R U w) (oneParamCoordinateWordBoxDot N r) ∧
    ∀ n x,x∈oneParamCoordinateWordBoxDot N r→
      ‖iteratedFDeriv ℝ n (oneParamCoordinateOperatorWordDot R U w) x‖≤
        oneParamCoordinateWordJetMajorDot K w.length n := by
  let s := oneParamCoordinateWordBoxDot N r
  have hs := oneParamCoordinateWordBox_isOpen_dot N r
  induction w with
  | nil =>
    change ContDiffOn ℝ ∞ (fun _ : Fin N→ℝ=>ContinuousLinearMap.id ℝ F) s ∧
      ∀ n x,x∈s→‖iteratedFDeriv ℝ n (fun _ : Fin N→ℝ=>ContinuousLinearMap.id ℝ F) x‖≤
        (if n=0 then 1 else 0)
    refine ⟨contDiffOn_const,?_⟩
    intro n x _
    cases n with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero,ite_true] using (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=F))
    | succ n =>
      simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
  | cons a w ih =>
    let f := fun x : Fin N→ℝ=>oneParamSignedOperatorFactorDot R U (a.1,x a.2)
    have hF : ContDiffOn ℝ ∞ f s ∧
        ∀ n x,x∈s→‖iteratedFDeriv ℝ n f x‖≤K n := by
      rcases a with ⟨b,i⟩
      cases b with
      | false => exact oneParamFDeriv_coordinate_caps_dot U N r i K hK hU hUJ
      | true => exact oneParamFDeriv_coordinate_caps_dot R N r i K hK hR hRJ
    change ContDiffOn ℝ ∞ (fun x=>f x*oneParamCoordinateOperatorWordDot R U w x) s ∧
      ∀ n x,x∈s→‖iteratedFDeriv ℝ n (fun y=>f y*oneParamCoordinateOperatorWordDot R U w y) x‖≤
        oneParamWordJetProductMajorDot K (oneParamCoordinateWordJetMajorDot K w.length) n
    exact oneParamFDeriv_mul_caps_dot f (oneParamCoordinateOperatorWordDot R U w) s hs K
      (oneParamCoordinateWordJetMajorDot K w.length) hK hF.1 ih.1 hF.2 ih.2


theorem oneParamCoordinateWordTimes_mem_dot {N : ℕ} (w : List (Bool×Fin N)) {r : ℝ}
    (x : Fin N→ℝ) (hx : x∈oneParamCoordinateWordBoxDot N r) :
    ∀ a∈oneParamCoordinateWordTimesDot w x,a.2∈Ioo (-r) r := by
  intro a ha
  obtain ⟨b,_,hab⟩ := List.mem_map.mp ha
  rw [←hab]
  exact hx b.2

/-- The actual signed current coordinate body in the fixed frame,
as a function of the independent word coordinates. -/
def oneParamCoordinateSignedBodyDot {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℝ→F→L[ℝ]F) (v : ℝ→F) (b : Bool) (i : Fin N) (x : Fin N→ℝ) : F :=
  if b then v (x i) else -(R (x i) (v (x i)))

def oneParamCoordinateLeftColumnDot {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (suf : List (Bool×Fin N)) (b : Bool) (i : Fin N)
    (x : Fin N→ℝ) : F :=
  oneParamCoordinateOperatorWordDot R U (oneParamCoordinateInverseWordDot suf) x
    (oneParamCoordinateSignedBodyDot R v b i x)

def oneParamCoordinateRightColumnDot {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R U : ℝ→F→L[ℝ]F) (v : ℝ→F) (pre : List (Bool×Fin N)) (b : Bool) (i : Fin N)
    (x : Fin N→ℝ) : F :=
  oneParamCoordinateOperatorWordDot R U pre x
    (oneParamSignedOperatorFactorDot R U (b,x i) (oneParamCoordinateSignedBodyDot R v b i x))

section Actual
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : Wigner.SupplementPV.PaperLocalAnalyticGroupChartDot G E) {m : ℕ}
  (e : E ≃L[ℝ] (Fin m→ℝ)) (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- Every ordinary and multi-coordinate Fréchet derivative of
the *actual* normalized signed word columns has a bound depending
only on ambient dimension, the common body/bracket jets and
number of physical factors, not on the held frame or rank.
The actual physical coordinate derivative is simultaneously
identified at every point of the same true open word box.
If indices are repeated, the derivative in this last identity
means varying the single selected factor, with other factor
values fixed at their base coordinates; the jet bound includes
all joint variation of their base values. -/
theorem oneParamHeldFrame_actual_coordinate_word_column_jets_dot
    (P : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {N : ℕ} (pre suf : List (Bool×Fin N)) (b : Bool) (i : Fin N) :
    let R := P.R
    let U := fun s=>Ring.inverse (R s)
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let L := oneParamCoordinateLeftColumnDot R U v suf b i
    let V := oneParamCoordinateRightColumnDot R U v pre b i
    let s := oneParamCoordinateWordBoxDot N r
    let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
    let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
    ContDiffOn ℝ ∞ L s ∧ ContDiffOn ℝ ∞ V s ∧
    (∀ n x,x∈s→
      ‖iteratedFDeriv ℝ n L x‖≤oneParamWordJetProductMajorDot
        (oneParamCoordinateWordJetMajorDot K suf.length) B n ∧
      ‖iteratedFDeriv ℝ n V x‖≤oneParamWordJetProductMajorDot
        (oneParamCoordinateWordJetMajorDot K pre.length) (oneParamWordJetProductMajorDot K B) n) ∧
    ∀ x∈s,
      let h := fun t : ℝ=>g u (δ*t)
      let P₀ := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot pre x)
      let Q₀ := oneParamSignedLineWordDot h (oneParamCoordinateWordTimesDot suf x)
      let a := fun t : ℝ=>oneParamSignedLineFactorDot h (b,t)
      let t := x i
      let S := oneParamNormalizedFrameReconstructDot A δ u F
      HasDerivAt (fun z : ℝ=>e (C.chart (((P₀*a t)*Q₀)⁻¹*((P₀*a (t+z))*Q₀)))) (S (L x)) 0 ∧
      HasDerivAt (fun z : ℝ=>e (C.chart (((P₀*a (t+z))*Q₀)*((P₀*a t)*Q₀)⁻¹))) (S (V x)) 0 := by
  let R := P.R
  let U := fun s=>Ring.inverse (R s)
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let s := oneParamCoordinateWordBoxDot N r
  let K := oneParamODEJetEnvelopeDot (fun n : ℕ=>(m:ℝ)^2*J 0*J n)
  let B := fun n=>max (J n) (oneParamWordJetProductMajorDot K J n)
  let L := oneParamCoordinateLeftColumnDot R U v suf b i
  let V := oneParamCoordinateRightColumnDot R U v pre b i
  let aR := fun x : Fin N→ℝ=>oneParamSignedOperatorFactorDot R U (b,x i)
  let vb := oneParamCoordinateSignedBodyDot R v b i
  let PR := oneParamCoordinateOperatorWordDot R U pre
  let QI := oneParamCoordinateOperatorWordDot R U (oneParamCoordinateInverseWordDot suf)
  have hs := oneParamCoordinateWordBox_isOpen_dot N r
  have hK : ∀ n,0≤K n := oneParamODEJetEnvelope_nonneg_dot _
    (fun n=>mul_nonneg (mul_nonneg (sq_nonneg _) (P.nonnegative 0)) (P.nonnegative n))
  obtain ⟨hR,hU,hJets⟩ := oneParamHeldFrame_actual_adjoint_all_jets_dot C e g A δ u F J T r P
  have hRJ (n : ℕ) (t : ℝ) (ht : t∈Ioo (-r) r) : ‖iteratedDeriv n R t‖≤K n := (hJets n t ht).1
  have hUJ (n : ℕ) (t : ℝ) (ht : t∈Ioo (-r) r) : ‖iteratedDeriv n U t‖≤K n := (hJets n t ht).2
  have hv : ContDiffOn ℝ ∞ v (Ioo (-r) r) := by
    intro t ht
    exact (oneParamNormalizedBodyInFrame_analytic_dot A δ u F P.scale_mem
      (((abs_lt.mpr ht).le.trans P.radius_le_time).trans P.time_le_chart) P.parameter_near).contDiffAt.contDiffWithinAt
  have hvJ (n : ℕ) (t : ℝ) (ht : t∈Ioo (-r) r) : ‖iteratedDeriv n v t‖≤J n := by
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact P.body_jets n t ((abs_lt.mpr ht).le.trans P.radius_le_time)
  have hRp := oneParamFDeriv_coordinate_caps_dot R N r i K hK hR hRJ
  have hUp := oneParamFDeriv_coordinate_caps_dot U N r i K hK hU hUJ
  have hvp := oneParamFDeriv_coordinate_caps_dot v N r i J P.nonnegative hv hvJ
  have hFactor : ContDiffOn ℝ ∞ aR s ∧ ∀ n x,x∈s→‖iteratedFDeriv ℝ n aR x‖≤K n := by
    cases b with
    | false => exact hUp
    | true => exact hRp
  have hApp := oneParamFDeriv_apply_caps_dot (fun x : Fin N→ℝ=>R (x i)) (fun x=>v (x i))
    s hs K J hK hRp.1 hvp.1 hRp.2 hvp.2
  have hBody : ContDiffOn ℝ ∞ vb s ∧ ∀ n x,x∈s→‖iteratedFDeriv ℝ n vb x‖≤B n := by
    cases b with
    | false =>
      refine ⟨hApp.1.neg,?_⟩
      intro n x hx
      change ‖iteratedFDeriv ℝ n (-(fun y : Fin N→ℝ=>R (y i) (v (y i)))) x‖≤B n
      rw [iteratedFDeriv_neg_apply,norm_neg]
      exact (hApp.2 n x hx).trans (le_max_right _ _)
    | true =>
      refine ⟨hvp.1,?_⟩
      intro n x hx
      exact (hvp.2 n x hx).trans (le_max_left _ _)
  have hPr := oneParamCoordinateOperatorWord_all_jets_dot R U r K hK hR hU hRJ hUJ pre
  have hQi := oneParamCoordinateOperatorWord_all_jets_dot R U r K hK hR hU hRJ hUJ (oneParamCoordinateInverseWordDot suf)
  have hQj (n : ℕ) (x : Fin N→ℝ) (hx : x∈s) :
      ‖iteratedFDeriv ℝ n QI x‖≤oneParamCoordinateWordJetMajorDot K suf.length n := by
    simpa only [oneParamCoordinateInverseWord_length_dot] using hQi.2 n x hx
  have hL := oneParamFDeriv_apply_caps_dot QI vb s hs (oneParamCoordinateWordJetMajorDot K suf.length)
    B (oneParamCoordinateWordJetMajor_nonneg_dot K hK suf.length) hQi.1 hBody.1 hQj hBody.2
  have hAv := oneParamFDeriv_apply_caps_dot aR vb s hs K B hK hFactor.1 hBody.1 hFactor.2 hBody.2
  have hV := oneParamFDeriv_apply_caps_dot PR (fun x=>aR x (vb x)) s hs
    (oneParamCoordinateWordJetMajorDot K pre.length) (oneParamWordJetProductMajorDot K B)
    (oneParamCoordinateWordJetMajor_nonneg_dot K hK pre.length) hPr.1 hAv.1 hPr.2 hAv.2
  refine ⟨hL.1,hV.1,fun n x hx=>⟨hL.2 n x hx,hV.2 n x hx⟩,?_⟩
  intro x hx
  obtain ⟨hL',hV',_,_⟩ := oneParamHeldFrame_actual_signed_word_columns_dot C e g A δ u F J T r P
    (oneParamCoordinateWordTimesDot pre x) (oneParamCoordinateWordTimesDot suf x)
    (oneParamCoordinateWordTimes_mem_dot pre x hx) (oneParamCoordinateWordTimes_mem_dot suf x hx)
    b (x i) (hx i)
  exact ⟨by
    simpa only [L,oneParamCoordinateLeftColumnDot,oneParamCoordinateSignedBodyDot,
      oneParamCoordinateOperatorWordDot,oneParamCoordinateInverseWord_times_dot] using hL',
    by
    simpa only [V,oneParamCoordinateRightColumnDot,oneParamCoordinateSignedBodyDot,
      oneParamCoordinateOperatorWordDot] using hV'⟩

end Actual

#check oneParamCoordinateWordBoxDot
#print axioms oneParamCoordinateWordBoxDot
#check oneParamCoordinateWordBox_isOpen_dot
#print axioms oneParamCoordinateWordBox_isOpen_dot
#check oneParamWordJetProductMajorDot
#print axioms oneParamWordJetProductMajorDot
#check oneParamWordJetProductMajor_nonneg_dot
#print axioms oneParamWordJetProductMajor_nonneg_dot
#check oneParamFDeriv_mul_caps_dot
#print axioms oneParamFDeriv_mul_caps_dot
#check oneParamFDeriv_apply_caps_dot
#print axioms oneParamFDeriv_apply_caps_dot
#check oneParamFDeriv_coordinate_caps_dot
#print axioms oneParamFDeriv_coordinate_caps_dot
#check oneParamCoordinateWordJetMajorDot
#print axioms oneParamCoordinateWordJetMajorDot
#check oneParamCoordinateWordJetMajor_nonneg_dot
#print axioms oneParamCoordinateWordJetMajor_nonneg_dot
#check oneParamCoordinateWordTimesDot
#print axioms oneParamCoordinateWordTimesDot
#check oneParamCoordinateInverseWordDot
#print axioms oneParamCoordinateInverseWordDot
#check oneParamCoordinateInverseWord_times_dot
#print axioms oneParamCoordinateInverseWord_times_dot
#check oneParamCoordinateInverseWord_length_dot
#print axioms oneParamCoordinateInverseWord_length_dot
#check oneParamCoordinateOperatorWordDot
#print axioms oneParamCoordinateOperatorWordDot
#check oneParamCoordinateOperatorWord_all_jets_dot
#print axioms oneParamCoordinateOperatorWord_all_jets_dot
#check oneParamCoordinateWordTimes_mem_dot
#print axioms oneParamCoordinateWordTimes_mem_dot
#check oneParamCoordinateSignedBodyDot
#print axioms oneParamCoordinateSignedBodyDot
#check oneParamCoordinateLeftColumnDot
#print axioms oneParamCoordinateLeftColumnDot
#check oneParamCoordinateRightColumnDot
#print axioms oneParamCoordinateRightColumnDot
#check oneParamHeldFrame_actual_coordinate_word_column_jets_dot
#print axioms oneParamHeldFrame_actual_coordinate_word_column_jets_dot

end Wigner.Supplement51.Parametric
