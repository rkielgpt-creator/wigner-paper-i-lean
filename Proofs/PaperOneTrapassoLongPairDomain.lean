module
public import PaperOneTrapassoPairCurvatureProxy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Literal long positive-separation cell interaction geometry

Trapasso arXiv:2612.40076v1, Lemma 4.7. The set Y is the exact
integration slice of V_I V_J^*, with both midpoint cells, signed
separation windows, and both ε cutoffs. Explicit lower and upper
endpoints identify its closed interval up to null endpoints. The
support, length, positive monotone amplitude, and gap-containment
facts below are consequences of these actual inequalities. No
pair bound or operator product identity is assumed.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped Interval

def pairLongDomainDot (a b c d R r ε x z : ℝ) : Set ℝ :=
  {y | (x+y)/2∈Ico a b ∧ (z+y)/2∈Ico c d ∧
    x-y∈Ico R (2*R) ∧ z-y∈Ico r (2*r) ∧ ε<x-y ∧ ε<z-y}

def pairLongLowerDot (a c R r x z : ℝ) : ℝ :=
  max (max (2*a-x) (2*c-z)) (max (x-2*R) (z-2*r))

def pairLongUpperDot (b d R r ε x z : ℝ) : ℝ :=
  min (min (2*b-x) (2*d-z)) (min (min (x-R) (z-r)) (min (x-ε) (z-ε)))

/-- Explicit sandwich by intervals at the true endpoints, independent
of which affine constraint realizes each endpoint. -/
theorem pairLongDomain_sandwich_dot (a b c d R r ε x z : ℝ) :
    Ioo (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z) ⊆
      pairLongDomainDot a b c d R r ε x z ∧
    pairLongDomainDot a b c d R r ε x z ⊆
      Icc (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z) := by
  constructor
  · intro y hy
    simp only [mem_Ioo,pairLongLowerDot,pairLongUpperDot,max_lt_iff,lt_min_iff] at hy
    rcases hy with ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨⟨h7,h8⟩,⟨h9,h10⟩⟩⟩⟩
    simp only [pairLongDomainDot,mem_ofPred_eq,mem_Ico]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro y hy
    simp only [pairLongDomainDot,mem_ofPred_eq,mem_Ico] at hy
    rcases hy with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩,⟨h7,h8⟩,h9,h10⟩
    simp only [mem_Icc,pairLongLowerDot,pairLongUpperDot,max_le_iff,le_min_iff]
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,
      ⟨⟨by linarith,by linarith⟩,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩⟩

/-- All original inequalities extend non-strictly to the closed
endpoint interval. This will allow a genuine endpoint integration
by parts. -/
theorem pairLongDomain_closed_data_dot {a b c d R r ε x z y : ℝ}
    (hy : y∈Icc (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z)) :
    (x+y)/2∈Icc a b ∧ (z+y)/2∈Icc c d ∧
      x-y∈Icc R (2*R) ∧ z-y∈Icc r (2*r) ∧ ε≤x-y ∧ ε≤z-y := by
  simp only [mem_Icc,pairLongLowerDot,pairLongUpperDot,max_le_iff,le_min_iff] at hy
  rcases hy with ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,⟨⟨h5,h6⟩,⟨⟨h7,h8⟩,⟨h9,h10⟩⟩⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Actual Y and its closed interval are a.e. equal, including
empty or singleton degeneracies. -/
theorem pairLongDomain_ae_closed_dot (a b c d R r ε x z : ℝ) :
    pairLongDomainDot a b c d R r ε x z =ᵐ[(volume : Measure ℝ)]
      Icc (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z) := by
  let L := pairLongLowerDot a c R r x z
  let U := pairLongUpperDot b d R r ε x z
  have h := pairLongDomain_sandwich_dot a b c d R r ε x z
  filter_upwards [(Ioo_ae_eq_Icc : Ioo L U =ᵐ[(volume : Measure ℝ)] Icc L U)] with y hy
  constructor
  · intro hy'
    exact h.2 hy'
  · intro hy'
    apply h.1
    change y∈Ioo L U
    exact hy.mpr hy'

/-- The true integration slice can be integrated over a proper
oriented interval once its endpoints are ordered, with no hidden
change in measure at the half-open/strict cutoff boundaries. -/
theorem pairLongDomain_integral_dot (a b c d R r ε x z : ℝ) (g : ℝ→ℂ)
    (hLU : pairLongLowerDot a c R r x z≤pairLongUpperDot b d R r ε x z) :
    (∫ y in pairLongDomainDot a b c d R r ε x z,g y) =
      ∫ y in pairLongLowerDot a c R r x z..pairLongUpperDot b d R r ε x z,g y := by
  rw [setIntegral_congr_set (pairLongDomain_ae_closed_dot a b c d R r ε x z),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hLU]

/-- Empty endpoint disorder makes the true integral vanish. -/
theorem pairLongDomain_integral_empty_dot (a b c d R r ε x z : ℝ) (g : ℝ→ℂ)
    (hLU : pairLongUpperDot b d R r ε x z<pairLongLowerDot a c R r x z) :
    (∫ y in pairLongDomainDot a b c d R r ε x z,g y)=0 := by
  rw [setIntegral_congr_set (pairLongDomain_ae_closed_dot a b c d R r ε x z),
    Icc_eq_empty_of_lt hLU,setIntegral_empty]

/-- The length of the *actual* interval is at most twice the shorter
midpoint-cell length. -/
theorem pairLongDomain_length_dot {a b c d R r ε x z : ℝ}
    (hLU : pairLongLowerDot a c R r x z≤pairLongUpperDot b d R r ε x z) :
    pairLongUpperDot b d R r ε x z-pairLongLowerDot a c R r x z≤2*(d-c) := by
  let L := pairLongLowerDot a c R r x z
  let U := pairLongUpperDot b d R r ε x z
  have hL := pairLongDomain_closed_data_dot (a:=a) (b:=b) (c:=c) (d:=d) (R:=R) (r:=r) (ε:=ε) (x:=x) (z:=z)
    (show L∈Icc L U from ⟨le_rfl,hLU⟩)
  have hU := pairLongDomain_closed_data_dot (a:=a) (b:=b) (c:=c) (d:=d) (R:=R) (r:=r) (ε:=ε) (x:=x) (z:=z)
    (show U∈Icc L U from ⟨hLU,le_rfl⟩)
  change U-L≤2*(d-c)
  linarith [hL.2.1.1,hU.2.1.2]

/-- Literal output support and midpoint difference bound of a pair
kernel with positive signed separations. The weak endpoint bounds
are exactly what the later integrated Schur estimate uses. -/
theorem pairLongDomain_support_dot {a b c d R r ε x z y : ℝ}
    (hr : 0<r) (hrR : r≤R)
    (hy : y∈pairLongDomainDot a b c d R r ε x z) :
    x∈Icc (a+R/2) (b+R) ∧ z∈Icc (c+r/2) (d+r) ∧
      (x-z)/2∈Icc (a-d) (b-c) ∧ |(x-z)/2|≤R := by
  have h := pairLongDomain_closed_data_dot
    ((pairLongDomain_sandwich_dot a b c d R r ε x z).2 hy)
  rcases h with ⟨hm,hm',hR,hr',_,_⟩
  change (a+R/2≤x ∧ x≤b+R) ∧ (c+r/2≤z ∧ z≤d+r) ∧
    (a-d≤(x-z)/2 ∧ (x-z)/2≤b-c) ∧ |(x-z)/2|≤R
  refine ⟨⟨by linarith [hm.1,hR.1],by linarith [hm.2,hR.2]⟩,
    ⟨by linarith [hm'.1,hr'.1],by linarith [hm'.2,hr'.2]⟩,
    ⟨by linarith [hm.1,hm'.2],by linarith [hm.2,hm'.1]⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith [hR.1,hR.2,hr'.1,hr'.2]

/-- Exact amplitude and derivative from the pair kernel. -/
def pairLongAmplitudeDot (x z y : ℝ) : ℝ := 1/((x-y)*(z-y))
def pairLongAmplitudeDerivDot (x z y : ℝ) : ℝ :=
  (x+z-2*y)/((x-y)*(z-y))^2

theorem pairLongAmplitude_deriv_dot {x z y : ℝ} (hx : 0<x-y) (hz : 0<z-y) :
    HasDerivAt (pairLongAmplitudeDot x z) (pairLongAmplitudeDerivDot x z y) y := by
  have hId : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id' y
  have hxD : HasDerivAt (fun t : ℝ => x-t) (-1:ℝ) y := hId.const_sub x
  have hzD : HasDerivAt (fun t : ℝ => z-t) (-1:ℝ) y := hId.const_sub z
  have hp : (x-y)*(z-y)≠0 := (mul_pos hx hz).ne'
  have h := (hxD.mul hzD).inv hp
  convert h using 1
  · funext t
    simp [pairLongAmplitudeDot,one_div]
  · unfold pairLongAmplitudeDerivDot
    congr 1
    ring

/-- On the true closed integration interval the amplitude is positive,
its derivative nonnegative, and its size is bounded by 1/(Rr). -/
theorem pairLongAmplitude_bounds_dot {a b c d R r ε x z y : ℝ}
    (hR : 0<R) (hr : 0<r)
    (hy : y∈Icc (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z)) :
    0≤pairLongAmplitudeDot x z y ∧
      0≤pairLongAmplitudeDerivDot x z y ∧ pairLongAmplitudeDot x z y≤1/(R*r) := by
  have h := pairLongDomain_closed_data_dot hy
  have hx : 0<x-y := hR.trans_le h.2.2.1.1
  have hz : 0<z-y := hr.trans_le h.2.2.2.1.1
  unfold pairLongAmplitudeDot pairLongAmplitudeDerivDot
  refine ⟨by positivity,div_nonneg (by linarith) (sq_nonneg _),?_⟩
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hR hr)
    (mul_le_mul h.2.2.1.1 h.2.2.2.1.1 hr.le hx.le)

#print axioms pairLongDomain_sandwich_dot
#print axioms pairLongDomain_closed_data_dot
#print axioms pairLongDomain_ae_closed_dot
#print axioms pairLongDomain_integral_dot
#print axioms pairLongDomain_integral_empty_dot
#print axioms pairLongDomain_length_dot
#print axioms pairLongDomain_support_dot
#print axioms pairLongAmplitude_deriv_dot
#print axioms pairLongAmplitude_bounds_dot
end Wigner.PaperOneTrapasso
