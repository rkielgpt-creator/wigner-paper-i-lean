module
public import LocalBandPiece
public import SupplementGraphWeyl
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! Global strongly continuous extension of the actual local unitary
family. Clipping changes neither its values on the support square
nor its value at the origin. The local strong-continuity theorem is
an explicit input from the physical graph construction. -/

noncomputable section
namespace Flandrin.Graph
open Set
open scoped Matrix Topology ContDiff

def localSquareDot (R : ℝ) : Set (ℝ × ℝ) :=
  Icc (-R) R ×ˢ Icc (-R) R

def localClipDot (R x : ℝ) : ℝ :=
  max (-R) (min R x)

theorem localClip_continuous_dot (R : ℝ) :
    Continuous (localClipDot R) := by
  unfold localClipDot
  fun_prop

theorem localClip_mem_dot {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    localClipDot R x ∈ Icc (-R) R := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem localClip_eq_dot {R x : ℝ} (hx : x ∈ Icc (-R) R) :
    localClipDot R x = x := by
  unfold localClipDot
  rw [min_eq_right hx.2, max_eq_right hx.1]

def localClipPairDot (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (localClipDot R p.1, localClipDot R p.2)

theorem localClipPair_continuous_dot (R : ℝ) :
    Continuous (localClipPairDot R) :=
  ((localClip_continuous_dot R).comp continuous_fst).prodMk
    ((localClip_continuous_dot R).comp continuous_snd)

theorem localClipPair_range_dot {R : ℝ} (hR : 0 ≤ R) (p : ℝ × ℝ) :
    localClipPairDot R p ∈ localSquareDot R :=
  ⟨localClip_mem_dot hR p.1, localClip_mem_dot hR p.2⟩

theorem localClipPair_eq_dot {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ localSquareDot R) : localClipPairDot R p = p :=
  Prod.ext (localClip_eq_dot hp.1) (localClip_eq_dot hp.2)

def clippedLocalFamilyDot {d : ℕ} (R : ℝ) (U : LocalFamily d) :
    LocalFamily d := fun x y => U (localClipDot R x) (localClipDot R y)

theorem clippedLocalFamily_eq_dot {d : ℕ} {R : ℝ} (U : LocalFamily d)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    clippedLocalFamilyDot R U x y = U x y := by
  unfold clippedLocalFamilyDot
  rw [localClip_eq_dot (abs_le.mp hx), localClip_eq_dot (abs_le.mp hy)]

theorem clippedLocalFamily_strong_dot {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (U : LocalFamily d) (hU : ∀ v, ContinuousOn
      (fun p : ℝ × ℝ => U p.1 p.2 v) (localSquareDot R)) :
    ∀ v, Continuous (fun p : ℝ × ℝ => clippedLocalFamilyDot R U p.1 p.2 v) := by
  intro v
  have hmaps : MapsTo (localClipPairDot R) univ (localSquareDot R) :=
    fun p _ => localClipPair_range_dot hR p
  have h := (hU v).comp (localClipPair_continuous_dot R).continuousOn hmaps
  exact continuousOn_univ.mp h

/-- The local family is the actual calibrated mixed quadratic graph,
not a new representative or a different phase choice. -/
def graphLocalQuadraticDot {d : ℕ} (P Q : Mat d) (p : ℝ × ℝ) : Mat d :=
  p.1 • P + p.2 • Q

theorem graphLocalQuadratic_symm_dot {d : ℕ} (P Q : Mat d)
    (hP : P.IsSymm) (hQ : Q.IsSymm) (p : ℝ × ℝ) :
    (graphLocalQuadraticDot P Q p).IsSymm := by
  change (p.1 • P + p.2 • Q)ᵀ = p.1 • P + p.2 • Q
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    hP.eq, hQ.eq]

def graphLocalFamilyDot {d : ℕ} (P Q : Mat d) : LocalFamily d :=
  fun x y => physical (graphLocalQuadraticDot P Q (x,y))

def clippedGraphLocalFamilyDot {d : ℕ} (R : ℝ) (P Q : Mat d) :
    LocalFamily d := clippedLocalFamilyDot R (graphLocalFamilyDot P Q)

theorem clippedGraphLocalFamily_eq_dot {d : ℕ} {R : ℝ} (P Q : Mat d)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    clippedGraphLocalFamilyDot R P Q x y =
      physical (graphLocalQuadraticDot P Q (x,y)) :=
  clippedLocalFamily_eq_dot (graphLocalFamilyDot P Q) hx hy

theorem clippedGraphLocalFamily_strong_dot {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (P Q : Mat d) (hU : ∀ v, ContinuousOn
      (fun p : ℝ × ℝ => physical (graphLocalQuadraticDot P Q p) v)
        (localSquareDot R)) :
    ∀ v, Continuous (fun p : ℝ × ℝ => clippedGraphLocalFamilyDot R P Q p.1 p.2 v) :=
  clippedLocalFamily_strong_dot hR (graphLocalFamilyDot P Q) hU

/-- Smooth saturation rather than a hard clamp. The plateau is
larger than the twice-shift window; the outer actual graph box
is larger again. No equality of a globally extended generator
or inverse generator is asserted here. -/
def graphShiftBumpDot (r : ℝ) (hr : 0 < r) : ContDiffBump (0:ℝ) :=
  ⟨14*r,15*r,by positivity,by linarith⟩

def smoothGraphShiftClipDot (r : ℝ) (hr : 0 < r) (x : ℝ) : ℝ :=
  graphShiftBumpDot r hr x * x

theorem smoothGraphShiftClip_contDiff_dot (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (smoothGraphShiftClipDot r hr) :=
  (graphShiftBumpDot r hr).contDiff.mul contDiff_id

theorem smoothGraphShiftClip_eq_dot {r : ℝ} (hr : 0 < r) {x : ℝ}
    (hx : |x| ≤ 14*r) : smoothGraphShiftClipDot r hr x = x := by
  unfold smoothGraphShiftClipDot
  rw [(graphShiftBumpDot r hr).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx), one_mul]

theorem smoothGraphShiftClip_range_dot {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |smoothGraphShiftClipDot r hr x| ≤ 15*r := by
  let b := graphShiftBumpDot r hr
  by_cases hx : |x| ≤ 15*r
  · change |b x*x| ≤ 15*r
    rw [abs_mul,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg x) b.le_one).trans hx
  · have hz : b x = 0 := by
      by_contra! h
      have hm : x ∈ Function.support (b : ℝ → ℝ) := h
      rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hm
      exact hx (le_of_lt hm)
    change |b x*x| ≤ 15*r
    rw [hz,zero_mul,abs_zero]
    positivity

def smoothGraphShiftPairDot (r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) : ℝ × ℝ :=
  (smoothGraphShiftClipDot r hr p.1, smoothGraphShiftClipDot r hr p.2)

theorem smoothGraphShiftPair_continuous_dot (r : ℝ) (hr : 0 < r) :
    Continuous (smoothGraphShiftPairDot r hr) :=
  (((smoothGraphShiftClip_contDiff_dot r hr).continuous).comp continuous_fst).prodMk
    (((smoothGraphShiftClip_contDiff_dot r hr).continuous).comp continuous_snd)

def smoothGraphLocalFamilyDot {d : ℕ} (r : ℝ) (hr : 0 < r) (P Q : Mat d) :
    LocalFamily d :=
  fun x y => graphLocalFamilyDot P Q
    (smoothGraphShiftClipDot r hr x) (smoothGraphShiftClipDot r hr y)

theorem smoothGraphLocalFamily_strong_dot {d : ℕ} {r : ℝ} (hr : 0 < r)
    (P Q : Mat d) (hU : ∀ v, ContinuousOn
      (fun p : ℝ × ℝ => physical (graphLocalQuadraticDot P Q p) v)
        (localSquareDot (15*r))) :
    ∀ v, Continuous (fun p : ℝ × ℝ => smoothGraphLocalFamilyDot r hr P Q p.1 p.2 v) := by
  intro v
  have hm : MapsTo (smoothGraphShiftPairDot r hr) univ (localSquareDot (15*r)) :=
    fun p _ => ⟨abs_le.mp (smoothGraphShiftClip_range_dot hr p.1),
      abs_le.mp (smoothGraphShiftClip_range_dot hr p.2)⟩
  exact continuousOn_univ.mp ((hU v).comp
    (smoothGraphShiftPair_continuous_dot r hr).continuousOn hm)

theorem smoothGraphLocalFamily_eq_dot {d : ℕ} {r : ℝ} (hr : 0 < r)
    (P Q : Mat d) {x y : ℝ} (hx : |x| ≤ 14*r) (hy : |y| ≤ 14*r) :
    smoothGraphLocalFamilyDot r hr P Q x y =
      physical (graphLocalQuadraticDot P Q (x,y)) := by
  unfold smoothGraphLocalFamilyDot graphLocalFamilyDot
  rw [smoothGraphShiftClip_eq_dot hr hx,smoothGraphShiftClip_eq_dot hr hy]

/-- The actual graph agrees on a whole open t-window about [-4,4]
even after both normalized shifts. This is the large argument of
the two-shift correlator, not just the bump support. -/
theorem graphShift_large_window_dot {r δ t h k : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (ht : |t| < 5)
    (hh : |h| ≤ 4) (hk : |k| ≤ 4) :
    |δ*(t+h+k)| < 13*r := by
  have hs : |t+h+k| < 13 := by
    have h1 := abs_add_le (t+h) k
    have h2 := abs_add_le t h
    linarith
  rw [abs_mul,abs_of_nonneg hδ]
  exact (mul_le_mul_of_nonneg_right hδr (abs_nonneg _)).trans_lt
    (by simpa [mul_comm] using mul_lt_mul_of_pos_left hs hr)

theorem smoothGraphLocalFamily_shift_window_dot {d : ℕ} {r δ t h k y : ℝ}
    (hr : 0 < r) (P Q : Mat d) (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (ht : |t| < 5) (hh : |h| ≤ 4) (hk : |k| ≤ 4) (hy : |y| ≤ 2*r) :
    smoothGraphLocalFamilyDot r hr P Q (δ*(t+h+k)) y =
      physical (graphLocalQuadraticDot P Q (δ*(t+h+k),y)) ∧
    smoothGraphLocalFamilyDot r hr P Q y (δ*(t+h+k)) =
      physical (graphLocalQuadraticDot P Q (y,δ*(t+h+k))) := by
  have hx : |δ*(t+h+k)| ≤ 14*r := by
    have h := graphShift_large_window_dot hr hδ hδr ht hh hk
    linarith
  have hy' : |y| ≤ 14*r := by linarith
  exact ⟨smoothGraphLocalFamily_eq_dot hr P Q hx hy',
    smoothGraphLocalFamily_eq_dot hr P Q hy' hx⟩

/-- The ordinary parameter product uses the max norm. A strictly
larger open ball thus contains the entire closed 15r graph box. -/
theorem graphLocalSquare_inside_ball_dot {r ρ : ℝ} (h : 15*r < ρ) :
    localSquareDot (15*r) ⊆ Metric.ball (0:ℝ × ℝ) ρ := by
  intro p hp
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_lt_iff]
  exact ⟨lt_of_le_of_lt (abs_le.mpr hp.1) h,
    lt_of_le_of_lt (abs_le.mpr hp.2) h⟩

theorem smoothGraphLocalFamily_strong_ball_dot {d : ℕ} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 15*r < ρ) (P Q : Mat d)
    (hU : ∀ v, ContinuousOn
      (fun p : ℝ × ℝ => physical (graphLocalQuadraticDot P Q p) v)
        (Metric.ball (0:ℝ × ℝ) ρ)) :
    ∀ v, Continuous (fun p : ℝ × ℝ => smoothGraphLocalFamilyDot r hr P Q p.1 p.2 v) :=
  smoothGraphLocalFamily_strong_dot hr P Q
    (fun v => (hU v).mono (graphLocalSquare_inside_ball_dot hρ))

#print axioms localClip_mem_dot
#print axioms localClipPair_range_dot
#print axioms clippedLocalFamily_eq_dot
#print axioms clippedLocalFamily_strong_dot
#print axioms graphLocalQuadratic_symm_dot
#print axioms clippedGraphLocalFamily_eq_dot
#print axioms clippedGraphLocalFamily_strong_dot
#print axioms smoothGraphShiftClip_contDiff_dot
#print axioms smoothGraphShiftClip_eq_dot
#print axioms smoothGraphShiftClip_range_dot
#print axioms smoothGraphLocalFamily_strong_dot
#print axioms graphLocalSquare_inside_ball_dot
#print axioms smoothGraphLocalFamily_strong_ball_dot
#print axioms graphShift_large_window_dot
#print axioms smoothGraphLocalFamily_shift_window_dot
end Flandrin.Graph
