module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Compact convex vertical envelopes from finite entire convex graphs

For a nonempty compact convex K, the minimum of
y+n|q-x| over (x,y)∈K is a finite continuous convex function on the
whole line. The resulting epigraphs decrease to the vertical upward
closure. Reflecting only the region in the real axis gives the
concave upper approximation and its downward closure. There is no
unproved global extension of a convex function on a proper interval.
The argument uses nested compact fibres, including endpoints and
lower-dimensional compact convex sets.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Set Topology Real

def envelopeCost (n : ℕ) (q : ℝ) (z : ℂ) : ℝ :=
  z.im + (n:ℝ)*|q-z.re|

def lowerEnvelopeDot (K : Set ℂ) (n : ℕ) (q : ℝ) : ℝ :=
  sInf (envelopeCost n q '' K)

theorem envelopeCost_continuous (n : ℕ) (q : ℝ) :
    Continuous (envelopeCost n q) := by
  unfold envelopeCost
  fun_prop

theorem lowerEnvelope_attains {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (n : ℕ) (q : ℝ) :
    ∃ z ∈ K, lowerEnvelopeDot K n q = envelopeCost n q z ∧
      ∀ w ∈ K, envelopeCost n q z ≤ envelopeCost n q w := by
  obtain ⟨z,hz,hmin⟩ :=
    hK.exists_isMinOn hN (envelopeCost_continuous n q).continuousOn
  have hL : IsLeast (envelopeCost n q '' K) (envelopeCost n q z) := by
    refine ⟨mem_image_of_mem _ hz,?_⟩
    intro r hr
    change ∃ w ∈ K, envelopeCost n q w = r at hr
    obtain ⟨w,hw,he⟩ := hr
    rw [← he]
    exact (isMinOn_iff.mp hmin) w hw
  exact ⟨z,hz,hL.csInf_eq,isMinOn_iff.mp hmin⟩

theorem lowerEnvelope_le_cost {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (n : ℕ) (q : ℝ) {z : ℂ} (hz : z ∈ K) :
    lowerEnvelopeDot K n q ≤ envelopeCost n q z := by
  obtain ⟨w,_,he,hw⟩ := lowerEnvelope_attains hK hN n q
  rw [he]
  exact hw z hz

theorem lowerEnvelope_mono {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) {n m : ℕ} (hnm : n ≤ m) (q : ℝ) :
    lowerEnvelopeDot K n q ≤ lowerEnvelopeDot K m q := by
  obtain ⟨z,hz,he,_⟩ := lowerEnvelope_attains hK hN m q
  rw [he]
  refine (lowerEnvelope_le_cost hK hN n q hz).trans ?_
  unfold envelopeCost
  have hn' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hnm
  have hm' := mul_le_mul_of_nonneg_right hn' (abs_nonneg (q-z.re))
  linarith

theorem lowerEnvelope_convex {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    ConvexOn ℝ univ (lowerEnvelopeDot K n) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨u,hu,heu,_⟩ := lowerEnvelope_attains hK hN n x
  obtain ⟨v,hv,hev,_⟩ := lowerEnvelope_attains hK hN n y
  have hw : a • u + b • v ∈ K := hC hu hv ha hb hab
  have hAbs : |a*(x-u.re)+b*(y-v.re)| ≤
      a*|x-u.re|+b*|y-v.re| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
      abs_add_le (a*(x-u.re)) (b*(y-v.re))
  change lowerEnvelopeDot K n (a*x+b*y) ≤
    a*lowerEnvelopeDot K n x+b*lowerEnvelopeDot K n y
  calc
    _ ≤ envelopeCost n (a*x+b*y) (a • u+b • v) :=
      lowerEnvelope_le_cost hK hN n (a*x+b*y) hw
    _ = (a*u.im+b*v.im)+(n:ℝ)*|a*(x-u.re)+b*(y-v.re)| := by
      unfold envelopeCost
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul]
      rw [show a*x+b*y-(a*u.re+b*v.re) =
        a*(x-u.re)+b*(y-v.re) by ring]
    _ ≤ (a*u.im+b*v.im)+(n:ℝ)*(a*|x-u.re|+b*|y-v.re|) := by
      have hn' : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith [mul_le_mul_of_nonneg_left hAbs hn']
    _ = _ := by rw [heu,hev]; unfold envelopeCost; ring

theorem lowerEnvelope_continuous {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    Continuous (lowerEnvelopeDot K n) := by
  rw [← continuousOn_univ]
  simpa only [interior_univ] using
    (lowerEnvelope_convex hK hN hC n).continuousOn_interior

def lowerEnvelopeRegionDot (K : Set ℂ) (n : ℕ) : Set ℂ :=
  {z | lowerEnvelopeDot K n z.re ≤ z.im}

def upperVerticalClosureDot (K : Set ℂ) : Set ℂ :=
  {z | ∃ w ∈ K, w.re = z.re ∧ w.im ≤ z.im}

theorem lowerEnvelopeRegion_antitone {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) : Antitone (lowerEnvelopeRegionDot K) := by
  intro n m hnm z hz
  exact (lowerEnvelope_mono hK hN hnm z.re).trans hz

theorem lowerEnvelopeRegion_closed {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    IsClosed (lowerEnvelopeRegionDot K n) :=
  isClosed_le ((lowerEnvelope_continuous hK hN hC n).comp
    Complex.continuous_re) Complex.continuous_im

/-- The set limit follows by Cantor's nested compact-fibre theorem,
not by any assumed regularity of the boundary heights. -/
theorem lowerEnvelope_intersection {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) :
    (⋂ n : ℕ, lowerEnvelopeRegionDot K n) = upperVerticalClosureDot K := by
  ext z
  constructor
  · intro hz
    let T (n : ℕ) := K ∩ {w : ℂ | envelopeCost n z.re w ≤ z.im}
    have hcl (n : ℕ) : IsClosed (T n) :=
      hK.isClosed.inter (isClosed_le (envelopeCost_continuous n z.re) continuous_const)
    have h0 : IsCompact (T 0) :=
      hK.inter_right (isClosed_le (envelopeCost_continuous 0 z.re) continuous_const)
    have hn (n : ℕ) : (T n).Nonempty := by
      obtain ⟨w,hw,he,_⟩ := lowerEnvelope_attains hK hN n z.re
      have ht := mem_iInter.mp hz n
      change lowerEnvelopeDot K n z.re ≤ z.im at ht
      refine ⟨w,hw,?_⟩
      change envelopeCost n z.re w ≤ z.im
      rw [← he]
      exact ht
    have hs (n : ℕ) : T (n+1) ⊆ T n := by
      rintro w ⟨hw,hle⟩
      refine ⟨hw,?_⟩
      change envelopeCost (n+1) z.re w ≤ z.im at hle
      change envelopeCost n z.re w ≤ z.im
      refine le_trans ?_ hle
      unfold envelopeCost
      have hn' : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
      linarith [mul_le_mul_of_nonneg_right hn' (abs_nonneg (z.re-w.re))]
    obtain ⟨w,hw⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hs hn h0 hcl
    have hmem (n : ℕ) : w ∈ T n := mem_iInter.mp hw n
    have hcost (n : ℕ) : envelopeCost n z.re w ≤ z.im := (hmem n).2
    have hre : w.re = z.re := by
      by_contra hne
      have hp : 0 < |z.re-w.re| := abs_pos.mpr
        (sub_ne_zero.mpr (Ne.symm hne))
      obtain ⟨n,hn'⟩ := exists_nat_gt ((z.im-w.im)/|z.re-w.re|)
      have hstrict := (div_lt_iff₀ hp).mp hn'
      have hlim := hcost n
      unfold envelopeCost at hlim
      linarith
    exact ⟨w,(hmem 0).1,hre,by simpa [envelopeCost] using hcost 0⟩
  · rintro ⟨w,hw,hre,him⟩
    apply mem_iInter.mpr
    intro n
    refine (lowerEnvelope_le_cost hK hN n z.re hw).trans ?_
    simpa [envelopeCost,hre] using him

def reflectedRegionDot (K : Set ℂ) : Set ℂ := Complex.conjLIE '' K

def upperEnvelopeDot (K : Set ℂ) (n : ℕ) (q : ℝ) : ℝ :=
  -lowerEnvelopeDot (reflectedRegionDot K) n q

def upperEnvelopeRegionDot (K : Set ℂ) (n : ℕ) : Set ℂ :=
  {z | z.im ≤ upperEnvelopeDot K n z.re}

def lowerVerticalClosureDot (K : Set ℂ) : Set ℂ :=
  {z | ∃ w ∈ K, w.re = z.re ∧ z.im ≤ w.im}

theorem reflectedRegion_compact {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (reflectedRegionDot K) := hK.image Complex.conjLIE.continuous

theorem reflectedRegion_convex {K : Set ℂ} (hc : Convex ℝ K) :
    Convex ℝ (reflectedRegionDot K) := hc.linear_image Complex.conjLIE.toLinearEquiv.toLinearMap

theorem upperEnvelope_concave {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    ConcaveOn ℝ univ (upperEnvelopeDot K n) := by
  have he := lowerEnvelope_convex (reflectedRegion_compact hK)
    (hN.image Complex.conjLIE) (reflectedRegion_convex hC) n
  exact he.neg

theorem upperEnvelope_continuous {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    Continuous (upperEnvelopeDot K n) :=
  (lowerEnvelope_continuous (reflectedRegion_compact hK)
    (hN.image Complex.conjLIE) (reflectedRegion_convex hC) n).neg

theorem upperEnvelopeRegion_closed {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) (hC : Convex ℝ K) (n : ℕ) :
    IsClosed (upperEnvelopeRegionDot K n) :=
  isClosed_le Complex.continuous_im ((upperEnvelope_continuous hK hN hC n).comp
    Complex.continuous_re)

theorem upperEnvelopeRegion_antitone {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) : Antitone (upperEnvelopeRegionDot K) := by
  intro n m hnm z hz
  change z.im ≤ -lowerEnvelopeDot (reflectedRegionDot K) m z.re at hz
  exact hz.trans (neg_le_neg (lowerEnvelope_mono
    (reflectedRegion_compact hK) (hN.image Complex.conjLIE) hnm z.re))

theorem upperEnvelope_intersection {K : Set ℂ} (hK : IsCompact K)
    (hN : K.Nonempty) :
    (⋂ n : ℕ, upperEnvelopeRegionDot K n) = lowerVerticalClosureDot K := by
  ext z
  have he : z ∈ (⋂ n : ℕ, upperEnvelopeRegionDot K n) ↔
      Complex.conjLIE z ∈ (⋂ n : ℕ, lowerEnvelopeRegionDot (reflectedRegionDot K) n) := by
    simp only [mem_iInter,upperEnvelopeRegionDot,lowerEnvelopeRegionDot,
      mem_ofPred_eq,upperEnvelopeDot,Complex.conjLIE_apply,Complex.conj_re,Complex.conj_im]
    exact forall_congr' fun n => ⟨fun h => by linarith,fun h => by linarith⟩ 
  rw [he,lowerEnvelope_intersection (reflectedRegion_compact hK)
    (hN.image Complex.conjLIE)]
  constructor
  · rintro ⟨v,⟨w,hw,rfl⟩,hre,him⟩
    exact ⟨w,hw,by simpa using hre,by simpa using him⟩
  · rintro ⟨w,hw,hre,him⟩
    exact ⟨Complex.conjLIE w,mem_image_of_mem _ hw,
      by simpa using hre,by simpa using him⟩

/-- The union of upward and downward closures is the full vertical
projection slab, even at endpoint fibres. -/
theorem verticalClosures_union (K : Set ℂ) :
    upperVerticalClosureDot K ∪ lowerVerticalClosureDot K =
      {z : ℂ | z.re ∈ Complex.re '' K} := by
  ext z
  constructor
  · rintro (⟨w,hw,hre,_⟩|⟨w,hw,hre,_⟩) <;> exact ⟨w,hw,hre⟩
  · rintro ⟨w,hw,hre⟩
    rcases le_total w.im z.im with h|h
    · exact Or.inl ⟨w,hw,hre,h⟩
    · exact Or.inr ⟨w,hw,hre,h⟩

/-- Convexity, not an interior assumption, identifies the intersection
of the two vertical closures with the original compact convex set. -/
theorem verticalClosures_intersection {K : Set ℂ} (hC : Convex ℝ K) :
    upperVerticalClosureDot K ∩ lowerVerticalClosureDot K = K := by
  ext z
  constructor
  · rintro ⟨⟨u,hu,hure,hui⟩,⟨v,hv,hvre,hvi⟩⟩
    by_cases he : v.im = u.im
    · have hz : z = u := Complex.ext hure.symm (le_antisymm
        (he ▸ hvi) hui)
      exact hz.symm ▸ hu
    · have hd : 0 < v.im-u.im := sub_pos.mpr
        (lt_of_le_of_ne (hui.trans hvi) (Ne.symm he))
      let a : ℝ := (v.im-z.im)/(v.im-u.im)
      let b : ℝ := (z.im-u.im)/(v.im-u.im)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hvi) hd.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hui) hd.le
      have hab : a+b=1 := by
        dsimp [a,b]
        rw [← add_div,show v.im-z.im+(z.im-u.im)=v.im-u.im by ring,
          div_self hd.ne']
      have hcomb := hC hu hv ha hb hab
      have hz : a • u+b • v = z := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
          rw [hure,hvre,← add_mul,hab,one_mul]
        · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul]
          dsimp [a,b]
          calc
            _ = ((v.im-z.im)*u.im+(z.im-u.im)*v.im)/(v.im-u.im) := by ring
            _ = (z.im*(v.im-u.im))/(v.im-u.im) := by ring
            _ = _ := mul_div_cancel_right₀ _ hd.ne'
      exact hz ▸ hcomb
  · intro hz
    exact ⟨⟨z,hz,rfl,le_rfl⟩,⟨z,hz,rfl,le_rfl⟩⟩

#print axioms envelopeCost_continuous
#print axioms lowerEnvelope_attains
#print axioms lowerEnvelope_le_cost
#print axioms lowerEnvelope_mono
#print axioms lowerEnvelope_convex
#print axioms lowerEnvelope_continuous
#print axioms lowerEnvelopeRegion_antitone
#print axioms lowerEnvelopeRegion_closed
#print axioms lowerEnvelope_intersection
#print axioms reflectedRegion_compact
#print axioms reflectedRegion_convex
#print axioms upperEnvelope_concave
#print axioms upperEnvelope_continuous
#print axioms upperEnvelopeRegion_closed
#print axioms upperEnvelopeRegion_antitone
#print axioms upperEnvelope_intersection
#print axioms verticalClosures_union
#print axioms verticalClosures_intersection
end Wigner.PaperOneSpectral
