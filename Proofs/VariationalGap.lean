module
public import StripComparison

@[expose] public section

/-!
Small-radius to large-radius comparison in §§4-5. The proof takes finite
approximate maximizers only at the smaller radius. It covers zero indices
without division by the energy parameter or passage to an infinite parameter.
-/
namespace Wigner.Strip.Decay
open Lean.Grind Std

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable (D : Decay R)

/-- One side of the least-upper-bound property of the scalar action. -/
def Approachable (V a J : R) : Prop :=
  ∀ δ : R, 0 < δ → ∃ p : R, 0 ≤ p ∧ J - δ ≤ D.action V a p

theorem slope_monotone {p q : R} (h : p ≤ q) : slope (D.E p) ≤ slope (D.E q) := by
  have h1 := D.anti h
  have h2 := D.pos p
  have h3 := D.pos q
  unfold slope
  exact fractions_le (by grind) (by grind) (by grind)

theorem slope_positive {p : R} (h : 0 ≤ p) : 0 ≤ slope (D.E p) := by
  have h1 := D.slope_monotone h
  have h2 : slope (D.E 0) = 0 := by
    rw [D.at_zero]
    unfold slope
    rw [Field.div_eq_mul_inv]
    grind
  rw [h2] at h1
  exact h1

theorem increase {p V W a : R} (hVW : V ≤ W) (hp : 0 ≤ p) :
    D.action V a p ≤ D.action W a p := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hVW (D.slope_positive hp)
  unfold action
  grind

theorem increase_scaled {p V W a : R} (hVW : V ≤ W) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    W * D.action V a p ≤ V * D.action W a p := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hVW (OrderedRing.mul_nonneg ha hp)
  unfold action
  grind

/-- For the low mode choose the better of an approximate maximizer and
    a fixed test p₀. Its action at W has a uniform surplus. -/
theorem raised_low {V W a J p₀ m K δ : R} (hV : 0 ≤ V) (hVW : V < W)
    (ha : 0 ≤ a) (hcut : 2*a ≤ V) (hJ : D.Approachable V a J)
    (hm : 0 < m) (hp₀ : 2*m ≤ p₀) (hbase : K ≤ W * slope (D.E p₀) - V*p₀)
    (hstop : W * slope (D.E (2*m)) ≤ K)
    (hδ : 0 < δ) (hgap : 4*W*δ ≤ (W-V)*K) :
    ∃ p : R, 2*m ≤ p ∧ J+3*δ ≤ D.action W a p := by
  obtain ⟨p,hp,happ⟩ := hJ δ hδ
  have hW : 0 < W := by grind
  have h0 := OrderedRing.mul_le_mul_of_nonneg_right hcut (show 0 ≤ p₀ by grind)
  have h1 : K ≤ D.action W a p₀ := by unfold action; grind
  have h2 := D.increase_scaled (Preorder.le_of_lt hVW) hp ha
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left happ (Preorder.le_of_lt hW)
  have h4 := le_trans h3 h2
  have step : ∀ r : R, 2*m ≤ r → K ≤ D.action W a r → D.action W a p ≤ D.action W a r →
      ∃ p : R, 2*m ≤ p ∧ J+3*δ ≤ D.action W a p := by
    intro r hr hk htop
    have h5 := OrderedRing.mul_le_mul_of_nonneg_left htop hV
    have h6 := OrderedRing.mul_le_mul_of_nonneg_left hk
      (OrderedAdd.sub_nonneg_iff.mpr (Preorder.le_of_lt hVW))
    refine ⟨r,hr,?_⟩
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hW).mp
    grind
  by_cases htop : D.action W a p ≤ D.action W a p₀
  · exact step p₀ hp₀ h1 htop
  · have hlarge : 2*m ≤ p := by
      by_cases hh : 2*m ≤ p
      · exact hh
      have h5 := OrderedRing.mul_le_mul_of_nonneg_left
        (D.slope_monotone (show p ≤ 2*m by grind)) (Preorder.le_of_lt hW)
      have h6 := OrderedRing.mul_nonneg ha hp
      unfold action at htop h1
      grind
    exact step p hlarge (by grind) (le_refl _)

/-- Uniform comparison with the lower-radius actions and residual Gaussian. -/
theorem raised_pair {V W a b J J' p₀ m K δ c : R} (hV : 0 ≤ V) (hVW : V < W)
    (ha : 0 ≤ a) (hcut : 2*a ≤ V) (hab : a ≤ b)
    (hJ : D.Approachable V a J) (hJ' : D.Approachable V b J')
    (hm : 0 < m) (hp₀ : 2*m ≤ p₀) (hbase : K ≤ W * slope (D.E p₀) - V*p₀)
    (hstop : W * slope (D.E (2*m)) ≤ K)
    (hδ : 0 < δ) (hgap : 4*W*δ ≤ (W-V)*K)
    (hmc : m ≤ c) (hc : 2*D.E c = 1) :
    ∃ t u : R, m ≤ t ∧ m ≤ u ∧
      (0 < (1-D.E m)^2 ∧ (1-D.E m)^2 ≤ pair (D.E t) (D.E u)) ∧
      (J+J')/2+δ-c*(b-a) ≤ W*pair (D.E t) (D.E u)-a*t-b*u := by
  obtain ⟨p,hp,h1⟩ := D.raised_low hV hVW ha hcut hJ hm hp₀ hbase hstop hδ hgap
  obtain ⟨q,hq,h2⟩ := hJ' δ hδ
  have h3 := le_trans h2 (D.increase (a:=b) (Preorder.le_of_lt hVW) hq)
  obtain ⟨t,u,ht,hu,_,hbound,h4⟩ := D.comparison
    (show 0 ≤ W by grind) hab hq hm hp hmc hc
  refine ⟨t,u,ht,hu,hbound,?_⟩
  have h5 := div_cancel_pos (D.action W a p + D.action W b q) (b:=2) (by grind)
  have h6 := div_cancel_pos (J+J') (b:=2) (by grind)
  grind

/-- The only local regularity used for the weight. For tanh, the first clause
    comes from derivative one at zero and the second from continuity there. -/
structure LocalSlope : Prop where
  tangent : ∀ V W : R, 0 ≤ V → V < W →
    ∃ p : R, 0 < p ∧ V*p < W*slope (D.E p)
  small : ∀ W K b : R, 0 < W → 0 < K → 0 < b →
    ∃ r : R, 0 < r ∧ r ≤ b ∧ W*slope (D.E r) ≤ K

/-- Quantified action surplus for all pairs of nonnegative indices with
    the first below the turning threshold. Constants are uniform in a,b. -/
theorem action_gap {V W c : R} (hV : 0 ≤ V) (hVW : V < W)
    (hc : 2*D.E c = 1) (hlocal : D.LocalSlope) :
    ∃ m δ κ : R, 0 < m ∧ 0 < δ ∧ 0 < κ ∧
      ∀ a b J J' : R, 0 ≤ a → 2*a ≤ V → a ≤ b →
      D.Approachable V a J → D.Approachable V b J' →
      ∃ t u : R, m ≤ t ∧ m ≤ u ∧ κ ≤ pair (D.E t) (D.E u) ∧
        (J+J')/2+δ-c*(b-a) ≤ W*pair (D.E t) (D.E u)-a*t-b*u := by
  have hW : 0 < W := by grind
  have hc0 : 0 < c := by
    by_cases ok : 0 < c
    · exact ok
    have h := D.anti (show c ≤ 0 by grind)
    rw [D.at_zero] at h
    grind
  obtain ⟨p₀,hp₀,hgain⟩ := hlocal.tangent V W hV hVW
  let K := W*slope (D.E p₀) - V*p₀
  have hK : 0 < K := by unfold K; grind
  have hb : ∃ b : R, 0 < b ∧ b ≤ p₀ ∧ b ≤ 2*c := by
    by_cases h : p₀ ≤ 2*c
    · exact ⟨p₀,hp₀,le_refl _,h⟩
    · exact ⟨2*c,by grind,by grind,le_refl _⟩
  obtain ⟨b,hb1,hb2,hb3⟩ := hb
  obtain ⟨r,hr1,hr2,hr3⟩ := hlocal.small W K b hW hK hb1
  let m := r/2
  have hm2 : m*2=r := div_cancel_pos r (by grind)
  have hm : 0 < m := by grind
  have hmp : 2*m ≤ p₀ := by grind
  have hmc : m ≤ c := by grind
  have hstop : W*slope (D.E (2*m)) ≤ K := by rw [show 2*m=r by grind]; exact hr3
  let δ := (W-V)*K/(4*W)
  have h4W : 0 < 4*W := by grind
  have hδ1 : δ*(4*W)=(W-V)*K := div_cancel_pos _ h4W
  have hδ : 0 < δ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right h4W).mp
    rw [Semiring.zero_mul,hδ1]
    exact OrderedRing.mul_pos (by grind) hK
  have hgap : 4*W*δ ≤ (W-V)*K := by rw [CommSemiring.mul_comm, hδ1]; exact le_refl _
  have hκ := (D.pair_uniform hm (le_refl m) (le_refl m)).1
  refine ⟨m,δ,(1-D.E m)^2,hm,hδ,hκ,?_⟩
  intro a b' J J' ha hcut hab hJ hJ'
  obtain ⟨t,u,ht,hu,⟨_,hbnd⟩,hmain⟩ :=
    D.raised_pair hV hVW ha hcut hab hJ hJ' hm hmp (le_refl K) hstop hδ hgap hmc hc
  exact ⟨t,u,ht,hu,hbnd,hmain⟩

/-- The elementary exponential supporting-line inequality suffices for
    both local-slope properties. -/
theorem slope_sandwich (htan : ∀ t : R, 1-2*t ≤ D.E t) {r : R} (hr : 0 < r) :
    r ≤ (1+r)*slope (D.E r) ∧ slope (D.E r) ≤ 2*r := by
  have he := D.pos r
  have hd : 0 < 1+D.E r := by grind
  have h0 : slope (D.E r)*(1+D.E r)=1-D.E r := div_cancel_pos _ hd
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (htan (-r)) (Preorder.le_of_lt he)
  have h2 : D.E (-r)*D.E r=1 := by
    rw [← D.add, show -r+r=0 by grind, D.at_zero]
  rw [h2] at h1
  have h3 := htan r
  have h4 := OrderedRing.mul_pos hr he
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
    rw [Semiring.mul_assoc, h0]
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
    rw [h0]
    grind

theorem local_slope_of_tangent (htan : ∀ t : R, 1-2*t ≤ D.E t) : D.LocalSlope := by
  constructor
  · intro V W hV hVW
    have hW : 0 < W := by grind
    have h2W : 0 < 2*W := by grind
    let p := (W-V)/(2*W)
    have he : p*(2*W)=W-V := div_cancel_pos _ h2W
    have hp : 0 < p := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right h2W).mp
      rw [Semiring.zero_mul,he]
      grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hVW)
      (Preorder.le_of_lt hp)
    have h2 : V*(1+p) < W := by grind
    have h3 := (D.slope_sandwich htan hp).1
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 hV
    have h5 : 0 < slope (D.E p) := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < 1+p by grind)).mp
      rw [Semiring.mul_zero]
      exact Preorder.lt_of_lt_of_le hp h3
    have h6 := OrderedRing.mul_lt_mul_of_pos_right h2 h5
    rw [Semiring.mul_assoc] at h6
    exact ⟨p,hp,Preorder.lt_of_le_of_lt h4 h6⟩
  · intro W K b hW hK hb
    have h2W : 0 < 2*W := by grind
    let z := K/(2*W)
    have he : z*(2*W)=K := div_cancel_pos _ h2W
    have hz : 0 < z := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right h2W).mp
      rw [Semiring.zero_mul,he]
      exact hK
    have hex : ∃ r : R, 0 < r ∧ r ≤ b ∧ r ≤ z := by
      by_cases h : b ≤ z
      · exact ⟨b,hb,le_refl _,h⟩
      · exact ⟨z,hz,by grind,le_refl _⟩
    obtain ⟨r,hr,hrb,hrz⟩ := hex
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (D.slope_sandwich htan hr).2
      (Preorder.le_of_lt hW)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hrz (Preorder.le_of_lt h2W)
    rw [he] at h2
    exact ⟨r,hr,hrb,by grind⟩

#print axioms raised_pair
#print axioms action_gap
#print axioms local_slope_of_tangent
end Wigner.Strip.Decay
