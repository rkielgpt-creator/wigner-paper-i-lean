module
public import PaperOneTrapassoLongPairDomain
public import PaperOneTrapassoSmoothMidpointCurvature

@[expose] public section

/-!
# True gap and endpoint remainder for long-cell oscillatory pairs

Smooth convex stage, Trapasso arXiv:2612.40076v1, Lemma 4.7. The
actual closed midpoint interval contains the fixed gap between
distinct ordered cells, with identical-cell case included. The
remainder lies in the two cells. Its nonnegative curvature integral
is bounded using only each actual triple-cell stopping condition.
No unrelated endpoint-error estimate is assumed.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped Interval

def pairLongGapDot (a b c d : ℝ) : Set ℝ :=
  if b≤c then Icc b c else if d≤a then Icc d a else ∅

def pairLongBetweenDot (x z y : ℝ) : Set ℝ :=
  Icc (min ((x+y)/2) ((z+y)/2)) (max ((x+y)/2) ((z+y)/2))

/-- Distinct ordered disjoint cell interiors, or identical cells,
give the exact set inclusion. Endpoint overlaps are harmless:
each gap is a closed interval, and the remainder avoids the gap. -/
theorem pairLongGap_geometry_dot {a b c d x z y : ℝ}
    (_hab : a<b) (_hcd : c<d)
    (hOrder : b≤c ∨ d≤a ∨ (a=c ∧ b=d))
    (hm : (x+y)/2∈Icc a b) (hm' : (z+y)/2∈Icc c d) :
    pairLongGapDot a b c d ⊆ pairLongBetweenDot x z y ∧
      pairLongBetweenDot x z y \ pairLongGapDot a b c d ⊆ Icc a b ∪ Icc c d := by
  unfold pairLongGapDot pairLongBetweenDot
  by_cases hbc : b≤c
  · rw [ite_eq_left hbc,min_eq_left (hm.2.trans (hbc.trans hm'.1)),
      max_eq_right (hm.2.trans (hbc.trans hm'.1))]
    constructor
    · intro t ht
      exact ⟨hm.2.trans ht.1,ht.2.trans hm'.1⟩
    · intro t ht
      by_cases htb : t≤b
      · exact Or.inl ⟨hm.1.trans ht.1.1,htb⟩
      · apply Or.inr
        have htc : c≤t := by
          by_contra h
          exact ht.2 ⟨(lt_of_not_ge htb).le,(lt_of_not_ge h).le⟩
        exact ⟨htc,ht.1.2.trans hm'.2⟩
  · rw [ite_eq_right hbc]
    by_cases hda : d≤a
    · rw [ite_eq_left hda,min_eq_right (hm'.2.trans (hda.trans hm.1)),
        max_eq_left (hm'.2.trans (hda.trans hm.1))]
      constructor
      · intro t ht
        exact ⟨hm'.2.trans ht.1,ht.2.trans hm.1⟩
      · intro t ht
        by_cases htd : t≤d
        · exact Or.inr ⟨hm'.1.trans ht.1.1,htd⟩
        · apply Or.inl
          have hta : a≤t := by
            by_contra h
            exact ht.2 ⟨(lt_of_not_ge htd).le,(lt_of_not_ge h).le⟩
          exact ⟨hta,ht.1.2.trans hm.2⟩
    · rw [ite_eq_right hda]
      have he : a=c ∧ b=d := hOrder.resolve_left hbc |>.resolve_left hda
      refine ⟨empty_subset _,?_⟩
      intro t ht
      apply Or.inl
      refine ⟨(le_min hm.1 (by simpa only [he.1] using hm'.1)).trans ht.1.1,?_⟩
      exact ht.1.2.trans (max_le hm.2 (by simpa only [he.2] using hm'.2))

theorem pairLongGap_measurable_dot (a b c d : ℝ) :
    MeasurableSet (pairLongGapDot a b c d) := by
  unfold pairLongGapDot
  split_ifs <;> first | exact measurableSet_Icc | exact MeasurableSet.empty

theorem pairLongGap_continuous_integrable_dot (a b c d : ℝ) (κ : ℝ→ℝ)
    (hκ : Continuous κ) :
    IntegrableOn κ (pairLongGapDot a b c d) ∧
      IntegrableOn (fun t => t*κ t) (pairLongGapDot a b c d) := by
  unfold pairLongGapDot
  split_ifs
  · exact ⟨hκ.integrableOn_Icc,(continuous_id.mul hκ).integrableOn_Icc⟩
  · exact ⟨hκ.integrableOn_Icc,(continuous_id.mul hκ).integrableOn_Icc⟩
  · simp

/-- The actual midpoint interval lies at least r/2 to the right of
the common input variable. -/
theorem pairLongBetween_separation_dot {a b c d R r ε x z y : ℝ}
    (hrR : r≤R)
    (hy : y∈Icc (pairLongLowerDot a c R r x z) (pairLongUpperDot b d R r ε x z)) :
    ∀ t∈pairLongBetweenDot x z y, r/2≤t-y := by
  have h := pairLongDomain_closed_data_dot hy
  have h1 : y+r/2≤(x+y)/2 := by linarith [h.2.2.1.1]
  have h2 : y+r/2≤(z+y)/2 := by linarith [h.2.2.2.1.1]
  intro t ht
  have hh : y+r/2≤t := (le_min h1 h2).trans ht.1
  linarith

/-- Integrating the true triple-cell stop bound over the smaller
original cell gives the same upper curvature mass. -/
theorem actual_cell_curvature_mass_dot {a b : ℝ} (hab : a<b) (κ : ℝ→ℝ)
    (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStop : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1) :
    (∫ t in Icc a b,κ t)≤1/(b-a)^2 := by
  have hsub : Icc a b⊆cellTripleDot a b := by
    intro t ht
    change a-(b-a)≤t ∧ t≤b+(b-a)
    constructor <;> linarith [ht.1,ht.2]
  have hM : (∫ t in Icc a b,κ t)≤∫ t in cellTripleDot a b,κ t :=
    setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
      (Filter.Eventually.of_forall hsub)
  refine hM.trans ?_
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).2
  linarith [hStop,mul_comm ((b-a)^2) (∫ t in cellTripleDot a b,κ t)]

/-- A remainder subset of an actual interval with a literal linear
weight upper bound. -/
theorem pairLong_remainder_piece_bound_dot {A B y C : ℝ}
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E⊆Icc A B)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hC : 0≤C) (hBound : ∀ t∈E,t-y≤C) :
    (∫ t in E,(t-y)*κ t)≤C*(∫ t in Icc A B,κ t) := by
  have hW : Continuous (fun t : ℝ => (t-y)*κ t) := (continuous_id.sub continuous_const).mul hκ
  have hWI : IntegrableOn (fun t => (t-y)*κ t) E := hW.integrableOn_Icc.mono_set hsub
  have hKI : IntegrableOn κ E := hκ.integrableOn_Icc.mono_set hsub
  have hCI : IntegrableOn (fun t => C*κ t) E := hKI.const_mul C
  calc
    _ ≤ ∫ t in E,C*κ t := setIntegral_mono_on hWI hCI hE
      (fun t ht => mul_le_mul_of_nonneg_right (hBound t ht) (hκ0 t))
    _ = C*(∫ t in E,κ t) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
        (Filter.Eventually.of_forall hsub)) hC

/-- Literal gap decomposition and endpoint curvature remainder.
The geometry, nonnegativity, and actual stop bound prove an
absolute error at most 4 N / t. -/
theorem pairLong_gap_remainder_dot {a b c d N ε x z y : ℝ}
    (hab : a<b) (hcd : c<d) (hts : d-c≤b-a) (hN : 1≤N)
    (hOrder : b≤c ∨ d≤a ∨ (a=c ∧ b=d))
    (hy : y∈Icc (pairLongLowerDot a c (N*(b-a)) (N*(d-c)) x z)
      (pairLongUpperDot b d (N*(b-a)) (N*(d-c)) ε x z))
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ t,0≤κ t)
    (hStopI : (b-a)^2*(∫ t in cellTripleDot a b,κ t)≤1)
    (hStopJ : (d-c)^2*(∫ t in cellTripleDot c d,κ t)≤1) :
    let G := pairLongGapDot a b c d
    let L := pairLongBetweenDot x z y
    let ρ := ∫ t in L\G,(t-y)*κ t
    (∫ t in L,(t-y)*κ t)=(∫ t in G,(t-y)*κ t)+ρ ∧
      0≤ρ ∧ ρ≤4*N/(d-c) ∧ (∀ t∈G,N*(d-c)/2≤t-y) := by
  dsimp only
  let s := b-a
  let t := d-c
  let R := N*s
  let r := N*t
  let G := pairLongGapDot a b c d
  let L := pairLongBetweenDot x z y
  let E := L\G
  let W : ℝ→ℝ := fun q => (q-y)*κ q
  have hs : 0<s := sub_pos.mpr hab
  have ht : 0<t := sub_pos.mpr hcd
  have hn : 0<N := zero_lt_one.trans_le hN
  have hR : 0<R := mul_pos hn hs
  have hr : 0<r := mul_pos hn ht
  have hrR : r≤R := mul_le_mul_of_nonneg_left hts hn.le
  have hdata := pairLongDomain_closed_data_dot hy
  have hGeo := pairLongGap_geometry_dot hab hcd hOrder hdata.1 hdata.2.1
  have hSep : ∀ q∈L,r/2≤q-y := pairLongBetween_separation_dot hrR hy
  have hGM : MeasurableSet G := pairLongGap_measurable_dot a b c d
  have hLM : MeasurableSet L := measurableSet_Icc
  have hEM : MeasurableSet E := hLM.diff hGM
  have hW : Continuous W := (continuous_id.sub continuous_const).mul hκ
  have hWL : IntegrableOn W L := hW.integrableOn_Icc
  have hWE : IntegrableOn W E := hWL.mono_set sdiff_subset
  have hRho0 : 0≤∫ q in E,W q := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hEM] with q hq
    exact mul_nonneg (by linarith [hSep q hq.1]) (hκ0 q)
  have hDec : (∫ q in L,W q)=(∫ q in G,W q)+(∫ q in E,W q) := by
    have hh := setIntegral_sdiff hGM hWL hGeo.1
    change (∫ q in E,W q)=(∫ q in L,W q)-(∫ q in G,W q) at hh
    linarith
  let Ei := E∩Icc a b
  let Ej := E\Icc a b
  have hEiM : MeasurableSet Ei := hEM.inter measurableSet_Icc
  have hEjM : MeasurableSet Ej := hEM.diff measurableSet_Icc
  have hEi : Ei⊆Icc a b := inter_subset_right
  have hEj : Ej⊆Icc c d := by
    intro q hq
    exact (hGeo.2 hq.1).resolve_left hq.2
  have hsi : s≤R := by dsimp [R]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hN)]
  have htj : t≤r := by dsimp [r]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hN)]
  have hBi (q : ℝ) (hq : q∈Ei) : q-y≤2*R := by
    have hmq : q≤b := hq.2.2
    have hm : a≤(x+y)/2 := hdata.1.1
    have hsep : x-y≤2*R := hdata.2.2.1.2
    dsimp [s] at hsi
    linarith
  have hBj (q : ℝ) (hq : q∈Ej) : q-y≤2*r := by
    have hmq : q≤d := (hEj hq).2
    have hm : c≤(z+y)/2 := hdata.2.1.1
    have hsep : z-y≤2*r := hdata.2.2.2.1.2
    dsimp [t] at htj
    linarith
  have hi := pairLong_remainder_piece_bound_dot Ei hEiM hEi κ hκ hκ0
    (show 0≤2*R by positivity) hBi
  have hj := pairLong_remainder_piece_bound_dot Ej hEjM hEj κ hκ hκ0
    (show 0≤2*r by positivity) hBj
  have hRho_split : (∫ q in Ei,W q)+(∫ q in Ej,W q)=∫ q in E,W q :=
    integral_inter_add_sdiff measurableSet_Icc hWE
  have hMassI := actual_cell_curvature_mass_dot hab κ hκ hκ0 hStopI
  have hMassJ := actual_cell_curvature_mass_dot hcd κ hκ hκ0 hStopJ
  have hRes : (∫ q in E,W q)≤4*N/t := by
    rw [← hRho_split]
    calc
      _ ≤ 2*R*(∫ q in Icc a b,κ q)+2*r*(∫ q in Icc c d,κ q) := add_le_add hi hj
      _ ≤ 2*R*(1/s^2)+2*r*(1/t^2) := add_le_add
        (mul_le_mul_of_nonneg_left hMassI (by positivity))
        (mul_le_mul_of_nonneg_left hMassJ (by positivity))
      _ = 2*N/s+2*N/t := by dsimp [R,r]; field_simp [hs.ne',ht.ne']
      _ ≤ 2*N/t+2*N/t := add_le_add
        (div_le_div_of_nonneg_left (show 0≤2*N by positivity) ht hts) le_rfl
      _ = _ := by ring
  refine ⟨hDec,hRho0,hRes,?_⟩
  exact fun q hq => hSep q (hGeo.1 hq)

#print axioms pairLongGap_geometry_dot
#print axioms pairLongGap_measurable_dot
#print axioms pairLongGap_continuous_integrable_dot
#print axioms pairLongBetween_separation_dot
#print axioms actual_cell_curvature_mass_dot
#print axioms pairLong_remainder_piece_bound_dot
#print axioms pairLong_gap_remainder_dot
end Wigner.PaperOneTrapasso
