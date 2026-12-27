module
public import HermiteHighTail
public import HermiteScale

@[expose] public section

/-!
# Uniform physical Hermite tails above the turning threshold

A single bound also works for every mode when h is bounded below.
The finitely many modes outside the moment argument have positive tails
at a common positive scale, by the monic product and exact scaling.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology

theorem tail_finite {R d : ℝ} (hr : 0 ≤ R) (hd : 0 < d) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≤ N, ∀ h : ℝ, d ≤ h → c ≤ hermiteTail h n R := by
  obtain ⟨j,_,hj⟩ := (Finset.range (N+1)).exists_min_image (fun i => hermiteTail d i R)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨hermiteTail d j R, tail_pos hd j R, ?_⟩
  intro n hn h hh
  exact (hj n (Finset.mem_range.mpr (by omega))).trans (tail_mono_scale hr hd hh n)

theorem uniform_upper_regime {R S H : ℝ} (hr : 0 ≤ R) (hrs : R < S) (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h → (S^2 ≤ 2*h*n ∨ H ≤ h) →
      c ≤ hermiteTail h n R := by
  have hs := hr.trans_lt hrs
  obtain ⟨c,hc,hg⟩ := high_tail_eventually hs ((sq_lt_sq₀ hr hs.le).mpr hrs)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  obtain ⟨M,hM⟩ := exists_nat_gt (S^2/(2*H))
  let L := N+M+1
  have hL : (0:ℝ) < L := by exact_mod_cast (show 0 < L by unfold L; omega)
  let d := min H (S^2/(2*L))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨b,hb,hf⟩ := tail_finite hr hd L
  refine ⟨min b c, lt_min hb hc, ?_⟩
  intro h n hh hcase
  rcases le_total n L with hn|hn
  · apply (min_le_left _ _).trans
    apply hf n hn h
    rcases hcase with he|he
    · apply (min_le_right _ _).trans
      rw [div_le_iff₀ (by positivity)]
      have hnh : (n:ℝ) ≤ L := by exact_mod_cast hn
      linarith only [he, mul_le_mul_of_nonneg_left hnh hh.le]
    · exact (min_le_left _ _).trans he
  · apply (min_le_right _ _).trans
    apply hN n (by unfold L at hn; omega) h hh
    rcases hcase with he|he
    · exact he
    · have hmn : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by unfold L at hn; omega)
      have hw := (div_lt_iff₀ (by positivity : 0 < 2*H)).mp (hM.trans_le hmn)
      linarith only [hw, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

/-- Both uniform regimes in the manuscript with a common positive constant. -/
theorem hermite_tail_high {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h → (S^2/2 ≤ (n:ℝ)*h ∨ 1 ≤ h) →
      c ≤ hermiteTail h n R := by
  obtain ⟨c,hc,ht⟩ := uniform_upper_regime hr hrs one_pos
  refine ⟨c,hc,fun h n hh hn => ht h n hh ?_⟩
  exact hn.imp (fun he => by linarith) id

theorem tail_fixed_scale {h R : ℝ} (hh : 0 < h) (hr : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ hermiteTail h n R := by
  obtain ⟨c,hc,ht⟩ := uniform_upper_regime hr (show R < R+1 by linarith) hh
  exact ⟨c,hc,fun n => ht h n hh (Or.inr le_rfl)⟩

#print axioms tail_finite
#print axioms uniform_upper_regime
#print axioms hermite_tail_high
#print axioms tail_fixed_scale
end Wigner.Fock
