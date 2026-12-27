module
public import HermiteUniformTail

@[expose] public section

/-!
# From a pointwise action estimate to the exterior integral

Split at an intermediate squared radius. Integrate the pointwise
estimate on a fixed interval in the first range and use the uniform
upper-regime estimate in the second.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set

private theorem action_nonneg {V a : ℝ} (hv : 0 ≤ V) (ha : 0 ≤ a) :
    0 ≤ cost V a := by
  apply le_csSup
  · refine ⟨V,?_⟩
    rintro y ⟨t,ht,rfl⟩
    have ht' : 0 ≤ t := ht
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_right hv (tanh_lt_one t).le)
  · exact ⟨0, mem_Ici.mpr le_rfl, by simp⟩

private def loss (S : ℝ) := exp 2 * (S^2/2+1) * √π

private theorem loss_pos (S : ℝ) : 0 < loss S := by unfold loss; positivity

private theorem loss_bound {S h : ℝ} {n : ℕ} (hh' : h ≤ 1)
    (hn : 2*(n:ℝ)*h ≤ S^2) :
    h * (exp 2 * ((n:ℝ)+1) * √(π*h)) ≤ loss S := by
  have h₁ : ((n:ℝ)+1)*h ≤ S^2/2+1 := by linarith
  have h₂ : √(π*h) ≤ √π := Real.sqrt_le_sqrt (mul_le_of_le_one_right pi_pos.le hh')
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (exp_pos 2).le)
    h₂ (sqrt_nonneg _) (by positivity))
  exact le_of_eq (by ring)

private theorem interval_mass {R T S h : ℝ} {n : ℕ} (hr : 0 ≤ R) (hrt : R < T)
    (hts : T < S) (hh : 0 < h) (hh' : h ≤ 1) (hn : 2*(n:ℝ)*h ≤ T^2)
    (hp : ∀ x ∈ Icc T S, exp (-cost (S^2) ((n:ℝ)*h)/h) ≤
      exp 2 * ((n:ℝ)+1) * √(π*h) * ‖hermite h n x‖^2) :
    ((S-T)/loss S) * h * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R := by
  let B := h * exp (-cost (S^2) ((n:ℝ)*h)/h) / loss S
  have hs : 2*(n:ℝ)*h ≤ S^2 :=
    hn.trans (pow_le_pow_left₀ (hr.trans hrt.le) hts.le _)
  have h₁ (x : ℝ) (hx : x ∈ Icc T S) : B ≤ ‖hermite h n x‖^2 := by
    apply (div_le_iff₀ (loss_pos S)).mpr
    apply (mul_le_mul_of_nonneg_left (hp x hx) hh.le).trans
    rw [← mul_assoc, mul_comm (‖_‖^2)]
    exact mul_le_mul_of_nonneg_right (loss_bound hh' hs) (sq_nonneg _)
  have hi := integrable_of_integral_eq_one (hermite_mass hh n)
  have hi' : IntegrableOn (fun _ => B) (Icc T S) := integrableOn_const measure_Icc_lt_top.ne
  have hw := setIntegral_mono_on hi' hi.integrableOn measurableSet_Icc h₁
  rw [setIntegral_const, volume_real_Icc, max_eq_left (sub_nonneg.mpr hts.le), smul_eq_mul] at hw
  have hsub : Icc T S ⊆ {x : ℝ | R < |x|} :=
    fun x hx => (hrt.trans_le hx.1).trans_le (le_abs_self x)
  apply le_trans _ (hw.trans (setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hsub hx)))
  exact le_of_eq (by unfold B; ring)

theorem hermite_tail_low_of_pointwise
    (point : ∀ {x V h : ℝ} {n : ℕ}, 0 < h → 0 < x → 2*(n:ℝ)*h ≤ x^2 → x^2 ≤ V →
      exp (-cost V ((n:ℝ)*h)/h) ≤ exp 2 * ((n:ℝ)+1) * √(π*h) * ‖hermite h n x‖^2)
    {R S : ℝ} (hr : 0 ≤ R) (hrs : R < S) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : ℝ) (n : ℕ), 0 < h → h ≤ 1 →
      c * h * exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ hermiteTail h n R := by
  obtain ⟨T,hrt,hts⟩ := exists_between hrs
  have ht := hr.trans_lt hrt
  obtain ⟨c,hc,hg⟩ := hermite_tail_high hr hrt
  let b := (S-T)/loss S
  have hb : 0 < b := div_pos (sub_pos.mpr hts) (loss_pos S)
  refine ⟨min b c, lt_min hb hc, ?_⟩
  intro h n hh hh'
  rcases le_total (2*(n:ℝ)*h) (T^2) with hn|hn
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left b c) hh.le) (exp_pos _).le)
      (interval_mass hr hrt hts hh hh' hn ?_)
    intro x hx
    have hx' := ht.trans_le hx.1
    exact point hh hx' (hn.trans (pow_le_pow_left₀ ht.le hx.1 2))
      (pow_le_pow_left₀ hx'.le hx.2 2)
  · have he : exp (-cost (S^2) ((n:ℝ)*h)/h) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (action_nonneg (sq_nonneg _) (by positivity))) hh.le)
    have h₁ : 0 ≤ min b c := (lt_min hb hc).le
    exact (mul_le_of_le_one_right (mul_nonneg h₁ hh.le) he).trans
      ((mul_le_of_le_one_right h₁ hh').trans
        ((min_le_right b c).trans (hg h n hh (Or.inl (by linarith)))))

#print axioms hermite_tail_low_of_pointwise
end Wigner.Fock
