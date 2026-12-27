module
public import OpposingWideIBP

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set MeasureTheory Flandrin.OpposingCutoff Flandrin.OpposingCutoff.Small
open scoped Real ContDiff

def Window (A : ℝ × ℝ → ℂ) : Prop :=
  ∀ p, A p ≠ 0 → p.1 ∈ Icc (1/2:ℝ) 2 ∧ 1/2 ≤ |p.2| ∧ |p.2| ≤ 2

def BoxJets (N : ℕ) (C : ℝ) (A : ℝ × ℝ → ℂ) : Prop :=
  ∀ z ∈ Icc (3/8:ℝ) 3, ∀ k : ℝ, 3/8 ≤ |k| → |k| ≤ 3 → ∀ n ≤ N,
    ‖iteratedDeriv n (fun t => A (t,k)) z‖ ≤ C ∧
    ‖iteratedDeriv n (fun t => A (z,t)) k‖ ≤ C

theorem outer_decay {D C x y l u L : ℝ} {N : ℕ} {f : ℝ → ℂ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hxy : Band x y) (hlu : Band l u)
    (h : ∀ t ∈ Icc x y, ‖f t‖ ≤ C*(D*2^N)^N*(u-l)/|L|^N) :
    ‖∫ t in Icc x y, f t‖ ≤ 36*(D*2^N)^N*C/|L|^N := by
  refine (interval_outer hxy.ordered h).trans ?_
  have hb : (u-l)*(y-x) ≤ 36 :=
    (mul_le_mul hlu.length hxy.length (sub_nonneg.mpr hxy.ordered)
      (by norm_num)).trans_eq (by norm_num)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*(D*2^N)^N by positivity)]

/-- Arbitrary order decay for both signs of the Cartesian band, with a single
coordinate used on the full rectangle. Uniform in K and both input variables. -/
theorem box_decay {b κ : ℝ} (hb : 1 ≤ b) (hκ : 0 < κ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {q a K L l u C : ℝ}, |a| ≤ 1/4 → κ ≤ K → L ≠ 0 →
      Band l u → 0 ≤ C → ∀ X Y : Four,
      (annularMask (hole κ) (edge b*(1+K))).fn (‖Y‖^2) ≠ 1 →
      ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A → Window A → BoxJets N C A →
      ‖∫ p in Icc (3/8:ℝ) 3 ×ˢ Icc l u, A p *
        cartWave b a K L (farP q (coord X) (coord Y)) (coord Y) p‖ ≤ D*C/|L|^N := by
  obtain ⟨Dz,hDz,hz⟩ := uniform_z_inverse hb N
  obtain ⟨Dk,hDk,hk⟩ := uniform_k_inverse hb hκ N
  let d := fun B : ℝ => 36*(B*2^N)^N
  have hdz : 0 ≤ d Dz := by unfold d; positivity
  have hdk : 0 ≤ d Dk := by unfold d; positivity
  refine ⟨d Dz+d Dk,add_nonneg hdz hdk,?_⟩
  intro q a K L l u C ha hK hL hband hC X Y hy A hA hs hJ
  let P := farP q (coord X) (coord Y)
  let F := fun p => A p * cartWave b a K L P (coord Y) p
  have hi : IntegrableOn F (Icc (3/8:ℝ) 3 ×ˢ Icc l u) volume :=
    (hA.continuous.continuousOn.mul (cartWave_cont hb a K L P (coord Y) l u)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  change ‖∫ p in Icc (3/8:ℝ) 3 ×ˢ Icc l u, F p‖ ≤ _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rcases annular_direction (q:=q) hb hκ hK X Y hy with hg|hg
  · rw [integral_prod_symm _ hi]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hdk : d Dz ≤ d Dz+d Dk) hC)
      (by positivity))
    refine outer_decay hDz hC hband band_plus ?_
    intro k hki
    obtain ⟨hk₁,hk₂⟩ := hband.range k hki
    have hm := hz ha _ _ (hg k hk₂)
    refine hm.ibp (A:=fun z => A (z,k))
      (θ:=fun z => L * farPhase b a z P (farB K k P (coord Y)))
      hDz hC hL band_plus.ordered (Subset.refl _)
      (isClosed_Icc (a:=(1/2:ℝ)) (b:=2)) (by norm_num) (by norm_num)
      (fun t ht => by_contra fun hn => ht (hs (t,k) hn).1)
      (hA.comp (contDiff_id.prodMk contDiff_const)) ?_ ?_
    · intro t ht
      exact (farPhase_dz (zero_lt_one.trans_le hb)
        (lt_of_lt_of_le (by norm_num) ht.1) P (farB K k P (coord Y))).const_mul L
    · exact fun z hz' n hn => (hJ z hz' k hk₁ hk₂ n hn).1
  · rw [integral_prod _ hi]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hdz : d Dk ≤ d Dz+d Dk) hC)
      (by positivity))
    refine outer_decay hDk hC band_plus hband ?_
    intro z hzi
    have hm := hk ha hzi hK P (coord Y) hg
    have hclosed : IsClosed {k : ℝ | 1/2 ≤ |k| ∧ |k| ≤ 2} :=
      isClosed_Icc.preimage (continuous_abs)
    refine hm.ibp (A:=fun k => A (z,k))
      (θ:=fun k => L * farPhase b a z P (farB K k P (coord Y)))
      hDk hC hL hband.ordered (fun k hki => hband.range k hki)
      hclosed hband.left hband.right (fun t ht => by_contra fun hn => ht (hs (z,t) hn).2)
      (hA.comp (contDiff_const.prodMk contDiff_id)) ?_ ?_
    · exact fun k _ => (farPhase_dk K k P (coord Y)).const_mul L
    · intro k hki n hn
      obtain ⟨hk₁,hk₂⟩ := hband.range k hki
      exact (hJ z hzi k hk₁ hk₂ n hn).2

#print axioms outer_decay
#print axioms box_decay
end Wigner.Opposing.Tube.Wide
