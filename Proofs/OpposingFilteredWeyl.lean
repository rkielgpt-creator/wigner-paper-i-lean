module
public import OpposingExcessResidual

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal

def liveDetunings (R D : ℝ) (K : ℕ) : Finset ℕ :=
  (Finset.range K).filter fun k => (2:ℝ)^k ≤ R ∧ unequalEta k ≤ D

theorem live_detunings_iff {R D : ℝ} {K k : ℕ} :
    k ∈ liveDetunings R D K ↔ k ∈ Finset.range K ∧ (2:ℝ)^k ≤ R ∧ unequalEta k ≤ D :=
  Finset.mem_filter

/-- A single support radius discards all unneeded detuning indices
for both frequency ranges, independently of the spatial multiplier. -/
theorem retained_inactive_band {e l L D : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hL : 64*Real.sqrt (shearB e) ≤ L*l) (hD : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ ∀ χ : ℝ → ℝ, tsupport χ ⊆ Icc (-d) d →
      ∀ (R : ℝ) (K k : ℕ), 1 ≤ R → k ∈ Finset.range K → k ∉ liveDetunings R D K →
      ∀ (χz : ℝ → ℝ) (j : ℕ) (E : ℝ × ℝ → ℝ) (q a u : ℝ), l ≤ q*a →
      ∀ (h g : TubeAngularL2) (v f : ℝ → ℂ),
      retainedWeylBand e L j χ retainedCut χz retainedShell E R q (unequalEta k) a u
        h g v f = 0 := by
  obtain ⟨ρ,hρ,hρ₁,hρ₂⟩ := retained_ratio_exists hl
  obtain ⟨a,haL,_,_,hat,_,hag,haG,_,_,hlarge⟩ :=
    retained_geometry (C₀:=0) hl hl' hL one_pos hρ.le hρ₁
      hρ₂ 0
  obtain ⟨d,hd,_,hcut⟩ := retained_mask_guards a hlarge hD
  have hgs (x : ℝ) (hx : retainedShell x ≠ 0) : 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀ := by
    rw [hag,haG,show (2:ℝ)*(1/4) = 1/2 by norm_num]
    exact retained_shell_support _ hx
  refine ⟨d,hd,?_⟩
  intro χ hs R K k hR hk hn χz j E q b u hb h g v f
  rw [← haL]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro τ hτ
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have hz : retainedOriginalMask e a.L χ retainedCut χz retainedShell (fun _ => 1)
      R q (unequalEta k) τ t (0,0) = 0 := by
    by_contra hm
    obtain ⟨h1,h2⟩ := hcut _ _ _ hs retained_cut_one hgs _ _ _ _ _ _ _ _
      (zero_lt_one.trans_le hR) (unequalEta_mem k).1 (hat.le.trans (hb.trans hτ.1)) ht hm
    have hG : 1 ≤ a.G := a.hM1.trans (a.hM.le.trans a.hG.le)
    rw [unequalEta,mul_one_div,lt_div_iff₀ (by positivity),one_mul] at h1
    exact hn (live_detunings_iff.mpr ⟨hk,h1.le,
      (le_mul_of_one_le_right (unequalEta_mem k).1.le hG).trans h2⟩)
  simp only [hz,Complex.ofReal_zero,zero_mul]

#print axioms retained_inactive_band
end Wigner.Opposing.Tube
