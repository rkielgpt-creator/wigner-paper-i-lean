module
public import OpposingRowCellGeometry

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

/-- Uniform choices precede the cutoff. The sum over detunings is taken at fixed harmonic. -/
theorem retained_rows_from_cells {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : RowExteriorCells ε) :
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1/24 →
      ∀ n j : ℕ, j ≤ 2 →
      ∃ l L c E₀ E₁ C₁ C₀ ρ η H D₀ δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧ 16*shearB ε ≤ L ∧
        0 < c ∧ c ≤ c₁ ∧ 4*shearB ε*l ≤ c ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < H ∧ 0 < D₀ ∧ 0 < δ₀ ∧
      ∀ D : ℝ, 0 < D → D ≤ D₀ → D ≤ H/2 →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
        ∃ N K : ℕ, RetainedScales n R N K ∧
          ∀ (ℓ : ℕ) (v f : 𝓢(ℝ,ℂ)), HasCompactSupport (v:ℝ → ℂ) →
          HasCompactSupport (f:ℝ → ℂ) → (∀ u, u ≤ 0 → v u = 0) → (∀ u, u ≤ 0 → f u = 0) →
          let I := liveDetunings R D K
          let B := C*(‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖)
          RowEstimates ε L R 1 l (2*unequalQ n) j ℓ χ (retainedIntermediate l n)
            E₀ E₁ C₁ C₀ ρ η v f I B B ∧
          ∀ m ∈ Finset.Ioc n N, RowEstimates ε L R (unequalQ m) (1/2) 2 j ℓ χ retainedShell
            E₀ E₁ C₁ C₀ ρ η v f (cappedBands I H m) B B := by
  intro c hc hc' n j hj
  obtain ⟨l,L,d,hl,hl',hLl,hL,hsmall,hL₀,hcap,hd,hd',hs₁,hs₂⟩ :=
    row_geometry (e:=ε) hc hc'
  obtain ⟨a,b,ha,_,hx⟩ := hExt true n j hj hl hl' hd hd' hs₁ hs₂
  obtain ⟨a',b',ha',_,hx'⟩ := hExt false n j hj hl hl' hd hd' hs₁ hs₂
  let E₁ := min a a'
  let C₁ := max b b'
  let E₀ := E₁/2
  let C₀ := C₁+1
  have hE₁ : 0 < E₁ := lt_min ha ha'
  have hE₀ : 0 < E₀ := by unfold E₀; positivity
  have hE : E₀ < E₁ := by unfold E₀; linarith only [hE₁]
  have hC : C₁ < C₀ := by unfold C₀; linarith
  obtain ⟨hES,hEB,hEG⟩ := row_exterior_cutoff hE hC
  obtain ⟨ρ,hρ,hρ₁,hρ₂⟩ := retained_ratio_exists hl
  let ρ₀ := ρ/2
  let η := (ρ^2-ρ₀^2)*E₀/(1+ρ₀^2)
  have hρ₀ : 0 < ρ₀ := by unfold ρ₀; positivity
  have hρ' : ρ₀ < ρ := by unfold ρ₀; linarith only [hρ]
  have hη : 0 < η := by
    have hp := sub_pos.mpr (pow_lt_pow_left₀ hρ' hρ₀.le (by decide : (2:ℕ) ≠ 0))
    unfold η
    positivity
  obtain ⟨ηmax,H,ν,r,hηmax,hH,hH₁,hν,hr,hr₁,hm⟩ :=
    hMid he hl hl' hE₀ hE hC hρ₀ hρ'.le (by linarith only [hρ₁]) hη le_rfl n
  have hβ : 0 < shearB ε := by unfold shearB; positivity
  refine ⟨l,L,c,E₀,E₁,C₁,C₀,ρ,η,H,min d ηmax,1/(16*shearB ε),
    hl,hl',hLl,hL,hc,le_rfl,hsmall,hE₀,hE,hC,hρ.le,hρ₁,hρ₂,hη,hH,lt_min hd hηmax,
    by positivity,?_⟩
  intro D _ hD hDH χ hχ hχs _
  rw [← neg_div] at hχs
  obtain ⟨J,hJ,hHigh,hInt⟩ := hm j hL₀ hcap hχ hχs
  obtain ⟨B,hB,hX⟩ := hx hL₀ hcap hχ hχs hES hEB
    (hEG a b (min_le_left _ _) (le_max_left _ _))
  obtain ⟨B',_,hI⟩ := hx' hL₀ hcap hχ hχs hES hEB
    (hEG a' b' (min_le_right _ _) (le_max_right _ _))
  obtain ⟨T,hT,hSum⟩ := row_decay_sum hν hr hr₁
  let A := max (3*Real.pi*J*T) (max B B')
  have hA : 3*Real.pi*J*T ≤ A := le_max_left _ _
  have hBA : B ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hBA' : B' ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hDd := hD.trans (min_le_left _ _)
  have hDm := hD.trans (min_le_right _ _)
  have hDH' : D ≤ H := by linarith only [hDH,hH]
  refine ⟨A,hB.trans hBA,?_⟩
  intro R hR
  obtain ⟨N,K,hsc⟩ := retained_scales_exist n hR
  refine ⟨N,K,hsc,?_⟩
  intro ℓ v f hv hf hvp hfp
  have hp : 0 ≤ ‖v.toLp 2 volume‖*‖f.toLp 2 volume‖ := by positivity
  let I := liveDetunings R D K
  constructor
  · refine row_cells_bound hR le_rfl hj hJ hp hT hA hBA'
      (hSum le_rfl ℓ I (fun _ hk => (row_live hk).1)) ?_ ?_
    · intro k hk
      obtain ⟨_,hk₀,hkD,_⟩ := row_live hk
      simpa only [Real.one_rpow,one_pow,div_one,mul_one,Real.sqrt_one]
        using hInt hR hk₀ (hkD.trans hDm) (hkD.trans hDH') ℓ v f hv hf
    · intro k hk
      obtain ⟨_,hk₀,hkD,hk₁⟩ := row_live hk
      exact hI hR le_rfl (by simpa only [one_pow] using hR) hk₁ hk₀ (hkD.trans hDd)
        (by rw [one_mul]; exact hkD.trans (hDH'.trans hH₁)) (fun _ => rfl) ℓ v f hv hf hvp hfp
  · intro m hm
    have hq := unequalQ_one_le m
    have hqR := hsc.frequency m hm
    refine row_cells_bound hR hq hj hJ hp hT hA hBA
      (hSum hq ℓ (cappedBands I H m) (fun _ hk => (row_live (Finset.mem_filter.mp hk).1).1)) ?_ ?_
    · intro k hk
      obtain ⟨hi,hkH⟩ := Finset.mem_filter.mp hk
      obtain ⟨_,hk₀,hkD,_⟩ := row_live hi
      exact hHigh hR hq hqR hk₀ (hkD.trans hDm) hkH ℓ v f hv hf
    · intro k hk
      obtain ⟨hi,hkH⟩ := Finset.mem_filter.mp hk
      obtain ⟨_,hk₀,hkD,hk₁⟩ := row_live hi
      exact hX hR hq hqR hk₁ hk₀ (hkD.trans hDd) (hkH.trans hH₁)
        (by simp) ℓ v f hv hf hvp hfp

#print axioms retained_rows_from_cells
end Wigner.Opposing.Tube
