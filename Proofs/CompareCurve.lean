module
public import CompareLipschitz

@[expose] public section

/-! A differentiable path has the same derivative on the graph
as its tangent line. Regularity of the Cayley chart gives a local
Lipschitz bound for the remainder. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set Asymptotics
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {hd : 0 < d} {L : ℝ → Mat d} {D : Mat d} {t : ℝ}

theorem LineBody.curve (h : LineBody hd) (hl : HasDerivAt L D t)
    (hs : ∀ᶠ s in 𝓝 t, (L s).IsSymm) (hi : IsUnit (1-paperJ d * L t).det)
    (v : FockH d) :
    HasDerivAt (fun s => physical (L s) (embed hd v))
      (Complex.I • physical (L t) (symbol hd (body D (L t)) v)) t := by
  let Y := fun s => mix D (L t) (s-t) 1
  let U := fun M : Mat d => physical M (embed hd v)
  have hd' : D.IsSymm := by
    have hh := (transpose_deriv hl).congr_of_eventuallyEq
      (show L =ᶠ[𝓝 t] (fun s => (L s)ᵀ) from hs.mono fun _ hp => hp.eq.symm)
    exact hh.unique hl
  have hz : mix D (L t) 0 1 = L t := by simp [mix]
  have hy : Y t = L t := by simp [Y,hz]
  have h₀ := (h D (L t) 0 1 hd' hs.self_of_nhds (by rwa [hz])).deriv v
  rw [coeffG,hz] at h₀
  have ht : HasDerivAt (fun s => U (Y s))
      (Complex.I • physical (L t) (symbol hd (body D (L t)) v)) t := by
    have ht' : HasDerivAt (fun s => s-t) 1 t := (hasDerivAt_id' _).sub_const t
    have he := h₀.scomp_of_eq t ht' (sub_self t).symm
    rw [one_smul] at he
    exact he
  obtain ⟨r,C,hr,hb⟩ := h.lipschitz hi v
  have ht₁ := hl.continuousAt.eventually (ball_mem_nhds _ hr)
  have ht₂ : ∀ᶠ s in 𝓝 t, Y s ∈ ball (L t) r := by
    rw [←hy]
    have hc : Continuous Y := by unfold Y mix;fun_prop
    exact (hc.tendsto t).eventually (ball_mem_nhds _ hr)
  have hh : (fun s => U (L s) - U (Y s)) =O[𝓝 t]
      (fun s => L s - L t - (s - t) • D) := by
    apply IsBigO.of_bound C
    filter_upwards [ht₁,ht₂,hs] with s hs₁ hs₂ hs₃
    have hx : (Y s).IsSymm := mix_symmetric hd' hs.self_of_nhds _ _
    have he : L s - L t - (s-t) • D = L s - Y s := by
      unfold Y mix
      rw [one_smul]
      abel
    rw [he]
    exact hb _ hs₁ _ hs₂ hs₃ hx
  apply HasDerivAt.of_isLittleO
  apply ((hh.trans_isLittleO hl.isLittleO).add ht.isLittleO).congr_left
  intro s
  change (U (L s) - U (Y s)) + (U (Y s) - U (Y t) - _) = U (L s) - U (L t) - _
  rw [hy]
  abel

#print axioms LineBody.curve
end Flandrin.Graph
