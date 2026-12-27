module
public import OpposingLowCritical

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

theorem affine_regular : RegularFamily affineValue := by
  change ContDiff ℝ ∞ (fun p : Physical => p.2.1*(1-p.2.2/4))
  fun_prop

theorem affine_z : coord true affineValue = fun _ p => 1-p.2/4 := by
  funext w p
  have hd := (hasDerivAt_id' p.1).mul_const (1-p.2/4)
  rw [one_mul] at hd
  exact (coord.first affine_regular w p.1 p.2).unique hd

theorem affine_t : coord false affineValue = fun _ p => p.1*(-(1/4)) := by
  funext w p
  have hd := (((hasDerivAt_id' p.2).div_const 4).const_sub 1).const_mul p.1
  exact (coord.second affine_regular w p.1 p.2).unique hd

def entryHessian (i j : Bool) (x : Crit) (β : ℝ) :=
  shifted i (shifted j (criticalPhase β)) x + if i = j then 0 else 1/4

theorem affine_hessian (w : ℝ) (p : Plane) (i j : Bool) :
    coord i (coord j affineValue) w p + (if i = j then 0 else 1/4) = 0 := by
  have h₁ := coord.smooth affine_regular true
  have h₂ := coord.smooth affine_regular false
  rw [affine_z] at h₁
  rw [affine_t] at h₂
  cases i <;> cases j
  · rw [affine_t]
    have he := (coord.second h₂ w p.1 p.2).unique
      (hasDerivAt_const p.2 (p.1*(-(1/4))))
    rw [he]; simp
  · rw [affine_z]
    have he := (coord.second h₁ w p.1 p.2).unique (((hasDerivAt_id' p.2).div_const 4).const_sub 1)
    rw [he]; simp
  · rw [affine_t]
    have he := (coord.first h₂ w p.1 p.2).unique ((hasDerivAt_id' p.1).mul_const (-(1/4)))
    rw [he]; simp
  · rw [affine_z]
    have he := (coord.first h₁ w p.1 p.2).unique (hasDerivAt_const p.1 (1-p.2/4))
    rw [he]; simp

def nearSet (β : ℝ) := {x ∈ critDomain | ∀ i j : Bool, |entryHessian i j x β| < 1/16}

theorem near_open (hb : 0 < β) : IsOpen (nearSet β) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hh (i j : Bool) : ∀ᶠ x in 𝓝 p, |entryHessian i j x β| < 1/16 := by
    have hc : ContinuousAt (fun x => entryHessian i j x β) p :=
      (shifted_smooth (shifted_smooth (critical_smooth hb hp.1) j) i).continuousAt.add
        continuousAt_const
    exact hc.abs.eventually (gt_mem_nhds (hp.2 i j))
  filter_upwards [crit_open.mem_nhds hp.1,hh true true,hh true false,hh false true,hh false false]
    with x hx h₁ h₂ h₃ h₄
  refine ⟨hx,?_⟩
  intro i j
  cases i <;> cases j <;> assumption

def angles : Set Plane := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1

def boxLarge (a b c d r : ℝ) : Set Physical :=
  Icc (a-r) (b+r) ×ˢ (times ×ˢ Icc (c-r) (d+r))

theorem boxLarge_compact (a b c d r : ℝ) : IsCompact (boxLarge a b c d r) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem Panel.near (h : Panel a b c d r) (hb : 0 < β) :
    ∃ δ, 0 < δ ∧ disk δ ×ˢ (angles ×ˢ boxLarge a b c d r) ⊆ nearSet β := by
  have hk : IsCompact (angles ×ˢ boxLarge a b c d r) :=
    (isCompact_Icc.prod isCompact_Icc).prod (boxLarge_compact _ _ _ _ _)
  have hm : ({(0:Plane)} : Set Plane) ×ˢ (angles ×ˢ boxLarge a b c d r) ⊆ nearSet β := by
    rintro ⟨p,θ,W,z,U⟩ ⟨hp,_,hw,hz,hu⟩
    have hp' : p = 0 := mem_singleton_iff.mp hp
    subst p
    have h₁ : 0 < W := (sub_pos.mpr h.left).trans_le hw.1
    have h₂ : 0 < U := (sub_pos.mpr h.right).trans_le hu.1
    have hd : ((0:Plane),θ,W,z,U) ∈ critDomain :=
      ⟨h₁,times_pos hz,h₂,by simp [criticalG,h₂]⟩
    refine ⟨hd,fun i j => ?_⟩
    unfold entryHessian
    rw [← coord_twice hb hd i j]
    change |coord i (coord j (chartSlice (criticalPhase β) 0 θ)) W (z,U) +
      (if i = j then 0 else 1/4)| < _
    rw [critical_zero,affine_hessian,abs_zero]
    norm_num
  obtain ⟨u,v,hu,_,h₀,hv,huv⟩ := generalized_tube_lemma isCompact_singleton hk (near_open hb) hm
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton _)))
  exact ⟨δ/2,half_pos hδ,fun x hx => huv ⟨hd (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx.1).trans_lt (half_lt_self hδ))),hv hx.2⟩⟩

end Flandrin.OpposingTemporal.Stationary.Low
