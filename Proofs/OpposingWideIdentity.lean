module
public import OpposingWidePacket
public import OpposingWideCartesian

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.OpposingCutoff.Small

private theorem rearrange (A B e x d y a f z g h : ℂ) (he : x*z = Complex.exp 1*g*h) :
    A*B*(e*x*d/y)*(a*f*z) = a*(A*B*(e*Complex.exp 1*d/y)*f*g*h) := by
  calc
    _ = A*B*(e*d/y)*(a*f)*(x*z) := by ring
    _ = _ := by rw [he]; ring

variable {e L c R q K z k l : ℝ}

theorem Setup.pulled_eq (s : Setup e L c R q K) (hu : K*q ≤ 1/4)
    (l : ℝ) (j : ℕ) (χ : ℝ → ℝ) (X Y : Four) (p : ℝ × ℝ) :
    pulled e L R l c q K j χ X Y p =
    ((q:ℂ)^2)⁻¹ * (packet e L R l c q K j χ X Y p *
      cartWave (shearB e) ((R*q)⁻¹) K (R*q) (farP q (coord X) (coord Y)) (coord Y) p) := by
  by_cases hs : p.1 ∈ Icc (1/2:ℝ) 2 ∧ 1/2 ≤ |p.2| ∧ |p.2| ≤ 2
  swap
  · have h₁ : pulled e L R l c q K j χ X Y p = 0 :=
      by_contra fun h => hs (s.pulled_window X Y p h)
    have h₂ : packet e L R l c q K j χ X Y p = 0 :=
      by_contra fun h => hs (packet_window _ _ _ _ _ _ _ _ _ _ _ p h)
    rw [h₁,h₂,zero_mul,mul_zero]
  rcases p with ⟨z,k⟩
  obtain ⟨hz,hk₁,hk₂⟩ := hs
  have ht : (q*z,2+K*q*k) ∈ retainedQuadrant :=
    ⟨mul_pos s.time (lt_of_lt_of_le (by norm_num) hz.1),zero_lt_one.trans_le (s.stamp_range hu hk₂)⟩
  unfold pulled
  rw [indicator_of_mem ht,wideKernel,packet,amplitude,s.cutoff_eq hz hk₁,
    Complex.ofReal_mul,s.spectator_eq hu hz hk₂,tubeWeight,gaussianKernel]
  dsimp only
  rw [s.prefactor_eq hz k]
  exact rearrange _ _ _ _ _ _ _ _ _ _ _ (s.cartesian (k:=k) hz X Y)

#print axioms Setup.pulled_eq
end Wigner.Opposing.Tube.Wide
