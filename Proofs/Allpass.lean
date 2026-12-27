module
public import RecODE
public import Strict

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
theorem cascade_distinct_eq {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hd : Function.Injective a) :
    cascade n a = setWave (Finset.univ.image a) := by
  classical
  induction n with
  | zero => funext t; simp [cascade,setWave]
  | succ n ih =>
    let b : Fin n → ℝ := a ∘ Fin.succ
    have hb : ∀ i,0 < b i := fun i => ha _
    have hd' : Function.Injective b := hd.comp (Fin.succ_injective _)
    let S := Finset.univ.image b
    have hnot : a 0 ∉ S := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact Fin.succ_ne_zero i (hd hi)
    have hpos : ∀ j ∈ S, 0 < j := by intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj; exact hb i
    have hset : Finset.univ.image a = insert (a 0) S := by
      ext x
      simp only [S,mem_image,mem_univ,true_and,mem_insert]
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl rfl
        · exact Or.inr ⟨j,rfl⟩
      · rintro (rfl|⟨j,rfl⟩)
        · exact ⟨0,rfl⟩
        · exact ⟨j.succ,rfl⟩
    funext t
    change poleStep (a 0) (cascade n b) t = _
    rw [hset,ih b hb hd']
    exact actual_insert_step S _ hnot (ha 0) hpos t
/-- The unrestricted real-pole all-pass step theorem for the *actual causal
Volterra cascade*. All finite lengths, every set of positive poles, arbitrary
multiplicities and ordering. Neither distinctness, an ODE solution assumption
nor a transform-uniqueness placeholder occurs in the statement. -/
theorem allpass_step_bound (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (t : ℝ) (ht : 0≤t) : |cascade n a t|≤1 := by
  cases n with
  | zero => simp [cascade]
  | succ n =>
    apply cascade_confluence a ha t
    intro b hb hd
    rw [cascade_distinct_eq b hb hd,setWave_simple b hb hd]
    exact simpleWave_bound b hb hd t ht
#print axioms allpass_step_bound
#print axioms cascade_strict_near_origin
end
end Flandrin
