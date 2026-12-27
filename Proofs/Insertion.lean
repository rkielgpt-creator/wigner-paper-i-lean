module
public import Partial
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
theorem allpass_insertion (S : Finset ℝ) (s : ℝ) (hs : 0<s) (hS : ∀ u∈S,0<u) :
    (∏ i ∈ S, (i-s)/(i+s)) = (-1:ℝ)^S.card +
      2*∑ i ∈ S, i/(s+i) * ∏ j ∈ S.erase i, (j+i)/(j-i) := by
  have hneg : -s ∉ S := by intro h; have := hS _ h; linarith
  have H := allpass_partial S (-s) hneg
  have p : (∏ x ∈ S, (-s+x)/(-s-x)) = (-1:ℝ)^S.card * (∏ x ∈ S,(x-s)/(x+s)) := by
    rw [←Finset.prod_neg]
    apply Finset.prod_congr rfl
    intro x _; rw [show -s+x=x-s by ring,show -s-x=-(x+s) by ring,div_neg]
  have q (i : ℝ) (hi : i∈S) : i/(-s-i) * ∏ j ∈ S.erase i,(i+j)/(i-j) =
      (-1:ℝ)^S.card * (i/(s+i) * ∏ j ∈ S.erase i, (j+i)/(j-i)) := by
    have r : (∏ j ∈ S.erase i, (i+j)/(i-j)) =
        (-1:ℝ)^(S.erase i).card * (∏ j ∈ S.erase i, (j+i)/(j-i)) := by
      rw [←Finset.prod_neg]
      exact Finset.prod_congr rfl (fun j _ => by rw [add_comm i j,show i-j=-(j-i) by ring,div_neg])
    have hlen : S.card = (S.erase i).card+1 := Finset.card_erase_add_one hi |>.symm
    rw [r,show -s-i=-(s+i) by ring,div_neg,hlen,pow_succ]
    ring
  rw [p,Finset.sum_congr rfl q,←Finset.mul_sum] at H
  have hsg : ((-1:ℝ)^S.card)*((-1)^S.card) = 1 := by rw [←mul_pow]; norm_num
  linear_combination (-1:ℝ)^S.card * H -
    ((∏ i ∈ S,(i-s)/(i+s)) - 2*∑ i ∈ S, i/(s+i) * ∏ j ∈ S.erase i, (j+i)/(j-i))*hsg
#print axioms allpass_insertion
end
end Flandrin
