module
public import Wave

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
private theorem insertion_nonneg (S : Finset ℝ) (s : ℝ) (hs : 0≤s) (hS : ∀ u∈S,0<u) :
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
def rateResidue (S : Finset ℝ) (i : ℝ) := ∏ j ∈ S.erase i,(j+i)/(j-i)
def setWave (S : Finset ℝ) (t : ℝ) := 1-2*∑ i ∈ S, rateResidue S i*Real.exp (-(i*t))
theorem residue_at_zero (S : Finset ℝ) (hp : ∀ i ∈ S, 0 < i) :
    1 = (-1:ℝ)^S.card+2*∑ i∈S, rateResidue S i := by
  have H := insertion_nonneg S 0 le_rfl hp
  have hd (i : ℝ) (hi : i ∈ S) : i/i=1 := div_self (hp i hi).ne'
  simp only [sub_zero,add_zero,zero_add] at H
  rw [Finset.prod_congr rfl hd,Finset.prod_const_one] at H
  convert H using 2
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hd i hi,one_mul]
  rfl
theorem setWave_simple {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a) (t : ℝ) :
    setWave (Finset.univ.image a) t = simpleWave a t := by
  classical
  let S := Finset.univ.image a
  have H := residue_at_zero S (fun i hi => by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact ha j)
  have hN : Zprod (List.ofFn a) ≠ 0 := Zprod_positive_ne _
    (by intro i hi; obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hi; exact ha j) (List.nodup_ofFn.mpr hd)
  change setWave S t = _
  unfold setWave simpleWave
  rw [eq_div_iff hN]
  have H' : (1-2*∑ i∈S,rateResidue S i*Real.exp (-(i*t))) =
      (-1:ℝ)^S.card + 2*∑ i∈S,rateResidue S i*(1-Real.exp (-(i*t))) := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
    linarith
  rw [H']
  simp only [S,Finset.sum_image hd.injOn,Finset.card_image_of_injective _ hd,Finset.card_fin,add_mul,mul_assoc,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hr := tuple_fraction_drop a hd ha i
  change _ * rateResidue S (a i) = _ at hr
  linear_combination (1-Real.exp (-(a i*t))) * hr
theorem setWave_zero (S : Finset ℝ) (hp : ∀ i ∈ S, 0 < i) : setWave S 0 = (-1:ℝ)^S.card := by
  unfold setWave
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one]
  linarith [residue_at_zero S hp]
#print axioms setWave_simple
#print axioms setWave_zero
end
end Flandrin
