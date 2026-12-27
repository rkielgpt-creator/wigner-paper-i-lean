module
public import FixedCountFrames

@[expose] public section

/-! # Simultaneously adapted oscillator and flat frames, Supplement Lemma 1.2 -/
noncomputable section
namespace Flandrin.FixedCount.Pencil
open LinearMap Submodule

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (P : Pencil ι V)

def Mode (q p : V) : Prop :=
  ∀ i, ∃ a : ℝ, 0 ≤ a ∧ P.F i q = (-a) • p ∧ P.F i p = a • q

def NullPair (q _p : V) : Prop := ∀ i, P.F i q = 0

variable [Fintype ι]

def flatImage : Submodule ℝ V := P.flat.map P.total

theorem flatImage_le : P.flatImage ≤ P.flat := by
  rintro _ ⟨x,hx,rfl⟩
  exact P.mem_flat.mpr (by rw [P.mem_flat.mp hx, map_zero])

theorem image_isotropic {x y : V} (hx : x ∈ P.flatImage) (hy : y ∈ P.flatImage) :
    P.ω x y = 0 := by
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [P.total_move, P.mem_flat.mp hb, map_zero, neg_zero]

def FlatStep (S : Submodule ℝ V) : Prop :=
  P.regular S ∧ ∀ x ∈ S, (∀ y ∈ S ⊓ P.flatImage, P.ω x y = 0) → ∀ i, P.F i x = 0

theorem null_step (S : Submodule ℝ V) (hs : P.FlatStep S) (hne : S ≠ ⊥) :
    ∃ q ∈ S, ∃ p ∈ S, P.ω q p = 1 ∧ P.NullPair q p ∧ P.FlatStep (P.rest S q p) := by
  by_cases ht : S ⊓ P.flatImage = ⊥
  · have hkill : ∀ x ∈ S, ∀ i, P.F i x = 0 := by
      intro x hx
      apply hs.2 x hx
      rw [ht]
      intro y hy
      rw [show y = 0 from hy, map_zero]
    obtain ⟨q,hq,hn⟩ := S.ne_bot_iff.mp hne
    obtain ⟨p,hp,h1⟩ := P.pair_partner hs.1 hq hn
    refine ⟨q,hq,p,hp,h1,hkill q hq,P.regular_rest hs.1 hq hp h1,?_⟩
    exact fun x hx _ => hkill x (P.mem_rest.mp hx).1
  · obtain ⟨q,hq,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    obtain ⟨hqs,hqi⟩ := Submodule.mem_inf.mp hq
    obtain ⟨p,hp,h1⟩ := P.pair_partner hs.1 hqs hn
    refine ⟨q,hqs,p,hp,h1,hs.2 q hqs (fun y hy => P.image_isotropic hqi
      (Submodule.mem_inf.mp hy).2),P.regular_rest hs.1 hqs hp h1,?_⟩
    intro x hx hh
    obtain ⟨hxs,hqx,_⟩ := P.mem_rest.mp hx
    apply hs.2 x hxs
    intro y hy
    obtain ⟨hys,hyi⟩ := Submodule.mem_inf.mp hy
    let z := y + P.ω p y • q
    have hz : z ∈ P.rest S q p ⊓ P.flatImage := by
      refine Submodule.mem_inf.mpr ⟨P.mem_rest.mpr ⟨S.add_mem hys (S.smul_mem _ hqs),?_,?_⟩,
        P.flatImage.add_mem hyi (P.flatImage.smul_mem _ hqi)⟩
      · simp [z,P.alt,P.image_isotropic hqi hyi]
      · simp [z,P.skew p q,h1]
    have he := hh z hz
    rw [show z = y + P.ω p y • q from rfl, map_add, map_smul, P.skew x q, hqx, neg_zero,
      smul_zero, add_zero] at he
    exact he

omit [Fintype ι] in
theorem stable_rest {S : Submodule ℝ V} (hs : P.Stable S) {q p : V} (hr : P.Mode q p) :
    P.Stable (P.rest S q p) := by
  intro i x hx
  obtain ⟨a,_,hq,hp⟩ := hr i
  obtain ⟨hxs,hq0,hp0⟩ := P.mem_rest.mp hx
  refine P.mem_rest.mpr ⟨hs i x hxs,?_,?_⟩
  · rw [← neg_eq_zero, ← P.move, hq, map_smul P.ω, LinearMap.smul_apply, hp0, smul_zero]
  · rw [← neg_eq_zero, ← P.move, hp, map_smul P.ω, LinearMap.smul_apply, hq0, smul_zero]

variable [FiniteDimensional ℝ V]

theorem flat_frame : ∃ n, Nonempty (P.Frame P.NullPair P.flat n) := by
  apply P.extend_frame P.FlatStep P.NullPair P.null_step
  refine ⟨fun _ hx => P.flat_nondegenerate hx,?_⟩
  intro x hx h
  apply (P.image_annihilator hx).mp
  intro y hy
  have hi : P.total y ∈ P.flatImage := ⟨y,hy,rfl⟩
  exact h _ (Submodule.mem_inf.mpr ⟨P.flatImage_le hi,hi⟩)

theorem osc_frame : ∃ n, Nonempty (P.Frame P.Mode P.osc n) := by
  apply P.extend_frame (fun S => S ≤ P.osc ∧ P.Stable S) P.Mode _
    P.osc ⟨le_rfl,fun i _ => P.osc_invariant i⟩
  intro S h hn
  obtain ⟨q,hq,p,hp,h1,hr⟩ := P.common_plane h.1 h.2 hn
  exact ⟨q,hq,p,hp,h1,hr,le_trans inf_le_left h.1,P.stable_rest h.2 hr⟩

#print axioms flat_frame
#print axioms osc_frame
end Flandrin.FixedCount.Pencil
