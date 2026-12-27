module
public import FixedCountJoint

@[expose] public section

/-!
# Symplectic coordinates adapted to the two summands

A single finite-dimensional induction extends one canonical pair to a
frame. On the flat summand we extend the isotropic subspace F(ker F²).
The position vectors obtained by this extension are killed by every Fᵢ.
-/

noncomputable section
namespace Flandrin.FixedCount.Pencil
open Module LinearMap Submodule

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (P : Pencil ι V)

def regular (S : Submodule ℝ V) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, P.ω x y = 0) → x = 0

def rest (S : Submodule ℝ V) (q p : V) : Submodule ℝ V :=
  S ⊓ (LinearMap.ker (P.ω q) ⊓ LinearMap.ker (P.ω p))

theorem mem_rest {S : Submodule ℝ V} {x q p : V} :
    x ∈ P.rest S q p ↔ x ∈ S ∧ P.ω q x = 0 ∧ P.ω p x = 0 := Iff.rfl

theorem alt (x : V) : P.ω x x = 0 := by linarith only [P.skew x x]

theorem rest_lt {S : Submodule ℝ V} {q p : V} (hp : p ∈ S) (h1 : P.ω q p = 1) :
    P.rest S q p < S := by
  refine lt_of_le_not_ge inf_le_left fun h => ?_
  exact one_ne_zero (h1.symm.trans ((P.mem_rest.mp (h hp)).2.1))

theorem rest_decomposition {S : Submodule ℝ V} {q p : V}
    (hq : q ∈ S) (hp : p ∈ S) (h1 : P.ω q p = 1) {x : V} (hx : x ∈ S) :
    ∃ a b : ℝ, ∃ y ∈ P.rest S q p, (a • q + b • p) + y = x := by
  let z := (-P.ω p x) • q + (P.ω q x) • p
  refine ⟨-P.ω p x,P.ω q x,x-z,P.mem_rest.mpr ⟨S.sub_mem hx
    (S.add_mem (S.smul_mem _ hq) (S.smul_mem _ hp)),?_,?_⟩,add_sub_cancel _ _⟩
  · simp [z,P.alt,h1]
  · simp [z,P.alt,P.skew p q,h1]

theorem regular_rest {S : Submodule ℝ V} (hS : P.regular S)
    {q p : V} (hq : q ∈ S) (hp : p ∈ S) (h1 : P.ω q p = 1) :
    P.regular (P.rest S q p) := by
  intro x hx hz
  obtain ⟨hxs,hq0,hp0⟩ := P.mem_rest.mp hx
  apply hS x hxs
  intro y hy
  obtain ⟨a,b,z,hz',rfl⟩ := P.rest_decomposition hq hp h1 hy
  simp only [map_add, map_smul, smul_eq_mul, hz _ hz', P.skew x q, P.skew x p,
    hq0, hp0, neg_zero, mul_zero, add_zero]

theorem pair_partner {S : Submodule ℝ V} (hS : P.regular S) {q : V} (hq : q ∈ S)
    (hn : q ≠ 0) : ∃ p ∈ S, P.ω q p = 1 := by
  have h : ∃ p ∈ S, P.ω q p ≠ 0 := by
    by_contra! h
    exact hn (hS q hq h)
  obtain ⟨p,hp,he⟩ := h
  refine ⟨(P.ω q p)⁻¹ • p, S.smul_mem _ hp, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he]

/-- Canonical pairs spanning S. The predicate R specifies how each pair is
adapted to the family of Hamiltonians. -/
structure Frame (R : V → V → Prop) (S : Submodule ℝ V) (n : ℕ) where
  q : Fin n → V
  p : Fin n → V
  qmem : ∀ i, q i ∈ S
  pmem : ∀ i, p i ∈ S
  qq : ∀ i j, P.ω (q i) (q j) = 0
  pp : ∀ i j, P.ω (p i) (p j) = 0
  qp : ∀ i j, P.ω (q i) (p j) = if i = j then 1 else 0
  adapted : ∀ i, R (q i) (p i)
  full : ∀ x ∈ S, ∃ a b : Fin n → ℝ, (∑ i, (a i • q i + b i • p i)) = x

variable {P} {S : Submodule ℝ V} {R : V → V → Prop} {n : ℕ}

def emptyFrame (P : Pencil ι V) (R : V → V → Prop) : P.Frame R ⊥ 0 where
  q := fun i => Fin.elim0 i
  p := fun i => Fin.elim0 i
  qmem := fun i => Fin.elim0 i
  pmem := fun i => Fin.elim0 i
  qq := fun i => Fin.elim0 i
  pp := fun i => Fin.elim0 i
  qp := fun i => Fin.elim0 i
  adapted := fun i => Fin.elim0 i
  full x hx := ⟨0,0,by simpa using (show x = 0 from hx).symm⟩

def Frame.prepend {q p : V} (B : P.Frame R (P.rest S q p) n)
    (hq : q ∈ S) (hp : p ∈ S) (h1 : P.ω q p = 1) (hr : R q p) :
    P.Frame R S (n+1) where
  q := Fin.cons q B.q
  p := Fin.cons p B.p
  qmem := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hq
    · simpa using (P.mem_rest.mp (B.qmem j)).1
  pmem := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp
    · simpa using (P.mem_rest.mp (B.pmem j)).1
  qq := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [P.alt]
    · simpa using (P.mem_rest.mp (B.qmem j)).2.1
    · simp [P.skew (B.q i) q, (P.mem_rest.mp (B.qmem i)).2.1]
    · simp [B.qq]
  pp := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [P.alt]
    · simpa using (P.mem_rest.mp (B.pmem j)).2.2
    · simp [P.skew (B.p i) p, (P.mem_rest.mp (B.pmem i)).2.2]
    · simp [B.pp]
  qp := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [h1]
    · simp [(Fin.succ_ne_zero j).symm, (P.mem_rest.mp (B.pmem j)).2.1]
    · simp [P.skew (B.q i) p, (P.mem_rest.mp (B.qmem i)).2.2]
    · simp [B.qp]
  adapted := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hr
    · simpa using B.adapted j
  full x hx := by
    obtain ⟨a,b,y,hy,hxy⟩ := P.rest_decomposition hq hp h1 hx
    obtain ⟨u,v,huv⟩ := B.full y hy
    refine ⟨Fin.cons a u,Fin.cons b v,?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, huv] using
      (show (a • q + b • p) + y = x from hxy)

variable (P) [FiniteDimensional ℝ V]

theorem extend_frame (Good : Submodule ℝ V → Prop) (R : V → V → Prop)
    (step : ∀ S, Good S → S ≠ ⊥ → ∃ q ∈ S, ∃ p ∈ S, P.ω q p = 1 ∧
      R q p ∧ Good (P.rest S q p)) (S : Submodule ℝ V) (hs : Good S) :
    ∃ n, Nonempty (P.Frame R S n) := by
  induction S using WellFounded.induction (measure
    (fun S : Submodule ℝ V => finrank ℝ S)).wf with
  | h S ih =>
    by_cases hn : S = ⊥
    · subst S
      exact ⟨0,⟨emptyFrame P R⟩⟩
    obtain ⟨q,hq,p,hp,h1,hr,hg⟩ := step S hs hn
    obtain ⟨n,⟨B⟩⟩ := ih (P.rest S q p)
      (Submodule.finrank_lt_finrank_of_lt (P.rest_lt hp h1)) hg
    exact ⟨n+1, ⟨B.prepend hq hp h1 hr⟩⟩

end Flandrin.FixedCount.Pencil
