module
public import ChordFibers
public import ChordSlice
public import ChordTrace
public import ChordLaw

@[expose] public section

/-!
# Identification of the two simple zeros with the real projection interval

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's strip.tex at 5c22cd01, lines 112-120. Use the double contact on
each supporting line and the two distinct ordinates on an interior line.
-/
open Set MeasureTheory Wigner.Fock
noncomputable section
namespace Wigner.Strip.Chord

def physicalD (η : ℝ) (f : ℂ → ℂ) (t : ℂ) :=
  discr (momentAt η f t 1) (momentAt η f t 2)

variable {η s t E R : ℝ} {f : ℂ → ℂ} {A B : ℂ} {W K : Set ℂ}

theorem physical_contacts (hs : 0 < s) (hp : Function.Periodic f (2 * Real.pi))
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < s}) (hr : ∀ u : ℝ, (f u).im = 0)
    (hb : ∀ u : ℝ, ‖f u‖ ≤ R)
    (hk : IsCompact K) (hc : Convex ℝ K) (h0 : (0 : ℂ) ∈ interior K)
    (hm : ∀ θ, polarPoint f θ ∈ K)
    (hfr : ∀ z ∈ frontier K, ∃ θ, polarPoint f θ = z)
    (hlaw : ContactLaw η f t)
    (hw : ∀ x ∈ Icc (-R) R, (x : ℂ) ∈ W)
    (ha : ‖A + 1‖ < 1) (hB : ‖B - 1‖ < 1)
    (hcont : Continuation (physicalD η f t) A B W E) :
    A = ↑A.re ∧ B = ↑B.re ∧ lineProjection t '' K = Icc A.re B.re ∧
    chordSlice K t =ᵐ[volume] (Ioc A.re B.re).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - A.re) * (B.re - u))) : ℂ) *
        factor (physicalD η f t) A B u) := by
  obtain ⟨a,b,ha₀,hb₀,hproj,hfib⟩ := chord_fibers hk hc h0 t
  have mem (θ : ℝ) : lineProjection t (polarPoint f θ) ∈ Icc a b := by
    rw [← hproj]
    exact mem_image_of_mem _ (hm θ)
  have seg (x : ℝ) (hx : x ∈ Icc a b) : (x : ℂ) ∈ W := by
    obtain ⟨p,_,_,_,h,_,_⟩ := hfib x hx
    obtain ⟨θ,hθ⟩ := hfr _ h
    have hle : |x| ≤ R := by
      calc
        _ = |(coordinate x p).re| := by simp [coordinate]
        _ ≤ ‖coordinate x p‖ := Complex.abs_re_le_norm _
        _ = ‖ray t x p‖ := by simp [ray]
        _ = |(f θ).re| := by rw [← hθ]; simp [polarPoint]
        _ ≤ R := (Complex.abs_re_le_norm _).trans (hb θ)
    exact hw x (abs_le.mp hle)
  have endpoint (x : ℝ) (hx : x ∈ Icc a b) (he : x = a ∨ x = b) :
      (x : ℂ) = A ∨ (x : ℂ) = B := by
    obtain ⟨p,_,_,_,h,_,_⟩ := hfib x hx
    obtain ⟨θ,hθ⟩ := hfr _ h
    have hex : (∀ u, lineProjection t (polarPoint f u) ≤ x) ∨
        (∀ u, x ≤ lineProjection t (polarPoint f u)) := by
      rcases he with rfl | rfl
      · exact Or.inr fun u => (mem u).1
      · exact Or.inl fun u => (mem u).2
    obtain ⟨w,hw',hx',hy,hd⟩ := polarPoint_extremum hs hp hf hr hθ hex
    have hpow := hlaw hw' hw' hx' hx' (fun _ => hd)
    apply (hcont.zeros (subset_closure (seg x hx))).mp
    unfold physicalD
    exact discr_double (by simpa only [pow_one] using hpow 1) (hpow 2)
  have hab := ha₀.trans hb₀
  have ea : (a : ℂ) = A := by
    apply (endpoint a (left_mem_Icc.mpr hab.le) (Or.inl rfl)).resolve_right
    intro h
    rw [← h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt] at hB
    linarith
  have eb : (b : ℂ) = B := by
    apply (endpoint b (right_mem_Icc.mpr hab.le) (Or.inr rfl)).resolve_left
    intro h
    rw [← h, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_lt] at ha
    linarith
  subst A B
  refine ⟨rfl,rfl,hproj,slice_from_moments hk.measurableSet hproj hcont seg ?_⟩
  intro x hx
  obtain ⟨p,q,_,he,hp',hq',hlt⟩ := hfib x (Ioo_subset_Icc_self hx)
  obtain ⟨θ,hθ⟩ := hfr _ hp'
  obtain ⟨φ,hφ⟩ := hfr _ hq'
  obtain ⟨u,hu,hxu,hyu⟩ := polarPoint_ray hp hr hθ
  obtain ⟨v,hv,hxv,hyv⟩ := polarPoint_ray hp hr hφ
  have hn : u ≠ v := by
    intro h
    rw [h,hyv] at hyu
    exact (hlt hx).ne (Complex.ofReal_injective hyu.symm)
  have hpow := hlaw hu hv hxu hxv (fun h => (hn h).elim)
  refine ⟨p,q,hlt hx,he,?_,?_⟩
  · simpa only [pow_one,hyu,hyv] using hpow 1
  · simpa only [hyu,hyv] using hpow 2

#print axioms physical_contacts
end Wigner.Strip.Chord
