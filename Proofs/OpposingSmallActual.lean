module
public import OpposingSmallRaw
public import OpposingSmallPhysical
public import OpposingSmallMasks

@[expose] public section

/-! In the small-output region the normalized spatial amplitude is
the residual Gaussian multiplied by the two chosen position masks. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric InverseCutoff OpposingGlobal OpposingGlobal.Swap
open OpposingTemporal.Stationary.Low Wigner.Opposing.Tube
open scoped SchwartzMap

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {ν : Measure Ω} {B : Space Four →L[ℂ] Space Four}
  {b : OrthonormalBasis ι ℝ Four} {k : ℕ}
  {ε β M q δ μ A a R r s γ₀ C J : ℝ}

def spatialMasks (s a R : ℝ) (y x : Four) : ℂ :=
  ((diskMask (s/2)).fn (‖x‖^2) : ℂ) * ((annularMask a R).fn (‖y‖^2) : ℂ)

theorem masks_support (hs : 0 < s) {H : 𝓢(Four,ℂ)} {v : Four → ℂ} {y : Four}
    (he : ∀ x, H x = v x * spatialMasks s a R y x)
    (x : Four) (hx : x ∈ tsupport (H : Four → ℂ)) : ‖x‖ ≤ s := by
  have h : Function.support (H : Four → ℂ) ⊆ closedBall 0 s := by
    intro u hu
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    apply hu
    rw [he,spatialMasks,diskMask_zero (half_pos hs) (by linarith : 2*(s/2) ≤ ‖u‖)]
    simp
  have ht : x ∈ closedBall 0 s := closure_minimal h isClosed_closedBall hx
  simpa only [mem_closedBall,dist_zero_right] using ht

/-- The hypotheses here are the original damped kernel formula,
detuning range, scalar prefactor bound and normalized amplitude jets.
Gradient separation and the shell norm estimate are conclusions. -/
def DampedBand (ν : Measure Ω) (b : OrthonormalBasis ι ℝ Four)
    (β M q a R s γ₀ C J : ℝ) (k : ℕ) (B : Space Four →L[ℂ] Space Four) : Prop :=
  ∃ (z t : Ω → ℝ) (E : Ω → ℂ) (H : Ω → Four → 𝓢(Four,ℂ)),
    DampedPairing ν β M q (2*R) z t E (fun _ => spatialMasks s a R) B ∧
    Attached β M q (2*R) z t H (fun _ => spatialMasks s a R) ∧
    (∀ u, z u ∈ times) ∧ (∀ u, 0 < t u) ∧
    (∀ u, |gamma β (q*z u) (t u)| ≤ γ₀) ∧
    (∀ u, ‖E u‖ ≤ C * (1/2:ℝ)^k * (M*q)^2) ∧
    (∀ u y, ‖y‖ ≤ 2*R → jet b 3 (H u y) ≤ J)

theorem DampedBand.cartesian (h : DampedBand ν b β M q a R s γ₀ C J k B)
    (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ δ)
    (w : LowWindow β δ μ A a R)
    (hc : SupportChoice A R r s γ₀) (hg : γ₀ ≤ δ) :
    CartesianBand ν b (M*q) r (2*R) s A C J k B := by
  obtain ⟨z,t,E,H,hp,hh,hz,ht,hγ,he,hj⟩ := h
  have hw (u : Ω) := w.physical hc hg hq hq' (ht u) (hγ u) (hz u)
  refine hp.band (zero_lt_one.trans_le w.initial.band.base) hM hq
    (fun u => times_pos (hz u)) ht hh (fun u => (hw u).1) he ?_ (fun u => (hw u).2) hj
  intro u y hy
  exact masks_support hc.out_pos (v := fun x => Complex.exp
    (residual β M q (z u) (t u) y x)) (hh u y hy)

def diskPosition (s M : ℝ) :=
  ((diskMask (s/2)).physical 4 (√M)).position

def annularPosition (a R M q : ℝ) :=
  ((annularMask a R).physical 4 (q*√M)).position

def Decomposes (ν : Measure Ω) (b : OrthonormalBasis ι ℝ Four)
    (β a R s γ₀ C J : ℝ) (hM : 0 < M) (hq : 0 < q) (Y : PhysOp 4) : Prop :=
  ∃ (S : Finset ℕ) (B : ℕ → Space Four →L[ℂ] Space Four),
    (∀ f, scaler 4 hM (Y f) =
      ∑ k ∈ S, B k (scaler 4 (show 0 < q^2*M by positivity) f)) ∧
    (∀ k ∈ S, DampedBand ν b β M q a R s γ₀ C J k (B k))

theorem Decomposes.model {j : ℕ} {Y : PhysOp 4} {hM : 0 < M} {hq : 0 < q}
    (h : Decomposes ν b β a R s γ₀ C J hM hq Y)
    (w : LowWindow β δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hq' : q ≤ δ) (hL : (2:ℝ)^j ≤ M*q) :
    SmallModel ν b (shellInner ε a) (2*R) s A C J j
      (transform 4 ε (annularPosition a R M q)) Y := by
  obtain ⟨S,B,hb,hd⟩ := h
  refine ⟨scaler 4 hM,scaler 4 (show 0 < q^2*M by positivity),M*q,
    normalized (scaler 4 hM) (transform 4 ε (annularPosition a R M q)),S,B,hL,
    selected_mask_shell 4 w hM hq ε,?_,hb,
    fun k hk => (hd k hk).cartesian hM hq hq' w hc hg⟩
  intro f
  rw [normalized_apply,LinearIsometryEquiv.symm_apply_apply]

variable [IsFiniteMeasure ν]

theorem actual_error (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hM : 0 < M) (Q : ℕ → ℝ) (I : Finset ℕ)
    (hq : ∀ j ∈ I, 0 < Q j) (hq' : ∀ j ∈ I, Q j ≤ δ)
    (hL : ∀ j ∈ I, (2:ℝ)^j ≤ M*Q j) (H : ℕ → PhysOp 4)
    (hd : ∀ j, ∀ hj : j ∈ I, Decomposes ν b (paperB ε) a R s γ₀ C J hM (hq j hj)
      (smallOutput (diskPosition s M) H (annularPosition a R M ∘ Q) j)) :
    (∑ j ∈ I, ‖(transform 4 ε (annularPosition a R M (Q j))).comp
      (smallOutput (diskPosition s M) H (annularPosition a R M ∘ Q) j)‖) ≤
      4 * errorCost ν b (shellInner_pos ε w.inner) (2*R) A C J :=
  physical_error_sum ε I (diskPosition s M) H (annularPosition a R M ∘ Q)
    (shellInner_pos ε w.inner) (zero_le_one.trans w.initial.one) hC hJ
    (fun j hj => (hd j hj).model w hc hg (hq' j hj) (hL j hj))

#print axioms DampedBand.cartesian
#print axioms Decomposes.model
#print axioms actual_error
end Flandrin.OpposingCutoff.Small
