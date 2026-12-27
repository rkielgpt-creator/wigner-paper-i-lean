module
public import AtomCut
public import Phases

@[expose] public section
namespace Flandrin
open MeasureTheory Set Filter Complex Finset
open scoped BigOperators Topology
noncomputable section
theorem plane_no_atoms (a h R:ℝ) (ha:a≠0) :
    ∀ᵐ p:ℝ×ℝ ∂(volume:Measure ℝ).prod volume, a*(p.1^2+p.2^2)+h≠R := by
  let Q (p:ℝ×ℝ) := a*(p.1^2+p.2^2)+h
  have hm : MeasurableSet {p:ℝ×ℝ|Q p≠R} := (measurableSet_eq_fun (by unfold Q; fun_prop : Measurable Q) measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards with u
  by_cases he:∃v:ℝ,Q (u,v)=R
  · obtain ⟨b,hb⟩ := he
    filter_upwards [(volume:Measure ℝ).ae_ne b,(volume:Measure ℝ).ae_ne (-b)] with v hp hn
    intro hv
    have hq : a*(v^2-b^2)=0 := by dsimp [Q] at hv hb; linear_combination hv-hb
    have hh := (mul_eq_zero.mp hq).resolve_left ha
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hh)).elim hp hn
  · exact Eventually.of_forall fun v hv=>he ⟨v,hv⟩
theorem phase_no_atoms {d:ℕ} (rates:Fin (d+1)→ℝ) (ha:rates 0≠0) (R:ℝ) :
    ∀ᵐ x ∂phaseVolume (d+1), quadraticWindow rates x≠R := by
  let μ := (volume:Measure ℝ).prod (volume:Measure ℝ)
  let ν := phaseVolume d
  let F (p:ℝ×ℝ) := rates 0*(p.1^2+p.2^2)
  let G (y:Fin d→ℝ×ℝ) := quadraticWindow (rates ∘ Fin.succ) y
  have hm : MeasurableSet {p:(ℝ×ℝ)×(Fin d→ℝ×ℝ)|F p.1+G p.2≠R} := by
    have hM : Measurable (fun p:(ℝ×ℝ)×(Fin d→ℝ×ℝ)=>F p.1+G p.2) := by unfold F G quadraticWindow; fun_prop
    exact (measurableSet_eq_fun hM measurable_const).compl
  letI : SigmaFinite ν := by unfold ν phaseVolume; infer_instance
  have h : ∀ᵐ p ∂μ.prod ν, F p.1+G p.2≠R := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    exact Eventually.of_forall fun y=>plane_no_atoms _ (G y) R ha
  have H := (measurePreserving_piFinSuccAbove (fun _:Fin (d+1)=>μ) 0).quasiMeasurePreserving.ae h
  filter_upwards [H] with x hx
  unfold quadraticWindow
  rw [Fin.sum_univ_succ]
  simpa [F,G,quadraticWindow,Fin.tail] using hx
theorem packetCut_cont {d:ℕ} (rates:Fin (d+1)→ℝ) (ha:rates 0≠0) (z w:Fin (d+1)→ℂ) :
    Continuous (packetCut rates z w) := by
  unfold packetCut; simp_rw [wignerN_product]
  let f (i:Fin (d+1)) := phasePlane (z i) (w i)
  have hI : Integrable (fun x:Fin (d+1)→ℝ×ℝ=>∏ i,f i (x i)) (phaseVolume (d+1)) :=
    Integrable.fintype_prod (fun i=>phasePlane_L1 (z i) (w i))
  change Continuous (fun R:ℝ=>∫ x in {x| quadraticWindow rates x≤R}, (∏ i,f i (x i)) ∂phaseVolume (d+1))
  exact threshold_cont (phaseVolume (d+1)) (quadraticWindow rates) (by unfold quadraticWindow; fun_prop)
    (phase_no_atoms rates ha) _ hI
#print axioms packetCut_cont
end
end Flandrin
