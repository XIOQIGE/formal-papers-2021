module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.CancelOnStart
public import Papers.arxiv_2111_05777.CompleteHomog

import Mathlib.Tactic.FinCases

/-!
# Four-Server Redundancy Cancel-on-Start Closed Forms

Exact stationary queue-length distributions, normalization constants, and exponent-shift errata
counterexamples for four-server redundancy cancel-on-start (c.o.s.) systems under the uniform
complete graph and homogeneous ring policies (`arXiv:2111.05777v2`, Subsection 4.2 Lemmas 4–5 and
Appendix D, lines 463–483 and 739–821), verified under standard Lean axioms.

## Main declarations

* `isCocStable_uniformPolicy_four`, `cosCompleteFourConst`, `cosNormConst_uniformPolicy_four`,
  `cosQueuePMF_uniformPolicy_four_zero_toReal`, `cosQueuePMF_uniformPolicy_four_toReal`,
  `cosQueuePMF_uniformPolicy_four_toReal_ge_four`, `cos_complete_four_exponent_shift_discrepancy`.
* `cosHomRingFourConst`, `cosNormConst_homRingPolicy_four`,
  `cosQueuePMF_homRingPolicy_four_zero_toReal`, `cosQueuePMF_homRingPolicy_four_toReal`,
  `cosQueuePMF_homRingPolicy_four_toReal_ge_four`, `cos_ring_four_exponent_shift_discrepancy`.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 4.2 & Appendix D:
  `cosCompleteFourConst`, `cosNormConst_uniformPolicy_four`,
  `cosQueuePMF_uniformPolicy_four_zero_toReal`, `cosQueuePMF_uniformPolicy_four_toReal`,
  `cosQueuePMF_uniformPolicy_four_toReal_ge_four`.
* Subsection 4.2 & Appendix D:
  `cosHomRingFourConst`, `cosNormConst_homRingPolicy_four`,
  `cosQueuePMF_homRingPolicy_four_zero_toReal`, `cosQueuePMF_homRingPolicy_four_toReal`,
  `cosQueuePMF_homRingPolicy_four_toReal_ge_four`.

## Formalization Notes

In `\label{lem:cos_complete}` and `\label{lem:cos_ring}`, converting the Appendix D $q - 4$
expressions to powers of $q$
requires scaling the sub-leading coefficients by $3^4 = 81$ and $(3 / 2)^4 = 81 / 16$ (giving $12$
and $-30$) and by $2^4 = 16$ and $(3 / 2)^4 = 81 / 16$ (giving $16 / 3$ and $-81 / 8$), matching
the normalization constants $C^{*,\mathrm{c.o.s.}}_4$ and $C^{\mathrm{hom,c.o.s.}}_4$
(`cos_complete_four_exponent_shift_discrepancy`, `cos_ring_four_exponent_shift_discrepancy`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2111_05777

section FourServerRegular

/-- For $0 < \lambda < \mu$, `uniformPolicy 4` satisfies
`IsCocStable 4 lam mu (uniformPolicy 4)`. -/
theorem isCocStable_uniformPolicy_four {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    IsCocStable 4 lam mu (uniformPolicy 4) :=
  (isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩

private def sp01 : ServerPair 4 := mkServerPair 0 1 (by decide)
private def sp12 : ServerPair 4 := mkServerPair 1 2 (by decide)
private def sp23 : ServerPair 4 := mkServerPair 2 3 (by decide)
private def sp30 : ServerPair 4 := mkServerPair 3 0 (by decide)
private def sp02 : ServerPair 4 := mkServerPair 0 2 (by decide)
private def sp13 : ServerPair 4 := mkServerPair 1 3 (by decide)
private lemma pairServers_sp :
    pairServers sp01 = {0, 1} ∧ pairServers sp12 = {1, 2} ∧ pairServers sp23 = {2, 3} ∧
    pairServers sp30 = {3, 0} ∧ pairServers sp02 = {0, 2} ∧ pairServers sp13 = {1, 3} :=
  ⟨pairServers_mkServerPair 0 1 _, pairServers_mkServerPair 1 2 _, pairServers_mkServerPair 2 3 _,
   pairServers_mkServerPair 3 0 _, pairServers_mkServerPair 0 2 _, pairServers_mkServerPair 1 3 _⟩
private lemma univ_fin_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
private lemma univ_serverPair_four :
    (Finset.univ : Finset (ServerPair 4)) = {sp01, sp12, sp23, sp30, sp02, sp13} := by
  refine (Finset.eq_univ_of_card ({sp01, sp12, sp23, sp30, sp02, sp13} : Finset _) ?_).symm
  rw [card_serverPair 4, ← Finset.card_image_of_injective _ pairServers_injective]
  simp only [Finset.image_insert, Finset.image_singleton, pairServers_sp]; decide
private lemma sum_serverPair_four (f : ServerPair 4 → ℝ) :
    (∑ e : ServerPair 4, f e) = f sp01 + f sp12 + f sp23 + f sp30 + f sp02 + f sp13 := by
  rw [univ_serverPair_four]
  repeat rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← pairServers_injective.eq_iff,
      pairServers_sp]; decide)]
  rw [Finset.sum_singleton]; ring
private noncomputable def alphaFrom {N : ℕ} (P : ServerPair N → ℝ) (U : Finset (Fin N)) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ e : ServerPair N,
      (P e / ((U ∪ pairServers e).card : ℝ)) * alphaFrom P (U ∪ pairServers e) m
private lemma alphaFrom_empty {N : ℕ} (P : ServerPair N → ℝ) (m : ℕ) :
    alphaFrom P ∅ m = alphaCoeff N P m := by
  suffices h : ∀ (k : ℕ) (U : Finset (Fin N)), alphaFrom P U k = ∑ c : Fin k → ServerPair N,
      ∏ i : Fin k, P (c i) / ((U ∪ (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).biUnion
        (fun j ↦ pairServers (c j))).card : ℝ) by
    rw [h m ∅, alphaCoeff_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [Finset.empty_union]
  intro k; induction k with
  | zero => intro U; simp [alphaFrom]
  | succ k ih =>
    intro U; rw [alphaFrom, ← (Fin.consEquiv fun _ : Fin (k + 1) ↦ ServerPair N).sum_comp,
      Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ih (U ∪ pairServers e), Finset.mul_sum]; refine Finset.sum_congr rfl fun tl _ ↦ ?_
    let c : Fin (k + 1) → ServerPair N := Fin.cons e tl
    change _ = ∏ i : Fin (k + 1), P (c i) / ((U ∪ (Finset.univ.filter (fun j : Fin (k + 1) ↦
      j ≤ i)).biUnion (fun j ↦ pairServers (c j))).card : ℝ)
    rw [Fin.prod_univ_succ]; congr 1
    · rw [show (Finset.univ.filter fun j : Fin (k + 1) ↦ j ≤ 0) = {0} by ext j; simp,
        Finset.singleton_biUnion]; rfl
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hunion : (U ∪ pairServers e) ∪ (Finset.univ.filter (fun s : Fin k ↦ s ≤ r)).biUnion
          (fun s ↦ pairServers (tl s)) = U ∪ (Finset.univ.filter (fun j : Fin (k + 1) ↦
            j ≤ r.succ)).biUnion (fun j ↦ pairServers (c j)) := by
        ext v; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨j, hjk, hvj⟩ ↦ ?_⟩
        · rcases h with (hvU | hve) | ⟨s, hsr, hvs⟩
          exacts [Or.inl hvU, Or.inr ⟨0, Fin.zero_le _, hve⟩,
            Or.inr ⟨s.succ, Fin.succ_le_succ_iff.mpr hsr, hvs⟩]
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨s, rfl⟩
          exacts [Or.inl (Or.inr hvj), Or.inr ⟨s, Fin.succ_le_succ_iff.mp hjk, hvj⟩]
      rw [hunion]; rfl
private lemma alphaCoeff_eq_zero_of_zero {N k : ℕ} {P : ServerPair N → ℝ} (hP : ∀ e, P e = 0) :
    alphaCoeff N P (k + 1) = 0 := by rw [← alphaFrom_empty, alphaFrom]; simp [hP]
private lemma alphaFrom_of_closed {N : ℕ} {P : ServerPair N → ℝ} {U : Finset (Fin N)}
    (hc : ∀ e : ServerPair N, ¬ pairServers e ⊆ U → P e = 0) (m : ℕ) :
    alphaFrom P U m = ((∑ e : ServerPair N, P e) / (U.card : ℝ)) ^ m := by
  induction m with
  | zero => simp [alphaFrom]
  | succ m ih =>
    rw [alphaFrom]; have ht : ∀ e : ServerPair N, (P e / ((U ∪ pairServers e).card : ℝ)) *
        alphaFrom P (U ∪ pairServers e) m =
          (P e / (U.card : ℝ)) * ((∑ e', P e') / (U.card : ℝ)) ^ m := fun e ↦ by
      by_cases hsub : pairServers e ⊆ U
      · rw [Finset.union_eq_left.mpr hsub, ih]
      · simp [hc e hsub]
    simp_rw [ht, ← Finset.sum_mul, ← Finset.sum_div, pow_succ']
private lemma alphaFrom_univ_four {P : ServerPair 4 → ℝ} (m : ℕ) :
    alphaFrom P Finset.univ m = ((∑ e : ServerPair 4, P e) / 4) ^ m := by
  rw [alphaFrom_of_closed (U := Finset.univ) (fun _ h ↦ absurd (Finset.subset_univ _) h) m]; simp
private lemma alphaCoeff_of_support_subsingleton {N : ℕ} {P : ServerPair N → ℝ}
    (e₀ : ServerPair N) (hP : ∀ e, e ≠ e₀ → P e = 0) (m : ℕ) :
    alphaCoeff N P m = (P e₀ / 2) ^ m := by
  cases m with
  | zero => rw [alphaCoeff_zero, pow_zero]
  | succ k =>
    have hc : ∀ e, ¬ pairServers e ⊆ pairServers e₀ → P e = 0 :=
      fun e h ↦ hP e (fun heq ↦ h (heq ▸ Finset.Subset.rfl))
    have hs : ∑ e : ServerPair N, P e = P e₀ := Finset.sum_eq_single e₀ (fun e _ ↦ hP e)
      (fun h ↦ absurd (Finset.mem_univ e₀) h)
    rw [← alphaFrom_empty, alphaFrom, Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [hP e hne])
      (fun h ↦ absurd (Finset.mem_univ e₀) h), Finset.empty_union, alphaFrom_of_closed hc k, hs,
      card_pairServers, Nat.cast_ofNat, pow_succ']
private lemma alphaCoeff_succ_of_const {P : ServerPair 4 → ℝ} {p V : ℝ} {k : ℕ}
    (he : ∀ e, P e = 0 ∨ P e = p) (hf : ∀ e, P e = p → alphaFrom P (pairServers e) k = V) :
    alphaCoeff 4 P (k + 1) = ((∑ e : ServerPair 4, P e) / 2) * V := by
  rw [← alphaFrom_empty, alphaFrom]
  have ht : ∀ e : ServerPair 4, (P e / ((∅ ∪ pairServers e).card : ℝ)) *
      alphaFrom P (∅ ∪ pairServers e) k = (P e / 2) * V := fun e ↦ by
    rw [Finset.empty_union, card_pairServers, Nat.cast_ofNat]
    rcases he e with h0 | hp' <;> [simp [h0]; rw [hf e hp']]
  simp_rw [ht, ← Finset.sum_mul, ← Finset.sum_div]
private lemma solve_alphaFrom_rec {f : ℕ → ℝ} {p A B : ℝ} (hp2 : 1 - 2 * p ≠ 0)
    (hp3 : 1 - 3 * p ≠ 0) (h0 : f 0 = 1)
    (hstep : ∀ k, f (k + 1) = (p / 2) * f k + A * (1 / 4 : ℝ) ^ k + B * (1 / 6 : ℝ) ^ k) (k : ℕ) :
    f k = (4 * A / (1 - 2 * p)) * (1 / 4 : ℝ) ^ k + (6 * B / (1 - 3 * p)) * (1 / 6 : ℝ) ^ k +
      (1 - 4 * A / (1 - 2 * p) - 6 * B / (1 - 3 * p)) * (p / 2) ^ k := by
  have hp2' : 1 - p * 2 ≠ 0 := fun h ↦ hp2 (by linarith)
  have hp3' : 1 - p * 3 ≠ 0 := fun h ↦ hp3 (by linarith)
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [hstep k, ih, pow_succ, pow_succ, pow_succ]; field_simp; ring
private lemma union_eq_univ_of_card_three_of_not_subset {U : Finset (Fin 4)} (hU : U.card = 3)
    {e : ServerPair 4} (he : ¬ pairServers e ⊆ U) : U ∪ pairServers e = Finset.univ := by
  obtain ⟨v, hve, hvU⟩ := Finset.not_subset.mp he
  have hge := Finset.card_le_card (s := insert v U) (t := U ∪ pairServers e)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hve, Finset.subset_union_left⟩)
  rw [Finset.card_insert_of_notMem hvU, hU] at hge
  have hle := (Finset.card_le_univ (U ∪ pairServers e)).trans_eq (Fintype.card_fin 4)
  exact Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
private lemma exists_compl_serverPair_of_card_two {T : Finset (Fin 4)} (hT : T.card = 2) :
    ∃ ec : ServerPair 4, pairServers ec = Finset.univ \ T ∧
      ∀ e : ServerPair 4, Disjoint (pairServers e) T ↔ e = ec := by
  let S : Finset (Fin 4) := Finset.univ \ T
  have hS2 : S.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hT]
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS2
  refine ⟨mkServerPair a b hab, by rw [pairServers_mkServerPair, ← hSab],
    fun e ↦ ⟨fun hd ↦ pairServers_injective ?_, fun heq ↦ ?_⟩⟩
  · rw [pairServers_mkServerPair, ← hSab]
    exact Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hd hx⟩)
      (by rw [hS2, card_pairServers])
  · subst heq; rw [pairServers_mkServerPair, ← hSab]; exact Finset.sdiff_disjoint
private lemma three_le_card_union_pairServers {N : ℕ} {e₀ e : ServerPair N} (hne : e ≠ e₀) :
    3 ≤ (pairServers e₀ ∪ pairServers e).card := by
  by_contra! hlt
  have heq := Finset.eq_of_subset_of_card_le
    (Finset.subset_union_left (s₁ := pairServers e₀) (s₂ := pairServers e))
    (by rw [card_pairServers]; omega)
  have hsub : pairServers e ⊆ pairServers e₀ :=
    heq ▸ Finset.subset_union_right (s₁ := pairServers e₀) (s₂ := pairServers e)
  exact hne (pairServers_injective (Finset.eq_of_subset_of_card_le hsub (by simp)))
private lemma card_union_pairServers_eq_three {e₀ e : ServerPair 4} (hne : e ≠ e₀)
    (hnd : ¬ Disjoint (pairServers e) (pairServers e₀)) :
    (pairServers e₀ ∪ pairServers e).card = 3 := by
  obtain ⟨v, hve, hve₀⟩ := Finset.not_disjoint_iff.mp hnd
  have hadd := Finset.card_union_add_card_inter (pairServers e₀) (pairServers e)
  have hi : 1 ≤ (pairServers e₀ ∩ pairServers e).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve₀, hve⟩⟩
  have hge := three_le_card_union_pairServers hne
  rw [card_pairServers, card_pairServers] at hadd; omega
private structure IsFourEdgeRegular (P : ServerPair 4 → ℝ) (p : ℝ) : Prop where
  prob : IsProbDist P
  disjoint_singleton_sum :
    ∀ v : Fin 4, ∑ e ∈ Finset.univ.filter (fun e ↦ Disjoint (pairServers e) {v}), P e = 1 / 2
  edge_zero_or_eq : ∀ e : ServerPair 4, P e = 0 ∨ P e = p
  compl_eq : ∀ {e ec : ServerPair 4}, Disjoint (pairServers ec) (pairServers e) → P ec = P e
private lemma subset_erase_iff_disjoint_singleton {e : ServerPair 4} {v : Fin 4} :
    pairServers e ⊆ Finset.univ.erase v ↔ Disjoint (pairServers e) {v} := by
  rw [Finset.disjoint_singleton_right]
  exact ⟨fun h hv ↦ (Finset.mem_erase.mp (h hv)).1 rfl,
    fun hv x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), Finset.mem_univ x⟩⟩
private lemma IsFourEdgeRegular.alphaFrom_card_three {P : ServerPair 4 → ℝ} {p : ℝ}
    (hR : IsFourEdgeRegular P p) {U : Finset (Fin 4)} (hU : U.card = 3) (m : ℕ) :
    alphaFrom P U m = (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ m - (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ m := by
  have hnot : ∃ v : Fin 4, v ∉ U := by
    by_contra! hall; have := Finset.eq_univ_of_forall hall; simp [this] at hU
  obtain ⟨v, hv⟩ := hnot
  have hUv : U = Finset.univ.erase v := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), Finset.mem_univ x⟩) (by simp [hU])
  have hin : ∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ U), P e = 1 / 2 := by
    rw [hUv, show (Finset.univ.filter fun e : ServerPair 4 ↦ pairServers e ⊆ Finset.univ.erase v) =
      Finset.univ.filter (fun e ↦ Disjoint (pairServers e) {v}) by
        ext e; simp [subset_erase_iff_disjoint_singleton]]; exact hR.disjoint_singleton_sum v
  have hout : ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ pairServers e ⊆ U), P e = 1 / 2 := by
    have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ pairServers e ⊆ U) P
    linarith [hR.prob.sum_eq_one]
  induction m with
  | zero => simp [alphaFrom]; norm_num
  | succ m ih =>
    rw [alphaFrom]; let f : ServerPair 4 → ℝ := fun e ↦
      (P e / ((U ∪ pairServers e).card : ℝ)) * alphaFrom P (U ∪ pairServers e) m
    change ∑ e : ServerPair 4, f e = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ pairServers e ⊆ U) f]
    have ht1 : ∀ e ∈ Finset.univ.filter (fun e ↦ pairServers e ⊆ U),
        f e = (P e / 3) * alphaFrom P U m := fun e he ↦ by
      simp only [f, Finset.union_eq_left.mpr (Finset.mem_filter.mp he).2, hU, Nat.cast_ofNat]
    have ht2 : ∀ e ∈ Finset.univ.filter (fun e ↦ ¬ pairServers e ⊆ U),
        f e = (P e / 4) * (1 / 4 : ℝ) ^ m := fun e he ↦ by
      simp only [f, union_eq_univ_of_card_three_of_not_subset hU (Finset.mem_filter.mp he).2,
        Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, alphaFrom_univ_four,
        hR.prob.sum_eq_one, one_div]
    rw [Finset.sum_congr rfl ht1, Finset.sum_congr rfl ht2, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_mul, ← Finset.sum_div, hin, hout, ih]; ring
private lemma IsFourEdgeRegular.sum_eval {P : ServerPair 4 → ℝ} {p : ℝ}
    (hR : IsFourEdgeRegular P p) (hp : p ≠ 0) (f : ℝ → ℝ) :
    (∑ e : ServerPair 4, f (P e)) = 6 * f 0 + (f p - f 0) / p := by
  have hlin : ∀ e : ServerPair 4, f (P e) = f 0 + ((f p - f 0) / p) * P e := fun e ↦ by
    rcases hR.edge_zero_or_eq e with h0 | hp' <;> [rw [h0]; rw [hp']] <;> [ring; (field_simp; ring)]
  simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_serverPair,
    ← Finset.mul_sum, hR.prob.sum_eq_one, nsmul_eq_mul]
  rw [show Nat.choose 4 2 = 6 by decide]; push_cast; ring
private lemma IsFourEdgeRegular.cosIdleWeight_singleton {P : ServerPair 4 → ℝ} {p lam mu : ℝ}
    (hR : IsFourEdgeRegular P p) (v : Fin 4) :
    cosIdleWeight 4 lam mu P [v] = mu / (2 * lam) := by
  rw [Papers.arxiv_2111_05777.cosIdleWeight_singleton,
    cosCompatArrivalRate_eq_sub_disjoint 4 lam hR.prob, hR.disjoint_singleton_sum v]; ring
private lemma IsFourEdgeRegular.alphaCoeff_four {P : ServerPair 4 → ℝ} {p : ℝ}
    (hR : IsFourEdgeRegular P p) (hp2 : 1 - 2 * p ≠ 0) (hp3 : 1 - 3 * p ≠ 0) (m : ℕ) :
    alphaCoeff 4 P m = ((4 - 6 * p) / (1 - 2 * p)) * (1 / 4 : ℝ) ^ m -
      ((3 - 6 * p) / (1 - 3 * p)) * (1 / 6 : ℝ) ^ m +
      (p / ((1 - 2 * p) * (1 - 3 * p))) * (p / 2) ^ m := by
  have hp2' : 1 - p * 2 ≠ 0 := fun h ↦ hp2 (by linarith)
  have hp3' : 1 - p * 3 ≠ 0 := fun h ↦ hp3 (by linarith)
  have hstep : ∀ (e₀ : ServerPair 4), P e₀ = p → ∀ k : ℕ,
      alphaFrom P (pairServers e₀) (k + 1) = (p / 2) * alphaFrom P (pairServers e₀) k +
        ((2 - 3 * p) / 4) * (1 / 4 : ℝ) ^ k + (-(1 - 2 * p) / 6) * (1 / 6 : ℝ) ^ k :=
    fun e₀ he₀ k ↦ by
      obtain ⟨ec, hsec, hec⟩ := exists_compl_serverPair_of_card_two (card_pairServers e₀)
      have hPec : P ec = p := (hR.compl_eq ((hec ec).mpr rfl)).trans he₀
      have he_ne : e₀ ≠ ec := fun h ↦ by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [card_pairServers e₀]; decide)
        exact Finset.disjoint_left.mp ((hec e₀).mpr h) ha ha
      rw [alphaFrom]; let g : ServerPair 4 → ℝ := fun e ↦
        (P e / ((pairServers e₀ ∪ pairServers e).card : ℝ)) *
          alphaFrom P (pairServers e₀ ∪ pairServers e) k
      let S : Finset (ServerPair 4) := (Finset.univ.erase e₀).erase ec
      have hmec : ec ∈ Finset.univ.erase e₀ := Finset.mem_erase.mpr ⟨he_ne.symm, Finset.mem_univ _⟩
      have hgec : g ec = (p / 4) * (1 / 4 : ℝ) ^ k := by
        have hu : pairServers e₀ ∪ pairServers ec = Finset.univ := by
          rw [hsec, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        simp only [g, hu, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, alphaFrom_univ_four,
          hR.prob.sum_eq_one, hPec, one_div]
      have hSt : ∀ e ∈ S, g e =
          (P e / 3) * ((3 / 2 : ℝ) * (1 / 4 : ℝ) ^ k - (1 / 2 : ℝ) * (1 / 6 : ℝ) ^ k) :=
        fun e heS ↦ by
          have hc3 := card_union_pairServers_eq_three
            (Finset.mem_erase.mp (Finset.mem_erase.mp heS).2).1
            (fun hd ↦ (Finset.mem_erase.mp heS).1 ((hec e).mp hd))
          simp only [g, hR.alphaFrom_card_three hc3 k, hc3, Nat.cast_ofNat]
      have hSP : ∑ e ∈ S, P e = 1 - 2 * p := by
        have htot := hR.prob.sum_eq_one
        rw [← Finset.add_sum_erase _ P (Finset.mem_univ e₀),
          ← Finset.add_sum_erase _ P hmec] at htot; linarith [he₀, hPec]
      change ∑ e : ServerPair 4, g e = _
      rw [← Finset.add_sum_erase _ g (Finset.mem_univ e₀), ← Finset.add_sum_erase _ g hmec,
        show g e₀ = (p / 2) * alphaFrom P (pairServers e₀) k by
          simp only [g, Finset.union_idempotent, card_pairServers, Nat.cast_ofNat, he₀],
        hgec, Finset.sum_congr rfl hSt, ← Finset.sum_mul, ← Finset.sum_div, hSP]; ring
  rw [div_mul_eq_div_div p (1 - 2 * p) (1 - 3 * p)]
  cases m with
  | zero => rw [alphaCoeff_zero]; simp only [pow_zero, mul_one]; field_simp; ring
  | succ k =>
    rw [alphaCoeff_succ_of_const hR.edge_zero_or_eq (fun e he ↦
      solve_alphaFrom_rec hp2 hp3 rfl (hstep e he) k), hR.prob.sum_eq_one, pow_succ]
    field_simp; ring
private lemma IsFourEdgeRegular.alphaCoeff_compat_singleton {P : ServerPair 4 → ℝ} {p : ℝ}
    (hR : IsFourEdgeRegular P p) (hp0 : p ≠ 0) (hp2 : 1 - 2 * p ≠ 0) (hp3 : 1 - 3 * p ≠ 0)
    (v : Fin 4) (k : ℕ) :
    alphaCoeff 4 (compatWaitingPolicy P {v}) (k + 1) =
      (3 * (1 - 2 * p) / (2 * (1 - 3 * p))) * (1 / 6 : ℝ) ^ (k + 1) -
        (1 / (2 * (1 - 3 * p))) * (p / 2) ^ (k + 1) := by
  have hp2' : 1 - p * 2 ≠ 0 := fun h ↦ hp2 (by linarith)
  have hp3' : 1 - p * 3 ≠ 0 := fun h ↦ hp3 (by linarith)
  let P₁ := compatWaitingPolicy P {v}
  have hsumP₁ : ∑ e : ServerPair 4, P₁ e = 1 / 2 := by
    simpa only [P₁, compatWaitingPolicy_apply, Finset.sum_filter] using hR.disjoint_singleton_sum v
  have hout : ∀ e : ServerPair 4, ¬ pairServers e ⊆ Finset.univ.erase v → P₁ e = 0 := fun e he ↦ by
    dsimp only [P₁]; rw [compatWaitingPolicy_apply, ite_eq_right_iff]
    exact fun hd ↦ absurd (subset_erase_iff_disjoint_singleton.mpr hd) he
  have hW : ∀ m : ℕ, alphaFrom P₁ (Finset.univ.erase v) m = (1 / 6 : ℝ) ^ m := fun m ↦ by
    rw [alphaFrom_of_closed hout m, hsumP₁, show (Finset.univ.erase v).card = 3 by simp]; norm_num
  have hP₁_or : ∀ e, P₁ e = 0 ∨ P₁ e = p := fun e ↦ by
    by_cases hd : Disjoint (pairServers e) {v}
    · simpa [P₁, compatWaitingPolicy_apply, hd] using hR.edge_zero_or_eq e
    · left; simp [P₁, compatWaitingPolicy_apply, hd]
  have hstep : ∀ (e₀ : ServerPair 4), P₁ e₀ = p → ∀ m : ℕ,
      alphaFrom P₁ (pairServers e₀) (m + 1) = (p / 2) * alphaFrom P₁ (pairServers e₀) m +
        0 * (1 / 4 : ℝ) ^ m + ((1 - 2 * p) / 6) * (1 / 6 : ℝ) ^ m := fun e₀ he₀ m ↦ by
    have hd₀ : Disjoint (pairServers e₀) {v} := by
      by_contra hnd; simp [P₁, compatWaitingPolicy_apply, hnd] at he₀; exact hp0 he₀.symm
    have hsub₀ := subset_erase_iff_disjoint_singleton.mpr hd₀
    rw [alphaFrom, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), Finset.union_idempotent,
      card_pairServers, Nat.cast_ofNat, he₀]
    have hrest : ∀ e ∈ Finset.univ.erase e₀, (P₁ e / ((pairServers e₀ ∪ pairServers e).card : ℝ)) *
        alphaFrom P₁ (pairServers e₀ ∪ pairServers e) m = (P₁ e / 3) * (1 / 6 : ℝ) ^ m :=
      fun e he ↦ by
        by_cases hd : Disjoint (pairServers e) {v}
        · have hsub_u := Finset.union_subset hsub₀ (subset_erase_iff_disjoint_singleton.mpr hd)
          have hc3 := three_le_card_union_pairServers (Finset.ne_of_mem_erase he)
          rw [Finset.eq_of_subset_of_card_le hsub_u (by simp; omega),
            show (Finset.univ.erase v).card = 3 by simp, Nat.cast_ofNat, hW m]
        · simp [show P₁ e = 0 by simp [P₁, compatWaitingPolicy_apply, hd]]
    have hsum_er : ∑ e ∈ Finset.univ.erase e₀, P₁ e = 1 / 2 - p := by
      have h := Finset.add_sum_erase Finset.univ P₁ (Finset.mem_univ e₀); linarith [hsumP₁, he₀]
    rw [Finset.sum_congr rfl hrest, ← Finset.sum_mul, ← Finset.sum_div, hsum_er]; ring
  change alphaCoeff 4 P₁ (k + 1) = _
  rw [alphaCoeff_succ_of_const hP₁_or (fun e he ↦ solve_alphaFrom_rec hp2 hp3 rfl (hstep e he) k),
    hsumP₁, pow_succ, pow_succ, div_mul_eq_div_div]; field_simp; ring
private lemma sum_idleListsOfLength_succ_snoc (N L : ℕ) (g : List (Fin N) → ℝ) :
    ∑ w ∈ idleListsOfLength N (L + 1), g w = ∑ u ∈ idleListsOfLength N L,
      ∑ v ∈ (Finset.univ : Finset (Fin N)).filter (fun v ↦ v ∉ u), g (u ++ [v]) := by
  symm; rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ p.1 ++ [p.2]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp; rw [Finset.mem_sigma, mem_idleListsOfLength, Finset.mem_filter] at hp
    refine mem_idleListsOfLength.mpr ⟨List.nodup_append.mpr ⟨hp.1.1, List.nodup_singleton _, ?_⟩,
      by simp [hp.1.2]⟩
    intro a ha b hb hab; subst hab; rw [List.mem_singleton.mp hb] at ha; exact hp.2.2 ha
  · intro p₁ _ p₂ _ h; exact Sigma.ext (List.append_inj_left' h rfl)
      (heq_of_eq (List.singleton_inj.mp (List.append_inj_right' h rfl)))
  · intro w hw; obtain ⟨hnd, hlen⟩ := mem_idleListsOfLength.mp hw
    have hw_ne : w ≠ [] := by intro h; simp [h] at hlen
    have hsplit : w.dropLast ++ [w.getLast hw_ne] = w := List.dropLast_append_getLast hw_ne
    have hnd' := List.nodup_append.mp (hsplit.symm ▸ hnd)
    exact ⟨⟨w.dropLast, w.getLast hw_ne⟩, Finset.mem_sigma.mpr
      ⟨mem_idleListsOfLength.mpr ⟨hnd'.1, by simp [hlen]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hm ↦ hnd'.2.2 _ hm _ (List.mem_singleton_self _) rfl⟩⟩, hsplit⟩
private lemma sum_idleListsOfLength_four_step {L : ℕ} (hL2 : 2 ≤ L) {lam mu : ℝ}
    {P : ServerPair 4 → ℝ} (hP : IsProbDist P) :
    ∑ w ∈ idleListsOfLength 4 (L + 1), cosIdleWeight 4 lam mu P w =
      (((4 - L : ℕ) : ℝ) * (mu / (4 * lam))) *
        ∑ u ∈ idleListsOfLength 4 L, cosIdleWeight 4 lam mu P u := by
  rw [sum_idleListsOfLength_succ_snoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hnd, hlen⟩ := mem_idleListsOfLength.mp hu
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin 4)).filter (fun v ↦ v ∉ u),
      cosIdleWeight 4 lam mu P (u ++ [v]) = cosIdleWeight 4 lam mu P u * (mu / (4 * lam)) :=
    fun v hv ↦ by
      have hd : (u ++ [v]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton v,
        fun a ha b hb hab ↦ by
          subst hab; rw [List.mem_singleton.mp hb] at ha; exact (Finset.mem_filter.mp hv).2 ha⟩
      have hc : 4 ≤ (u ++ [v]).toFinset.card + 1 := by
        rw [List.toFinset_card_of_nodup hd, List.length_append, hlen, List.length_singleton]; omega
      rw [cosIdleWeight_append_singleton, cosCompatArrivalRate_of_le_card_add_one lam hP hc]
      norm_num
  have hcnt : ((Finset.univ : Finset (Fin 4)).filter fun v ↦ v ∉ u).card = 4 - L := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v : Fin 4 ↦ v ∈ u)
    rw [show ((Finset.univ : Finset (Fin 4)).filter (· ∈ u)) = u.toFinset by ext v; simp,
      List.toFinset_card_of_nodup hnd, hlen, Finset.card_fin] at hadd; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcnt, nsmul_eq_mul]; ring
private lemma sum_idleListsOfLength_four_one (g : List (Fin 4) → ℝ) :
    ∑ u ∈ idleListsOfLength 4 1, g u = g [0] + g [1] + g [2] + g [3] := by
  rw [sum_idleListsOfLength_succ_snoc 4 0, idleListsOfLength_zero, Finset.sum_singleton,
    show ((Finset.univ : Finset (Fin 4)).filter (· ∉ ([] : List (Fin 4)))) = {0, 1, 2, 3}
      by rw [univ_fin_four]; decide]
  simp only [List.nil_append, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]; ring
private lemma sum_unordered_two_fin_four (G : Finset (Fin 4) → ℝ) :
    ∑ u ∈ idleListsOfLength 4 2, G u.toFinset = 2 * ∑ e : ServerPair 4, G (pairServers e) := by
  have her : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} ∧ Finset.univ.erase (1 : Fin 4) = {0, 2, 3} ∧
      Finset.univ.erase (2 : Fin 4) = {0, 1, 3} ∧ Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by
    rw [univ_fin_four]; decide
  rw [sum_idleListsOfLength_succ_snoc 4 1, sum_idleListsOfLength_four_one]
  simp_rw [show ∀ a : Fin 4, ((Finset.univ : Finset (Fin 4)).filter (· ∉ ([a] : List (Fin 4)))) =
      Finset.univ.erase a from fun a ↦ by ext v; simp [Finset.mem_erase], List.singleton_append]
  rw [her.1, her.2.1, her.2.2.1, her.2.2.2, sum_serverPair_four]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, pairServers_sp]
  rw [Finset.pair_comm 1 0, Finset.pair_comm 2 0, Finset.pair_comm 2 1, Finset.pair_comm 0 3,
    Finset.pair_comm 3 1, Finset.pair_comm 3 2]; ring
private lemma IsFourEdgeRegular.sum_idleLists_two_gen {P : ServerPair 4 → ℝ} {p lam mu : ℝ}
    (hR : IsFourEdgeRegular P p) (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (hlam : lam ≠ 0) (m : ℕ) :
    ∑ u ∈ idleListsOfLength 4 2,
      alphaCoeff 4 (compatWaitingPolicy P u.toFinset) m * cosIdleWeight 4 lam mu P u =
      2 * ((6 : ℝ) * ((0 : ℝ) ^ m * (mu ^ 2 / (8 * lam ^ 2))) +
        (((p / 2) ^ m * (mu ^ 2 / (8 * (1 - p) * lam ^ 2)) -
          (0 : ℝ) ^ m * (mu ^ 2 / (8 * lam ^ 2))) / p)) := by
  let G : Finset (Fin 4) → ℝ := fun T ↦ alphaCoeff 4 (compatWaitingPolicy P T) m *
    ((mu / (2 * lam)) * (mu / cosCompatArrivalRate 4 lam P T))
  have hu : ∀ u ∈ idleListsOfLength 4 2,
      alphaCoeff 4 (compatWaitingPolicy P u.toFinset) m * cosIdleWeight 4 lam mu P u =
        G u.toFinset := fun u hu ↦ by
    obtain ⟨_, hlen⟩ := mem_idleListsOfLength.mp hu
    rcases u with _ | ⟨u₁, _ | ⟨u₂, _ | _⟩⟩ <;> try (simp at hlen; done)
    change _ * cosIdleWeight 4 lam mu P ([u₁] ++ [u₂]) = G _
    rw [cosIdleWeight_append_singleton, hR.cosIdleWeight_singleton u₁, List.singleton_append]
  have he : ∀ e₀ : ServerPair 4,
      G (pairServers e₀) = (P e₀ / 2) ^ m * (mu ^ 2 / (8 * (1 - P e₀) * lam ^ 2)) := fun e₀ ↦ by
    obtain ⟨ec, _, hec⟩ := exists_compl_serverPair_of_card_two (card_pairServers e₀)
    have hPec : P ec = P e₀ := hR.compl_eq ((hec ec).mpr rfl)
    have h1P : 1 - P e₀ ≠ 0 := by
      rcases hR.edge_zero_or_eq e₀ with h0 | hp' <;> [rw [h0]; rw [hp']] <;> [norm_num; exact hp1]
    have hrate : cosCompatArrivalRate 4 lam P (pairServers e₀) = 4 * lam * (1 - P e₀) := by
      rw [cosCompatArrivalRate_eq_sub_disjoint 4 lam hR.prob,
        show (Finset.univ.filter fun e ↦ Disjoint (pairServers e) (pairServers e₀)) = {ec} by
          ext e; simp [hec], Finset.sum_singleton, hPec]; norm_num
    have ha : alphaCoeff 4 (compatWaitingPolicy P (pairServers e₀)) m = (P e₀ / 2) ^ m := by
      rw [alphaCoeff_of_support_subsingleton ec (fun e hne' ↦ by
        rw [compatWaitingPolicy_apply, ite_eq_right_iff]
        exact fun hd ↦ absurd ((hec e).mp hd) hne')]; simp [(hec ec).mpr rfl, hPec]
    dsimp only [G]; rw [ha, hrate]; simp only [div_mul_eq_div_div]; field_simp; ring
  rw [Finset.sum_congr rfl hu, sum_unordered_two_fin_four G]
  simp_rw [he, hR.sum_eval hp0 (fun x ↦ (x / 2) ^ m * (mu ^ 2 / (8 * (1 - x) * lam ^ 2)))]
  simp only [zero_div, sub_zero, mul_one]
private lemma sum_cosFiber_level_split {lam mu : ℝ} (P : ServerPair 4 → ℝ) (q : ℕ) :
    ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu P s =
      ∑ L ∈ (Finset.range 5).filter (fun L ↦ 4 - L ≤ q), (∑ u ∈ idleListsOfLength 4 L,
        alphaCoeff 4 (compatWaitingPolicy P u.toFinset) (q - (4 - L)) *
          cosIdleWeight 4 lam mu P u) * (4 * lam / mu) ^ (q - (4 - L)) := by
  rw [sum_cosLevelFinset_eq_sum_idleListsOfLength]; refine Finset.sum_congr rfl fun L _ ↦ ?_
  simp_rw [sum_cosFiberFinset_cosUnnormWeight]
  rw [Finset.sum_attach (idleListsOfLength 4 L) (fun u : List (Fin 4) ↦
    alphaCoeff 4 (compatWaitingPolicy P u.toFinset) (q - (4 - L)) *
      ((4 : ℕ) * lam / mu) ^ (q - (4 - L)) * cosIdleWeight 4 lam mu P u), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
private lemma sum_idleLists_three_ge_eq_zero {L k : ℕ} (hL : 3 ≤ L) (lam mu : ℝ)
    (P : ServerPair 4 → ℝ) : ∑ u ∈ idleListsOfLength 4 L,
      alphaCoeff 4 (compatWaitingPolicy P u.toFinset) (k + 1) * cosIdleWeight 4 lam mu P u = 0 :=
  Finset.sum_eq_zero fun u hu ↦ by
    obtain ⟨hnd, hlen⟩ := mem_idleListsOfLength.mp hu
    have hz : ∀ e : ServerPair 4, compatWaitingPolicy P u.toFinset e = 0 := fun e ↦ by
      rw [compatWaitingPolicy_apply, ite_eq_right_iff]; intro hdisj; exfalso
      have hcard := Finset.card_union_of_disjoint hdisj
      have hle := (Finset.card_le_univ (pairServers e ∪ u.toFinset)).trans_eq (Fintype.card_fin 4)
      rw [card_pairServers, List.toFinset_card_of_nodup hnd, hlen] at hcard; omega
    rw [alphaCoeff_eq_zero_of_zero hz, zero_mul]
private lemma IsFourEdgeRegular.sum_level_zero {P : ServerPair 4 → ℝ} {p lam mu : ℝ}
    (hR : IsFourEdgeRegular P p) (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (hlam : lam ≠ 0) :
    ∑ s ∈ cosLevelFinset 4 0, cosUnnormWeight 4 lam mu P s =
      ((7 - 6 * p) / (32 * (1 - p))) / (lam / mu) ^ 4 := by
  have h2 := hR.sum_idleLists_two_gen (lam := lam) (mu := mu) hp0 hp1 hlam 0
  simp only [alphaCoeff_zero, one_mul, pow_zero] at h2
  rw [sum_cosFiber_level_split,
    show (Finset.range 5).filter (fun L ↦ 4 - L ≤ 0) = {4} by decide, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, mul_one, alphaCoeff_zero, one_mul]
  rw [sum_idleListsOfLength_four_step (by decide : 2 ≤ 3) hR.prob,
    sum_idleListsOfLength_four_step (by decide : 2 ≤ 2) hR.prob, h2]
  by_cases hmu : mu = 0 <;> [simp [hmu]; (simp only [div_mul_eq_div_div]; field_simp; ring)]
private lemma IsFourEdgeRegular.sum_level_pos {P : ServerPair 4 → ℝ} {p lam mu : ℝ}
    (hR : IsFourEdgeRegular P p) (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (hp2 : 1 - 2 * p ≠ 0)
    (hp3 : 1 - 3 * p ≠ 0) (hlam : lam ≠ 0) (hmu : mu ≠ 0) {q : ℕ} (hq : 1 ≤ q) :
    ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu P s = (1 / (lam / mu) ^ 4) *
      (((4 - 6 * p) / (1 - 2 * p)) * (lam / mu) ^ q +
        (1 / (8 * p * (1 - p) * (1 - 2 * p) * (1 - 3 * p))) * (2 * p * (lam / mu)) ^ q -
        (81 * (1 - 2 * p) / (16 * (1 - 3 * p))) * (2 * (lam / mu) / 3) ^ q) := by
  have hp2' : 1 - p * 2 ≠ 0 := fun h ↦ hp2 (by linarith)
  have hp3' : 1 - p * 3 ≠ 0 := fun h ↦ hp3 (by linarith)
  have h20 := hR.sum_idleLists_two_gen (lam := lam) (mu := mu) hp0 hp1 hlam 0
  simp only [alphaCoeff_zero, one_mul, pow_zero] at h20
  by_cases hlt4 : q < 4
  · rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl <;> (
      rw [sum_cosFiber_level_split, Finset.sum_filter,
        show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceSub, Nat.reduceLeDiff,
        ↓reduceIte, pow_zero, pow_one, mul_one, alphaCoeff_zero, one_mul,
        sum_idleLists_three_ge_eq_zero (by decide : 3 ≤ 3) lam mu P,
        sum_idleLists_three_ge_eq_zero (by decide : 3 ≤ 4) lam mu P,
        sum_idleListsOfLength_four_step (by decide : 2 ≤ 2) hR.prob, sum_idleListsOfLength_four_one,
        hR.sum_idleLists_two_gen hp0 hp1 hlam 1, h20, hR.cosIdleWeight_singleton, zero_mul,
        mul_zero, sub_zero, add_zero, zero_add, div_mul_eq_div_div]
      field_simp; ring)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ q by omega)
    rw [sum_cosFiber_level_split, Finset.filter_true_of_mem (fun _ _ ↦ by omega),
      show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [show 4 + k - (4 - 0) = k by omega, show 4 + k - (4 - 1) = k + 1 by omega,
      show 4 + k - (4 - 2) = k + 2 by omega, show 4 + k - (4 - 3) = (k + 2) + 1 by omega,
      show 4 + k - (4 - 4) = (k + 3) + 1 by omega,
      sum_idleLists_three_ge_eq_zero (by decide : 3 ≤ 3) lam mu P,
      sum_idleLists_three_ge_eq_zero (by decide : 3 ≤ 4) lam mu P, idleListsOfLength_zero,
      Finset.sum_singleton, List.toFinset_nil, compatWaitingPolicy_empty, cosIdleWeight_nil,
      mul_one, sum_idleListsOfLength_four_one, hR.alphaCoeff_four hp2 hp3 k,
      hR.sum_idleLists_two_gen hp0 hp1 hlam (k + 2)]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      hR.alphaCoeff_compat_singleton hp0 hp2 hp3, hR.cosIdleWeight_singleton,
      zero_pow (Nat.succ_ne_zero (k + 1)), zero_mul, mul_zero, sub_zero]
    have hρ : lam / mu ≠ 0 := div_ne_zero hlam hmu
    rw [show 4 * lam / mu = 4 * (lam / mu) by ring,
      show mu ^ 2 = (lam / (lam / mu)) ^ 2 by field_simp,
      show mu / (2 * lam) = 1 / (2 * (lam / mu)) by field_simp]
    generalize lam / mu = ρ at hρ ⊢
    rw [div_pow lam ρ 2, pow_add (1 / 6 : ℝ) k 1, pow_add (p / 2) k 1, pow_add (p / 2) k 2,
      pow_add (4 * ρ) k 1, pow_add (4 * ρ) k 2, pow_add ρ 4 k, pow_add (2 * p * ρ) 4 k,
      pow_add (2 * ρ / 3) 4 k,
      show (1 / 4 : ℝ) ^ k = ρ ^ k / (4 * ρ) ^ k by field_simp; rw [← mul_pow]; ring_nf,
      show (1 / 6 : ℝ) ^ k = (2 * ρ / 3) ^ k / (4 * ρ) ^ k by field_simp; rw [← mul_pow]; ring_nf,
      show (p / 2) ^ k = (2 * p * ρ) ^ k / (4 * ρ) ^ k by field_simp; rw [← mul_pow]; ring_nf]
    have h4ρk : (4 * ρ) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero (by norm_num) hρ)
    simp only [div_mul_eq_div_div]; field_simp; ring
private lemma cosNormConst_of_three_geom {lam mu c₀ Z : ℝ} (c₁ a b c r₁ r₂ r₃ : ℝ)
    {P : ServerPair 4 → ℝ} (hP : IsProbDist P) (hStab : IsCocStable 4 lam mu P)
    (hInc : HasIncidentSupport P) (hr₁ : 0 ≤ r₁) (hr₁' : r₁ < 1) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃' : r₃ < 1)
    (h0 : ∑ s ∈ cosLevelFinset 4 0, cosUnnormWeight 4 lam mu P s = c₀)
    (hpos : ∀ q : ℕ, 1 ≤ q → ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu P s =
      c₁ * (a * r₁ ^ q + b * r₂ ^ q - c * r₃ ^ q))
    (hrat : c₀ + c₁ * (a * r₁ / (1 - r₁) + b * r₂ / (1 - r₂) - c * r₃ / (1 - r₃)) = Z⁻¹) :
    cosNormConst 4 lam mu P = Z := by
  have hg (d r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : HasSum (fun k : ℕ ↦ d * r ^ (1 + k))
      (d * r / (1 - r)) := by
    simpa only [pow_add, pow_one, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (d * r)
  have hshift : HasSum (fun n : ℕ ↦ ∑ s ∈ cosLevelFinset 4 (n + 1), cosUnnormWeight 4 lam mu P s)
      (c₁ * (a * r₁ / (1 - r₁) + b * r₂ / (1 - r₂) - c * r₃ / (1 - r₃))) :=
    ((((hg a r₁ hr₁ hr₁').add (hg b r₂ hr₂ hr₂')).sub (hg c r₃ hr₃ hr₃')).mul_left c₁).congr_fun
      fun n ↦ by rw [hpos (n + 1) (Nat.succ_pos n), Nat.add_comm 1 n]
  have hfull : HasSum (fun q : ℕ ↦ ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu P s) Z⁻¹ := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, ← hrat]
    simpa only [add_sub_cancel_left] using hshift
  rw [cosNormConst_eq_inv_of_hasSum_level hP hStab hInc hfull, inv_inv]

end FourServerRegular

section UniformFour

/-- Normalization prefactor $C^{*,\mathrm{c.o.s.}}_4(\rho) =
\frac{(1 - \rho)(3 - \rho)(3 - 2\rho)}{(1 + \rho)(3 + \rho)(3 + 2\rho)}$ for four-server uniform
c.o.s. -/
noncomputable def cosCompleteFourConst (ρ : ℝ) : ℝ :=
  (1 - ρ) * (3 - ρ) * (3 - 2 * ρ) / ((1 + ρ) * (3 + ρ) * (3 + 2 * ρ))
/-- Definitional unfolding of `cosCompleteFourConst`. -/
theorem cosCompleteFourConst_def (ρ : ℝ) : cosCompleteFourConst ρ =
    (1 - ρ) * (3 - ρ) * (3 - 2 * ρ) / ((1 + ρ) * (3 + ρ) * (3 + 2 * ρ)) := by rfl
/-- Strict positivity of `cosCompleteFourConst ρ` on $[0, 1)$. -/
theorem cosCompleteFourConst_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < cosCompleteFourConst ρ := by
  rw [cosCompleteFourConst_def]
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
private lemma isFourEdgeRegular_uniformPolicy : IsFourEdgeRegular (uniformPolicy 4) (1 / 6) where
  prob := isProbDist_uniformPolicy (by decide)
  disjoint_singleton_sum v := by
    rw [Finset.sum_filter, sum_serverPair_four]
    fin_cases v <;> (simp only [pairServers_sp, uniformPolicy_apply,
      show Nat.choose 4 2 = 6 by decide, Fin.isValue, Finset.disjoint_singleton_right,
      Finset.mem_insert, Finset.mem_singleton]; norm_num)
  edge_zero_or_eq _ := by
    right; rw [uniformPolicy_apply, show Nat.choose 4 2 = 6 by decide]; norm_num
  compl_eq _ := by simp [uniformPolicy_apply]
private lemma sum_cosLevelFinset_uniformPolicy_four_zero {lam mu : ℝ} (hlam : lam ≠ 0) :
    ∑ s ∈ cosLevelFinset 4 0, cosUnnormWeight 4 lam mu (uniformPolicy 4) s =
      (9 / 40 : ℝ) / (lam / mu) ^ 4 := by
  rw [isFourEdgeRegular_uniformPolicy.sum_level_zero (by norm_num) (by norm_num) hlam]; ring
private lemma sum_cosLevelFinset_uniformPolicy_four_pos {lam mu : ℝ}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) {q : ℕ} (hq : 1 ≤ q) :
    ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu (uniformPolicy 4) s =
      (9 / 40 : ℝ) / (lam / mu) ^ 4 *
        (20 * (lam / mu) ^ q + 12 * (lam / (3 * mu)) ^ q - 30 * (2 * lam / (3 * mu)) ^ q) := by
  rw [isFourEdgeRegular_uniformPolicy.sum_level_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlam hmu hq, show 2 * (1 / 6 : ℝ) * (lam / mu) = lam / (3 * mu) by ring,
    show 2 * (lam / mu) / 3 = 2 * lam / (3 * mu) by ring]; ring
/-- Closed-form normalization constant $C'$ for four-server uniform c.o.s. ($0 < \lambda < \mu$). -/
theorem cosNormConst_uniformPolicy_four {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    cosNormConst 4 lam mu (uniformPolicy 4) =
      (40 / 9 : ℝ) * (lam / mu) ^ 4 * cosCompleteFourConst (lam / mu) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ0 : 0 < lam / mu := div_pos hlam hmu
  have hρ1 : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  refine cosNormConst_of_three_geom ((9 / 40 : ℝ) / (lam / mu) ^ 4) 20 12 30
    (lam / mu) ((lam / mu) / 3) (2 * (lam / mu) / 3) (isProbDist_uniformPolicy (by decide))
    (isCocStable_uniformPolicy_four hlam hlt) (hasIncidentSupport_uniformPolicy (by decide))
    hρ0.le hρ1 (by linarith) (by linarith) (by linarith) (by linarith)
    (sum_cosLevelFinset_uniformPolicy_four_zero hlam.ne') (fun q hq ↦ ?_) ?_
  · rw [sum_cosLevelFinset_uniformPolicy_four_pos hlam.ne' hmu.ne' hq,
      show lam / (3 * mu) = (lam / mu) / 3 by ring,
      show 2 * lam / (3 * mu) = 2 * (lam / mu) / 3 by ring]
  · rw [cosCompleteFourConst_def]; generalize lam / mu = ρ at hρ0 hρ1 ⊢
    rw [show 1 - ρ / 3 = (3 - ρ) / 3 by ring, show 1 - 2 * ρ / 3 = (3 - 2 * ρ) / 3 by ring]
    obtain ⟨h1, h2, h3, h4, h5, h6, hρne⟩ : (1 - ρ ≠ 0) ∧ (3 - ρ ≠ 0) ∧ (3 - ρ * 2 ≠ 0) ∧
        (1 + ρ ≠ 0) ∧ (3 + ρ ≠ 0) ∧ (3 + ρ * 2 ≠ 0) ∧ ρ ≠ 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hρ0.ne'⟩
    simp only [div_mul_eq_div_div]; field_simp; ring
/-- Empty-system probability $\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 = 0\} =
C^{*,\mathrm{c.o.s.}}_4(\lambda / \mu)$ under four-server uniform c.o.s. -/
theorem cosQueuePMF_uniformPolicy_four_zero_toReal {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    (cosQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) 0).toReal =
      cosCompleteFourConst (lam / mu) := by
  have hmu : mu ≠ 0 := (hlam.trans hlt).ne'
  have hρ : lam / mu ≠ 0 := div_ne_zero hlam.ne' hmu
  rw [cosQueuePMF_apply_toReal_eq_normConst_mul_sum, cosNormConst_uniformPolicy_four hlam hlt,
    sum_cosLevelFinset_uniformPolicy_four_zero hlam.ne']; field_simp
/-- Exact stationary queue-length distribution for four-server uniform c.o.s. for all $q \ge 1$. -/
theorem cosQueuePMF_uniformPolicy_four_toReal {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu)
    {q : ℕ} (hq : 1 ≤ q) :
    (cosQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) q).toReal =
      cosCompleteFourConst (lam / mu) * (20 * (lam / mu) ^ q + 12 * (lam / (3 * mu)) ^ q -
        30 * (2 * lam / (3 * mu)) ^ q) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ : lam / mu ≠ 0 := (div_pos hlam hmu).ne'
  rw [cosQueuePMF_apply_toReal_eq_normConst_mul_sum, cosNormConst_uniformPolicy_four hlam hlt,
    sum_cosLevelFinset_uniformPolicy_four_pos hlam.ne' hmu.ne' hq]; field_simp
/-- Equivalent $q - 4$ representation of `cosQueuePMF_uniformPolicy_four_toReal` for $q \ge 4$. -/
theorem cosQueuePMF_uniformPolicy_four_toReal_ge_four {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) {q : ℕ} (hq : 4 ≤ q) :
    (cosQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) q).toReal =
      cosCompleteFourConst (lam / mu) * (lam / mu) ^ 4 * (lam / mu) ^ (q - 4) *
        (20 + (4 / 27 : ℝ) * (1 / 3 : ℝ) ^ (q - 4) - (160 / 27 : ℝ) * (2 / 3 : ℝ) ^ (q - 4)) := by
  rw [cosQueuePMF_uniformPolicy_four_toReal hlam hlt (by omega),
    show lam / (3 * mu) = (lam / mu) * (1 / 3 : ℝ) by ring,
    show 2 * lam / (3 * mu) = (lam / mu) * (2 / 3 : ℝ) by ring]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left]; generalize lam / mu = ρ
  rw [mul_pow ρ (1 / 3 : ℝ), mul_pow ρ (2 / 3 : ℝ), pow_add ρ 4 k, pow_add (1 / 3 : ℝ) 4 k,
    pow_add (2 / 3 : ℝ) 4 k]; ring
/-- Counterexample at $\lambda = 1 / 2$, $\mu = 1$, $q = 1$ witnessing that unshifted coefficients
$4 / 27$ and $160 / 27$ do not match $\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 = 1\}$. -/
theorem cos_complete_four_exponent_shift_discrepancy :
    (cosQueuePMF 4 (1 / 2) 1 (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four (by norm_num) (by norm_num))
      (hasIncidentSupport_uniformPolicy (by decide)) 1).toReal ≠
      cosCompleteFourConst (1 / 2) * (20 * (1 / 2 : ℝ) ^ 1 + (4 / 27 : ℝ) * (1 / 6 : ℝ) ^ 1 -
        (160 / 27 : ℝ) * (1 / 3 : ℝ) ^ 1) := by
  rw [cosQueuePMF_uniformPolicy_four_toReal (by norm_num) (by norm_num) le_rfl]
  simp only [cosCompleteFourConst_def]; norm_num

end UniformFour

section HomRingFour

/-- Normalization prefactor $C^{\mathrm{hom,c.o.s.}}_4(\rho) =
\frac{48(1 - \rho)(2 - \rho)(3 - 2\rho)}{-2\rho^3 + 55\rho^2 + 121\rho + 66}$ for four-server
homogeneous ring c.o.s. -/
noncomputable def cosHomRingFourConst (ρ : ℝ) : ℝ :=
  48 * (1 - ρ) * (2 - ρ) * (3 - 2 * ρ) / (-2 * ρ ^ 3 + 55 * ρ ^ 2 + 121 * ρ + 66)
/-- Definitional unfolding of `cosHomRingFourConst`. -/
theorem cosHomRingFourConst_def (ρ : ℝ) : cosHomRingFourConst ρ =
    48 * (1 - ρ) * (2 - ρ) * (3 - 2 * ρ) / (-2 * ρ ^ 3 + 55 * ρ ^ 2 + 121 * ρ + 66) := by rfl
/-- Strict positivity of `cosHomRingFourConst ρ` on $[0, 1)$. -/
theorem cosHomRingFourConst_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < cosHomRingFourConst ρ := by
  rw [cosHomRingFourConst_def]; have hpow : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    (by linarith)) (by nlinarith [sq_nonneg ρ])
private lemma homRingPolicy_sp :
    homRingPolicy 4 sp01 = 1 / 4 ∧ homRingPolicy 4 sp12 = 1 / 4 ∧ homRingPolicy 4 sp23 = 1 / 4 ∧
    homRingPolicy 4 sp30 = 1 / 4 ∧ homRingPolicy 4 sp02 = 0 ∧ homRingPolicy 4 sp13 = 0 :=
  ⟨homRingPolicy_four_01, homRingPolicy_four_12, homRingPolicy_four_23, homRingPolicy_four_30,
   homRingPolicy_four_02, homRingPolicy_four_13⟩
private lemma isFourEdgeRegular_homRingPolicy : IsFourEdgeRegular (homRingPolicy 4) (1 / 4) where
  prob := isProbDist_homRingPolicy (by decide)
  disjoint_singleton_sum v := by
    rw [Finset.sum_filter, sum_serverPair_four]
    fin_cases v <;> (simp only [pairServers_sp, homRingPolicy_sp, Fin.isValue,
      Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_singleton]; norm_num)
  edge_zero_or_eq e := by
    have hm : e ∈ ({sp01, sp12, sp23, sp30, sp02, sp13} : Finset _) :=
      univ_serverPair_four ▸ Finset.mem_univ e
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [homRingPolicy_sp]
  compl_eq {e ec} hd := by
    have hme : e ∈ ({sp01, sp12, sp23, sp30, sp02, sp13} : Finset _) :=
      univ_serverPair_four ▸ Finset.mem_univ e
    have hmec : ec ∈ ({sp01, sp12, sp23, sp30, sp02, sp13} : Finset _) :=
      univ_serverPair_four ▸ Finset.mem_univ ec
    simp only [Finset.mem_insert, Finset.mem_singleton] at hme hmec
    rcases hme with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hmec with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [pairServers_sp] at hd <;> simp only [homRingPolicy_sp] <;>
      exact absurd hd (by decide)
private lemma sum_cosLevelFinset_homRingPolicy_four_zero {lam mu : ℝ} (hlam : lam ≠ 0) :
    ∑ s ∈ cosLevelFinset 4 0, cosUnnormWeight 4 lam mu (homRingPolicy 4) s =
      (11 / 48 : ℝ) / (lam / mu) ^ 4 := by
  rw [isFourEdgeRegular_homRingPolicy.sum_level_zero (by norm_num) (by norm_num) hlam]; ring
private lemma sum_cosLevelFinset_homRingPolicy_four_pos {lam mu : ℝ}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) {q : ℕ} (hq : 1 ≤ q) :
    ∑ s ∈ cosLevelFinset 4 q, cosUnnormWeight 4 lam mu (homRingPolicy 4) s =
      (1 / (lam / mu) ^ 4) * (5 * (lam / mu) ^ q + (16 / 3 : ℝ) * (lam / (2 * mu)) ^ q -
        (81 / 8 : ℝ) * (2 * lam / (3 * mu)) ^ q) := by
  rw [isFourEdgeRegular_homRingPolicy.sum_level_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlam hmu hq, show 2 * (1 / 4 : ℝ) * (lam / mu) = lam / (2 * mu) by ring,
    show 2 * (lam / mu) / 3 = 2 * lam / (3 * mu) by ring]; ring
/-- Closed-form normalization constant $C'$ for four-server homogeneous ring c.o.s. -/
theorem cosNormConst_homRingPolicy_four {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    cosNormConst 4 lam mu (homRingPolicy 4) =
      (lam / mu) ^ 4 * cosHomRingFourConst (lam / mu) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ0 : 0 < lam / mu := div_pos hlam hmu
  have hρ1 : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  refine cosNormConst_of_three_geom (1 / (lam / mu) ^ 4) 5 (16 / 3) (81 / 8)
    (lam / mu) ((lam / mu) / 2) (2 * (lam / mu) / 3) (isProbDist_homRingPolicy (by decide))
    (isCocStable_homRingPolicy_four hlam hlt) (hasIncidentSupport_homRingPolicy (by decide))
    hρ0.le hρ1 (by linarith) (by linarith) (by linarith) (by linarith)
    (sum_cosLevelFinset_homRingPolicy_four_zero hlam.ne') (fun q hq ↦ ?_) ?_
  · rw [sum_cosLevelFinset_homRingPolicy_four_pos hlam.ne' hmu.ne' hq,
      show lam / (2 * mu) = (lam / mu) / 2 by ring,
      show 2 * lam / (3 * mu) = 2 * (lam / mu) / 3 by ring]
  · rw [cosHomRingFourConst_def]; generalize lam / mu = ρ at hρ0 hρ1 ⊢
    rw [show 1 - ρ / 2 = (2 - ρ) / 2 by ring, show 1 - 2 * ρ / 3 = (3 - 2 * ρ) / 3 by ring]
    have hpow : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    obtain ⟨h1, h2, h3, hden, hρne⟩ : (1 - ρ ≠ 0) ∧ (2 - ρ ≠ 0) ∧ (3 - ρ * 2 ≠ 0) ∧
        (-2 * ρ ^ 3 + 55 * ρ ^ 2 + 121 * ρ + 66 ≠ 0) ∧ ρ ≠ 0 :=
      ⟨by linarith, by linarith, by linarith, by nlinarith [sq_nonneg ρ], hρ0.ne'⟩
    field_simp; ring
/-- Empty-system probability $\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 = 0\} =
(11 / 48) C^{\mathrm{hom,c.o.s.}}_4(\lambda / \mu)$ for the four-server homogeneous ring. -/
theorem cosQueuePMF_homRingPolicy_four_zero_toReal {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    (cosQueuePMF 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) 0).toReal =
      (11 / 48 : ℝ) * cosHomRingFourConst (lam / mu) := by
  have hmu : mu ≠ 0 := (hlam.trans hlt).ne'
  have hρ : lam / mu ≠ 0 := div_ne_zero hlam.ne' hmu
  rw [cosQueuePMF_apply_toReal_eq_normConst_mul_sum, cosNormConst_homRingPolicy_four hlam hlt,
    sum_cosLevelFinset_homRingPolicy_four_zero hlam.ne']; field_simp
/-- Exact stationary queue-length distribution for four-server homogeneous ring c.o.s. ($q \ge 1$).
-/
theorem cosQueuePMF_homRingPolicy_four_toReal {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu)
    {q : ℕ} (hq : 1 ≤ q) :
    (cosQueuePMF 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) q).toReal =
      cosHomRingFourConst (lam / mu) * (5 * (lam / mu) ^ q + (16 / 3 : ℝ) * (lam / (2 * mu)) ^ q -
        (81 / 8 : ℝ) * (2 * lam / (3 * mu)) ^ q) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ : lam / mu ≠ 0 := (div_pos hlam hmu).ne'
  rw [cosQueuePMF_apply_toReal_eq_normConst_mul_sum, cosNormConst_homRingPolicy_four hlam hlt,
    sum_cosLevelFinset_homRingPolicy_four_pos hlam.ne' hmu.ne' hq]; field_simp
/-- Equivalent $q - 4$ representation of `cosQueuePMF_homRingPolicy_four_toReal` for $q \ge 4$. -/
theorem cosQueuePMF_homRingPolicy_four_toReal_ge_four {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) {q : ℕ} (hq : 4 ≤ q) :
    (cosQueuePMF 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) q).toReal =
      cosHomRingFourConst (lam / mu) * (lam / mu) ^ 4 * (lam / mu) ^ (q - 4) *
        (5 + (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (q - 4) - 2 * (2 / 3 : ℝ) ^ (q - 4)) := by
  rw [cosQueuePMF_homRingPolicy_four_toReal hlam hlt (by omega),
    show lam / (2 * mu) = (lam / mu) * (1 / 2 : ℝ) by ring,
    show 2 * lam / (3 * mu) = (lam / mu) * (2 / 3 : ℝ) by ring]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left]; generalize lam / mu = ρ
  rw [mul_pow ρ (1 / 2 : ℝ), mul_pow ρ (2 / 3 : ℝ), pow_add ρ 4 k, pow_add (1 / 2 : ℝ) 4 k,
    pow_add (2 / 3 : ℝ) 4 k]; ring
/-- Counterexample at $\lambda = 1 / 2$, $\mu = 1$, $q = 1$ witnessing that unshifted coefficients
$1 / 3$ and $2$ do not match $\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 = 1\}$. -/
theorem cos_ring_four_exponent_shift_discrepancy :
    (cosQueuePMF 4 (1 / 2) 1 (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four (by norm_num) (by norm_num))
      (hasIncidentSupport_homRingPolicy (by decide)) 1).toReal ≠
      cosHomRingFourConst (1 / 2) *
        (5 * (1 / 2 : ℝ) ^ 1 + (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ 1 - 2 * (1 / 3 : ℝ) ^ 1) := by
  rw [cosQueuePMF_homRingPolicy_four_toReal (by norm_num) (by norm_num) le_rfl]
  simp only [cosHomRingFourConst_def]; norm_num

end HomRingFour

end Papers.arxiv_2111_05777
