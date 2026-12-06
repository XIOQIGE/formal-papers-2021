module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.LocalExtensibility
public import Papers.arxiv_2103_04414.RectangleExtension

import Mathlib.Topology.Order

/-!
# General Topological Entropy Bounds for Graph-Coloring Subshifts on $\mathrm{BS}(1, N)$

This module formalizes the two-color entropy and the general two-sided topological entropy bounds
for `gcsSubshift N n` on $\mathrm{BS}(1, N)$ (`2 ≤ N`) from Eduardo Silva, *Subshifts and colorings
on ascending HNN-extensions of finitely generated abelian groups* (`arXiv:2103.04414v3`), under
standard Lean axioms:

1. **Two colors**: `(gcsSubshift N 2).topEntropy = 0`
   (`topologicalEntropy_gcsSubshift_two`).
2. **General bounds (`3 ≤ n`)**: one-step rectangle extension upper bound
   (`patternCard_bsRectangle_succ_le`) and top-down greedy coloring lower bound
   (`pow_sub_two_le_patternCard_bsRectangle`), yielding
   `log (n - 2) ≤ h_top(C_n) ≤ log (n - 1)` (`gcs_entropy_estimates`).

## Main declarations

* `Papers.arxiv_2103_04414.topologicalEntropy_gcsSubshift_two`
* `Papers.arxiv_2103_04414.patternCard_bsRectangle_succ_le`
* `Papers.arxiv_2103_04414.topologicalEntropy_gcsSubshift_le_log_pred`
* `Papers.arxiv_2103_04414.pow_sub_two_le_patternCard_bsRectangle`
* `Papers.arxiv_2103_04414.log_sub_two_le_topologicalEntropy_gcsSubshift`
* `Papers.arxiv_2103_04414.gcs_entropy_estimates`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Section 4.3 (`n = 2` remark): `topologicalEntropy_gcsSubshift_two`.
  - Theorem 4.10: `patternCard_bsRectangle_succ_le`,
    `topologicalEntropy_gcsSubshift_le_log_pred`, `pow_sub_two_le_patternCard_bsRectangle`,
    `log_sub_two_le_topologicalEntropy_gcsSubshift`, `gcs_entropy_estimates`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Filter Set SymbolicDynamics.FullShift
open scoped Topology

private noncomputable def bsNatCoords (N : ℕ) (g : BaumslagSolitar 1 (N : ℤ)) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, g = (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2
    then h.choose else (0, 0)

private lemma bsNatCoords_apply {N : ℕ} (hN : 1 ≤ N) (k i : ℕ) :
    bsNatCoords N ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) = (k, i) := by
  classical
  have hex : ∃ p : ℕ × ℕ, (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i =
      (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2 := ⟨(k, i), rfl⟩
  simp only [bsNatCoords, hex, ↓reduceDIte]
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
    (a₁ := ((hex.choose.1 : ℤ), hex.choose.2)) (a₂ := ((k : ℤ), i)) hex.choose_spec.symm
  simp only [Prod.mk.injEq, Nat.cast_inj] at hinj; exact Prod.ext hinj.1 hinj.2

private lemma a_pow_mul_t_pow_mem_bsRectangle_iff {N m k i : ℕ} (hN : 1 ≤ N) :
    (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i ∈ bsRectangle N m ↔ k < N ^ m ∧ i < m := by
  rw [mem_bsRectangle_iff]
  refine ⟨fun ⟨k', hk', i', hi', heq⟩ ↦ ?_, fun ⟨hk, hi⟩ ↦ ⟨k, hk, i, hi, rfl⟩⟩
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
    (a₁ := ((k : ℤ), i)) (a₂ := ((k' : ℤ), i')) heq
  simp only [Prod.mk.injEq, Nat.cast_inj] at hinj; exact ⟨hinj.1 ▸ hk', hinj.2 ▸ hi'⟩

/-- For every `2 ≤ N`, the `2`-coloring subshift `gcsSubshift N 2` has topological entropy `0`. -/
theorem topologicalEntropy_gcsSubshift_two {N : ℕ} (hN : 2 ≤ N) :
    (gcsSubshift N 2).topEntropy = 0 := by
  have : Infinite (BaumslagSolitar 1 (N : ℤ)) :=
    Infinite.of_injective (fun k : ℤ ↦ (a 1 (N : ℤ)) ^ k) (injective_a_zpow (by omega))
  rcases Nat.even_or_odd N with heven | hodd
  · rw [gcsSubshift_two_eq_bot_of_even heven]
    exact MulSubshift.topEntropy_eq_zero_of_finite_of_infinite (by simp)
  · have hcard : Nat.card (gcsSubshift N 2) = 2 := natCard_gcsSubshift_two_of_odd hodd
    have : Finite (gcsSubshift N 2) := Nat.finite_of_card_ne_zero (by omega)
    exact MulSubshift.topEntropy_eq_zero_of_finite_of_infinite (Set.toFinite _)

section GeneralBounds

private lemma card_locallyAdmissible_extend_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (F S : Finset V) (hdisj : Disjoint F S) (rank : V → ℕ) (pred : V → V)
    (hpred_adj : ∀ w ∈ S, G.Adj w (pred w))
    (hpred_mem : ∀ w ∈ S, pred w ∈ F ∨ (pred w ∈ S ∧ rank (pred w) < rank w))
    (Y : Finset (↥(F ∪ S) → Fin n))
    (hadm : ∀ y ∈ Y, ∀ u v : ↥(F ∪ S), G.Adj u.1 v.1 → y u ≠ y v) :
    Y.card ≤
      (Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩).card * (n - 1) ^ S.card := by
  suffices hmain : ∀ k : ℕ, ∀ S : Finset V, S.card = k → Disjoint F S →
      (∀ w ∈ S, G.Adj w (pred w)) →
      (∀ w ∈ S, pred w ∈ F ∨ (pred w ∈ S ∧ rank (pred w) < rank w)) →
      ∀ Y : Finset (↥(F ∪ S) → Fin n),
      (∀ y ∈ Y, ∀ u v : ↥(F ∪ S), G.Adj u.1 v.1 → y u ≠ y v) →
      Y.card ≤ (Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩).card *
        (n - 1) ^ k from hmain S.card S rfl hdisj hpred_adj hpred_mem Y hadm
  intro k; induction k with
  | zero =>
    intro S hScard _ _ _ Y _
    rcases Finset.card_eq_zero.mp hScard with rfl; rw [pow_zero, mul_one]
    exact (Finset.card_image_of_injective Y fun _ _ h ↦
      funext fun u ↦ congrFun h ⟨u.1, by simpa using u.2⟩).symm.le
  | succ k ih =>
    intro S hScard hFS hpa hpm Y hYadm
    obtain ⟨w, hwS, hmax⟩ := S.exists_max_image rank (Finset.card_pos.mp (by omega))
    let S' : Finset V := S.erase w
    have hsub : F ∪ S' ⊆ F ∪ S := Finset.union_subset_union_right (Finset.erase_subset w S)
    let resStep : (↥(F ∪ S) → Fin n) → (↥(F ∪ S') → Fin n) := fun y u ↦ y ⟨u.1, hsub u.2⟩
    let Y' : Finset (↥(F ∪ S') → Fin n) := Y.image resStep
    have hpm' : ∀ u ∈ S', pred u ∈ F ∨ (pred u ∈ S' ∧ rank (pred u) < rank u) := fun u huS' ↦
      (hpm u (Finset.erase_subset w S huS')).imp id fun ⟨hS, hlt⟩ ↦
        ⟨Finset.mem_erase.mpr ⟨fun hpw ↦ by
          have := hmax u (Finset.erase_subset w S huS'); rw [hpw] at hlt; omega, hS⟩, hlt⟩
    have hpw_mem : pred w ∈ F ∪ S' := (hpm w hwS).elim (Finset.mem_union_left S') fun ⟨hS, hlt⟩ ↦
      Finset.mem_union_right F (Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hlt; omega, hS⟩)
    have hw_mem : w ∈ F ∪ S := Finset.mem_union_right F hwS
    let T : Finset (Σ _ : ↥(F ∪ S') → Fin n, Fin n) :=
      Y'.sigma fun y' ↦ Finset.univ.erase (y' ⟨pred w, hpw_mem⟩)
    let f : (↥(F ∪ S) → Fin n) → Σ _ : ↥(F ∪ S') → Fin n, Fin n :=
      fun y ↦ ⟨resStep y, y ⟨w, hw_mem⟩⟩
    have hf_inj : Function.Injective f := fun _ _ hf ↦ funext fun u ↦ by
      rcases Sigma.mk.inj_iff.mp hf with ⟨hres, heq_w⟩
      by_cases huw : u.1 = w
      · rw [show u = ⟨w, hw_mem⟩ from Subtype.ext huw]; exact eq_of_heq heq_w
      · exact congrFun hres ⟨u.1, (Finset.mem_union.mp u.2).elim (Finset.mem_union_left S')
          fun huS ↦ Finset.mem_union_right F (Finset.mem_erase.mpr ⟨huw, huS⟩)⟩
    have hf_sub : Y.image f ⊆ T := fun _ hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem resStep hy,
        Finset.mem_erase.mpr ⟨hYadm y hy ⟨w, hw_mem⟩ ⟨pred w, hsub hpw_mem⟩ (hpa w hwS),
          Finset.mem_univ _⟩⟩
    have hT_card : T.card = Y'.card * (n - 1) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul]
    have himg_eq : (Y'.image fun y' (u : F) ↦ y' ⟨u.1, Finset.mem_union_left S' u.2⟩) =
        (Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩) := by
      dsimp only [Y', resStep]; rw [Finset.image_image]; rfl
    have hih := ih S' (by rw [Finset.card_erase_of_mem hwS, hScard]; omega)
      (hFS.mono_right (Finset.erase_subset w S))
      (fun u hu ↦ hpa u (Finset.erase_subset w S hu)) hpm' Y' fun _ hy' u v huv ↦ by
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        exact hYadm y hy ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ huv
    rw [himg_eq] at hih
    calc Y.card ≤ Y'.card * (n - 1) :=
          ((Finset.card_image_of_injective Y hf_inj).symm.trans_le
            (Finset.card_le_card hf_sub)).trans_eq hT_card
      _ ≤ ((Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩).card * (n - 1) ^ k) *
            (n - 1) := Nat.mul_le_mul_right (n - 1) hih
      _ = (Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩).card *
            (n - 1) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

/-- One-step rectangle pattern-count upper bound: for `2 ≤ N` and `1 ≤ m`, each admissible block
of `gcsSubshift N n` on `bsRectangle N m` extends in at most
`(n - 1) ^ ((bsRectangle N (m + 1) : Set _) \ (bsRectangle N m : Set _)).ncard` ways to
`bsRectangle N (m + 1)`. -/
theorem patternCard_bsRectangle_succ_le {N n m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    Nat.card (admissibleBlocks
        (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N (m + 1))) ≤
      Nat.card (admissibleBlocks
          (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N m)) *
        (n - 1) ^ ((bsRectangle N (m + 1) : Set (BaumslagSolitar 1 (N : ℤ))) \
          (bsRectangle N m : Set (BaumslagSolitar 1 (N : ℤ)))).ncard := by
  classical
  rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  have hN1 : 1 ≤ N := by omega
  let F := bsRectangle N m
  let S := bsRectangle N (m + 1) \ bsRectangle N m
  have hunion : F ∪ S = bsRectangle N (m + 1) :=
    Finset.union_sdiff_of_subset (bsRectangle_mono hN1 (Nat.le_succ m))
  let rank (w : BaumslagSolitar 1 (N : ℤ)) : ℕ :=
    (bsNatCoords N w).2 * N ^ (m + 1) + (bsNatCoords N w).1
  let pred (w : BaumslagSolitar 1 (N : ℤ)) : BaumslagSolitar 1 (N : ℤ) :=
    if (bsNatCoords N w).2 = m then w * (t 1 (N : ℤ))⁻¹ else w * (a 1 (N : ℤ))⁻¹
  have hpred_adj : ∀ w ∈ S, (bsCayley N).Adj w (pred w) := fun w _ ↦ by
    rw [bsCayley_adj_iff_signed hN1]; dsimp only [pred]; split_ifs <;> tauto
  have hpred_mem : ∀ w ∈ S, pred w ∈ F ∨ (pred w ∈ S ∧ rank (pred w) < rank w) := fun w hwS ↦ by
    rcases Finset.mem_sdiff.mp hwS with ⟨hwR1, hwF⟩
    rcases (mem_bsRectangle_iff N (m + 1)).mp hwR1 with ⟨k, hk1, i, hi1, rfl⟩
    suffices hstep : pred ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) ∈ bsRectangle N (m + 1) ∧
        rank (pred ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i)) <
          rank ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) by
      by_cases hF : pred ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) ∈ F
      · exact Or.inl hF
      · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hstep.1, hF⟩, hstep.2⟩
    by_cases him : i = m
    · subst him
      have hpw_eq : pred ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) =
          (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ (i - 1) := by
        dsimp only [pred]; rw [bsNatCoords_apply hN1 k i, ite_eq_left rfl]
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        rw [mul_assoc, mul_inv_cancel_right]
      refine ⟨by rw [hpw_eq, a_pow_mul_t_pow_mem_bsRectangle_iff hN1]; exact ⟨hk1, by omega⟩, ?_⟩
      dsimp only [rank]; rw [hpw_eq, bsNatCoords_apply hN1 k (i - 1), bsNatCoords_apply hN1 k i]
      have := Nat.mul_lt_mul_of_pos_right (show i - 1 < i by omega)
        (Nat.pos_of_ne_zero (pow_ne_zero (i + 1) (show N ≠ 0 by omega)))
      dsimp only; omega
    · have him_lt : i < m := by omega
      have hk_ge : N ^ m ≤ k := by
        by_contra hlt; exact hwF ((a_pow_mul_t_pow_mem_bsRectangle_iff hN1).mpr ⟨by omega, him_lt⟩)
      have hpow_le : N ^ i ≤ k := (Nat.pow_le_pow_right hN1 him_lt.le).trans hk_ge
      have hpow_pos : 0 < N ^ i := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have hpw_eq : pred ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) =
          (a 1 (N : ℤ)) ^ ((k - N ^ i : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ i := by
        dsimp only [pred]; rw [bsNatCoords_apply hN1 k i, ite_eq_right him,
          bs_a_zpow_mul_t_pow_mul_a_inv, Nat.cast_sub hpow_le, Nat.cast_pow]
      refine ⟨by rw [hpw_eq, a_pow_mul_t_pow_mem_bsRectangle_iff hN1]; exact ⟨by omega, hi1⟩, ?_⟩
      dsimp only [rank]
      rw [hpw_eq, bsNatCoords_apply hN1 (k - N ^ i) i, bsNatCoords_apply hN1 k i]; dsimp only; omega
  have hYfin : (admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
    (F ∪ S)).Finite := Set.toFinite _
  let Y := hYfin.toFinset
  have hle := card_locallyAdmissible_extend_le (bsCayley N) F S disjoint_sdiff_self_right
    rank pred hpred_adj hpred_mem Y fun y hy ↦ (isLocallyAdmissibleGCS_iff N n).mp
      (isLocallyAdmissibleGCS_of_mem_admissibleBlocks hN1 (hYfin.mem_toFinset.mp hy))
  have hZfin : (admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
    F).Finite := Set.toFinite _
  have himg_le : (Y.image fun y (u : F) ↦ y ⟨u.1, Finset.mem_union_left S u.2⟩).card ≤
      Nat.card (admissibleBlocks
        (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) F) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hZfin]
    refine Finset.card_le_card fun _ hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases mem_admissibleBlocks_iff.mp (hYfin.mem_toFinset.mp hy) with ⟨x, hx, rfl⟩
    exact hZfin.mem_toFinset.mpr (mem_admissibleBlocks_iff.mpr ⟨x, hx, rfl⟩)
  conv_lhs => rw [← hunion]
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hYfin]
  exact hle.trans (Nat.mul_le_mul_right ((n - 1) ^ S.card) himg_le)

/-- For `2 ≤ N` and `3 ≤ n`, the topological entropy of `gcsSubshift N n` is at most
`Real.log (n - 1)`. -/
theorem topologicalEntropy_gcsSubshift_le_log_pred {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    (gcsSubshift N n).topEntropy ≤ Real.log ((n : ℝ) - 1) := by
  classical
  let X := gcsSubshift N n
  have hX := nonempty_gcsSubshift_of_three_le hN hn
  have hN1 : 1 ≤ N := by omega
  let aSeq (m : ℕ) : ℝ :=
    Real.log (Nat.card (admissibleBlocks (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
      (bsRectangle N (m + 1))) : ℝ) / ((bsRectangle N (m + 1)).card : ℝ)
  have ha : Tendsto aSeq atTop (𝓝 X.topEntropy) :=
    X.tendsto_topEntropy_of_isRightFoelnerSeq (bsRectangle_isRightFoelnerSeq hN)
  let r (m : ℕ) : ℝ := (1 / (N : ℝ)) * (1 - (1 : ℝ) / ((m + 2 : ℕ) : ℝ))
  have hr : Tendsto r atTop (𝓝 (1 / (N : ℝ))) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [r] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / (N : ℝ))
  have hrhs : Tendsto (fun m ↦ r m * aSeq m + (1 - r m) * Real.log ((n : ℝ) - 1)) atTop
      (𝓝 ((1 / (N : ℝ)) * X.topEntropy +
        (1 - 1 / (N : ℝ)) * Real.log ((n : ℝ) - 1))) :=
    (hr.mul ha).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).mul_const _)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : ∀ m : ℕ, aSeq (m + 1) ≤ r m * aSeq m + (1 - r m) * Real.log ((n : ℝ) - 1) :=
    fun m ↦ by
      let m' := m + 1
      have _ : Nonempty (admissibleBlocks (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
          (bsRectangle N (m' + 1))) := (admissibleBlocks_nonempty_iff.mpr hX).to_subtype
      have _ : Nonempty (admissibleBlocks (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n))
          (bsRectangle N m')) := (admissibleBlocks_nonempty_iff.mpr hX).to_subtype
      have hpos1 : (0 : ℝ) < (Nat.card (admissibleBlocks
          (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N (m' + 1))) : ℝ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hpos0 : (0 : ℝ) < (Nat.card (admissibleBlocks
          (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N m')) : ℝ) :=
        Nat.cast_pos.mpr Nat.card_pos
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hcast : (Nat.card (admissibleBlocks
          (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N (m' + 1))) : ℝ) ≤
          (Nat.card (admissibleBlocks
              (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N m')) : ℝ) *
            ((n - 1 : ℕ) : ℝ) ^ (bsRectangle N (m' + 1) \ bsRectangle N m').card := by
        have hstep_nat := patternCard_bsRectangle_succ_le (n := n) hN (Nat.succ_pos m)
        rw [← Finset.coe_sdiff, Set.ncard_coe_finset] at hstep_nat
        exact_mod_cast hstep_nat
      have hlog := Real.log_le_log hpos1 hcast
      rw [Real.log_mul hpos0.ne' (pow_pos hn1_pos _).ne', Real.log_pow,
        Nat.cast_sub (by omega), Nat.cast_one,
        Finset.card_sdiff_of_subset (bsRectangle_mono hN1 (Nat.le_succ m'))] at hlog
      have hsub_le : (bsRectangle N m').card ≤ (bsRectangle N (m' + 1)).card :=
        Finset.card_le_card (bsRectangle_mono hN1 (Nat.le_succ m'))
      rw [Nat.cast_sub hsub_le] at hlog
      have hcard1 : ((bsRectangle N (m' + 1)).card : ℝ) = ((m' + 1 : ℕ) : ℝ) * (N : ℝ) ^ (m' + 1) :=
        by rw [card_bsRectangle hN1 (m' + 1), Nat.cast_mul, Nat.cast_pow]
      have hcard0 : ((bsRectangle N m').card : ℝ) = (m' : ℝ) * (N : ℝ) ^ m' := by
        rw [card_bsRectangle hN1 m', Nat.cast_mul, Nat.cast_pow]
      have hm'R_pos : (0 : ℝ) < (m' : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) < (N : ℝ) ^ m' := by positivity
      have hden_pos : (0 : ℝ) < ((bsRectangle N (m' + 1)).card : ℝ) := by rw [hcard1]; positivity
      refine (div_le_div_of_nonneg_right hlog hden_pos.le).trans_eq ?_
      dsimp only [r, aSeq]; rw [show (m + 2 : ℕ) = m' + 1 from rfl, hcard1, hcard0, pow_succ]
      push_cast; field_simp [hNR_pos.ne', hm'R_pos.ne', hpow_pos.ne']; ring
  have hlim_le := le_of_tendsto_of_tendsto (ha.comp (tendsto_add_atTop_nat 1)) hrhs
    (Filter.Eventually.of_forall hstep)
  have hmul := mul_le_mul_of_nonneg_left hlim_le hNR_pos.le
  have hsimp : (N : ℝ) * ((1 / (N : ℝ)) * X.topEntropy +
      (1 - 1 / (N : ℝ)) * Real.log ((n : ℝ) - 1)) =
      X.topEntropy + ((N : ℝ) - 1) * Real.log ((n : ℝ) - 1) := by
    field_simp [hNR_pos.ne']
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [hsimp] at hmul; nlinarith

private lemma pow_sub_le_card_locallyAdmissible {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ u v, Decidable (G.Adj u v)] {d n : ℕ} (S : Finset V) (rank : V → ℕ) (cand : V → Finset V)
    (hcand_card : ∀ w ∈ S, (cand w).card ≤ d)
    (hcand_mem : ∀ w ∈ S, ∀ v ∈ S, v ≠ w → rank v ≤ rank w → G.Adj w v → v ∈ cand w) :
    (n - d) ^ S.card ≤ ((Finset.univ : Finset (S → Fin n)).filter
      fun q ↦ ∀ u v : S, G.Adj u.1 v.1 → q u ≠ q v).card := by
  suffices hmain : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      (∀ w ∈ S, (cand w).card ≤ d) →
      (∀ w ∈ S, ∀ v ∈ S, v ≠ w → rank v ≤ rank w → G.Adj w v → v ∈ cand w) →
      (n - d) ^ k ≤ ((Finset.univ : Finset (S → Fin n)).filter
        fun q ↦ ∀ u v : S, G.Adj u.1 v.1 → q u ≠ q v).card from
    hmain S.card S rfl hcand_card hcand_mem
  intro k; induction k with
  | zero =>
    intro S hScard _ _
    rcases Finset.card_eq_zero.mp hScard with rfl; rw [pow_zero]
    exact Finset.card_pos.mpr ⟨fun u ↦ (Finset.notMem_empty u.1 u.2).elim,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ (Finset.notMem_empty u.1 u.2).elim⟩⟩
  | succ k ih =>
    intro S hScard hcc hcm
    obtain ⟨w, hwS, hmax⟩ := S.exists_max_image rank (Finset.card_pos.mp (by omega))
    let S' : Finset V := S.erase w
    have hsub : S' ⊆ S := Finset.erase_subset w S
    let Y := (Finset.univ : Finset (S → Fin n)).filter fun q ↦ ∀ u v : S, G.Adj u.1 v.1 → q u ≠ q v
    let Y' := (Finset.univ : Finset (S' → Fin n)).filter
      fun q' ↦ ∀ u v : S', G.Adj u.1 v.1 → q' u ≠ q' v
    have hih : (n - d) ^ k ≤ Y'.card := ih S' (by rw [Finset.card_erase_of_mem hwS, hScard]; omega)
      (fun u hu ↦ hcc u (hsub hu)) (fun u hu v hv ↦ hcm u (hsub hu) v (hsub hv))
    let used (q' : S' → Fin n) : Finset (Fin n) :=
      (S'.attach.filter fun v ↦ v.1 ∈ cand w).image q'
    have havail_ge : ∀ q' ∈ Y', n - d ≤ (Finset.univ \ used q').card := fun q' _ ↦ by
      have hused_le : (used q').card ≤ d := Finset.card_image_le.trans <|
        (Finset.card_le_card_of_injOn Subtype.val (fun v hv ↦ (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)).trans (hcc w hwS)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let T : Finset (Σ _ : S' → Fin n, Fin n) := Y'.sigma fun q' ↦ Finset.univ \ used q'
    let extFn (p : Σ _ : S' → Fin n, Fin n) : S → Fin n :=
      fun u ↦ if huw : u.1 = w then p.2 else p.1 ⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩
    have hext_inj : Function.Injective extFn := fun ⟨q₁, c₁⟩ ⟨q₂, c₂⟩ h ↦ by
      have hc : c₁ = c₂ := by simpa [extFn] using congrFun h ⟨w, hwS⟩
      have hq : q₁ = q₂ := funext fun u ↦ by
        simpa [extFn, (Finset.mem_erase.mp u.2).1] using congrFun h ⟨u.1, hsub u.2⟩
      subst hc hq; rfl
    have hext_mem : T.image extFn ⊆ Y := fun _ hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨⟨q', c⟩, hpT, rfl⟩
      rcases Finset.mem_sigma.mp hpT with ⟨hq'Y', hc_sdiff⟩
      have hq'adm := (Finset.mem_filter.mp hq'Y').2
      have hc_not : c ∉ used q' := (Finset.mem_sdiff.mp hc_sdiff).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv ↦ ?_⟩
      dsimp only [extFn]
      by_cases huw : u.1 = w <;> by_cases hvw : v.1 = w
      · exact (G.irrefl (huw ▸ hvw ▸ huv)).elim
      · simp only [huw, hvw, ↓reduceDIte]
        exact fun heq ↦ hc_not (Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hvw, v.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            hcm w hwS v.1 v.2 hvw (hmax v.1 v.2) (huw ▸ huv)⟩, heq.symm⟩)
      · simp only [huw, hvw, ↓reduceDIte]
        exact fun heq ↦ hc_not (Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            hcm w hwS u.1 u.2 huw (hmax u.1 u.2) (hvw ▸ huv.symm)⟩, heq⟩)
      · simp only [huw, hvw, ↓reduceDIte]
        exact hq'adm ⟨u.1, Finset.mem_erase.mpr ⟨huw, u.2⟩⟩
          ⟨v.1, Finset.mem_erase.mpr ⟨hvw, v.2⟩⟩ huv
    calc (n - d) ^ (k + 1) = (n - d) ^ k * (n - d) := pow_succ _ _
      _ ≤ Y'.card * (n - d) := Nat.mul_le_mul_right _ hih
      _ = ∑ _q' ∈ Y', (n - d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q' ∈ Y', (Finset.univ \ used q').card := Finset.sum_le_sum havail_ge
      _ = (T.image extFn).card := by
            rw [← Finset.card_sigma, Finset.card_image_of_injective T hext_inj]
      _ ≤ Y.card := Finset.card_le_card hext_mem

/-- Top-down rectangle pattern-count lower bound: for `2 ≤ N` and `3 ≤ n`, at least
`(n - 2) ^ (bsRectangle N m).card` globally admissible blocks of `gcsSubshift N n` exist on
`bsRectangle N m`. -/
theorem pow_sub_two_le_patternCard_bsRectangle {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) (m : ℕ) :
    (n - 2) ^ (bsRectangle N m).card ≤
      Nat.card (admissibleBlocks
        (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) (bsRectangle N m)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let R := bsRectangle N m
  let rank (w : BaumslagSolitar 1 (N : ℤ)) : ℕ :=
    (m - 1 - (bsNatCoords N w).2) * N ^ m + (bsNatCoords N w).1
  let cand (w : BaumslagSolitar 1 (N : ℤ)) : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {w * t 1 (N : ℤ), w * (a 1 (N : ℤ))⁻¹}
  have hcand_mem : ∀ w ∈ R, ∀ v ∈ R, v ≠ w → rank v ≤ rank w → (bsCayley N).Adj w v →
      v ∈ cand w := fun w hwR v hvR _ hle hadj ↦ by
    rcases (mem_bsRectangle_iff N m).mp hwR with ⟨kw, _, iw, _, rfl⟩
    set w₀ := (a 1 (N : ℤ)) ^ (kw : ℤ) * (t 1 (N : ℤ)) ^ iw
    rcases (bsCayley_adj_iff_signed hN1 w₀ v).mp hadj with rfl | rfl | rfl | rfl
    · exfalso
      have hva_eq : w₀ * a 1 (N : ℤ) =
          (a 1 (N : ℤ)) ^ ((kw + N ^ iw : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ iw := by
        rw [bs_a_zpow_mul_t_pow_mul_a, Nat.cast_add, Nat.cast_pow]
      have hpow_pos : 0 < N ^ iw := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      simp only [rank, hva_eq, w₀, bsNatCoords_apply hN1 (kw + N ^ iw) iw,
        bsNatCoords_apply hN1 kw iw] at hle; omega
    · simp [cand]
    · simp [cand]
    · exfalso
      by_cases hiw0 : iw = 0
      · rcases (mem_bsRectangle_iff N m).mp hvR with ⟨kv, _, iv, _, hv_eq⟩
        have hlev := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) x)) hv_eq
        simp only [w₀, hiw0, pow_zero, mul_one, map_mul, map_inv, map_pow, map_zpow,
          exponentHom_a, exponentHom_t, one_zpow, one_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd,
          nsmul_eq_mul] at hlev; omega
      · have hvt_eq : w₀ * (t 1 (N : ℤ))⁻¹ =
            (a 1 (N : ℤ)) ^ (kw : ℤ) * (t 1 (N : ℤ)) ^ (iw - 1) := by
          dsimp only [w₀]; conv_lhs => rw [show iw = (iw - 1) + 1 by omega, pow_succ]
          rw [mul_assoc, mul_inv_cancel_right]
        simp only [rank, hvt_eq, w₀, bsNatCoords_apply hN1 kw (iw - 1),
          bsNatCoords_apply hN1 kw iw] at hle
        have := Nat.mul_le_mul_right (N ^ m) (show m - 1 - iw + 1 ≤ m - 1 - (iw - 1) by omega)
        have : (m - 1 - iw + 1) * N ^ m = (m - 1 - iw) * N ^ m + N ^ m := by ring
        omega
  have hloc := pow_sub_le_card_locallyAdmissible (bsCayley N) (d := 2) (n := n) R rank cand
    (fun _ _ ↦ Finset.card_insert_le _ _) hcand_mem
  let Y := (Finset.univ : Finset (R → Fin n)).filter
    fun q ↦ ∀ u v : R, (bsCayley N).Adj u.1 v.1 → q u ≠ q v
  let emb : Y → admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) R :=
    fun q ↦ ⟨q.1, globallyAdmissible_bsRectangle_of_three_le hN hn m
      ((isLocallyAdmissibleGCS_iff N n).mpr (Finset.mem_filter.mp q.2).2)⟩
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
    have hval : (emb q₁).1 = (emb q₂).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  rw [show Y.card = Nat.card Y by rw [Nat.card_eq_fintype_card, Fintype.card_coe]] at hloc
  exact hloc.trans (Nat.card_le_card_of_injective emb hemb_inj)

/-- For `2 ≤ N` and `3 ≤ n`, the topological entropy of `gcsSubshift N n` is at least
`Real.log (n - 2)`. -/
theorem log_sub_two_le_topologicalEntropy_gcsSubshift {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    Real.log ((n : ℝ) - 2) ≤ (gcsSubshift N n).topEntropy := by
  by_cases hn3 : n = 3
  · subst hn3; norm_num; exact (gcsSubshift N 3).topEntropy_nonneg
  · refine ge_of_tendsto
      ((gcsSubshift N n).tendsto_topEntropy_of_isRightFoelnerSeq (bsRectangle_isRightFoelnerSeq hN))
      (Filter.Eventually.of_forall fun m ↦ ?_)
    let R := bsRectangle N (m + 1)
    have hR_pos : (0 : ℝ) < (R.card : ℝ) :=
      Nat.cast_pos.mpr (bsRectangle_nonempty (by omega) (Nat.succ_pos m)).card_pos
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hcast : (((n - 2 : ℕ) : ℝ) ^ R.card) ≤
        (Nat.card (admissibleBlocks
          (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) R) : ℝ) := by
      exact_mod_cast pow_sub_two_le_patternCard_bsRectangle hN hn (m + 1)
    have hlog := Real.log_le_log (pow_pos hn2_pos R.card) hcast
    rw [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_ofNat] at hlog
    exact (le_div_iff₀' hR_pos).mpr hlog

/-- Two-sided topological entropy estimate for `gcsSubshift N n` when `2 ≤ N` and `3 ≤ n`:
$$\log(n - 2) \le h_{\mathrm{top}}(\mathcal{C}_n) \le \log(n - 1).$$ -/
theorem gcs_entropy_estimates {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    Real.log ((n : ℝ) - 2) ≤ (gcsSubshift N n).topEntropy ∧
      (gcsSubshift N n).topEntropy ≤ Real.log ((n : ℝ) - 1) :=
  ⟨log_sub_two_le_topologicalEntropy_gcsSubshift hN hn,
    topologicalEntropy_gcsSubshift_le_log_pred hN hn⟩

end GeneralBounds

end Papers.arxiv_2103_04414
