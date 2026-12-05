module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerMultiRound
public import Papers.arxiv_2108_06253.ContainerProgress
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.ContainerSupport

/-!
# Multipartite Container Lemma

This module formalizes Theorem 2.1 of Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`),
proving both the general `r₀`-bounded multipartite container theorem (`thm_container`) and its
unit-last specialization (`thm_container_unit_last`), under standard Lean axioms. No
part-incidence restriction (`hhit`) is required in `thm_container`: edges meeting all non-last
parts are handled with the sharpened threshold schedule `containerAlphaSharp` (`ContainerSupport`),
and otherwise a dominant strict support pattern is compressed onto fewer parts via `OrderIso`.
See `ContainerCounterexample.lean` for the sharpness counterexample when `r₀ ≥ 2`.

## Main declarations

* `Papers.«arxiv-2108.06253».thm_container`:
  multipartite container theorem (Theorem 2.1).
* `Papers.«arxiv-2108.06253».thm_container_unit_last`:
  specialization for `r₀ ≤ 1` giving `#(S i) ≤ b` for all parts `i`.

## Source correspondence

* `main.tex:191-203` — Theorem 2.1 (`\label{thm:container}`): `thm_container`,
  `thm_container_unit_last`.
* `main.tex:1203-1273` — Subsection 5.4 (`\label{sec:constr-container}`): proof of Theorem 2.1.

## Formalization notes

In `arXiv:2108.06253` (`main.tex:197`, `\label{thm:container}`), the signature family is stated
as `\mathcal{S} \subset \prod_{i=1}^r \binom{V_i}{\le b}`, whereas step `(C3)` (`main.tex:1224`)
updates `S_{i'} \leftarrow S_{i'} \cup \{u_j : j \in S\}` across up to `r₀` rounds with
`i' = r`, yielding `#(S_i) ≤ b` for `i < r` and `#(S_r) ≤ r₀ * b` (equal to `b` when `r₀ ≤ 1`,
as used in Theorem 2.2). See `not_thm_container_last_sig_le_b` in `ContainerCounterexample.lean`
for a 1-partite 3-uniform hypergraph counterexample on `Fin N` with `r₀ = 3, b = 1,
m = q = N, R = 16`. Although `lemma_alg_analysis_progress` requires non-empty incidence in part
`i' < r - 1` (`not_lemma_alg_analysis_progress_without_part_nonempty`), `thm_container` holds
without any part-incidence restriction. Note also that `thm_container` relaxes `(deg cond)`
(`main.tex:195-197`) to `y ≠ 0`, and does not require `q ≤ m`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Theorem 2.1 (`\label{thm:container}`) and unit-last specialization -/

/-- Multipartite container theorem (`arXiv:2108.06253`, Theorem 2.1, `\label{thm:container}`,
`main.tex:191-203`), with exact signature bound `#(S r) ≤ r₀ * b` in the last part (`r₀ * b = b`
when `r₀ ≤ 1`), without any part-incidence restriction. -/
theorem thm_container {V E : Type*} [DecidableEq V] {r r₀ : ℕ} {R : ℝ} (hR : 0 < R)
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (m b q : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hparts_b : ∀ i : Fin r, i.val + 1 < r → b ≤ #(parts i))
    (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbdd : IsPartiteBounded H parts (topProfile r r₀))
    (hdeg : ∀ y : Fin r → ℕ, (∀ i : Fin r, y i ≤ topProfile r r₀ i) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
          (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1)) :
    ∃ (𝒮 : Finset (Fin r → Finset V)) (f : (Fin r → Finset V) → (Fin r → Finset V))
      (g : Finset V → (Fin r → Finset V)),
      let δ : ℝ := (2 : ℝ)⁻¹ ^ ((r₀ + r - 1) * (2 * r₀ + r)) * R⁻¹
      (∀ S ∈ 𝒮, (∀ i : Fin r, S i ⊆ parts i) ∧
        (∀ i : Fin r, i.val + 1 < r → #(S i) ≤ b) ∧
        (∀ i : Fin r, i.val + 1 = r → #(S i) ≤ r₀ * b)) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, g I ∈ 𝒮) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        f (g I) i ⊆ parts i ∧ I ∩ parts i ⊆ f (g I) i) ∧
      (∀ S ∈ 𝒮,
        (∃ i : Fin r, i.val + 1 < r ∧ (#(f S i) : ℝ) ≤ (1 - δ) * (#(parts i) : ℝ)) ∨
        (∃ hr : 0 < r,
          (#(f S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
            (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ))) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        g I i ⊆ I ∩ parts i ∧
        ((g I i).Nonempty →
          (∃ j : Fin r, i ≤ j ∧ j.val + 1 < r ∧
            (#(f (g I) j) : ℝ) ≤ (1 - δ) * (#(parts j) : ℝ)) ∨
          (∃ hr : 0 < r,
            (#(f (g I) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
              (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ)))) := by
  classical
  dsimp only
  by_cases hI_emp : indepSetsLastBounded H parts m = ∅
  · refine ⟨∅, fun _ ↦ parts, fun _ _ ↦ ∅, ?_⟩
    simp [hI_emp]
  have hI_ne : (indepSetsLastBounded H parts m).Nonempty := nonempty_iff_ne_empty.mpr hI_emp
  have hr : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    obtain ⟨I, hI⟩ := hI_ne
    obtain ⟨e, he⟩ := hHne
    obtain ⟨hI_indep, _⟩ := mem_indepSetsLastBounded_iff.mp hI
    refine (isIndepSet_iff.mp hI_indep).2 e he fun w hw ↦ ?_
    have hwV : w ∈ univ.biUnion parts := hbdd.isPartite.biUnion_eq.symm ▸ H.inc_subset_verts he hw
    obtain ⟨k, _, _⟩ := mem_biUnion.mp hwV
    exact Fin.elim0 k
  by_cases hhit : ∀ e ∈ H.edges, ∀ i : Fin r, i.val + 1 < r → (H.inc e ∩ parts i).Nonempty
  · exact thm_container_of_hhit_schedule (containerAlpha r r₀) (containerAlpha_zero r r₀)
      (containerAlpha_pos r r₀) hR H parts m b q hb hq hparts_b hbm hHne hbdd hhit hdeg
      (fun s _ hx _ _ ↦ containerAlpha_step_le r₀ s hx)
      (fun _ _ _ hsum _ hi' ↦ containerAlpha_lt_last_le hsum hR hi')
      (fun _ _ hx hsum _ hi' ↦ containerAlpha_last_le hx hsum hR hi')
  have hr2 : 2 ≤ r := by
    by_contra hlt
    exact hhit fun _ _ i hi ↦ False.elim (by omega)
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_eq : last.val + 1 = r := Nat.sub_add_cancel hr
  let ltLast : Finset (Fin r) := univ.filter fun i : Fin r ↦ i.val + 1 < r
  let edgeSupport : E → Finset (Fin r) := fun e ↦
    ltLast.filter fun i ↦ (H.inc e ∩ parts i).Nonempty
  let E_full : Finset E := H.edges.filter fun e ↦ edgeSupport e = ltLast
  let E_strict : Finset E := H.edges.filter fun e ↦ edgeSupport e ≠ ltLast
  have hltLast_eq : ltLast = univ.erase last := by
    ext j
    simp only [ltLast, mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun hj h ↦ by subst h; omega, fun hj ↦ by
      have := j.isLt; have hne_v : j.val ≠ last.val := fun h ↦ hj (Fin.ext h); omega⟩
  have hcard_ltLast : #ltLast = r - 1 := by
    rw [hltLast_eq, card_erase_of_mem (mem_univ last), card_fin]
  have hlast_notMem_ltLast : last ∉ ltLast := by
    rw [hltLast_eq]; exact notMem_erase last univ
  by_cases hfull : #H.edges ≤ 2 * #E_full
  · have hE_full_ne : E_full.Nonempty := by
      rw [← Finset.card_pos]; have := hHne.card_pos; omega
    let H_full : MultiHypergraph V E :=
      { verts := H.verts
        edges := E_full
        inc := fun e ↦ if e ∈ E_full then H.inc e else ∅
        inc_subset_verts := fun e he ↦ by
          simp only [he, ↓reduceIte]; exact H.inc_subset_verts (mem_filter.mp he).1
        inc_eq_empty_of_notMem := fun e he ↦ by simp only [he, ↓reduceIte] }
    have hbdd_full : IsPartiteBounded H_full parts (topProfile r r₀) := by
      rw [isPartiteBounded_iff, isPartite_def]
      refine ⟨⟨fun _ _ h ↦ hbdd.isPartite.disjoint h, hbdd.isPartite.biUnion_eq⟩, fun e he i ↦ ?_⟩
      have heF : e ∈ E_full := he
      have hinc : H_full.inc e = H.inc e := by dsimp [H_full]; simp only [heF, ↓reduceIte]
      rw [hinc]
      exact hbdd.card_inter_le (mem_filter.mp heF).1 i
    have hhit_full : ∀ e ∈ H_full.edges, ∀ i : Fin r, i.val + 1 < r →
        (H_full.inc e ∩ parts i).Nonempty := by
      intro e he i hi
      have heF : e ∈ E_full := he
      have hsup : edgeSupport e = ltLast := (mem_filter.mp heF).2
      have hi_lt : i ∈ ltLast := mem_filter.mpr ⟨mem_univ i, hi⟩
      rw [← hsup] at hi_lt
      have hinc : H_full.inc e = H.inc e := by dsimp [H_full]; simp only [heF, ↓reduceIte]
      simpa only [hinc] using (mem_filter.mp hi_lt).2
    have hdeg_full : ∀ y : Fin r → ℕ, (∀ i : Fin r, y i ≤ topProfile r r₀ i) → y ≠ 0 →
        (maxCodegree H_full parts y : ℝ) ≤
          (2 * R) * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
            (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) * (#H_full.edges : ℝ) *
            (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
              then (m : ℝ) / q else 1) := by
      intro y hy_top hy_ne
      have hcodeg_le : maxCodegree H_full parts y ≤ maxCodegree H parts y := by
        rw [maxCodegree_le_iff]
        intro L hL hLy
        refine le_trans ?_ (codegree_le_maxCodegree hL hLy)
        rw [codegree_def, codegree_def]
        refine card_le_card fun e he ↦ ?_
        rw [mem_filter] at he ⊢
        have heF : e ∈ E_full := he.1
        have hinc : H_full.inc e = H.inc e := by dsimp [H_full]; simp only [heF, ↓reduceIte]
        exact ⟨(mem_filter.mp heF).1, hinc ▸ he.2⟩
      have hdeg_y := hdeg y hy_top hy_ne
      have hE_real : (#H.edges : ℝ) ≤ 2 * (#H_full.edges : ℝ) := by exact_mod_cast hfull
      have hfac_nn : 0 ≤ R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
          (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg hR.le (inv_nonneg.mpr
          (prod_nonneg fun j _ ↦ pow_nonneg (partWeight_nonneg _ _ _) _)))
          (pow_nonneg (Nat.cast_nonneg _) _)) ?_
        split_ifs <;> positivity
      calc (maxCodegree H_full parts y : ℝ)
          ≤ (maxCodegree H parts y : ℝ) := Nat.cast_le.mpr hcodeg_le
        _ ≤ R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
              (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) * (#H.edges : ℝ) *
              (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
                then (m : ℝ) / q else 1) := hdeg_y
        _ = (R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
              (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) *
              (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
                then (m : ℝ) / q else 1)) * (#H.edges : ℝ) := by ring
        _ ≤ (R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
              (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) *
              (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
                then (m : ℝ) / q else 1)) * (2 * (#H_full.edges : ℝ)) :=
            mul_le_mul_of_nonneg_left hE_real hfac_nn
        _ = _ := by ring
    obtain ⟨𝒮, f, g, hS, hg, hcov, hshrink, hsig⟩ :=
      thm_container_of_hhit_schedule (containerAlphaSharp r r₀) (containerAlphaSharp_zero r r₀)
        (containerAlphaSharp_pos r r₀) (by positivity : 0 < 2 * R) H_full parts m b q hb hq
        hparts_b hbm hE_full_ne hbdd_full hhit_full hdeg_full
        (fun s _ hx hsum _ ↦ containerAlphaSharp_step_le r₀ s hx hsum)
        (fun s x hx hsum hne hi' ↦ by
          have hs_eq := step_eq_val_of_lt_last hx hsum hi'
          have hexp : sharpTotalExp r r₀ s + s + 2 ≤ (r₀ + r - 1) * (2 * r₀ + r) :=
            sharpTotalExp_lt_last_bound (hs_eq ▸ hi')
          have hpow : (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1) * (R⁻¹ * (2 : ℝ)⁻¹) *
              (2 : ℝ)⁻¹ ^ sharpTotalExp r r₀ s =
              (2 : ℝ)⁻¹ ^ (sharpTotalExp r r₀ s + s + 2) * R⁻¹ := by
            rw [← hs_eq, pow_add, pow_add, pow_one]; ring
          rw [containerAlphaSharp_def, mul_inv_rev, hpow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity))
        (fun s x hx hsum _ hi' ↦ by
          obtain ⟨hr0_pos, hs_eq, ht_le⟩ := step_eq_pred_add_of_eq_last hx hsum hi'
          have hexp : sharpTotalExp r r₀ s + r + r₀ ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
            rw [hs_eq]
            exact sharpTotalExp_last_bound hr2 hr0_pos ht_le
          have hpow : (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * (R⁻¹ * (2 : ℝ)⁻¹) *
              (2 : ℝ)⁻¹ ^ sharpTotalExp r r₀ s =
              (2 : ℝ)⁻¹ ^ (sharpTotalExp r r₀ s + r + r₀) * R⁻¹ := by
            rw [show sharpTotalExp r r₀ s + r + r₀ =
              sharpTotalExp r r₀ s + ((r + r₀ - 1) + 1) by omega, pow_add, pow_add, pow_one]
            ring
          rw [containerAlphaSharp_def, mul_inv_rev, hpow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity))
    have hI_mem_full : ∀ I ∈ indepSetsLastBounded H parts m,
        I ∈ indepSetsLastBounded H_full parts m := by
      intro I hI
      rw [mem_indepSetsLastBounded_iff, isIndepSet_iff] at hI ⊢
      refine ⟨⟨hI.1.1, fun e he hsub ↦ ?_⟩, hI.2⟩
      have heF : e ∈ E_full := he
      have hinc : H_full.inc e = H.inc e := by dsimp [H_full]; simp only [heF, ↓reduceIte]
      exact hI.1.2 e (mem_filter.mp heF).1 (hinc ▸ hsub)
    exact ⟨𝒮, f, g, hS, fun I hI ↦ hg I (hI_mem_full I hI),
      fun I hI ↦ hcov I (hI_mem_full I hI), hshrink, fun I hI ↦ hsig I (hI_mem_full I hI)⟩
  · have hpart_card : #E_full + #E_strict = #H.edges :=
      Finset.card_filter_add_card_filter_not (fun e ↦ edgeSupport e = ltLast)
    have hstrict_le : #H.edges ≤ 2 * #E_strict := by omega
    have hE_strict_ne : E_strict.Nonempty := by
      rw [← Finset.card_pos]; have := hHne.card_pos; omega
    let P_strict : Finset (Finset (Fin r)) := ltLast.powerset.erase ltLast
    have hP_ne : P_strict.Nonempty := by
      obtain ⟨e₀, he₀⟩ := hE_strict_ne
      refine ⟨edgeSupport e₀, mem_erase.mpr ⟨(mem_filter.mp he₀).2, mem_powerset.mpr ?_⟩⟩
      exact filter_subset _ _
    obtain ⟨J, hJP, hJmax⟩ := Finset.exists_max_image P_strict
      (fun J' ↦ #(E_strict.filter fun e ↦ edgeSupport e = J')) hP_ne
    let E_J : Finset E := E_strict.filter fun e ↦ edgeSupport e = J
    have hP_card : #P_strict ≤ 2 ^ (r - 1) := by
      rw [← hcard_ltLast, ← card_powerset ltLast]
      exact card_erase_le
    have hE_cov : E_strict ⊆ P_strict.biUnion fun J' ↦ E_strict.filter fun e ↦
        edgeSupport e = J' := by
      intro e he
      refine mem_biUnion.mpr ⟨edgeSupport e, mem_erase.mpr
        ⟨(mem_filter.mp he).2, mem_powerset.mpr (filter_subset _ _)⟩, mem_filter.mpr ⟨he, rfl⟩⟩
    have hE_strict_le : #E_strict ≤ 2 ^ (r - 1) * #E_J := by
      calc #E_strict
          ≤ #(P_strict.biUnion fun J' ↦ E_strict.filter fun e ↦ edgeSupport e = J') :=
            card_le_card hE_cov
        _ ≤ ∑ J' ∈ P_strict, #(E_strict.filter fun e ↦ edgeSupport e = J') := card_biUnion_le
        _ ≤ ∑ _J' ∈ P_strict, #E_J := sum_le_sum fun J' hJ' ↦ hJmax J' hJ'
        _ = #P_strict * #E_J := by rw [sum_const, smul_eq_mul]
        _ ≤ 2 ^ (r - 1) * #E_J := Nat.mul_le_mul_right _ hP_card
    have hH_le_J : #H.edges ≤ 2 ^ r * #E_J := by
      calc #H.edges ≤ 2 * #E_strict := hstrict_le
        _ ≤ 2 * (2 ^ (r - 1) * #E_J) := Nat.mul_le_mul_left 2 hE_strict_le
        _ = (2 * 2 ^ (r - 1)) * #E_J := by ring
        _ = 2 ^ r * #E_J := by rw [← pow_succ', Nat.sub_add_cancel hr]
    have hE_J_ne : E_J.Nonempty := by
      rw [← Finset.card_pos]; have := hHne.card_pos
      have hpos : 0 < 2 ^ r * #E_J := lt_of_lt_of_le this hH_le_J
      exact Nat.pos_of_mul_pos_left hpos
    have hJ_sub : J ⊆ ltLast := mem_powerset.mp (mem_erase.mp hJP).2
    have hJ_ne : J ≠ ltLast := (mem_erase.mp hJP).1
    have hlast_notMem_J : last ∉ J := fun h ↦ hlast_notMem_ltLast (hJ_sub h)
    let K : Finset (Fin r) := insert last J
    set r' : ℕ := #K
    have hr'_eq : r' = #J + 1 := card_insert_of_notMem hlast_notMem_J
    have hr'_pos : 1 ≤ r' := by omega
    have hr'_ub : r' ≤ r - 1 := by
      have hJ_lt : #J < #ltLast := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJ_sub, hJ_ne⟩)
      rw [hcard_ltLast] at hJ_lt
      omega
    have hr'_lb : (1 ≤ r₀ ∧ 1 ≤ r') ∨ (r₀ = 0 ∧ 2 ≤ r') := by
      rcases Nat.eq_zero_or_pos r₀ with rfl | hr0_pos
      · right
        refine ⟨rfl, ?_⟩
        obtain ⟨I, hI⟩ := hI_ne
        obtain ⟨e, heJ⟩ := hE_J_ne
        have heS : e ∈ E_strict := (mem_filter.mp heJ).1
        have heH : e ∈ H.edges := (mem_filter.mp heS).1
        have hsup : edgeSupport e = J := (mem_filter.mp heJ).2
        have hI_indep := (mem_indepSetsLastBounded_iff.mp hI).1
        have hnot_sub : ¬ (H.inc e ⊆ I) := (isIndepSet_iff.mp hI_indep).2 e heH
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨w, hw_inc, _⟩ := hnot_sub
        have hwV : w ∈ univ.biUnion parts :=
          hbdd.isPartite.biUnion_eq.symm ▸ H.inc_subset_verts heH hw_inc
        obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
        have hk_ne : k ≠ last := by
          intro heq
          subst heq
          have hcard0 : #(H.inc e ∩ parts last) = 0 :=
            Nat.eq_zero_of_le_zero ((hbdd.card_inter_le heH last).trans
              (by rw [topProfile_apply_of_eq hlast_eq]))
          exact notMem_empty w (card_eq_zero.mp hcard0 ▸ mem_inter.mpr ⟨hw_inc, hwk⟩)
        have hk_lt : k ∈ ltLast := by
          rw [hltLast_eq]; exact mem_erase.mpr ⟨hk_ne, mem_univ k⟩
        have hk_J : k ∈ J := by
          rw [← hsup]
          exact mem_filter.mpr ⟨hk_lt, ⟨w, mem_inter.mpr ⟨hw_inc, hwk⟩⟩⟩
        have hJ_pos : 0 < #J := Finset.card_pos.mpr ⟨k, hk_J⟩
        omega
      · exact Or.inl ⟨hr0_pos, hr'_pos⟩
    let eFin : Fin r' ≃o ↥K := K.orderIsoOfFin rfl
    let last' : Fin r' := ⟨r' - 1, Nat.sub_lt hr'_pos Nat.one_pos⟩
    have hlast'_val : (eFin last').1 = last := by
      have hmemK : last ∈ K := mem_insert_self last J
      let i0 : Fin r' := eFin.symm ⟨last, hmemK⟩
      have hle1 : last ≤ (eFin last').1 := by
        have hle_k : (⟨last, hmemK⟩ : ↥K) ≤ eFin last' := by
          rw [← eFin.apply_symm_apply ⟨last, hmemK⟩]
          exact eFin.monotone (Fin.le_def.mpr (by dsimp [last']; omega))
        exact Subtype.coe_le_coe.mpr hle_k
      have hle2 : (eFin last').1 ≤ last := Fin.le_def.mpr (by dsimp [last]; omega)
      exact le_antisymm hle2 hle1
    have hlt_iff : ∀ i' : Fin r', i'.val + 1 < r' ↔ (eFin i').1.val + 1 < r := fun i' ↦ by
      have h1 : i'.val + 1 < r' ↔ i' < last' := by
        rw [Fin.lt_def]; dsimp [last']; omega
      have h2 : (eFin i').1.val + 1 < r ↔ (eFin i').1 < last := by
        rw [Fin.lt_def]; dsimp [last]; omega
      rw [h1, h2, ← hlast'_val]
      exact eFin.lt_iff_lt.symm
    have heq_iff : ∀ i' : Fin r', i'.val + 1 = r' ↔ (eFin i').1 = last := fun i' ↦ by
      have h1 : i'.val + 1 = r' ↔ i' = last' := by
        rw [Fin.ext_iff]; dsimp [last']; omega
      rw [h1, ← hlast'_val]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ eFin.injective (Subtype.ext h)⟩
    let parts' : Fin r' → Finset V := fun i' ↦ parts (eFin i').1
    let H_J : MultiHypergraph V E :=
      { verts := univ.biUnion parts'
        edges := E_J
        inc := fun e ↦ if e ∈ E_J then H.inc e else ∅
        inc_subset_verts := fun e he w hw ↦ by
          simp only [he, ↓reduceIte] at hw
          have heS : e ∈ E_strict := (mem_filter.mp he).1
          have heH : e ∈ H.edges := (mem_filter.mp heS).1
          have hsup : edgeSupport e = J := (mem_filter.mp he).2
          have hwV : w ∈ univ.biUnion parts :=
            hbdd.isPartite.biUnion_eq.symm ▸ H.inc_subset_verts heH hw
          obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
          have hk_K : k ∈ K := by
            by_cases hk : k = last
            · exact hk ▸ mem_insert_self last J
            · have hk_lt : k ∈ ltLast := by
                rw [hltLast_eq]; exact mem_erase.mpr ⟨hk, mem_univ k⟩
              have hk_J : k ∈ J := by
                rw [← hsup]
                exact mem_filter.mpr ⟨hk_lt, ⟨w, mem_inter.mpr ⟨hw, hwk⟩⟩⟩
              exact mem_insert_of_mem hk_J
          let i' : Fin r' := eFin.symm ⟨k, hk_K⟩
          have hi'_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hk_K⟩)
          exact mem_biUnion.mpr ⟨i', mem_univ i', by dsimp [parts']; rw [hi'_eq]; exact hwk⟩
        inc_eq_empty_of_notMem := fun e he ↦ by simp only [he, ↓reduceIte] }
    have hparts_b' : ∀ i' : Fin r', i'.val + 1 < r' → b ≤ #(parts' i') := fun i' hi' ↦
      hparts_b (eFin i').1 ((hlt_iff i').mp hi')
    have hbdd' : IsPartiteBounded H_J parts' (topProfile r' r₀) := by
      rw [isPartiteBounded_iff, isPartite_def]
      refine ⟨⟨fun i' j' hij ↦ hbdd.isPartite.disjoint (fun h ↦
        hij (eFin.injective (Subtype.ext h))), rfl⟩, fun e he i' ↦ ?_⟩
      have heJ : e ∈ E_J := he
      have hinc : H_J.inc e = H.inc e := by dsimp [H_J]; simp only [heJ, ↓reduceIte]
      have heH : e ∈ H.edges := (mem_filter.mp (mem_filter.mp heJ).1).1
      have htop_eq : topProfile r' r₀ i' = topProfile r r₀ (eFin i').1 := by
        by_cases hi' : i'.val + 1 < r'
        · rw [topProfile_apply_of_lt hi', topProfile_apply_of_lt ((hlt_iff i').mp hi')]
        · have hi'_eq : i'.val + 1 = r' := by omega
          have hk_eq : (eFin i').1.val + 1 = r := by rw [(heq_iff i').mp hi'_eq]; exact hlast_eq
          rw [topProfile_apply_of_eq hi'_eq, topProfile_apply_of_eq hk_eq]
      rw [hinc, htop_eq]
      exact hbdd.card_inter_le heH (eFin i').1
    have hhit' : ∀ e ∈ H_J.edges, ∀ i' : Fin r', i'.val + 1 < r' →
        (H_J.inc e ∩ parts' i').Nonempty := by
      intro e he i' hi'
      have heJ : e ∈ E_J := he
      have hinc : H_J.inc e = H.inc e := by dsimp [H_J]; simp only [heJ, ↓reduceIte]
      have hsup : edgeSupport e = J := (mem_filter.mp heJ).2
      have hne_last : (eFin i').1 ≠ last := fun h ↦ by
        have := (heq_iff i').mpr h; omega
      have hmem_J : (eFin i').1 ∈ J := by
        rcases mem_insert.mp (eFin i').2 with h | h
        · exact absurd h hne_last
        · exact h
      rw [← hsup] at hmem_J
      simpa only [hinc, parts'] using (mem_filter.mp hmem_J).2
    have hdeg' : ∀ y' : Fin r' → ℕ, (∀ i' : Fin r', y' i' ≤ topProfile r' r₀ i') → y' ≠ 0 →
        (maxCodegree H_J parts' y' : ℝ) ≤
          ((2 : ℝ) ^ r * R) * (∏ i' : Fin r', partWeight parts' m i' ^ y' i')⁻¹ *
            (b : ℝ) ^ ((∑ i' : Fin r', y' i') - 1) * (#H_J.edges : ℝ) *
            (if ∃ hr : 0 < r', 0 < y' ⟨r' - 1, Nat.sub_lt hr Nat.one_pos⟩
              then (m : ℝ) / q else 1) := by
      intro y' hy'_top hy'_ne
      let y : Fin r → ℕ := fun k ↦ if hk : k ∈ K then y' (eFin.symm ⟨k, hk⟩) else 0
      have hy_top : ∀ k : Fin r, y k ≤ topProfile r r₀ k := fun k ↦ by
        dsimp only [y]
        split_ifs with hk
        · set i' := eFin.symm ⟨k, hk⟩
          have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hk⟩)
          have htop_eq : topProfile r' r₀ i' = topProfile r r₀ k := by
            by_cases hi' : i'.val + 1 < r'
            · rw [topProfile_apply_of_lt hi',
                topProfile_apply_of_lt (hk_eq ▸ (hlt_iff i').mp hi')]
            · have hi'_eq : i'.val + 1 = r' := by omega
              have hk_eq' : k.val + 1 = r := by
                rw [← hk_eq, (heq_iff i').mp hi'_eq]; exact hlast_eq
              rw [topProfile_apply_of_eq hi'_eq, topProfile_apply_of_eq hk_eq']
          exact htop_eq ▸ hy'_top i'
        · exact Nat.zero_le _
      have hy_ne : y ≠ 0 := by
        intro h0
        apply hy'_ne
        funext i'
        have h := congrFun h0 (eFin i').1
        simpa [y, (eFin i').2] using h
      have hcodeg_le : maxCodegree H_J parts' y' ≤ maxCodegree H parts y := by
        rw [maxCodegree_le_iff]
        intro L hL hLy'
        have hLV : L ⊆ H.verts := hL.trans (by
          rw [← hbdd.isPartite.biUnion_eq]
          intro w hw
          obtain ⟨i', _, hwi'⟩ := mem_biUnion.mp hw
          exact mem_biUnion.mpr ⟨(eFin i').1, mem_univ _, hwi'⟩)
        have hLy : ∀ k : Fin r, #(L ∩ parts k) = y k := fun k ↦ by
          dsimp only [y]
          split_ifs with hk
          · set i' := eFin.symm ⟨k, hk⟩
            have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hk⟩)
            simpa only [parts', hk_eq] using hLy' i'
          · rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro w hw
            rw [mem_inter] at hw
            obtain ⟨i', _, hwi'⟩ := mem_biUnion.mp (hL hw.1)
            have hne_k : (eFin i').1 ≠ k := fun h ↦ hk (h ▸ (eFin i').2)
            exact disjoint_left.mp (hbdd.isPartite.disjoint hne_k) hwi' hw.2
        refine le_trans ?_ (codegree_le_maxCodegree hLV hLy)
        rw [codegree_def, codegree_def]
        refine card_le_card fun e he ↦ ?_
        rw [mem_filter] at he ⊢
        have heJ : e ∈ E_J := he.1
        have hinc : H_J.inc e = H.inc e := by dsimp [H_J]; simp only [heJ, ↓reduceIte]
        exact ⟨(mem_filter.mp (mem_filter.mp heJ).1).1, hinc ▸ he.2⟩
      have hsum_eq : ∑ k : Fin r, y k = ∑ i' : Fin r', y' i' := by
        rw [← Finset.sum_subset (subset_univ K) fun k _ hk ↦ by simp [y, hk]]
        symm
        refine sum_bij (fun i' _ ↦ (eFin i').1) (fun i' _ ↦ (eFin i').2)
          (fun _ _ _ _ h ↦ eFin.injective (Subtype.ext h))
          (fun k hk ↦ ⟨eFin.symm ⟨k, hk⟩, mem_univ _,
            congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hk⟩)⟩)
          (fun i' _ ↦ by simp [y, (eFin i').2])
      have hprod_eq : ∏ k : Fin r, partWeight parts m k ^ y k =
          ∏ i' : Fin r', partWeight parts' m i' ^ y' i' := by
        rw [← Finset.prod_subset (subset_univ K) fun k _ hk ↦ by simp [y, hk]]
        symm
        refine prod_bij (fun i' _ ↦ (eFin i').1) (fun i' _ ↦ (eFin i').2)
          (fun _ _ _ _ h ↦ eFin.injective (Subtype.ext h))
          (fun k hk ↦ ⟨eFin.symm ⟨k, hk⟩, mem_univ _,
            congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hk⟩)⟩)
          (fun i' _ ↦ ?_)
        have hpw : partWeight parts' m i' = partWeight parts m (eFin i').1 := by
          by_cases hi' : i'.val + 1 < r'
          · rw [partWeight_of_lt parts' m hi', partWeight_of_lt parts m ((hlt_iff i').mp hi')]
          · have hi'_eq : i'.val + 1 = r' := by omega
            have hk_eq : (eFin i').1.val + 1 = r := by rw [(heq_iff i').mp hi'_eq]; exact hlast_eq
            rw [partWeight_of_eq parts' m hi'_eq, partWeight_of_eq parts m hk_eq]
        simp [y, (eFin i').2, hpw]
      have hlast_iff : (∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) ↔
          (∃ hr' : 0 < r', 0 < y' ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩) := by
        have hy_last : y last = y' last' := by
          have hk : last ∈ K := mem_insert_self last J
          have heq : eFin.symm ⟨last, hk⟩ = last' :=
            eFin.symm_apply_eq.mpr (Subtype.ext hlast'_val.symm)
          simp [y, hk, heq]
        constructor <;> rintro ⟨_, hp⟩
        · exact ⟨hr'_pos, by change 0 < y' last'; rwa [← hy_last]⟩
        · exact ⟨hr, by change 0 < y last; rwa [hy_last]⟩
      have hdeg_y := hdeg y hy_top hy_ne
      have hE_real : (#H.edges : ℝ) ≤ (2 : ℝ) ^ r * (#H_J.edges : ℝ) := by exact_mod_cast hH_le_J
      have hfac_nn : 0 ≤ R * (∏ i' : Fin r', partWeight parts' m i' ^ y' i')⁻¹ *
          (b : ℝ) ^ ((∑ i' : Fin r', y' i') - 1) *
          (if ∃ hr : 0 < r', 0 < y' ⟨r' - 1, Nat.sub_lt hr Nat.one_pos⟩
            then (m : ℝ) / q else 1) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg hR.le (inv_nonneg.mpr
          (prod_nonneg fun i' _ ↦ pow_nonneg (partWeight_nonneg _ _ _) _)))
          (pow_nonneg (Nat.cast_nonneg _) _)) ?_
        split_ifs <;> positivity
      calc (maxCodegree H_J parts' y' : ℝ)
          ≤ (maxCodegree H parts y : ℝ) := Nat.cast_le.mpr hcodeg_le
        _ ≤ R * (∏ k : Fin r, partWeight parts m k ^ y k)⁻¹ *
              (b : ℝ) ^ ((∑ k : Fin r, y k) - 1) * (#H.edges : ℝ) *
              (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
                then (m : ℝ) / q else 1) := hdeg_y
        _ = (R * (∏ i' : Fin r', partWeight parts' m i' ^ y' i')⁻¹ *
              (b : ℝ) ^ ((∑ i' : Fin r', y' i') - 1) *
              (if ∃ hr' : 0 < r', 0 < y' ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩
                then (m : ℝ) / q else 1)) * (#H.edges : ℝ) := by
            simp only [hprod_eq, hsum_eq, hlast_iff]; ring
        _ ≤ (R * (∏ i' : Fin r', partWeight parts' m i' ^ y' i')⁻¹ *
              (b : ℝ) ^ ((∑ i' : Fin r', y' i') - 1) *
              (if ∃ hr' : 0 < r', 0 < y' ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩
                then (m : ℝ) / q else 1)) * ((2 : ℝ) ^ r * (#H_J.edges : ℝ)) :=
            mul_le_mul_of_nonneg_left hE_real hfac_nn
        _ = _ := by ring
    set δ : ℝ := (2 : ℝ)⁻¹ ^ ((r₀ + r - 1) * (2 * r₀ + r)) * R⁻¹
    have hexp_main := compressed_exp_le hr2 hr'_ub hr'_lb
    obtain ⟨𝒮', f', g', hS', hg', hcov', hshrink', hsig'⟩ :=
      thm_container_of_hhit_schedule (containerAlpha r' r₀) (containerAlpha_zero r' r₀)
        (containerAlpha_pos r' r₀) (R' := (2 : ℝ) ^ r * R) (δ := δ) (by positivity) H_J parts'
        m b q hb hq hparts_b' hbm hE_J_ne hbdd' hhit' hdeg'
        (fun s _ hx _ _ ↦ containerAlpha_step_le r₀ s hx)
        (fun s x hx hsum hne hi' ↦ by
          have hsum_pos : 1 ≤ ∑ j : Fin r', x j :=
            (minPosIndex_pos hne).trans_le
              (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (minPosIndex x hne)))
          have hs_le : s + 1 ≤ r₀ + r' - 1 := by omega
          have hi_le : (minPosIndex x hne).val + 1 ≤ 2 * r₀ + r' := by omega
          have hexp : (minPosIndex x hne).val + 1 + s * (2 * r₀ + r') + r ≤
              (r₀ + r - 1) * (2 * r₀ + r) := by
            calc (minPosIndex x hne).val + 1 + s * (2 * r₀ + r') + r
                ≤ (2 * r₀ + r') + s * (2 * r₀ + r') + r := by omega
              _ = (s + 1) * (2 * r₀ + r') + r := by ring
              _ ≤ (r₀ + r' - 1) * (2 * r₀ + r') + r :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ hs_le) r
              _ ≤ (r₀ + r - 1) * (2 * r₀ + r) := hexp_main
          have hpow : (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1) * (R⁻¹ * (2 : ℝ)⁻¹ ^ r) *
              (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r')) =
              (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1 + s * (2 * r₀ + r') + r) * R⁻¹ := by
            rw [pow_add, pow_add]; ring
          dsimp only [δ]
          rw [containerAlpha_def, mul_inv_rev, ← inv_pow, hpow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity))
        (fun s x hx hsum hne hi' ↦ by
          have hr0_pos : 1 ≤ r₀ := (step_eq_pred_add_of_eq_last hx hsum hi').1
          have hsum_pos : 1 ≤ ∑ j : Fin r', x j :=
            (minPosIndex_pos hne).trans_le
              (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (minPosIndex x hne)))
          have hs_le : s + 1 ≤ r₀ + r' - 1 := by omega
          have hlast_le : r' + r₀ - 1 ≤ 2 * r₀ + r' := by omega
          have hexp : r' + r₀ - 1 + s * (2 * r₀ + r') + r ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
            calc r' + r₀ - 1 + s * (2 * r₀ + r') + r
                ≤ (2 * r₀ + r') + s * (2 * r₀ + r') + r := by omega
              _ = (s + 1) * (2 * r₀ + r') + r := by ring
              _ ≤ (r₀ + r' - 1) * (2 * r₀ + r') + r :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ hs_le) r
              _ ≤ (r₀ + r - 1) * (2 * r₀ + r) := hexp_main
          have hpow : (2 : ℝ)⁻¹ ^ (r' + r₀ - 1) * (R⁻¹ * (2 : ℝ)⁻¹ ^ r) *
              (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r')) =
              (2 : ℝ)⁻¹ ^ (r' + r₀ - 1 + s * (2 * r₀ + r') + r) * R⁻¹ := by
            rw [pow_add, pow_add]; ring
          dsimp only [δ]
          rw [containerAlpha_def, mul_inv_rev, ← inv_pow, hpow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity))
    let liftSig : (Fin r' → Finset V) → (Fin r → Finset V) := fun S' k ↦
      if hk : k ∈ K then S' (eFin.symm ⟨k, hk⟩) else ∅
    let restrictSig : (Fin r → Finset V) → (Fin r' → Finset V) := fun S i' ↦ S (eFin i').1
    let liftContainer : (Fin r' → Finset V) → (Fin r → Finset V) := fun A' k ↦
      if hk : k ∈ K then A' (eFin.symm ⟨k, hk⟩) else parts k
    have hrestrict_lift : ∀ S', restrictSig (liftSig S') = S' := fun S' ↦ funext fun i' ↦ by
      simp [restrictSig, liftSig, (eFin i').2]
    have hI_mem_J : ∀ I ∈ indepSetsLastBounded H parts m,
        I ∩ H_J.verts ∈ indepSetsLastBounded H_J parts' m := by
      intro I hI
      rw [mem_indepSetsLastBounded_iff, isIndepSet_iff] at hI ⊢
      refine ⟨⟨inter_subset_right, fun e he hsub ↦ ?_⟩, fun hr' ↦ ?_⟩
      · have heJ : e ∈ E_J := he
        have hinc : H_J.inc e = H.inc e := by dsimp [H_J]; simp only [heJ, ↓reduceIte]
        have heH : e ∈ H.edges := (mem_filter.mp (mem_filter.mp heJ).1).1
        exact hI.1.2 e heH ((hinc ▸ hsub).trans inter_subset_left)
      · have hparts'_last : parts' last' = parts last := by
          dsimp only [parts']; rw [hlast'_val]
        have hlast_sub : parts last ⊆ H_J.verts := by
          have h1 : parts' last' ⊆ univ.biUnion parts' := subset_biUnion_of_mem _ (mem_univ last')
          rwa [hparts'_last] at h1
        rw [show (⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ : Fin r') = last' from rfl,
          hparts'_last, inter_assoc, inter_eq_right.mpr hlast_sub]
        exact hI.2 hr
    let 𝒮 := 𝒮'.image liftSig
    let f : (Fin r → Finset V) → (Fin r → Finset V) := fun S ↦ liftContainer (f' (restrictSig S))
    let g : Finset V → (Fin r → Finset V) := fun I ↦ liftSig (g' (I ∩ H_J.verts))
    refine ⟨𝒮, f, g, ?_, ?_, ?_, ?_, ?_⟩
    · intro S hSmem
      obtain ⟨S', hS'mem, rfl⟩ := mem_image.mp hSmem
      obtain ⟨hS'_sub, hS'_lt, hS'_last⟩ := hS' S' hS'mem
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · dsimp only [liftSig]; split_ifs with hkK
        · have hk_eq : (eFin (eFin.symm ⟨k, hkK⟩)).1 = k :=
            congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
          exact (hS'_sub _).trans (by dsimp only [parts']; rw [hk_eq])
        · exact empty_subset _
      · dsimp only [liftSig]; split_ifs with hkK
        · set i' := eFin.symm ⟨k, hkK⟩
          have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
          exact hS'_lt i' ((hlt_iff i').mpr (hk_eq ▸ hk))
        · simp
      · dsimp only [liftSig]; split_ifs with hkK
        · set i' := eFin.symm ⟨k, hkK⟩
          have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
          have hklast : k = last := Fin.ext (by dsimp [last]; omega)
          exact hS'_last i' ((heq_iff i').mpr (hk_eq.trans hklast))
        · simp
    · intro I hI
      exact mem_image_of_mem _ (hg' _ (hI_mem_J I hI))
    · intro I hI k
      have hcovI := hcov' _ (hI_mem_J I hI)
      have hfg_eq : f (g I) = liftContainer (f' (g' (I ∩ H_J.verts))) := by
        dsimp only [f, g]; rw [hrestrict_lift]
      rw [hfg_eq]
      dsimp only [liftContainer]
      split_ifs with hkK
      · set i' := eFin.symm ⟨k, hkK⟩
        have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
        have hsubV : parts k ⊆ H_J.verts := by
          have : parts k = parts' i' := by simp [parts', hk_eq]
          rw [this]
          exact subset_biUnion_of_mem (u := parts') (mem_univ i')
        have hI_inter : (I ∩ H_J.verts) ∩ parts' i' = I ∩ parts k := by
          have hpk : parts' i' = parts k := by simp [parts', hk_eq]
          rw [hpk, inter_assoc, inter_eq_right.mpr hsubV]
        obtain ⟨h1, h2⟩ := hcovI i'
        exact ⟨h1.trans (by simp [parts', hk_eq]), hI_inter ▸ h2⟩
      · exact ⟨Subset.rfl, inter_subset_right⟩
    · intro S hSmem
      obtain ⟨S', hS'mem, rfl⟩ := mem_image.mp hSmem
      have hf_eq : f (liftSig S') = liftContainer (f' S') := by
        dsimp only [f]; rw [hrestrict_lift]
      rw [hf_eq]
      rcases hshrink' S' hS'mem with ⟨i', hi', hbound⟩ | ⟨hr', hbound⟩
      · left
        set k := (eFin i').1
        have hkK : k ∈ K := (eFin i').2
        have heq_symm : eFin.symm ⟨k, hkK⟩ = i' := eFin.symm_apply_apply i'
        refine ⟨k, (hlt_iff i').mp hi', ?_⟩
        dsimp only [liftContainer]
        simp only [hkK, ↓reduceDIte, heq_symm]
        exact hbound
      · right
        refine ⟨hr, ?_⟩
        have hk : last ∈ K := mem_insert_self last J
        have heq_symm : eFin.symm ⟨last, hk⟩ = ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ :=
          eFin.symm_apply_eq.mpr (Subtype.ext hlast'_val.symm)
        have hp_last : parts' ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ = parts last := by
          dsimp only [parts']
          rw [show (⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ : Fin r') = last' from rfl, hlast'_val]
        dsimp only [liftContainer]
        rw [show (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r) = last from rfl]
        simp only [hk, ↓reduceDIte, heq_symm]
        simpa only [hp_last] using hbound
    · intro I hI k
      have hI' := hI_mem_J I hI
      have hsigI := hsig' _ hI'
      have hg_sub : g I k ⊆ I ∩ parts k := by
        dsimp only [g, liftSig]
        split_ifs with hkK
        · set i' := eFin.symm ⟨k, hkK⟩
          have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
          exact (hsigI i').1.trans (fun w hw ↦ mem_inter.mpr
            ⟨(mem_inter.mp (mem_inter.mp hw).1).1, by
              simpa [parts', hk_eq] using (mem_inter.mp hw).2⟩)
        · exact empty_subset _
      refine ⟨hg_sub, fun hne_gk ↦ ?_⟩
      have hkK : k ∈ K := by
        by_contra hk
        simp [g, liftSig, hk] at hne_gk
      set i' := eFin.symm ⟨k, hkK⟩
      have hk_eq : (eFin i').1 = k := congrArg Subtype.val (eFin.apply_symm_apply ⟨k, hkK⟩)
      have hne_g' : (g' (I ∩ H_J.verts) i').Nonempty := by
        simpa [g, liftSig, hkK] using hne_gk
      have hfg_eq : f (g I) = liftContainer (f' (g' (I ∩ H_J.verts))) := by
        dsimp only [f, g]; rw [hrestrict_lift]
      rcases (hsigI i').2 hne_g' with ⟨j', hij', hj', hbound⟩ | ⟨hr', hbound⟩
      · left
        set j := (eFin j').1
        have hjK : j ∈ K := (eFin j').2
        have heq_symm : eFin.symm ⟨j, hjK⟩ = j' := eFin.symm_apply_apply j'
        have hj_lt : j.val + 1 < r := (hlt_iff j').mp hj'
        have hkj : k ≤ j := hk_eq ▸ eFin.monotone hij'
        refine ⟨j, hkj, hj_lt, ?_⟩
        rw [hfg_eq]
        dsimp only [liftContainer]
        simp only [hjK, ↓reduceDIte, heq_symm]
        exact hbound
      · right
        refine ⟨hr, ?_⟩
        rw [hfg_eq]
        have hklast : last ∈ K := mem_insert_self last J
        have heq_symm : eFin.symm ⟨last, hklast⟩ = ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ :=
          eFin.symm_apply_eq.mpr (Subtype.ext hlast'_val.symm)
        have hp_last : parts' ⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ = parts last := by
          dsimp only [parts']
          rw [show (⟨r' - 1, Nat.sub_lt hr' Nat.one_pos⟩ : Fin r') = last' from rfl, hlast'_val]
        dsimp only [liftContainer]
        rw [show (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r) = last from rfl]
        simp only [hklast, ↓reduceDIte, heq_symm]
        simpa only [hp_last] using hbound

/-- Unit-last specialization (`r₀ ≤ 1`) of `thm_container`, recovering `#(S i) ≤ b` for every
part `i : Fin r` (`main.tex:197`, used in Theorem 2.2). -/
theorem thm_container_unit_last {V E : Type*} [DecidableEq V] {r r₀ : ℕ} (hr₀ : r₀ ≤ 1)
    {R : ℝ} (hR : 0 < R) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (m b q : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hparts_b : ∀ i : Fin r, i.val + 1 < r → b ≤ #(parts i))
    (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbdd : IsPartiteBounded H parts (topProfile r r₀))
    (hdeg : ∀ y : Fin r → ℕ, (∀ i : Fin r, y i ≤ topProfile r r₀ i) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
          (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1)) :
    ∃ (𝒮 : Finset (Fin r → Finset V)) (f : (Fin r → Finset V) → (Fin r → Finset V))
      (g : Finset V → (Fin r → Finset V)),
      let δ : ℝ := (2 : ℝ)⁻¹ ^ ((r₀ + r - 1) * (2 * r₀ + r)) * R⁻¹
      (∀ S ∈ 𝒮, ∀ i : Fin r, S i ⊆ parts i ∧ #(S i) ≤ b) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, g I ∈ 𝒮) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        f (g I) i ⊆ parts i ∧ I ∩ parts i ⊆ f (g I) i) ∧
      (∀ S ∈ 𝒮,
        (∃ i : Fin r, i.val + 1 < r ∧ (#(f S i) : ℝ) ≤ (1 - δ) * (#(parts i) : ℝ)) ∨
        (∃ hr : 0 < r,
          (#(f S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
            (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ))) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        g I i ⊆ I ∩ parts i ∧
        ((g I i).Nonempty →
          (∃ j : Fin r, i ≤ j ∧ j.val + 1 < r ∧
            (#(f (g I) j) : ℝ) ≤ (1 - δ) * (#(parts j) : ℝ)) ∨
          (∃ hr : 0 < r,
            (#(f (g I) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
              (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ)))) := by
  obtain ⟨𝒮, f, g, hS, hg, hcov, hshrink, hsig⟩ :=
    thm_container hR H parts m b q hb hq hparts_b hbm hHne hbdd hdeg
  refine ⟨𝒮, f, g, fun S hSmem i ↦ ⟨(hS S hSmem).1 i, ?_⟩, hg, hcov, hshrink, hsig⟩
  by_cases hi : i.val + 1 < r
  · exact (hS S hSmem).2.1 i hi
  · have hilast : i.val + 1 = r := by omega
    exact ((hS S hSmem).2.2 i hilast).trans (by nlinarith)

end Papers.arxiv_2108_06253
