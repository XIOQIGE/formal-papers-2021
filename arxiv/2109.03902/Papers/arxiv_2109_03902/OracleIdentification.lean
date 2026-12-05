module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Taghavi, "Simplified Quantum
   Algorithm for the Oracle Identification Problem", arXiv:2109.03902,
   https://arxiv.org/abs/2109.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2109_03902.QuantumTreeWalk
import Mathlib.Algebra.Order.Chebyshev

/-!
# Oracle Identification Problem: Hegedűs Splitting, Kothari Optimization, and Theorem 1

This module proves **Lemma 3** (``, `OIP-PRA.tex:235-239`) and **Theorem 1**
(``, `OIP-PRA.tex:88-90`) of Leila Taghavi, *Simplified Quantum Algorithm for the
Oracle Identification Problem* (`arXiv:2109.03902`), completely constructively under standard Lean
axioms:

* **Hegedűs's greedy query ordering (`lem_oip_set`)**: for any candidate set `C ⊆ {0, 1}^n`,
  iteratively selecting the coordinate maximizing the minority bit count yields a prediction string
  `s ∈ {0, 1}^n` and permutation `π ∈ S_n` with `|C_j| ≤ |C| / max(2, j + 1)` (`0`-indexed `j`).
* **Iterated classical OIP decision tree (`exists_oip_tree`)**: repeatedly applying the greedy
  splitting order to unqueried coordinates yields a decision tree and valid G-coloring computing
  `id` on `C` such that along every path `P_x` (`x ∈ C`), the total query cost is at most `n` and
  `∏_{g < G_x} max(2, T_{g, x} + 1) ≤ |C|`.
* **Kothari's optimization bound (`kothari_opt_bound`) and Theorem 1 (`thm_OIP`,
  `thm_OIP_worstCase`)**: splitting segments at `√(n / log M)` bounds `shiftedGColorCost` by
  `O(√(n log M / (log(n / log M) + 1)))`, which combined with Theorem 2 yields Theorem 1 both per
  candidate set `C` and for worst-case `oipQueryComplexity M n`.
* **Worked Section 3 example (`nonvacuity_thm_OIP`)**: instantiates all hypotheses of Theorem 1 on
  `C = {0000, 0001, 0011, 0111, 1111}` (`n = 4`, `M = 5`, `OIP-PRA.tex:267`, Fig. 3).

## Main definitions

* `Papers.arxiv_2109_03902.hegedusPiece`: candidate subset `C_j` eliminated at step `j`.
* `Papers.arxiv_2109_03902.oipConstant`: explicit universal constant `256000` in Theorem 1.

## Main results

* `Papers.arxiv_2109_03902.lem_oip_set`: Hegedűs's splitting lemma (`OIP-PRA.tex:235-239`).
* `Papers.arxiv_2109_03902.kothari_opt_bound`: elementary bound on `∑ √p_i + √T_last` under
  `∑ p_i ≤ n` and `∏ max(2, p_i) ≤ M`.
* `Papers.arxiv_2109_03902.thm_OIP`: Theorem 1 per candidate set `C` (`OIP-PRA.tex:88-90`).
* `Papers.arxiv_2109_03902.thm_OIP_worstCase`: Theorem 1 for `oipQueryComplexity M n`.
* `Papers.arxiv_2109_03902.nonvacuity_thm_OIP`: non-degenerate witness on the Section 3 example.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset

/-! ### Part 1: Hegedűs's greedy splitting lemma (`lem_oip_set`, `OIP-PRA.tex:235-239`) -/

/-- Minority bit count `min(|{c ∈ R | c_k = false}|, |{c ∈ R | c_k = true}|)` at coordinate `k`. -/
private def minorityCount {ι : Type*} (R : Finset (ι → Bool)) (k : ι) : ℕ :=
  min (R.filter fun c ↦ c k = false).card (R.filter fun c ↦ c k = true).card

/-- Majority bit at coordinate `k` on candidate set `R` (`true` on ties). -/
private def majorityBit {ι : Type*} (R : Finset (ι → Bool)) (k : ι) : Bool :=
  decide ((R.filter fun c ↦ c k = false).card ≤ (R.filter fun c ↦ c k = true).card)

private theorem card_filter_false_add_true {ι : Type*} (R : Finset (ι → Bool)) (k : ι) :
    (R.filter fun c ↦ c k = false).card + (R.filter fun c ↦ c k = true).card = R.card := by
  have heq : (R.filter fun c ↦ ¬ (c k = false)) = R.filter fun c ↦ c k = true := by
    ext c; cases c k <;> simp
  rw [← heq]
  exact Finset.card_filter_add_card_filter_not _

private theorem card_filter_ne_majorityBit {ι : Type*} (R : Finset (ι → Bool)) (k : ι) :
    (R.filter fun c ↦ c k ≠ majorityBit R k).card = minorityCount R k := by
  unfold majorityBit minorityCount
  by_cases hle : (R.filter fun c ↦ c k = false).card ≤ (R.filter fun c ↦ c k = true).card
  · have hfilt : (R.filter fun c ↦ c k ≠ decide ((R.filter fun c ↦ c k = false).card ≤
        (R.filter fun c ↦ c k = true).card)) = R.filter fun c ↦ c k = false := by
      ext c; simp [hle]
    rw [hfilt, Nat.min_eq_left hle]
  · have hfilt : (R.filter fun c ↦ c k ≠ decide ((R.filter fun c ↦ c k = false).card ≤
        (R.filter fun c ↦ c k = true).card)) = R.filter fun c ↦ c k = true := by
      ext c; simp [hle]
    rw [hfilt, Nat.min_eq_right (Nat.le_of_not_le hle)]

private theorem two_mul_minorityCount_le {ι : Type*} (R : Finset (ι → Bool)) (k : ι) :
    2 * minorityCount R k ≤ R.card := by
  have hsum := card_filter_false_add_true R k
  unfold minorityCount
  omega

private theorem minorityCount_mono {ι : Type*} {R₁ R₂ : Finset (ι → Bool)} (hsub : R₁ ⊆ R₂)
    (k : ι) : minorityCount R₁ k ≤ minorityCount R₂ k :=
  min_le_min (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- Candidates in `C` whose first disagreement with `s` along coordinate list `ks` occurs at
position `idx`. -/
private def listPiece {ι : Type*} (C : Finset (ι → Bool)) (s : ι → Bool) :
    List ι → ℕ → Finset (ι → Bool)
  | [], _ => ∅
  | k :: _, 0 => C.filter fun c ↦ c k ≠ s k
  | k :: ks, idx + 1 => listPiece (C.filter fun c ↦ c k = s k) s ks idx

private theorem listPiece_congr_on {ι : Type*} (C : Finset (ι → Bool)) {s₁ s₂ : ι → Bool}
    (ks : List ι) (hs : ∀ k ∈ ks, s₁ k = s₂ k) (idx : ℕ) :
    listPiece C s₁ ks idx = listPiece C s₂ ks idx := by
  induction ks generalizing C idx with
  | nil => rfl
  | cons k ks ih =>
    have hk : s₁ k = s₂ k := hs k List.mem_cons_self
    cases idx with
    | zero =>
      simp only [listPiece, hk]
    | succ idx =>
      simp only [listPiece, hk]
      exact ih _ (fun k' hk' ↦ hs k' (List.mem_cons_of_mem k hk')) idx

private theorem mem_listPiece_iff {ι : Type*} {C : Finset (ι → Bool)} {s : ι → Bool}
    {ks : List ι} {idx : ℕ} (hidx : idx < ks.length) (c : ι → Bool) :
    c ∈ listPiece C s ks idx ↔
      c ∈ C ∧ c (ks[idx]) ≠ s (ks[idx]) ∧
        ∀ (i : ℕ) (hi : i < idx), c (ks[i]'(lt_trans hi hidx)) = s (ks[i]'(lt_trans hi hidx)) := by
  induction ks generalizing C idx with
  | nil => simp at hidx
  | cons k ks ih =>
    cases idx with
    | zero =>
      simp [listPiece]
    | succ idx =>
      have hidx' : idx < ks.length := Nat.lt_of_succ_lt_succ hidx
      simp only [listPiece, ih hidx', Finset.mem_filter, List.getElem_cons_succ]
      constructor
      · rintro ⟨⟨hcC, hck⟩, hcne, hall⟩
        refine ⟨hcC, hcne, fun i hi ↦ ?_⟩
        cases i with
        | zero => simpa using hck
        | succ i => exact hall i (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hcC, hcne, hall⟩
        refine ⟨⟨hcC, by simpa using hall 0 (Nat.zero_lt_succ idx)⟩, hcne, fun i hi ↦ ?_⟩
        exact hall (i + 1) (Nat.succ_lt_succ hi)

/-- Greedy coordinate ordering on an arbitrary finite subset `U : Finset ι`. -/
private theorem exists_hegedus_list {ι : Type*} (U : Finset ι)
    (C : Finset (ι → Bool)) :
    ∃ (ks : List ι) (s : ι → Bool),
      ks.Nodup ∧ ks.length = U.card ∧ (∀ k, k ∈ ks ↔ k ∈ U) ∧
      (∀ idx < ks.length, ∃ k ∈ U, (listPiece C s ks idx).card ≤ minorityCount C k) ∧
      (∀ idx < ks.length, max 2 (idx + 1) * (listPiece C s ks idx).card ≤ C.card) := by
  classical
  induction hm : U.card generalizing U C with
  | zero =>
    have hU : U = ∅ := Finset.card_eq_zero.mp hm
    subst hU
    exact ⟨[], fun _ ↦ false, List.nodup_nil, rfl, fun _ ↦ by simp,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | succ m ih =>
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k₀, hk₀U, hk₀_max⟩ := Finset.exists_max_image U (minorityCount C) hUne
    let b₀ := majorityBit C k₀
    let C_surv := C.filter fun c ↦ c k₀ = b₀
    let U' := U.erase k₀
    have hcard' : U'.card = m := by
      rw [Finset.card_erase_of_mem hk₀U, hm]
      rfl
    obtain ⟨ks', s', hnodup', hlen', hmem', hmin', hbound'⟩ := ih U' C_surv hcard'
    let s : ι → Bool := Function.update s' k₀ b₀
    have hk₀_not_ks' : k₀ ∉ ks' := fun h ↦ Finset.notMem_erase k₀ U ((hmem' k₀).mp h)
    have hs_on_ks' : ∀ k ∈ ks', s k = s' k := fun k hk ↦
      Function.update_of_ne (fun heq ↦ by subst heq; exact hk₀_not_ks' hk) b₀ s'
    have hpiece0 : listPiece C s (k₀ :: ks') 0 = C.filter (fun c ↦ c k₀ ≠ b₀) := by
      simp [listPiece, s]
    have hcard0 : (listPiece C s (k₀ :: ks') 0).card = minorityCount C k₀ := by
      rw [hpiece0]
      exact card_filter_ne_majorityBit C k₀
    have hpiece_succ (idx : ℕ) :
        listPiece C s (k₀ :: ks') (idx + 1) = listPiece C_surv s' ks' idx := by
      simp only [listPiece, s, Function.update_self]
      exact listPiece_congr_on C_surv ks' hs_on_ks' idx
    refine ⟨k₀ :: ks', s, List.nodup_cons.mpr ⟨hk₀_not_ks', hnodup'⟩, by simp [hlen'], ?_, ?_, ?_⟩
    · intro k
      simp only [List.mem_cons, hmem', U', Finset.mem_erase]
      by_cases hk : k = k₀
      · subst hk; simp [hk₀U]
      · simp [hk]
    · intro idx hidx
      cases idx with
      | zero =>
        exact ⟨k₀, hk₀U, hcard0.le⟩
      | succ idx =>
        have hlt : idx < ks'.length := Nat.lt_of_succ_lt_succ hidx
        obtain ⟨k, hkU', hle⟩ := hmin' idx hlt
        refine ⟨k, Finset.mem_of_mem_erase hkU', ?_⟩
        rw [hpiece_succ]
        exact hle.trans (minorityCount_mono (Finset.filter_subset _ _) k)
    · intro idx hidx
      cases idx with
      | zero =>
        rw [hcard0]
        simpa using two_mul_minorityCount_le C k₀
      | succ idx =>
        have hlt : idx < ks'.length := Nat.lt_of_succ_lt_succ hidx
        rw [hpiece_succ]
        obtain ⟨k, hkU', hle_min⟩ := hmin' idx hlt
        have hkU : k ∈ U := Finset.mem_of_mem_erase hkU'
        have hle_c0 : (listPiece C_surv s' ks' idx).card ≤ (listPiece C s (k₀ :: ks') 0).card := by
          rw [hcard0]
          exact (hle_min.trans (minorityCount_mono (Finset.filter_subset _ _) k)).trans
            (hk₀_max k hkU)
        have hle_surv := hbound' idx hlt
        have hpart : (listPiece C s (k₀ :: ks') 0).card + C_surv.card = C.card := by
          rw [hpiece0, add_comm]
          exact Finset.card_filter_add_card_filter_not _
        have hcoef : max 2 (idx + 2) ≤ 1 + max 2 (idx + 1) := by omega
        calc
          max 2 (idx + 1 + 1) * (listPiece C_surv s' ks' idx).card
              ≤ (1 + max 2 (idx + 1)) * (listPiece C_surv s' ks' idx).card :=
                Nat.mul_le_mul_right _ hcoef
          _ = (listPiece C_surv s' ks' idx).card +
                max 2 (idx + 1) * (listPiece C_surv s' ks' idx).card := by ring
          _ ≤ (listPiece C s (k₀ :: ks') 0).card + C_surv.card := Nat.add_le_add hle_c0 hle_surv
          _ = C.card := hpart

/-- Hegedűs elimination subset `C_j` (`OIP-PRA.tex:237`, with `0`-indexed `j : Fin n`
corresponding to `1`-indexed `j + 1 ∈ {1, ..., n}`): candidates `c ∈ C` matching `s` at `π i` for
all `i < j` and disagreeing with `s` at `π j`. -/
def hegedusPiece {n : ℕ} (C : Finset (Cslib.BitString n)) (s : Cslib.BitString n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Cslib.BitString n) :=
  C.filter fun c ↦ c (π j) ≠ s (π j) ∧ ∀ i : Fin n, i < j → c (π i) = s (π i)

/-- **Lemma 3** (``, Hegedűs `[Heg95]`, `OIP-PRA.tex:235-239`): for any
candidate set `C ⊆ {0, 1}^n`, there exist a prediction string `s ∈ {0, 1}^n` and a query
permutation `π : Equiv.Perm (Fin n)` such that for every `j : Fin n` (`1`-indexed `j + 1`),
`|(hegedusPiece C s π j)| ≤ |C| / max 2 (j + 1)`. -/
theorem lem_oip_set {n : ℕ} (C : Finset (Cslib.BitString n)) :
    ∃ (s : Cslib.BitString n) (π : Equiv.Perm (Fin n)),
      ∀ j : Fin n,
        ((hegedusPiece C s π j).card : ℝ) ≤ (C.card : ℝ) / max 2 ((j.val : ℝ) + 1) := by
  obtain ⟨ks, s, hnodup, hlen, _hmem, _hmin, hbound⟩ :=
    exists_hegedus_list (Finset.univ : Finset (Fin n)) C
  simp only [Finset.card_univ, Fintype.card_fin] at hlen
  let π_fn : Fin n → Fin n := fun j ↦ ks[j.val]'(by omega)
  have hinj : Function.Injective π_fn := by
    intro j₁ j₂ heq
    have hnodup_get := List.nodup_iff_injective_get.mp hnodup
    have hget : ks.get ⟨j₁.val, by omega⟩ = ks.get ⟨j₂.val, by omega⟩ := heq
    have hidx := Fin.mk.inj (hnodup_get hget)
    exact Fin.ext hidx
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective π_fn ((Fintype.bijective_iff_injective_and_card π_fn).mpr ⟨hinj, rfl⟩)
  refine ⟨s, π, fun j ↦ ?_⟩
  have hjlt : j.val < ks.length := by omega
  have heq_piece : hegedusPiece C s π j = listPiece C s ks j.val := by
    ext c
    rw [mem_listPiece_iff hjlt, hegedusPiece, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    have hπ : ∀ i : Fin n, π i = ks[i.val]'(by omega) := fun _ ↦ rfl
    simp only [hπ]
    refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ h ⟨i, by omega⟩ hi, fun h i hi ↦ h i.val hi⟩
  rw [heq_piece]
  have hb_nat := hbound j.val hjlt
  have hmax_pos : (0 : ℝ) < max 2 ((j.val : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hmax_pos, mul_comm]
  have hcast : (max 2 ((j.val : ℝ) + 1)) * ((listPiece C s ks j.val).card : ℝ) =
      ((max 2 (j.val + 1) * (listPiece C s ks j.val).card : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast hb_nat

/-! ### Part 2: Iterated classical OIP decision tree (`OIP-PRA.tex:246-258`) -/

private theorem colorsToBlackRuns_replicate_black :
    ∀ b : ℕ, colorsToBlackRuns (List.replicate b .black) = [b]
  | 0 => colorsToBlackRuns_nil
  | b + 1 => by
    simp [List.replicate_succ, colorsToBlackRuns_cons_black, colorsToBlackRuns_replicate_black b]

private theorem colorsToBlackRuns_replicate_black_append_red (cs : List EdgeColor) :
    ∀ b : ℕ, colorsToBlackRuns (List.replicate b .black ++ (.red :: cs)) =
      b :: colorsToBlackRuns cs
  | 0 => by simp
  | b + 1 => by
    simp [List.replicate_succ, colorsToBlackRuns_cons_black,
      colorsToBlackRuns_replicate_black_append_red cs b]

/-- Assemble one stage of the OIP decision tree along greedy coordinate list `ks`. -/
private theorem buildStageChain {n : ℕ} (M₀ : ℕ) :
    ∀ (ks : List (Fin n)) (U : Finset (Fin n)) (C_cur : Finset (Cslib.BitString n))
      (s : Cslib.BitString n) (pref : ℕ),
      ks.Nodup →
      ks.length = U.card →
      (∀ k, k ∈ ks ↔ k ∈ U) →
      (∀ c₁ ∈ C_cur, ∀ c₂ ∈ C_cur, ∀ k ∉ U, c₁ k = c₂ k) →
      (∀ idx < ks.length, max 2 (pref + idx + 1) * (listPiece C_cur s ks idx).card ≤ M₀) →
      (∀ U' : Finset (Fin n), U'.card < U.card → ∀ C' : Finset (Cslib.BitString n),
        (∀ c₁ ∈ C', ∀ c₂ ∈ C', ∀ k ∉ U', c₁ k = c₂ k) →
        ∃ (t' : Cslib.DecisionTree (Fin n) (Cslib.BitString n)) (col' : GColoring t'),
          ComputesOn t' (C' : Set (Cslib.BitString n)) id ∧
          ∀ x ∈ C',
            t'.cost x ≤ U'.card ∧
            (∏ g ∈ Finset.range (redCount col' x), max 2 (blackRunLength col' x g + 1)) ≤
              C'.card) →
      ∃ (t : Cslib.DecisionTree (Fin n) (Cslib.BitString n)) (col : GColoring t),
        ComputesOn t (C_cur : Set (Cslib.BitString n)) id ∧
        ∀ x ∈ C_cur,
          ∃ (b₀ : ℕ) (tail : List EdgeColor),
            pathColors col x = List.replicate b₀ .black ++ tail ∧
            (tail = [] ∧ b₀ ≤ ks.length ∨
              ∃ (t' : Cslib.DecisionTree (Fin n) (Cslib.BitString n)) (col' : GColoring t')
                (C' : Finset (Cslib.BitString n)),
                tail = .red :: pathColors col' x ∧
                b₀ + 1 + t'.cost x ≤ ks.length ∧
                max 2 (pref + b₀ + 1) * C'.card ≤ M₀ ∧
                (∏ g ∈ Finset.range (redCount col' x), max 2 (blackRunLength col' x g + 1)) ≤
                  C'.card) := by
  intro ks
  induction ks with
  | nil =>
    intro U C_cur _s _pref _hnodup hlen _hmem hAgree _hbound _hOuter
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hlen.symm
    let y : Cslib.BitString n := if h : C_cur.Nonempty then h.choose else fun _ ↦ false
    let t : Cslib.DecisionTree (Fin n) (Cslib.BitString n) := .leaf y
    let col : GColoring t := ⟨fun v ↦ v.elim, fun v ↦ v.elim⟩
    refine ⟨t, col, ?_, fun x _hx ↦ ⟨0, [], rfl, Or.inl ⟨rfl, le_rfl⟩⟩⟩
    intro x hx
    have hne : C_cur.Nonempty := ⟨x, hx⟩
    have hy : y = hne.choose := by simp [y, hne]
    change y = x
    rw [hy]
    funext k
    exact hAgree hne.choose hne.choose_spec x hx k (by simp [hUempty])
  | cons k₀ ks' ih =>
    intro U C_cur s pref hnodup hlen hmem hAgree hbound hOuter
    obtain ⟨hk₀_not_mem, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hk₀U : k₀ ∈ U := (hmem k₀).mp List.mem_cons_self
    let U' := U.erase k₀
    have hU'_card : U'.card < U.card := Finset.card_erase_lt_of_mem hk₀U
    have hlen' : ks'.length = U'.card := by
      rw [Finset.card_erase_of_mem hk₀U, ← hlen, List.length_cons, Nat.add_sub_cancel]
    have hmem' : ∀ k, k ∈ ks' ↔ k ∈ U' := by
      intro k
      rw [Finset.mem_erase]
      rcases eq_or_ne k k₀ with rfl | hk
      · simp [hk₀_not_mem]
      · simpa [hk] using hmem k
    -- Mismatch (`.red`) subtree via outer IH:
    let C_mis := C_cur.filter fun c ↦ c k₀ ≠ s k₀
    have hAgree_mis : ∀ c₁ ∈ C_mis, ∀ c₂ ∈ C_mis, ∀ k ∉ U', c₁ k = c₂ k := by
      intro c₁ hc₁ c₂ hc₂ k hkU'
      rcases eq_or_ne k k₀ with rfl | hk
      · have h₁ : c₁ k ≠ s k := (Finset.mem_filter.mp hc₁).2
        have h₂ : c₂ k ≠ s k := (Finset.mem_filter.mp hc₂).2
        revert h₁ h₂
        cases c₁ k <;> cases c₂ k <;> cases s k <;> decide
      · have hkU : k ∉ U := fun h ↦ hkU' (Finset.mem_erase.mpr ⟨hk, h⟩)
        exact hAgree c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 k hkU
    obtain ⟨t_mis, col_mis, hcomp_mis, hprop_mis⟩ := hOuter U' hU'_card C_mis hAgree_mis
    -- Match (`.black`) subtree via inner IH on `ks'`:
    let C_mat := C_cur.filter fun c ↦ c k₀ = s k₀
    have hAgree_mat : ∀ c₁ ∈ C_mat, ∀ c₂ ∈ C_mat, ∀ k ∉ U', c₁ k = c₂ k := by
      intro c₁ hc₁ c₂ hc₂ k hkU'
      rcases eq_or_ne k k₀ with rfl | hk
      · exact ((Finset.mem_filter.mp hc₁).2).trans ((Finset.mem_filter.mp hc₂).2).symm
      · have hkU : k ∉ U := fun h ↦ hkU' (Finset.mem_erase.mpr ⟨hk, h⟩)
        exact hAgree c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 k hkU
    have hbound_mat : ∀ idx < ks'.length,
        max 2 (pref + 1 + idx + 1) * (listPiece C_mat s ks' idx).card ≤ M₀ := by
      intro idx hidx
      have heq_idx : pref + 1 + idx + 1 = pref + (idx + 1) + 1 := by omega
      rw [heq_idx]
      exact hbound (idx + 1) (Nat.succ_lt_succ hidx)
    obtain ⟨t_mat, col_mat, hcomp_mat, hprop_mat⟩ := ih U' C_mat s (pref + 1) hnodup' hlen' hmem'
      hAgree_mat hbound_mat (fun U'' hU'' ↦ hOuter U'' (lt_trans hU'' hU'_card))
    -- Glue `t_mis` and `t_mat` at query node `k₀` according to `s k₀`:
    cases hs0 : s k₀
    · -- `s k₀ = false`: `false` branch is `t_mat` (`.black`), `true` branch is `t_mis` (`.red`)
      let t : Cslib.DecisionTree (Fin n) (Cslib.BitString n) := .node k₀ t_mat t_mis
      let col : GColoring t :=
        { color := fun
            | none, q => if q == false then .black else .red
            | some (.inl v₀), q => col_mat.color v₀ q
            | some (.inr v₁), q => col_mis.color v₁ q
          existsUnique_black := fun
            | none => ⟨false, rfl, fun | false, _ => rfl | true, hq => nomatch hq⟩
            | some (.inl v₀) => col_mat.existsUnique_black v₀
            | some (.inr v₁) => col_mis.existsUnique_black v₁ }
      refine ⟨t, col, ?_, ?_⟩
      · intro x hx
        cases hxk : x k₀
        · have hx_mat : x ∈ C_mat := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          simpa [t, Cslib.DecisionTree.eval, hxk] using hcomp_mat x hx_mat
        · have hx_mis : x ∈ C_mis := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          simpa [t, Cslib.DecisionTree.eval, hxk] using hcomp_mis x hx_mis
      · intro x hx
        cases hxk : x k₀
        · have hx_mat : x ∈ C_mat := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          obtain ⟨b₀, tail, hpc, hrest⟩ := hprop_mat x hx_mat
          have hcol0 : col.color none false = .black := rfl
          have hcol_left : col.left = col_mat := rfl
          refine ⟨b₀ + 1, tail, ?_, ?_⟩
          · simp [t, hxk, hcol0, hcol_left, hpc, List.replicate_succ]
          · rcases hrest with ⟨ rfl, hb₀ ⟩ | ⟨ t', col', C', htail, hcost', hM₀', hprod' ⟩
            · exact Or.inl ⟨rfl, by simp; omega⟩
            · refine Or.inr ⟨t', col', C', htail, by simp; omega, ?_, hprod'⟩
              have heq_p : pref + (b₀ + 1) + 1 = pref + 1 + b₀ + 1 := by omega
              rwa [heq_p]
        · have hx_mis : x ∈ C_mis := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          obtain ⟨hcost_mis, hprod_mis⟩ := hprop_mis x hx_mis
          have hcol1 : col.color none true = .red := rfl
          have hcol_right : col.right = col_mis := rfl
          refine ⟨0, .red :: pathColors col_mis x, ?_, Or.inr ⟨t_mis, col_mis, C_mis, rfl, ?_, ?_,
            hprod_mis⟩⟩
          · simp [t, hxk, hcol1, hcol_right]
          · simp only [List.length_cons, zero_add]
            omega
          · have hb0 := hbound 0 (by simp)
            simpa [listPiece, C_mis, hs0] using hb0
    · -- `s k₀ = true`: `false` branch is `t_mis` (`.red`), `true` branch is `t_mat` (`.black`)
      let t : Cslib.DecisionTree (Fin n) (Cslib.BitString n) := .node k₀ t_mis t_mat
      let col : GColoring t :=
        { color := fun
            | none, q => if q == true then .black else .red
            | some (.inl v₀), q => col_mis.color v₀ q
            | some (.inr v₁), q => col_mat.color v₁ q
          existsUnique_black := fun
            | none => ⟨true, rfl, fun | false, hq => nomatch hq | true, _ => rfl⟩
            | some (.inl v₀) => col_mis.existsUnique_black v₀
            | some (.inr v₁) => col_mat.existsUnique_black v₁ }
      refine ⟨t, col, ?_, ?_⟩
      · intro x hx
        cases hxk : x k₀
        · have hx_mis : x ∈ C_mis := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          simpa [t, Cslib.DecisionTree.eval, hxk] using hcomp_mis x hx_mis
        · have hx_mat : x ∈ C_mat := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          simpa [t, Cslib.DecisionTree.eval, hxk] using hcomp_mat x hx_mat
      · intro x hx
        cases hxk : x k₀
        · have hx_mis : x ∈ C_mis := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          obtain ⟨hcost_mis, hprod_mis⟩ := hprop_mis x hx_mis
          have hcol0 : col.color none false = .red := rfl
          have hcol_left : col.left = col_mis := rfl
          refine ⟨0, .red :: pathColors col_mis x, ?_, Or.inr ⟨t_mis, col_mis, C_mis, rfl, ?_, ?_,
            hprod_mis⟩⟩
          · simp [t, hxk, hcol0, hcol_left]
          · simp only [List.length_cons, zero_add]
            omega
          · have hb0 := hbound 0 (by simp)
            simpa [listPiece, C_mis, hs0] using hb0
        · have hx_mat : x ∈ C_mat := Finset.mem_filter.mpr ⟨hx, by simp [hxk, hs0]⟩
          obtain ⟨b₀, tail, hpc, hrest⟩ := hprop_mat x hx_mat
          have hcol1 : col.color none true = .black := rfl
          have hcol_right : col.right = col_mat := rfl
          refine ⟨b₀ + 1, tail, ?_, ?_⟩
          · simp [t, hxk, hcol1, hcol_right, hpc, List.replicate_succ]
          · rcases hrest with ⟨ rfl, hb₀ ⟩ | ⟨ t', col', C', htail, hcost', hM₀', hprod' ⟩
            · exact Or.inl ⟨rfl, by simp; omega⟩
            · refine Or.inr ⟨t', col', C', htail, by simp; omega, ?_, hprod'⟩
              have heq_p : pref + (b₀ + 1) + 1 = pref + 1 + b₀ + 1 := by omega
              rwa [heq_p]

/-- Iterated greedy classical decision tree and G-coloring for OIP (`OIP-PRA.tex:246-258`). -/
private theorem exists_oip_tree {n : ℕ} (U : Finset (Fin n)) (C : Finset (Cslib.BitString n))
    (hAgree : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ k ∉ U, c₁ k = c₂ k) :
    ∃ (t : Cslib.DecisionTree (Fin n) (Cslib.BitString n)) (col : GColoring t),
      ComputesOn t (C : Set (Cslib.BitString n)) id ∧
      ∀ x ∈ C,
        t.cost x ≤ U.card ∧
        (∏ g ∈ Finset.range (redCount col x), max 2 (blackRunLength col x g + 1)) ≤ C.card := by
  induction hm : U.card using Nat.strong_induction_on generalizing U C with
  | ind m ih =>
    by_cases hbase : C.card ≤ 1 ∨ m = 0
    · let y : Cslib.BitString n := if h : C.Nonempty then h.choose else fun _ ↦ false
      let t : Cslib.DecisionTree (Fin n) (Cslib.BitString n) := .leaf y
      let col : GColoring t := ⟨fun v ↦ v.elim, fun v ↦ v.elim⟩
      refine ⟨t, col, ?_, ?_⟩
      · intro x hx
        have hne : C.Nonempty := ⟨x, hx⟩
        have hy : y = hne.choose := by simp [y, hne]
        change y = x
        rw [hy]
        rcases hbase with hC1 | hm0
        · exact Finset.card_le_one.mp hC1 hne.choose hne.choose_spec x hx
        · have hU0 : U = ∅ := Finset.card_eq_zero.mp (hm.trans hm0)
          funext k
          exact hAgree hne.choose hne.choose_spec x hx k (by simp [hU0])
      · intro x hx
        have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
        simp [t, col, hpos]
    · obtain ⟨ks, s, hnodup, hlen, hmem, _hmin, hbound⟩ := exists_hegedus_list U C
      obtain ⟨t, col, hcomp, hchain⟩ := buildStageChain C.card ks U C s 0 hnodup hlen hmem hAgree
        (fun idx hidx ↦ by simpa using hbound idx hidx)
        (fun U' hU' C' hAg' ↦ ih U'.card (hm ▸ hU') U' C' hAg' rfl)
      refine ⟨t, col, hcomp, fun x hx ↦ ?_⟩
      obtain ⟨b₀, tail, hpc, hrest⟩ := hchain x hx
      have hposC : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
      rcases hrest with ⟨rfl, hb₀⟩ | ⟨t', col', C', htail, hcost', hM₀', hprod'⟩
      · simp only [List.append_nil] at hpc
        have hcost : t.cost x ≤ m := by
          rw [← hm, ← length_pathColors col x, hpc, List.length_replicate, ← hlen]
          exact hb₀
        have hred0 : redCount col x = 0 :=
          redCount_eq_zero_of_pathColors_replicate_black col x hpc
        rw [hred0]
        exact ⟨hcost, by simpa using hposC⟩
      · rw [htail] at hpc
        have hcost : t.cost x ≤ m := by
          rw [← hm, ← length_pathColors col x, hpc, List.length_append, List.length_replicate,
            List.length_cons, length_pathColors col' x, ← hlen]
          omega
        have hbr : blackRuns col x = b₀ :: blackRuns col' x := by
          rw [blackRuns_of_pathColors_eq col x hpc, colorsToBlackRuns_replicate_black_append_red]
          rfl
        have hred : redCount col x = redCount col' x + 1 := by
          have hl := length_blackRuns col x
          rw [hbr, List.length_cons, length_blackRuns] at hl
          omega
        rw [hred, Finset.prod_range_succ']
        obtain ⟨h0, hsucc⟩ := blackRunLength_of_blackRuns_eq_cons col col' x hbr
        simp_rw [h0, hsucc]
        have hmul_le : (∏ k ∈ Finset.range (redCount col' x),
            max 2 (blackRunLength col' x k + 1)) * max 2 (b₀ + 1) ≤ C.card := by
          rw [mul_comm]
          exact (Nat.mul_le_mul_left _ hprod').trans (by simpa using hM₀')
        exact ⟨hcost, hmul_le⟩

/-! ### Part 3: Kothari's optimization bound (`OIP-PRA.tex:252-263`) and Theorem 1 -/

private theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      nlinarith
    have h := Real.log_le_log (Real.exp_pos _) hexp_half
    rwa [Real.log_exp] at h
  · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by positivity) hexp1
    rwa [Real.log_exp] at h

/-- **Kothari's optimization bound** (`OIP-PRA.tex:252-263`): for `1 ≤ n < M ≤ 2 ^ n`, any
sequence of step lengths `p : ℕ → ℕ` over `Finset.range k` and tail `T_last : ℕ` satisfying
`∑_{g < k} p_g ≤ n`, `T_last ≤ n`, and `∏_{g < k} max 2 (p_g) ≤ M` satisfies
`∑_{g < k} √(p_g) + √(T_last) ≤ 8 * √(n * log M / (log (n / log M) + 1))`. -/
theorem kothari_opt_bound {n M k T_last : ℕ} {p : ℕ → ℕ}
    (hn : 1 ≤ n) (hnM : n < M) (hM2 : M ≤ 2 ^ n)
    (hsum : ∑ g ∈ Finset.range k, p g ≤ n) (hlast : T_last ≤ n)
    (hprod : ∏ g ∈ Finset.range k, max 2 (p g) ≤ M) :
    (∑ g ∈ Finset.range k, Real.sqrt (p g)) + Real.sqrt T_last ≤
      8 * Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1)) := by
  obtain ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds
  have hM_ge2 : 2 ≤ M := by omega
  set L : ℝ := Real.log M
  have hL_ge : (1 / 2 : ℝ) ≤ L :=
    hlog2_lo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2))
  have hL_pos : 0 < L := by linarith
  have hL_le_n : L ≤ n := by
    have hle2n : L ≤ Real.log ((2 : ℝ) ^ n) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hM2)
    rw [Real.log_pow] at hle2n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set u : ℝ := (n : ℝ) / L
  have hu_ge1 : 1 ≤ u := (one_le_div hL_pos).mpr hL_le_n
  have hu_pos : 0 < u := by linarith
  set D : ℝ := Real.log u + 1
  have hD_ge1 : 1 ≤ D := by
    have := Real.log_nonneg hu_ge1
    linarith
  have hD_pos : 0 < D := by linarith
  set Q : ℝ := Real.sqrt ((n : ℝ) * L / D)
  have hQ_nonneg : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ_sq : Q ^ 2 = (n : ℝ) * L / D := Real.sq_sqrt (by positivity)
  -- Log-product inequality `∑_{g < k} log(max 2 (p_g)) ≤ L`.
  have hlog_sum : ∑ g ∈ Finset.range k, Real.log (max 2 (p g : ℝ)) ≤ L := by
    have hpos_fac : ∀ g ∈ Finset.range k, (0 : ℝ) < max 2 (p g : ℝ) := fun _ _ ↦
      lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
    have hprod_pos : (0 : ℝ) < ∏ g ∈ Finset.range k, max 2 (p g : ℝ) :=
      Finset.prod_pos hpos_fac
    have hprod_real : (∏ g ∈ Finset.range k, max 2 (p g : ℝ)) ≤ (M : ℝ) := by
      have hcast : (∏ g ∈ Finset.range k, max 2 (p g : ℝ)) =
          ((∏ g ∈ Finset.range k, max 2 (p g) : ℕ) : ℝ) := by
        push_cast
        refine Finset.prod_congr rfl fun g _ ↦ ?_
        norm_cast
      rw [hcast]
      exact_mod_cast hprod
    rw [← Real.log_prod (fun g hg ↦ (hpos_fac g hg).ne')]
    exact Real.log_le_log hprod_pos hprod_real
  have hterm_nonneg : ∀ g, 0 ≤ Real.log (max 2 (p g : ℝ)) := fun g ↦ by
    have : (1 : ℝ) ≤ max 2 (p g : ℝ) := le_trans (by norm_num) (le_max_left 2 _)
    exact Real.log_nonneg this
  -- Split `Finset.range k` at `(p g : ℝ) < √u`.
  set S₁ := (Finset.range k).filter fun g ↦ (p g : ℝ) < Real.sqrt u
  set S₂ := (Finset.range k).filter fun g ↦ ¬ ((p g : ℝ) < Real.sqrt u)
  have hsplit : (∑ g ∈ Finset.range k, Real.sqrt (p g)) =
      (∑ g ∈ S₁, Real.sqrt (p g)) + ∑ g ∈ S₂, Real.sqrt (p g) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Bound on `S₁`: `∑_{g ∈ S₁} √(p_g) ≤ 3 * Q`.
  have hS₁_le : ∑ g ∈ S₁, Real.sqrt (p g) ≤ 3 * Q := by
    have hcard_S₁ : (S₁.card : ℝ) ≤ 2 * L := by
      have hsub : ∑ g ∈ S₁, (1 / 2 : ℝ) ≤ ∑ g ∈ Finset.range k, Real.log (max 2 (p g : ℝ)) := by
        calc
          ∑ g ∈ S₁, (1 / 2 : ℝ) ≤ ∑ g ∈ S₁, Real.log (max 2 (p g : ℝ)) :=
            Finset.sum_le_sum fun g _ ↦
              hlog2_lo.trans (Real.log_le_log (by norm_num) (le_max_left 2 _))
          _ ≤ ∑ g ∈ Finset.range k, Real.log (max 2 (p g : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun g _ _ ↦ hterm_nonneg g
      rw [Finset.sum_const, nsmul_eq_mul] at hsub
      linarith
    have hsum_S₁ : ∑ g ∈ S₁, Real.sqrt (p g) ≤ 2 * L * Real.sqrt (Real.sqrt u) := by
      calc
        ∑ g ∈ S₁, Real.sqrt (p g) ≤ ∑ _g ∈ S₁, Real.sqrt (Real.sqrt u) :=
          Finset.sum_le_sum fun g hg ↦ Real.sqrt_le_sqrt (Finset.mem_filter.mp hg).2.le
        _ = (S₁.card : ℝ) * Real.sqrt (Real.sqrt u) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * L * Real.sqrt (Real.sqrt u) :=
          mul_le_mul_of_nonneg_right hcard_S₁ (Real.sqrt_nonneg _)
    -- Show `D ≤ 2 * √u` via `z = √(√u)`, `log u = 4 log z ≤ 4(z - 1)`.
    set z : ℝ := Real.sqrt (Real.sqrt u)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
    have hz2 : z ^ 2 = Real.sqrt u := Real.sq_sqrt (Real.sqrt_nonneg u)
    have hz4 : z ^ 4 = u := by
      calc
        z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ = u := by rw [hz2, Real.sq_sqrt hu_pos.le]
    have hlog_z : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
    have hD_le_2sqrt : D ≤ 2 * Real.sqrt u := by
      have hlog_u : Real.log u = 4 * Real.log z := by
        rw [← hz4, Real.log_pow]
        ring
      have hquad : 0 ≤ 2 * (z - 1) ^ 2 + 1 := by positivity
      nlinarith [hz2, hlog_u, hlog_z, hquad]
    have hsq_S₁ : (2 * L * z) ^ 2 ≤ (3 * Q) ^ 2 := by
      have hn_eq : L * u = (n : ℝ) := mul_div_cancel₀ (n : ℝ) hL_pos.ne'
      have h1 : D * (4 * L ^ 2 * Real.sqrt u) ≤ D * (3 * Q) ^ 2 := by
        calc
          D * (4 * L ^ 2 * Real.sqrt u) = 4 * L ^ 2 * (D * Real.sqrt u) := by ring
          _ ≤ 4 * L ^ 2 * (2 * Real.sqrt u * Real.sqrt u) := by
            gcongr
          _ = 8 * L ^ 2 * (Real.sqrt u * Real.sqrt u) := by ring
          _ = 8 * L * (L * u) := by rw [Real.mul_self_sqrt hu_pos.le]; ring
          _ = 8 * ((n : ℝ) * L) := by rw [hn_eq]; ring
          _ ≤ 9 * ((n : ℝ) * L) := by linarith [mul_nonneg (Nat.cast_nonneg n) hL_pos.le]
          _ = D * (3 * Q) ^ 2 := by
            rw [mul_pow, hQ_sq]
            field_simp [hD_pos.ne']
            ring
      have h2 : (2 * L * z) ^ 2 = 4 * L ^ 2 * Real.sqrt u := by
        rw [mul_pow, mul_pow, hz2]
        ring
      rw [h2]
      exact le_of_mul_le_mul_left h1 hD_pos
    exact hsum_S₁.trans ((sq_le_sq₀ (by positivity) (by positivity)).mp hsq_S₁)
  -- Bound on `S₂`: `∑_{g ∈ S₂} √(p_g) ≤ 2 * Q`.
  have hS₂_le : ∑ g ∈ S₂, Real.sqrt (p g) ≤ 2 * Q := by
    have hcard_S₂ : (S₂.card : ℝ) ≤ 4 * L / D := by
      rw [le_div_iff₀ hD_pos, mul_comm]
      have h4log : ∀ g ∈ S₂, D ≤ 4 * Real.log (max 2 (p g : ℝ)) := by
        intro g hg
        have hp_ge : Real.sqrt u ≤ (p g : ℝ) := not_lt.mp (Finset.mem_filter.mp hg).2
        have h1 : 2 * Real.log 2 ≤ 2 * Real.log (max 2 (p g : ℝ)) := by
          gcongr
          exact le_max_left 2 _
        have h2 : Real.log u ≤ 2 * Real.log (max 2 (p g : ℝ)) := by
          have hlog_su : Real.log u = 2 * Real.log (Real.sqrt u) := by
            conv_lhs => rw [← Real.sq_sqrt hu_pos.le, Real.log_pow]
            ring
          rw [hlog_su]
          gcongr
          exact hp_ge.trans (le_max_right 2 _)
        linarith
      have hsum_D : D * (S₂.card : ℝ) ≤ 4 * L := by
        calc
          D * (S₂.card : ℝ) = ∑ _g ∈ S₂, D := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ g ∈ S₂, 4 * Real.log (max 2 (p g : ℝ)) := Finset.sum_le_sum h4log
          _ = 4 * ∑ g ∈ S₂, Real.log (max 2 (p g : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * ∑ g ∈ Finset.range k, Real.log (max 2 (p g : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun g _ _ ↦ hterm_nonneg g)
              (by norm_num)
          _ ≤ 4 * L := by linarith
      exact hsum_D
    have hcs := sq_sum_le_card_mul_sum_sq (s := S₂) (f := fun g ↦ Real.sqrt (p g))
    have hsum_p : ∑ g ∈ S₂, (Real.sqrt (p g)) ^ 2 ≤ (n : ℝ) := by
      calc
        ∑ g ∈ S₂, (Real.sqrt (p g)) ^ 2 = ∑ g ∈ S₂, (p g : ℝ) :=
          Finset.sum_congr rfl fun g _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
        _ ≤ ∑ g ∈ Finset.range k, (p g : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
        _ ≤ (n : ℝ) := by exact_mod_cast hsum
    have hsq_S₂ : (∑ g ∈ S₂, Real.sqrt (p g)) ^ 2 ≤ (2 * Q) ^ 2 := by
      calc
        (∑ g ∈ S₂, Real.sqrt (p g)) ^ 2 ≤ (S₂.card : ℝ) * ∑ g ∈ S₂, (Real.sqrt (p g)) ^ 2 := hcs
        _ ≤ (4 * L / D) * (n : ℝ) :=
          mul_le_mul hcard_S₂ hsum_p
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (2 * Q) ^ 2 := by rw [mul_pow, hQ_sq]; ring
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)).mp hsq_S₂
  -- Bound on `√T_last`: `√T_last ≤ √n ≤ 3 * Q` since `D ≤ 9 * L`.
  have hlast_le : Real.sqrt T_last ≤ 3 * Q := by
    have hu_le : u ≤ 2 * (M : ℝ) := by
      rw [le_iff_lt_or_eq]
      left
      rw [div_lt_iff₀ hL_pos]
      have hnM_real : (n : ℝ) < (M : ℝ) := by exact_mod_cast hnM
      nlinarith
    have hlog_u_le : Real.log u ≤ L + 1 := by
      calc
        Real.log u ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log hu_pos hu_le
        _ = Real.log 2 + Real.log M := Real.log_mul two_ne_zero (by positivity)
        _ ≤ L + 1 := by linarith
    have hD_le_9L : D ≤ 9 * L := by linarith
    have hsq_last : (Real.sqrt T_last) ^ 2 ≤ (3 * Q) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg T_last), mul_pow, hQ_sq, mul_div_assoc', le_div_iff₀ hD_pos]
      have hT_le_n : (T_last : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlast
      calc
        (T_last : ℝ) * D ≤ (n : ℝ) * D := mul_le_mul_of_nonneg_right hT_le_n hD_pos.le
        _ ≤ (n : ℝ) * (9 * L) := mul_le_mul_of_nonneg_left hD_le_9L (Nat.cast_nonneg n)
        _ = 3 ^ 2 * ((n : ℝ) * L) := by ring
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq_last
  rw [hsplit]
  linarith

/-- Universal constant `256000` in the quantum query upper bound of Theorem 1 (`OIP-PRA.tex:89`). -/
def oipConstant : ℝ := 16 * gColorWalkConstant

theorem oipConstant_pos : 0 < oipConstant := by
  unfold oipConstant
  linarith [gColorWalkConstant_pos]

/-- **Theorem 1** (``, `OIP-PRA.tex:88-90`): given a set `C ⊆ {0, 1}^n` of
cardinality `|C| = M` with `0 < n` and `n < M ≤ 2 ^ n`, the bounded-error quantum query complexity
of identifying `x ∈ C` is at most `oipConstant * √(n * log M / (log (n / log M) + 1))`. -/
theorem thm_OIP {n M : ℕ} (hn : 0 < n) (C : Finset (Cslib.BitString n))
    (hcard : C.card = M) (hnM : n < M) (hM2 : M ≤ 2 ^ n) :
    (quantumQueryComplexity (C : Set (Cslib.BitString n)) id : ℝ) ≤
      oipConstant * Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1)) := by
  obtain ⟨t, col, hcomp, htree⟩ :=
    exists_oip_tree (Finset.univ : Finset (Fin n)) C
      (fun _ _ _ _ k hk ↦ False.elim (hk (Finset.mem_univ k)))
  set K_opt : ℝ := Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1))
  have hshifted_le : ∀ x ∈ (C : Set (Cslib.BitString n)), shiftedGColorCost col x ≤ 8 * K_opt := by
    intro x hx
    obtain ⟨hcost, hprod⟩ := htree x hx
    simp only [Finset.card_univ, Fintype.card_fin, hcard] at hcost hprod
    have hcost_eq := redCount_add_sum_blackRuns col x
    have hlist_sum : ∀ l : List ℕ, l.sum = ∑ g ∈ Finset.range l.length, l.getD g 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ih]
        simp [add_comm]
    have hruns_sum : (blackRuns col x).sum =
        (∑ g ∈ Finset.range (redCount col x), blackRunLength col x g) +
          blackRunLength col x (redCount col x) := by
      rw [hlist_sum (blackRuns col x), length_blackRuns, Finset.sum_range_succ]
      rfl
    have hp_sum_eq : (∑ g ∈ Finset.range (redCount col x), (blackRunLength col x g + 1)) +
        blackRunLength col x (redCount col x) = t.cost x := by
      have h1 : ∑ g ∈ Finset.range (redCount col x), (blackRunLength col x g + 1) =
          (∑ g ∈ Finset.range (redCount col x), blackRunLength col x g) + redCount col x := by
        simp [Finset.sum_add_distrib]
      omega
    have hsum_p : ∑ g ∈ Finset.range (redCount col x), (blackRunLength col x g + 1) ≤ n := by
      omega
    have hlast_le : blackRunLength col x (redCount col x) ≤ n := by
      omega
    have hkoth := kothari_opt_bound hn hnM hM2 hsum_p hlast_le hprod
    have hcast_eq : shiftedGColorCost col x =
        (∑ g ∈ Finset.range (redCount col x), Real.sqrt ((blackRunLength col x g + 1 : ℕ) : ℝ)) +
          Real.sqrt (blackRunLength col x (redCount col x)) :=
      shiftedGColorCost_eq_sum_nat_succ col x
    rw [hcast_eq]
    exact hkoth
  have hthm2 := thm_binaryClassical2quantumW_shifted hn t col (C : Set (Cslib.BitString n)) id hcomp
    (by positivity) hshifted_le
  calc
    (quantumQueryComplexity (C : Set (Cslib.BitString n)) id : ℝ)
        ≤ (2 * gColorWalkConstant) * (8 * K_opt) := hthm2
    _ = oipConstant * K_opt := by unfold oipConstant; ring

/-- Worst-case OIP formulation of **Theorem 1** (`Q(OIP(M, n))`, `OIP-PRA.tex:73-76, 88-90`):
for `0 < n` and `n < M ≤ 2 ^ n`,
`oipQueryComplexity M n ≤ oipConstant * √(n * log M / (log (n / log M) + 1))`. -/
theorem thm_OIP_worstCase {n M : ℕ} (hn : 0 < n) (hnM : n < M) (hM2 : M ≤ 2 ^ n) :
    (oipQueryComplexity M n : ℝ) ≤
      oipConstant * Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1)) := by
  set B_real : ℝ :=
    oipConstant * Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1))
  have hB0 : 0 ≤ B_real := mul_nonneg oipConstant_pos.le (Real.sqrt_nonneg _)
  let q := Nat.floor B_real
  have hle_q : oipQueryComplexity M n ≤ q := by
    refine oipQueryComplexity_le_of_forall fun C hcard ↦ ?_
    rw [← quantumQueryComplexity_le_iff hn]
    have hC := thm_OIP hn C hcard hnM hM2
    exact Nat.le_floor hC
  exact (Nat.cast_le.mpr hle_q).trans (Nat.floor_le hB0)

/-! ### Part 4: Worked Section 3 example (`OIP-PRA.tex:267`, Fig. 3) non-vacuity witness -/

private def sec3Vec (k : Fin 5) : Cslib.BitString 4 :=
  fun i ↦ decide (4 - k.val ≤ i.val)

/-- Non-degenerate joint-hypothesis non-vacuity witness for **Theorem 1** (`thm_OIP`) on the
worked example `C = {0000, 0001, 0011, 0111, 1111}` (`n = 4`, `M = 5`, `OIP-PRA.tex:267`,
Fig. 3). -/
theorem nonvacuity_thm_OIP :
    ∃ (n M : ℕ) (C : Finset (Cslib.BitString n)),
      0 < n ∧ C.card = M ∧ n < M ∧ M ≤ 2 ^ n ∧
      (quantumQueryComplexity (C : Set (Cslib.BitString n)) id : ℝ) ≤
        oipConstant * Real.sqrt ((n : ℝ) * Real.log M / (Real.log ((n : ℝ) / Real.log M) + 1)) := by
  have hinj : Function.Injective sec3Vec := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    apply Fin.ext
    dsimp only
    have hval (i : Fin 4) : decide (4 - a ≤ i.val) = decide (4 - b ≤ i.val) :=
      congrFun hab i
    have h0 := hval ⟨0, by omega⟩
    have h1 := hval ⟨1, by omega⟩
    have h2 := hval ⟨2, by omega⟩
    have h3 := hval ⟨3, by omega⟩
    simp at h0 h1 h2 h3
    omega
  let C : Finset (Cslib.BitString 4) := Finset.univ.map ⟨sec3Vec, hinj⟩
  have hcard : C.card = 5 := by simp [C]
  refine ⟨4, 5, C, by omega, hcard, by omega, by omega, ?_⟩
  exact thm_OIP (by omega) C hcard (by omega) (by omega)

end Papers.arxiv_2109_03902
