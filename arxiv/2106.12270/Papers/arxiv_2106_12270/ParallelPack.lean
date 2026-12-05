module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Peter Lehmann, Lorenz
   Hübschle-Schneider, Peter Sanders, "Weighted Random Sampling on GPUs", arXiv:2106.12270,
   https://arxiv.org/abs/2106.12270. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12270.AliasTable
public import Papers.arxiv_2106_12270.PartialParySearch
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parallel PSA Prefix-Sum Splitting and Independent Section Packing

This module formalizes the light/heavy partition, prefix-sum splitting, and parallel section
packing of the PSA algorithm from Sections 2.2 and 4.2 of Lehmann, Hübschle-Schneider, and Sanders,
*Weighted Random Sampling on GPUs* (`arXiv:2106.12270`, `main.tex:124, 167–178, 213`).

## Main definitions

- `Papers.arxiv_2106_12270.LightHeavyPartition`: partition of `Fin N` into light (`w_i ≤ W / N`)
  and heavy (`w_i > W / N`) arrays with prefix sums via `TauCeti.prefixSum`.
- `Papers.arxiv_2106_12270.PackState` and `Papers.arxiv_2106_12270.IsValidSplit`: the PSA
  packing state `(i, j, w)` and unique balanced split characterization at step `k`.
- `Papers.arxiv_2106_12270.psaSplitBySearch`: binary-search split computation on the strictly
  increasing prefix-sum balance function `j ↦ P_L(k - j) + P_H(j)` (`main.tex:124, 167`).
- `Papers.arxiv_2106_12270.psaPackFrom` and `Papers.arxiv_2106_12270.parallelPack`: section-wise
  parallel PSA packing (`main.tex:124, 171`).

## Main results

- `Papers.arxiv_2106_12270.LightHeavyPartition.splitWeightSum_strictMono`: strict monotonicity of
  the prefix-sum split objective in the heavy-item count `j`.
- `Papers.arxiv_2106_12270.IsValidSplit.unique` and
  `Papers.arxiv_2106_12270.psaSplitBySearch_eq_psaStateAfter`: uniqueness of valid splits and
  exact agreement between binary-search splitting and sequential PSA state.
- `Papers.arxiv_2106_12270.parallelPack_valid`: independent parallel packing across arbitrary
  split boundaries yields a valid alias table representing `w`.
- `Papers.arxiv_2106_12270.split_sections_overlapping_output_indices`: constructive witness for
  Footnote 1 (`main.tex:213`) showing adjacent split sections can write overlapping output index
  ranges.
-/

public section

namespace Papers.arxiv_2106_12270

/-! ### Light/heavy array partition and `TauCeti.prefixSum` balance -/

/-- Partition of the `N` items into indexed arrays `light` (`w_i ≤ W / N`) and `heavy`
(`w_i > W / N`), corresponding to the `l` and `h` arrays of PSA (`main.tex:124, 173–178`). -/
@[ext]
structure LightHeavyPartition {N : ℕ} (w : Fin N → ℝ) where
  /-- Number of light items (`w_i ≤ W / N`). -/
  numLight : ℕ
  /-- Number of heavy items (`w_i > W / N`). -/
  numHeavy : ℕ
  /-- Array `l` of light item indices. -/
  light : Fin numLight → Fin N
  /-- Array `h` of heavy item indices. -/
  heavy : Fin numHeavy → Fin N
  /-- Every light item satisfies `0 ≤ w_i ≤ W / N`. -/
  light_bounds : ∀ i, 0 ≤ w (light i) ∧ w (light i) ≤ avgWeight w
  /-- Every heavy item satisfies `W / N < w_j`. -/
  heavy_gt : ∀ j, avgWeight w < w (heavy j)
  /-- `light` and `heavy` together form a bijection `Fin numLight ⊕ Fin numHeavy ≃ Fin N`. -/
  bijective : Function.Bijective (Sum.elim light heavy)

/-- The counts of light and heavy items sum to `N`. -/
theorem LightHeavyPartition.card_eq {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    P.numLight + P.numHeavy = N := by
  have hcard := Fintype.card_of_bijective P.bijective
  simpa only [Fintype.card_sum, Fintype.card_fin] using hcard

/-- Every item index `x : Fin N` comes from either `P.light` or `P.heavy`. -/
theorem LightHeavyPartition.cases_fin {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (x : Fin N) :
    (∃ r : Fin P.numLight, P.light r = x) ∨ (∃ r : Fin P.numHeavy, P.heavy r = x) := by
  obtain ⟨s, hs⟩ := P.bijective.2 x
  cases s with
  | inl r => exact Or.inl ⟨r, hs⟩
  | inr r => exact Or.inr ⟨r, hs⟩

/-- Injectivity of the light array. -/
theorem LightHeavyPartition.light_injective {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    Function.Injective P.light := fun i₁ i₂ h ↦ by
  have := P.bijective.1 (a₁ := Sum.inl i₁) (a₂ := Sum.inl i₂) h
  cases this; rfl

/-- Injectivity of the heavy array. -/
theorem LightHeavyPartition.heavy_injective {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    Function.Injective P.heavy := fun j₁ j₂ h ↦ by
  have := P.bijective.1 (a₁ := Sum.inr j₁) (a₂ := Sum.inr j₂) h
  cases this; rfl

/-- Disjointness of light and heavy item indices. -/
theorem LightHeavyPartition.light_ne_heavy {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (i : Fin P.numLight) (j : Fin P.numHeavy) : P.light i ≠ P.heavy j := fun h ↦ by
  have := P.bijective.1 (a₁ := Sum.inl i) (a₂ := Sum.inr j) h
  cases this

/-- Prefix sum `P_L(k) = ∑_{r < k} w(l_r)` of light item weights using `TauCeti.prefixSum`. -/
noncomputable def LightHeavyPartition.lightPrefix {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (k : ℕ) : ℝ :=
  TauCeti.prefixSum k (fun i ↦ w (P.light i))

/-- Prefix sum `P_H(j) = ∑_{r < j} w(h_r)` of heavy item weights using `TauCeti.prefixSum`. -/
noncomputable def LightHeavyPartition.heavyPrefix {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (j : ℕ) : ℝ :=
  TauCeti.prefixSum j (fun r ↦ w (P.heavy r))

/-- `lightPrefix 0 = 0`. -/
theorem LightHeavyPartition.lightPrefix_zero {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    P.lightPrefix 0 = 0 :=
  TauCeti.prefixSum_zero _

/-- `heavyPrefix 0 = 0`. -/
theorem LightHeavyPartition.heavyPrefix_zero {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    P.heavyPrefix 0 = 0 :=
  TauCeti.prefixSum_zero _

/-- Recurrence for `lightPrefix`. -/
theorem LightHeavyPartition.lightPrefix_succ {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {k : ℕ} (hk : k < P.numLight) :
    P.lightPrefix (k + 1) = P.lightPrefix k + w (P.light ⟨k, hk⟩) :=
  TauCeti.prefixSum_succ hk _

/-- Recurrence for `heavyPrefix`. -/
theorem LightHeavyPartition.heavyPrefix_succ {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {j : ℕ} (hj : j < P.numHeavy) :
    P.heavyPrefix (j + 1) = P.heavyPrefix j + w (P.heavy ⟨j, hj⟩) :=
  TauCeti.prefixSum_succ hj _

/-- Full sums of `light` and `heavy` weights recover `totalWeight w`. -/
theorem LightHeavyPartition.totalWeight_eq {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    P.lightPrefix P.numLight + P.heavyPrefix P.numHeavy = totalWeight w := by
  unfold LightHeavyPartition.lightPrefix LightHeavyPartition.heavyPrefix
  rw [totalWeight_eq_sum, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl]
  let e : Fin P.numLight ⊕ Fin P.numHeavy ≃ Fin N := Equiv.ofBijective _ P.bijective
  have hsum : (∑ x : Fin P.numLight ⊕ Fin P.numHeavy, w (e x)) = ∑ x : Fin N, w x :=
    Equiv.sum_comp e w
  rw [← hsum, Fintype.sum_sum_type]
  rfl

/-- Remaining light weights from `i` onwards sum to at most `(numLight - i) * avgWeight w`. -/
theorem LightHeavyPartition.lightSuffix_le {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {i : ℕ} (hi : i ≤ P.numLight) :
    P.lightPrefix P.numLight - P.lightPrefix i ≤ ((P.numLight - i : ℕ) : ℝ) * avgWeight w := by
  suffices ∀ m (hm : m ≤ P.numLight),
      P.lightPrefix P.numLight - P.lightPrefix (P.numLight - m) ≤ (m : ℝ) * avgWeight w by
    have h := this (P.numLight - i) (by omega)
    have hsub : P.numLight - (P.numLight - i) = i := by omega
    rwa [hsub] at h
  intro m hm
  induction m with
  | zero => simp
  | succ m ihm =>
    have hm' : m ≤ P.numLight := by omega
    have hlt : P.numLight - (m + 1) < P.numLight := by omega
    have hadd : P.numLight - (m + 1) + 1 = P.numLight - m := by omega
    have hs : P.lightPrefix (P.numLight - m) =
        P.lightPrefix (P.numLight - (m + 1)) + w (P.light ⟨P.numLight - (m + 1), hlt⟩) := by
      rw [← hadd]
      exact P.lightPrefix_succ hlt
    have hprev' := ihm hm'
    have hle := (P.light_bounds ⟨P.numLight - (m + 1), hlt⟩).2
    push_cast
    linarith

/-- Remaining heavy weights from `j` onwards strictly exceed `(numHeavy - j) * avgWeight w`
whenever `j < numHeavy`. -/
theorem LightHeavyPartition.heavySuffix_gt {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {j : ℕ} (hj : j < P.numHeavy) :
    ((P.numHeavy - j : ℕ) : ℝ) * avgWeight w < P.heavyPrefix P.numHeavy - P.heavyPrefix j := by
  suffices ∀ m (hm0 : 0 < m) (hm : m ≤ P.numHeavy),
      (m : ℝ) * avgWeight w < P.heavyPrefix P.numHeavy - P.heavyPrefix (P.numHeavy - m) by
    have h := this (P.numHeavy - j) (by omega) (by omega)
    have hsub : P.numHeavy - (P.numHeavy - j) = j := by omega
    rwa [hsub] at h
  intro m hm0 hm
  induction m with
  | zero => omega
  | succ m ihm =>
    have hlt : P.numHeavy - (m + 1) < P.numHeavy := by omega
    have hadd : P.numHeavy - (m + 1) + 1 = P.numHeavy - m := by omega
    have hs : P.heavyPrefix (P.numHeavy - m) =
        P.heavyPrefix (P.numHeavy - (m + 1)) + w (P.heavy ⟨P.numHeavy - (m + 1), hlt⟩) := by
      rw [← hadd]
      exact P.heavyPrefix_succ hlt
    have hgt := P.heavy_gt ⟨P.numHeavy - (m + 1), hlt⟩
    cases m with
    | zero =>
      simp only [Nat.sub_zero, zero_add, Nat.cast_one, one_mul] at hs ⊢
      linarith
    | succ m' =>
      have hprev := ihm (by omega) (by omega)
      push_cast at hprev ⊢
      linarith

/-- Whenever `0 < numHeavy`, there must be at least one light item (`0 < numLight`). -/
theorem LightHeavyPartition.numLight_pos_of_numHeavy_pos {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (hj : 0 < P.numHeavy) : 0 < P.numLight := by
  by_contra h0
  have hL0 : P.numLight = 0 := by omega
  have hcard := P.card_eq
  have hNpos : 0 < N := by omega
  have htot := P.totalWeight_eq
  have hP0 : P.lightPrefix P.numLight = 0 := by rw [hL0]; exact P.lightPrefix_zero
  have hgt := P.heavySuffix_gt hj
  rw [P.heavyPrefix_zero, sub_zero, Nat.sub_zero] at hgt
  have hNeq : P.numHeavy = N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (N : ℝ) * avgWeight w = totalWeight w := by
    rw [avgWeight_eq_div]; field_simp [hNne]
  rw [hNeq] at hgt htot
  linarith

/-- Every weight in a `LightHeavyPartition` is nonnegative. -/
theorem LightHeavyPartition.weight_nonneg {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (x : Fin N) : 0 ≤ w x := by
  rcases P.cases_fin x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact (P.light_bounds r).1
  · have hLpos : 0 < P.numLight :=
      P.numLight_pos_of_numHeavy_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
    exact le_trans (P.light_bounds ⟨0, hLpos⟩).1
      (le_trans (P.light_bounds ⟨0, hLpos⟩).2 (P.heavy_gt r).le)

/-- Every nonnegative weight vector `w : Fin N → ℝ` canonically yields a `LightHeavyPartition w`
(preserving input index order inside `light` and `heavy`). -/
noncomputable def LightHeavyPartition.ofWeights {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    LightHeavyPartition w := by
  let ls : List (Fin N) := (List.finRange N).filter fun i ↦ decide (w i ≤ avgWeight w)
  let hs : List (Fin N) := (List.finRange N).filter fun i ↦ decide (avgWeight w < w i)
  refine
    { numLight := ls.length
      numHeavy := hs.length
      light := fun i ↦ ls[i.val]'i.isLt
      heavy := fun j ↦ hs[j.val]'j.isLt
      light_bounds := fun i ↦ ?_
      heavy_gt := fun j ↦ ?_
      bijective := ?_ }
  · have hmem : ls[i.val]'i.isLt ∈ ls := List.getElem_mem i.isLt
    simp only [ls, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact ⟨hw _, hmem⟩
  · have hmem : hs[j.val]'j.isLt ∈ hs := List.getElem_mem j.isLt
    simp only [hs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  · have hndL : ls.Nodup := (List.nodup_finRange N).filter _
    have hndH : hs.Nodup := (List.nodup_finRange N).filter _
    constructor
    · intro a b hab
      cases a with
      | inl i₁ =>
        cases b with
        | inl i₂ =>
          simp only [Sum.elim_inl] at hab
          exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hndL).mp hab))
        | inr j₂ =>
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
          have h1 : ls[i₁.val]'i₁.isLt ∈ ls := List.getElem_mem i₁.isLt
          have h2 : hs[j₂.val]'j₂.isLt ∈ hs := List.getElem_mem j₂.isLt
          rw [hab] at h1
          simp only [ls, hs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at h1 h2
          linarith
      | inr j₁ =>
        cases b with
        | inl i₂ =>
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
          have h1 : hs[j₁.val]'j₁.isLt ∈ hs := List.getElem_mem j₁.isLt
          have h2 : ls[i₂.val]'i₂.isLt ∈ ls := List.getElem_mem i₂.isLt
          rw [hab] at h1
          simp only [ls, hs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            at h1 h2
          linarith
        | inr j₂ =>
          simp only [Sum.elim_inr] at hab
          exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hndH).mp hab))
    · intro x
      by_cases hle : w x ≤ avgWeight w
      · have hmem : x ∈ ls := by simp [ls, hle]
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        exact ⟨Sum.inl ⟨k, hk⟩, hget⟩
      · have hgt : avgWeight w < w x := lt_of_not_ge hle
        have hmem : x ∈ hs := by simp [hs, hgt]
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        exact ⟨Sum.inr ⟨k, hk⟩, hget⟩

/-! ### PSA split prefix-sum monotonicity and unique balanced splits (`main.tex:124, 167`) -/

/-- Prefix-sum weight `g_k(j) = P_L(k - j) + P_H(j)` of taking `j` heavy items and `k - j` light
items for split boundary `k` (`main.tex:124, 167`). -/
noncomputable def LightHeavyPartition.splitWeightSum {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (k j : ℕ) : ℝ :=
  P.lightPrefix (k - j) + P.heavyPrefix j

/-- On the feasible heavy-count range `k - numLight ≤ j ≤ min k numHeavy`, `splitWeightSum k j` is
strictly increasing in `j` (justifying binary and partial `p`-ary search for splits,
`main.tex:124, 132, 167`). -/
theorem LightHeavyPartition.splitWeightSum_strictMono {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k j₁ j₂ : ℕ}
    (hlo : k - P.numLight ≤ j₁) (hlt : j₁ < j₂) (hhi : j₂ ≤ min k P.numHeavy) :
    P.splitWeightSum k j₁ < P.splitWeightSum k j₂ := by
  have hstep : ∀ j, k - P.numLight ≤ j → j + 1 ≤ min k P.numHeavy →
      P.splitWeightSum k j < P.splitWeightSum k (j + 1) := by
    intro j hjlo hjhi
    have hjH : j < P.numHeavy := by omega
    have hjL : k - (j + 1) < P.numLight := by omega
    have hadd : k - (j + 1) + 1 = k - j := by omega
    have hL : P.lightPrefix (k - j) =
        P.lightPrefix (k - (j + 1)) + w (P.light ⟨k - (j + 1), hjL⟩) := by
      rw [← hadd]
      exact P.lightPrefix_succ hjL
    have hH : P.heavyPrefix (j + 1) = P.heavyPrefix j + w (P.heavy ⟨j, hjH⟩) :=
      P.heavyPrefix_succ hjH
    unfold LightHeavyPartition.splitWeightSum
    have h1 := (P.light_bounds ⟨k - (j + 1), hjL⟩).2
    have h2 := P.heavy_gt ⟨j, hjH⟩
    linarith
  have hd : ∀ d, j₁ + d + 1 ≤ min k P.numHeavy →
      P.splitWeightSum k j₁ < P.splitWeightSum k (j₁ + d + 1) := by
    intro d
    induction d with
    | zero => intro h; simpa using hstep j₁ hlo h
    | succ d ih =>
      intro h
      exact lt_trans (ih (by omega)) (hstep (j₁ + d + 1) (by omega) h)
  have hdiff : j₂ = j₁ + (j₂ - j₁ - 1) + 1 := by omega
  rw [hdiff]
  exact hd (j₂ - j₁ - 1) (by omega)

/-- State `(i, j, w)` of a PSA packing cursor (`main.tex:124, 197`): `lightIdx = i`, `heavyIdx = j`,
and `spill = w` is the remaining weight of heavy item `j` (or `0` when `j = numHeavy`). -/
@[ext]
structure PackState where
  /-- Next unprocessed light item index `i`. -/
  lightIdx : ℕ
  /-- Active heavy item index `j` (`numHeavy` once all heavy items are finished). -/
  heavyIdx : ℕ
  /-- Residual weight `w` of active heavy item `j` (`0` when `j = numHeavy`). -/
  spill : ℝ

/-- Characterization of the unique valid PSA split state at boundary `k` (`0 ≤ k ≤ N`). -/
structure IsValidSplit {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (k : ℕ) (st : PackState) : Prop where
  /-- Consumed light and heavy counts sum to `k`. -/
  sum_eq : st.lightIdx + st.heavyIdx = k
  /-- Light cursor is in bounds. -/
  light_le : st.lightIdx ≤ P.numLight
  /-- Heavy cursor is in bounds. -/
  heavy_le : st.heavyIdx ≤ P.numHeavy
  /-- Balance and bracket invariants while an active heavy item remains (`j < numHeavy`). -/
  heavy_lt_spec : ∀ hj : st.heavyIdx < P.numHeavy,
    st.spill = P.lightPrefix st.lightIdx + P.heavyPrefix (st.heavyIdx + 1) -
      (k : ℝ) * avgWeight w ∧
    0 < st.spill ∧
    st.spill ≤ w (P.heavy ⟨st.heavyIdx, hj⟩) ∧
    ∀ hi : 0 < st.lightIdx, w (P.light ⟨st.lightIdx - 1, by omega⟩) < st.spill
  /-- Exact balance once all heavy items have been processed (`j = numHeavy`). -/
  heavy_eq_spec : st.heavyIdx = P.numHeavy →
    st.spill = 0 ∧ P.lightPrefix st.lightIdx + P.heavyPrefix P.numHeavy = (k : ℝ) * avgWeight w

/-- Uniqueness of the balanced PSA split state at every boundary `k ≤ N` (`main.tex:124`). -/
theorem IsValidSplit.unique {N : ℕ} {w : Fin N → ℝ} {P : LightHeavyPartition w}
    {k : ℕ} {st₁ st₂ : PackState}
    (h₁ : IsValidSplit P k st₁) (h₂ : IsValidSplit P k st₂) : st₁ = st₂ := by
  have hj_le : ∀ s₁ s₂ : PackState, IsValidSplit P k s₁ → IsValidSplit P k s₂ →
      s₁.heavyIdx ≤ s₂.heavyIdx → s₁.heavyIdx = s₂.heavyIdx := by
    intro s₁ s₂ hs₁ hs₂ hle
    have hsum1 := hs₁.sum_eq
    have hL1 := hs₁.light_le
    have hH1 := hs₁.heavy_le
    have hsum2 := hs₂.sum_eq
    have hL2 := hs₂.light_le
    have hH2 := hs₂.heavy_le
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exfalso
      have hj₁ : s₁.heavyIdx < P.numHeavy := by omega
      have hi₁_pos : 0 < s₁.lightIdx := by omega
      obtain ⟨hsp₁, _, _, hltL₁⟩ := hs₁.heavy_lt_spec hj₁
      have hL_pred : P.lightPrefix s₁.lightIdx =
          P.lightPrefix (s₁.lightIdx - 1) + w (P.light ⟨s₁.lightIdx - 1, by omega⟩) := by
        have hadd : s₁.lightIdx - 1 + 1 = s₁.lightIdx := by omega
        have hltL : s₁.lightIdx - 1 < P.numLight := by omega
        conv_lhs => rw [← hadd]
        exact P.lightPrefix_succ hltL
      have hgt_k : (k : ℝ) * avgWeight w < P.splitWeightSum k (s₁.heavyIdx + 1) := by
        have hsub : k - (s₁.heavyIdx + 1) = s₁.lightIdx - 1 := by omega
        unfold LightHeavyPartition.splitWeightSum
        rw [hsub]
        have hlt_l := hltL₁ hi₁_pos
        linarith
      have hle_k : P.splitWeightSum k s₂.heavyIdx ≤ (k : ℝ) * avgWeight w := by
        have hsub : k - s₂.heavyIdx = s₂.lightIdx := by omega
        unfold LightHeavyPartition.splitWeightSum
        rw [hsub]
        rcases lt_or_eq_of_le hH2 with hj₂ | hj₂
        · obtain ⟨hsp₂, _, hleH₂, _⟩ := hs₂.heavy_lt_spec hj₂
          have hH := P.heavyPrefix_succ hj₂
          linarith
        · obtain ⟨_, heq₂⟩ := hs₂.heavy_eq_spec hj₂
          rw [hj₂]
          linarith
      rcases eq_or_lt_of_le (show s₁.heavyIdx + 1 ≤ s₂.heavyIdx by omega) with heq' | hlt'
      · rw [heq'] at hgt_k; linarith
      · have hmono := P.splitWeightSum_strictMono (k := k) (j₁ := s₁.heavyIdx + 1)
          (j₂ := s₂.heavyIdx) (by omega) hlt' (by omega)
        linarith
  have hj_eq : st₁.heavyIdx = st₂.heavyIdx := by
    rcases le_total st₁.heavyIdx st₂.heavyIdx with h | h
    · exact hj_le st₁ st₂ h₁ h₂ h
    · exact (hj_le st₂ st₁ h₂ h₁ h).symm
  have hsum1 := h₁.sum_eq
  have hsum2 := h₂.sum_eq
  have hi_eq : st₁.lightIdx = st₂.lightIdx := by omega
  have hsp_eq : st₁.spill = st₂.spill := by
    rcases lt_or_eq_of_le h₁.heavy_le with hj₁ | hj₁
    · have hj₂ : st₂.heavyIdx < P.numHeavy := hj_eq ▸ hj₁
      rw [(h₁.heavy_lt_spec hj₁).1, (h₂.heavy_lt_spec hj₂).1, hi_eq, hj_eq]
    · have hj₂ : st₂.heavyIdx = P.numHeavy := hj_eq ▸ hj₁
      rw [(h₁.heavy_eq_spec hj₁).1, (h₂.heavy_eq_spec hj₂).1]
  exact PackState.ext hi_eq hj_eq hsp_eq

/-! ### PSA packing step, section writes, and sequential validity -/

/-- Initial PSA packing state at `k = 0`. -/
noncomputable def psaInitState {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) : PackState :=
  if hj : 0 < P.numHeavy then
    ⟨0, 0, w (P.heavy ⟨0, hj⟩)⟩
  else
    ⟨0, 0, 0⟩

/-- Initial light index is `0`. -/
theorem psaInitState_lightIdx {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    (psaInitState P).lightIdx = 0 := by
  unfold psaInitState; split_ifs <;> rfl

/-- Initial heavy index is `0`. -/
theorem psaInitState_heavyIdx {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    (psaInitState P).heavyIdx = 0 := by
  unfold psaInitState; split_ifs <;> rfl

/-- `psaInitState P` is the valid split at `k = 0`. -/
theorem psaInitState_isValidSplit {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    IsValidSplit P 0 (psaInitState P) := by
  unfold psaInitState
  split_ifs with hj
  · refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun hj' ↦ ?_, fun h0 ↦ by simp at h0; omega⟩
    have hL0 : P.lightPrefix 0 = 0 := P.lightPrefix_zero
    have hH1 : P.heavyPrefix 1 = w (P.heavy ⟨0, hj⟩) := by
      rw [P.heavyPrefix_succ hj, P.heavyPrefix_zero, zero_add]
    have havg0 : 0 ≤ avgWeight w := avgWeight_nonneg P.weight_nonneg
    refine ⟨by simp [hL0, hH1], lt_of_le_of_lt havg0 (P.heavy_gt ⟨0, hj⟩), le_rfl,
      fun hi ↦ by simp at hi⟩
  · have hH0 : P.numHeavy = 0 := by omega
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun hj' ↦ by simp at hj'; omega, fun _ ↦ ?_⟩
    exact ⟨rfl, by simp [P.lightPrefix_zero, hH0, P.heavyPrefix_zero]⟩

/-- Single step of the PSA packing loop (`main.tex:124, 204–208`), returning the next `PackState`
and an optional `(rowIdx, weight, aliasIdx)` write. -/
noncomputable def psaStepWrite {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) : PackState × Option (Fin N × ℝ × Fin N) :=
  if hj : st.heavyIdx < P.numHeavy then
    let hCur := P.heavy ⟨st.heavyIdx, hj⟩
    if st.spill ≤ avgWeight w then
      if hj1 : st.heavyIdx + 1 < P.numHeavy then
        let hNext := P.heavy ⟨st.heavyIdx + 1, hj1⟩
        (⟨st.lightIdx, st.heavyIdx + 1, w hNext - (avgWeight w - st.spill)⟩,
          some (hCur, st.spill, hNext))
      else
        (⟨st.lightIdx, st.heavyIdx + 1, 0⟩, some (hCur, avgWeight w, hCur))
    else if hi : st.lightIdx < P.numLight then
      let lCur := P.light ⟨st.lightIdx, hi⟩
      (⟨st.lightIdx + 1, st.heavyIdx, st.spill - (avgWeight w - w lCur)⟩,
        some (lCur, w lCur, hCur))
    else
      (st, none)
  else if hi : st.lightIdx < P.numLight then
    let lCur := P.light ⟨st.lightIdx, hi⟩
    (⟨st.lightIdx + 1, st.heavyIdx, 0⟩, some (lCur, avgWeight w, lCur))
  else
    (st, none)

/-- Apply one optional row write to an alias table. -/
def applyOptWrite {N : ℕ} (T : AliasTable N) : Option (Fin N × ℝ × Fin N) → AliasTable N
  | none => T
  | some (row, wt, al) => ⟨Function.update T.weight row wt, Function.update T.aliasIdx row al⟩

/-- Apply a list of row writes to an alias table in order. -/
def applyWrites {N : ℕ} (writes : List (Fin N × ℝ × Fin N)) (T : AliasTable N) : AliasTable N :=
  writes.foldl (fun acc wr ↦ applyOptWrite acc (some wr)) T

/-- Advance the PSA packing state by `steps` iterations. -/
noncomputable def psaStateAfter {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    PackState → ℕ → PackState
  | st, 0 => st
  | st, n + 1 => psaStateAfter P (psaStepWrite P st).1 n

/-- Collect the list of row writes emitted by `steps` iterations of PSA starting at `st`. -/
noncomputable def psaSectionWrites {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w) :
    PackState → ℕ → List (Fin N × ℝ × Fin N)
  | _, 0 => []
  | st, n + 1 =>
    let r := psaStepWrite P st
    match r.2 with
    | none => psaSectionWrites P r.1 n
    | some wr => wr :: psaSectionWrites P r.1 n

/-- Run `steps` iterations of the PSA packing loop starting from `(st, T)`. -/
noncomputable def psaPackFrom {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (steps : ℕ) (T : AliasTable N) : PackState × AliasTable N :=
  (psaStateAfter P st steps, applyWrites (psaSectionWrites P st steps) T)

/-- Composition law for `psaStateAfter`. -/
theorem psaStateAfter_add {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (n₁ n₂ : ℕ) :
    psaStateAfter P st (n₁ + n₂) = psaStateAfter P (psaStateAfter P st n₁) n₂ := by
  induction n₁ generalizing st with
  | zero => simp [psaStateAfter]
  | succ n₁ ih =>
    rw [Nat.succ_add, psaStateAfter, psaStateAfter]
    exact ih (psaStepWrite P st).1

/-- Composition law for `psaSectionWrites`. -/
theorem psaSectionWrites_add {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (n₁ n₂ : ℕ) :
    psaSectionWrites P st (n₁ + n₂) =
      psaSectionWrites P st n₁ ++ psaSectionWrites P (psaStateAfter P st n₁) n₂ := by
  induction n₁ generalizing st with
  | zero => simp [psaSectionWrites, psaStateAfter]
  | succ n₁ ih =>
    rw [Nat.succ_add, psaSectionWrites, psaSectionWrites, psaStateAfter]
    cases h : (psaStepWrite P st).2 with
    | none => exact ih (psaStepWrite P st).1
    | some wr => simp [ih (psaStepWrite P st).1]

/-- Composition law for `applyWrites`. -/
theorem applyWrites_append {N : ℕ} (ws₁ ws₂ : List (Fin N × ℝ × Fin N)) (T : AliasTable N) :
    applyWrites (ws₁ ++ ws₂) T = applyWrites ws₂ (applyWrites ws₁ T) := by
  simp [applyWrites, List.foldl_append]

/-- Composition law for `psaPackFrom`. -/
theorem psaPackFrom_add {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (n₁ n₂ : ℕ) (T : AliasTable N) :
    psaPackFrom P st (n₁ + n₂) T =
      let r₁ := psaPackFrom P st n₁ T
      psaPackFrom P r₁.1 n₂ r₁.2 := by
  unfold psaPackFrom
  rw [psaStateAfter_add, psaSectionWrites_add, applyWrites_append]

/-- Zero-step unfolding for `psaPackFrom`. -/
theorem psaPackFrom_zero {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (T : AliasTable N) :
    psaPackFrom P st 0 T = (st, T) := by
  simp [psaPackFrom, psaStateAfter, psaSectionWrites, applyWrites]

/-- One-step unfolding for `psaPackFrom`. -/
theorem psaPackFrom_one {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (T : AliasTable N) :
    psaPackFrom P st 1 T = ((psaStepWrite P st).1, applyOptWrite T (psaStepWrite P st).2) := by
  unfold psaPackFrom
  rw [psaStateAfter, psaStateAfter, psaSectionWrites, psaSectionWrites]
  cases h : (psaStepWrite P st).2 <;> simp [applyWrites, applyOptWrite]

/-- Boundary arithmetic helper: when the last heavy item drops to `≤ avg`, its spill equals `avg`.
-/
private theorem last_heavy_spill_eq_avg {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k : ℕ} {st : PackState}
    (hst : IsValidSplit P k st) (hj : st.heavyIdx < P.numHeavy)
    (hle : st.spill ≤ avgWeight w) (hj_last : st.heavyIdx + 1 = P.numHeavy) :
    st.spill = avgWeight w := by
  have hcard := P.card_eq
  have hsum := hst.sum_eq
  have hLle := hst.light_le
  have htot : P.lightPrefix P.numLight + P.heavyPrefix P.numHeavy = (N : ℝ) * avgWeight w := by
    rw [P.totalWeight_eq, mul_avgWeight]
  obtain ⟨hsp, _, _, _⟩ := hst.heavy_lt_spec hj
  rw [hj_last] at hsp
  have hsuf := P.lightSuffix_le hLle
  have hN_eq : (N : ℝ) = (k : ℝ) + ((P.numLight - st.lightIdx : ℕ) : ℝ) + 1 := by
    have : N = k + (P.numLight - st.lightIdx) + 1 := by omega
    exact_mod_cast this
  have hN_mul : (N : ℝ) * avgWeight w =
      (k : ℝ) * avgWeight w + ((P.numLight - st.lightIdx : ℕ) : ℝ) * avgWeight w + avgWeight w := by
    rw [hN_eq]; ring
  linarith

/-- Boundary arithmetic helper: when `heavyIdx < numHeavy` and `avg < spill`, `lightIdx < numLight`
must hold. -/
private theorem lightIdx_lt_of_spill_gt_avg {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k : ℕ} {st : PackState}
    (hst : IsValidSplit P k st) (hj : st.heavyIdx < P.numHeavy)
    (hgt : avgWeight w < st.spill) : st.lightIdx < P.numLight := by
  by_contra hi
  have hcard := P.card_eq
  have hsum := hst.sum_eq
  have hLle := hst.light_le
  have htot : P.lightPrefix P.numLight + P.heavyPrefix P.numHeavy = (N : ℝ) * avgWeight w := by
    rw [P.totalWeight_eq, mul_avgWeight]
  obtain ⟨hsp, _, _, _⟩ := hst.heavy_lt_spec hj
  have hi_eq : st.lightIdx = P.numLight := by omega
  rw [hi_eq] at hsp
  have hN_eq : (N : ℝ) = (k : ℝ) + ((P.numHeavy - (st.heavyIdx + 1) : ℕ) : ℝ) + 1 := by
    have : N = k + (P.numHeavy - (st.heavyIdx + 1)) + 1 := by omega
    exact_mod_cast this
  have hN_mul : (N : ℝ) * avgWeight w =
      (k : ℝ) * avgWeight w + ((P.numHeavy - (st.heavyIdx + 1) : ℕ) : ℝ) * avgWeight w +
      avgWeight w := by
    rw [hN_eq]; ring
  rcases show st.heavyIdx + 1 < P.numHeavy ∨ st.heavyIdx + 1 = P.numHeavy by omega with
      hj_lt | hj_eq
  · have hsuf := P.heavySuffix_gt hj_lt
    linarith
  · rw [hj_eq] at hsp
    have h0 : P.numHeavy - (st.heavyIdx + 1) = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul, add_zero] at hN_mul
    linarith

/-- Boundary arithmetic helper: once all heavy items are done, every remaining light item has exact
weight `avgWeight w`. -/
private theorem remaining_light_weight_eq_avg {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k : ℕ} {st : PackState}
    (hst : IsValidSplit P k st) (hj_eq : st.heavyIdx = P.numHeavy) (hi : st.lightIdx < P.numLight) :
    w (P.light ⟨st.lightIdx, hi⟩) = avgWeight w := by
  have hcard := P.card_eq
  have hsum := hst.sum_eq
  have htot : P.lightPrefix P.numLight + P.heavyPrefix P.numHeavy = (N : ℝ) * avgWeight w := by
    rw [P.totalWeight_eq, mul_avgWeight]
  obtain ⟨_, heq⟩ := hst.heavy_eq_spec hj_eq
  have hL1 := P.lightPrefix_succ hi
  have hsuf := P.lightSuffix_le (i := st.lightIdx + 1) (by omega)
  have hli := (P.light_bounds ⟨st.lightIdx, hi⟩).2
  have hN_eq : (N : ℝ) = (k : ℝ) + ((P.numLight - (st.lightIdx + 1) : ℕ) : ℝ) + 1 := by
    have : N = k + (P.numLight - (st.lightIdx + 1)) + 1 := by omega
    exact_mod_cast this
  have hN_mul : (N : ℝ) * avgWeight w =
      (k : ℝ) * avgWeight w + ((P.numLight - (st.lightIdx + 1) : ℕ) : ℝ) * avgWeight w +
      avgWeight w := by
    rw [hN_eq]; ring
  linarith

/-- One PSA packing step advances a valid split at `k < N` to a valid split at `k + 1`. -/
theorem psaStepWrite_isValidSplit {N : ℕ} [NeZero N] {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {k : ℕ} (hk : k < N) {st : PackState} (hst : IsValidSplit P k st) :
    IsValidSplit P (k + 1) (psaStepWrite P st).1 := by
  have hcard := P.card_eq
  have hsum := hst.sum_eq
  have hLle := hst.light_le
  have hHle := hst.heavy_le
  unfold psaStepWrite
  split_ifs with hj hle hj1 hi hi2
  · obtain ⟨hsp, hsp0, _, hltL⟩ := hst.heavy_lt_spec hj
    have hH1 := P.heavyPrefix_succ hj1
    have hgt1 := P.heavy_gt ⟨st.heavyIdx + 1, hj1⟩
    refine ⟨by dsimp; omega, hLle, by dsimp; omega, fun hj' ↦ ?_,
      fun hEq ↦ by dsimp at hEq; omega⟩
    dsimp only
    refine ⟨?_, by linarith, by linarith, fun hi_pos ↦ ?_⟩
    · push_cast; linarith
    · have h1 := hltL hi_pos; linarith
  · obtain ⟨hsp, _, _, _⟩ := hst.heavy_lt_spec hj
    have hj_last : st.heavyIdx + 1 = P.numHeavy := by omega
    have hsp_eq := last_heavy_spill_eq_avg P hst hj hle hj_last
    refine ⟨by dsimp; omega, hLle, by dsimp; omega, fun hj' ↦ by dsimp at hj'; omega,
      fun _ ↦ ⟨rfl, ?_⟩⟩
    dsimp only
    rw [hj_last] at hsp
    push_cast; linarith
  · obtain ⟨hsp, _, hsp_le, _⟩ := hst.heavy_lt_spec hj
    have hL1 := P.lightPrefix_succ hi
    have hli := P.light_bounds ⟨st.lightIdx, hi⟩
    refine ⟨by dsimp; omega, by dsimp; omega, hHle, fun hj' ↦ ?_,
      fun hEq ↦ by dsimp at hEq; omega⟩
    dsimp only
    refine ⟨?_, by linarith, by linarith, fun _ ↦ ?_⟩
    · push_cast; linarith
    · simp only [Nat.add_sub_cancel]; linarith
  · exact absurd (lightIdx_lt_of_spill_gt_avg P hst hj (lt_of_not_ge hle)) hi
  · have hj_eq : st.heavyIdx = P.numHeavy := by omega
    obtain ⟨_, heq⟩ := hst.heavy_eq_spec hj_eq
    have hL1 := P.lightPrefix_succ hi2
    have hwi_eq := remaining_light_weight_eq_avg P hst hj_eq hi2
    refine ⟨by dsimp; omega, by dsimp; omega, hHle, fun hj' ↦ by dsimp at hj'; omega,
      fun _ ↦ ⟨rfl, ?_⟩⟩
    dsimp only
    push_cast; linarith
  · exfalso; omega

/-- After `k ≤ N` steps from `psaInitState P`, `psaStateAfter` is the valid split at `k`. -/
theorem psaStateAfter_isValidSplit {N : ℕ} [NeZero N] {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {k : ℕ} (hk : k ≤ N) :
    IsValidSplit P k (psaStateAfter P (psaInitState P) k) := by
  induction k with
  | zero => simpa [psaStateAfter] using psaInitState_isValidSplit P
  | succ k ih =>
    have hstep : psaStateAfter P (psaInitState P) (k + 1) =
        (psaStepWrite P (psaStateAfter P (psaInitState P) k)).1 := by
      rw [psaStateAfter_add, psaStateAfter, psaStateAfter]
    rw [hstep]
    exact psaStepWrite_isValidSplit P (by omega) (ih (by omega))

/-! ### Binary-search split computation (`main.tex:124, 132, 167`) -/

/-- Compute the PSA split state at section boundary `k ≤ N` directly via binary search
(`rangeBinarySearch`) on the strictly increasing prefix-sum function `j ↦ P_L(k - j) + P_H(j)`
(`main.tex:124, 132, 167`). -/
noncomputable def psaSplitBySearch {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (k : ℕ) : PackState :=
  let jLo := k - P.numLight
  let jHi := min k P.numHeavy
  let len := jHi - jLo + 1
  let f : Fin len → ℝ := fun r ↦ P.splitWeightSum k (jLo + r.val)
  let pos := rangeBinarySearch f ((k : ℝ) * avgWeight w) 0 len
  let j := jLo + (pos - 1)
  let i := k - j
  if _hj : j < P.numHeavy then
    ⟨i, j, P.lightPrefix i + P.heavyPrefix (j + 1) - (k : ℝ) * avgWeight w⟩
  else
    ⟨i, j, 0⟩

/-- Binary-search splitting produces the exact same `PackState` as running `k` steps of sequential
PSA (`main.tex:124`). -/
theorem psaSplitBySearch_eq_psaStateAfter {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k : ℕ} (hk : k ≤ N) :
    psaSplitBySearch P k = psaStateAfter P (psaInitState P) k := by
  have hvalid := psaStateAfter_isValidSplit P hk
  set st := psaStateAfter P (psaInitState P) k
  have hcard := P.card_eq
  have hsum := hvalid.sum_eq
  have hLle := hvalid.light_le
  have hHle := hvalid.heavy_le
  let jLo := k - P.numLight
  let jHi := min k P.numHeavy
  let len := jHi - jLo + 1
  let f : Fin len → ℝ := fun r ↦ P.splitWeightSum k (jLo + r.val)
  have hf_mono : Monotone f := by
    intro r₁ r₂ hr
    rcases eq_or_lt_of_le hr with rfl | hlt
    · exact le_rfl
    · exact (P.splitWeightSum_strictMono (by omega) (by omega) (by omega)).le
  have hj_in : jLo ≤ st.heavyIdx ∧ st.heavyIdx ≤ jHi := by omega
  have hpos_eq : rangeBinarySearch f ((k : ℝ) * avgWeight w) 0 len = st.heavyIdx - jLo + 1 := by
    symm
    refine eq_rangeBinarySearch_full hf_mono ((k : ℝ) * avgWeight w) (by omega)
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hle_st : P.splitWeightSum k st.heavyIdx ≤ (k : ℝ) * avgWeight w := by
        have hsub : k - st.heavyIdx = st.lightIdx := by omega
        unfold LightHeavyPartition.splitWeightSum
        rw [hsub]
        rcases lt_or_eq_of_le hHle with hj | hj
        · obtain ⟨hsp, _, hleH, _⟩ := hvalid.heavy_lt_spec hj
          have hH := P.heavyPrefix_succ hj
          linarith
        · obtain ⟨_, heq⟩ := hvalid.heavy_eq_spec hj
          rw [hj]; linarith
      dsimp only [f]
      rcases eq_or_lt_of_le (show jLo + r.val ≤ st.heavyIdx by omega) with heq | hlt
      · rw [heq]; exact hle_st
      · exact le_trans (P.splitWeightSum_strictMono (by omega) hlt (by omega)).le hle_st
    · have hj_lt : st.heavyIdx < P.numHeavy := by omega
      have hi_pos : 0 < st.lightIdx := by omega
      obtain ⟨hsp, _, _, hltL⟩ := hvalid.heavy_lt_spec hj_lt
      have hL_pred : P.lightPrefix st.lightIdx =
          P.lightPrefix (st.lightIdx - 1) + w (P.light ⟨st.lightIdx - 1, by omega⟩) := by
        have hadd : st.lightIdx - 1 + 1 = st.lightIdx := by omega
        have hlt1 : st.lightIdx - 1 < P.numLight := by omega
        conv_lhs => rw [← hadd]
        exact P.lightPrefix_succ hlt1
      have hgt1 : (k : ℝ) * avgWeight w < P.splitWeightSum k (st.heavyIdx + 1) := by
        have hsub : k - (st.heavyIdx + 1) = st.lightIdx - 1 := by omega
        unfold LightHeavyPartition.splitWeightSum
        rw [hsub]
        have hlt_l := hltL hi_pos
        linarith
      dsimp only [f]
      rcases eq_or_lt_of_le (show st.heavyIdx + 1 ≤ jLo + r.val by omega) with heq | hlt
      · rw [← heq]; exact hgt1
      · exact lt_trans hgt1 (P.splitWeightSum_strictMono (by omega) hlt (by omega))
  unfold psaSplitBySearch
  dsimp only
  change (let pos := rangeBinarySearch f ((k : ℝ) * avgWeight w) 0 len
    let j := jLo + (pos - 1)
    let i := k - j
    if _hj : j < P.numHeavy then
      ⟨i, j, P.lightPrefix i + P.heavyPrefix (j + 1) - (k : ℝ) * avgWeight w⟩
    else ⟨i, j, 0⟩) = st
  rw [hpos_eq]
  have hj_val : jLo + (st.heavyIdx - jLo + 1 - 1) = st.heavyIdx := by omega
  have hi_val : k - st.heavyIdx = st.lightIdx := by omega
  simp only [hj_val, hi_val]
  split_ifs with hj
  · exact PackState.ext rfl rfl (hvalid.heavy_lt_spec hj).1.symm
  · have hj_eq : st.heavyIdx = P.numHeavy := by omega
    exact PackState.ext rfl rfl (hvalid.heavy_eq_spec hj_eq).1.symm

/-! ### Full sequential & parallel PSA validity -/

/-- Set of rows already written by `psaStateAfter` at state `st`. -/
private def filledOfState {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) : Finset (Fin N) :=
  (Finset.univ.filter fun r : Fin P.numLight ↦ r.val < st.lightIdx).image P.light ∪
  (Finset.univ.filter fun r : Fin P.numHeavy ↦ r.val < st.heavyIdx).image P.heavy

/-- Residual weight of item `x : Fin N` in PSA state `st`. -/
private noncomputable def remOfState {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (x : Fin N) : ℝ := by
  classical
  exact
    if h : ∃ r : Fin P.numLight, P.light r = x then
      if st.lightIdx ≤ (Classical.choose h).val then w x else 0
    else if h2 : ∃ r : Fin P.numHeavy, P.heavy r = x then
      let r := Classical.choose h2
      if st.heavyIdx < r.val then w x
      else if r.val = st.heavyIdx then st.spill
      else 0
    else 0

private theorem remOfState_light {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (r : Fin P.numLight) :
    remOfState P st (P.light r) = if st.lightIdx ≤ r.val then w (P.light r) else 0 := by
  classical
  unfold remOfState
  have h : ∃ r' : Fin P.numLight, P.light r' = P.light r := ⟨r, rfl⟩
  rw [dite_eq_left h]
  have heq : Classical.choose h = r := P.light_injective (Classical.choose_spec h)
  rw [heq]

private theorem remOfState_heavy {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (r : Fin P.numHeavy) :
    remOfState P st (P.heavy r) =
      if st.heavyIdx < r.val then w (P.heavy r)
      else if r.val = st.heavyIdx then st.spill
      else 0 := by
  classical
  unfold remOfState
  have hnot : ¬ ∃ r' : Fin P.numLight, P.light r' = P.heavy r := by
    rintro ⟨r', hr'⟩; exact P.light_ne_heavy r' r hr'
  have h2 : ∃ r' : Fin P.numHeavy, P.heavy r' = P.heavy r := ⟨r, rfl⟩
  rw [dite_eq_right hnot, dite_eq_left h2]
  have heq : Classical.choose h2 = r := P.heavy_injective (Classical.choose_spec h2)
  rw [heq]

private theorem mem_filledOfState_light {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (r : Fin P.numLight) :
    P.light r ∈ filledOfState P st ↔ r.val < st.lightIdx := by
  unfold filledOfState
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨r', hr', heq⟩ | ⟨r', _, heq⟩)
    · rwa [P.light_injective heq] at hr'
    · exact absurd heq.symm (P.light_ne_heavy r r')
  · intro hr; exact Or.inl ⟨r, hr, rfl⟩

private theorem mem_filledOfState_heavy {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (r : Fin P.numHeavy) :
    P.heavy r ∈ filledOfState P st ↔ r.val < st.heavyIdx := by
  unfold filledOfState
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨r', _, heq⟩ | ⟨r', hr', heq⟩)
    · exact absurd heq (P.light_ne_heavy r' r)
    · rwa [P.heavy_injective heq] at hr'
  · intro hr; exact Or.inr ⟨r, hr, rfl⟩

/-- Table-validity invariant maintained by `psaPackFrom` at step `k`. -/
private def PsaTableInv {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (T : AliasTable N) : Prop :=
  (∀ i ∈ filledOfState P st, 0 ≤ T.weight i ∧ T.weight i ≤ avgWeight w) ∧
  ∀ x : Fin N,
    (if x ∈ filledOfState P st then T.weight x else 0) +
    (∑ k ∈ (filledOfState P st).filter (fun k ↦ T.aliasIdx k = x), (avgWeight w - T.weight k)) +
    remOfState P st x = w x

private theorem psaStepWrite_preserves_tableInv {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {k : ℕ} (hk : k < N) {st : PackState} {T : AliasTable N}
    (hst : IsValidSplit P k st) (hinv : PsaTableInv P st T) :
    let r := psaStepWrite P st
    PsaTableInv P r.1 (applyOptWrite T r.2) := by
  have hcard := P.card_eq
  have hsum := hst.sum_eq
  have hLle := hst.light_le
  have hHle := hst.heavy_le
  have havg0 : 0 ≤ avgWeight w := avgWeight_nonneg P.weight_nonneg
  have hstep_helper : ∀ (row al : Fin N) (wt : ℝ) (st' : PackState),
      row ∉ filledOfState P st →
      filledOfState P st' = insert row (filledOfState P st) →
      0 ≤ wt ∧ wt ≤ avgWeight w →
      (∀ x : Fin N,
        (if x = row then wt else 0) +
        (if al = x then avgWeight w - wt else 0) +
        (remOfState P st' x - remOfState P st x) = 0) →
      PsaTableInv P st' (applyOptWrite T (some (row, wt, al))) := by
    intro row al wt st' hrow_not hfilled_eq hwt_b hdelta
    let T' : AliasTable N := applyOptWrite T (some (row, wt, al))
    refine ⟨fun i hi ↦ ?_, fun x ↦ ?_⟩
    · rw [hfilled_eq] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simpa [T', applyOptWrite] using hwt_b
      · have hne : i ≠ row := fun h ↦ hrow_not (h ▸ hi')
        simpa [T', applyOptWrite, hne] using hinv.1 i hi'
    · have hc := hinv.2 x
      have hd := hdelta x
      rw [hfilled_eq]
      have hsum_rest :
          ∑ k ∈ (filledOfState P st).filter (fun k ↦ T'.aliasIdx k = x),
            (avgWeight w - T'.weight k) =
          ∑ k ∈ (filledOfState P st).filter (fun k ↦ T.aliasIdx k = x),
            (avgWeight w - T.weight k) := by
        refine Finset.sum_congr ?_ fun k hk ↦ ?_
        · ext k
          simp only [Finset.mem_filter]
          refine and_congr_right fun hkf ↦ ?_
          have hne : k ≠ row := fun h ↦ hrow_not (h ▸ hkf)
          simp [T', applyOptWrite, hne]
        · have hne : k ≠ row := fun h ↦ hrow_not (h ▸ (Finset.mem_filter.mp hk).1)
          simp [T', applyOptWrite, hne]
      rw [Finset.filter_insert]
      have hal_eq : T'.aliasIdx row = al := by simp [T', applyOptWrite]
      have hwt_eq : T'.weight row = wt := by simp [T', applyOptWrite]
      have hsum_new :
          ∑ k ∈ (if T'.aliasIdx row = x then
              insert row ((filledOfState P st).filter fun k ↦ T'.aliasIdx k = x)
            else (filledOfState P st).filter fun k ↦ T'.aliasIdx k = x),
              (avgWeight w - T'.weight k) =
          (if al = x then avgWeight w - wt else 0) +
          ∑ k ∈ (filledOfState P st).filter (fun k ↦ T.aliasIdx k = x),
            (avgWeight w - T.weight k) := by
        rw [hal_eq]
        split_ifs with hax
        · rw [Finset.sum_insert (by simp [hrow_not]), hwt_eq, hsum_rest]
        · rw [zero_add, hsum_rest]
      rw [hsum_new]
      by_cases hxr : x = row
      · subst hxr
        simp only [Finset.mem_insert_self, ↓reduceIte]
        rw [show (applyOptWrite T (some (x, wt, al))).weight x = wt by simp [applyOptWrite]]
        simp only [hrow_not, ↓reduceIte, zero_add] at hc
        simp only [↓reduceIte] at hd
        linarith
      · simp only [Finset.mem_insert, hxr, false_or, applyOptWrite, Function.update_of_ne hxr]
        simp only [hxr, ↓reduceIte, zero_add] at hd
        linarith
  unfold psaStepWrite
  split_ifs with hj hle hj1 hi hi2
  · obtain ⟨_, hsp0, _, _⟩ := hst.heavy_lt_spec hj
    let rCur : Fin P.numHeavy := ⟨st.heavyIdx, hj⟩
    let rNext : Fin P.numHeavy := ⟨st.heavyIdx + 1, hj1⟩
    let st' : PackState :=
      ⟨st.lightIdx, st.heavyIdx + 1, w (P.heavy rNext) - (avgWeight w - st.spill)⟩
    refine hstep_helper (P.heavy rCur) (P.heavy rNext) st.spill st'
      (by rw [mem_filledOfState_heavy]; simp [rCur]) ?_ ⟨hsp0.le, hle⟩ fun x ↦ ?_
    · ext x
      rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [Finset.mem_insert, mem_filledOfState_light, P.light_ne_heavy i rCur, false_or,
          st']
      · simp only [Finset.mem_insert, mem_filledOfState_heavy, P.heavy_injective.eq_iff, st']
        constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · simp [rCur]
          · omega
    · rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [remOfState_light, remOfState_light]
        simp [P.light_ne_heavy i rCur, (P.light_ne_heavy i rNext).symm, st']
      · rw [remOfState_heavy, remOfState_heavy]
        by_cases hjc : j = rCur
        · subst hjc
          have hne : rNext ≠ rCur := by
            intro h; have := congrArg Fin.val h; simp [rCur, rNext] at this
          simp [P.heavy_injective.eq_iff, hne, rCur, st']
        · by_cases hjn : j = rNext
          · subst hjn
            simp [P.heavy_injective.eq_iff, hjc, rNext, st']
          · have hval1 : j.val ≠ st.heavyIdx := fun h ↦ hjc (Fin.ext h)
            have hval2 : j.val ≠ st.heavyIdx + 1 := fun h ↦ hjn (Fin.ext h)
            have hlt_iff : st.heavyIdx + 1 < j.val ↔ st.heavyIdx < j.val := by omega
            simp only [P.heavy_injective.eq_iff, hjc, Ne.symm hjn, ↓reduceIte, zero_add, st',
              hlt_iff, hval1, hval2, sub_self]
  · have hj_last : st.heavyIdx + 1 = P.numHeavy := by omega
    have hsp_eq := last_heavy_spill_eq_avg P hst hj hle hj_last
    let rCur : Fin P.numHeavy := ⟨st.heavyIdx, hj⟩
    let st' : PackState := ⟨st.lightIdx, st.heavyIdx + 1, 0⟩
    refine hstep_helper (P.heavy rCur) (P.heavy rCur) (avgWeight w) st'
      (by rw [mem_filledOfState_heavy]; simp [rCur]) ?_ ⟨havg0, le_rfl⟩ fun x ↦ ?_
    · ext x
      rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [Finset.mem_insert, mem_filledOfState_light, P.light_ne_heavy i rCur, false_or,
          st']
      · simp only [Finset.mem_insert, mem_filledOfState_heavy, P.heavy_injective.eq_iff, st']
        constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · simp [rCur]
          · omega
    · rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [remOfState_light, remOfState_light]
        simp [P.light_ne_heavy i rCur, (P.light_ne_heavy i rCur).symm, st']
      · rw [remOfState_heavy, remOfState_heavy]
        by_cases hjc : j = rCur
        · subst hjc
          simp [rCur, st', hsp_eq]
        · have hval1 : j.val < st.heavyIdx := by
            have := j.isLt; have : j.val ≠ st.heavyIdx := fun h ↦ hjc (Fin.ext h); omega
          have h1 : ¬ st.heavyIdx + 1 < j.val := by omega
          have h2 : ¬ j.val = st.heavyIdx + 1 := by omega
          have h3 : ¬ st.heavyIdx < j.val := by omega
          have h4 : ¬ j.val = st.heavyIdx := by omega
          simp [P.heavy_injective.eq_iff, hjc, Ne.symm hjc, st', h1, h2, h3, h4]
  · let rL : Fin P.numLight := ⟨st.lightIdx, hi⟩
    let rH : Fin P.numHeavy := ⟨st.heavyIdx, hj⟩
    let st' : PackState :=
      ⟨st.lightIdx + 1, st.heavyIdx, st.spill - (avgWeight w - w (P.light rL))⟩
    refine hstep_helper (P.light rL) (P.heavy rH) (w (P.light rL)) st'
      (by rw [mem_filledOfState_light]; simp [rL]) ?_ (P.light_bounds rL) fun x ↦ ?_
    · ext x
      rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [Finset.mem_insert, mem_filledOfState_light, P.light_injective.eq_iff, st']
        constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · simp [rL]
          · omega
      · simp only [Finset.mem_insert, mem_filledOfState_heavy, (P.light_ne_heavy rL j).symm,
          false_or, st']
    · rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [remOfState_light, remOfState_light]
        by_cases hil : i = rL
        · subst hil
          simp [(P.light_ne_heavy rL rH).symm, rL, st']
        · have hne : i.val ≠ st.lightIdx := fun h ↦ hil (Fin.ext h)
          have hle_iff : st.lightIdx + 1 ≤ i.val ↔ st.lightIdx ≤ i.val := by omega
          simp [P.light_injective.eq_iff, hil, (P.light_ne_heavy i rH).symm, st', hle_iff]
      · rw [remOfState_heavy, remOfState_heavy]
        by_cases hjh : j = rH
        · subst hjh
          simp [(P.light_ne_heavy rL rH).symm, rH, st']
        · have hne : j.val ≠ st.heavyIdx := fun h ↦ hjh (Fin.ext h)
          simp [P.heavy_injective.eq_iff, Ne.symm hjh, (P.light_ne_heavy rL j).symm, st', hne]
  · exact absurd (lightIdx_lt_of_spill_gt_avg P hst hj (lt_of_not_ge hle)) hi
  · have hj_eq : st.heavyIdx = P.numHeavy := by omega
    have hwi_eq := remaining_light_weight_eq_avg P hst hj_eq hi2
    let rL : Fin P.numLight := ⟨st.lightIdx, hi2⟩
    let st' : PackState := ⟨st.lightIdx + 1, st.heavyIdx, 0⟩
    refine hstep_helper (P.light rL) (P.light rL) (avgWeight w) st'
      (by rw [mem_filledOfState_light]; simp [rL]) ?_ ⟨havg0, le_rfl⟩ fun x ↦ ?_
    · ext x
      rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp only [Finset.mem_insert, mem_filledOfState_light, P.light_injective.eq_iff, st']
        constructor
        · intro h; rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt)
          · simp [rL]
          · omega
      · simp only [Finset.mem_insert, mem_filledOfState_heavy, (P.light_ne_heavy rL j).symm,
          false_or, st']
    · rcases P.cases_fin x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [remOfState_light, remOfState_light]
        by_cases hil : i = rL
        · subst hil
          simp [rL, st', hwi_eq]
        · have hne : i.val ≠ st.lightIdx := fun h ↦ hil (Fin.ext h)
          have hle_iff : st.lightIdx + 1 ≤ i.val ↔ st.lightIdx ≤ i.val := by omega
          simp [P.light_injective.eq_iff, hil, Ne.symm hil, st', hle_iff]
      · rw [remOfState_heavy, remOfState_heavy]
        have h1 : ¬ st.heavyIdx < j.val := by have := j.isLt; omega
        have h2 : ¬ j.val = st.heavyIdx := by have := j.isLt; omega
        simp [P.light_ne_heavy rL j, (P.light_ne_heavy rL j).symm, st', h1, h2]
  · exfalso; omega

/-- Running `N` steps of PSA packing from `psaInitState P` yields a valid alias table for `w`. -/
theorem psaPackFrom_full_valid {N : ℕ} [NeZero N] {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (T₀ : AliasTable N) :
    (psaPackFrom P (psaInitState P) N T₀).2.IsValidFor w := by
  have hloop : ∀ k (_hk : k ≤ N),
      PsaTableInv P (psaStateAfter P (psaInitState P) k)
        (psaPackFrom P (psaInitState P) k T₀).2 := by
    intro k hk
    induction k with
    | zero =>
      have hempty : filledOfState P (psaStateAfter P (psaInitState P) 0) = ∅ := by
        ext y
        simp only [Finset.notMem_empty, iff_false]
        rcases P.cases_fin y with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [psaStateAfter, mem_filledOfState_light, psaInitState_lightIdx]; simp
        · rw [psaStateAfter, mem_filledOfState_heavy, psaInitState_heavyIdx]; simp
      refine ⟨fun i hi ↦ by rw [hempty] at hi; simp at hi, fun x ↦ ?_⟩
      rw [hempty]
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.filter_empty, Finset.sum_empty,
        add_zero, zero_add, psaStateAfter]
      rcases P.cases_fin x with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [remOfState_light, psaInitState_lightIdx]; simp
      · rw [remOfState_heavy]
        have hHpos : 0 < P.numHeavy := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        unfold psaInitState
        rw [dite_eq_left hHpos]
        by_cases hr0 : r.val = 0
        · have hreq : r = ⟨0, hHpos⟩ := Fin.ext hr0
          subst hreq; simp
        · have hgt : 0 < r.val := Nat.pos_of_ne_zero hr0
          simp [hgt]
    | succ k ih =>
      have hst := psaStateAfter_isValidSplit P (k := k) (by omega)
      have hprev := ih (by omega)
      have hstep_eq : psaPackFrom P (psaInitState P) (k + 1) T₀ =
          let r := psaStepWrite P (psaStateAfter P (psaInitState P) k)
          (r.1, applyOptWrite (psaPackFrom P (psaInitState P) k T₀).2 r.2) := by
        rw [psaPackFrom_add, psaPackFrom_one]
        rfl
      have hst_succ : psaStateAfter P (psaInitState P) (k + 1) =
          (psaStepWrite P (psaStateAfter P (psaInitState P) k)).1 := by
        rw [psaStateAfter_add, psaStateAfter, psaStateAfter]
      rw [hstep_eq, hst_succ]
      exact psaStepWrite_preserves_tableInv P (by omega) hst hprev
  have hN := hloop N le_rfl
  have hstN := psaStateAfter_isValidSplit P le_rfl
  have hcard := P.card_eq
  have hsum := hstN.sum_eq
  have hLle := hstN.light_le
  have hHle := hstN.heavy_le
  have hfull_L : (psaStateAfter P (psaInitState P) N).lightIdx = P.numLight := by omega
  have hfull_H : (psaStateAfter P (psaInitState P) N).heavyIdx = P.numHeavy := by omega
  have hfilled_univ : filledOfState P (psaStateAfter P (psaInitState P) N) = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    rcases P.cases_fin x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [mem_filledOfState_light, hfull_L]; exact r.isLt
    · rw [mem_filledOfState_heavy, hfull_H]; exact r.isLt
  have hrem_zero : ∀ x : Fin N, remOfState P (psaStateAfter P (psaInitState P) N) x = 0 := by
    intro x
    rcases P.cases_fin x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [remOfState_light, hfull_L]
      have hnot : ¬ P.numLight ≤ r.val := Nat.not_le.mpr r.isLt
      simp [hnot]
    · rw [remOfState_heavy, hfull_H]
      have h1 : ¬ P.numHeavy < r.val := Nat.not_lt.mpr r.isLt.le
      have h2 : ¬ r.val = P.numHeavy := ne_of_lt r.isLt
      simp [h1, h2]
  refine AliasTable.isValidFor_mk
    (fun i ↦ hN.1 i (hfilled_univ ▸ Finset.mem_univ i)) fun j ↦ ?_
  have hc := hN.2 j
  rw [hfilled_univ, hrem_zero j] at hc
  simpa using hc

/-- Independent parallel PSA packing (`main.tex:124, 171`): given any nondecreasing split boundary
list `0 = k_0 ≤ k_1 ≤ ... ≤ k_s = N`, each section `r` independently computes its starting state
via `psaSplitBySearch P k_r`, emits its own row writes `psaSectionWrites`, and combines them. -/
noncomputable def parallelPack {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (splits : List ℕ) (T₀ : AliasTable N) : AliasTable N :=
  let sectionWrites : List (Fin N × ℝ × Fin N) :=
    (splits.zip splits.tail).flatMap fun (a, b) ↦
      psaSectionWrites P (psaSplitBySearch P a) (b - a)
  applyWrites sectionWrites T₀

/-- Independent parallel PSA packing produces the exact same writes as sequential PSA and therefore
yields a valid alias table representing `w` (`main.tex:124, 171`). -/
theorem parallelPack_valid {N : ℕ} [NeZero N] {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (splits : List ℕ) (hhead : splits.head? = some 0) (hlast : splits.getLast? = some N)
    (hmono : splits.Pairwise (· ≤ ·)) (T₀ : AliasTable N) :
    (parallelPack P splits T₀).IsValidFor w := by
  have hflat : ∀ (xs : List ℕ) (a b : ℕ),
      xs.head? = some a → xs.getLast? = some b → xs.Pairwise (· ≤ ·) → b ≤ N →
      (xs.zip xs.tail).flatMap
        (fun p ↦ psaSectionWrites P (psaSplitBySearch P p.1) (p.2 - p.1)) =
      psaSectionWrites P (psaStateAfter P (psaInitState P) a) (b - a) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons x tl ih =>
      intro a b hhd hlst hpw hbN
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlst
        subst hlst
        simp [psaSectionWrites]
      | cons y tl' =>
        have hxy : x ≤ y := (List.pairwise_cons.mp hpw).1 y (by simp)
        have htl_pw : (y :: tl').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
        have htl_last : (y :: tl').getLast? = some b := by
          simpa [List.getLast?_cons_cons] using hlst
        have hyb : y ≤ b := by
          have hb_mem : b ∈ y :: tl' := List.mem_of_getLast? htl_last
          rcases List.mem_cons.mp hb_mem with rfl | hb'
          · exact le_rfl
          · exact (List.pairwise_cons.mp htl_pw).1 b hb'
        have hih := ih y b rfl htl_last htl_pw hbN
        simp only [List.tail_cons] at hih
        simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons]
        rw [hih, psaSplitBySearch_eq_psaStateAfter P (by omega)]
        have hadd : b - x = (y - x) + (b - y) := by omega
        rw [hadd, psaSectionWrites_add, ← psaStateAfter_add, Nat.add_sub_of_le hxy]
  unfold parallelPack
  rw [hflat splits 0 N hhead hlast hmono le_rfl, Nat.sub_zero, psaStateAfter]
  exact psaPackFrom_full_valid P T₀

/-! ### Parallel Race-Freedom and Order-Independence Across Split Sections -/

private theorem applyOptWrite_comm {N : ℕ} {wr₁ wr₂ : Fin N × ℝ × Fin N}
    (hne : wr₁.1 ≠ wr₂.1) (T : AliasTable N) :
    applyOptWrite (applyOptWrite T (some wr₁)) (some wr₂) =
      applyOptWrite (applyOptWrite T (some wr₂)) (some wr₁) := by
  ext i
  · simp only [applyOptWrite, Function.update]
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hne
    · rfl
    · rfl
    · rfl
  · simp only [applyOptWrite, Function.update]
    split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hne
    · rfl
    · rfl
    · rfl

private theorem applyWrites_cons_comm {N : ℕ} (wr : Fin N × ℝ × Fin N)
    {ws : List (Fin N × ℝ × Fin N)} (hdisj : ∀ w' ∈ ws, wr.1 ≠ w'.1) (T : AliasTable N) :
    applyWrites ws (applyOptWrite T (some wr)) =
      applyOptWrite (applyWrites ws T) (some wr) := by
  induction ws generalizing T with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyWrites, List.foldl_cons]
    rw [applyOptWrite_comm (hdisj hd (by simp))]
    exact ih (fun w' hw' ↦ hdisj w' (by simp [hw'])) (applyOptWrite T (some hd))

/-- Disjoint write lists commute under `applyWrites`: parallel GPU sections writing to disjoint
alias-table rows produce the exact same final table in any interleaving order. -/
theorem applyWrites_comm {N : ℕ} {ws₁ ws₂ : List (Fin N × ℝ × Fin N)}
    (hdisj : ∀ w₁ ∈ ws₁, ∀ w₂ ∈ ws₂, w₁.1 ≠ w₂.1) (T : AliasTable N) :
    applyWrites (ws₁ ++ ws₂) T = applyWrites (ws₂ ++ ws₁) T := by
  induction ws₁ generalizing T with
  | nil => simp
  | cons hd tl ih =>
    have hhd : ∀ w₂ ∈ ws₂, hd.1 ≠ w₂.1 := fun w₂ hw₂ ↦ hdisj hd (by simp) w₂ hw₂
    have htl : ∀ w₁ ∈ tl, ∀ w₂ ∈ ws₂, w₁.1 ≠ w₂.1 :=
      fun w₁ hw₁ w₂ hw₂ ↦ hdisj w₁ (by simp [hw₁]) w₂ hw₂
    change applyWrites (tl ++ ws₂) (applyOptWrite T (some hd)) = applyWrites (ws₂ ++ hd :: tl) T
    rw [ih htl (applyOptWrite T (some hd)), applyWrites_append, applyWrites_cons_comm hd hhd,
      applyWrites_append]
    rfl

private theorem filledOfState_mono {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    {st₁ st₂ : PackState} (hL : st₁.lightIdx ≤ st₂.lightIdx) (hH : st₁.heavyIdx ≤ st₂.heavyIdx) :
    filledOfState P st₁ ⊆ filledOfState P st₂ := by
  intro x hx
  rcases P.cases_fin x with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [mem_filledOfState_light] at hx ⊢; omega
  · rw [mem_filledOfState_heavy] at hx ⊢; omega

private theorem psaStepWrite_filled_spec {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) :
    let r := psaStepWrite P st
    filledOfState P st ⊆ filledOfState P r.1 ∧
      ∀ wr, r.2 = some wr → wr.1 ∉ filledOfState P st ∧ wr.1 ∈ filledOfState P r.1 := by
  unfold psaStepWrite
  split_ifs with hj hle hj1 hi hi2
  · refine ⟨filledOfState_mono P le_rfl (Nat.le_succ _), fun wr hwr ↦ ?_⟩
    cases hwr
    simp [mem_filledOfState_heavy]
  · refine ⟨filledOfState_mono P le_rfl (Nat.le_succ _), fun wr hwr ↦ ?_⟩
    cases hwr
    simp [mem_filledOfState_heavy]
  · refine ⟨filledOfState_mono P (Nat.le_succ _) le_rfl, fun wr hwr ↦ ?_⟩
    cases hwr
    simp [mem_filledOfState_light]
  · exact ⟨Finset.Subset.refl _, fun _ h ↦ by simp at h⟩
  · refine ⟨filledOfState_mono P (Nat.le_succ _) le_rfl, fun wr hwr ↦ ?_⟩
    cases hwr
    simp [mem_filledOfState_light]
  · exact ⟨Finset.Subset.refl _, fun _ h ↦ by simp at h⟩

private theorem filledOfState_psaStateAfter_subset {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (st : PackState) (n : ℕ) :
    filledOfState P st ⊆ filledOfState P (psaStateAfter P st n) := by
  induction n generalizing st with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    exact Finset.Subset.trans (psaStepWrite_filled_spec P st).1 (ih (psaStepWrite P st).1)

private theorem psaSectionWrites_mem_and_nodup {N : ℕ} {w : Fin N → ℝ}
    (P : LightHeavyPartition w) (st : PackState) (n : ℕ) :
    (∀ wr ∈ psaSectionWrites P st n,
      wr.1 ∉ filledOfState P st ∧ wr.1 ∈ filledOfState P (psaStateAfter P st n)) ∧
    ((psaSectionWrites P st n).map Prod.fst).Nodup := by
  induction n generalizing st with
  | zero => simp [psaSectionWrites]
  | succ n ih =>
    have hstep := psaStepWrite_filled_spec P st
    have hih := ih (psaStepWrite P st).1
    unfold psaSectionWrites
    dsimp only
    cases hwr : (psaStepWrite P st).2 with
    | none =>
      refine ⟨fun wr hmem ↦ ?_, hih.2⟩
      obtain ⟨hnot, hin⟩ := hih.1 wr hmem
      exact ⟨fun h ↦ hnot (hstep.1 h), hin⟩
    | some wr0 =>
      have hwr0 := hstep.2 wr0 hwr
      refine ⟨fun wr hmem ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact ⟨hwr0.1, filledOfState_psaStateAfter_subset P _ n hwr0.2⟩
        · obtain ⟨hnot, hin⟩ := hih.1 wr htl
          exact ⟨fun h ↦ hnot (hstep.1 h), hin⟩
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hih.2⟩
        rintro ⟨wr, hmem, heq⟩
        have hnot := (hih.1 wr hmem).1
        rw [heq] at hnot
        exact hnot hwr0.2

/-- Every single PSA section emits writes to pairwise distinct alias-table rows. -/
theorem psaSectionWrites_nodup_rows {N : ℕ} {w : Fin N → ℝ} (P : LightHeavyPartition w)
    (st : PackState) (n : ℕ) :
    ((psaSectionWrites P st n).map Prod.fst).Nodup :=
  (psaSectionWrites_mem_and_nodup P st n).2

/-- Parallel race-freedom (`main.tex:124, 171`): any two non-overlapping split sections
`[a₁, b₁)` and `[a₂, b₂)` (`a₁ ≤ b₁ ≤ a₂ ≤ b₂ ≤ N`) write to strictly disjoint sets of
alias-table rows, so their parallel GPU table updates have zero write-write races and commute
under `applyWrites`. -/
theorem parallelPack_sections_disjoint_rows {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (P : LightHeavyPartition w) {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : a₁ ≤ b₁) (h12 : b₁ ≤ a₂) (h2 : a₂ ≤ b₂) (hb₂ : b₂ ≤ N) :
    ∀ w₁ ∈ psaSectionWrites P (psaSplitBySearch P a₁) (b₁ - a₁),
      ∀ w₂ ∈ psaSectionWrites P (psaSplitBySearch P a₂) (b₂ - a₂),
        w₁.1 ≠ w₂.1 := by
  intro w₁ hw₁ w₂ hw₂ heq
  rw [psaSplitBySearch_eq_psaStateAfter P (by omega)] at hw₁
  rw [psaSplitBySearch_eq_psaStateAfter P (by omega)] at hw₂
  have h1in := (psaSectionWrites_mem_and_nodup P _ (b₁ - a₁)).1 w₁ hw₁ |>.2
  have h2not := (psaSectionWrites_mem_and_nodup P _ (b₂ - a₂)).1 w₂ hw₂ |>.1
  rw [← psaStateAfter_add, Nat.add_sub_of_le h1] at h1in
  have hsub : filledOfState P (psaStateAfter P (psaInitState P) b₁) ⊆
      filledOfState P (psaStateAfter P (psaInitState P) a₂) := by
    have hsplit : a₂ = b₁ + (a₂ - b₁) := by omega
    conv_rhs => rw [hsplit, psaStateAfter_add]
    exact filledOfState_psaStateAfter_subset P _ (a₂ - b₁)
  exact h2not (heq ▸ hsub h1in)

/-! ### Footnote 1 (`main.tex:213`): Overlapping output index ranges across split sections -/

/-- Constructive proof of Footnote 1 (`main.tex:213`): on the 4-item distribution `[2, 2, 4, 4]`
(average `3`), splitting into two 2-item sections causes Section 0 to write output rows `{0, 2}`
and Section 1 to write output rows `{1, 3}`, so Section 1 writes row `1` strictly inside the index
interval `[0, 2]` spanned by Section 0. -/
theorem split_sections_overlapping_output_indices :
    let w : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 2 else 4
    ∃ (P : LightHeavyPartition w),
      let w0 := (psaSectionWrites P (psaSplitBySearch P 0) 2).map Prod.fst
      let w1 := (psaSectionWrites P (psaSplitBySearch P 2) 2).map Prod.fst
      (0 : Fin 4) ∈ w0 ∧ (2 : Fin 4) ∈ w0 ∧ (1 : Fin 4) ∈ w1 ∧
      (0 : Fin 4) < 1 ∧ (1 : Fin 4) < 2 := by
  intro w
  have hW : totalWeight w = 12 := by
    rw [totalWeight_eq_sum]
    simp only [Fin.sum_univ_four, w]
    norm_num
  have havg : avgWeight w = 3 := by rw [avgWeight_eq_div, hW]; norm_num
  let P : LightHeavyPartition w :=
    { numLight := 2
      numHeavy := 2
      light := fun i ↦ ⟨i.val, by omega⟩
      heavy := fun j ↦ ⟨j.val + 2, by omega⟩
      light_bounds := fun i ↦ by rw [havg]; fin_cases i <;> (simp [w]; norm_num)
      heavy_gt := fun j ↦ by rw [havg]; fin_cases j <;> (simp [w]; norm_num)
      bijective := by
        constructor
        · intro a b hab
          cases a with
          | inl i₁ =>
            cases b with
            | inl i₂ => fin_cases i₁ <;> fin_cases i₂ <;> simp_all
            | inr j₂ => fin_cases i₁ <;> fin_cases j₂ <;> simp_all
          | inr j₁ =>
            cases b with
            | inl i₂ => fin_cases j₁ <;> fin_cases i₂ <;> simp_all
            | inr j₂ => fin_cases j₁ <;> fin_cases j₂ <;> simp_all
        · intro x
          fin_cases x
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inr 0, rfl⟩
          · exact ⟨Sum.inr 1, rfl⟩ }
  refine ⟨P, ?_⟩
  have hsplit0 : psaSplitBySearch P 0 = psaInitState P := by
    simpa [psaStateAfter] using psaSplitBySearch_eq_psaStateAfter P (k := 0) (by omega)
  have hsplit2 : psaSplitBySearch P 2 = psaStateAfter P (psaInitState P) 2 :=
    psaSplitBySearch_eq_psaStateAfter P (k := 2) (by omega)
  have hinit : psaInitState P = ⟨0, 0, 4⟩ := by
    simp [psaInitState, P, w]
  have hstep1 : psaStepWrite P ⟨0, 0, 4⟩ = (⟨1, 0, 3⟩, some (0, 2, 2)) := by
    unfold psaStepWrite
    simp only [P, havg, w]
    norm_num
  have hstep2 : psaStepWrite P ⟨1, 0, 3⟩ = (⟨1, 1, 4⟩, some (2, 3, 3)) := by
    unfold psaStepWrite
    simp only [P, havg, w]
    norm_num
  have hstep3 : psaStepWrite P ⟨1, 1, 4⟩ = (⟨2, 1, 3⟩, some (1, 2, 3)) := by
    unfold psaStepWrite
    simp only [P, havg, w]
    norm_num
  have hstep4 : psaStepWrite P ⟨2, 1, 3⟩ = (⟨2, 2, 0⟩, some (3, 3, 3)) := by
    unfold psaStepWrite
    simp only [P, havg, w]
    norm_num
  have hst2 : psaStateAfter P (psaInitState P) 2 = ⟨1, 1, 4⟩ := by
    rw [hinit, psaStateAfter, hstep1, psaStateAfter, hstep2, psaStateAfter]
  have hw0 : psaSectionWrites P (psaSplitBySearch P 0) 2 =
      [(0, 2, 2), (2, 3, 3)] := by
    rw [hsplit0, hinit, psaSectionWrites, hstep1, psaSectionWrites, hstep2, psaSectionWrites]
  have hw1 : psaSectionWrites P (psaSplitBySearch P 2) 2 =
      [(1, 2, 3), (3, 3, 3)] := by
    rw [hsplit2, hst2, psaSectionWrites, hstep3, psaSectionWrites, hstep4, psaSectionWrites]
  rw [hw0, hw1]
  refine ⟨by simp, by simp, by simp, by decide, by decide⟩

end Papers.arxiv_2106_12270
