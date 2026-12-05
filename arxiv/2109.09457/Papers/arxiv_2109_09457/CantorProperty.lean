module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Boros, Péter Tóth, "Interval chains
   and completeness in ultrapowers of ordered sets", arXiv:2109.09457 (v1),
   https://arxiv.org/abs/2109.09457. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09457.OrderProperties
public import Papers.arxiv_2109_09457.Ultrapower

import Mathlib.Order.Lattice.Nat

/-!
# Cantor's Property and Open Completeness in Ultrapowers

This module formalizes Section 3.3 of Zoltán Boros and Péter Tóth, *"Interval chains and
completeness in ultrapowers of ordered sets"* (`arXiv:2109.09457v1`). It proves that for any
nonempty linear order `T` and any free ultrafilter `U` on `ℕ`:

1. The ultrapower `Filter.Germ (U : Filter ℕ) T` always satisfies Cantor's nested-closed-interval
   property (`hasCantorProperty_germ` and sequence-representative version
   `cantor_intersection_nonempty_germ`).
2. `T` is densely ordered (`DenselyOrdered T`) if and only if `Filter.Germ (U : Filter ℕ) T` is
   open complete (`denselyOrdered_iff_isOpenComplete_germ` and sequence-representative version
   `denselyOrdered_iff_open_interval_chain_germ`).

## Main declarations

* `Papers.arxiv_2109_09457.alphaIndex`: the truncated diagonal supremum index `α_n` associated
  with a nested sequence `D : ℕ → Set ℕ` of ultrafilter sets, together with its membership and
  lower-bound lemmas `alphaIndex_mem` and `le_alphaIndex`.
* `Papers.arxiv_2109_09457.hasCantorProperty_germ` and
  `Papers.arxiv_2109_09457.cantor_intersection_nonempty_germ`: Cantor's property for `T*`.
* `Papers.arxiv_2109_09457.denselyOrdered_iff_isOpenComplete_germ` and
  `Papers.arxiv_2109_09457.denselyOrdered_iff_open_interval_chain_germ`: equivalence between
  everywhere density of `T` and open completeness of `T*`.

## Source correspondence

* `main.tex` (`arXiv:2109.09457v1`):
  - Section 3.3, Theorem 2 (``, `main.tex:540-663`): `alphaIndex`,
    `cantor_intersection_nonempty_germ`, `hasCantorProperty_germ`.
  - Section 3.3, Remark 2 & Theorem 3 (``, `main.tex:665-750`):
    `denselyOrdered_iff_open_interval_chain_germ`, `denselyOrdered_iff_isOpenComplete_germ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09457

section DiagonalIndex

/-- Given a family `D : ℕ → Set ℕ`, `alphaIndex D n` is `0` if `n ∉ D 0`, `n` if `{k | n ∈ D k}`
is unbounded above, and `min n (sSup {k | n ∈ D k})` otherwise. -/
noncomputable def alphaIndex (D : ℕ → Set ℕ) (n : ℕ) : ℕ :=
  by
    classical
    exact if BddAbove {k : ℕ | n ∈ D k} then min n (sSup {k : ℕ | n ∈ D k}) else n

/-- If `D` is downward closed (`l ≤ k → D k ⊆ D l`) and `n ∈ D 0`, then `n ∈ D (alphaIndex D n)`. -/
theorem alphaIndex_mem {D : ℕ → Set ℕ} (hanti : ∀ {l k : ℕ}, l ≤ k → D k ⊆ D l)
    {n : ℕ} (hn0 : n ∈ D 0) : n ∈ D (alphaIndex D n) := by
  classical
  let I : Set ℕ := {k : ℕ | n ∈ D k}
  have hI_ne : I.Nonempty := ⟨0, hn0⟩
  change n ∈ D (if BddAbove I then min n (sSup I) else n)
  split_ifs with hbdd
  · have hsup : sSup I ∈ I := Nat.sSup_mem hI_ne hbdd
    exact hanti (min_le_right n (sSup I)) hsup
  · have hnot : ¬ ∀ k ∈ I, k ≤ n := fun h ↦ hbdd ⟨n, h⟩
    push Not at hnot
    rcases hnot with ⟨k, hk, hnk⟩
    exact hanti (le_of_lt hnk) hk

/-- If `n ∈ D k` and `k ≤ n`, then `k ≤ alphaIndex D n`. -/
theorem le_alphaIndex {D : ℕ → Set ℕ} {k n : ℕ} (hnk : n ∈ D k) (hkn : k ≤ n) :
    k ≤ alphaIndex D n := by
  classical
  let I : Set ℕ := {m : ℕ | n ∈ D m}
  have hkI : k ∈ I := hnk
  change k ≤ if BddAbove I then min n (sSup I) else n
  split_ifs with hbdd
  · exact le_min hkn (le_csSup hbdd hkI)
  · exact hkn

/-- For any free ultrafilter `U` on `ℕ` and any `S ∈ U`, removing the initial segment
`{m : ℕ | m < k}` yields a set `S \ {m : ℕ | m < k} ∈ U`. -/
theorem diff_lt_mem_of_isFreeUltrafilter {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {S : Set ℕ} (hS : S ∈ U) (k : ℕ) :
    S \ {m : ℕ | m < k} ∈ U := by
  have hfin : ({m : ℕ | m < k} : Set ℕ).Finite := Set.finite_lt_nat k
  have hcompl : {m : ℕ | m < k}ᶜ ∈ U :=
    ((isFreeUltrafilter_iff_le_cofinite U).mp hU) hfin.compl_mem_cofinite
  exact Filter.inter_mem hS hcompl

end DiagonalIndex

section CantorProperty

/-- Sequence-level formulation of Theorem 2 (``): if `(a_k)` and `(b_k)` are
sequences of sequences in a linear order `T` such that
`overline (a k) ≤ overline (a (k + 1)) ≤ overline (b (k + 1)) ≤ overline (b k)` in
`Filter.Germ (U : Filter ℕ) T`, then `⋂ k : ℕ, [overline (a k), overline (b k)]` is nonempty. -/
theorem cantor_intersection_nonempty_germ {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    {T : Type*} [LinearOrder T] (a b : ℕ → ℕ → T)
    (hchain : ∀ k : ℕ,
      (a k : Filter.Germ (U : Filter ℕ) T) ≤ (a (k + 1) : Filter.Germ (U : Filter ℕ) T) ∧
      (a (k + 1) : Filter.Germ (U : Filter ℕ) T) ≤ (b (k + 1) : Filter.Germ (U : Filter ℕ) T) ∧
      (b (k + 1) : Filter.Germ (U : Filter ℕ) T) ≤ (b k : Filter.Germ (U : Filter ℕ) T)) :
    (⋂ k : ℕ, Set.Icc (a k : Filter.Germ (U : Filter ℕ) T)
      (b k : Filter.Germ (U : Filter ℕ) T)).Nonempty := by
  classical
  let A : ℕ → Set ℕ := fun i ↦ {n : ℕ | a i n ≤ a (i + 1) n}
  let B : ℕ → Set ℕ := fun i ↦ {n : ℕ | b (i + 1) n ≤ b i n}
  let C : ℕ → Set ℕ := fun i ↦ {n : ℕ | a i n ≤ b i n}
  let D : ℕ → Set ℕ := fun k ↦
    (⋂ i ∈ Finset.range k, A i) ∩ (⋂ i ∈ Finset.range k, B i) ∩
      (⋂ i ∈ Finset.range (k + 1), C i)
  have hD_mem : ∀ k : ℕ, D k ∈ U := by
    intro k
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_
    · exact (Filter.biInter_finset_mem (Finset.range k)).mpr fun i _ ↦
        (germ_coe_le_iff U (a i) (a (i + 1))).mp (hchain i).1
    · exact (Filter.biInter_finset_mem (Finset.range k)).mpr fun i _ ↦
        (germ_coe_le_iff U (b (i + 1)) (b i)).mp (hchain i).2.2
    · exact (Filter.biInter_finset_mem (Finset.range (k + 1))).mpr fun i _ ↦
        (germ_coe_le_iff U (a i) (b i)).mp
          ((hchain i).1.trans ((hchain i).2.1.trans (hchain i).2.2))
  have hD_anti : ∀ {l k : ℕ}, l ≤ k → D k ⊆ D l := by
    intro l k hlk n hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact Set.mem_iInter₂.mpr fun i hi ↦
        Set.mem_iInter₂.mp hn.1.1 i (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) hlk))
    · exact Set.mem_iInter₂.mpr fun i hi ↦
        Set.mem_iInter₂.mp hn.1.2 i (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) hlk))
    · exact Set.mem_iInter₂.mpr fun i hi ↦
        Set.mem_iInter₂.mp hn.2 i (Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hlk 1)))
  have ha_mono_on : ∀ {k m n : ℕ}, n ∈ D k → m ≤ k → a m n ≤ a k n := by
    intro k m n hn hmk
    revert hn
    induction hmk with
    | refl => exact fun _ ↦ le_rfl
    | @step j hmj ih =>
      intro hn
      have hjA : n ∈ A j := Set.mem_iInter₂.mp hn.1.1 j (Finset.mem_range.mpr (Nat.lt_succ_self j))
      exact (ih (hD_anti (Nat.le_succ j) hn)).trans hjA
  have hb_anti_on : ∀ {k m n : ℕ}, n ∈ D k → m ≤ k → b k n ≤ b m n := by
    intro k m n hn hmk
    revert hn
    induction hmk with
    | refl => exact fun _ ↦ le_rfl
    | @step j hmj ih =>
      intro hn
      have hjB : n ∈ B j := Set.mem_iInter₂.mp hn.1.2 j (Finset.mem_range.mpr (Nat.lt_succ_self j))
      exact hjB.trans (ih (hD_anti (Nat.le_succ j) hn))
  let α : ℕ → ℕ := alphaIndex D
  let c : ℕ → T := fun n ↦ if n ∈ D 0 then a (α n) n else a 0 0
  refine ⟨(c : Filter.Germ (U : Filter ℕ) T), Set.mem_iInter.mpr fun k ↦ ⟨?_, ?_⟩⟩
  · rw [germ_coe_le_iff]
    refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem k) k) ?_
    rintro n ⟨hnk, hn_ge⟩
    have hkn : k ≤ n := not_lt.mp hn_ge
    have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le k) hnk
    have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
    have hkα : k ≤ α n := le_alphaIndex hnk hkn
    change a k n ≤ c n
    simp only [c, hn0, ↓reduceIte]
    exact ha_mono_on hnα hkα
  · rw [germ_coe_le_iff]
    refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem k) k) ?_
    rintro n ⟨hnk, hn_ge⟩
    have hkn : k ≤ n := not_lt.mp hn_ge
    have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le k) hnk
    have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
    have hkα : k ≤ α n := le_alphaIndex hnk hkn
    have hαC : n ∈ C (α n) :=
      Set.mem_iInter₂.mp hnα.2 (α n) (Finset.mem_range.mpr (Nat.lt_succ_self (α n)))
    change c n ≤ b k n
    simp only [c, hn0, ↓reduceIte]
    exact hαC.trans (hb_anti_on hnα hkα)

/-- Theorem 2 (``): for any linear order `T` and any free ultrafilter `U` on `ℕ`,
the ultrapower `Filter.Germ (U : Filter ℕ) T` satisfies Cantor's property. -/
theorem hasCantorProperty_germ (U : Ultrafilter ℕ) (hU : IsFreeUltrafilter U)
    (T : Type*) [LinearOrder T] :
    HasCantorProperty (Filter.Germ (U : Filter ℕ) T) := by
  rw [hasCantorProperty_def]
  intro a b hchain
  have hout : ∀ x : Filter.Germ (U : Filter ℕ) T,
      ((x.out : ℕ → T) : Filter.Germ (U : Filter ℕ) T) = x :=
    fun x ↦ Quotient.out_eq x
  rcases cantor_intersection_nonempty_germ hU (fun k ↦ (a k).out) (fun k ↦ (b k).out) (by
    intro k
    simpa only [hout] using hchain k) with ⟨c, hc⟩
  refine ⟨c, Set.mem_iInter.mpr fun k ↦ ?_⟩
  have hk := Set.mem_iInter.mp hc k
  simpa only [hout] using hk

end CantorProperty

section OpenCompleteness

/-- Sequence-level formulation of Theorem 3: `T` is densely ordered if and only if every nested
chain of open intervals `]overline (a_k), overline (b_k)[` in `Filter.Germ (U : Filter ℕ) T`
with `overline (a_k) ≤ overline (a_{k+1}) < overline (b_{k+1}) ≤ overline (b_k)` has nonempty
intersection. -/
theorem denselyOrdered_iff_open_interval_chain_germ {U : Ultrafilter ℕ} (hU : IsFreeUltrafilter U)
    (T : Type*) [LinearOrder T] :
    DenselyOrdered T ↔
      ∀ a b : ℕ → ℕ → T,
        (∀ k : ℕ,
          (a k : Filter.Germ (U : Filter ℕ) T) ≤ (a (k + 1) : Filter.Germ (U : Filter ℕ) T) ∧
          (a (k + 1) : Filter.Germ (U : Filter ℕ) T) < (b (k + 1) : Filter.Germ (U : Filter ℕ) T) ∧
          (b (k + 1) : Filter.Germ (U : Filter ℕ) T) ≤ (b k : Filter.Germ (U : Filter ℕ) T)) →
        (⋂ k : ℕ, Set.Ioo (a k : Filter.Germ (U : Filter ℕ) T)
          (b k : Filter.Germ (U : Filter ℕ) T)).Nonempty := by
  classical
  constructor
  · intro hdense a b hchain
    let A : ℕ → Set ℕ := fun i ↦ {n : ℕ | a i n ≤ a (i + 1) n}
    let B : ℕ → Set ℕ := fun i ↦ {n : ℕ | b (i + 1) n ≤ b i n}
    let C : ℕ → Set ℕ := fun i ↦ {n : ℕ | a i n < b i n}
    let D : ℕ → Set ℕ := fun k ↦
      (⋂ i ∈ Finset.range k, A i) ∩ (⋂ i ∈ Finset.range k, B i) ∩
        (⋂ i ∈ Finset.range (k + 1), C i)
    have hC_mem : ∀ i : ℕ, C i ∈ U := by
      intro i
      refine (germ_coe_lt_iff U (a i) (b i)).mp ?_
      exact lt_of_le_of_lt (hchain i).1 ((hchain i).2.1.trans_le (hchain i).2.2)
    have hD_mem : ∀ k : ℕ, D k ∈ U := by
      intro k
      refine Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_
      · exact (Filter.biInter_finset_mem (Finset.range k)).mpr fun i _ ↦
          (germ_coe_le_iff U (a i) (a (i + 1))).mp (hchain i).1
      · exact (Filter.biInter_finset_mem (Finset.range k)).mpr fun i _ ↦
          (germ_coe_le_iff U (b (i + 1)) (b i)).mp (hchain i).2.2
      · exact (Filter.biInter_finset_mem (Finset.range (k + 1))).mpr fun i _ ↦ hC_mem i
    have hD_anti : ∀ {l k : ℕ}, l ≤ k → D k ⊆ D l := by
      intro l k hlk n hn
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Set.mem_iInter₂.mpr fun i hi ↦
          Set.mem_iInter₂.mp hn.1.1 i (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hi) hlk))
      · exact Set.mem_iInter₂.mpr fun i hi ↦
          Set.mem_iInter₂.mp hn.1.2 i (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hi) hlk))
      · exact Set.mem_iInter₂.mpr fun i hi ↦
          Set.mem_iInter₂.mp hn.2 i (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hlk 1)))
    have ha_mono_on : ∀ {k m n : ℕ}, n ∈ D k → m ≤ k → a m n ≤ a k n := by
      intro k m n hn hmk
      revert hn
      induction hmk with
      | refl => exact fun _ ↦ le_rfl
      | @step j hmj ih =>
        intro hn
        have hjA : n ∈ A j :=
          Set.mem_iInter₂.mp hn.1.1 j (Finset.mem_range.mpr (Nat.lt_succ_self j))
        exact (ih (hD_anti (Nat.le_succ j) hn)).trans hjA
    have hb_anti_on : ∀ {k m n : ℕ}, n ∈ D k → m ≤ k → b k n ≤ b m n := by
      intro k m n hn hmk
      revert hn
      induction hmk with
      | refl => exact fun _ ↦ le_rfl
      | @step j hmj ih =>
        intro hn
        have hjB : n ∈ B j :=
          Set.mem_iInter₂.mp hn.1.2 j (Finset.mem_range.mpr (Nat.lt_succ_self j))
        exact hjB.trans (ih (hD_anti (Nat.le_succ j) hn))
    let α : ℕ → ℕ := alphaIndex D
    have hbetween : ∀ n : ℕ, n ∈ D 0 → ∃ x : T, a (α n) n < x ∧ x < b (α n) n := by
      intro n hn0
      have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
      have hlt : a (α n) n < b (α n) n :=
        Set.mem_iInter₂.mp hnα.2 (α n) (Finset.mem_range.mpr (Nat.lt_succ_self (α n)))
      exact hdense.dense _ _ hlt
    let c : ℕ → T := fun n ↦
      if hn0 : n ∈ D 0 then Classical.choose (hbetween n hn0) else a 0 0
    refine ⟨(c : Filter.Germ (U : Filter ℕ) T), Set.mem_iInter.mpr fun k ↦ ⟨?_, ?_⟩⟩
    · rw [germ_coe_lt_iff]
      refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem k) k) ?_
      rintro n ⟨hnk, hn_ge⟩
      have hkn : k ≤ n := not_lt.mp hn_ge
      have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le k) hnk
      have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
      have hkα : k ≤ α n := le_alphaIndex hnk hkn
      have hspec := (Classical.choose_spec (hbetween n hn0)).1
      change a k n < c n
      simp only [c, hn0, ↓reduceDIte]
      exact lt_of_le_of_lt (ha_mono_on hnα hkα) hspec
    · rw [germ_coe_lt_iff]
      refine Filter.mem_of_superset (diff_lt_mem_of_isFreeUltrafilter hU (hD_mem k) k) ?_
      rintro n ⟨hnk, hn_ge⟩
      have hkn : k ≤ n := not_lt.mp hn_ge
      have hn0 : n ∈ D 0 := hD_anti (Nat.zero_le k) hnk
      have hnα : n ∈ D (α n) := alphaIndex_mem hD_anti hn0
      have hkα : k ≤ α n := le_alphaIndex hnk hkn
      have hspec := (Classical.choose_spec (hbetween n hn0)).2
      change c n < b k n
      simp only [c, hn0, ↓reduceDIte]
      exact lt_of_lt_of_le hspec (hb_anti_on hnα hkα)
  · intro hopen
    rw [denselyOrdered_iff_everywhereDense]
    intro p q hpq
    by_contra hno
    push Not at hno
    rcases hopen (fun _ _ ↦ p) (fun _ _ ↦ q) (fun _ ↦ ⟨le_rfl,
      (germ_coe_lt_iff U (fun _ ↦ p) (fun _ ↦ q)).mpr
        (Filter.mem_of_superset U.univ_mem fun _ _ ↦ hpq), le_rfl⟩) with ⟨c, hc⟩
    refine Filter.Germ.inductionOn c (fun f hf ↦ ?_) hc
    have hf0 : ((fun _ : ℕ ↦ p : Filter.Germ (U : Filter ℕ) T) <
        (f : Filter.Germ (U : Filter ℕ) T)) ∧
        ((f : Filter.Germ (U : Filter ℕ) T) <
        (fun _ : ℕ ↦ q : Filter.Germ (U : Filter ℕ) T)) := Set.mem_iInter.mp hf 0
    have hp_mem : {n : ℕ | p < f n} ∈ U := (germ_coe_lt_iff U (fun _ ↦ p) f).mp hf0.1
    have hq_mem : {n : ℕ | f n < q} ∈ U := (germ_coe_lt_iff U f (fun _ ↦ q)).mp hf0.2
    rcases Filter.nonempty_of_mem (Filter.inter_mem hp_mem hq_mem) with ⟨n, hpn, hnq⟩
    exact not_lt_of_ge (hno (f n) hpn) hnq

/-- Theorem 3: for any linear order `T` and any free ultrafilter `U` on `ℕ`, `T` is densely
ordered if and only if the ultrapower `Filter.Germ (U : Filter ℕ) T` is open complete. -/
theorem denselyOrdered_iff_isOpenComplete_germ (U : Ultrafilter ℕ) (hU : IsFreeUltrafilter U)
    (T : Type*) [LinearOrder T] :
    DenselyOrdered T ↔ IsOpenComplete (Filter.Germ (U : Filter ℕ) T) := by
  rw [denselyOrdered_iff_open_interval_chain_germ hU T, isOpenComplete_def]
  have hout : ∀ x : Filter.Germ (U : Filter ℕ) T,
      ((x.out : ℕ → T) : Filter.Germ (U : Filter ℕ) T) = x :=
    fun x ↦ Quotient.out_eq x
  constructor
  · intro hseq a b hchain
    rcases hseq (fun k ↦ (a k).out) (fun k ↦ (b k).out) (by
      intro k
      simpa only [hout] using hchain k) with ⟨c, hc⟩
    refine ⟨c, Set.mem_iInter.mpr fun k ↦ ?_⟩
    have hk := Set.mem_iInter.mp hc k
    simpa only [hout] using hk
  · intro hopen a b hchain
    exact hopen (fun k ↦ (a k : Filter.Germ (U : Filter ℕ) T))
      (fun k ↦ (b k : Filter.Germ (U : Filter ℕ) T)) hchain

end OpenCompleteness

end Papers.arxiv_2109_09457
