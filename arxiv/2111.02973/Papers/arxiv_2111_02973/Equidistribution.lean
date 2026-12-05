module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02973.VariantOne
public import Papers.arxiv_2111_02973.VariantTwo

/-!
# Main Bijection Theorems, Generating-Function Equidistribution, and Involution Preimages

This module assembles the headline results of Coopman and Rubey (`arXiv:2111.02973v1`) from both
explicit bijections $\chi_1$ and $\chi_2$ under standard Lean axioms:

1. **Bundled bijections (`chi1Equiv`, `chi2Equiv`)**: equivalences `Perm (Fin n) ≃ Perm (Fin n)`
   wrapping `chi1` and `chi2`, together with `chi1_ne_chi2_fin9` demonstrating that the two
   constructions are distinct bijections on `Fin 9`.
2. **Main refined bijection theorem (``)**: `chi1Equiv_main_theorem`,
   `chi2Equiv_main_theorem`, and the existential statement `exists_bijection_invisibleInversions`
   establishing all five statistic identities simultaneously (descent-view multiset to
   invisible-inversion-bottom multiset, run tops to weak-deficiency positions, run bottoms to
   weak-deficiency values, preservation of global ascents, and left-to-right maxima to cycle
   maxima).
3. **Equidistribution with `13-2(runsort(π))`**: explicit composite bijections
   `vincularRunsortToInvisible1` and `vincularRunsortToInvisible2` sending `π` to
   `χ(π * Fin.revPerm)`, yielding the generating-function identity
   $\sum_{\pi \in \mathfrak{S}_n} q^{\lvert\widecheck{\mathrm{Inv}}(\pi)\rvert} =
   \sum_{\pi \in \mathfrak{S}_n} q^{\lvert 13\text{-}2(\mathrm{runsort}(\pi))\rvert}$
   (`sum_pow_invisibleInversionCount_eq_sum_pow_vincular132Count_runsort`) as well as exact
   count-fiber and multiset-fiber equidistributions (`card_filter_invisibleInversionCount_eq`,
   `card_filter_invisibleInversionBottoms_eq`).
4. **Involution-preimage characterization and inverse fundamental transformation**:
   `IsShortIncreasingTopRuns`, `chi1_mul_self_eq_one_iff`, `chi2_mul_self_eq_one_iff`,
   `chi1_eq_chi2_of_isShortIncreasingTopRuns`, `chi1_apply_of_isShortIncreasingTopRuns`, and
   `chi2_apply_of_isShortIncreasingTopRuns`, proving that for both bijections the preimage of the
   set of involutions consists precisely of permutations whose descending runs all have length at
   most two and strictly increasing maximal elements, on which both $\chi_1$ and $\chi_2$ act by
   fixing singleton runs and transposing two-element runs (the classical Rényi /
   Foata–Schützenberger inverse fundamental transformation).

## Main declarations

- `chi1Equiv`, `chi2Equiv`, `invisibleInversionCount_chi1`, `chi1_ne_chi2_fin9`.
- `chi1Equiv_main_theorem`, `chi2Equiv_main_theorem`, `exists_bijection_invisibleInversions`.
- `vincularRunsortToInvisible1`, `vincularRunsortToInvisible2`,
  `invisibleInversionBottoms_vincularRunsortToInvisible1`,
  `invisibleInversionBottoms_vincularRunsortToInvisible2`,
  `sum_pow_invisibleInversionCount_eq_sum_pow_vincular132Count_runsort`,
  `card_filter_invisibleInversionCount_eq`, `card_filter_invisibleInversionBottoms_eq`.
- `IsShortIncreasingTopRuns`, `isShortIncreasingTopRuns_iff_sets`,
  `chi1_mul_self_eq_one_iff`, `chi2_mul_self_eq_one_iff`,
  `chi1_eq_chi2_of_isShortIncreasingTopRuns`,
  `chiE_toFun_of_forall_descRuns_length_le_two`,
  `chi1_apply_of_isShortIncreasingTopRuns`, `chi2_apply_of_isShortIncreasingTopRuns`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`), Section 1:
  * Display generating-function identity (Section 1):
    `sum_pow_invisibleInversionCount_eq_sum_pow_vincular132Count_runsort`,
    `card_filter_invisibleInversionCount_eq`, `card_filter_invisibleInversionBottoms_eq`.
  * ``: `chi1Equiv_main_theorem`, `chi2Equiv_main_theorem`,
    `exists_bijection_invisibleInversions`.
  * Section 1 involution & fundamental-transformation remark: `IsShortIncreasingTopRuns`,
    `chi1_mul_self_eq_one_iff`, `chi2_mul_self_eq_one_iff`,
    `chi1_eq_chi2_of_isShortIncreasingTopRuns`, `chi1_apply_of_isShortIncreasingTopRuns`,
    `chi2_apply_of_isShortIncreasingTopRuns`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

/-! ### 1. Bundled bijections and main theorem (``) -/

section MainTheorem

variable {n : ℕ}

/-- The invisible inversion count of `chi1 π` equals the descent-view count of `π`. -/
@[simp, grind =]
theorem invisibleInversionCount_chi1 (π : Perm (Fin n)) :
    invisibleInversionCount (chi1 π) = descentViewCount π := by
  rw [← card_invisibleInversionBottoms, invisibleInversionBottoms_chi1, card_descentViewBottoms]

/-- First-variant bundled bijection $\chi_1 : \mathfrak{S}_n \simeq \mathfrak{S}_n$. -/
noncomputable def chi1Equiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  Equiv.ofBijective chi1 chi1_bijective

/-- Definitional unfolding of `chi1Equiv`. -/
lemma chi1Equiv_def (n : ℕ) : chi1Equiv n = Equiv.ofBijective chi1 chi1_bijective := rfl

@[simp, grind =]
lemma chi1Equiv_apply (π : Perm (Fin n)) : chi1Equiv n π = chi1 π := rfl

@[simp, grind =]
lemma chi1Equiv_symm_apply_chi1 (π : Perm (Fin n)) : (chi1Equiv n).symm (chi1 π) = π :=
  (chi1Equiv n).symm_apply_apply π

@[simp, grind =]
lemma chi1_chi1Equiv_symm_apply (σ : Perm (Fin n)) : chi1 ((chi1Equiv n).symm σ) = σ :=
  (chi1Equiv n).apply_symm_apply σ

/-- Second-variant bundled bijection $\chi_2 : \mathfrak{S}_n \simeq \mathfrak{S}_n$. -/
noncomputable def chi2Equiv (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  Equiv.ofBijective chi2 chi2_bijective

/-- Definitional unfolding of `chi2Equiv`. -/
lemma chi2Equiv_def (n : ℕ) : chi2Equiv n = Equiv.ofBijective chi2 chi2_bijective := rfl

@[simp, grind =]
lemma chi2Equiv_apply (π : Perm (Fin n)) : chi2Equiv n π = chi2 π := rfl

@[simp, grind =]
lemma chi2Equiv_symm_apply_chi2 (π : Perm (Fin n)) : (chi2Equiv n).symm (chi2 π) = π :=
  (chi2Equiv n).symm_apply_apply π

@[simp, grind =]
lemma chi2_chi2Equiv_symm_apply (σ : Perm (Fin n)) : chi2 ((chi2Equiv n).symm σ) = σ :=
  (chi2Equiv n).apply_symm_apply σ

/-- All five refined statistic identities for the first-variant bijection `chi1Equiv n`:
1. `descentViewBottoms π = invisibleInversionBottoms (chi1Equiv n π)`,
2. `runTopSet π = weakDeficiencySet (chi1Equiv n π)`,
3. `runBottomSet π = weakDeficiencyValues (chi1Equiv n π)`,
4. `globalAscents π = globalAscents (chi1Equiv n π)`, and
5. `leftToRightMaxValues π = cycleMaxima (chi1Equiv n π)`. -/
theorem chi1Equiv_main_theorem (π : Perm (Fin n)) :
    descentViewBottoms π = invisibleInversionBottoms (chi1Equiv n π) ∧
      runTopSet π = weakDeficiencySet (chi1Equiv n π) ∧
      runBottomSet π = weakDeficiencyValues (chi1Equiv n π) ∧
      globalAscents π = globalAscents (chi1Equiv n π) ∧
      leftToRightMaxValues π = cycleMaxima (chi1Equiv n π) :=
  ⟨(invisibleInversionBottoms_chi1 π).symm,
    (weakDeficiencySet_chi1 π).symm,
    (weakDeficiencyValues_chi1 π).symm,
    (globalAscents_chi1 π).symm,
    (cycleMaxima_chi1 π).symm⟩

/-- All five refined statistic identities for the second-variant bijection `chi2Equiv n`:
1. `descentViewBottoms π = invisibleInversionBottoms (chi2Equiv n π)`,
2. `runTopSet π = weakDeficiencySet (chi2Equiv n π)`,
3. `runBottomSet π = weakDeficiencyValues (chi2Equiv n π)`,
4. `globalAscents π = globalAscents (chi2Equiv n π)`, and
5. `leftToRightMaxValues π = cycleMaxima (chi2Equiv n π)`. -/
theorem chi2Equiv_main_theorem (π : Perm (Fin n)) :
    descentViewBottoms π = invisibleInversionBottoms (chi2Equiv n π) ∧
      runTopSet π = weakDeficiencySet (chi2Equiv n π) ∧
      runBottomSet π = weakDeficiencyValues (chi2Equiv n π) ∧
      globalAscents π = globalAscents (chi2Equiv n π) ∧
      leftToRightMaxValues π = cycleMaxima (chi2Equiv n π) :=
  ⟨(invisibleInversionBottoms_chi2 π).symm,
    (weakDeficiencySet_chi2 π).symm,
    (weakDeficiencyValues_chi2 π).symm,
    (globalAscents_chi2 π).symm,
    (cycleMaxima_chi2 π).symm⟩

/-- Existence of a bijection $\chi : \mathfrak{S}_n \simeq \mathfrak{S}_n$ simultaneously sending
the multiset of descent views to the multiset of invisible inversion bottoms, run tops to weak
deficiency positions, run bottoms to weak deficiency values, global ascents to global ascents,
and left-to-right maximum values to cycle maxima. -/
theorem exists_bijection_invisibleInversions (n : ℕ) :
    ∃ χ : Perm (Fin n) ≃ Perm (Fin n), ∀ π : Perm (Fin n),
      descentViewBottoms π = invisibleInversionBottoms (χ π) ∧
        runTopSet π = weakDeficiencySet (χ π) ∧
        runBottomSet π = weakDeficiencyValues (χ π) ∧
        globalAscents π = globalAscents (χ π) ∧
        leftToRightMaxValues π = cycleMaxima (χ π) :=
  ⟨chi1Equiv n, chi1Equiv_main_theorem⟩

/-- The two variants `chi1` and `chi2` are genuinely distinct bijections on `Fin 9`, differing on
the running example `[4, 1, 8, 5, 7, 6, 2, 0, 3]`. -/
theorem chi1_ne_chi2_fin9 : (chi1 : Perm (Fin 9) → Perm (Fin 9)) ≠ chi2 := by
  intro h
  have hne :
      chi1 (ofWord ([4, 1, 8, 5, 7, 6, 2, 0, 3] : List (Fin 9)) (by decide)) 3 ≠
        chi2 (ofWord ([4, 1, 8, 5, 7, 6, 2, 0, 3] : List (Fin 9)) (by decide)) 3 := by
    decide
  exact hne (congrArg (fun (f : Perm (Fin 9) → Perm (Fin 9)) ↦
    f (ofWord ([4, 1, 8, 5, 7, 6, 2, 0, 3] : List (Fin 9)) (by decide)) 3) h)

end MainTheorem

/-! ### 2. Equidistribution with `13-2(runsort(π))` -/

section Equidistribution

variable {n : ℕ}

private lemma mul_revPerm_mul_revPerm (π : Perm (Fin n)) :
    (π * Fin.revPerm) * Fin.revPerm = π := by
  ext i
  simp [Perm.mul_apply]

/-- First-variant composite bijection $\pi \mapsto \chi_1(\pi \cdot \mathrm{revPerm})$ sending
`13-2` bottoms of `runsort π` to invisible inversion bottoms. -/
noncomputable def vincularRunsortToInvisible1 (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  (Equiv.mulRight (Fin.revPerm : Perm (Fin n))).trans (chi1Equiv n)

/-- Evaluation formula for `vincularRunsortToInvisible1`. -/
@[simp, grind =]
lemma vincularRunsortToInvisible1_apply (π : Perm (Fin n)) :
    vincularRunsortToInvisible1 n π = chi1 (π * Fin.revPerm) := rfl

/-- Second-variant composite bijection $\pi \mapsto \chi_2(\pi \cdot \mathrm{revPerm})$ sending
`13-2` bottoms of `runsort π` to invisible inversion bottoms. -/
noncomputable def vincularRunsortToInvisible2 (n : ℕ) : Perm (Fin n) ≃ Perm (Fin n) :=
  (Equiv.mulRight (Fin.revPerm : Perm (Fin n))).trans (chi2Equiv n)

/-- Evaluation formula for `vincularRunsortToInvisible2`. -/
@[simp, grind =]
lemma vincularRunsortToInvisible2_apply (π : Perm (Fin n)) :
    vincularRunsortToInvisible2 n π = chi2 (π * Fin.revPerm) := rfl

/-- `vincularRunsortToInvisible1` transports the multiset of `13-2` bottoms of `runsort π` to the
multiset of invisible inversion bottoms. -/
@[grind =]
theorem invisibleInversionBottoms_vincularRunsortToInvisible1 (π : Perm (Fin n)) :
    invisibleInversionBottoms (vincularRunsortToInvisible1 n π) =
      vincular132Bottoms (runsort π) := by
  rw [vincularRunsortToInvisible1_apply, invisibleInversionBottoms_chi1,
    descentViewBottoms_eq_vincular132Bottoms_runsort_reverse, mul_revPerm_mul_revPerm]

/-- `vincularRunsortToInvisible2` transports the multiset of `13-2` bottoms of `runsort π` to the
multiset of invisible inversion bottoms. -/
@[grind =]
theorem invisibleInversionBottoms_vincularRunsortToInvisible2 (π : Perm (Fin n)) :
    invisibleInversionBottoms (vincularRunsortToInvisible2 n π) =
      vincular132Bottoms (runsort π) := by
  rw [vincularRunsortToInvisible2_apply, invisibleInversionBottoms_chi2,
    descentViewBottoms_eq_vincular132Bottoms_runsort_reverse, mul_revPerm_mul_revPerm]

/-- `vincularRunsortToInvisible1` sends the `13-2` count of `runsort π` to the invisible inversion
count. -/
@[grind =]
theorem invisibleInversionCount_vincularRunsortToInvisible1 (π : Perm (Fin n)) :
    invisibleInversionCount (vincularRunsortToInvisible1 n π) =
      vincular132Count (runsort π) := by
  rw [← card_invisibleInversionBottoms, invisibleInversionBottoms_vincularRunsortToInvisible1,
    card_vincular132Bottoms]

/-- `vincularRunsortToInvisible2` sends the `13-2` count of `runsort π` to the invisible inversion
count. -/
@[grind =]
theorem invisibleInversionCount_vincularRunsortToInvisible2 (π : Perm (Fin n)) :
    invisibleInversionCount (vincularRunsortToInvisible2 n π) =
      vincular132Count (runsort π) := by
  rw [← card_invisibleInversionBottoms, invisibleInversionBottoms_vincularRunsortToInvisible2,
    card_vincular132Bottoms]

/-- Generating-function equidistribution identity over any commutative semiring `R`:
$\sum_{\pi \in \mathfrak{S}_n} q^{\lvert\widecheck{\mathrm{Inv}}(\pi)\rvert} =
\sum_{\pi \in \mathfrak{S}_n} q^{\lvert 13\text{-}2(\mathrm{runsort}(\pi))\rvert}$. -/
theorem sum_pow_invisibleInversionCount_eq_sum_pow_vincular132Count_runsort
    {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (∑ π : Perm (Fin n), q ^ invisibleInversionCount π) =
      ∑ π : Perm (Fin n), q ^ vincular132Count (runsort π) := by
  rw [← Equiv.sum_comp (vincularRunsortToInvisible1 n)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [invisibleInversionCount_vincularRunsortToInvisible1]

/-- Exact fiber-cardinality equidistribution of `invisibleInversionCount` and
`vincular132Count ∘ runsort` on `Perm (Fin n)`. -/
theorem card_filter_invisibleInversionCount_eq (n k : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ invisibleInversionCount π = k).card =
      (Finset.univ.filter fun π : Perm (Fin n) ↦ vincular132Count (runsort π) = k).card := by
  symm
  refine Finset.card_bij (fun π _ ↦ vincularRunsortToInvisible1 n π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rwa [invisibleInversionCount_vincularRunsortToInvisible1]
  · intro π₁ _ π₂ _ h
    exact (vincularRunsortToInvisible1 n).injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(vincularRunsortToInvisible1 n).symm σ, ?_,
      (vincularRunsortToInvisible1 n).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← invisibleInversionCount_vincularRunsortToInvisible1,
      (vincularRunsortToInvisible1 n).apply_symm_apply, hσ]

/-- Exact multiset-level equidistribution of `invisibleInversionBottoms` and
`vincular132Bottoms ∘ runsort` on `Perm (Fin n)`. -/
theorem card_filter_invisibleInversionBottoms_eq (n : ℕ) (M : Multiset (Fin n)) :
    (Finset.univ.filter fun π : Perm (Fin n) ↦ invisibleInversionBottoms π = M).card =
      (Finset.univ.filter fun π : Perm (Fin n) ↦ vincular132Bottoms (runsort π) = M).card := by
  symm
  refine Finset.card_bij (fun π _ ↦ vincularRunsortToInvisible1 n π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rwa [invisibleInversionBottoms_vincularRunsortToInvisible1]
  · intro π₁ _ π₂ _ h
    exact (vincularRunsortToInvisible1 n).injective h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨(vincularRunsortToInvisible1 n).symm σ, ?_,
      (vincularRunsortToInvisible1 n).apply_symm_apply σ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← invisibleInversionBottoms_vincularRunsortToInvisible1,
      (vincularRunsortToInvisible1 n).apply_symm_apply, hσ]

end Equidistribution

/-! ### 3. Preimage of involutions under $\chi_1$ and $\chi_2$ -/

section Involutions

variable {n : ℕ}

/-- A permutation `π : Perm (Fin n)` has short increasing-top descending runs if every descending
run of `π` has length at most `2` and the sequence of maximal elements (heads) of its descending
runs is strictly increasing from left to right. -/
def IsShortIncreasingTopRuns (π : Perm (Fin n)) : Prop :=
  (∀ r ∈ descRuns π, r.length ≤ 2) ∧ ((descRuns π).filterMap List.head?).Pairwise (· < ·)

/-- Decidability of `IsShortIncreasingTopRuns`. -/
instance instDecidableIsShortIncreasingTopRuns (π : Perm (Fin n)) :
    Decidable (IsShortIncreasingTopRuns π) :=
  inferInstanceAs (Decidable
    ((∀ r ∈ descRuns π, r.length ≤ 2) ∧ ((descRuns π).filterMap List.head?).Pairwise (· < ·)))

/-- Definitional unfolding of `IsShortIncreasingTopRuns`. -/
@[simp, grind =]
theorem isShortIncreasingTopRuns_iff (π : Perm (Fin n)) :
    IsShortIncreasingTopRuns π ↔
      (∀ r ∈ descRuns π, r.length ≤ 2) ∧
        ((descRuns π).filterMap List.head?).Pairwise (· < ·) :=
  Iff.rfl

private lemma head_or_getLast_of_length_le_two {α : Type*} {r : List α} (hr : r ≠ [])
    (hle : r.length ≤ 2) {v : α} (hv : v ∈ r) :
    r.head hr = v ∨ r.getLast hr = v := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
  · exact absurd rfl hr
  · simp only [List.mem_singleton] at hv; exact Or.inl hv.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv.imp Eq.symm Eq.symm
  · simp at hle

private lemma getLast_le_of_isChain_gt {α : Type*} [LinearOrder α] {l : List α}
    (hl : l ≠ []) (hcl : l.IsChain (· > ·)) {y : α} (hy : y ∈ l) : l.getLast hl ≤ y := by
  induction l generalizing y with
  | nil => exact absurd rfl hl
  | cons u us ih => cases us with
    | nil => simp only [List.mem_singleton] at hy; subst hy; simp
    | cons w ws =>
      rw [List.isChain_cons_cons] at hcl; rw [List.getLast_cons_cons]
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (ih (List.cons_ne_nil _ _) hcl.2 List.mem_cons_self).trans hcl.1.le
      · exact ih (List.cons_ne_nil _ _) hcl.2 hy'

private lemma forall_descRuns_length_le_two_iff (π : Perm (Fin n)) :
    (∀ r ∈ descRuns π, r.length ≤ 2) ↔ runTopSet π ∪ runBottomSet π = Finset.univ := by
  constructor
  · intro hlen
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, ← runTopOf_eq_self_iff,
      ← runBottomOf_eq_self_iff, runTopOf_def, runBottomOf_def]
    exact head_or_getLast_of_length_le_two
      (ne_nil_of_mem_descRuns (descRunOf_mem_descRuns π v))
      (hlen (descRunOf π v) (descRunOf_mem_descRuns π v)) (mem_descRunOf_self π v)
  · intro huniv r hr
    by_contra hgt
    rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
    · simp at hgt
    · simp at hgt
    · simp at hgt
    · have hc := isChain_gt_of_mem_descRuns hr
      rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      have hdesc : descRunOf π b = a :: b :: c :: xs :=
        (eq_descRunOf_of_mem hr (by simp)).symm
      have hb_univ : b ∈ runTopSet π ∪ runBottomSet π := huniv ▸ Finset.mem_univ b
      rw [Finset.mem_union, ← runTopOf_eq_self_iff, ← runBottomOf_eq_self_iff,
        runTopOf_def, runBottomOf_def] at hb_univ
      rcases hb_univ with htop | hbot
      · simp only [hdesc, List.head_cons] at htop
        exact hc.1.ne htop.symm
      · have hlast_le : (a :: b :: c :: xs).getLast (List.cons_ne_nil _ _) ≤ c := by
          simpa [List.getLast_cons_cons] using getLast_le_of_isChain_gt
            (l := b :: c :: xs) (List.cons_ne_nil _ _) (List.isChain_cons_cons.mpr hc.2) (by simp)
        have hbot' : (a :: b :: c :: xs).getLast (List.cons_ne_nil _ _) = b := by
          simpa [hdesc] using hbot
        exact absurd (lt_of_le_of_lt (hbot' ▸ hlast_le) hc.2.1) (lt_irrefl _)

private lemma idxOf_toWord_apply_eq {π : Perm (Fin n)} (i : Fin n) :
    π.toWord.idxOf (π i) = i.val := by
  have hlen : i.val < π.toWord.length := by rw [length_toWord]; exact i.isLt
  conv_lhs => rw [← getElem_toWord π i.val hlen]
  exact π.nodup_toWord.idxOf_getElem i.val hlen

private lemma idxOf_flatten_lt_of_getElem_lt {α : Type*} [DecidableEq α]
    {L : List (List α)} (hnd : L.flatten.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i < j)
    {x y : α} (hx : x ∈ L[i]) (hy : y ∈ L[j]) :
    L.flatten.idxOf x < L.flatten.idxOf y := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons r rs ih =>
    rw [List.flatten_cons] at hnd ⊢
    have hnot : ∀ {k : ℕ} (hk : k < rs.length) {z : α}, z ∈ rs[k] → z ∉ r :=
      fun {k} hk {z} hz hzr ↦ (List.nodup_append.mp hnd).2.2 z hzr z
        (List.mem_flatten.mpr ⟨rs[k], List.getElem_mem hk, hz⟩) rfl
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < rs.length := Nat.lt_of_succ_lt_succ hj
      have hy' : y ∈ rs[j'] := by simpa using hy
      cases i with
      | zero =>
        have hx' : x ∈ r := by simpa using hx
        rw [List.idxOf_append, ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
          List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h (hnot hj' hy')]
        exact lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx') (Nat.le_add_left _ _)
      | succ i' =>
        have hi' : i' < rs.length := Nat.lt_of_succ_lt_succ hi
        have hx' : x ∈ rs[i'] := by simpa using hx
        rw [List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h (hnot hi' hx'),
          List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h (hnot hj' hy')]
        exact Nat.add_lt_add_right
          (ih (List.nodup_append.mp hnd).2.1 hi' hj' (Nat.lt_of_succ_lt_succ hij) hx' hy') r.length

private lemma filterMap_head_eq_map_head (π : Perm (Fin n)) :
    (descRuns π).filterMap List.head? =
      (descRuns π).attach.map fun r ↦ r.1.head (ne_nil_of_mem_descRuns r.2) := by
  have haux : ∀ (L : List (List (Fin n))) (hne : ∀ r ∈ L, r ≠ []),
      L.filterMap List.head? = L.attach.map fun r ↦ r.1.head (hne r.1 r.2) := by
    intro L hne; induction L with
    | nil => rfl
    | cons r rs ih =>
      rw [List.filterMap_cons, List.head?_eq_some_head (hne r List.mem_cons_self),
        List.attach_cons, List.map_cons, List.map_map,
        ih (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs))]
      rfl
  exact haux (descRuns π) fun _ hr ↦ ne_nil_of_mem_descRuns hr

private lemma pairwise_head_descRuns_iff (π : Perm (Fin n)) :
    ((descRuns π).filterMap List.head?).Pairwise (· < ·) ↔
      leftToRightMaxValues π = runTopSet π := by
  rw [filterMap_head_eq_map_head, List.pairwise_map]
  constructor
  · intro hpw
    ext t
    constructor
    · intro ht
      exact ((mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero π t).mp ht).1
    · intro ht
      rw [mem_leftToRightMaxValues_iff]
      intro i hi
      let r_t := descRunOf π t
      let r_i := descRunOf π (π i)
      have hrt_mem : r_t ∈ descRuns π := descRunOf_mem_descRuns π t
      have hri_mem : r_i ∈ descRuns π := descRunOf_mem_descRuns π (π i)
      have hrt_head : r_t.head (ne_nil_of_mem_descRuns hrt_mem) = t :=
        (runTopOf_eq_self_iff π t).mpr ht
      have hri_le : π i ≤ r_i.head (ne_nil_of_mem_descRuns hri_mem) := self_le_runTopOf π (π i)
      have hidx_word : π.toWord.idxOf (π i) < π.toWord.idxOf t := by
        have ht_idx : π.toWord.idxOf t = (π.symm t).val := by
          simpa using idxOf_toWord_apply_eq (π := π) (π.symm t)
        rw [idxOf_toWord_apply_eq, ht_idx]; exact Fin.lt_def.mp hi
      obtain ⟨ki, hki, hri_eq⟩ := List.mem_iff_getElem.mp hri_mem
      obtain ⟨kt, hkt, hrt_eq⟩ := List.mem_iff_getElem.mp hrt_mem
      have hki_lt_kt : ki < kt := by
        rcases lt_trichotomy ki kt with hlt | rfl | hgt
        · exact hlt
        · have hsame : r_i = r_t := hri_eq.symm.trans hrt_eq
          have hmem_pi : π i ∈ r_t := hsame ▸ mem_descRunOf_self π (π i)
          have hle_rt : π i ≤ r_t.head (ne_nil_of_mem_descRuns hrt_mem) := by
            have hc : ∀ {u v : List (Fin n)} (he : u = v) (hu : u ≠ []) (hv : v ≠ []),
                u.head hu = v.head hv := fun he _ _ ↦ by subst he; rfl
            exact hri_le.trans_eq (hc hsame _ _)
          have hle_t : π i ≤ t := hle_rt.trans_eq hrt_head
          rcases lt_or_eq_of_le hle_t with hlt_v | heq_v
          · cases hr_t : r_t with
            | nil => exact absurd hr_t (ne_nil_of_mem_descRuns hrt_mem)
            | cons a xs =>
              have ha_eq : a = t := by
                have h := hrt_head; simp only [hr_t, List.head_cons] at h; exact h
              obtain ⟨l₁, l₂, hflat⟩ := List.mem_iff_append.mp hrt_mem
              have hflat_w : π.toWord = l₁.flatten ++ (t :: xs) ++ l₂.flatten := by
                rw [← flatten_descRuns, hflat]; simp [hr_t, ha_eq]
              have hx_xs : π i ∈ xs := by
                rw [hr_t, ha_eq] at hmem_pi
                exact (List.mem_cons.mp hmem_pi).resolve_left hlt_v.ne
              have hnd_w := π.nodup_toWord
              rw [hflat_w, List.append_assoc] at hnd_w hidx_word
              have ht_not_l1 : t ∉ l₁.flatten :=
                fun hm ↦ (List.nodup_append.mp hnd_w).2.2 t hm t (by simp) rfl
              have hpi_not_l1 : π i ∉ l₁.flatten :=
                fun hm ↦ (List.nodup_append.mp hnd_w).2.2 (π i) hm (π i)
                  (List.mem_append_left _ (List.mem_cons_of_mem t hx_xs)) rfl
              have hidx1 : (l₁.flatten ++ (t :: xs ++ l₂.flatten)).idxOf (π i) =
                  (t :: xs ++ l₂.flatten).idxOf (π i) + l₁.flatten.length := by
                rw [List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h hpi_not_l1]
              have hidx2 : (l₁.flatten ++ (t :: xs ++ l₂.flatten)).idxOf t =
                  (t :: xs ++ l₂.flatten).idxOf t + l₁.flatten.length := by
                rw [List.idxOf_append, ite_eq_right_iff.mpr fun h ↦ absurd h ht_not_l1]
              rw [hidx1, hidx2] at hidx_word
              simp only [List.cons_append, List.idxOf_cons_self,
                List.idxOf_cons_ne _ hlt_v.ne'] at hidx_word
              omega
          · exact absurd ((π.eq_symm_apply).mpr heq_v) hi.ne
        · have ht_get : t ∈ (descRuns π)[kt] := by
            rw [hrt_eq]; exact mem_descRunOf_self π t
          have hpi_get : π i ∈ (descRuns π)[ki] := by
            rw [hri_eq]; exact mem_descRunOf_self π (π i)
          have hrev := idxOf_flatten_lt_of_getElem_lt
            (by rw [flatten_descRuns]; exact π.nodup_toWord) hkt hki hgt ht_get hpi_get
          rw [flatten_descRuns] at hrev
          exact absurd (hidx_word.trans hrev) (lt_irrefl _)
      have hpw_get := List.pairwise_iff_getElem.mp hpw ki kt
        (by simpa using hki) (by simpa using hkt) hki_lt_kt
      simp only [List.getElem_attach] at hpw_get
      have hhead_lt : r_i.head (ne_nil_of_mem_descRuns hri_mem) <
          r_t.head (ne_nil_of_mem_descRuns hrt_mem) := by
        have hc : ∀ {u v : List (Fin n)} (he : u = v) (hu : u ≠ []) (hv : v ≠ []),
            u.head hu = v.head hv := fun he _ _ ↦ by subst he; rfl
        rwa [hc hri_eq _ _, hc hrt_eq _ _] at hpw_get
      exact lt_of_le_of_lt hri_le (hhead_lt.trans_eq hrt_head)
  · intro heq
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_attach] at hi hj
    simp only [List.getElem_attach]
    let r₁ := (descRuns π)[i]
    let r₂ := (descRuns π)[j]
    have hr₁_mem : r₁ ∈ descRuns π := List.getElem_mem hi
    have hr₂_mem : r₂ ∈ descRuns π := List.getElem_mem hj
    let t₁ := r₁.head (ne_nil_of_mem_descRuns hr₁_mem)
    let t₂ := r₂.head (ne_nil_of_mem_descRuns hr₂_mem)
    have ht₂_top : t₂ ∈ runTopSet π := (mem_runTopSet_iff_exists π t₂).mpr ⟨r₂, hr₂_mem, rfl⟩
    have ht₂_lrm : t₂ ∈ leftToRightMaxValues π := heq.symm ▸ ht₂_top
    have hidx_lt := idxOf_flatten_lt_of_getElem_lt
      (by rw [flatten_descRuns]; exact π.nodup_toWord) hi hj hij
      (List.head_mem (ne_nil_of_mem_descRuns hr₁_mem))
      (List.head_mem (ne_nil_of_mem_descRuns hr₂_mem))
    rw [flatten_descRuns] at hidx_lt
    have ht₁_idx : π.toWord.idxOf t₁ = (π.symm t₁).val := by
      simpa using idxOf_toWord_apply_eq (π := π) (π.symm t₁)
    have ht₂_idx : π.toWord.idxOf t₂ = (π.symm t₂).val := by
      simpa using idxOf_toWord_apply_eq (π := π) (π.symm t₂)
    rw [ht₁_idx, ht₂_idx] at hidx_lt
    have hpos_lt : π.symm t₁ < π.symm t₂ := Fin.lt_def.mpr hidx_lt
    simpa [t₁, t₂] using (mem_leftToRightMaxValues_iff π t₂).mp ht₂_lrm (π.symm t₁) hpos_lt

/-- Set-level characterization of `IsShortIncreasingTopRuns`: every element is a run top or run
bottom of `π`, and every run top of `π` is a left-to-right maximum value. -/
theorem isShortIncreasingTopRuns_iff_sets (π : Perm (Fin n)) :
    IsShortIncreasingTopRuns π ↔
      runTopSet π ∪ runBottomSet π = Finset.univ ∧ leftToRightMaxValues π = runTopSet π := by
  rw [isShortIncreasingTopRuns_iff, forall_descRuns_length_le_two_iff, pairwise_head_descRuns_iff]

private lemma mul_self_eq_one_iff_weakDeficiency_cycleMaxima (σ : Perm (Fin n)) :
    σ * σ = 1 ↔
      weakDeficiencySet σ ∪ weakDeficiencyValues σ = Finset.univ ∧
        weakDeficiencySet σ = cycleMaxima σ := by
  constructor
  · intro hinv
    have happly : ∀ x : Fin n, σ (σ x) = x := fun x ↦ by
      simpa [Perm.mul_apply] using Perm.ext_iff.mp hinv x
    have hsymm : ∀ x : Fin n, σ.symm x = σ x :=
      fun x ↦ (σ.symm_apply_eq).mpr (happly x).symm
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_weakDeficiencySet_iff,
        mem_weakDeficiencyValues_iff, hsymm]
      exact le_total (σ x) x
    · ext v
      rw [mem_weakDeficiencySet_iff, cycleMaxima_def, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, isCycleMax_iff_forall_pow_le]
      refine ⟨fun hv k ↦ ?_, fun hk ↦ by simpa using hk 1⟩
      have hpow : ∀ m : ℕ, (σ ^ m) v = v ∨ (σ ^ m) v = σ v := by
        intro m; induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply]
          exact ih.elim (fun h ↦ Or.inr (congrArg σ h))
            (fun h ↦ Or.inl ((congrArg σ h).trans (happly v)))
      rcases hpow k with h | h
      · rw [h]
      · rw [h]; exact hv
  · rintro ⟨huniv, hmax⟩
    ext x
    simp only [Perm.mul_apply, Perm.one_apply]
    let O := σ.permOrbit x
    let t := O.max' (σ.permOrbit_nonempty x)
    have ht_mem_O : t ∈ O := Finset.max'_mem O (σ.permOrbit_nonempty x)
    have hstep_O : ∀ {w : Fin n}, w ∈ O → σ w ∈ O := by
      intro w hw
      have h := σ.pow_apply_mem_permOrbit hw 1
      rwa [pow_one] at h
    have hwd_eq_t : ∀ u ∈ O, u ∈ weakDeficiencySet σ → u = t := by
      intro u huO hu_wd
      have hu_cm : u ∈ cycleMaxima σ := hmax ▸ hu_wd
      have hsame : σ.permOrbit u = O :=
        permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp huO).symm
      have ht_le_u : t ≤ u := (mem_cycleMaxima_iff σ u).mp hu_cm t (hsame.symm ▸ ht_mem_O)
      exact le_antisymm (Finset.le_max' O u huO) ht_le_u
    have hmap_ne_t : ∀ z ∈ O, z ≠ t → σ z = t := by
      intro z hzO hzt
      have hz_not_wd : z ∉ weakDeficiencySet σ := fun hwd ↦ hzt (hwd_eq_t z hzO hwd)
      have hz_lt : z < σ z := lt_of_not_ge (mt (mem_weakDeficiencySet_iff σ z).mpr hz_not_wd)
      have hsz_not_wdv : σ z ∉ weakDeficiencyValues σ := by
        rw [mem_weakDeficiencyValues_iff, symm_apply_apply]
        exact not_le_of_gt hz_lt
      have hsz_univ : σ z ∈ weakDeficiencySet σ ∪ weakDeficiencyValues σ :=
        huniv ▸ Finset.mem_univ (σ z)
      have hsz_wd : σ z ∈ weakDeficiencySet σ :=
        (Finset.mem_union.mp hsz_univ).resolve_right hsz_not_wdv
      exact hwd_eq_t (σ z) (hstep_O hzO) hsz_wd
    by_cases hxt : x = t
    · by_cases hst : σ x = t
      · rw [hst, ← hxt, hst, ← hxt]
      · rw [hmap_ne_t (σ x) (hstep_O (σ.self_mem_permOrbit x)) hst, ← hxt]
    · have hsx : σ x = t := hmap_ne_t x (σ.self_mem_permOrbit x) hxt
      have hst_ne : σ t ≠ t := fun hst ↦ hxt (σ.injective (hsx.trans hst.symm))
      have hsst : σ (σ t) = t := hmap_ne_t (σ t) (hstep_O ht_mem_O) hst_ne
      have hst_eq_x : σ t = x := σ.injective (hsst.trans hsx.symm)
      rw [hsx, hst_eq_x]

/-- Under the first-variant bijection `chi1`, `chi1 π` is an involution if and only if every
descending run of `π` has length at most two and the maximal elements of the descending runs of
`π` are strictly increasing. -/
theorem chi1_mul_self_eq_one_iff (π : Perm (Fin n)) :
    chi1 π * chi1 π = 1 ↔ IsShortIncreasingTopRuns π := by
  rw [mul_self_eq_one_iff_weakDeficiency_cycleMaxima, isShortIncreasingTopRuns_iff_sets,
    weakDeficiencySet_chi1, weakDeficiencyValues_chi1, cycleMaxima_chi1, eq_comm (a := runTopSet π)]

/-- Under the second-variant bijection `chi2`, `chi2 π` is an involution if and only if every
descending run of `π` has length at most two and the maximal elements of the descending runs of
`π` are strictly increasing. -/
theorem chi2_mul_self_eq_one_iff (π : Perm (Fin n)) :
    chi2 π * chi2 π = 1 ↔ IsShortIncreasingTopRuns π := by
  rw [mul_self_eq_one_iff_weakDeficiency_cycleMaxima, isShortIncreasingTopRuns_iff_sets,
    weakDeficiencySet_chi2, weakDeficiencyValues_chi2, cycleMaxima_chi2, eq_comm (a := runTopSet π)]

/-- Whenever every run top of `π` is a left-to-right maximum (in particular when
`IsShortIncreasingTopRuns π` holds), both variants execute the self-closing step at every run top
and therefore satisfy `chi1 π = chi2 π`. -/
theorem chi1_eq_chi2_of_leftToRightMaxValues_eq_runTopSet {π : Perm (Fin n)}
    (hlrm : leftToRightMaxValues π = runTopSet π) : chi1 π = chi2 π := by
  have htops : chi2Tops π = chi1Tops π := by rw [chi2Tops_def, chi1Tops_def]
  have hchain : ∀ k (hk : k ≤ (chi1Tops π).length),
      chi1ChainAux π k = chi2ChainAux π k := by
    intro k; induction k with
    | zero => intro _; simp [chi1ChainAux_zero, chi2ChainAux_zero]
    | succ k ih =>
      intro hk_succ
      have hk1 : k < (chi1Tops π).length := hk_succ
      have hk2 : k < (chi2Tops π).length := htops.symm ▸ hk1
      have ih_k := ih hk1.le
      let r1 : Fin (chi1Tops π).length := ⟨k, hk1⟩
      let r2 : Fin (chi2Tops π).length := ⟨k, hk2⟩
      have ht_eq : (chi2Tops π)[k]'hk2 = (chi1Tops π)[k]'hk1 := by
        have hc : ∀ {l₁ l₂ : List (Fin n)} (h : l₁ = l₂) (h₁ : k < l₁.length) (h₂ : k < l₂.length),
            l₁[k]'h₁ = l₂[k]'h₂ := fun h _ _ ↦ by subst h; rfl
        exact hc htops hk2 hk1
      let t := (chi1Tops π)[r1]
      have ht_top : t ∈ runTopSet π := (mem_chi1Tops_iff π t).mp (List.getElem_mem hk1)
      have hidx0 : (remainingDescRuns π t.val).idxOf (descRunOf π t) = 0 :=
        ((mem_leftToRightMaxValues_iff_idxOf_remainingDescRuns_zero π t).mp (hlrm.symm ▸ ht_top)).2
      have ht1_none : (chi1Chain π r1.castSucc).toFun t = none := chi1Chain_toFun_none π r1
      have ht2_none : (chi2ChainAux π k).toFun ((chi2Tops π)[k]'hk2) = none := by
        rw [ht_eq, ← ih_k]; exact ht1_none
      have h1_succ : chi1ChainAux π (k + 1) =
          (chi1Chain π r1.castSucc).extend t ((chi1Chain π r1.castSucc).iterPreimage t) ht1_none
            ((chi1Chain π r1.castSucc).iterPreimage_notMem_img ht1_none) := by
        change chi1Chain π r1.succ = _
        exact (chi1Chain_step_spec π r1 ht1_none).1 hidx0
      have hidx0_2 : (remainingDescRuns π ((chi2Tops π)[k]'hk2).val).idxOf
          (descRunOf π ((chi2Tops π)[k]'hk2)) = 0 := by
        rw [ht_eq]; exact hidx0
      have hval2 : chi2StepVal π ((chi2Tops π)[k]'hk2) (chi2ChainAux π k) =
          (chi2ChainAux π k).iterPreimage ((chi2Tops π)[k]'hk2) := by
        rw [chi2StepVal_def]; dsimp only
        exact ite_eq_left_iff.mpr fun h ↦ absurd hidx0_2 h
      have hd2_not : chi2StepVal π ((chi2Tops π)[k]'hk2) (chi2ChainAux π k) ∉
          (chi2ChainAux π k).img := by
        rw [hval2]; exact (chi2ChainAux π k).iterPreimage_notMem_img ht2_none
      have h2_succ : chi2ChainAux π (k + 1) =
          (chi2ChainAux π k).extend ((chi2Tops π)[k]'hk2)
            (chi2StepVal π ((chi2Tops π)[k]'hk2) (chi2ChainAux π k)) ht2_none hd2_not := by
        rw [chi2ChainAux_succ_of_lt π hk2, chi2Step_eq_extend ht2_none hd2_not]
      rw [h1_succ, h2_succ]
      refine PartialPerm.ext (funext fun x ↦ ?_)
      rw [PartialPerm.extend_toFun, PartialPerm.extend_toFun, hval2, ht_eq]
      change (if x = t then some ((chi1ChainAux π k).iterPreimage t)
          else (chi1ChainAux π k).toFun x) =
        if x = t then some ((chi2ChainAux π k).iterPreimage t)
          else (chi2ChainAux π k).toFun x
      rw [ih_k]
  have hlast : chi1Chain π (Fin.last (chi1Tops π).length) =
      chi2Chain π (Fin.last (chi2Tops π).length) := by
    change chi1ChainAux π (chi1Tops π).length = chi2ChainAux π (chi2Tops π).length
    rw [htops]
    exact hchain (chi1Tops π).length le_rfl
  refine Perm.ext fun x ↦ ?_
  have h1 := PartialPerm.toFun_eq_some_toPerm
    (chi1Chain π (Fin.last (chi1Tops π).length)) (chi1Chain_last_dom π) x
  have h2 := PartialPerm.toFun_eq_some_toPerm
    (chi2Chain π (Fin.last (chi2Tops π).length)) (chi2Chain_last_dom π) x
  rw [← chi1_def] at h1
  rw [← chi2_def, ← hlast] at h2
  exact Option.some.inj (h1.symm.trans h2)

/-- On permutations satisfying `IsShortIncreasingTopRuns`, the two bijections `chi1` and `chi2`
agree. -/
theorem chi1_eq_chi2_of_isShortIncreasingTopRuns {π : Perm (Fin n)}
    (h : IsShortIncreasingTopRuns π) : chi1 π = chi2 π :=
  chi1_eq_chi2_of_leftToRightMaxValues_eq_runTopSet ((isShortIncreasingTopRuns_iff_sets π).mp h).2

/-- When every descending run of `π` has length at most `2`, the exceedance partial bijection
`chiE π` maps every non-run-top `x ∉ runTopSet π` directly to its run top `runTopOf π x`. -/
theorem chiE_toFun_of_forall_descRuns_length_le_two {π : Perm (Fin n)}
    (hlen : ∀ r ∈ descRuns π, r.length ≤ 2) (x : Fin n) :
    (chiE π).toFun x = if x ∈ runTopSet π then none else some (runTopOf π x) := by
  have huniv : runTopSet π ∪ runBottomSet π = Finset.univ :=
    (forall_descRuns_length_le_two_iff π).mp hlen
  have hmem_bot : ∀ {u : Fin n}, u ∉ runTopSet π → u ∈ runBottomSet π := fun {u} hu ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_left hu
  have hmem_top : ∀ {u : Fin n}, u ∉ runBottomSet π → u ∈ runTopSet π := fun {u} hu ↦
    (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_right hu
  let f : PartialPerm n :=
    { toFun := fun u ↦ if u ∈ runTopSet π then none else some (runTopOf π u)
      injOn_isSome := by
        intro u w z hu hw
        split_ifs at hu with hut
        split_ifs at hw with hwt
        have hutop : runTopOf π u = z := Option.some.inj hu
        have hwtop : runTopOf π w = z := Option.some.inj hw
        have hubot := (runBottomOf_eq_self_iff π u).mpr (hmem_bot hut)
        have hwbot := (runBottomOf_eq_self_iff π w).mpr (hmem_bot hwt)
        calc
          u = runBottomOf π (runTopOf π u) := by rw [runBottomOf_runTopOf, hubot]
          _ = runBottomOf π (runTopOf π w) := by rw [hutop, hwtop]
          _ = w := by rw [runBottomOf_runTopOf, hwbot] }
  have hdom : f.dom = (runTopSet π)ᶜ := by
    ext u
    simp only [PartialPerm.mem_dom_iff, Finset.mem_compl]
    by_cases hu : u ∈ runTopSet π <;> simp [f, hu]
  have himg : f.img = (runBottomSet π)ᶜ := by
    ext v
    simp only [PartialPerm.mem_img_iff, Finset.mem_compl]
    constructor
    · rintro ⟨u, hu⟩
      dsimp only [f] at hu
      split_ifs at hu with hut
      have htop : runTopOf π u = v := Option.some.inj hu
      intro hv_bot
      have hubot := (runBottomOf_eq_self_iff π u).mpr (hmem_bot hut)
      have hvbot := (runBottomOf_eq_self_iff π v).mpr hv_bot
      have huv : v = u := by
        calc
          v = runBottomOf π v := hvbot.symm
          _ = runBottomOf π (runTopOf π u) := by rw [htop]
          _ = u := by rw [runBottomOf_runTopOf, hubot]
      exact hut (huv ▸ htop ▸ runTopOf_mem_runTopSet π u)
    · intro hv_not
      have hv_top : v ∈ runTopSet π := hmem_top hv_not
      let b := runBottomOf π v
      have hb_not_top : b ∉ runTopSet π := by
        intro hb_top
        have hvb : v = b := by
          calc
            v = runTopOf π v := ((runTopOf_eq_self_iff π v).mpr hv_top).symm
            _ = runTopOf π b := (runTopOf_runBottomOf π v).symm
            _ = b := (runTopOf_eq_self_iff π b).mpr hb_top
        exact hv_not (hvb ▸ runBottomOf_mem_runBottomSet π v)
      refine ⟨b, ?_⟩
      dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_not_top, Option.some.injEq,
        runTopOf_runBottomOf, (runTopOf_eq_self_iff π v).mpr hv_top]
  have hinv : f.inversionBottoms = (descentViewBottoms π).filter (· ∉ runBottomSet π) := by
    refine Multiset.ext.mpr fun v ↦ ?_
    by_cases hv : v ∈ runBottomSet π
    · rw [Multiset.count_filter_of_neg (by simp [hv]), PartialPerm.count_inversionBottoms,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hfp
      have hv_img : v ∈ f.img := PartialPerm.mem_img_iff.mpr ⟨p.2, hfp⟩
      rw [himg] at hv_img
      exact Finset.mem_compl.mp hv_img hv
    · rw [Multiset.count_filter_of_pos (p := (· ∉ runBottomSet π)) hv, ← dvCount_def]
      have hv_top : v ∈ runTopSet π := hmem_top hv
      let b := runBottomOf π v
      have hb_not_top : b ∉ runTopSet π := by
        intro hb_top
        have hvb : v = b := by
          calc
            v = runTopOf π v := ((runTopOf_eq_self_iff π v).mpr hv_top).symm
            _ = runTopOf π b := (runTopOf_runBottomOf π v).symm
            _ = b := (runTopOf_eq_self_iff π b).mpr hb_top
        exact hv (hvb ▸ runBottomOf_mem_runBottomSet π v)
      have hfb : f.toFun b = some v := by
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_not_top, Option.some.injEq,
          runTopOf_runBottomOf, (runTopOf_eq_self_iff π v).mpr hv_top]
      rw [PartialPerm.count_inversionBottoms_of_toFun_eq_some hfb, dvCount_eq_countP_descRuns]
      let pRun : List (Fin n) → Bool := fun r ↦
        decide (∃ hr : r ≠ [], r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < b)
      have hlen_eq : ((descRuns π).filter fun r ↦
          ∃ hr : r ≠ [], r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < b).length =
          ((descRuns π).filter pRun).toFinset.card :=
        (List.toFinset_card_of_nodup ((nodup_descRuns π).filter pRun)).symm
      change _ = ((descRuns π).filter fun r ↦
        ∃ hr : r ≠ [], r.getLast hr < v ∧ v < r.head hr ∧ r.getLast hr < b).length
      rw [hlen_eq]
      refine Finset.card_bij (fun i _ ↦ descRunOf π i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨hib, a, hia, hva⟩
        dsimp only [f] at hia
        split_ifs at hia with hit
        have htop_i : runTopOf π i = a := Option.some.inj hia
        have hibot : runBottomOf π i = i := (runBottomOf_eq_self_iff π i).mpr (hmem_bot hit)
        have hrmem := descRunOf_mem_descRuns π i
        have hrne := ne_nil_of_mem_descRuns hrmem
        simp only [pRun, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨hrmem, hrne, ?_, ?_, ?_⟩
        · rw [← runBottomOf_def, hibot]
          exact lt_of_lt_of_le hib (runBottomOf_le_self π v)
        · rw [← runTopOf_def, htop_i]; exact hva
        · rw [← runBottomOf_def, hibot]; exact hib
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rcases hi₁ with ⟨_, a₁, hia₁, _⟩
        rcases hi₂ with ⟨_, a₂, hia₂, _⟩
        dsimp only [f] at hia₁ hia₂
        split_ifs at hia₁ with hit₁
        split_ifs at hia₂ with hit₂
        have hb₁ := (runBottomOf_eq_self_iff π i₁).mpr (hmem_bot hit₁)
        have hb₂ := (runBottomOf_eq_self_iff π i₂).mpr (hmem_bot hit₂)
        have hrb : runBottomOf π i₁ = runBottomOf π i₂ := by
          simp only [runBottomOf_def, heq]
        exact hb₁.symm.trans (hrb.trans hb₂)
      · intro r hr
        simp only [pRun, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hr
        rcases hr with ⟨hrmem, hrne, hmin, hmax, hlt_b⟩
        let i := r.getLast hrne
        have hdesc_i : descRunOf π i = r := (eq_descRunOf_of_mem hrmem (List.getLast_mem hrne)).symm
        have htop_i : runTopOf π i = r.head hrne := by simp only [runTopOf_def, hdesc_i]
        have hi_not_top : i ∉ runTopSet π := by
          intro hit
          have hi_eq : runTopOf π i = i := (runTopOf_eq_self_iff π i).mpr hit
          have hmax' : v < i := by rwa [← htop_i, hi_eq] at hmax
          exact lt_irrefl i (lt_trans hmin hmax')
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_b, runTopOf π i, ?_, ?_⟩, hdesc_i⟩
        · dsimp only [f]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hi_not_top
        · rw [htop_i]; exact hmax
  have hf_eq : f = chiE π := chiE_unique π hdom himg hinv
  exact (congrArg (fun g : PartialPerm n ↦ g.toFun x) hf_eq).symm

/-- Explicit Rényi / Foata–Schützenberger inverse fundamental transformation formula for `chi1` on
`IsShortIncreasingTopRuns`: `chi1 π` maps each run top `x ∈ runTopSet π` to its run bottom
`runBottomOf π x` (fixing singleton runs `[t]` and mapping `t ↦ b` on two-element runs `[t, b]`)
and maps each non-run-top `x ∉ runTopSet π` to its run top `runTopOf π x`. -/
theorem chi1_apply_of_isShortIncreasingTopRuns {π : Perm (Fin n)}
    (h : IsShortIncreasingTopRuns π) (x : Fin n) :
    chi1 π x = if x ∈ runTopSet π then runBottomOf π x else runTopOf π x := by
  have hlen : ∀ r ∈ descRuns π, r.length ≤ 2 := (isShortIncreasingTopRuns_iff π).mp h |>.1
  have huniv : runTopSet π ∪ runBottomSet π = Finset.univ :=
    ((isShortIncreasingTopRuns_iff_sets π).mp h).1
  have hinv_perm : chi1 π * chi1 π = 1 := (chi1_mul_self_eq_one_iff π).mpr h
  have happly_inv : ∀ y : Fin n, chi1 π (chi1 π y) = y := fun y ↦ by
    simpa [Perm.mul_apply] using Perm.ext_iff.mp hinv_perm y
  have hnon_top : ∀ {u : Fin n}, u ∉ runTopSet π → chi1 π u = runTopOf π u := by
    intro u hu
    have h1 := (chi1_agrees_chiE π).1 u hu
    rw [chiE_toFun_of_forall_descRuns_length_le_two hlen u, ite_eq_right hu] at h1
    exact (Option.some.inj h1).symm
  by_cases hx : x ∈ runTopSet π
  · rw [ite_eq_left hx]
    by_cases hxb : x ∈ runBottomSet π
    · have hxbot : runBottomOf π x = x := (runBottomOf_eq_self_iff π x).mpr hxb
      rw [hxbot]
      let y := chi1 π x
      have hy_top : y ∈ runTopSet π := by
        by_contra hy_not
        have hy_bot : y ∈ runBottomSet π :=
          (Finset.mem_union.mp (huniv ▸ Finset.mem_univ y)).resolve_left hy_not
        have hcy : chi1 π y = runTopOf π y := hnon_top hy_not
        have hcy_x : chi1 π y = x := happly_inv x
        have htop_y : runTopOf π y = x := hcy.symm.trans hcy_x
        have hy_eq_x : y = x := by
          calc
            y = runBottomOf π y := ((runBottomOf_eq_self_iff π y).mpr hy_bot).symm
            _ = runBottomOf π (runTopOf π y) := (runBottomOf_runTopOf π y).symm
            _ = x := by rw [htop_y, hxbot]
        exact hy_not (hy_eq_x ▸ hx)
      have hx_le_y : x ≤ y := by
        have hle := (chi1_agrees_chiE π).2 y hy_top
        rwa [show chi1 π y = x from happly_inv x] at hle
      exact le_antisymm ((chi1_agrees_chiE π).2 x hx) hx_le_y
    · let b := runBottomOf π x
      have hb_not_top : b ∉ runTopSet π := by
        intro hb_top
        have hxb_eq : x = b := by
          calc
            x = runTopOf π x := ((runTopOf_eq_self_iff π x).mpr hx).symm
            _ = runTopOf π b := (runTopOf_runBottomOf π x).symm
            _ = b := (runTopOf_eq_self_iff π b).mpr hb_top
        exact hxb (hxb_eq ▸ runBottomOf_mem_runBottomSet π x)
      have hcb : chi1 π b = x := by
        rw [hnon_top hb_not_top, runTopOf_runBottomOf, (runTopOf_eq_self_iff π x).mpr hx]
      calc
        chi1 π x = chi1 π (chi1 π b) := by rw [hcb]
        _ = b := happly_inv b
  · rw [ite_eq_right hx]
    exact hnon_top hx

/-- Explicit Rényi / Foata–Schützenberger inverse fundamental transformation formula for `chi2` on
`IsShortIncreasingTopRuns`: `chi2 π` agrees with `chi1 π` and swaps the endpoints of every
descending run of `π`. -/
theorem chi2_apply_of_isShortIncreasingTopRuns {π : Perm (Fin n)}
    (h : IsShortIncreasingTopRuns π) (x : Fin n) :
    chi2 π x = if x ∈ runTopSet π then runBottomOf π x else runTopOf π x := by
  rw [← chi1_eq_chi2_of_isShortIncreasingTopRuns h, chi1_apply_of_isShortIncreasingTopRuns h]

end Involutions

/-! ### 4. Intended-domain non-vacuity and sanity checks -/

section Witnesses

/-- Concrete `Fin 4` generating-function evaluation at `q = 2 : ℕ`, verifying
$\sum_{\pi \in \mathfrak{S}_4} 2^{\lvert\widecheck{\mathrm{Inv}}(\pi)\rvert} =
\sum_{\pi \in \mathfrak{S}_4} 2^{\lvert 13\text{-}2(\mathrm{runsort}(\pi))\rvert} = 52$. -/
theorem equidistribution_eval_fin4 :
    (∑ π : Perm (Fin 4), (2 : ℕ) ^ invisibleInversionCount π) = 52 ∧
      (∑ π : Perm (Fin 4), (2 : ℕ) ^ vincular132Count (runsort π)) = 52 := by
  decide

/-- Non-degenerate positive witness for `IsShortIncreasingTopRuns` on `Fin 4`: the permutation
`[2, 1, 3, 0]` (`32 41` in 1-based one-line notation) has two descending runs of length `2` with
increasing tops `2 < 3`, maps to the fixed-point-free involution `(1 2)(0 3)` under both `chi1`
and `chi2`, and has non-empty invisible inversion multiset `{1, 2}`. -/
theorem exists_isShortIncreasingTopRuns_non_one :
    let π := ofWord ([2, 1, 3, 0] : List (Fin 4)) (by decide)
    IsShortIncreasingTopRuns π ∧ π ≠ 1 ∧
      chi1 π = chi2 π ∧ chi1 π * chi1 π = 1 ∧
      invisibleInversionBottoms (chi1 π) = ({1, 2} : Multiset (Fin 4)) := by
  decide

/-- Negative witness for `IsShortIncreasingTopRuns` on `Fin 4`: `[3, 1, 2, 0]` has decreasing run
tops `3 > 2`, so neither `chi1 π` nor `chi2 π` is an involution. -/
theorem exists_not_isShortIncreasingTopRuns :
    let π := ofWord ([3, 1, 2, 0] : List (Fin 4)) (by decide)
    ¬ IsShortIncreasingTopRuns π ∧ chi1 π * chi1 π ≠ 1 ∧ chi2 π * chi2 π ≠ 1 := by
  decide

end Witnesses

end Papers.arxiv_2111_02973
