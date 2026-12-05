module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_06974.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# First-Moment Upper Bound for Multiple Twins in Permutations

Formalizes Section 3.1 (and the upper-bound halves of Theorems 1.1 and 1.2) of Dudek, Grytczuk,
and Ruciński, *Multiple twins in permutations* (`arXiv:2107.06974`):

1. **Disjoint $k$-subset families**: enumeration of ordered $r$-tuples (`orderedDisjointSubsets`)
   and unordered $r$-sets (`unorderedDisjointSubsets`) of pairwise disjoint $k$-subsets of `[n]`.
2. **Exact twin probability on fixed positions**: for any $r \ge 1$ pairwise disjoint $k$-subsets
   of `[n]`, exactly $n! / (k!)^{r - 1}$ permutations of `[n]` form $r$-twins on those positions,
   giving probability $1 / (k!)^{r - 1}$.
3. **First-moment calculation and Markov bound**: for `rTwinFamilyCount`,
   $\mathbb{E}[X] = (n)_{rk} / (r!\, (k!)^{2r - 1})$ and
   $\mathbb{P}(\mathrm{ContainsRTwins}(\Pi_n, r, k)) \le \mathbb{E}[X] <
   (n^r e^{2r - 1} / k^{2r - 1})^k$ for $r \ge 2$, $k \ge 1$, $n \ge 1$.
4. **Asymptotic upper bounds**: for $r \ge 2$, a.a.s. $t^{(r)}(\Pi_n) \le 2 e\, n^{r / (2r - 1)}$
   and deterministically $t^{(r)}(n) \le 2 e\, n^{r / (2r - 1)}$, so
   $t^{(r)}(n) = O(n^{r / (2r - 1)})$.

## Main declarations

- `Papers.arxiv_2107_06974.orderedDisjointSubsets`,
  `Papers.arxiv_2107_06974.unorderedDisjointSubsets`.
- `Papers.arxiv_2107_06974.AreRTwinsAt`,
  `Papers.arxiv_2107_06974.AreRTwinsOnFamily`,
  `Papers.arxiv_2107_06974.rTwinFamilyCount`.
- `Papers.arxiv_2107_06974.uniformMeasure_real_areRTwinsOnFamily`,
  `Papers.arxiv_2107_06974.integral_rTwinFamilyCount_eq`,
  `Papers.arxiv_2107_06974.uniformMeasure_containsRTwins_upper_bound`.
- `Papers.arxiv_2107_06974.tendsto_uniformMeasure_twinLength_gt_zero`,
  `Papers.arxiv_2107_06974.aas_twinLength_upper`,
  `Papers.arxiv_2107_06974.minTwinLength_le_of_two_le`,
  `Papers.arxiv_2107_06974.minTwinLength_upper_bound`.

## Source correspondence

Source file: `main.tex` (Section 3.1, first-moment upper-bound
proofs of Theorem 1.1 `` and Theorem 1.2 ``).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2107_06974

section DisjointKSubsets

/-- The finite set of ordered `r`-tuples of pairwise disjoint `k`-element subsets of `Fin n`. -/
noncomputable def orderedDisjointSubsets (n r k : ℕ) : Finset (Fin r → Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun A ↦
    (∀ j : Fin r, (A j).card = k) ∧ Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂)

theorem orderedDisjointSubsets_def (n r k : ℕ) :
    orderedDisjointSubsets n r k = by
      classical
      exact Finset.univ.filter fun A ↦
        (∀ j : Fin r, (A j).card = k) ∧ Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂) :=
  rfl

@[simp, grind =]
theorem mem_orderedDisjointSubsets {n r k : ℕ} {A : Fin r → Finset (Fin n)} :
    A ∈ orderedDisjointSubsets n r k ↔
      (∀ j : Fin r, (A j).card = k) ∧ Pairwise fun j₁ j₂ ↦ Disjoint (A j₁) (A j₂) := by
  classical
  rw [orderedDisjointSubsets_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_biUnion_orderedDisjointSubsets {n r k : ℕ} {A : Fin r → Finset (Fin n)}
    (hA : A ∈ orderedDisjointSubsets n r k) :
    (Finset.univ.biUnion A).card = r * k := by
  obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointSubsets.mp hA
  rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisj hne)]
  simp [hcard, Finset.sum_const, smul_eq_mul]

private lemma mul_le_of_mem_orderedDisjointSubsets {n r k : ℕ} {A : Fin r → Finset (Fin n)}
    (hA : A ∈ orderedDisjointSubsets n r k) : r * k ≤ n := by
  rw [← card_biUnion_orderedDisjointSubsets hA]
  simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion A)

private lemma map_preimage_of_subset_range {α β : Type*} (f : α ↪ β) (s : Finset β)
    (hs : (s : Set β) ⊆ Set.range f) :
    (s.preimage f f.injective.injOn).map f = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    obtain ⟨a, rfl⟩ := hs hx
    exact ⟨a, hx, rfl⟩

private noncomputable def orderedSuccEquiv (n r k : ℕ) :
    {A : Fin (r + 1) → Finset (Fin n) // A ∈ orderedDisjointSubsets n (r + 1) k} ≃
      {S : Finset (Fin n) // S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))} ×
        {B : Fin r → Finset (Fin (n - k)) // B ∈ orderedDisjointSubsets (n - k) r k} :=
  let emb (S : Finset (Fin n)) (hS : S.card = k) : Fin (n - k) ↪ Fin n :=
    (Sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hS])).toEmbedding
  { toFun := fun ⟨A, hA⟩ ↦
      let hA' := mem_orderedDisjointSubsets.mp hA
      have hS0 : (A 0).card = k := hA'.1 0
      (⟨A 0, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS0⟩⟩,
        ⟨fun j ↦ (A j.succ).preimage (emb (A 0) hS0) (emb (A 0) hS0).injective.injOn, by
          rw [mem_orderedDisjointSubsets]
          refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
          · have hsub : (A j.succ : Set (Fin n)) ⊆ Set.range (emb (A 0) hS0) := by
              intro x hx
              have hdisj : Disjoint (A j.succ) (A 0) := hA'.2 (Fin.succ_ne_zero j)
              have hx0 : x ∈ (A 0)ᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hx)
              change x ∈ Set.range ((A 0)ᶜ.orderEmbOfFin _)
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_coe.mpr hx0
            have hmap := map_preimage_of_subset_range (emb (A 0) hS0) (A j.succ) hsub
            calc ((A j.succ).preimage (emb (A 0) hS0)
                    (emb (A 0) hS0).injective.injOn).card
                = (((A j.succ).preimage (emb (A 0) hS0)
                    (emb (A 0) hS0).injective.injOn).map (emb (A 0) hS0)).card :=
                  (Finset.card_map (emb (A 0) hS0)).symm
              _ = (A j.succ).card := by rw [hmap]
              _ = k := hA'.1 j.succ
          · exact Finset.disjoint_preimage (hA'.2 (Fin.succ_inj.ne.mpr hne))⟩)
    invFun := fun ⟨⟨S, hS⟩, ⟨B, hB⟩⟩ ↦
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hB' := mem_orderedDisjointSubsets.mp hB
      ⟨Fin.cons S (fun j ↦ (B j).map (emb S hScard)), by
        rw [mem_orderedDisjointSubsets]
        refine ⟨Fin.cases hScard fun j ↦ by simp [hB'.1 j], ?_⟩
        intro j₁ j₂ hne
        cases j₁ using Fin.cases with
        | zero =>
          cases j₂ using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j₂' =>
            rw [Fin.cons_zero, Fin.cons_succ, Finset.disjoint_left]
            intro x hx hxmap
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxmap
            have hmem : emb S hScard y ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ _ y
            exact (Finset.mem_compl.mp hmem) hx
        | succ j₁' =>
          cases j₂ using Fin.cases with
          | zero =>
            rw [Fin.cons_zero, Fin.cons_succ, Finset.disjoint_right]
            intro x hx hxmap
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxmap
            have hmem : emb S hScard y ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ _ y
            exact (Finset.mem_compl.mp hmem) hx
          | succ j₂' =>
            rw [Fin.cons_succ, Fin.cons_succ]
            exact (Finset.disjoint_map (emb S hScard)).mpr
              (hB'.2 (fun h ↦ hne (congrArg Fin.succ h)))⟩
    left_inv := fun ⟨A, hA⟩ ↦ by
      apply Subtype.ext
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        have hA' := mem_orderedDisjointSubsets.mp hA
        have hS0 : (A 0).card = k := hA'.1 0
        have hsub : (A j'.succ : Set (Fin n)) ⊆ Set.range (emb (A 0) hS0) := by
          intro x hx
          have hdisj : Disjoint (A j'.succ) (A 0) := hA'.2 (Fin.succ_ne_zero j')
          have hx0 : x ∈ (A 0)ᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hx)
          change x ∈ Set.range ((A 0)ᶜ.orderEmbOfFin _)
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr hx0
        dsimp only
        rw [Fin.cons_succ]
        exact map_preimage_of_subset_range (emb (A 0) hS0) (A j'.succ) hsub
    right_inv := fun ⟨⟨S, hS⟩, ⟨B, hB⟩⟩ ↦ by
      refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
      funext j
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.preimage_map] }

private lemma card_orderedDisjointSubsets_succ (n r k : ℕ) :
    (orderedDisjointSubsets n (r + 1) k).card =
      n.choose k * (orderedDisjointSubsets (n - k) r k).card := by
  classical
  have hcard := Fintype.card_congr (orderedSuccEquiv n r k)
  simp only [Fintype.card_coe, Fintype.card_prod, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

/-- Exact descending-factorial identity for ordered `r`-tuples of pairwise disjoint
`k`-subsets of `Fin n`. -/
theorem card_orderedDisjointSubsets_mul_factorial (n r k : ℕ) :
    (orderedDisjointSubsets n r k).card * k ! ^ r = n.descFactorial (r * k) := by
  induction r generalizing n with
  | zero =>
    have huniv : orderedDisjointSubsets n 0 k = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun _ ↦
        mem_orderedDisjointSubsets.mpr ⟨fun j ↦ j.elim0, fun j₁ ↦ j₁.elim0⟩
    have hcard : (orderedDisjointSubsets n 0 k).card = 1 := by
      rw [huniv, Finset.card_univ]
      exact Fintype.card_unique
    simp [hcard]
  | succ r ih =>
    rw [card_orderedDisjointSubsets_succ, pow_succ]
    have hmul :
        n.choose k * (orderedDisjointSubsets (n - k) r k).card * (k ! ^ r * k !) =
          ((orderedDisjointSubsets (n - k) r k).card * k ! ^ r) * (k ! * n.choose k) := by
      ring
    rw [hmul, ih (n - k), ← Nat.descFactorial_eq_factorial_mul_choose]
    have hk_le : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos r)
    have hsub : (r + 1) * k - k = r * k := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [← hsub]
    exact Nat.descFactorial_mul_descFactorial hk_le

/-- The finite set of unordered `r`-element families of pairwise disjoint `k`-element subsets
of `Fin n`. -/
noncomputable def unorderedDisjointSubsets (n r k : ℕ) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun ℱ ↦
    ℱ.card = r ∧ (∀ S ∈ ℱ, S.card = k) ∧ (ℱ : Set (Finset (Fin n))).Pairwise Disjoint

theorem unorderedDisjointSubsets_def (n r k : ℕ) :
    unorderedDisjointSubsets n r k = by
      classical
      exact Finset.univ.filter fun ℱ ↦
        ℱ.card = r ∧ (∀ S ∈ ℱ, S.card = k) ∧ (ℱ : Set (Finset (Fin n))).Pairwise Disjoint :=
  rfl

@[simp, grind =]
theorem mem_unorderedDisjointSubsets {n r k : ℕ} {ℱ : Finset (Finset (Fin n))} :
    ℱ ∈ unorderedDisjointSubsets n r k ↔
      ℱ.card = r ∧ (∀ S ∈ ℱ, S.card = k) ∧ (ℱ : Set (Finset (Fin n))).Pairwise Disjoint := by
  classical
  rw [unorderedDisjointSubsets_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma ordered_injective {n r k : ℕ} (hk : 1 ≤ k) {A : Fin r → Finset (Fin n)}
    (hA : A ∈ orderedDisjointSubsets n r k) : Function.Injective A := by
  obtain ⟨hcard, hdisj⟩ := mem_orderedDisjointSubsets.mp hA
  intro j₁ j₂ heq
  by_contra hne
  have hd : Disjoint (A j₁) (A j₂) := hdisj hne
  rw [heq, Finset.disjoint_self_iff_empty] at hd
  have hc := hcard j₂
  rw [hd, Finset.card_empty] at hc
  omega

private noncomputable def orderedEquivUnordered {n r k : ℕ} (hk : 1 ≤ k) :
    {A : Fin r → Finset (Fin n) // A ∈ orderedDisjointSubsets n r k} ≃
      Σ ℱ : {ℱ : Finset (Finset (Fin n)) // ℱ ∈ unorderedDisjointSubsets n r k},
        (Fin r ≃ ℱ.1) where
  toFun := fun ⟨A, hA⟩ ↦
    have hinj : Function.Injective A := ordered_injective hk hA
    have hA' := mem_orderedDisjointSubsets.mp hA
    have hℱ : Finset.univ.image A ∈ unorderedDisjointSubsets n r k := by
      rw [mem_unorderedDisjointSubsets]
      refine ⟨?_, fun S hS ↦ ?_, fun S hS T hT hne ↦ ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
        exact hA'.1 j
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
        exact hA'.2 fun h ↦ hne (congrArg A h)
    let f : Fin r → (Finset.univ.image A) :=
      fun j ↦ ⟨A j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hf_bij : Function.Bijective f :=
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨S, hS⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
        exact ⟨j, rfl⟩⟩
    ⟨⟨Finset.univ.image A, hℱ⟩, Equiv.ofBijective f hf_bij⟩
  invFun := fun ⟨⟨ℱ, hℱ⟩, e⟩ ↦
    have hℱ' := mem_unorderedDisjointSubsets.mp hℱ
    ⟨fun j ↦ (e j).1, by
      rw [mem_orderedDisjointSubsets]
      refine ⟨fun j ↦ hℱ'.2.1 _ (e j).2, fun j₁ j₂ hne ↦ ?_⟩
      have hne' : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
      exact hℱ'.2.2 (e j₁).2 (e j₂).2 hne'⟩
  left_inv := fun ⟨A, _⟩ ↦ Subtype.ext rfl
  right_inv := fun ⟨⟨ℱ, hℱ⟩, e⟩ ↦ by
    have himg : Finset.univ.image (fun j : Fin r ↦ (e j).1) = ℱ := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).2
      · intro hS
        exact ⟨e.symm ⟨S, hS⟩, by simp⟩
    have hSigma :
        ∀ {ℱ₁ ℱ₂ : {ℱ : Finset (Finset (Fin n)) // ℱ ∈ unorderedDisjointSubsets n r k}}
          (hEq : ℱ₁ = ℱ₂) (e₁ : Fin r ≃ ℱ₁.1) (e₂ : Fin r ≃ ℱ₂.1),
          (∀ j, (e₁ j).1 = (e₂ j).1) →
          (⟨ℱ₁, e₁⟩ : Σ ℱ : {ℱ : Finset (Finset (Fin n)) //
            ℱ ∈ unorderedDisjointSubsets n r k}, Fin r ≃ ℱ.1) = ⟨ℱ₂, e₂⟩ := by
      intro ℱ₁ ℱ₂ hEq e₁ e₂ he
      subst hEq
      congr 1
      exact Equiv.ext fun j ↦ Subtype.ext (he j)
    exact hSigma (Subtype.ext himg) _ e fun j ↦ rfl

/-- When `1 ≤ k`, there are `r!` times as many ordered `r`-tuples as unordered `r`-families
of pairwise disjoint `k`-subsets of `Fin n`. -/
theorem card_orderedDisjointSubsets_eq_factorial_mul_unordered {n r k : ℕ} (hk : 1 ≤ k) :
    (orderedDisjointSubsets n r k).card = r ! * (unorderedDisjointSubsets n r k).card := by
  classical
  have hcard := Fintype.card_congr (orderedEquivUnordered (n := n) (r := r) hk)
  rw [Fintype.card_coe] at hcard
  rw [hcard, Fintype.card_sigma]
  have hterm : ∀ ℱ : {ℱ : Finset (Finset (Fin n)) // ℱ ∈ unorderedDisjointSubsets n r k},
      Fintype.card (Fin r ≃ ℱ.1) = r ! := fun ℱ ↦ by
    have hℱ : ℱ.1.card = r := (mem_unorderedDisjointSubsets.mp ℱ.2).1
    let e : Fin r ≃ ℱ.1 := (Fintype.equivFinOfCardEq (by simp [hℱ])).symm
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) e.symm), Fintype.card_perm,
      Fintype.card_fin]
  simp [hterm, mul_comm]

/-- Exact descending-factorial identity for unordered `r`-families of pairwise disjoint
`k`-subsets of `Fin n` when `1 ≤ k`. -/
theorem card_unorderedDisjointSubsets_mul {n r k : ℕ} (hk : 1 ≤ k) :
    (unorderedDisjointSubsets n r k).card * (r ! * k ! ^ r) = n.descFactorial (r * k) := by
  calc (unorderedDisjointSubsets n r k).card * (r ! * k ! ^ r)
      = (r ! * (unorderedDisjointSubsets n r k).card) * k ! ^ r := by ring
    _ = (orderedDisjointSubsets n r k).card * k ! ^ r := by
        rw [card_orderedDisjointSubsets_eq_factorial_mul_unordered hk]
    _ = n.descFactorial (r * k) := card_orderedDisjointSubsets_mul_factorial n r k

/-- Real-valued exact cardinality of `unorderedDisjointSubsets n r k` for `1 ≤ k`. -/
theorem card_unorderedDisjointSubsets_eq_real (n r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((unorderedDisjointSubsets n r k).card : ℝ) =
      (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ r) := by
  have hnat : ((unorderedDisjointSubsets n r k).card : ℝ) * ((r ! : ℝ) * (k ! : ℝ) ^ r) =
      (n.descFactorial (r * k) : ℝ) := by
    exact_mod_cast card_unorderedDisjointSubsets_mul (n := n) (r := r) hk
  have hne : (r ! : ℝ) * (k ! : ℝ) ^ r ≠ 0 := by positivity
  exact eq_div_of_mul_eq hne hnat

end DisjointKSubsets

section CountingTwinsOnPositions

/-- `AreRTwinsAt k π A` holds when `A` is an ordered `r`-tuple of pairwise disjoint
`k`-subsets of `Fin n` on whose increasing enumerations `π` forms `$r$-twins`. -/
def AreRTwinsAt {n r : ℕ} (k : ℕ) {α : Type*} [LT α] (π : Fin n → α)
    (A : Fin r → Finset (Fin n)) : Prop :=
  ∃ h : A ∈ orderedDisjointSubsets n r k,
    AreRTwins π (fun j ↦ (A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp h).1 j))

theorem areRTwinsAt_def {n r : ℕ} (k : ℕ) {α : Type*} [LT α] (π : Fin n → α)
    (A : Fin r → Finset (Fin n)) :
    AreRTwinsAt k π A ↔
      ∃ h : A ∈ orderedDisjointSubsets n r k,
        AreRTwins π (fun j ↦ (A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp h).1 j)) :=
  Iff.rfl

theorem areRTwinsAt_iff {n r k : ℕ} {α : Type*} [LT α] {π : Fin n → α}
    {A : Fin r → Finset (Fin n)} (hA : A ∈ orderedDisjointSubsets n r k) :
    AreRTwinsAt k π A ↔
      AreRTwins π (fun j ↦ (A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

private lemma areRTwinsAt_iff_isOrderIsomorphic {n r k : ℕ} {α : Type*} [LT α]
    {π : Fin n → α} {A : Fin r → Finset (Fin n)} (hA : A ∈ orderedDisjointSubsets n r k) :
    AreRTwinsAt k π A ↔
      ∀ j₁ j₂ : Fin r,
        IsOrderIsomorphic
          (fun i ↦ π ((A j₁).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j₁) i))
          (fun i ↦ π ((A j₂).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j₂) i)) := by
  rw [areRTwinsAt_iff hA, areRTwins_def]
  have hdisj : Pairwise fun j₁ j₂ ↦
      Disjoint (Set.range ((A j₁).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j₁)))
        (Set.range ((A j₂).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j₂))) := by
    intro j₁ j₂ hne
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    exact (mem_orderedDisjointSubsets.mp hA).2 hne
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdisj, h⟩⟩

private noncomputable def disjointUnionEquiv {n r k : ℕ} (B : Fin r → Finset (Fin n))
    (hB : B ∈ orderedDisjointSubsets n r k) :
    (Fin r × Fin k) ⊕ {x : Fin n // x ∉ Finset.univ.biUnion B} ≃ Fin n :=
  let hB' := mem_orderedDisjointSubsets.mp hB
  let toFun : (Fin r × Fin k) ⊕ {x : Fin n // x ∉ Finset.univ.biUnion B} → Fin n
    | Sum.inl (j, i) => (B j).orderEmbOfFin (hB'.1 j) i
    | Sum.inr x => x.1
  have hinj : Function.Injective toFun := by
    intro a b hab
    rcases a with ⟨j₁, i₁⟩ | ⟨x₁, hx₁⟩ <;> rcases b with ⟨j₂, i₂⟩ | ⟨x₂, hx₂⟩
    · dsimp [toFun] at hab
      by_cases hj : j₁ = j₂
      · subst hj
        exact congrArg Sum.inl (Prod.ext rfl ((B j₁).orderEmbOfFin (hB'.1 j₁) |>.injective hab))
      · exfalso
        have h1 : (B j₁).orderEmbOfFin (hB'.1 j₁) i₁ ∈ B j₁ := Finset.orderEmbOfFin_mem _ _ _
        have h2 : (B j₂).orderEmbOfFin (hB'.1 j₂) i₂ ∈ B j₂ := Finset.orderEmbOfFin_mem _ _ _
        rw [hab] at h1
        exact Finset.disjoint_left.mp (hB'.2 hj) h1 h2
    · exfalso
      dsimp [toFun] at hab
      have h1 : x₂ ∈ B j₁ := hab ▸ Finset.orderEmbOfFin_mem (B j₁) (hB'.1 j₁) i₁
      exact hx₂ (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, h1⟩)
    · exfalso
      dsimp [toFun] at hab
      have h2 : x₁ ∈ B j₂ := hab.symm ▸ Finset.orderEmbOfFin_mem (B j₂) (hB'.1 j₂) i₂
      exact hx₁ (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, h2⟩)
    · exact congrArg Sum.inr (Subtype.ext hab)
  have hcard :
      Fintype.card ((Fin r × Fin k) ⊕ {x : Fin n // x ∉ Finset.univ.biUnion B}) =
        Fintype.card (Fin n) := by
    have hcomp : Fintype.card {x : Fin n // x ∉ Finset.univ.biUnion B} = n - r * k := by
      rw [Fintype.card_of_subtype (Finset.univ.biUnion B)ᶜ (fun _ ↦ Finset.mem_compl),
        Finset.card_compl, Fintype.card_fin, card_biUnion_orderedDisjointSubsets hB]
    have hle : r * k ≤ n := mul_le_of_mem_orderedDisjointSubsets hB
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcomp,
      Fintype.card_fin]
    exact Nat.add_sub_of_le hle
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)

private lemma disjointUnionEquiv_inl {n r k : ℕ} (B : Fin r → Finset (Fin n))
    (hB : B ∈ orderedDisjointSubsets n r k) (j : Fin r) (i : Fin k) :
    disjointUnionEquiv B hB (Sum.inl (j, i)) =
      (B j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hB).1 j) i :=
  rfl

private lemma disjointUnionEquiv_inr {n r k : ℕ} (B : Fin r → Finset (Fin n))
    (hB : B ∈ orderedDisjointSubsets n r k)
    (x : {x : Fin n // x ∉ Finset.univ.biUnion B}) :
    disjointUnionEquiv B hB (Sum.inr x) = x.1 :=
  rfl

private lemma card_map_perm {n r k : ℕ} {A : Fin r → Finset (Fin n)}
    (hA : A ∈ orderedDisjointSubsets n r k) (σ : Equiv.Perm (Fin n)) (j : Fin r) :
    ((A j).map σ.toEmbedding).card = k := by
  simp [(mem_orderedDisjointSubsets.mp hA).1 j]

private noncomputable def permPatternAt {n r k : ℕ} (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k) (σ : Equiv.Perm (Fin n)) (j : Fin r) :
    Equiv.Perm (Fin k) :=
  let hA' := mem_orderedDisjointSubsets.mp hA
  let σRestr : {x : Fin n // x ∈ A j} ≃ {y : Fin n // y ∈ (A j).map σ.toEmbedding} :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
        change σ x = y.1 at hxy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  ((A j).orderIsoOfFin (hA'.1 j)).toEquiv.trans
    (σRestr.trans (((A j).map σ.toEmbedding).orderIsoOfFin (card_map_perm hA σ j)).symm.toEquiv)

private lemma permPatternAt_apply {n r k : ℕ} (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k) (σ : Equiv.Perm (Fin n)) (j : Fin r) (i : Fin k) :
    ((A j).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j) (permPatternAt A hA σ j i) =
      σ ((A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j) i) := by
  rw [← Finset.coe_orderIsoOfFin_apply (s := (A j).map σ.toEmbedding)
    (h := card_map_perm hA σ j)]
  dsimp only [permPatternAt, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  simp only [OrderIso.apply_symm_apply]
  exact congrArg σ
    (Finset.coe_orderIsoOfFin_apply (s := A j) (h := (mem_orderedDisjointSubsets.mp hA).1 j) i)

private lemma orderEmbOfFin_congr {n k : ℕ} {S T : Finset (Fin n)} (hST : S = T)
    (hS : S.card = k) (hT : T.card = k) (i : Fin k) :
    S.orderEmbOfFin hS i = T.orderEmbOfFin hT i := by
  subst hST
  rfl

private noncomputable def twinsAtToFun {n r k : ℕ} (hr : 1 ≤ r) (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k) :
    {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} →
      Σ (S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k}),
        Equiv.Perm (Fin k) ×
          ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
            {y : Fin n // y ∉ Finset.univ.biUnion S.1}) := fun ⟨σ, _⟩ ↦
  let hA' := mem_orderedDisjointSubsets.mp hA
  let j₀ : Fin r := ⟨0, hr⟩
  let S : Fin r → Finset (Fin n) := fun j ↦ (A j).map σ.toEmbedding
  have hS : S ∈ orderedDisjointSubsets n r k := by
    rw [mem_orderedDisjointSubsets]
    refine ⟨fun j ↦ by simp [S, hA'.1 j], fun j₁ j₂ hne ↦ ?_⟩
    exact (Finset.disjoint_map σ.toEmbedding).mpr (hA'.2 hne)
  let p : Equiv.Perm (Fin k) := permPatternAt A hA σ j₀
  let g : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃
      {y : Fin n // y ∉ Finset.univ.biUnion S} :=
    { toFun := fun x ↦ ⟨σ x.1, fun hy ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hj
        change σ z = σ x.1 at hzx
        exact x.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, σ.injective hzx ▸ hz⟩)⟩
      invFun := fun y ↦ ⟨σ.symm y.1, fun hx ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
        exact y.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_map.mpr ⟨σ.symm y.1, hj, by simp⟩⟩)⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  ⟨⟨S, hS⟩, (p, g)⟩

private noncomputable def twinsAtInvFun {n r k : ℕ} (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k) :
    (Σ (S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k}),
      Equiv.Perm (Fin k) ×
        ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
          {y : Fin n // y ∉ Finset.univ.biUnion S.1})) →
      {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} := fun ⟨⟨S, hS⟩, p, g⟩ ↦
  let hA' := mem_orderedDisjointSubsets.mp hA
  let σ : Equiv.Perm (Fin n) :=
    (disjointUnionEquiv A hA).symm.trans
      ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin r)) p) g).trans
        (disjointUnionEquiv S hS))
  have hσ_inl : ∀ (j : Fin r) (i : Fin k),
      σ ((A j).orderEmbOfFin (hA'.1 j) i) =
        (S j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hS).1 j) (p i) := by
    intro j i
    have hdom : (disjointUnionEquiv A hA).symm ((A j).orderEmbOfFin (hA'.1 j) i) =
        Sum.inl (j, i) :=
      (disjointUnionEquiv A hA).symm_apply_eq.mpr (disjointUnionEquiv_inl A hA j i).symm
    dsimp only [σ]
    rw [Equiv.trans_apply, Equiv.trans_apply, hdom]
    simp [disjointUnionEquiv_inl]
  have hσ : AreRTwinsAt k σ A := by
    rw [areRTwinsAt_iff_isOrderIsomorphic hA]
    intro j₁ j₂ i₁ i₂
    dsimp only
    rw [hσ_inl j₁ i₁, hσ_inl j₁ i₂, hσ_inl j₂ i₁, hσ_inl j₂ i₂]
    simp only [OrderEmbedding.lt_iff_lt]
  ⟨σ, hσ⟩

private lemma twinsAtInvFun_inl {n r k : ℕ} (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k)
    (S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k})
    (p : Equiv.Perm (Fin k))
    (g : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃ {y : Fin n // y ∉ Finset.univ.biUnion S.1})
    (j : Fin r) (i : Fin k) :
    (twinsAtInvFun A hA ⟨S, (p, g)⟩).1
        ((A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j) i) =
      (S.1 j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp S.2).1 j) (p i) := by
  have hdom : (disjointUnionEquiv A hA).symm
      ((A j).orderEmbOfFin ((mem_orderedDisjointSubsets.mp hA).1 j) i) = Sum.inl (j, i) :=
    (disjointUnionEquiv A hA).symm_apply_eq.mpr (disjointUnionEquiv_inl A hA j i).symm
  dsimp only [twinsAtInvFun]
  rw [Equiv.trans_apply, Equiv.trans_apply, hdom]
  simp [disjointUnionEquiv_inl]

private lemma twinsAtInvFun_inr {n r k : ℕ} (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k)
    (S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k})
    (p : Equiv.Perm (Fin k))
    (g : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃ {y : Fin n // y ∉ Finset.univ.biUnion S.1})
    (x : {x : Fin n // x ∉ Finset.univ.biUnion A}) :
    (twinsAtInvFun A hA ⟨S, (p, g)⟩).1 x.1 = (g x).1 := by
  have hdom : (disjointUnionEquiv A hA).symm x.1 = Sum.inr x :=
    (disjointUnionEquiv A hA).symm_apply_eq.mpr (disjointUnionEquiv_inr A hA x).symm
  dsimp only [twinsAtInvFun]
  rw [Equiv.trans_apply, Equiv.trans_apply, hdom]
  simp [disjointUnionEquiv_inr]

private noncomputable def twinsAtEquiv {n r k : ℕ} (hr : 1 ≤ r) (A : Fin r → Finset (Fin n))
    (hA : A ∈ orderedDisjointSubsets n r k) :
    {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} ≃
      Σ (S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k}),
        Equiv.Perm (Fin k) ×
          ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
            {y : Fin n // y ∉ Finset.univ.biUnion S.1}) where
  toFun := twinsAtToFun hr A hA
  invFun := twinsAtInvFun A hA
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    apply Subtype.ext
    refine Equiv.ext fun x ↦ ?_
    have hA' := mem_orderedDisjointSubsets.mp hA
    let j₀ : Fin r := ⟨0, hr⟩
    have hpat : ∀ j : Fin r, permPatternAt A hA σ j = permPatternAt A hA σ j₀ := by
      intro j
      refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun u v ↦ ?_
      have hlt₁ : permPatternAt A hA σ j u < permPatternAt A hA σ j v ↔
          ((A j).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j)
              (permPatternAt A hA σ j u) <
            ((A j).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j)
              (permPatternAt A hA σ j v) :=
        (((A j).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j)).lt_iff_lt.symm
      have hlt₂ : permPatternAt A hA σ j₀ u < permPatternAt A hA σ j₀ v ↔
          ((A j₀).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j₀)
              (permPatternAt A hA σ j₀ u) <
            ((A j₀).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j₀)
              (permPatternAt A hA σ j₀ v) :=
        (((A j₀).map σ.toEmbedding).orderEmbOfFin (card_map_perm hA σ j₀)).lt_iff_lt.symm
      rw [hlt₁, hlt₂, permPatternAt_apply, permPatternAt_apply, permPatternAt_apply,
        permPatternAt_apply]
      exact (areRTwinsAt_iff_isOrderIsomorphic hA).mp hσ j j₀ u v
    rcases hx : (disjointUnionEquiv A hA).symm x with ⟨j, i⟩ | x'
    · have hx_eq : x = (A j).orderEmbOfFin (hA'.1 j) i := by
        rw [← (disjointUnionEquiv A hA).apply_symm_apply x, hx, disjointUnionEquiv_inl]
      rw [hx_eq]
      change (twinsAtInvFun A hA (twinsAtToFun hr A hA ⟨σ, hσ⟩)).1
          ((A j).orderEmbOfFin (hA'.1 j) i) = σ ((A j).orderEmbOfFin (hA'.1 j) i)
      rw [twinsAtInvFun_inl]
      change ((A j).map σ.toEmbedding).orderEmbOfFin _ (permPatternAt A hA σ j₀ i) = _
      rw [← hpat j, permPatternAt_apply]
    · have hx_eq : x = x'.1 := by
        rw [← (disjointUnionEquiv A hA).apply_symm_apply x, hx, disjointUnionEquiv_inr]
      rw [hx_eq]
      change (twinsAtInvFun A hA (twinsAtToFun hr A hA ⟨σ, hσ⟩)).1 x'.1 = σ x'.1
      rw [twinsAtInvFun_inr]
      rfl
  right_inv := fun ⟨⟨S, hS⟩, p, g⟩ ↦ by
    let σ := (twinsAtInvFun A hA ⟨⟨S, hS⟩, p, g⟩).1
    have hA' := mem_orderedDisjointSubsets.mp hA
    have hS' := mem_orderedDisjointSubsets.mp hS
    let j₀ : Fin r := ⟨0, hr⟩
    have hS_eq : (fun j ↦ (A j).map σ.toEmbedding) = S := by
      funext j
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin (A j) (hA'.1 j)).symm.subset hx
        change (A j).orderEmbOfFin (hA'.1 j) i = x at hi
        rw [← hi]
        change σ ((A j).orderEmbOfFin (hA'.1 j) i) ∈ S j
        rw [twinsAtInvFun_inl]
        exact Finset.orderEmbOfFin_mem (S j) _ _
      · intro hy
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin (S j) (hS'.1 j)).symm.subset hy
        change (S j).orderEmbOfFin (hS'.1 j) i = y at hi
        refine ⟨(A j).orderEmbOfFin (hA'.1 j) (p.symm i), Finset.orderEmbOfFin_mem _ _ _, ?_⟩
        change σ ((A j).orderEmbOfFin (hA'.1 j) (p.symm i)) = y
        rw [twinsAtInvFun_inl, p.apply_symm_apply, hi]
    have hSigma :
        ∀ {S₁ S₂ : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k}}
          (hEq : S₁ = S₂) {p₁ p₂ : Equiv.Perm (Fin k)}
          {g₁ : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃
            {y : Fin n // y ∉ Finset.univ.biUnion S₁.1}}
          {g₂ : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃
            {y : Fin n // y ∉ Finset.univ.biUnion S₂.1}},
          p₁ = p₂ → (∀ x, (g₁ x).1 = (g₂ x).1) →
          (⟨S₁, (p₁, g₁)⟩ : Σ S : {S : Fin r → Finset (Fin n) //
            S ∈ orderedDisjointSubsets n r k},
            Equiv.Perm (Fin k) × ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
              {y : Fin n // y ∉ Finset.univ.biUnion S.1})) = ⟨S₂, (p₂, g₂)⟩ := by
      intro S₁ S₂ hEq p₁ p₂ g₁ g₂ hp hg
      subst hEq
      congr 1
      exact Prod.ext hp (Equiv.ext fun x ↦ Subtype.ext (hg x))
    refine hSigma (Subtype.ext hS_eq) ?_ ?_
    · ext i
      have h1 := permPatternAt_apply A hA σ j₀ i
      have hcongr := orderEmbOfFin_congr (congrFun hS_eq j₀)
        (card_map_perm hA σ j₀) (hS'.1 j₀) (permPatternAt A hA σ j₀ i)
      have h2 : σ ((A j₀).orderEmbOfFin (hA'.1 j₀) i) = (S j₀).orderEmbOfFin (hS'.1 j₀) (p i) :=
        twinsAtInvFun_inl A hA ⟨S, hS⟩ p g j₀ i
      have hinj : (S j₀).orderEmbOfFin (hS'.1 j₀) (permPatternAt A hA σ j₀ i) =
          (S j₀).orderEmbOfFin (hS'.1 j₀) (p i) := by
        rw [← hcongr, h1, h2]
      exact congrArg Fin.val ((S j₀).orderEmbOfFin (hS'.1 j₀) |>.injective hinj)
    · intro x
      exact twinsAtInvFun_inr A hA ⟨S, hS⟩ p g x

/-- Exact permutation count for fixed positions `A ∈ orderedDisjointSubsets n r k`:
`Nat.card {σ | AreRTwinsAt k σ A} * (k!)^(r - 1) = n!` whenever `1 ≤ r`. -/
theorem natCard_areRTwinsAt_mul {n r k : ℕ} (hr : 1 ≤ r) {A : Fin r → Finset (Fin n)}
    (hA : A ∈ orderedDisjointSubsets n r k) :
    Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} * k ! ^ (r - 1) = n ! := by
  classical
  have hle : r * k ≤ n := mul_le_of_mem_orderedDisjointSubsets hA
  have hcard :
      Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} =
        (orderedDisjointSubsets n r k).card * (k ! * (n - r * k)!) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (twinsAtEquiv hr A hA), Fintype.card_sigma]
    have hterm :
        ∀ S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k},
          Fintype.card (Equiv.Perm (Fin k) ×
            ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
              {y : Fin n // y ∉ Finset.univ.biUnion S.1})) = k ! * (n - r * k)! := by
      intro S
      have hcA : Fintype.card {x : Fin n // x ∉ Finset.univ.biUnion A} = n - r * k := by
        rw [Fintype.card_of_subtype (Finset.univ.biUnion A)ᶜ (fun _ ↦ Finset.mem_compl),
          Finset.card_compl, Fintype.card_fin, card_biUnion_orderedDisjointSubsets hA]
      have hcS : Fintype.card {y : Fin n // y ∉ Finset.univ.biUnion S.1} = n - r * k := by
        rw [Fintype.card_of_subtype (Finset.univ.biUnion S.1)ᶜ (fun _ ↦ Finset.mem_compl),
          Finset.card_compl, Fintype.card_fin, card_biUnion_orderedDisjointSubsets S.2]
      let eCompl : {x : Fin n // x ∉ Finset.univ.biUnion A} ≃
          {y : Fin n // y ∉ Finset.univ.biUnion S.1} :=
        Fintype.equivOfCardEq (hcA.trans hcS.symm)
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eCompl.symm), Fintype.card_perm, hcA]
    have hsum :
        ∑ S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k},
            Fintype.card (Equiv.Perm (Fin k) ×
              ({x : Fin n // x ∉ Finset.univ.biUnion A} ≃
                {y : Fin n // y ∉ Finset.univ.biUnion S.1})) =
          ∑ _S : {S : Fin r → Finset (Fin n) // S ∈ orderedDisjointSubsets n r k},
            k ! * (n - r * k)! :=
      Finset.sum_congr rfl fun S _ ↦ hterm S
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [hcard]
  have hpow : k ! * k ! ^ (r - 1) = k ! ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  calc (orderedDisjointSubsets n r k).card * (k ! * (n - r * k)!) * k ! ^ (r - 1)
      = (n - r * k)! * ((orderedDisjointSubsets n r k).card * (k ! * k ! ^ (r - 1))) := by ring
    _ = (n - r * k)! * ((orderedDisjointSubsets n r k).card * k ! ^ r) := by rw [hpow]
    _ = (n - r * k)! * n.descFactorial (r * k) := by
        rw [card_orderedDisjointSubsets_mul_factorial]
    _ = n ! := Nat.factorial_mul_descFactorial hle

/-- Exact uniform probability `1 / (k!)^(r - 1)` for `AreRTwinsAt k σ A` when `1 ≤ r` and
`A ∈ orderedDisjointSubsets n r k`. -/
theorem uniformMeasure_real_areRTwinsAt {n r k : ℕ} (hr : 1 ≤ r)
    {A : Fin r → Finset (Fin n)} (hA : A ∈ orderedDisjointSubsets n r k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | AreRTwinsAt k σ A} =
      1 / ((k ! : ℝ) ^ (r - 1)) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have hmul :
      (Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} : ℝ) *
        (k ! : ℝ) ^ (r - 1) = (n ! : ℝ) := by
    exact_mod_cast natCard_areRTwinsAt_mul hr hA
  have hk_ne : (k ! : ℝ) ^ (r - 1) ≠ 0 := by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hn_ne hk_ne]
  linarith

/-- `AreRTwinsOnFamily k π ℱ` holds when `ℱ` is an unordered `r`-family of pairwise disjoint
`k`-subsets of `Fin n` on whose increasing enumerations `π` forms `$r$-twins`. -/
def AreRTwinsOnFamily {n r : ℕ} (k : ℕ) {α : Type*} [LT α] (π : Fin n → α)
    (ℱ : Finset (Finset (Fin n))) : Prop :=
  ℱ ∈ unorderedDisjointSubsets n r k ∧
    ∀ S ∈ ℱ, ∀ T ∈ ℱ, ∀ (hS : S.card = k) (hT : T.card = k),
      IsOrderIsomorphic (fun i ↦ π (S.orderEmbOfFin hS i)) (fun i ↦ π (T.orderEmbOfFin hT i))

theorem areRTwinsOnFamily_def {n r : ℕ} (k : ℕ) {α : Type*} [LT α] (π : Fin n → α)
    (ℱ : Finset (Finset (Fin n))) :
    AreRTwinsOnFamily (r := r) k π ℱ ↔
      ℱ ∈ unorderedDisjointSubsets n r k ∧
        ∀ S ∈ ℱ, ∀ T ∈ ℱ, ∀ (hS : S.card = k) (hT : T.card = k),
          IsOrderIsomorphic (fun i ↦ π (S.orderEmbOfFin hS i))
            (fun i ↦ π (T.orderEmbOfFin hT i)) :=
  Iff.rfl

/-- Characterization of `ContainsRTwins` for `1 ≤ k` via unordered `r`-families of pairwise
disjoint `k`-subsets. -/
theorem containsRTwins_iff_exists_areRTwinsOnFamily {n r k : ℕ} (hk : 1 ≤ k) {α : Type*} [LT α]
    (π : Fin n → α) :
    ContainsRTwins π r k ↔
      ∃ ℱ ∈ unorderedDisjointSubsets n r k, AreRTwinsOnFamily (r := r) k π ℱ := by
  classical
  rw [containsRTwins_def]
  constructor
  · rintro ⟨e, he⟩
    rw [areRTwins_def] at he
    let A : Fin r → Finset (Fin n) := fun j ↦ Finset.univ.map (e j).toEmbedding
    have hA : A ∈ orderedDisjointSubsets n r k := by
      rw [mem_orderedDisjointSubsets]
      refine ⟨fun j ↦ by simp [A], fun j₁ j₂ hne ↦ ?_⟩
      dsimp only [A]
      rw [← Finset.disjoint_coe]
      simpa using he.1 hne
    have hinj : Function.Injective A := ordered_injective hk hA
    let ℱ : Finset (Finset (Fin n)) := Finset.univ.image A
    have hℱ : ℱ ∈ unorderedDisjointSubsets n r k := by
      rw [mem_unorderedDisjointSubsets]
      refine ⟨?_, fun S hS ↦ ?_, fun S hS T hT hne ↦ ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
        exact (mem_orderedDisjointSubsets.mp hA).1 j
      · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS)
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hT)
        exact (mem_orderedDisjointSubsets.mp hA).2 fun h ↦ hne (congrArg A h)
    refine ⟨ℱ, hℱ, hℱ, fun S hS T hT hSc hTc ↦ ?_⟩
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hT
    have he₁ : e j₁ = (A j₁).orderEmbOfFin hSc :=
      Finset.orderEmbOfFin_unique' hSc fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have he₂ : e j₂ = (A j₂).orderEmbOfFin hTc :=
      Finset.orderEmbOfFin_unique' hTc fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [← he₁, ← he₂]
    exact he.2 j₁ j₂
  · rintro ⟨ℱ, hℱ, _, hfam⟩
    have hℱ' := mem_unorderedDisjointSubsets.mp hℱ
    let idx : Fin r ≃ ℱ := (Fintype.equivFinOfCardEq (by simp [hℱ'.1])).symm
    let e : Fin r → (Fin k ↪o Fin n) :=
      fun j ↦ (idx j).1.orderEmbOfFin (hℱ'.2.1 _ (idx j).2)
    refine ⟨e, ?_, ?_⟩
    · intro j₁ j₂ hne
      have hne' : (idx j₁).1 ≠ (idx j₂).1 := fun h ↦ hne (idx.injective (Subtype.ext h))
      have hd := hℱ'.2.2 (idx j₁).2 (idx j₂).2 hne'
      change Disjoint (Set.range (e j₁)) (Set.range (e j₂))
      dsimp only [e]
      rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
      exact hd
    · intro j₁ j₂
      exact hfam (idx j₁).1 (idx j₁).2 (idx j₂).1 (idx j₂).2 _ _

/-- Exact permutation count for an unordered family `ℱ ∈ unorderedDisjointSubsets n r k`:
`Nat.card {σ | AreRTwinsOnFamily k σ ℱ} * (k!)^(r - 1) = n!` whenever `1 ≤ r`. -/
theorem natCard_areRTwinsOnFamily_mul {n r k : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ unorderedDisjointSubsets n r k) :
    Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsOnFamily (r := r) k σ ℱ} * k ! ^ (r - 1) =
      n ! := by
  classical
  have hℱ' := mem_unorderedDisjointSubsets.mp hℱ
  let idx : Fin r ≃ ℱ := (Fintype.equivFinOfCardEq (by simp [hℱ'.1])).symm
  let A : Fin r → Finset (Fin n) := fun j ↦ (idx j).1
  have hA : A ∈ orderedDisjointSubsets n r k := by
    rw [mem_orderedDisjointSubsets]
    refine ⟨fun j ↦ hℱ'.2.1 _ (idx j).2, fun j₁ j₂ hne ↦ ?_⟩
    exact hℱ'.2.2 (idx j₁).2 (idx j₂).2 fun h ↦ hne (idx.injective (Subtype.ext h))
  have hiff : ∀ σ : Equiv.Perm (Fin n),
      AreRTwinsOnFamily (r := r) k σ ℱ ↔ AreRTwinsAt k σ A := by
    intro σ
    rw [areRTwinsOnFamily_def, areRTwinsAt_iff_isOrderIsomorphic hA]
    refine ⟨fun ⟨_, h⟩ j₁ j₂ ↦ h _ (idx j₁).2 _ (idx j₂).2 _ _,
      fun h ↦ ⟨hℱ, fun S hS T hT _ _ ↦ ?_⟩⟩
    obtain ⟨j₁, hj₁⟩ := idx.surjective ⟨S, hS⟩
    obtain ⟨j₂, hj₂⟩ := idx.surjective ⟨T, hT⟩
    have hS_eq : A j₁ = S := congrArg Subtype.val hj₁
    have hT_eq : A j₂ = T := congrArg Subtype.val hj₂
    subst hS_eq hT_eq
    exact h j₁ j₂
  have heq :
      Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsOnFamily (r := r) k σ ℱ} =
        Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsAt k σ A} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  rw [heq]
  exact natCard_areRTwinsAt_mul hr hA

/-- Exact uniform probability `1 / (k!)^(r - 1)` for `AreRTwinsOnFamily k σ ℱ` when `1 ≤ r` and
`ℱ ∈ unorderedDisjointSubsets n r k`. -/
theorem uniformMeasure_real_areRTwinsOnFamily {n r k : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ unorderedDisjointSubsets n r k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) | AreRTwinsOnFamily (r := r) k σ ℱ} =
      1 / ((k ! : ℝ) ^ (r - 1)) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have hmul :
      (Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsOnFamily (r := r) k σ ℱ} : ℝ) *
        (k ! : ℝ) ^ (r - 1) = (n ! : ℝ) := by
    exact_mod_cast natCard_areRTwinsOnFamily_mul hr hℱ
  have hk_ne : (k ! : ℝ) ^ (r - 1) ≠ 0 := by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hn_ne hk_ne]
  linarith

end CountingTwinsOnPositions

section FirstMomentMethod

/-- Number of unordered `r`-families of pairwise disjoint `k`-subsets of `Fin n` on which `π`
forms `$r$-twins`. -/
noncomputable def rTwinFamilyCount {n : ℕ} {α : Type*} [LT α] (π : Fin n → α)
    (r k : ℕ) : ℕ := by
  classical
  exact ((unorderedDisjointSubsets n r k).filter
    fun ℱ ↦ AreRTwinsOnFamily (r := r) k π ℱ).card

theorem rTwinFamilyCount_def {n : ℕ} {α : Type*} [LT α] (π : Fin n → α) (r k : ℕ) :
    rTwinFamilyCount π r k = by
      classical
      exact ((unorderedDisjointSubsets n r k).filter
        fun ℱ ↦ AreRTwinsOnFamily (r := r) k π ℱ).card :=
  rfl

/-- For `1 ≤ k`, `π` contains `$r$-twins` of length `k` if and only if
`1 ≤ rTwinFamilyCount π r k`. -/
theorem containsRTwins_iff_one_le_rTwinFamilyCount {n r k : ℕ} (hk : 1 ≤ k) {α : Type*} [LT α]
    (π : Fin n → α) :
    ContainsRTwins π r k ↔ 1 ≤ rTwinFamilyCount π r k := by
  classical
  rw [containsRTwins_iff_exists_areRTwinsOnFamily hk, rTwinFamilyCount_def,
    Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  simp [Finset.Nonempty, Finset.mem_filter]

/-- Exact first-moment identity for the number of `$r$-twins` of length `k` in a uniform random
permutation of `Fin n`: `E[X] = (n)_{rk} / (r! * (k!)^(2r - 1))`. -/
theorem integral_rTwinFamilyCount_eq {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ : Equiv.Perm (Fin n), (rTwinFamilyCount σ r k : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) := by
  classical
  let ind (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) : ℝ :=
    if AreRTwinsOnFamily (r := r) k σ ℱ then 1 else 0
  have hcount : ∀ σ : Equiv.Perm (Fin n),
      (rTwinFamilyCount σ r k : ℝ) = ∑ ℱ ∈ unorderedDisjointSubsets n r k, ind ℱ σ := by
    intro σ
    rw [rTwinFamilyCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
    dsimp only [ind]
    split_ifs <;> simp
  simp_rw [hcount]
  rw [MeasureTheory.integral_finsetSum _ fun ℱ _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  have hterm : ∀ ℱ ∈ unorderedDisjointSubsets n r k,
      (∫ σ : Equiv.Perm (Fin n), ind ℱ σ ∂Equiv.Perm.uniformMeasure (Fin n)) =
        1 / ((k ! : ℝ) ^ (r - 1)) := by
    intro ℱ hℱ
    rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
    have hsum :
        ∑ σ : Equiv.Perm (Fin n), ind ℱ σ =
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            AreRTwinsOnFamily (r := r) k σ ℱ).card : ℝ) := by
      simp [ind, Finset.sum_boole]
    rw [hsum, ← div_eq_inv_mul]
    have hprob := uniformMeasure_real_areRTwinsOnFamily hr hℱ
    rwa [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin] at hprob
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_unorderedDisjointSubsets_eq_real n r hk]
  have hpow : (k ! : ℝ) ^ r * (k ! : ℝ) ^ (r - 1) = (k ! : ℝ) ^ (2 * r - 1) := by
    rw [← pow_add, show r + (r - 1) = 2 * r - 1 by omega]
  calc (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ r) * (1 / (k ! : ℝ) ^ (r - 1))
      = (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * ((k ! : ℝ) ^ r * (k ! : ℝ) ^ (r - 1))) := by
        ring
    _ = (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) := by rw [hpow]

private lemma pow_div_exp_lt_factorial {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k / Real.exp k < (k ! : ℝ) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h0_le : (k : ℝ) ^ 0 / (0 ! : ℝ) ≤ ∑ i ∈ Finset.range k, (k : ℝ) ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (k : ℝ) ^ i / (i ! : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)
  have hsum : (k : ℝ) ^ 0 / (0 ! : ℝ) + (k : ℝ) ^ k / (k ! : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) := by
    rw [Finset.sum_range_succ]
    linarith
  have hle : 1 + (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp k := by
    have h0 : (k : ℝ) ^ 0 / (0 ! : ℝ) = 1 := by simp
    rw [h0] at hsum
    exact hsum.trans (Real.sum_le_exp_of_nonneg hk_nonneg (k + 1))
  have hlt : (k : ℝ) ^ k / (k ! : ℝ) < Real.exp k := by linarith
  have hexp_pos : (0 : ℝ) < Real.exp k := Real.exp_pos k
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
  rw [div_lt_iff₀ hexp_pos]
  rw [div_lt_iff₀ hfac_pos] at hlt
  linarith

private lemma descFactorial_div_bound {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) ≤
      ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) := by
  have hdesc : (n.descFactorial (r * k) : ℝ) ≤ (n : ℝ) ^ (r * k) := by
    exact_mod_cast Nat.descFactorial_le_pow n (r * k)
  have hfac_lb : (k : ℝ) ^ k / Real.exp k ≤ (k ! : ℝ) := (pow_div_exp_lt_factorial hk).le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv_le : ((k ! : ℝ))⁻¹ ≤ Real.exp k / (k : ℝ) ^ k := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (Real.exp_pos k)] at hfac_lb
    linarith
  have hinv_pow :
      ((k ! : ℝ) ^ (2 * r - 1))⁻¹ ≤ (Real.exp k / (k : ℝ) ^ k) ^ (2 * r - 1) := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hinv_le (2 * r - 1)
  have hexp_eq :
      (Real.exp k / (k : ℝ) ^ k) ^ (2 * r - 1) =
        (Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
    rw [div_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← pow_mul, ← pow_mul]
    have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, mul_comm ((k : ℝ)) _, Nat.mul_comm k (2 * r - 1)]
  calc (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1))
      ≤ (n : ℝ) ^ (r * k) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) := by
        gcongr
    _ = ((n : ℝ) ^ (r * k) / (r ! : ℝ)) * ((k ! : ℝ) ^ (2 * r - 1))⁻¹ := by ring
    _ ≤ ((n : ℝ) ^ (r * k) / (r ! : ℝ)) *
          (Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
        gcongr
        rw [← hexp_eq]
        exact hinv_pow
    _ = ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) := by
        rw [pow_mul ((n : ℝ)) r k, mul_div_assoc ((n : ℝ) ^ r), mul_pow, div_mul_eq_mul_div]

/-- Strict upper bound on `E[rTwinFamilyCount]` for `2 ≤ r`, `1 ≤ k`, and `1 ≤ n`. -/
theorem integral_rTwinFamilyCount_lt {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : 1 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ σ : Equiv.Perm (Fin n), (rTwinFamilyCount σ r k : ℝ) ∂Equiv.Perm.uniformMeasure (Fin n) <
      ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
  rw [integral_rTwinFamilyCount_eq (by omega) hk]
  have hle := descFactorial_div_bound (n := n) (by omega : 1 ≤ r) hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hbase_pos :
      0 < ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
    positivity
  have hrfac : (2 : ℝ) ≤ (r ! : ℝ) := by
    exact_mod_cast (by
      have : 2 ! ≤ r ! := Nat.factorial_le hr
      simpa using this : 2 ≤ r !)
  have hdiv :
      ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) <
        ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_le_of_lt hle hdiv

/-- Markov upper bound on the probability that a uniform random permutation contains `$r$-twins`
of length `k`, in descending-factorial form. -/
theorem uniformMeasure_containsRTwins_le_descFactorial {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | ContainsRTwins σ r k} ≤
      (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) := by
  classical
  rw [← integral_rTwinFamilyCount_eq hr hk, Equiv.Perm.uniformMeasure_real_setOf,
    Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_filter :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ) =
        ∑ σ : Equiv.Perm (Fin n), if ContainsRTwins σ r k then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hsum_filter]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  split_ifs with hσ
  · exact_mod_cast (containsRTwins_iff_one_le_rTwinFamilyCount hk σ).mp hσ
  · exact Nat.cast_nonneg _

/-- First-moment upper bound: for `2 ≤ r` and `1 ≤ k`,
`P(ContainsRTwins σ r k) ≤ (n^r * exp(2r - 1) / k^(2r - 1))^k`. -/
theorem uniformMeasure_containsRTwins_upper_bound {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | ContainsRTwins σ r k} ≤
      ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
  have hle1 := uniformMeasure_containsRTwins_le_descFactorial (n := n) (by omega : 1 ≤ r) hk
  have hle2 := descFactorial_div_bound (n := n) (by omega : 1 ≤ r) hk
  have hrfac : (1 : ℝ) ≤ (r ! : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hdiv :
      ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) ≤
        ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k :=
    div_le_self (by positivity) hrfac
  exact hle1.trans (hle2.trans hdiv)

private lemma pow_rpow_div_eq {n r : ℕ} (hn : 0 ≤ (n : ℝ)) (hr : 2 ≤ r) :
    ((n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) ^ (2 * r - 1) = (n : ℝ) ^ r := by
  have hpos : (2 * (r : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn, hcast, div_mul_cancel₀ _ hpos, Real.rpow_natCast]

private lemma natCard_containsRTwins_lt_factorial {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hk_ge : 2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤ (k : ℝ)) :
    (Nat.card {σ : Equiv.Perm (Fin n) // ContainsRTwins σ r k} : ℝ) <
      (1 / 2 : ℝ) ^ ((2 * r - 1) * k) * (n ! : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_le :
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ) ≤
        ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) *
          (n ! : ℝ) := by
    have hsum_filter :
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ) ≤
          ∑ σ : Equiv.Perm (Fin n), (rTwinFamilyCount σ r k : ℝ) := by
      have h1 :
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ) =
            ∑ σ : Equiv.Perm (Fin n), if ContainsRTwins σ r k then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [h1]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      split_ifs with hσ
      · exact_mod_cast (containsRTwins_iff_one_le_rTwinFamilyCount hk σ).mp hσ
      · exact Nat.cast_nonneg _
    have hexp_sum :
        (∑ σ : Equiv.Perm (Fin n), (rTwinFamilyCount σ r k : ℝ)) =
          ((n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1))) * (n ! : ℝ) := by
      let ind (ℱ : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) : ℝ :=
        if AreRTwinsOnFamily (r := r) k σ ℱ then 1 else 0
      have hcount : ∀ σ : Equiv.Perm (Fin n),
          (rTwinFamilyCount σ r k : ℝ) = ∑ ℱ ∈ unorderedDisjointSubsets n r k, ind ℱ σ := by
        intro σ
        rw [rTwinFamilyCount_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
        dsimp only [ind]
        split_ifs <;> simp
      simp_rw [hcount]
      rw [Finset.sum_comm]
      have hterm : ∀ ℱ ∈ unorderedDisjointSubsets n r k,
          ∑ σ : Equiv.Perm (Fin n), ind ℱ σ = (n ! : ℝ) / ((k ! : ℝ) ^ (r - 1)) := by
        intro ℱ hℱ
        have hs :
            ∑ σ : Equiv.Perm (Fin n), ind ℱ σ =
              (Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsOnFamily (r := r) k σ ℱ} : ℝ) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          simp [ind, Finset.sum_boole]
        rw [hs]
        have hmul :
            (Nat.card {σ : Equiv.Perm (Fin n) // AreRTwinsOnFamily (r := r) k σ ℱ} : ℝ) *
              (k ! : ℝ) ^ (r - 1) = (n ! : ℝ) := by
          exact_mod_cast natCard_areRTwinsOnFamily_mul (by omega : 1 ≤ r) hℱ
        exact eq_div_of_mul_eq (by positivity) hmul
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        card_unorderedDisjointSubsets_eq_real n r hk]
      have hpow : (k ! : ℝ) ^ r * (k ! : ℝ) ^ (r - 1) = (k ! : ℝ) ^ (2 * r - 1) := by
        rw [← pow_add, show r + (r - 1) = 2 * r - 1 by omega]
      calc (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ r) *
              ((n ! : ℝ) / (k ! : ℝ) ^ (r - 1))
          = (n.descFactorial (r * k) : ℝ) /
              ((r ! : ℝ) * ((k ! : ℝ) ^ r * (k ! : ℝ) ^ (r - 1))) * (n ! : ℝ) := by ring
        _ = (n.descFactorial (r * k) : ℝ) / ((r ! : ℝ) * (k ! : ℝ) ^ (2 * r - 1)) * (n ! : ℝ) := by
              rw [hpow]
    rw [hexp_sum] at hsum_filter
    exact hsum_filter.trans (mul_le_mul_of_nonneg_right
      (descFactorial_div_bound (by omega : 1 ≤ r) hk) (by positivity))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) ↦ ContainsRTwins σ r k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hσ
      have hle := hσ.mul_le
      nlinarith
    rw [hzero, Nat.cast_zero]
    positivity
  · have hpow_ge :
        2 ^ (2 * r - 1) * Real.exp (2 * (r : ℝ) - 1) * (n : ℝ) ^ r ≤ (k : ℝ) ^ (2 * r - 1) := by
      have h1 :
          (2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) ^ (2 * r - 1) ≤
            (k : ℝ) ^ (2 * r - 1) :=
        pow_le_pow_left₀ (by positivity) hk_ge (2 * r - 1)
      have hexp : (Real.exp 1) ^ (2 * r - 1) = Real.exp (2 * (r : ℝ) - 1) := by
        rw [← Real.exp_nat_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      have hrew :
          (2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) ^ (2 * r - 1) =
            2 ^ (2 * r - 1) * Real.exp (2 * (r : ℝ) - 1) * (n : ℝ) ^ r := by
        rw [mul_pow, mul_pow, hexp, pow_rpow_div_eq (Nat.cast_nonneg n) hr]
      rwa [← hrew]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hbase_le :
        (n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1) ≤
          (1 / 2 : ℝ) ^ (2 * r - 1) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpow_le :
        ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k ≤
          (1 / 2 : ℝ) ^ ((2 * r - 1) * k) := by
      calc ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k
          ≤ ((1 / 2 : ℝ) ^ (2 * r - 1)) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase_le k
        _ = (1 / 2 : ℝ) ^ ((2 * r - 1) * k) := (pow_mul (1 / 2 : ℝ) (2 * r - 1) k).symm
    have hrfac : (2 : ℝ) ≤ (r ! : ℝ) := by
      exact_mod_cast (by
        have : 2 ! ≤ r ! := Nat.factorial_le hr
        simpa using this : 2 ≤ r !)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hterm_pos :
        0 < ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
      positivity
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
    have hlt_rfac :
        ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) <
          ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ)
        ≤ ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k / (r ! : ℝ) *
            (n ! : ℝ) := hsum_le
      _ < ((n : ℝ) ^ r * Real.exp (2 * (r : ℝ) - 1) / (k : ℝ) ^ (2 * r - 1)) ^ k *
            (n ! : ℝ) := mul_lt_mul_of_pos_right hlt_rfac hfac_pos
      _ ≤ (1 / 2 : ℝ) ^ ((2 * r - 1) * k) * (n ! : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_le hfac_pos.le

/-- Exponential tail bound for `ContainsRTwins` above the threshold `2e n^{r/(2r-1)}`. -/
theorem uniformMeasure_containsRTwins_lt_pow_neg {n r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hk_ge : 2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤ (k : ℝ))
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ : Equiv.Perm (Fin n) | ContainsRTwins σ r k} <
      (1 / 2 : ℝ) ^ ((2 * r - 1) * k) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, div_lt_iff₀ (by positivity)]
  exact natCard_containsRTwins_lt_factorial hr hk hk_ge

end FirstMomentMethod

section AsymptoticUpperBounds

private lemma uniformMeasure_twinLength_gt_le {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) {C : ℝ}
    (hC : 2 * Real.exp 1 ≤ C)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)} ≤
      (1 / 2 : ℝ) ^ ((2 * r - 1) * Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))) := by
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : 1 ≤ Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) := by
    rw [Nat.succ_le_iff, Nat.ceil_pos]
    exact mul_pos hC_pos (Real.rpow_pos_of_pos hn_pos _)
  have hk_ge : 2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤
      (Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) : ℝ) := by
    have h1 : C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤
        (Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) : ℝ) :=
      Nat.le_ceil _
    have h2 :
        2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn_pos.le _)
    exact h2.trans h1
  have hsub :
      {σ : Equiv.Perm (Fin n) |
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)} ⊆
        {σ : Equiv.Perm (Fin n) |
          ContainsRTwins σ r (Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))))} := by
    intro σ hσ
    have hk_le : Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) ≤ twinLength σ r :=
      Nat.ceil_le.mpr hσ.le
    exact (le_twinLength_iff (by omega : 0 < r)).mp hk_le
  exact (MeasureTheory.measureReal_mono hsub).trans
    (uniformMeasure_containsRTwins_lt_pow_neg hr hk_pos hk_ge).le

private lemma uniformMeasure_twinLength_le_eq_one_sub (n r : ℕ) (C : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} =
      1 - (Equiv.Perm.uniformMeasure (Fin n)).real
        {σ : Equiv.Perm (Fin n) |
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)} := by
  have heq :
      {σ : Equiv.Perm (Fin n) |
          (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} =
        ({σ : Equiv.Perm (Fin n) |
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)})ᶜ := by
    ext σ
    simp [not_lt]
  rw [heq, MeasureTheory.measureReal_compl (Set.toFinite _).measurableSet,
    MeasureTheory.probReal_univ]

/-- For every `r ≥ 2` and `C ≥ 2e`, the probability that `twinLength σ r > C * n^{r / (2r - 1)}`
tends to `0` as `n → ∞`. -/
theorem tendsto_uniformMeasure_twinLength_gt_zero {r : ℕ} (hr : 2 ≤ r) {C : ℝ}
    (hC : 2 * Real.exp 1 ≤ C)
    (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
    (hsing : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n)) :
    Filter.Tendsto
      (fun n : ℕ ↦ @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
        (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
        {σ : Equiv.Perm (Fin n) |
          C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)})
      Filter.atTop (nhds 0) := by
  let k : ℕ → ℕ := fun n ↦ Nat.ceil (C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hexp_pos : (0 : ℝ) < (r : ℝ) / (2 * (r : ℝ) - 1) := by
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    exact div_pos (by linarith) (by linarith)
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
          (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
          {σ : Equiv.Perm (Fin n) |
            C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)} ≤
        (1 / 2 : ℝ) ^ ((2 * r - 1) * k n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact @uniformMeasure_twinLength_gt_le n r hr hn C hC (mPerm n) (hsing n)
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop := by
    have hrpow : Filter.Tendsto
        (fun n : ℕ ↦ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) Filter.atTop Filter.atTop :=
      (_root_.tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop |>.const_mul_atTop
        hC_pos
    rw [Filter.tendsto_atTop_atTop] at hrpow ⊢
    intro b
    obtain ⟨N, hN⟩ := hrpow (b : ℝ)
    refine ⟨N, fun n hn ↦ ?_⟩
    exact Nat.cast_le.mp ((hN n hn).trans (Nat.le_ceil _))
  have hmul_atTop : Filter.Tendsto (fun n : ℕ ↦ (2 * r - 1) * k n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hk_atTop ⊢
    intro b
    obtain ⟨N, hN⟩ := hk_atTop b
    refine ⟨N, fun n hn ↦ ?_⟩
    exact (hN n hn).trans (Nat.le_mul_of_pos_left (k n) (by omega))
  have hlim_rhs :
      Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ ((2 * r - 1) * k n)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hmul_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) hbound

/-- For every `r ≥ 2` and `C ≥ 2e`, the probability that `twinLength σ r ≤ C * n^{r / (2r - 1)}`
tends to `1` as `n → ∞`. -/
theorem tendsto_uniformMeasure_twinLength_le_one {r : ℕ} (hr : 2 ≤ r) {C : ℝ}
    (hC : 2 * Real.exp 1 ≤ C)
    (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
    (hsing : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n)) :
    Filter.Tendsto
      (fun n : ℕ ↦ @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
        (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
        {σ : Equiv.Perm (Fin n) |
          (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))})
      Filter.atTop (nhds 1) := by
  have hzero := tendsto_uniformMeasure_twinLength_gt_zero hr hC mPerm hsing
  have hcomp : ∀ n : ℕ,
      @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
          (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
          {σ : Equiv.Perm (Fin n) |
            (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} =
        1 - @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
          (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
          {σ : Equiv.Perm (Fin n) |
            C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)} :=
    fun n ↦ @uniformMeasure_twinLength_le_eq_one_sub n r C (mPerm n) (hsing n)
  simp_rw [hcomp]
  simpa using tendsto_const_nhds.sub hzero

/-- Asymptotically almost sure upper bound on the maximum twin length: for every `r ≥ 2`, there
exists `C > 0` such that `P(t^{(r)}(\Pi_n) > C n^{r/(2r-1)}) → 0` as `n → ∞`. -/
theorem aas_twinLength_upper {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > (0 : ℝ),
      ∀ (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
        (_ : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n)),
        Filter.Tendsto
          (fun n : ℕ ↦ @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
            {σ : Equiv.Perm (Fin n) |
              C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)})
          Filter.atTop (nhds 0) :=
  ⟨2 * Real.exp 1, by positivity,
    fun mPerm hsing ↦ tendsto_uniformMeasure_twinLength_gt_zero hr le_rfl mPerm hsing⟩

/-- Asymptotically almost sure upper bound on the maximum twin length in complementary form: for
every `r ≥ 2`, there exists `C > 0` such that `P(t^{(r)}(\Pi_n) ≤ C n^{r/(2r-1)}) → 1` as
`n → ∞`. -/
theorem aas_twinLength_upper_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ C > (0 : ℝ),
      ∀ (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
        (_ : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n)),
        Filter.Tendsto
          (fun n : ℕ ↦ @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
            {σ : Equiv.Perm (Fin n) |
              (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))})
          Filter.atTop (nhds 1) :=
  ⟨2 * Real.exp 1, by positivity,
    fun mPerm hsing ↦ tendsto_uniformMeasure_twinLength_le_one hr le_rfl mPerm hsing⟩

/-- Explicit deterministic upper bound for `minTwinLength r n`:
for every `r ≥ 2` and `n : ℕ`, `t^{(r)}(n) ≤ 2e n^{r / (2r - 1)}`. -/
theorem minTwinLength_le_of_two_le {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    (minTwinLength r n : ℝ) ≤ 2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [minTwinLength_zero, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  · let k : ℕ := Nat.ceil (2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hk_pos : 1 ≤ k := by
      rw [Nat.succ_le_iff, Nat.ceil_pos]
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos hn_pos _)
    have hk_ge : 2 * Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤ (k : ℝ) :=
      Nat.le_ceil _
    have hlt_fac :
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card : ℝ) <
          (n ! : ℝ) := by
      have h1 := natCard_containsRTwins_lt_factorial hr hk_pos hk_ge
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
      have hpow_le : (1 / 2 : ℝ) ^ ((2 * r - 1) * k) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ ((2 * r - 1) * k) * (n ! : ℝ) ≤ (n ! : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hpow_le (by positivity)
      exact h1.trans_le h2
    have hlt_nat :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k).card <
          (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      exact_mod_cast hlt_fac
    have hex : ∃ σ : Equiv.Perm (Fin n), ¬ ContainsRTwins σ r k := by
      by_contra h
      push Not at h
      have heq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ ContainsRTwins σ r k) =
          Finset.univ := by
        ext σ
        simp [h σ]
      rw [heq] at hlt_nat
      exact lt_irrefl _ hlt_nat
    obtain ⟨σ, hσ⟩ := hex
    have htwin_lt : twinLength σ r < k := twinLength_lt_of_not_containsRTwins (by omega) hσ
    have hmin_lt : minTwinLength r n < k :=
      lt_of_le_of_lt (minTwinLength_le_twinLength r σ) htwin_lt
    exact (Nat.lt_ceil.mp hmin_lt).le

/-- Big-O upper bound on `t^{(r)}(n)`: for every `r ≥ 2`, `t^{(r)}(n) = O(n^{r / (2r - 1)})`. -/
theorem minTwinLength_upper_bound {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ ↦ (minTwinLength r n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.exp 1) ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact minTwinLength_le_of_two_le hr n

end AsymptoticUpperBounds

end Papers.arxiv_2107_06974
