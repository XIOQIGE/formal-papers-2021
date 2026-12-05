module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Defs
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import Papers.arxiv_2112_02909.Bottlegraphs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the Ordered Critical Chromatic Number

General upper/lower class-size bounds and closed-form formulas for `χ_cr^*(H)` (`lowerClassBound`,
`upperClassBound`, `minClassBound`, `alphaPlus`/`alphaMinus`/`alphaMin` when `χ_<(H) = 2`, and
`threePartiteCritFormula` for complete `3`-partite ordered graphs) from Freschi and Treglown
(`arXiv:2112.02909`), proved under standard Lean axioms.

## Main declarations

- `lowerClassBound`, `lowerClassBound_def`, `upperClassBound`, `upperClassBound_def`,
  `card_filter_zero_le_lowerClassBound`, `card_filter_last_le_upperClassBound`,
  `exists_isIntervalColoring_card_zero_eq_lowerClassBound`,
  `exists_isIntervalColoring_card_last_eq_upperClassBound`, `one_le_lowerClassBound`,
  `lowerClassBound_le_card`, `upperClassBound_eq_lowerClassBound_reverseOrderedGraph`,
  `one_le_upperClassBound`, `upperClassBound_le_card`,
  `orderedCriticalChromaticNumber_ge_card_div_lowerClassBound`,
  `orderedCriticalChromaticNumber_ge_card_div_upperClassBound`, `minClassBound`,
  `minClassBound_def`, `le_minClassBound_of_isIntervalColoring`,
  `exists_isIntervalColoring_min_card_eq_minClassBound`, `one_le_minClassBound`,
  `minClassBound_mul_intervalChromaticNumber_le_card`, `exists_isSimpleBottlegraph_minClassBound`,
  `orderedCriticalChromaticNumber_le_card_div_minClassBound`,
  `orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min`,
  `orderedCriticalChromaticNumber_orderedCompleteMultipartite_last_min`, `alphaPlus`,
  `alphaPlus_def`, `alphaMinus`, `alphaMinus_def`, `alphaMin`, `alphaMin_def`,
  `orderedCriticalChromaticNumber_eq_of_intervalChromaticNumber_eq_two`,
  `threePartiteCritFormula`, `threePartiteCritFormula_def`,
  `orderedCriticalChromaticNumber_orderedCompleteMultipartite_three`.

## Source correspondence
`main.tex` (`arXiv:2112.02909`), Section 10 (`\label{lowerbound}`,
`\label{3partiteclaim1}`–`\label{3partiteclaim4}`, lines 1546–1809).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Shared ordered-tiling and order-reversal helpers -/

section SharedHelpers

private lemma intervalPrefixSum_add_le_prefixSum {r : ℕ} (sizes : Fin r → ℕ) {i j : Fin r}
    (hij : i < j) : intervalPrefixSum sizes i + sizes i ≤ intervalPrefixSum sizes j := by
  rw [intervalPrefixSum_def, add_comm, ← Finset.sum_insert (s := univ.filter (· < i)) (by simp)]
  exact Finset.sum_le_sum_of_subset fun _ hk ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_insert.mp hk).elim (· ▸ hij) fun h ↦ (mem_filter.mp h).2.trans hij⟩
private lemma hasPerfectOrderedTiling_self {h : ℕ} (H : SimpleGraph (Fin h)) :
    H.HasPerfectOrderedTiling H :=
  ⟨{univ}, ⟨by simp, fun _ hS ↦ ⟨OrderedCopy.id H, by rw [mem_singleton.mp hS]; ext; simp⟩⟩,
    by simp⟩
private lemma hasPerfectOrderedTiling_of_monotone_adj {h n₁ n₂ : ℕ} {H : SimpleGraph (Fin h)}
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)} (e : Fin n₁ ≃o Fin n₂)
    (hadj : ∀ u v, G₁.Adj u v → G₂.Adj (e u) (e v)) (htil : H.HasPerfectOrderedTiling G₁) :
    H.HasPerfectOrderedTiling G₂ :=
  ((hasPerfectOrderedTiling_mapOrderIso_iff (H := H) (G := G₁) e).mpr htil).mono_graph fun _ _ h ↦
    let ⟨_, a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj' e G₁ _ _).mp h; ha ▸ hb ▸ hadj a b hab
private lemma hasPerfectOrderedTiling_of_orderIso_left {h₁ h₂ n : ℕ} {H₁ : SimpleGraph (Fin h₁)}
    {H₂ : SimpleGraph (Fin h₂)} {G : SimpleGraph (Fin n)} (e : Fin h₁ ≃o Fin h₂)
    (hadj : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) (htil : H₁.HasPerfectOrderedTiling G) :
    H₂.HasPerfectOrderedTiling G :=
  let ⟨ℳ, hℳ, hℳu⟩ := htil; ⟨ℳ, ⟨hℳ.1, fun S hS ↦ let ⟨f, hf⟩ := hℳ.2 S hS
    ⟨OrderedCopy.ofStrictMono (f ∘ e.symm) (f.strictMono.comp e.symm.strictMono) fun huv ↦
      f.map_adj ((hadj _ _).mpr (by simpa using huv)),
      (e.symm.surjective.range_comp f).trans hf⟩⟩, hℳu⟩
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_congr {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ} (heq : ∀ i, s₁ i = s₂ i)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂) := funext heq ▸ htil
private lemma hasPerfectOrderedTiling_left_congr {k n : ℕ} {s₁ s₂ : Fin k → ℕ}
    {G : SimpleGraph (Fin n)} (heq : ∀ i, s₁ i = s₂ i)
    (htil : (orderedCompleteMultipartite s₁).HasPerfectOrderedTiling G) :
    (orderedCompleteMultipartite s₂).HasPerfectOrderedTiling G := funext heq ▸ htil
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_of_isIntervalColoring
    {h r : ℕ} {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite fun i ↦ #(univ.filter (c · = i))) :=
  let ⟨f, hsurj⟩ := exists_surjective_orderedCopy_orderedCompleteMultipartite hc (fun _ ↦ rfl)
  hasPerfectOrderedTiling_iff.mpr <|
    HasPerfectOrderedTilingOn.of_spansOrderedCopy ⟨f, by rw [Set.range_eq_univ.mpr hsurj, coe_univ]⟩
private lemma reverseOrderedGraph_orderedCompleteMultipartite_orderIso {k : ℕ} (s : Fin k → ℕ) :
    ∃ e : Fin (∑ i : Fin k, s i) ≃o Fin (∑ i : Fin k, s i.rev),
      ∀ u v, (reverseOrderedGraph (orderedCompleteMultipartite s)).Adj u v ↔
        (orderedCompleteMultipartite (fun i : Fin k ↦ s i.rev)).Adj (e u) (e v) := by
  let V : Fin k → Finset (Fin (∑ i : Fin k, s i)) :=
    fun j ↦ (intervalBlock s j.rev).map Fin.revPerm.toEmbedding
  have hmem : ∀ u j, u ∈ V j ↔ intervalPart s u.rev = j.rev := fun u j ↦ by
    simp only [V, mem_map, mem_intervalBlock, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨fun ⟨_, ha, hEq⟩ ↦ by simpa [← hEq] using ha, fun hu ↦ ⟨u.rev, hu, by simp⟩⟩
  obtain ⟨e₀, he₀⟩ := orderedCompleteMultipartite_orderIso_of_partition
    (reverseOrderedGraph (orderedCompleteMultipartite s)) V
    (by ext u; simp only [mem_biUnion, mem_univ, true_and, hmem, iff_true]
        exact ⟨(intervalPart s u.rev).rev, (Fin.rev_rev _).symm⟩)
    (fun _ _ hij _ hx _ hy ↦ Fin.rev_lt_rev.mp (lt_of_mem_intervalBlock s (Fin.rev_lt_rev.mpr hij)
      ((mem_intervalBlock s _ _).mpr ((hmem _ _).mp hy))
      ((mem_intervalBlock s _ _).mpr ((hmem _ _).mp hx))))
    (fun u v ↦ by
      simp only [reverseOrderedGraph_adj, orderedCompleteMultipartite_adj, hmem]
      exact ⟨fun h _ ⟨hu, hv⟩ ↦ h (hu.trans hv.symm), fun h hEq ↦ h (intervalPart s u.rev).rev
        ⟨(Fin.rev_rev _).symm, hEq.symm.trans (Fin.rev_rev _).symm⟩⟩)
  have hfun : (fun j : Fin k ↦ #(V j)) = fun j : Fin k ↦ s j.rev := funext fun j ↦ by simp [V]
  exact ⟨e₀.trans (Fin.castOrderIso (congrArg (fun f ↦ ∑ j, f j) hfun)), fun u v ↦
    (he₀ u v).trans (by generalize hf : (fun j : Fin k ↦ #(V j)) = f at *; subst hfun; rfl)⟩
private lemma orderedCriticalChromaticNumber_of_orderIso {h₁ h₂ : ℕ} {H₁ : SimpleGraph (Fin h₁)}
    {H₂ : SimpleGraph (Fin h₂)} (e : Fin h₁ ≃o Fin h₂)
    (hadj : ∀ u v, H₁.Adj u v ↔ H₂.Adj (e u) (e v)) :
    H₁.orderedCriticalChromaticNumber = H₂.orderedCriticalChromaticNumber := by
  have hbot : ∀ {k : ℕ} (s : Fin k → ℕ), H₁.IsBottlegraph s ↔ H₂.IsBottlegraph s := fun s ↦ by
    simp only [isBottlegraph_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ exists_congr
      fun _ ↦ and_congr_right fun _ ↦ ⟨hasPerfectOrderedTiling_of_orderIso_left e hadj,
        hasPerfectOrderedTiling_of_orderIso_left e.symm fun u v ↦ by
          simpa using (hadj (e.symm u) (e.symm v)).symm⟩
  simp only [orderedCriticalChromaticNumber_def, hbot]
private lemma card_filter_color_sum {h r : ℕ} (c : Fin h → Fin r) :
    ∑ i : Fin r, #(univ.filter fun u : Fin h ↦ c u = i) = h :=
  (card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) fun _ _ ↦ mem_univ _).symm.trans
    (by simp)
private lemma isIntervalColoring_cast {h r₁ r₂ : ℕ} {H : SimpleGraph (Fin h)} (hr : r₁ = r₂)
    {c : Fin h → Fin r₁} (hc : H.IsMonotoneIntervalColoring c) :
    H.IsMonotoneIntervalColoring (fun u ↦ Fin.cast hr (c u)) :=
  ⟨fun _ _ huv ↦ (isMonotoneIntervalColoring_iff.mp hc).1 huv, fun _ _ hadj hEq ↦
    (isMonotoneIntervalColoring_iff.mp hc).2 hadj (Fin.ext (congrArg (Fin.val : Fin r₂ → ℕ) hEq))⟩
private lemma image_castLE_eq_filter {n m : ℕ} (h : n ≤ m) :
    univ.image (Fin.castLE h) = univ.filter fun v : Fin m ↦ v.1 < n := by
  ext v; simp only [mem_image, mem_univ, true_and, mem_filter]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isLt, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext rfl⟩⟩
private lemma card_filter_val_lt {h t : ℕ} (ht : t ≤ h) :
    #(univ.filter fun u : Fin h ↦ u.1 < t) = t := by
  rw [← image_castLE_eq_filter ht, card_image_of_injective _ (Fin.castLE_injective ht)]; simp
private lemma card_tiling_eq_blowup_sum {h k : ℕ} {H : SimpleGraph (Fin h)} {sizes' : Fin k → ℕ}
    {σ : Equiv.Perm (Fin k)} {t : ℕ} {ℳ : Finset (Finset (Fin (∑ i, t * sizes' (σ i))))}
    (hℳ : H.IsOrderedTiling (orderedCompleteMultipartite fun i ↦ t * sizes' (σ i)) ℳ)
    (hℳu : ℳ.biUnion id = univ) : #ℳ * h = t * ∑ i : Fin k, sizes' i := by
  have h1 := hℳ.card_biUnion; rw [hℳu, card_univ, Fintype.card_fin, Fintype.card_fin] at h1
  rw [← h1, ← Finset.mul_sum]; exact congrArg (t * ·) (Fintype.sum_equiv σ _ _ fun _ ↦ rfl)
private lemma disjoint_image_inj {α β : Type*} [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) {S T : Finset α} (h : Disjoint S T) :
    Disjoint (S.image g) (T.image g) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨_, ha, ea⟩ := mem_image.mp h1; let ⟨_, hb, eb⟩ := mem_image.mp h2
    Finset.disjoint_left.mp h ha (hg (ea.trans eb.symm) ▸ hb)
private lemma hasPerfectOrderedTiling_of_family {h m n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} (f : Fin m → Fin h → Fin n) (hcard : m * h = n)
    (hmono : ∀ j, StrictMono (f j))
    (hinj : Function.Injective (fun p : Fin m × Fin h ↦ f p.1 p.2))
    (hadj : ∀ j {u v}, u < v → H.Adj u v → G.Adj (f j u) (f j v)) :
    H.HasPerfectOrderedTiling G := by
  have hsurj := (Finite.injective_iff_surjective_of_equiv
    (Fintype.equivOfCardEq (by simp [hcard]))).mp hinj
  have huniv : (univ : Finset (Fin m)).biUnion (fun j ↦ univ.image (f j)) = univ := by
    ext v; obtain ⟨⟨j, u⟩, rfl⟩ := hsurj v
    simp only [mem_biUnion, mem_univ, mem_image, true_and, iff_true]; exact ⟨j, u, rfl⟩
  rw [hasPerfectOrderedTiling_iff, ← huniv]
  exact HasPerfectOrderedTilingOn.biUnion (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ let ⟨u, _, eu⟩ := mem_image.mp h1; let ⟨v, _, ev⟩ := mem_image.mp h2
        hne (congrArg Prod.fst (hinj (a₁ := (j₂, v)) (a₂ := (j₁, u)) (ev.trans eu.symm))).symm)
    fun j _ ↦ HasPerfectOrderedTilingOn.of_spansOrderedCopy ⟨OrderedCopy.ofStrictMono (f j)
      (hmono j) fun huv ↦ (lt_or_gt_of_ne huv.ne).elim (fun h ↦ hadj j h huv)
        (fun h ↦ (hadj j h huv.symm).symm), by ext x; simp [Set.mem_range]⟩
private lemma hasPerfectOrderedTilingOn_image_of_strictMono {h k k' : ℕ} {H : SimpleGraph (Fin h)}
    {s : Fin k → ℕ} {s' : Fin k' → ℕ} (emb : Fin (∑ i, s' i) → Fin (∑ i, s i))
    (hmono : StrictMono emb) (ι : Fin k' → Fin k) (hι : Function.Injective ι)
    (hpart : ∀ u, intervalPart s (emb u) = ι (intervalPart s' u))
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s')) :
    H.HasPerfectOrderedTilingOn (orderedCompleteMultipartite s) (univ.image emb) :=
  let ⟨ℳ, hℳ, hℳu⟩ := htil
  ⟨ℳ.image (image emb), ⟨fun _ hA _ hB hne ↦
    let ⟨_, hS, eS⟩ := mem_image.mp hA; let ⟨_, hT, eT⟩ := mem_image.mp hB
    eS ▸ eT ▸ disjoint_image_inj hmono.injective (hℳ.1 hS hT (hne <| eS ▸ eT ▸ congrArg _ ·)),
  fun _ hA ↦ let ⟨_, hS, eS⟩ := mem_image.mp hA; let ⟨f, hf⟩ := hℳ.2 _ hS
    ⟨OrderedCopy.ofStrictMono (emb ∘ f) (hmono.comp f.strictMono) fun hadj ↦ by
      simp only [orderedCompleteMultipartite_adj, Function.comp_apply, hpart]
      exact fun hEq ↦ (orderedCompleteMultipartite_adj s').mp (f.map_adj hadj) (hι hEq),
      by rw [← eS, coe_image, ← hf]; exact Set.range_comp emb f⟩⟩,
  by ext w; simp only [mem_biUnion, mem_image, id_eq, mem_univ, true_and]
     exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hw⟩ ↦ let ⟨u, _, hu⟩ := mem_image.mp hw; ⟨u, hu⟩,
       fun ⟨u, hu⟩ ↦ let ⟨S, hS, huS⟩ := mem_biUnion.mp (hℳu.symm ▸ mem_univ u)
         ⟨S.image emb, ⟨S, hS, rfl⟩, mem_image.mpr ⟨u, huS, hu⟩⟩⟩⟩
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_add {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s₁ s₂ : Fin k → ℕ}
    (h₁ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁))
    (h₂ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ s₁ i + s₂ i)) := by
  let s : Fin k → ℕ := fun i ↦ s₁ i + s₂ i
  let mkE (s' off : Fin k → ℕ) (hb : ∀ i a, a < s' i → off i + a < s i)
      (u : Fin (∑ i, s' i)) : Fin (∑ i, s i) :=
    intervalSigmaEquiv s ⟨intervalPart s' u, ⟨off (intervalPart s' u) +
      (u.1 - intervalPrefixSum s' (intervalPart s' u)),
      hb _ _ (by have := (intervalPart_eq_iff s' u _).mp rfl; omega)⟩⟩
  have hmono : ∀ s' off hb, StrictMono (mkE s' off hb) := fun s' off hb u v huv ↦ by
    have hpu := (intervalPart_eq_iff s' u _).mp rfl; have hpv := (intervalPart_eq_iff s' v _).mp rfl
    rcases eq_or_lt_of_le (monotone_intervalPart s' huv.le) with hp | hp
    · have : u.1 < v.1 := huv
      rw [Fin.lt_def]; simp only [mkE, intervalSigmaEquiv_apply_val, hp] at hpu ⊢; omega
    · exact lt_of_mem_intervalBlock s hp ((mem_intervalBlock s _ _).mpr
        (intervalPart_intervalSigmaEquiv s _))
        ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
  let e₁ := mkE s₁ (fun _ ↦ 0) fun _ _ ha ↦ by dsimp [s]; omega
  let e₂ := mkE s₂ s₁ fun _ _ ha ↦ Nat.add_lt_add_left ha _
  have hm₁ := hmono s₁ (fun _ ↦ 0) (fun _ _ ha ↦ by dsimp [s]; omega)
  have hm₂ := hmono s₂ s₁ (fun _ _ ha ↦ Nat.add_lt_add_left ha _)
  have hdisj : Disjoint (univ.image e₁) (univ.image e₂) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases mem_image.mp h1 with ⟨u, -, rfl⟩; rcases mem_image.mp h2 with ⟨v, -, hEq⟩
    have hfst : intervalPart s₂ v = intervalPart s₁ u :=
      congrArg Sigma.fst ((intervalSigmaEquiv s).injective hEq)
    have hval := congrArg Fin.val hEq; have hpu := (intervalPart_eq_iff s₁ u _).mp rfl
    simp only [e₁, e₂, mkE, intervalSigmaEquiv_apply_val, hfst, zero_add] at hval; omega
  have hunion : univ.image e₁ ∪ univ.image e₂ = univ := eq_univ_of_card _ (by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hm₁.injective,
      card_image_of_injective _ hm₂.injective]
    simp only [card_univ, Fintype.card_fin, ← Finset.sum_add_distrib]; rfl)
  rw [hasPerfectOrderedTiling_iff, ← hunion]
  exact (hasPerfectOrderedTilingOn_image_of_strictMono e₁ hm₁ id Function.injective_id
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₁).union
    (hasPerfectOrderedTilingOn_image_of_strictMono e₂ hm₂ id Function.injective_id
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₂) hdisj
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_mul {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s : Fin k → ℕ} (m : ℕ)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ m * s i)) := by
  induction m with
  | zero => exact ⟨∅, isOrderedTiling_empty H _, by ext v; exact absurd v.isLt (by simp)⟩
  | succ m ih => exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun _ ↦ by ring)
                     (hasPerfectOrderedTiling_orderedCompleteMultipartite_add ih htil)
private lemma hasPerfectOrderedTiling_reverseOrderedGraph_iff {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} :
    (reverseOrderedGraph H).HasPerfectOrderedTiling (reverseOrderedGraph G) ↔
      H.HasPerfectOrderedTiling G := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasPerfectOrderedTiling G' →
      (reverseOrderedGraph H').HasPerfectOrderedTiling (reverseOrderedGraph G') :=
    fun ⟨ℳ, hℳ, hℳu⟩ ↦ ⟨ℳ.image (Finset.image Fin.rev),
      ⟨fun _ hA _ hB hne ↦ let ⟨_, hS, eS⟩ := mem_image.mp hA; let ⟨_, hT, eT⟩ := mem_image.mp hB
        eS ▸ eT ▸ disjoint_image_inj Fin.rev_injective (hℳ.1 hS hT (hne <| eS ▸ eT ▸ congrArg _ ·)),
      fun _ hA ↦ let ⟨_, hS, eS⟩ := mem_image.mp hA; let ⟨f, hf⟩ := hℳ.2 _ hS
        ⟨f.reverse, by
          rw [← eS, coe_image, ← hf]; ext v
          simp only [Set.mem_range, OrderedCopy.reverse_apply, Set.mem_image]
          exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u.rev, ⟨u.rev, rfl⟩, hu⟩,
            fun ⟨_, ⟨u, rfl⟩, hv⟩ ↦ ⟨u.rev, by simpa using hv⟩⟩⟩⟩,
      by ext v; simp only [mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
         rcases mem_biUnion.mp (hℳu.symm ▸ mem_univ v.rev) with ⟨S, hS, hvS⟩
         exact ⟨_, ⟨S, hS, rfl⟩, mem_image.mpr ⟨v.rev, hvS, Fin.rev_rev v⟩⟩⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩
private lemma hasPerfectOrderedTiling_trans {h₁ h₂ n : ℕ} {H₁ : SimpleGraph (Fin h₁)}
    {H₂ : SimpleGraph (Fin h₂)} {G : SimpleGraph (Fin n)}
    (h12 : H₁.HasPerfectOrderedTiling H₂) (h23 : H₂.HasPerfectOrderedTiling G) :
    H₁.HasPerfectOrderedTiling G := by
  rcases h12 with ⟨ℳ₁, hℳ₁, hℳ₁u⟩; rcases h23 with ⟨ℳ₂, hℳ₂, hℳ₂u⟩
  rw [hasPerfectOrderedTiling_iff, ← hℳ₂u]
  refine HasPerfectOrderedTilingOn.biUnion hℳ₂.1 fun S hS ↦ ?_; rcases hℳ₂.2 S hS with ⟨f, hf⟩
  have hS_eq : ℳ₁.biUnion (image f) = S := by
    ext v; simp only [mem_biUnion, mem_image]
    exact ⟨fun ⟨_, _, _, _, hav⟩ ↦ hav ▸ mem_coe.mp (hf ▸ Set.mem_range_self _), fun hv ↦
      let ⟨a, ha⟩ := hf.symm ▸ mem_coe.mpr hv
      let ⟨A, hA, haA⟩ := mem_biUnion.mp (hℳ₁u.symm ▸ mem_univ a); ⟨A, hA, a, haA, ha⟩⟩
  rw [← hS_eq]
  exact HasPerfectOrderedTilingOn.biUnion
    (fun _ hA _ hB hne ↦ disjoint_image_inj f.injective (hℳ₁.1 hA hB hne)) fun A hA ↦
    let ⟨g, hg⟩ := hℳ₁.2 A hA; HasPerfectOrderedTilingOn.of_spansOrderedCopy
      ⟨f.comp g, by rw [coe_image, ← hg]; exact Set.range_comp f g⟩

end SharedHelpers

/-! ### 2. First and last interval color-class bounds (Proposition 10.1) -/

section LowerClassBounds

private lemma exists_color_sSup {h : ℕ} (H : SimpleGraph (Fin h)) (p : ℕ → Prop)
    [DecidablePred p] :
    ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
      #(univ.filter fun u ↦ p (c u : ℕ)) = sSup {k : ℕ | ∃ c : Fin h →
        Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
          #(univ.filter fun u ↦ p (c u : ℕ)) = k} :=
  let ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  Nat.sSup_mem (s := {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
    H.IsMonotoneIntervalColoring c ∧ #(univ.filter fun u ↦ p (c u : ℕ)) = k}) ⟨_, c₀, hc₀, rfl⟩
    ⟨h, fun _ ⟨_, _, e⟩ ↦ e ▸ (card_le_univ _).trans_eq (Fintype.card_fin h)⟩
/-- Maximum cardinality `ℓ_-(H)` of the first color class across minimum interval colorings. -/
noncomputable def lowerClassBound {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
    H.IsMonotoneIntervalColoring c ∧ #(univ.filter fun u ↦ (c u : ℕ) = 0) = k}
/-- Definitional expansion of `lowerClassBound`. -/
theorem lowerClassBound_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    lowerClassBound H = sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
      H.IsMonotoneIntervalColoring c ∧ #(univ.filter fun u ↦ (c u : ℕ) = 0) = k} := rfl
/-- Maximum cardinality `ℓ_-^*(H)` of the last color class across minimum interval colorings. -/
noncomputable def upperClassBound {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
    #(univ.filter fun u ↦ (c u : ℕ) = H.intervalChromaticNumber - 1) = k}
/-- Definitional expansion of `upperClassBound`. -/
theorem upperClassBound_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    upperClassBound H = sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
      H.IsMonotoneIntervalColoring c ∧
        #(univ.filter fun u ↦ (c u : ℕ) = H.intervalChromaticNumber - 1) = k} := rfl
/-- Every minimum interval coloring of `H` has first color class of size `≤ lowerClassBound H`. -/
theorem card_filter_zero_le_lowerClassBound {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin H.intervalChromaticNumber} (hc : H.IsMonotoneIntervalColoring c) :
    #(univ.filter fun u ↦ (c u : ℕ) = 0) ≤ lowerClassBound H :=
  le_csSup ⟨h, fun _ ⟨_, _, e⟩ ↦ e ▸ (card_le_univ _).trans_eq (Fintype.card_fin h)⟩ ⟨c, hc, rfl⟩
/-- Every minimum interval coloring of `H` has last color class of size `≤ upperClassBound H`. -/
theorem card_filter_last_le_upperClassBound {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin H.intervalChromaticNumber} (hc : H.IsMonotoneIntervalColoring c) :
    #(univ.filter fun u ↦ (c u : ℕ) = H.intervalChromaticNumber - 1) ≤ upperClassBound H :=
  le_csSup ⟨h, fun _ ⟨_, _, e⟩ ↦ e ▸ (card_le_univ _).trans_eq (Fintype.card_fin h)⟩ ⟨c, hc, rfl⟩
/-- Attainment of `lowerClassBound`: some minimum interval coloring attains `lowerClassBound H`. -/
theorem exists_isIntervalColoring_card_zero_eq_lowerClassBound {h : ℕ} (H : SimpleGraph (Fin h)) :
    ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
      #(univ.filter fun u ↦ (c u : ℕ) = 0) = lowerClassBound H := exists_color_sSup H (· = 0)
/-- Attainment of `upperClassBound`: some minimum interval coloring attains `upperClassBound H`. -/
theorem exists_isIntervalColoring_card_last_eq_upperClassBound {h : ℕ} (H : SimpleGraph (Fin h)) :
    ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
      #(univ.filter fun u ↦ (c u : ℕ) = H.intervalChromaticNumber - 1) = upperClassBound H :=
  exists_color_sSup H (· = H.intervalChromaticNumber - 1)
/-- Positivity `1 ≤ lowerClassBound H` when `1 ≤ h`. -/
theorem one_le_lowerClassBound {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    1 ≤ lowerClassBound H := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩; have hr := one_le_intervalChromaticNumber H
  obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_zero_eq_lowerClassBound H
  rw [← hcard, show (univ.filter fun u : Fin h ↦ (c u : ℕ) = 0) =
      univ.filter fun u : Fin h ↦ c u = ⟨0, hr⟩ from by ext u; simp [Fin.ext_iff]]
  exact card_pos.mpr
    (nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc ⟨0, hr⟩)
/-- Upper bound `lowerClassBound H ≤ h`. -/
theorem lowerClassBound_le_card {h : ℕ} (H : SimpleGraph (Fin h)) : lowerClassBound H ≤ h :=
  let ⟨_, _, hcard⟩ := exists_isIntervalColoring_card_zero_eq_lowerClassBound H
  hcard ▸ (card_le_univ _).trans_eq (Fintype.card_fin h)
private lemma card_filter_rev_zero_eq_last {h r : ℕ} (c : Fin h → Fin r) :
    #(univ.filter fun u : Fin h ↦ ((c u.rev).rev : ℕ) = r - 1) =
      #(univ.filter fun u : Fin h ↦ (c u : ℕ) = 0) :=
  card_bij (fun u _ ↦ u.rev)
    (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, by
      have := (c u.rev).isLt; have := (mem_filter.mp hu).2; rw [Fin.val_rev] at *; omega⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun u hu ↦ ⟨u.rev, mem_filter.mpr ⟨mem_univ _, by
      have := (c u).isLt; have := (mem_filter.mp hu).2; simp [Fin.val_rev]; omega⟩, by simp⟩)
/-- Order-reversal identity `upperClassBound H = lowerClassBound (reverseOrderedGraph H)`. -/
theorem upperClassBound_eq_lowerClassBound_reverseOrderedGraph {h : ℕ}
    (H : SimpleGraph (Fin h)) :
    upperClassBound H = lowerClassBound (reverseOrderedGraph H) := by
  have hrev := intervalChromaticNumber_reverseOrderedGraph H
  rw [upperClassBound_def, lowerClassBound_def]; congr 1; ext k
  refine ⟨fun ⟨c, hc, hEq⟩ ↦ ⟨fun u ↦ Fin.cast hrev.symm (c u.rev).rev,
      isIntervalColoring_cast hrev.symm hc.reverse, by
        simpa [Fin.val_cast, Fin.rev_rev, ← hEq] using
          (card_filter_rev_zero_eq_last fun u : Fin h ↦ (c u.rev).rev).symm⟩,
    fun ⟨c, hc, hEq⟩ ↦ ⟨fun u ↦ Fin.cast hrev (c u.rev).rev, isIntervalColoring_cast hrev
      (by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hc.reverse),
      by simp_rw [Fin.val_cast, ← hrev, card_filter_rev_zero_eq_last, hEq]⟩⟩
/-- Positivity `1 ≤ upperClassBound H` when `1 ≤ h`. -/
theorem one_le_upperClassBound {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    1 ≤ upperClassBound H :=
  (upperClassBound_eq_lowerClassBound_reverseOrderedGraph H).symm ▸
    one_le_lowerClassBound hh (reverseOrderedGraph H)
/-- Upper bound `upperClassBound H ≤ h`. -/
theorem upperClassBound_le_card {h : ℕ} (H : SimpleGraph (Fin h)) : upperClassBound H ≤ h :=
  (upperClassBound_eq_lowerClassBound_reverseOrderedGraph H).symm ▸
    lowerClassBound_le_card (reverseOrderedGraph H)
/-- Lower bound on `χ_cr^*(H)` via `lowerClassBound`: for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`, `h / ℓ_-(H) ≤ χ_cr^*(H)`. -/
theorem orderedCriticalChromaticNumber_ge_card_div_lowerClassBound {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) :
    (h : ℝ) / (lowerClassBound H : ℝ) ≤ H.orderedCriticalChromaticNumber := by
  have hh1 : 1 ≤ h := by have := hχ.trans (by simpa using intervalChromaticNumber_le_card H); omega
  have hℓ1 : 1 ≤ lowerClassBound H := one_le_lowerClassBound hh1 H
  refine le_csInf ⟨_, h, fun _ ↦ 1, (isSimpleBottlegraph_const_one hh1 H).isBottlegraph, rfl⟩ ?_
  rintro c ⟨k, sizes, hb, rfl⟩; have hk2 : 2 ≤ k := hχ.trans hb.intervalChromaticNumber_le
  obtain ⟨sizes', m, i₀, hb', hcr', hm_pos, hi₀_le, hrest⟩ := exists_bottlegraph_canonical_shape hb
  let j₁ : Fin k := if (i₀ : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₁_ne : j₁ ≠ i₀ := fun h ↦ by
    dsimp only [j₁] at h; split_ifs at h <;> have := congrArg Fin.val h <;> simp_all
  let σ : Equiv.Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ j₁
  obtain ⟨t, ht, ℳ, hℳ, hℳu⟩ := (isBottlegraph_iff.mp hb').2.2 σ
  let s : Fin k → ℕ := fun i ↦ t * sizes' (σ i); let B₀ := intervalBlock s ⟨0, by omega⟩
  obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  have hc₀' := isMonotoneIntervalColoring_iff.mp hc₀
  have hcopy_le : ∀ S ∈ ℳ, #(S ∩ B₀) ≤ lowerClassBound H := fun S hS ↦ by
    rcases hℳ.2 S hS with ⟨f, hf⟩
    have hdown : ∀ {u v : Fin h}, u ≤ v → (intervalPart s (f v) : ℕ) = 0 →
        (intervalPart s (f u) : ℕ) = 0 :=
      fun huv hv ↦ Nat.eq_zero_of_le_zero (hv ▸ monotone_intervalPart s (f.monotone huv))
    let c' : Fin h → Fin H.intervalChromaticNumber := fun u ↦
      if (intervalPart s (f u) : ℕ) = 0 then ⟨0, by omega⟩ else c₀ u
    have hc' : H.IsMonotoneIntervalColoring c' :=
      isMonotoneIntervalColoring_iff.mpr ⟨fun u v huv ↦ by
      change (c' u : ℕ) ≤ (c' v : ℕ); dsimp only [c']; split_ifs
      exacts [le_rfl, Nat.zero_le _, absurd (hdown huv ‹_›) ‹_›, hc₀'.1 huv], fun u v hadj hEq ↦ by
      wlog huv : u < v generalizing u v
      · exact this v u hadj.symm hEq.symm (lt_of_le_of_ne (not_lt.mp huv) hadj.ne')
      dsimp only [c'] at hEq; split_ifs at hEq with hu hv1 hv2
      · exact ((orderedCompleteMultipartite_adj s).mp (f.map_adj hadj))
          (Fin.ext (hu.trans hv1.symm))
      · have : (c₀ v : ℕ) = 0 := (congrArg Fin.val hEq).symm
        exact hc₀'.2 hadj (Fin.ext (by have := hc₀'.1 huv.le; omega))
      · exact hu (hdown huv.le hv2)
      · exact hc₀'.2 hadj hEq⟩
    exact (((card_le_card fun _ hv ↦ by
      rcases hf.symm ▸ mem_coe.mpr (mem_inter.mp hv).1 with ⟨u, rfl⟩
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, by
        simp [c', congrArg Fin.val ((mem_intervalBlock s _ _).mp (mem_inter.mp hv).2)]⟩, rfl⟩).trans
      card_image_le).trans (card_filter_zero_le_lowerClassBound hc'))
  have hB₀_le : t * m ≤ #ℳ * lowerClassBound H :=
    (by rw [card_intervalBlock]; simp [s, hrest (σ ⟨0, by omega⟩) (by simpa [σ])] :
        t * m = #B₀).trans_le <| (card_le_card fun v hv ↦
      let ⟨S, hS, hvS⟩ := mem_biUnion.mp (hℳu.symm ▸ mem_univ v)
      mem_biUnion.mpr ⟨S, hS, mem_inter.mpr ⟨hvS, hv⟩⟩).trans
        (card_biUnion_le.trans ((Finset.sum_le_sum hcopy_le).trans (by simp)))
  rw [← hcr', criticalChromaticNumber_completeMultipartite_bottlegraph hk2 i₀ sizes' hm_pos
    ((isBottlegraph_iff.mp hb').2.1 i₀) hi₀_le hrest,
    div_le_div_iff₀ (by exact_mod_cast hℓ1) (by exact_mod_cast hm_pos)]
  exact_mod_cast Nat.le_of_mul_le_mul_left ((by ring : t * (h * m) = t * m * h).trans_le
    ((Nat.mul_le_mul_right h hB₀_le).trans_eq
      (by rw [mul_right_comm, card_tiling_eq_blowup_sum hℳ hℳu]; ring))) ht
/-- Lower bound on `χ_cr^*(H)` via `upperClassBound`: for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`, `h / ℓ_-^*(H) ≤ χ_cr^*(H)`. -/
theorem orderedCriticalChromaticNumber_ge_card_div_upperClassBound {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) :
    (h : ℝ) / (upperClassBound H : ℝ) ≤ H.orderedCriticalChromaticNumber := by
  have h1 := orderedCriticalChromaticNumber_ge_card_div_lowerClassBound
    (by rwa [intervalChromaticNumber_reverseOrderedGraph] :
      2 ≤ (reverseOrderedGraph H).intervalChromaticNumber)
  rwa [← upperClassBound_eq_lowerClassBound_reverseOrderedGraph,
    orderedCriticalChromaticNumber_reverseOrderedGraph] at h1

end LowerClassBounds

/-! ### 3. Minimum interval-class upper bound (Proposition 10.2) -/

section MinClassBound

/-- Maximum over all minimum interval colorings of `H` of the minimum color-class size
`ℓ_+(H)`. -/
noncomputable def minClassBound {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
    (∀ i, k ≤ #(univ.filter fun u ↦ c u = i)) ∧ (∃ i, #(univ.filter fun u ↦ c u = i) = k)}
/-- Definitional expansion of `minClassBound`. -/
theorem minClassBound_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    minClassBound H = sSup {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
      H.IsMonotoneIntervalColoring c ∧ (∀ i, k ≤ #(univ.filter fun u ↦ c u = i)) ∧
      (∃ i, #(univ.filter fun u ↦ c u = i) = k)} := rfl
private lemma bddAbove_minClassBound_set {h : ℕ} (H : SimpleGraph (Fin h)) :
    BddAbove {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
      (∀ i, k ≤ #(univ.filter fun u ↦ c u = i)) ∧ (∃ i, #(univ.filter fun u ↦ c u = i) = k)} :=
  ⟨h, fun _ ⟨_, _, _, _, e⟩ ↦ e ▸ (card_le_univ _).trans_eq (Fintype.card_fin h)⟩
private lemma exists_min_color {h : ℕ} (hh : 1 ≤ h) {H : SimpleGraph (Fin h)}
    (c : Fin h → Fin H.intervalChromaticNumber) : ∃ i₀ : Fin H.intervalChromaticNumber,
    ∀ i, #(univ.filter fun u : Fin h ↦ c u = i₀) ≤ #(univ.filter fun u : Fin h ↦ c u = i) := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' ⟨⟨0, one_le_intervalChromaticNumber H⟩, mem_univ _⟩
    fun i ↦ #(univ.filter fun u : Fin h ↦ c u = i)
  exact ⟨i₀, fun i ↦ hi₀ ▸ inf'_le (f := fun j ↦ #(univ.filter fun u ↦ c u = j)) (mem_univ i)⟩
/-- Any minimum interval coloring with all classes of size `≥ k` witnesses `k ≤ minClassBound H`. -/
theorem le_minClassBound_of_isIntervalColoring {h : ℕ} {H : SimpleGraph (Fin h)} (hh : 1 ≤ h)
    {c : Fin h → Fin H.intervalChromaticNumber} (hc : H.IsMonotoneIntervalColoring c) {k : ℕ}
    (hk : ∀ i : Fin H.intervalChromaticNumber, k ≤ #(univ.filter fun u ↦ c u = i)) :
    k ≤ minClassBound H :=
  let ⟨i₀, hi₀⟩ := exists_min_color hh c
  (hk i₀).trans (le_csSup (bddAbove_minClassBound_set H) ⟨c, hc, hi₀, i₀, rfl⟩)
/-- Attainment of `minClassBound`: when `1 ≤ h`, some minimum interval coloring achieves
`minClassBound H`. -/
theorem exists_isIntervalColoring_min_card_eq_minClassBound {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) :
    ∃ c : Fin h → Fin H.intervalChromaticNumber, H.IsMonotoneIntervalColoring c ∧
      (∀ i, minClassBound H ≤ #(univ.filter fun u ↦ c u = i)) ∧
      (∃ i, #(univ.filter fun u ↦ c u = i) = minClassBound H) := by
  obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  obtain ⟨i₀, hi₀⟩ := exists_min_color hh c₀
  exact Nat.sSup_mem (s := {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
    H.IsMonotoneIntervalColoring c ∧ (∀ i, k ≤ #(univ.filter fun u ↦ c u = i)) ∧
      (∃ i, #(univ.filter fun u ↦ c u = i) = k)})
    ⟨_, c₀, hc₀, hi₀, i₀, rfl⟩ (bddAbove_minClassBound_set H)
/-- Positivity `1 ≤ minClassBound H` when `1 ≤ h`. -/
theorem one_le_minClassBound {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    1 ≤ minClassBound H :=
  let ⟨_, hc, _, i, hi⟩ := exists_isIntervalColoring_min_card_eq_minClassBound hh H
  hi ▸ card_pos.mpr (nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc i)
/-- Cardinality bound `minClassBound H * H.intervalChromaticNumber ≤ h` when `1 ≤ h`. -/
theorem minClassBound_mul_intervalChromaticNumber_le_card {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) : minClassBound H * H.intervalChromaticNumber ≤ h := by
  obtain ⟨c, _, hge, -⟩ := exists_isIntervalColoring_min_card_eq_minClassBound hh H
  exact ((by simp [mul_comm] : minClassBound H * H.intervalChromaticNumber =
      ∑ _i : Fin H.intervalChromaticNumber, minClassBound H).trans_le
    (Finset.sum_le_sum fun i _ ↦ hge i)).trans_eq (card_filter_color_sum c)
private lemma hasPerfectOrderedTiling_of_factorial_parts {h r m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    (hge : ∀ i : Fin r, ℓ ≤ #(univ.filter fun u : Fin h ↦ c u = i)) {B' : Fin m → ℕ}
    (hB_sum : ∑ s : Fin m, B' s = h * h.factorial) (hB_le : ∀ s : Fin m, B' s ≤ ℓ * h.factorial)
    (hB_dvd : ∀ s : Fin m, h.factorial ∣ B' s) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite B') := by
  let F := h.factorial; let a : Fin r → ℕ := fun i ↦ #(univ.filter fun u : Fin h ↦ c u = i)
  refine hasPerfectOrderedTiling_trans
    (hasPerfectOrderedTiling_orderedCompleteMultipartite_of_isIntervalColoring hc) ?_
  have ha_sum : ∑ i : Fin r, a i = h := card_filter_color_sum c
  have hsum_eq : ∑ i : Fin r, a i * F = ∑ s, B' s := by rw [← Finset.sum_mul, ha_sum, hB_sum]
  let t : Fin r → ℕ := intervalPrefixSum (fun i ↦ a i * F)
  have ht_step : ∀ {i i' : Fin r}, i < i' → t i + a i * F ≤ t i' :=
    fun hii' ↦ intervalPrefixSum_add_le_prefixSum (fun q ↦ a q * F) hii'
  have hj_mul : ∀ (j : Fin F) (i : Fin r), (j.1 + 1) * a i ≤ a i * F := fun j i ↦
    (Nat.mul_le_mul_right _ (Nat.lt_iff_add_one_le.mp j.isLt)).trans_eq (mul_comm _ _)
  let f₀ : Fin F → Fin (∑ i, a i) → ℕ := fun j u ↦ t (intervalPart a u) +
    j.1 * a (intervalPart a u) + (u.1 - intervalPrefixSum a (intervalPart a u))
  have hf₀_box : ∀ j u, t (intervalPart a u) + j.1 * a (intervalPart a u) ≤ f₀ j u ∧
      f₀ j u < t (intervalPart a u) + (j.1 + 1) * a (intervalPart a u) := fun j u ↦ by
    have hu := (intervalPart_eq_iff a u _).mp rfl; rw [Nat.add_mul, one_mul]; dsimp [f₀]; omega
  let f : Fin F → Fin (∑ i, a i) → Fin (∑ s, B' s) := fun j u ↦ ⟨f₀ j u, (hf₀_box j u).2.trans_le
    ((Nat.add_le_add_left (hj_mul j _) _).trans
      ((intervalPrefixSum_add_le_sum (fun q ↦ a q * F) (intervalPart a u)).trans_eq hsum_eq))⟩
  have hbox_lt : ∀ {j₁ j₂ u v}, intervalPart a u < intervalPart a v → (f j₁ u).1 < (f j₂ v).1 :=
    fun hlt ↦ (hf₀_box _ _).2.trans_le ((Nat.add_le_add_left (hj_mul _ _) _).trans
      ((ht_step hlt).trans ((Nat.le_add_right _ _).trans (hf₀_box _ _).1)))
  have ha_dvd_F : ∀ i : Fin r, a i ∣ F := fun i ↦ Nat.dvd_factorial (lt_of_lt_of_le hℓ (hge i))
    (ha_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  have dvd_gap : ∀ {X Y d : ℕ}, d ∣ X → d ∣ Y → X < Y + d → X ≤ Y := fun hX hY hlt ↦
    by_contra fun hgt ↦ absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub hX hY)) (by omega)
  have hT_diff : ∀ (j : Fin F) {u v : Fin (∑ i, a i)}, intervalPart a u < intervalPart a v →
      intervalPart B' (f j u) ≠ intervalPart B' (f j v) := fun j u v huv hEq ↦ by
    let q := intervalPart B' (f j v); set i₁ := intervalPart a u; set i₂ := intervalPart a v
    have hP_u := ((intervalPart_eq_iff B' (f j u) q).mp hEq).1
    have hQ_v := ((intervalPart_eq_iff B' (f j v) q).mp rfl).2
    have hdvd_t : ∀ i k, a i ∣ t i + k * a i := fun i k ↦ Nat.dvd_add
      (dvd_trans (ha_dvd_F i) (Finset.dvd_sum fun _ _ ↦ dvd_mul_left F _)) (dvd_mul_left _ _)
    have hP_dvd : ∀ i, a i ∣ intervalPrefixSum B' q := fun i ↦
      dvd_trans (ha_dvd_F i) (Finset.dvd_sum fun s _ ↦ hB_dvd s)
    have h1 := dvd_gap (hP_dvd i₁) (hdvd_t i₁ j.1)
      (hP_u.trans_lt ((hf₀_box j u).2.trans_eq (by ring)))
    have hfv := (hf₀_box j v).1.trans_lt hQ_v
    have h2 := dvd_gap (hdvd_t i₂ (j.1 + 1)) (Nat.dvd_add (hP_dvd i₂)
      (dvd_trans (ha_dvd_F i₂) (hB_dvd q)))
      (by dsimp only [i₂]; rw [Nat.add_mul, one_mul]; omega)
    have hgap := ht_step huv; have hB := hB_le q
    have h12 := add_le_add (Nat.mul_le_mul_left (F - j.1) (hge i₁))
      (Nat.mul_le_mul_left (j.1 + 1) (hge i₂))
    zify [j.isLt.le] at h1 h2 hgap hB h12 hℓ; nlinarith
  refine hasPerfectOrderedTiling_of_family f (by rw [ha_sum, hB_sum, mul_comm]) (fun j u v huv ↦
      (eq_or_lt_of_le (monotone_intervalPart a huv.le)).elim (fun hEq ↦ by
        have hu := (intervalPart_eq_iff a u (intervalPart a u)).mp rfl
        have : u.1 < v.1 := huv; rw [Fin.lt_def]; dsimp only [f, f₀]; rw [hEq] at hu ⊢; omega)
        (fun hlt ↦ Fin.lt_def.mpr (hbox_lt hlt))) ?_ fun j {u v} huv hadj ↦
    (orderedCompleteMultipartite_adj B').mpr (hT_diff j (lt_of_le_of_ne
      (monotone_intervalPart a huv.le) ((orderedCompleteMultipartite_adj a).mp hadj)))
  intro ⟨j₁, u⟩ ⟨j₂, v⟩ hEq; have hval : f₀ j₁ u = f₀ j₂ v := congrArg Fin.val hEq
  have hpu : intervalPart a u = intervalPart a v := by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ (hbox_lt h).ne hval) (fun h ↦ (hbox_lt h).ne hval.symm)
  have hu1 := (hf₀_box j₁ u).1; have hu2 := (hf₀_box j₁ u).2
  have hv1 := (hf₀_box j₂ v).1; have hv2 := (hf₀_box j₂ v).2; rw [← hpu] at hv1 hv2
  obtain rfl : j₁ = j₂ := Fin.ext (by
    have := Nat.lt_of_mul_lt_mul_right
      (show j₁.1 * a (intervalPart a u) < (j₂.1 + 1) * a (intervalPart a u) from by omega)
    have := Nat.lt_of_mul_lt_mul_right
      (show j₂.1 * a (intervalPart a u) < (j₁.1 + 1) * a (intervalPart a u) from by omega)
    omega)
  have hu := (intervalPart_eq_iff a u _).mp rfl; have hv := (intervalPart_eq_iff a v _).mp rfl
  exact congrArg (Prod.mk j₁) (Fin.ext (by dsimp only [f₀] at hval; rw [← hpu] at hval hv; omega))
/-- Simple bottlegraph construction achieving `h / ℓ_+(H)`: for every ordered graph `H` on
`Fin h` with `2 ≤ H.intervalChromaticNumber`, there exists a simple bottlegraph of `H` with
critical chromatic number `h / ℓ_+(H)`. -/
theorem exists_isSimpleBottlegraph_minClassBound {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ), 2 ≤ k ∧ H.IsSimpleBottlegraph sizes ∧
      (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber =
        (h : ℝ) / (minClassBound H : ℝ) := by
  have hh1 : 1 ≤ h := by have := hχ.trans (by simpa using intervalChromaticNumber_le_card H); omega
  obtain ⟨c, hc, hge, -⟩ := exists_isIntervalColoring_min_card_eq_minClassBound hh1 H
  set ℓ := minClassBound H; have hℓ1 : 1 ≤ ℓ := one_le_minClassBound hh1 H; set q := h / ℓ
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hℓ1).mpr (le_trans (Nat.mul_le_mul_right ℓ hχ)
    (by rw [mul_comm]; exact minClassBound_mul_intervalChromaticNumber_le_card hh1 H))
  have hF_pos : 0 < h.factorial := Nat.factorial_pos h
  have finish : ∀ (m : ℕ) (hm : 2 ≤ m) (i₀ : Fin m) (sizes : Fin m → ℕ),
      (∀ i, 0 < sizes i) → (∀ i, sizes i ≤ ℓ * h.factorial) → (∀ i, h.factorial ∣ sizes i) →
      (∀ i ≠ i₀, sizes i = ℓ * h.factorial) → ∑ i, sizes i = h * h.factorial →
      ∃ (k : ℕ) (sz : Fin k → ℕ), 2 ≤ k ∧ H.IsSimpleBottlegraph sz ∧
        (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sz i))).criticalChromaticNumber =
          (h : ℝ) / (ℓ : ℝ) := fun m hm i₀ sizes hpos hle hdvd_s hrest hsum ↦ by
    refine ⟨m, sizes, hm, ⟨by omega, hpos, fun σ ↦ hasPerfectOrderedTiling_of_factorial_parts
      hℓ1 hc hge (by simpa [Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)] using hsum)
      (fun i ↦ hle (σ i)) (fun i ↦ hdvd_s (σ i))⟩, ?_⟩
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph hm i₀ sizes
      (Nat.mul_pos hℓ1 hF_pos) (hpos i₀) (hle i₀) hrest,
      show ∑ i : Fin m, (sizes i : ℝ) = (h : ℝ) * (h.factorial : ℝ) from by exact_mod_cast hsum,
      Nat.cast_mul]
    exact mul_div_mul_right (h : ℝ) (ℓ : ℝ) (by exact_mod_cast hF_pos.ne')
  by_cases hmod : h % ℓ = 0
  · exact finish q hq2 ⟨0, by omega⟩ (fun _ ↦ ℓ * h.factorial) (fun _ ↦ Nat.mul_pos hℓ1 hF_pos)
      (fun _ ↦ le_rfl) (fun _ ↦ dvd_mul_left _ _) (fun _ _ ↦ rfl)
      (by simp [← mul_assoc, (by have := Nat.div_add_mod' h ℓ; dsimp [q] at *; omega : q * ℓ = h)])
  · set rem := h % ℓ; have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hmod
    have hrem_lt : rem < ℓ := Nat.mod_lt h hℓ1
    let sizes : Fin (q + 1) → ℕ := fun i ↦ if i.1 < q then ℓ * h.factorial else rem * h.factorial
    refine finish (q + 1) (by omega) (Fin.last q) sizes
      (fun i ↦ by dsimp [sizes]; split_ifs <;> exact Nat.mul_pos (by omega) hF_pos)
      (fun i ↦ by dsimp [sizes]; split_ifs; exacts [le_rfl, Nat.mul_le_mul_right _ hrem_lt.le])
      (fun i ↦ by dsimp [sizes]; split_ifs <;> exact dvd_mul_left _ _)
      (fun i hi ↦ by simp [sizes, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦
        hi (Fin.ext h)])
      (by rw [Fin.sum_univ_castSucc]
          simp only [sizes, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last,
            lt_self_iff_false, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← mul_assoc, ← Nat.add_mul,
            show q * ℓ + rem = h from by rw [mul_comm]; exact Nat.div_add_mod h ℓ])
/-- Upper bound on `χ_cr^*(H)` via `minClassBound`: for every ordered graph `H` on `Fin h`
with `2 ≤ H.intervalChromaticNumber`, `χ_cr^*(H) ≤ h / ℓ_+(H)`. -/
theorem orderedCriticalChromaticNumber_le_card_div_minClassBound {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : 2 ≤ H.intervalChromaticNumber) :
    H.orderedCriticalChromaticNumber ≤ (h : ℝ) / (minClassBound H : ℝ) :=
  let ⟨_, _, _, hs, hcr⟩ := exists_isSimpleBottlegraph_minClassBound hχ
  (orderedCriticalChromaticNumber_le_of_isBottlegraph hχ hs.isBottlegraph).trans_eq hcr

end MinClassBound

/-! ### 4. Complete multipartite graphs with smallest first or last part (Prop 10.3) -/

section CompleteMultipartiteFirstLast

private lemma card_filter_orderedCompleteMultipartite_eq {r : ℕ} {sizes : Fin r → ℕ}
    (hpos : ∀ i : Fin r, 0 < sizes i)
    {c : Fin (∑ j, sizes j) → Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber}
    (hc : (orderedCompleteMultipartite sizes).IsMonotoneIntervalColoring c)
    (i : Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber) :
    #(univ.filter fun u ↦ c u = i) =
      sizes (Fin.cast (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos) i) :=
  ((Finset.sum_eq_sum_iff_of_le fun j _ ↦
      (minClassSizeAt_orderedCompleteMultipartite hpos j).symm ▸
        minClassSizeAt_le_card_filter hc j).mp
    ((Fintype.sum_equiv (finCongr (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos))
      _ sizes fun _ ↦ rfl).trans (card_filter_color_sum c).symm) i (mem_univ i)).symm
/-- Exact value of `χ_cr^*(H)` when the first part is smallest: if `H` is a complete
`r`-partite ordered graph (`2 ≤ r`, positive part sizes) with `sizes 0 ≤ sizes i` for all `i`,
then `χ_cr^*(H) = h / |H_1|` and `r ≤ χ_cr^*(H)`. -/
theorem orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min {r : ℕ}
    (hr : 2 ≤ r) {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i)
    (hmin : ∀ i : Fin r, sizes ⟨0, by omega⟩ ≤ sizes i) :
    (orderedCompleteMultipartite sizes).orderedCriticalChromaticNumber =
        (∑ i : Fin r, sizes i : ℝ) / (sizes ⟨0, by omega⟩ : ℝ) ∧
      (r : ℝ) ≤ (orderedCompleteMultipartite sizes).orderedCriticalChromaticNumber := by
  let H := orderedCompleteMultipartite sizes
  have hχ_eq := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  have hχ : 2 ≤ H.intervalChromaticNumber := hχ_eq.symm ▸ hr
  have hhh : 1 ≤ ∑ i : Fin r, sizes i :=
    (hpos ⟨0, by omega⟩).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  have hlow : lowerClassBound H = sizes ⟨0, by omega⟩ := by
    obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_zero_eq_lowerClassBound H
    rw [← hcard, show (univ.filter fun u ↦ (c u : ℕ) = 0) =
        univ.filter fun u ↦ c u = ⟨0, by omega⟩ from by ext u; simp [Fin.ext_iff],
      card_filter_orderedCompleteMultipartite_eq hpos hc]; rfl
  have hmin_eq : minClassBound H = sizes ⟨0, by omega⟩ := by
    obtain ⟨c, hc, hge, i₀, hi₀⟩ := exists_isIntervalColoring_min_card_eq_minClassBound hhh H
    have h0_le := hge (Fin.cast hχ_eq.symm ⟨0, by omega⟩)
    rw [card_filter_orderedCompleteMultipartite_eq hpos hc] at h0_le
    exact le_antisymm h0_le
      (by rw [← hi₀, card_filter_orderedCompleteMultipartite_eq hpos hc]; exact hmin _)
  have hval : H.orderedCriticalChromaticNumber =
      ((∑ i : Fin r, sizes i : ℕ) : ℝ) / (sizes ⟨0, by omega⟩ : ℝ) := le_antisymm
    ((orderedCriticalChromaticNumber_le_card_div_minClassBound hχ).trans_eq (by rw [hmin_eq]))
    ((by rw [hlow] : ((∑ i : Fin r, sizes i : ℕ) : ℝ) / (sizes ⟨0, by omega⟩ : ℝ) ≤ _).trans
      (orderedCriticalChromaticNumber_ge_card_div_lowerClassBound hχ))
  refine ⟨by simpa [Nat.cast_sum] using hval, ?_⟩
  rw [hval, le_div_iff₀ (by exact_mod_cast hpos ⟨0, by omega⟩)]
  exact_mod_cast (by simp [sum_const, smul_eq_mul] :
    r * sizes ⟨0, by omega⟩ = ∑ _i : Fin r, sizes ⟨0, by omega⟩).trans_le
    (Finset.sum_le_sum fun i _ ↦ hmin i)
/-- Exact value of `χ_cr^*(H)` when the last part is smallest: if `H` is a complete
`r`-partite ordered graph (`2 ≤ r`, positive part sizes) with `sizes (Fin.last _) ≤ sizes i` for
all `i`, then `χ_cr^*(H) = h / |H_r|` and `r ≤ χ_cr^*(H)`. -/
theorem orderedCriticalChromaticNumber_orderedCompleteMultipartite_last_min {r : ℕ}
    (hr : 2 ≤ r) {sizes : Fin r → ℕ} (hpos : ∀ i : Fin r, 0 < sizes i)
    (hmin : ∀ i : Fin r, sizes ⟨r - 1, by omega⟩ ≤ sizes i) :
    (orderedCompleteMultipartite sizes).orderedCriticalChromaticNumber =
        (∑ i : Fin r, sizes i : ℝ) / (sizes ⟨r - 1, by omega⟩ : ℝ) ∧
      (r : ℝ) ≤ (orderedCompleteMultipartite sizes).orderedCriticalChromaticNumber := by
  let sizesRev : Fin r → ℕ := fun i ↦ sizes i.rev
  have h0rev : (⟨0, by omega⟩ : Fin r).rev = ⟨r - 1, by omega⟩ := Fin.ext (by simp)
  obtain ⟨e, he⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso sizes
  have hcr : (orderedCompleteMultipartite sizes).orderedCriticalChromaticNumber =
      (orderedCompleteMultipartite sizesRev).orderedCriticalChromaticNumber :=
    (orderedCriticalChromaticNumber_reverseOrderedGraph _).symm.trans
      (orderedCriticalChromaticNumber_of_orderIso e he)
  obtain ⟨hval, hrle⟩ := orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min hr
    (fun i ↦ hpos i.rev) fun i ↦ by simpa [sizesRev, h0rev] using hmin i.rev
  rw [← hcr, congrArg sizes h0rev] at hval; rw [← hcr] at hrle
  exact ⟨hval.trans (congrArg (· / _)
    (by exact_mod_cast Fintype.sum_equiv Fin.revPerm sizesRev sizes fun _ ↦ rfl)), hrle⟩

end CompleteMultipartiteFirstLast

/-! ### 5. Ordered critical chromatic number for `χ_<(H) = 2` (Proposition 10.4) -/

section BipartiteCase

/-- `α^+(H)`: largest `t ≤ h` such that `{u : Fin h | u.1 < t}` is an independent set of `H`. -/
noncomputable def alphaPlus {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < t}}
/-- Definitional expansion of `alphaPlus`. -/
theorem alphaPlus_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaPlus H = sSup {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < t}} := rfl
/-- `α^-(H)`: largest `t ≤ h` such that `{u : Fin h | h - t ≤ u.1}` is an independent set. -/
noncomputable def alphaMinus {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | h - t ≤ u.1}}
/-- Definitional expansion of `alphaMinus`. -/
theorem alphaMinus_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaMinus H = sSup {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | h - t ≤ u.1}} := rfl
/-- `α(H) := min {α^+(H), α^-(H)}`. -/
noncomputable def alphaMin {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ := min (alphaPlus H) (alphaMinus H)
/-- Definitional expansion of `alphaMin`. -/
theorem alphaMin_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaMin H = min (alphaPlus H) (alphaMinus H) := rfl
private lemma alphaPlus_mem {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaPlus H ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < alphaPlus H} :=
  Nat.sSup_mem (s := {t : ℕ | t ≤ h ∧ H.IsIndepSet {u : Fin h | u.1 < t}})
    ⟨0, Nat.zero_le h, fun _ hu _ _ ↦ absurd hu (by simp)⟩ ⟨h, fun _ ht ↦ ht.1⟩
private lemma isIndepSet_prefix_iff_le_alphaPlus {h : ℕ} {H : SimpleGraph (Fin h)} {t : ℕ}
    (ht : t ≤ h) : H.IsIndepSet {u : Fin h | u.1 < t} ↔ t ≤ alphaPlus H :=
  ⟨fun hind ↦ le_csSup ⟨h, fun _ ht' ↦ ht'.1⟩ ⟨ht, hind⟩,
    fun hle ↦ (alphaPlus_mem H).2.mono fun _ hu ↦ lt_of_lt_of_le hu hle⟩
private lemma reverseOrderedGraph_isIndepSet_lt_iff {h t : ℕ} (H : SimpleGraph (Fin h)) :
    (reverseOrderedGraph H).IsIndepSet {u : Fin h | u.1 < t} ↔
      H.IsIndepSet {u : Fin h | h - t ≤ u.1} := by
  refine ⟨fun hind u hu v hv _ hadj ↦ hind ?_ ?_ (Fin.rev_inj.ne.mpr hadj.ne) (by simpa),
    fun hind u hu v hv _ hadj ↦ hind ?_ ?_ (Fin.rev_inj.ne.mpr hadj.ne) hadj⟩ <;>
    simp only [Set.mem_ofPred_eq, Fin.val_rev] at * <;> omega
private lemma alphaMinus_eq_alphaPlus_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h)) :
    alphaMinus H = alphaPlus (reverseOrderedGraph H) := by
  rw [alphaMinus_def, alphaPlus_def]; congr 1; ext t
  exact and_congr_right fun _ ↦ (reverseOrderedGraph_isIndepSet_lt_iff H).symm
private lemma isIndepSet_suffix_iff_le_alphaMinus {h : ℕ} {H : SimpleGraph (Fin h)} {t : ℕ}
    (ht : t ≤ h) : H.IsIndepSet {u : Fin h | h - t ≤ u.1} ↔ t ≤ alphaMinus H := by
  rw [alphaMinus_eq_alphaPlus_reverseOrderedGraph, ← isIndepSet_prefix_iff_le_alphaPlus ht,
    reverseOrderedGraph_isIndepSet_lt_iff]
private lemma isIntervalColoring_two_iff {h : ℕ} {H : SimpleGraph (Fin h)} (t : ℕ) :
    H.IsMonotoneIntervalColoring (fun u : Fin h ↦ if u.1 < t then (0 : Fin 2) else 1) ↔
      H.IsIndepSet {u : Fin h | u.1 < t} ∧ H.IsIndepSet {u : Fin h | t ≤ u.1} := by
  rw [isMonotoneIntervalColoring_iff]
  refine ⟨fun ⟨_, hc⟩ ↦ ⟨fun u hu v hv _ hadj ↦ hc hadj (by simp_all), fun u hu v hv _ hadj ↦
      hc hadj (by simp [not_lt.mpr (show t ≤ u.1 from hu), not_lt.mpr (show t ≤ v.1 from hv)])⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun u v huv ↦ by
      have : u.1 ≤ v.1 := huv; by_cases hu : u.1 < t <;> by_cases hv : v.1 < t <;>
        simp [hu, hv]; omega, fun u v hadj hEq ↦ by
      by_cases hu : u.1 < t <;> by_cases hv : v.1 < t <;> simp [hu, hv] at hEq
      exacts [h0 hu hv hadj.ne hadj, h1 (not_lt.mp hu) (not_lt.mp hv) hadj.ne hadj]⟩⟩
private lemma card_prefix_zero_of_isIntervalColoring_two {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin 2} (hc : H.IsMonotoneIntervalColoring c) :
    ∀ u : Fin h, (c u : ℕ) = 0 ↔ u.1 < #(univ.filter fun w : Fin h ↦ (c w : ℕ) = 0) := by
  have hdown : ∀ {a b : Fin h}, a ≤ b → (c b : ℕ) = 0 → (c a : ℕ) = 0 :=
    fun hab hb ↦ Nat.eq_zero_of_le_zero (hb ▸ (isMonotoneIntervalColoring_iff.mp hc).1 hab)
  refine fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ by_contra fun hne ↦ ?_⟩
  · have := (card_filter_val_lt u.isLt).symm.trans_le (card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨mem_univ _, hdown (Nat.lt_succ_iff.mp (mem_filter.mp hw).2) hu⟩); omega
  · have := (card_le_card (s := univ.filter fun w : Fin h ↦ (c w : ℕ) = 0)
      (t := univ.filter (· < u)) fun _ hw ↦ mem_filter.mpr ⟨mem_univ _, not_le.mp fun hge ↦
        hne (hdown hge (mem_filter.mp hw).2)⟩).trans_eq (card_filter_val_lt u.isLt.le); omega
private lemma isIndepSet_ge_alphaPlus_of_two {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : H.intervalChromaticNumber = 2) :
    H.IsIndepSet {u : Fin h | alphaPlus H ≤ u.1} ∧ lowerClassBound H = alphaPlus H := by
  have hc0_le : ∀ {c : Fin h → Fin 2}, H.IsMonotoneIntervalColoring c →
      #(univ.filter fun u : Fin h ↦ (c u : ℕ) = 0) ≤ alphaPlus H := fun hc ↦
    (isIndepSet_prefix_iff_le_alphaPlus ((card_le_univ _).trans_eq (Fintype.card_fin h))).mp
      fun u hu v hv _ hadj ↦ (isMonotoneIntervalColoring_iff.mp hc).2 hadj (Fin.ext
        (((card_prefix_zero_of_isIntervalColoring_two hc u).mpr hu).trans
          ((card_prefix_zero_of_isIntervalColoring_two hc v).mpr hv).symm))
  obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  have hc₀' := isIntervalColoring_cast hχ hc₀
  have hα_tail : H.IsIndepSet {u : Fin h | alphaPlus H ≤ u.1} := fun u hu v hv _ hadj ↦
    (isMonotoneIntervalColoring_iff.mp hc₀').2 hadj (Fin.ext <| by
      have := mt (card_prefix_zero_of_isIntervalColoring_two hc₀' u).mp
        (not_lt.mpr ((hc0_le hc₀').trans hu))
      have := mt (card_prefix_zero_of_isIntervalColoring_two hc₀' v).mp
        (not_lt.mpr ((hc0_le hc₀').trans hv))
      have := (Fin.cast hχ (c₀ u)).isLt; have := (Fin.cast hχ (c₀ v)).isLt; omega)
  refine ⟨hα_tail, le_antisymm ?_ ?_⟩
  · obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_zero_eq_lowerClassBound H
    simpa only [Fin.val_cast, hcard] using hc0_le (isIntervalColoring_cast hχ hc)
  · have hle' := card_filter_zero_le_lowerClassBound (isIntervalColoring_cast hχ.symm
      ((isIntervalColoring_two_iff _).mpr ⟨(alphaPlus_mem H).2, hα_tail⟩))
    rwa [show univ.filter (fun u : Fin h ↦
        (Fin.cast hχ.symm (if u.1 < alphaPlus H then (0 : Fin 2) else 1) : ℕ) = 0) =
        univ.filter (fun u : Fin h ↦ u.1 < alphaPlus H) from by
      ext u; simp only [mem_filter, mem_univ, true_and, Fin.val_cast]; split_ifs <;> simp_all,
      card_filter_val_lt (alphaPlus_mem H).1] at hle'
/-- Exact formula for interval `2`-colorable graphs: for every ordered graph `H` on `Fin h`
with `H.intervalChromaticNumber = 2`, `χ_cr^*(H) = h / alphaMin H`. -/
theorem orderedCriticalChromaticNumber_eq_of_intervalChromaticNumber_eq_two {h : ℕ}
    {H : SimpleGraph (Fin h)} (hχ : H.intervalChromaticNumber = 2) :
    H.orderedCriticalChromaticNumber = (h : ℝ) / (alphaMin H : ℝ) := by
  have hχ2 : 2 ≤ H.intervalChromaticNumber := by omega
  have hh1 : 1 ≤ h := by have := hχ2.trans (by simpa using intervalChromaticNumber_le_card H); omega
  have hlow : lowerClassBound H = alphaPlus H := (isIndepSet_ge_alphaPlus_of_two hχ).2
  have hupp : upperClassBound H = alphaMinus H := by
    rw [upperClassBound_eq_lowerClassBound_reverseOrderedGraph,
      (isIndepSet_ge_alphaPlus_of_two (by rw [intervalChromaticNumber_reverseOrderedGraph, hχ])).2,
      alphaMinus_eq_alphaPlus_reverseOrderedGraph]
  have hα_pos : 1 ≤ alphaMin H :=
    (le_min (one_le_lowerClassBound hh1 H) (one_le_upperClassBound hh1 H)).trans_eq
      (by rw [hlow, hupp, alphaMin_def])
  have hα_lt : alphaMin H < h := by_contra fun hge ↦ by
    have hle : h ≤ alphaPlus H := (Nat.le_of_not_lt hge).trans (min_le_left _ _)
    obtain ⟨u, v, hadj⟩ := two_le_intervalChromaticNumber_iff.mp hχ2
    exact (alphaPlus_mem H).2 (u.isLt.trans_le hle) (v.isLt.trans_le hle) hadj.ne hadj
  refine le_antisymm ?_ ((min_cases (alphaPlus H) (alphaMinus H)).elim
    (fun ⟨hEq, _⟩ ↦ by rw [alphaMin_def, hEq, ← hlow]; exact
      orderedCriticalChromaticNumber_ge_card_div_lowerClassBound hχ2)
    (fun ⟨hEq, _⟩ ↦ by rw [alphaMin_def, hEq, ← hupp]; exact
      orderedCriticalChromaticNumber_ge_card_div_upperClassBound hχ2))
  have hcards_two : ∀ t ≤ h, ∀ i : Fin 2,
      #(univ.filter fun u : Fin h ↦ (if u.1 < t then (0 : Fin 2) else 1) = i) =
        if (i : ℕ) = 0 then t else h - t := fun t ht i ↦ by
    fin_cases i <;> dsimp
    · rw [show (univ.filter fun u : Fin h ↦ (if u.1 < t then (0 : Fin 2) else 1) = 0) =
          univ.filter (fun u : Fin h ↦ u.1 < t) from by ext u; simp, card_filter_val_lt ht]
    · rw [show (univ.filter fun u : Fin h ↦ (if u.1 < t then (0 : Fin 2) else 1) = 1) =
          (univ.filter (fun u : Fin h ↦ u.1 < t))ᶜ from by ext u; simp,
        card_compl, Fintype.card_fin, card_filter_val_lt ht]
  by_cases hhalf : alphaMin H ≤ h / 2
  · have hfrom : ∀ t ≤ h, H.IsIndepSet {u : Fin h | u.1 < t} → H.IsIndepSet {u : Fin h | t ≤ u.1} →
        alphaMin H ≤ t → alphaMin H ≤ h - t → alphaMin H ≤ minClassBound H := fun t ht h0 h1 _ _ ↦
      le_minClassBound_of_isIntervalColoring hh1 (isIntervalColoring_cast hχ.symm
        ((isIntervalColoring_two_iff t).mpr ⟨h0, h1⟩)) fun i ↦ by
        rw [show (univ.filter fun u : Fin h ↦ Fin.cast hχ.symm (if u.1 < t then (0 : Fin 2) else
            1) = i) = univ.filter fun u ↦ (if u.1 < t then (0 : Fin 2) else 1) = Fin.cast hχ i
          from by ext u; simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_cast],
          hcards_two t ht (Fin.cast hχ i)]; split_ifs <;> assumption
    have hα_le_min : alphaMin H ≤ minClassBound H := by
      rcases min_cases (alphaPlus H) (alphaMinus H) with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · exact hfrom (alphaPlus H) (alphaPlus_mem H).1 (alphaPlus_mem H).2
          (isIndepSet_ge_alphaPlus_of_two hχ).1 (by rw [alphaMin_def, hEq])
          (by rw [alphaMin_def, hEq] at hhalf ⊢; omega)
      · have hαm_le : alphaMinus H ≤ h :=
          (alphaMinus_eq_alphaPlus_reverseOrderedGraph H) ▸ (alphaPlus_mem _).1
        have hr := (isIndepSet_ge_alphaPlus_of_two
          (by rwa [intervalChromaticNumber_reverseOrderedGraph])).1
        rw [← alphaMinus_eq_alphaPlus_reverseOrderedGraph] at hr
        exact hfrom (h - alphaMinus H) (Nat.sub_le h _) (fun u hu v hv _ hadj ↦ hr
            (by have : u.1 < h - alphaMinus H := hu; simp; omega)
            (by have : v.1 < h - alphaMinus H := hv; simp; omega)
            (Fin.rev_inj.ne.mpr hadj.ne) (by simpa using hadj))
          ((isIndepSet_suffix_iff_le_alphaMinus hαm_le).mpr le_rfl)
          (by rw [alphaMin_def, hEq] at hhalf ⊢; omega) (by rw [alphaMin_def, hEq]; omega)
    exact (orderedCriticalChromaticNumber_le_card_div_minClassBound hχ2).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg h) (by exact_mod_cast hα_pos)
        (by exact_mod_cast hα_le_min))
  · have hdiff_lt : h - alphaMin H < alphaMin H := by omega
    let sizes : Fin 2 → ℕ := ![alphaMin H, h - alphaMin H]
    have hbot : H.IsSimpleBottlegraph sizes := ⟨by decide,
      fun i ↦ by fin_cases i <;> [exact hα_pos; exact Nat.sub_pos_of_lt hα_lt], fun σ ↦ by
        let t := if σ 0 = 0 then alphaMin H else h - alphaMin H
        have h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
          have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
          generalize σ 0 = a at hne ⊢; generalize σ 1 = b at hne ⊢; fin_cases a <;> fin_cases b <;>
            simp_all
        have ht_le : t ≤ h := by dsimp [t]; split_ifs <;> omega
        refine hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ by
          rw [hcards_two t ht_le i]
          rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i <;> simp [t, h0, h1, sizes]; omega)
          (hasPerfectOrderedTiling_orderedCompleteMultipartite_of_isIntervalColoring
            ((isIntervalColoring_two_iff t).mpr ⟨(isIndepSet_prefix_iff_le_alphaPlus ht_le).mpr (by
                dsimp [t]; split_ifs
                exacts [min_le_left _ _, hdiff_lt.le.trans (min_le_left _ _)]),
              (show {u : Fin h | t ≤ u.1} = {u : Fin h | h - (h - t) ≤ u.1} from by
                ext u; simp only [Set.mem_ofPred_eq]; omega) ▸
                (isIndepSet_suffix_iff_le_alphaMinus (Nat.sub_le h t)).mpr (by
                  dsimp [t]; split_ifs
                  · exact hdiff_lt.le.trans (min_le_right _ _)
                  · rw [Nat.sub_sub_self hα_lt.le]; exact min_le_right _ _)⟩))⟩
    exact (orderedCriticalChromaticNumber_le_of_isBottlegraph hχ2 hbot.isBottlegraph).trans_eq <| by
      rw [criticalChromaticNumber_completeMultipartite_bottlegraph le_rfl 1 sizes hα_pos
        (Nat.sub_pos_of_lt hα_lt) hdiff_lt.le (fun i hi ↦ by fin_cases i <;> simp_all [sizes]),
        show (∑ i : Fin 2, (sizes i : ℝ)) = (h : ℝ) from by
          exact_mod_cast (by simp [Fin.sum_univ_two, sizes]; omega : ∑ i : Fin 2, sizes i = h)]

end BipartiteCase

/-! ### 6. Complete 3-partite ordered graphs (Proposition 10.5) -/

section ThreePartiteCase

/-- Closed-form critical chromatic formula for a complete `3`-partite ordered graph with part
sizes `h₁, h₂, h₃`. -/
noncomputable def threePartiteCritFormula (h₁ h₂ h₃ : ℕ) : ℝ :=
  (2 - (min h₁ (min h₂ h₃) : ℝ) / (min h₁ h₃ : ℝ)) * ((h₁ + h₂ + h₃ : ℝ) / (min h₁ h₃ : ℝ))
/-- Definitional expansion of `threePartiteCritFormula`. -/
theorem threePartiteCritFormula_def (h₁ h₂ h₃ : ℕ) :
    threePartiteCritFormula h₁ h₂ h₃ =
      (2 - (min h₁ (min h₂ h₃) : ℝ) / (min h₁ h₃ : ℝ)) *
        ((h₁ + h₂ + h₃ : ℝ) / (min h₁ h₃ : ℝ)) := rfl
private lemma threePartiteCritFormula_of_lt_le {h₁ h₂ h₃ : ℕ} (h21 : h₂ < h₁) (h13 : h₁ ≤ h₃) :
    threePartiteCritFormula h₁ h₂ h₃ =
      (((2 * h₁ - h₂) * (h₁ + h₂ + h₃) : ℕ) : ℝ) / ((h₁ ^ 2 : ℕ) : ℝ) := by
  have : (h₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [threePartiteCritFormula_def, min_eq_left (Nat.cast_le.mpr h13),
    min_eq_left (Nat.cast_le.mpr (h21.le.trans h13)), min_eq_right (Nat.cast_le.mpr h21.le),
    Nat.cast_mul, Nat.cast_sub (by omega : h₂ ≤ 2 * h₁), Nat.cast_pow]; push_cast; field_simp
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_drop_zero {h k : ℕ}
    {H : SimpleGraph (Fin h)} {s : Fin (k + 1) → ℕ} (j₀ : Fin (k + 1)) (hz : s j₀ = 0)
    (htil : H.HasPerfectOrderedTiling
      (orderedCompleteMultipartite (fun i : Fin k ↦ s (j₀.succAbove i)))) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s) := by
  let s' : Fin k → ℕ := fun i ↦ s (j₀.succAbove i)
  have hsum : ∑ i, s' i = ∑ i, s i := by rw [Fin.sum_univ_succAbove s j₀, hz, zero_add]
  have hpre : ∀ q, intervalPrefixSum s (j₀.succAbove q) = intervalPrefixSum s' q := fun q ↦ by
    have h1 := Fin.sum_univ_succAbove (fun i ↦ if i < j₀.succAbove q then s i else 0) j₀
    simp only [intervalPrefixSum_def, sum_filter, hz, ite_self, zero_add] at h1 ⊢
    exact h1.trans (Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.succAbove_lt_succAbove_iff, s'])
  refine hasPerfectOrderedTiling_of_monotone_adj (Fin.castOrderIso hsum) (fun u v hadj ↦ ?_) htil
  have hp : ∀ w : Fin (∑ i, s' i), intervalPart s (Fin.castOrderIso hsum w) =
      j₀.succAbove (intervalPart s' w) := fun w ↦ (intervalPart_eq_iff s _ _).mpr <| by
    have := (intervalPart_eq_iff s' w _).mp rfl; rw [← hpre] at this; exact this
  simp only [orderedCompleteMultipartite_adj, hp] at hadj ⊢
  exact fun hEq ↦ hadj (Fin.succAbove_right_injective hEq)
private lemma intervalPart_fin3 (a b c : ℕ) (w : Fin (∑ i : Fin 3, ![a, b, c] i)) :
    (intervalPart ![a, b, c] w = 0 ↔ w.1 < a) ∧ (intervalPart ![a, b, c] w = 1 ↔ a ≤ w.1 ∧
      w.1 < a + b) ∧ (intervalPart ![a, b, c] w = 2 ↔ a + b ≤ w.1) := by
  have hw := (intervalPart_eq_iff ![a, b, c] w _).mp rfl
  generalize intervalPart ![a, b, c] w = p at hw ⊢
  fin_cases p <;> simp [intervalPrefixSum_def, sum_filter, Fin.sum_univ_three] at hw <;>
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h' <;>
    first | rfl | exact absurd h' (by decide) | omega
private lemma intervalPart_fin4 (a b c d : ℕ) (w : Fin (∑ i : Fin 4, ![a, b, c, d] i)) :
    (intervalPart ![a, b, c, d] w = 0 ↔ w.1 < a) ∧ (intervalPart ![a, b, c, d] w = 1 ↔ a ≤ w.1 ∧
      w.1 < a + b) ∧ (intervalPart ![a, b, c, d] w = 2 ↔ a + b ≤ w.1 ∧ w.1 < a + b + c) ∧
    (intervalPart ![a, b, c, d] w = 3 ↔ a + b + c ≤ w.1) := by
  have hw := (intervalPart_eq_iff ![a, b, c, d] w _).mp rfl
  generalize intervalPart ![a, b, c, d] w = p at hw ⊢
  fin_cases p <;> simp [intervalPrefixSum_def, sum_filter, Fin.sum_univ_four] at hw <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h' <;>
    first | rfl | exact absurd h' (by decide) | omega
private lemma hasPerfectOrderedTiling_orderedCompleteMultipartite_refine_last {h a b c d : ℕ}
    {H : SimpleGraph (Fin h)}
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite ![a, b, c + d])) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite ![a, b, c, d]) := by
  let e := Fin.castOrderIso (by simp [Fin.sum_univ_three, Fin.sum_univ_four]; ring :
    ∑ i : Fin 3, ![a, b, c + d] i = ∑ i : Fin 4, ![a, b, c, d] i)
  have hpart : ∀ u, (![0, 1, 2, 2] : Fin 4 → Fin 3) (intervalPart ![a, b, c, d] (e u)) =
      intervalPart ![a, b, c + d] u := fun u ↦ by
    have h3 := intervalPart_fin3 a b (c + d) u; have h4 := intervalPart_fin4 a b c d (e u)
    generalize intervalPart ![a, b, c, d] (e u) = p at h4 ⊢; fin_cases p
    exacts [(h3.1.mpr (h4.1.mp rfl)).symm, (h3.2.1.mpr (h4.2.1.mp rfl)).symm,
      (h3.2.2.mpr (h4.2.2.1.mp rfl).1).symm,
      (h3.2.2.mpr (Nat.le_trans (Nat.le_add_right _ c) (h4.2.2.2.mp rfl))).symm]
  exact hasPerfectOrderedTiling_of_monotone_adj e (fun u v hadj ↦ by
    simp only [orderedCompleteMultipartite_adj] at hadj ⊢
    exact fun hEq ↦ hadj (by rw [← hpart u, ← hpart v, hEq])) htil
private lemma hasPerfectOrderedTiling_extend_third_part {p q r' ℓ m cutoff c : ℕ}
    (hr' : 0 < r') {B : Fin m → ℕ} (kcut : Fin m) (hcut : cutoff ≤ ∑ i, B i)
    (hU_card : cutoff = c * (p + q + r')) (hrem : ∑ i, B i - cutoff = c * ℓ)
    (hU_le : ∀ v : Fin (∑ i, B i), v.1 < cutoff → intervalPart B v ≤ kcut)
    (hUc_ge : ∀ v : Fin (∑ i, B i), cutoff ≤ v.1 → kcut ≤ intervalPart B v)
    (htil : (orderedCompleteMultipartite ![p, q, r']).HasPerfectOrderedTilingOn
      (orderedCompleteMultipartite B) (univ.filter fun v ↦ v.1 < cutoff)) :
    (orderedCompleteMultipartite ![p, q, r' + ℓ]).HasPerfectOrderedTiling
      (orderedCompleteMultipartite B) := by
  have hs₁ : ∑ i : Fin 3, ![p, q, r'] i = p + q + r' := by simp [Fin.sum_univ_three, add_assoc]
  have hs₂ : ∑ i : Fin 3, ![p, q, r' + ℓ] i = p + q + (r' + ℓ) := by
    simp [Fin.sum_univ_three, add_assoc]
  rcases htil with ⟨ℳ, hℳ, hℳu⟩
  have hℳc : #ℳ = c := Nat.eq_of_mul_eq_mul_right (Nat.add_pos_right (p + q) hr') <| by
    have h1 := hℳ.card_biUnion
    rw [hℳu, card_filter_val_lt hcut, Fintype.card_fin, hs₁, hU_card] at h1; exact h1.symm
  have hVc : #(univ.filter fun v : Fin (∑ i, B i) ↦ cutoff ≤ v.1) = #ℳ * ℓ := by
    have hsp := card_filter_add_card_filter_not (s := univ) (fun v : Fin (∑ i, B i) ↦ v.1 < cutoff)
    simp only [not_lt, card_univ, Fintype.card_fin, card_filter_val_lt hcut] at hsp
    rw [hℳc, ← hrem]; omega
  let eℳ := ℳ.equivFin
  let eV := (univ.filter fun v : Fin (∑ i, B i) ↦ cutoff ≤ v.1).orderIsoOfFin hVc
  choose f hf using fun j : Fin #ℳ ↦ hℳ.2 (eℳ.symm j).1 (eℳ.symm j).2
  have hf_lt : ∀ j w, (f j w).1 < cutoff := fun j w ↦ by
    have hmem : f j w ∈ univ.filter fun v : Fin (∑ i, B i) ↦ v.1 < cutoff :=
      hℳu ▸ mem_biUnion.mpr ⟨_, (eℳ.symm j).2, mem_coe.mp (hf j ▸ Set.mem_range_self w)⟩
    exact (mem_filter.mp hmem).2
  have htl : ∀ (j : Fin #ℳ) (u : Fin (∑ i : Fin 3, ![p, q, r' + ℓ] i)), ¬ u.1 < p + q + r' →
      j.1 * ℓ + (u.1 - (p + q + r')) < #ℳ * ℓ := fun j u _ ↦ by
    have := lt_of_lt_of_eq u.isLt hs₂; nlinarith [j.isLt, show u.1 - (p + q + r') < ℓ from by omega]
  let g : Fin #ℳ → Fin (∑ i : Fin 3, ![p, q, r' + ℓ] i) → Fin (∑ i, B i) := fun j u ↦
    if hu : u.1 < p + q + r' then f j ⟨u.1, hs₁.symm ▸ hu⟩
    else (eV ⟨j.1 * ℓ + (u.1 - (p + q + r')), htl j u hu⟩).1
  have hsep : ∀ j₁ w₁ k, f j₁ w₁ ≠ (eV k).1 := fun j₁ w₁ k hEq ↦ by
    have := hf_lt j₁ w₁; have := (mem_filter.mp (eV k).2).2; rw [hEq] at *; omega
  refine hasPerfectOrderedTiling_of_family g (by rw [hs₂, hℳc, ← add_assoc (p + q) r' ℓ,
    Nat.mul_add, ← hU_card, ← hrem, Nat.add_sub_cancel' hcut]) (fun j u v huv ↦ by
      have huv' : u.1 < v.1 := huv; by_cases hu : u.1 < p + q + r' <;>
        by_cases hv : v.1 < p + q + r' <;> simp only [g, hu, hv, ↓reduceDIte]
      exacts [(f j).strictMono huv',
        Fin.lt_def.mpr ((hf_lt j _).trans_le (mem_filter.mp (eV _).2).2), by omega,
        eV.strictMono (Fin.lt_def.mpr (by change j.1 * ℓ + _ < j.1 * ℓ + _; omega))]) ?_ ?_
  · rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ hEq
    by_cases h1 : u₁.1 < p + q + r' <;> by_cases h2 : u₂.1 < p + q + r' <;>
      simp only [g, h1, h2, ↓reduceDIte] at hEq
    · obtain rfl : j₁ = j₂ := by_contra fun hne ↦ Finset.disjoint_left.mp (hℳ.1 (eℳ.symm j₁).2
          (eℳ.symm j₂).2 fun h ↦ hne (eℳ.symm.injective (Subtype.ext h)))
        (mem_coe.mp (hf j₁ ▸ Set.mem_range_self _))
        (hEq ▸ mem_coe.mp (hf j₂ ▸ Set.mem_range_self _))
      exact congrArg (Prod.mk j₁) (Fin.ext (congrArg
        (Fin.val : Fin (∑ i : Fin 3, ![p, q, r'] i) → ℕ) ((f j₁).injective hEq)))
    · exact absurd hEq (hsep j₁ _ _)
    · exact absurd hEq.symm (hsep j₂ _ _)
    · have hidx : j₁.1 * ℓ + (u₁.1 - (p + q + r')) = j₂.1 * ℓ + (u₂.1 - (p + q + r')) :=
        congrArg Fin.val (eV.injective (Subtype.ext hEq))
      have hu1 := lt_of_lt_of_eq u₁.isLt hs₂; have hu2 := lt_of_lt_of_eq u₂.isLt hs₂
      obtain rfl : j₁ = j₂ := Fin.ext (by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
        (fun _ ↦ by nlinarith [show u₁.1 - (p + q + r') < ℓ from by omega])
        fun _ ↦ by nlinarith [show u₂.1 - (p + q + r') < ℓ from by omega])
      exact congrArg (Prod.mk j₁) (Fin.ext (by omega))
  · intro j u v huv hadj; rw [orderedCompleteMultipartite_adj] at hadj ⊢
    by_cases hv : v.1 < p + q + r'
    · have hu : u.1 < p + q + r' := lt_trans huv hv; simp only [g, hu, hv, ↓reduceDIte]
      have hpe : ∀ (w : Fin (∑ i : Fin 3, ![p, q, r' + ℓ] i)) (hw : w.1 < p + q + r'),
          intervalPart ![p, q, r'] ⟨w.1, hs₁.symm ▸ hw⟩ = intervalPart ![p, q, r' + ℓ] w := by
        intro w hw; have h1 := intervalPart_fin3 p q r' ⟨w.1, hs₁.symm ▸ hw⟩
        have h2 := intervalPart_fin3 p q (r' + ℓ) w
        generalize hp : intervalPart ![p, q, r'] ⟨w.1, hs₁.symm ▸ hw⟩ = p₀; rw [hp] at h1
        fin_cases p₀ <;> simp_all
      exact (orderedCompleteMultipartite_adj B).mp ((f j).map_adj
        (by rw [orderedCompleteMultipartite_adj, hpe u hu, hpe v hv]; exact hadj))
    · have hv2 := (intervalPart_fin3 p q (r' + ℓ) v).2.2.mpr (by omega : p + q ≤ v.1)
      have hu : u.1 < p + q := not_le.mp fun hge ↦
        hadj (((intervalPart_fin3 p q (r' + ℓ) u).2.2.mpr hge).trans hv2.symm)
      simp only [g, (by omega : u.1 < p + q + r'), hv, ↓reduceDIte]
      let u' : Fin (∑ i : Fin 3, ![p, q, r'] i) := ⟨u.1, hs₁.symm ▸ by omega⟩
      let w₀ : Fin (∑ i : Fin 3, ![p, q, r'] i) := ⟨p + q, hs₁.symm ▸ by omega⟩
      have h1 : (orderedCompleteMultipartite ![p, q, r']).Adj u' w₀ :=
        (orderedCompleteMultipartite_adj _).mpr fun hEq ↦ by
          have := (intervalPart_fin3 p q r' u').2.2.mp
            (hEq.trans ((intervalPart_fin3 p q r' w₀).2.2.mpr le_rfl)); simp [u'] at this; omega
      exact ne_of_lt (((lt_of_le_of_ne (monotone_intervalPart B ((f j).monotone (by
          simp [u', w₀]; omega))) ((orderedCompleteMultipartite_adj B).mp
            ((f j).map_adj h1))).trans_le (hU_le _ (hf_lt j w₀))).trans_le
        (hUc_ge _ (mem_filter.mp (eV _).2).2))
private lemma threePartite_lower_bound {h₁ h₂ h₃ : ℕ} (hh2 : 0 < h₂) (h21 : h₂ < h₁)
    (h13 : h₁ ≤ h₃) : threePartiteCritFormula h₁ h₂ h₃ ≤
      (orderedCompleteMultipartite ![h₁, h₂, h₃]).orderedCriticalChromaticNumber := by
  have hh1 : 0 < h₁ := lt_trans hh2 h21; let H := orderedCompleteMultipartite ![h₁, h₂, h₃]
  have hχ : H.intervalChromaticNumber = 3 :=
    intervalChromaticNumber_orderedCompleteMultipartite_of_pos
      fun i ↦ by fin_cases i <;> simp <;> omega
  have hsumH : ∑ i : Fin 3, ![h₁, h₂, h₃] i = h₁ + h₂ + h₃ := by
    simp [Fin.sum_univ_three, add_assoc]
  have hh_pos : 1 ≤ ∑ i : Fin 3, ![h₁, h₂, h₃] i := by omega
  refine le_csInf ⟨_, _, fun _ ↦ 1, (isSimpleBottlegraph_const_one hh_pos H).isBottlegraph, rfl⟩ ?_
  rintro c ⟨k, sizes, hb, rfl⟩
  have hk3 : 3 ≤ k := by have := hχ ▸ hb.intervalChromaticNumber_le; omega
  obtain ⟨sizes', m, i₀, hb', hcr', hm_pos, hi₀_le, hrest⟩ := exists_bottlegraph_canonical_shape hb
  let σ : Equiv.Perm (Fin k) := if (i₀ : ℕ) < 2 then Equiv.swap i₀ ⟨2, by omega⟩ else Equiv.refl _
  have hσ_ne : ∀ j : Fin k, j.1 < 2 → σ j ≠ i₀ := fun j hj hEq ↦ by
    dsimp [σ] at hEq; split_ifs at hEq with hi
    · have := congrArg Fin.val ((Equiv.swap i₀ ⟨2, by omega⟩).injective
        (hEq.trans (Equiv.swap_apply_right i₀ ⟨2, by omega⟩).symm)); simp_all
    · have := congrArg Fin.val hEq; simp_all; omega
  obtain ⟨t, ht, ℳ, hℳ, hℳu⟩ := (isBottlegraph_iff.mp hb').2.2 σ
  let s : Fin k → ℕ := fun i ↦ t * sizes' (σ i)
  let B₀ := intervalBlock s ⟨0, by omega⟩; let B₁ := intervalBlock s ⟨1, by omega⟩
  have hB₀ : #B₀ = t * m := by simp [B₀, s, hrest _ (hσ_ne ⟨0, by omega⟩ (by simp))]
  have hB₁ : #B₁ = t * m := by simp [B₁, s, hrest _ (hσ_ne ⟨1, by omega⟩ (by simp))]
  have hB_disj : Disjoint B₀ B₁ := Finset.disjoint_left.mpr fun _ hv₀ hv₁ ↦ by
    have := congrArg Fin.val (((mem_intervalBlock s _ _).mp hv₀).symm.trans
      ((mem_intervalBlock s _ _).mp hv₁)); simp at this
  have hB01 : ∀ x ∈ B₀ ∪ B₁, (intervalPart s x : ℕ) ≤ 1 := fun x hx ↦ (mem_union.mp hx).elim
    (fun h ↦ by simp [(mem_intervalBlock s _ _).mp h])
    (fun h ↦ by rw [(mem_intervalBlock s _ _).mp h])
  let ℳ₁ := ℳ.filter fun S ↦ #(S ∩ B₀) = h₁; let ℳ₂ := ℳ.filter fun S ↦ #(S ∩ B₀) ≠ h₁
  have hS_bound : ∀ S ∈ ℳ, #(S ∩ (B₀ ∪ B₁)) ≤ h₁ + h₂ ∧ (S ∈ ℳ₂ → #(S ∩ (B₀ ∪ B₁)) ≤ h₁) :=
    fun S hS ↦ by
      rcases hℳ.2 S hS with ⟨f, hf⟩
      have hplt : ∀ {a b}, intervalPart ![h₁, h₂, h₃] a < intervalPart ![h₁, h₂, h₃] b →
          (intervalPart s (f a) : ℕ) < (intervalPart s (f b) : ℕ) := fun hab ↦
        Fin.lt_def.mp <| lt_of_le_of_ne (monotone_intervalPart s (f.monotone
          (lt_of_mem_intervalBlock _ hab (by simp) (by simp)).le))
          ((orderedCompleteMultipartite_adj s).mp
            (f.map_adj ((orderedCompleteMultipartite_adj _).mpr hab.ne)))
      have hsub_lt : ∀ {bd}, bd ≤ ∑ i : Fin 3, ![h₁, h₂, h₃] i → ∀ B',
          (∀ u, f u ∈ B' → u.1 < bd) → #(S ∩ B') ≤ bd := fun hbd B' hQ ↦ (card_le_card fun _ hv ↦
        let ⟨u, hu⟩ := hf.symm ▸ mem_coe.mpr (mem_inter.mp hv).1
        mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hQ u (hu ▸ (mem_inter.mp hv).2)⟩, hu⟩).trans
        (card_image_le.trans (card_filter_val_lt hbd).le)
      have hSB₀ : #(S ∩ B₀) ≤ h₁ := hsub_lt (by omega) B₀ fun u hvB ↦ by_contra fun hu ↦ by
        have := hplt ((intervalPart_fin3 h₁ h₂ h₃ ⟨0, hh_pos⟩).1.mpr hh1 ▸
          Fin.pos_of_ne_zero fun h ↦ hu ((intervalPart_fin3 h₁ h₂ h₃ u).1.mp h))
        have := congrArg Fin.val ((mem_intervalBlock s _ _).mp hvB); dsimp at this; omega
      refine ⟨hsub_lt (by omega) (B₀ ∪ B₁) fun u hvB ↦ by_contra fun hu ↦ by
        have h0 := (intervalPart_fin3 h₁ h₂ h₃ ⟨0, hh_pos⟩).1.mpr hh1
        have h1 := (intervalPart_fin3 h₁ h₂ h₃ ⟨h₁, by omega⟩).2.1.mpr ⟨le_rfl, by simp; omega⟩
        have h2 := (intervalPart_fin3 h₁ h₂ h₃ u).2.2.mpr (by omega)
        have := hplt (a := ⟨0, hh_pos⟩) (b := ⟨h₁, by omega⟩) (by rw [h0, h1]; decide)
        have := hplt (a := ⟨h₁, by omega⟩) (b := u) (by rw [h1, h2]; decide)
        have := hB01 _ hvB; omega, fun hS₂ ↦ ?_⟩
      obtain ⟨u₀, hu₀_lt, hu₀_not⟩ :
          ∃ u₀ : Fin (∑ i : Fin 3, ![h₁, h₂, h₃] i), u₀.1 < h₁ ∧ f u₀ ∉ B₀ := by
        by_contra hno; push Not at hno
        exact (mem_filter.mp hS₂).2 <| le_antisymm hSB₀ <|
          (card_filter_val_lt (by rw [hsumH]; omega : h₁ ≤ ∑ i, ![h₁, h₂, h₃] i)).symm.trans_le
            ((card_image_of_injective _ f.injective).symm.trans_le <| card_le_card fun _ hx ↦
              let ⟨u, hu, e⟩ := mem_image.mp hx; mem_inter.mpr
                ⟨mem_coe.mp (hf ▸ e ▸ Set.mem_range_self u), e ▸ hno u (mem_filter.mp hu).2⟩)
      exact hsub_lt (by omega) (B₀ ∪ B₁) fun w hvB ↦ by_contra fun hw ↦ by
        have hne0 := Fin.val_ne_of_ne (fun hEq ↦ hu₀_not ((mem_intervalBlock s _ _).mpr hEq) :
          intervalPart s (f u₀) ≠ ⟨0, by omega⟩)
        have := hplt ((intervalPart_fin3 h₁ h₂ h₃ u₀).1.mpr hu₀_lt ▸
          Fin.pos_of_ne_zero fun h ↦ hw ((intervalPart_fin3 h₁ h₂ h₃ w).1.mp h))
        have := hB01 _ hvB; dsimp at hne0; omega
  have hM₁_le : #ℳ₁ * h₁ ≤ t * m := by
    have hdis : (ℳ₁ : Set (Finset _)).PairwiseDisjoint fun S ↦ S ∩ B₀ := fun A hA B hB hne ↦
      Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Finset.disjoint_left.mp
        (hℳ.1 (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne)
        (mem_inter.mp hv₁).1 (mem_inter.mp hv₂).1
    exact ((by rw [Finset.sum_congr rfl fun S hS ↦ (mem_filter.mp hS).2, sum_const, smul_eq_mul] :
        #ℳ₁ * h₁ = ∑ S ∈ ℳ₁, #(S ∩ B₀)).trans (card_biUnion hdis).symm).trans_le
      ((card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)).trans_eq hB₀)
  have h2tm_le : 2 * (t * m) ≤ #ℳ * h₁ + #ℳ₁ * h₂ := by
    have hcov : 2 * (t * m) ≤ ∑ S ∈ ℳ, #(S ∩ (B₀ ∪ B₁)) :=
      (by rw [card_union_of_disjoint hB_disj, hB₀, hB₁]; ring : 2 * (t * m) = #(B₀ ∪ B₁)).trans_le
        ((card_le_card fun v hv ↦ let ⟨S, hS, hvS⟩ := mem_biUnion.mp (hℳu.symm ▸ mem_univ v)
          mem_biUnion.mpr ⟨S, hS, mem_inter.mpr ⟨hvS, hv⟩⟩).trans card_biUnion_le)
    have hp1 : ∑ S ∈ ℳ₁, #(S ∩ (B₀ ∪ B₁)) ≤ #ℳ₁ * (h₁ + h₂) :=
      (sum_le_sum fun S hS ↦ (hS_bound S (mem_filter.mp hS).1).1).trans_eq
        (by rw [sum_const, smul_eq_mul])
    have hp2 : ∑ S ∈ ℳ₂, #(S ∩ (B₀ ∪ B₁)) ≤ #ℳ₂ * h₁ :=
      (sum_le_sum fun S hS ↦ (hS_bound S (mem_filter.mp hS).1).2 hS).trans_eq
        (by rw [sum_const, smul_eq_mul])
    have hsum_sp : ∑ S ∈ ℳ₁, #(S ∩ (B₀ ∪ B₁)) + ∑ S ∈ ℳ₂, #(S ∩ (B₀ ∪ B₁)) =
        ∑ S ∈ ℳ, #(S ∩ (B₀ ∪ B₁)) :=
      sum_filter_add_sum_filter_not (s := ℳ) (fun S ↦ #(S ∩ B₀) = h₁) (fun S ↦ #(S ∩ (B₀ ∪ B₁)))
    have hcs : (#ℳ₁ + #ℳ₂) * h₁ = #ℳ * h₁ := congrArg (· * h₁) (card_filter_add_card_filter_not _)
    have hmul : (#ℳ₁ + #ℳ₂) * h₁ = #ℳ₁ * h₁ + #ℳ₂ * h₁ := Nat.add_mul _ _ _
    have hdist : #ℳ₁ * (h₁ + h₂) = #ℳ₁ * h₁ + #ℳ₁ * h₂ := Nat.mul_add _ _ _
    linarith
  have hmul_ineq : (2 * h₁ - h₂) * (t * m) ≤ #ℳ * h₁ ^ 2 := by
    have h1 := Nat.mul_le_mul_right h₁ h2tm_le; have h2 := Nat.mul_le_mul_right h₂ hM₁_le
    zify [show h₂ ≤ 2 * h₁ from by omega]; zify at h1 h2; linarith
  have hℳ_card := card_tiling_eq_blowup_sum hℳ hℳu; rw [hsumH] at hℳ_card
  rw [threePartiteCritFormula_of_lt_le h21 h13, ← hcr',
    criticalChromaticNumber_completeMultipartite_bottlegraph (by omega : 2 ≤ k) i₀ sizes' hm_pos
      ((isBottlegraph_iff.mp hb').2.1 i₀) hi₀_le hrest,
    div_le_div_iff₀ (by exact_mod_cast (by positivity : 0 < h₁ ^ 2)) (by exact_mod_cast hm_pos)]
  exact_mod_cast Nat.le_of_mul_le_mul_left ((by ring : t * ((2 * h₁ - h₂) * (h₁ + h₂ + h₃) * m) =
    (2 * h₁ - h₂) * (t * m) * (h₁ + h₂ + h₃)).trans_le
    ((Nat.mul_le_mul_right _ hmul_ineq).trans_eq (by rw [mul_right_comm, hℳ_card]; ring))) ht
private lemma threePartite_equal_tiling_last2 {h₁ h₂ : ℕ} (hh2 : 0 < h₂) (h21 : h₂ < h₁)
    (j : Fin 4) (hj : 2 ≤ j.1) : (orderedCompleteMultipartite ![h₁, h₂, h₁]).HasPerfectOrderedTiling
      (orderedCompleteMultipartite fun i : Fin 4 ↦ if i = j then h₁ ^ 2 - h₂ ^ 2 else h₁ ^ 2) := by
  let H := orderedCompleteMultipartite ![h₁, h₂, h₁]
  let s : Fin 4 → ℕ := fun i ↦ if i = j then h₁ ^ 2 - h₂ ^ 2 else h₁ ^ 2
  let y : Fin 4 → ℕ := ![0, h₁ * (h₁ - h₂), h₂ * (h₁ - h₂), h₁ * (h₁ - h₂)]
  have hle1 : h₁ * h₂ ≤ h₁ ^ 2 := by nlinarith
  have hle2 : h₂ ^ 2 ≤ h₁ * h₂ := by nlinarith
  have hsq1 : h₁ * (h₁ - h₂) = h₁ ^ 2 - h₁ * h₂ := by zify [h21.le, hle1]; ring
  have hsq2 : h₂ * (h₁ - h₂) = h₁ * h₂ - h₂ ^ 2 := by zify [h21.le, hle2]; ring
  have hj0 : (0 : Fin 4) ≠ j := fun h ↦ by subst h; simp at hj
  have hj1 : (1 : Fin 4) ≠ j := fun h ↦ by subst h; simp at hj
  have hy_til := hasPerfectOrderedTiling_orderedCompleteMultipartite_drop_zero (0 : Fin 4) rfl
    (hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (s₂ := fun i : Fin 3 ↦ y i.succ)
      (fun i ↦ by fin_cases i <;> simp [y] <;> ring)
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul (h₁ - h₂)
        (hasPerfectOrderedTiling_self H)))
  have hx0 : s 0 - y 0 = h₁ ^ 2 := by simp [y, s, hj0]
  have hx1 : s 1 - y 1 = h₁ * h₂ := by simp [y, s, hj1, hsq1]; omega
  have hx23 : (s 2 - y 2) + (s 3 - y 3) = h₁ ^ 2 := by
    fin_cases j <;> simp at hj <;> simp [y, s, hsq1, hsq2] <;> omega
  have hx_til := hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
    (s₂ := fun i ↦ s i - y i) (fun i ↦ by fin_cases i <;> rfl)
    (hasPerfectOrderedTiling_orderedCompleteMultipartite_refine_last
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
        (fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx23, sq])
        (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul h₁
          (hasPerfectOrderedTiling_self H))))
  exact hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ Nat.sub_add_cancel
    (by fin_cases i <;> simp [y, hj1, hsq1, hsq2] <;> split_ifs <;> omega))
    (hasPerfectOrderedTiling_orderedCompleteMultipartite_add hx_til hy_til)
private lemma threePartite_equal_bottlegraph {h₁ h₂ : ℕ} (hh2 : 0 < h₂) (h21 : h₂ < h₁) :
    (orderedCompleteMultipartite ![h₁, h₂, h₁]).IsSimpleBottlegraph
        ![h₁ ^ 2 - h₂ ^ 2, h₁ ^ 2, h₁ ^ 2, h₁ ^ 2] ∧
      (completeMultipartiteGraph (fun i : Fin 4 ↦
        Fin (![h₁ ^ 2 - h₂ ^ 2, h₁ ^ 2, h₁ ^ 2, h₁ ^ 2] i))).criticalChromaticNumber =
        threePartiteCritFormula h₁ h₂ h₁ := by
  let B2 : Fin 4 → ℕ := ![h₁ ^ 2 - h₂ ^ 2, h₁ ^ 2, h₁ ^ 2, h₁ ^ 2]
  have hsq : h₂ ^ 2 < h₁ ^ 2 := by nlinarith
  have hpos : ∀ i : Fin 4, 0 < B2 i := fun i ↦ by fin_cases i <;> simp [B2] <;> omega
  refine ⟨⟨by decide, hpos, fun σ ↦ ?_⟩, ?_⟩
  · let j := σ.symm 0
    refine hasPerfectOrderedTiling_orderedCompleteMultipartite_congr
      (s₁ := fun i ↦ if i = j then h₁ ^ 2 - h₂ ^ 2 else h₁ ^ 2) (fun i ↦ by
        simp only [j, Equiv.eq_symm_apply]
        split_ifs with h; · simp [h]
        generalize hq : σ i = q at h; fin_cases q <;> simp_all) ?_
    by_cases hj2 : 2 ≤ j.1
    · exact threePartite_equal_tiling_last2 hh2 h21 j hj2
    · rw [← hasPerfectOrderedTiling_reverseOrderedGraph_iff]
      obtain ⟨eH, heH⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso ![h₁, h₂, h₁]
      obtain ⟨eB, heB⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso
        (fun i : Fin 4 ↦ if i = j then h₁ ^ 2 - h₂ ^ 2 else h₁ ^ 2)
      exact hasPerfectOrderedTiling_of_monotone_adj eB.symm (fun u v huv ↦ by
          rw [← eB.apply_symm_apply u, ← eB.apply_symm_apply v] at huv
          simpa using (heB _ _).symm.mp huv)
        (hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun _ ↦ by
          simp [Fin.rev_eq_iff]) (hasPerfectOrderedTiling_of_orderIso_left eH.symm (fun u v ↦ by
            simpa only [OrderIso.apply_symm_apply] using (heH (eH.symm u) (eH.symm v)).symm)
          (hasPerfectOrderedTiling_left_congr (fun i ↦ by fin_cases i <;> rfl)
            (threePartite_equal_tiling_last2 hh2 h21 j.rev (by simp [Fin.val_rev]; omega)))))
  · rw [criticalChromaticNumber_completeMultipartite_bottlegraph (by decide : 2 ≤ 4) 0 B2
        (m := h₁ ^ 2) (by nlinarith) (hpos 0) (by simp [B2])
        (fun i hi ↦ by fin_cases i; exacts [absurd rfl hi, rfl, rfl, rfl]),
      threePartiteCritFormula_of_lt_le h21 le_rfl,
      show (∑ i : Fin 4, (B2 i : ℝ)) = ((2 * h₁ - h₂) * (h₁ + h₂ + h₁) : ℕ) from by exact_mod_cast
        (by simp only [Fin.sum_univ_four, Fin.isValue, B2, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            zify [hsq.le, show h₂ ≤ 2 * h₁ by omega]; ring :
          ∑ i : Fin 4, B2 i = (2 * h₁ - h₂) * (h₁ + h₂ + h₁))]
private lemma threePartite_int_bottlegraph {h₁ h₂ h₃ k : ℕ} (hh2 : 0 < h₂) (h21 : h₂ < h₁)
    (h13 : h₁ ≤ h₃) (hk : 4 ≤ k) (hk_eq : k * h₁ ^ 2 = (2 * h₁ - h₂) * (h₁ + h₂ + h₃)) :
    (orderedCompleteMultipartite ![h₁, h₂, h₃]).IsSimpleBottlegraph (fun _ : Fin k ↦ h₁ ^ 2) := by
  have hh1 : 0 < h₁ := lt_trans hh2 h21; have hsq : h₂ ^ 2 < h₁ ^ 2 := by nlinarith
  let B : Fin k → ℕ := fun _ ↦ h₁ ^ 2
  refine ⟨by omega, fun _ ↦ by nlinarith, fun _ ↦
    hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (s₁ := B) (fun _ ↦ rfl) ?_⟩
  let s' : Fin 4 → ℕ := ![h₁ ^ 2, h₁ ^ 2, h₁ ^ 2, h₁ ^ 2 - h₂ ^ 2]
  have hsum_s' : ∑ i : Fin 4, s' i = 4 * h₁ ^ 2 - h₂ ^ 2 := by simp [Fin.sum_univ_four, s']; omega
  have hle_sum : 4 * h₁ ^ 2 - h₂ ^ 2 ≤ ∑ i : Fin k, B i := by
    have : 4 * h₁ ^ 2 ≤ k * h₁ ^ 2 := Nat.mul_le_mul_right _ hk; simp [B]; omega
  have hpre_B : ∀ i : Fin k, intervalPrefixSum B i = i.1 * h₁ ^ 2 := fun i ↦ by
    rw [intervalPrefixSum_def, sum_const, smul_eq_mul,
      show univ.filter (· < i) = univ.filter fun j : Fin k ↦ j.1 < i.1 from rfl,
      card_filter_val_lt i.isLt.le]
  have htil_U := (image_castLE_eq_filter (hsum_s' ▸ hle_sum)) ▸
    hasPerfectOrderedTilingOn_image_of_strictMono (Fin.castLE (hsum_s' ▸ hle_sum)) (fun _ _ h ↦ h)
      (Fin.castLE hk) (Fin.castLE_injective hk) (fun u ↦ by
        have h4 := intervalPart_fin4 (h₁ ^ 2) (h₁ ^ 2) (h₁ ^ 2) (h₁ ^ 2 - h₂ ^ 2) u
        refine (intervalPart_eq_iff B (Fin.castLE (hsum_s' ▸ hle_sum) u) _).mpr ?_; rw [hpre_B]
        generalize intervalPart s' u = p at h4 ⊢; fin_cases p <;> simp only [Fin.val_castLE, B]
        exacts [⟨by simp, by simpa using h4.1.mp rfl⟩, by simpa using h4.2.1.mp rfl,
          by rw [show 2 * h₁ ^ 2 = h₁ ^ 2 + h₁ ^ 2 from by ring]; exact h4.2.2.1.mp rfl,
          ⟨by rw [show 3 * h₁ ^ 2 = h₁ ^ 2 + h₁ ^ 2 + h₁ ^ 2 from by ring]; exact h4.2.2.2.mp rfl,
            by have := lt_of_lt_of_eq u.isLt hsum_s'; omega⟩])
      (threePartite_equal_tiling_last2 hh2 h21 ⟨3, by decide⟩ (by decide))
  rw [hsum_s'] at htil_U
  have h4_eq : 4 * h₁ ^ 2 - h₂ ^ 2 = (2 * h₁ - h₂) * (h₁ + h₂ + h₁) := by
    zify [show h₂ ≤ 2 * h₁ from by omega, show h₂ ^ 2 ≤ 4 * h₁ ^ 2 from by nlinarith]; ring
  refine hasPerfectOrderedTiling_left_congr
      (fun i ↦ by fin_cases i; exacts [rfl, rfl, by dsimp; omega])
    (hasPerfectOrderedTiling_extend_third_part (p := h₁) (q := h₂) (r' := h₁) (ℓ := h₃ - h₁)
      (c := 2 * h₁ - h₂) (cutoff := 4 * h₁ ^ 2 - h₂ ^ 2) (B := B) hh1 ⟨3, by omega⟩ hle_sum h4_eq
      (by have : 4 * h₁ ^ 2 - h₂ ^ 2 ≤ (2 * h₁ - h₂) * (h₁ + h₂ + h₃) :=
            h4_eq ▸ Nat.mul_le_mul_left _ (by omega)
          rw [show ∑ i : Fin k, B i = k * h₁ ^ 2 by simp [B], hk_eq]
          zify [(by omega : h₂ ≤ 2 * h₁), (by nlinarith : h₂ ^ 2 ≤ 4 * h₁ ^ 2), h13, this]; ring)
      (fun v _ ↦ Fin.le_def.mpr <| by_contra fun hgt ↦ by
        dsimp at hgt; have hge := ((intervalPart_eq_iff B v _).mp rfl).1; rw [hpre_B] at hge
        have := Nat.mul_le_mul_right (h₁ ^ 2) (show 4 ≤ (intervalPart B v).1 from by omega); omega)
      (fun v hv ↦ Fin.le_def.mpr <| by_contra fun hlt ↦ by
        dsimp at hlt; have hlt' := ((intervalPart_eq_iff B v _).mp rfl).2; rw [hpre_B] at hlt'
        have := Nat.mul_le_mul_right (h₁ ^ 2) (show (intervalPart B v).1 + 1 ≤ 3 from by omega)
        have : 3 * h₁ ^ 2 < 4 * h₁ ^ 2 - h₂ ^ 2 := Nat.lt_sub_of_add_lt (by linarith [hsq])
        simp [B] at hlt'; nlinarith) htil_U)
private lemma sum_fin_ite_eq {n : ℕ} (i₀ : Fin (n + 1)) (c₁ c₂ : ℕ) :
    (∑ i : Fin (n + 1), if i = i₀ then c₁ else c₂) = c₁ + n * c₂ := by
  rw [← add_sum_erase univ _ (mem_univ i₀), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    Finset.sum_congr rfl fun _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_mem_erase hi)]
  simp [card_erase_of_mem (mem_univ _)]
private lemma threePartite_step_bottlegraph {h₁ h₂ h₃ k t ℓ s rem : ℕ} (hk : 3 ≤ k)
    (h21 : h₂ < h₁) (h13 : h₁ ≤ h₃) (ht : 0 < t) (hrem0 : 0 < rem) (hrem_lt : rem < h₁ ^ 2)
    (hs_le : s ≤ rem) (hs_lt : t * h₁ ≤ t * h₃ - ℓ)
    (hrem_eq : (2 * h₁ - h₂) * (h₁ + h₂ + h₃) = k * h₁ ^ 2 + rem)
    (hxy_eq : (2 * h₁ - h₂) * (t * h₁ + t * h₂ + (t * h₃ - ℓ)) = t * (k * h₁ ^ 2 + s))
    (hB_tiling : ∀ σ : Equiv.Perm (Fin (k + 1)),
      (orderedCompleteMultipartite ![t * h₁, t * h₂, t * h₃ - ℓ]).HasPerfectOrderedTiling
        (orderedCompleteMultipartite fun i ↦
          if σ i = Fin.last k then t ^ 2 * s else (t * h₁) ^ 2)) :
    ∃ (m : ℕ) (B' : Fin m → ℕ), 2 ≤ m ∧
      (orderedCompleteMultipartite ![h₁, h₂, h₃]).IsSimpleBottlegraph B' ∧
      (completeMultipartiteGraph (fun i : Fin m ↦ Fin (B' i))).criticalChromaticNumber =
        threePartiteCritFormula h₁ h₂ h₃ := by
  have hh1 : 0 < h₁ := by omega
  let a := rem - s; let b := h₁ ^ 2 - rem
  have hb_pos : 0 < b := Nat.sub_pos_of_lt hrem_lt; have hab_pos : 0 < a + b := by omega
  have hab_eq : a * h₁ ^ 2 + b * s = (a + b) * rem := by
    dsimp [a, b]; zify [hs_le, hrem_lt.le]; ring
  let B' : Fin (k + 1) → ℕ := fun i ↦
    if i.1 = 0 then (a + b) * t ^ 2 * rem else (a + b) * (t * h₁) ^ 2
  have hpos : ∀ i : Fin (k + 1), 0 < B' i := fun i ↦ by dsimp [B']; split_ifs <;> positivity
  refine ⟨k + 1, B', by omega, ⟨by omega, hpos, fun σ ↦ ?_⟩, ?_⟩
  · let Bσ : Fin (k + 1) → ℕ := fun i ↦ B' (σ i); let i₁ := σ.symm 0
    have hBσ_eq : ∀ i, Bσ i = if i = i₁ then (a + b) * t ^ 2 * rem else (a + b) * (t * h₁) ^ 2 :=
      fun i ↦ by simp only [Bσ, B', i₁, Fin.val_eq_zero_iff, Equiv.eq_symm_apply]
    let BX : Fin (k + 1) → ℕ := fun i ↦ if i = Fin.last k then a * (t ^ 2 * s) else a * (t * h₁) ^ 2
    let BY : Fin (k + 1) → ℕ := fun i ↦ if i = i₁ then b * (t ^ 2 * s) else b * (t * h₁) ^ 2
    let BXY : Fin (k + 1) → ℕ := fun i ↦ BX i + BY i
    have hBXY_lt : ∀ i, i < Fin.last k → BXY i = Bσ i := fun i hi ↦ by
      rw [hBσ_eq]; simp only [BXY, BX, BY, hi.ne, ↓reduceIte]
      by_cases hi₁ : i = i₁ <;> simp only [hi₁, ↓reduceIte]
      · exact (by ring : a * (t * h₁) ^ 2 + b * (t ^ 2 * s) =
          t ^ 2 * (a * h₁ ^ 2 + b * s)).trans (by rw [hab_eq]; ring)
      · ring
    have hBXY_le : ∀ i, BXY i ≤ Bσ i := fun i ↦
      (lt_or_eq_of_le (Fin.le_last i)).elim (fun h ↦ (hBXY_lt i h).le) fun h ↦ by
        subst h; rw [hBσ_eq]; simp only [BXY, BX, BY, ↓reduceIte]
        have h1 : t ^ 2 * s ≤ (t * h₁) ^ 2 :=
          (mul_pow t h₁ 2).symm ▸ Nat.mul_le_mul_left _ (hs_le.trans hrem_lt.le)
        by_cases hlast : Fin.last k = i₁ <;> simp only [hlast, ↓reduceIte] <;> nlinarith [hs_le, h1]
    have hsum_le : ∑ i, BXY i ≤ ∑ i, Bσ i := Finset.sum_le_sum fun i _ ↦ hBXY_le i
    have hBX_til := hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (s₂ := BX)
      (fun i ↦ by by_cases hi : i = Fin.last k <;> simp [BX, hi])
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul a (hB_tiling (Equiv.refl _)))
    have hBY_til := hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (s₂ := BY)
      (fun i ↦ by
        by_cases hi : i = i₁; · subst hi; simp [BY]
        have hne : Equiv.swap i₁ (Fin.last k) i ≠ Fin.last k := fun h ↦
          hi ((Equiv.swap i₁ (Fin.last k)).injective (h.trans (Equiv.swap_apply_left _ _).symm))
        simp [BY, hi, hne])
      (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul b
        (hB_tiling (Equiv.swap i₁ (Fin.last k))))
    have hpre_eq : ∀ i, intervalPrefixSum BXY i = intervalPrefixSum Bσ i := fun i ↦
      Finset.sum_congr rfl fun j hj ↦ hBXY_lt j ((mem_filter.mp hj).2.trans_le (Fin.le_last i))
    have hU_til := (image_castLE_eq_filter hsum_le) ▸
      hasPerfectOrderedTilingOn_image_of_strictMono (Fin.castLE hsum_le) (fun _ _ h ↦ h) id
        Function.injective_id (fun u ↦ (intervalPart_eq_iff Bσ (Fin.castLE hsum_le u) _).mpr <| by
          have hu := (intervalPart_eq_iff BXY u (intervalPart BXY u)).mp rfl
          rw [← hpre_eq]; exact ⟨hu.1, lt_of_lt_of_le hu.2 (Nat.add_le_add_left (hBXY_le _) _)⟩)
        (hasPerfectOrderedTiling_orderedCompleteMultipartite_add hBX_til hBY_til)
    have hsum_BXY : ∑ i, BXY i =
        ((a + b) * (2 * h₁ - h₂) * t) * (t * h₁ + t * h₂ + (t * h₃ - ℓ)) := by
      rw [Finset.sum_add_distrib, sum_fin_ite_eq (Fin.last k), sum_fin_ite_eq i₁,
        show a * (t ^ 2 * s) + k * (a * (t * h₁) ^ 2) + (b * (t ^ 2 * s) +
          k * (b * (t * h₁) ^ 2)) = (a + b) * t * (t * (k * h₁ ^ 2 + s)) by ring, ← hxy_eq]; ring
    have hsum_Bσ : ∑ i, Bσ i = ((a + b) * (2 * h₁ - h₂) * t) * (t * h₁ + t * h₂ + t * h₃) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hBσ_eq i, sum_fin_ite_eq]
      exact (by ring : (a + b) * t ^ 2 * rem + k * ((a + b) * (t * h₁) ^ 2) =
        (a + b) * t ^ 2 * (k * h₁ ^ 2 + rem)).trans (by rw [← hrem_eq]; ring)
    have hlt3 : ℓ ≤ t * h₃ :=
      Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (Nat.lt_of_lt_of_le (Nat.mul_pos ht hh1) hs_lt))
    have hrem_diff : ∑ i, Bσ i - ∑ i, BXY i = ((a + b) * (2 * h₁ - h₂) * t) * ℓ := by
      apply Nat.sub_eq_of_eq_add; rw [hsum_Bσ, hsum_BXY]; zify [hlt3]; ring
    exact hasPerfectOrderedTiling_trans (hasPerfectOrderedTiling_orderedCompleteMultipartite_mul t
        (hasPerfectOrderedTiling_self (orderedCompleteMultipartite ![h₁, h₂, h₃])))
      (hasPerfectOrderedTiling_left_congr (fun i ↦ by
          fin_cases i <;> simp [Nat.sub_add_cancel hlt3])
        (hasPerfectOrderedTiling_extend_third_part (by have := Nat.mul_pos ht hh1; omega)
          (Fin.last k) hsum_le hsum_BXY hrem_diff (fun _ _ ↦ Fin.le_last _) (fun v hv ↦ by
            by_contra hlt; have hlt' := ((intervalPart_eq_iff Bσ v _).mp rfl).2
            have := intervalPrefixSum_add_le_prefixSum Bσ (not_le.mp hlt : intervalPart Bσ v < _)
            have : intervalPrefixSum Bσ (Fin.last k) ≤ ∑ i, BXY i := by
              rw [← hpre_eq]
              exact (Nat.le_add_right _ _).trans (intervalPrefixSum_add_le_sum BXY _)
            omega) hU_til))
  · have hB'_le : B' 0 ≤ (a + b) * (t * h₁) ^ 2 := by
      simp only [B', mul_pow]; exact (Nat.mul_le_mul_left _ hrem_lt.le).trans_eq (by ring)
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph (by omega) 0 B' (by positivity)
        (hpos 0) hB'_le (fun i hi ↦ by simp [B', hi]), threePartiteCritFormula_of_lt_le h21 h13,
      show (∑ i : Fin (k + 1), (B' i : ℝ)) =
        ((a + b) * t ^ 2 * ((2 * h₁ - h₂) * (h₁ + h₂ + h₃)) : ℕ) from by exact_mod_cast
          (by rw [Fin.sum_univ_succ]; simp [B', hrem_eq]; ring :
            ∑ i : Fin (k + 1), B' i = (a + b) * t ^ 2 * ((2 * h₁ - h₂) * (h₁ + h₂ + h₃)))]
    have hden : ((a + b : ℝ) * (t : ℝ) ^ 2) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hab_pos.ne') (pow_ne_zero 2 (Nat.cast_ne_zero.mpr ht.ne'))
    push_cast; field_simp
private lemma threePartite_lt_bottlegraph {h₁ h₂ h₃ : ℕ} (hh2 : 0 < h₂) (h21 : h₂ < h₁)
    (h13 : h₁ ≤ h₃) :
    ∃ (m : ℕ) (B : Fin m → ℕ), 2 ≤ m ∧
      (orderedCompleteMultipartite ![h₁, h₂, h₃]).IsSimpleBottlegraph B ∧
      (completeMultipartiteGraph (fun i : Fin m ↦ Fin (B i))).criticalChromaticNumber =
        threePartiteCritFormula h₁ h₂ h₃ := by
  by_cases heq : h₁ = h₃
  · subst heq; exact ⟨4, _, by decide, threePartite_equal_bottlegraph hh2 h21⟩
  have hh1 : 0 < h₁ := lt_trans hh2 h21; have hsq : h₂ ^ 2 < h₁ ^ 2 := by nlinarith
  let N := (2 * h₁ - h₂) * (h₁ + h₂ + h₃); have hh1_sq : 0 < h₁ ^ 2 := by positivity
  obtain ⟨k, rem, hdiv, hrem_lt⟩ : ∃ k rem, k * h₁ ^ 2 + rem = N ∧ rem < h₁ ^ 2 :=
    ⟨N / h₁ ^ 2, N % h₁ ^ 2, by rw [mul_comm]; exact Nat.div_add_mod N _, Nat.mod_lt N hh1_sq⟩
  have h4_eq : 4 * h₁ ^ 2 - h₂ ^ 2 = (2 * h₁ - h₂) * (h₁ + h₂ + h₁) := by
    zify [show h₂ ≤ 2 * h₁ from by omega, show h₂ ^ 2 ≤ 4 * h₁ ^ 2 from by nlinarith]; ring
  have h3 : 4 * h₁ ^ 2 - h₂ ^ 2 ≤ 4 * h₁ ^ 2 := Nat.sub_le _ _
  have hN_gt : 4 * h₁ ^ 2 - h₂ ^ 2 < N := h4_eq ▸ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hk3 : 3 ≤ k := by_contra fun hlt ↦ by
    have hlt' := Nat.lt_iff_add_one_le.mp hrem_lt
    have := Nat.mul_le_mul_right (h₁ ^ 2) (by omega : k ≤ 2); omega
  by_cases hrem0 : rem = 0
  · have hk4 : 4 ≤ k := by_contra fun hlt ↦ by
      have := Nat.mul_le_mul_right (h₁ ^ 2) (by omega : k ≤ 3); omega
    let B : Fin k → ℕ := fun _ ↦ h₁ ^ 2
    refine ⟨k, B, by omega, threePartite_int_bottlegraph hh2 h21 h13 hk4 (by omega), ?_⟩
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph (by omega) ⟨0, by omega⟩ B
        hh1_sq hh1_sq le_rfl (fun _ _ ↦ rfl), threePartiteCritFormula_of_lt_le h21 h13,
      show (∑ i : Fin k, (B i : ℝ)) = (N : ℝ) from by
        exact_mod_cast (by simp [B, show k * h₁ ^ 2 = N from by omega] : ∑ i : Fin k, B i = N)]
  · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
    by_cases hk4 : 4 ≤ k
    · let t := 2 * h₁ - h₂
      have h2 : 4 * h₁ ^ 2 - h₂ ^ 2 ≤ k * h₁ ^ 2 :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hk4)
      have hN : t * h₁ + t * h₂ + t * h₃ = k * h₁ ^ 2 + rem := by rw [hdiv]; dsimp [t, N]; ring
      have htl' : t * h₁ + rem ≤ t * h₃ := by
        have : t * h₁ + t * h₂ + t * h₁ = 4 * h₁ ^ 2 - h₂ ^ 2 := by rw [h4_eq]; dsimp [t]; ring
        omega
      have htl : t * h₁ ≤ t * h₃ - rem := by omega
      have hsum_k : t * h₁ + t * h₂ + (t * h₃ - rem) = k * h₁ ^ 2 := by omega
      refine threePartite_step_bottlegraph hk3 h21 h13 (by omega) hrem_pos hrem_lt (Nat.zero_le _)
        htl hdiv.symm (by change t * _ = _; rw [hsum_k, add_zero]) fun σ ↦ ?_
      have hk_eq' : k * (t * h₁) ^ 2 =
          (2 * (t * h₁) - t * h₂) * (t * h₁ + t * h₂ + (t * h₃ - rem)) := by
        rw [hsum_k]; zify [show t * h₂ ≤ 2 * (t * h₁) from by nlinarith]
        rw [show (t : ℤ) = 2 * h₁ - h₂ from by dsimp [t]; omega]; ring
      have htil_int := (threePartite_int_bottlegraph (h₁ := t * h₁) (h₂ := t * h₂)
        (h₃ := t * h₃ - rem) (Nat.mul_pos (by omega) hh2) (by nlinarith) htl hk4 hk_eq').2.2
        (Equiv.refl _)
      exact hasPerfectOrderedTiling_orderedCompleteMultipartite_drop_zero (σ.symm (Fin.last k))
        (by simp) (hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ by
          have hne : σ (Fin.succAbove (σ.symm (Fin.last k)) i) ≠ Fin.last k :=
            fun h ↦ (Fin.succAbove_ne _ i) (σ.symm_apply_apply _ ▸ congrArg σ.symm h)
          simp [hne]) htil_int)
    · obtain rfl : k = 3 := by omega
      refine threePartite_step_bottlegraph le_rfl (t := 1) (ℓ := h₃ - h₁) (s := h₁ ^ 2 - h₂ ^ 2)
        h21 h13 one_pos hrem_pos hrem_lt (by omega) (by omega) hdiv.symm
        (by simp only [one_mul, show h₃ - (h₃ - h₁) = h₁ from by omega]; rw [← h4_eq]; omega)
        fun σ ↦ ?_
      have hbot2 := (threePartite_equal_bottlegraph hh2 h21).1.2.2
        (σ.trans (Equiv.swap 0 (Fin.last 3)))
      refine hasPerfectOrderedTiling_left_congr (fun i ↦ by fin_cases i <;> simp; omega)
        (hasPerfectOrderedTiling_orderedCompleteMultipartite_congr (fun i ↦ by
          simp only [Equiv.coe_trans, Function.comp_apply, one_mul, one_pow]
          by_cases hlast : σ i = Fin.last 3; · simp [hlast]
          have hne0 : Equiv.swap (0 : Fin 4) (Fin.last 3) (σ i) ≠ 0 := fun h ↦ hlast <|
            (Equiv.swap (0 : Fin 4) (Fin.last 3)).injective
              (h.trans (Equiv.swap_apply_right _ _).symm)
          generalize hq : Equiv.swap (0 : Fin 4) (Fin.last 3) (σ i) = q at hne0
          fin_cases q <;> simp_all) hbot2)

/-- Exact ordered critical chromatic number of a complete `3`-partite ordered graph `H` with
positive part sizes `h₁, h₂, h₃`, equal to `threePartiteCritFormula h₁ h₂ h₃`. -/
theorem orderedCriticalChromaticNumber_orderedCompleteMultipartite_three {h₁ h₂ h₃ : ℕ}
    (hh1 : 0 < h₁) (hh2 : 0 < h₂) (hh3 : 0 < h₃) :
    (orderedCompleteMultipartite ![h₁, h₂, h₃]).orderedCriticalChromaticNumber =
      threePartiteCritFormula h₁ h₂ h₃ := by
  wlog h13 : h₁ ≤ h₃ generalizing h₁ h₃
  · obtain ⟨e, he⟩ := reverseOrderedGraph_orderedCompleteMultipartite_orderIso ![h₁, h₂, h₃]
    have hcr : (orderedCompleteMultipartite ![h₁, h₂, h₃]).orderedCriticalChromaticNumber =
        (orderedCompleteMultipartite ![h₃, h₂, h₁]).orderedCriticalChromaticNumber :=
      (orderedCriticalChromaticNumber_reverseOrderedGraph _).symm.trans
        ((orderedCriticalChromaticNumber_of_orderIso e he).trans (by
          rw [show (fun i : Fin 3 ↦ ![h₁, h₂, h₃] i.rev) = ![h₃, h₂, h₁] from by
            funext i; fin_cases i <;> rfl]))
    have hform : threePartiteCritFormula h₁ h₂ h₃ = threePartiteCritFormula h₃ h₂ h₁ := by
      simp only [threePartiteCritFormula_def]
      rw [min_comm (h₁ : ℝ) (h₃ : ℝ), show (h₁ + h₂ + h₃ : ℝ) = h₃ + h₂ + h₁ by ring,
        min_comm (h₂ : ℝ) (h₃ : ℝ), ← min_assoc, min_comm (h₁ : ℝ) (h₃ : ℝ), min_assoc,
        min_comm (h₁ : ℝ) (h₂ : ℝ)]
    rw [hcr, hform]; exact this hh3 hh1 (le_of_not_ge h13)
  by_cases h12 : h₁ ≤ h₂
  · have h1 := (orderedCriticalChromaticNumber_orderedCompleteMultipartite_first_min
      (sizes := ![h₁, h₂, h₃]) (by decide : 2 ≤ 3) (fun i ↦ by fin_cases i <;> simp <;> omega)
      (fun i ↦ by fin_cases i <;> simp <;> omega)).1
    have hf1 : (h₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh1.ne'
    rw [h1, threePartiteCritFormula_def, min_eq_left (Nat.cast_le.mpr h13),
      min_eq_left (le_min (Nat.cast_le.mpr h12) (Nat.cast_le.mpr h13)), Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring
  · have hχ : 2 ≤ (orderedCompleteMultipartite ![h₁, h₂, h₃]).intervalChromaticNumber := by
      rw [intervalChromaticNumber_orderedCompleteMultipartite_of_pos
        (fun i ↦ by fin_cases i <;> simp <;> omega)]; decide
    obtain ⟨_, _, _, hbot, hcr⟩ := threePartite_lt_bottlegraph hh2 (lt_of_not_ge h12) h13
    exact le_antisymm
      ((orderedCriticalChromaticNumber_le_of_isBottlegraph hχ hbot.isBottlegraph).trans_eq hcr)
      (threePartite_lower_bound hh2 (lt_of_not_ge h12) h13)

end ThreePartiteCase

end Papers.arxiv_2112_02909
