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

public import PaperLib.Probability.Combinatorics.RandomPermutation.Concentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2107_06974.Defs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Azuma Concentration and Auxiliary Block Bipartite Graph

Formalizes the Azuma–Hoeffding inequality for uniform permutations and the auxiliary $q \times q$
block bipartite graph construction from Section 3.2 of Dudek, Grytczuk, and Ruciński,
*Multiple twins in permutations* (`arXiv:2107.06974`):

1. **Azuma–Hoeffding inequality for permutations** (`thm_azuma`,
   `thm_azuma_of_isTranspositionLipschitz`, ``): two-sided concentration for
   $c$-transposition-Lipschitz observables under `Equiv.Perm.uniformMeasure (Fin n)`.
2. **Block bipartite graph and greedy matching**: consecutive blocks `blockFin n a i` of size `a`,
   the $q \times q$ bipartite graph `bipEdges a q r σ` ($X_{ij} \ge r$) with $q = \lfloor n / a
   \rfloor$ (requiring no divisibility $a \mid n$), `r`-twins extraction
   (`bipMatchingNum_le_twinLength`), $2$-transposition-Lipschitzness
   (`isTranspositionLipschitz_bipMatchingNum`), and the degree-$\le 6$ subgraph greedy matching
   bound (`greedy_bipMatchingNum`, `bipMatchingNum_ge_sub_badDeg`).

## Main declarations

- `Papers.arxiv_2107_06974.thm_azuma_of_isTranspositionLipschitz`,
  `Papers.arxiv_2107_06974.thm_azuma`.
- `Papers.arxiv_2107_06974.blockFin`, `Papers.arxiv_2107_06974.blockCount`,
  `Papers.arxiv_2107_06974.bipEdges`, `Papers.arxiv_2107_06974.IsBipMatching`,
  `Papers.arxiv_2107_06974.bipMatchingNum`, `Papers.arxiv_2107_06974.leftDeg`,
  `Papers.arxiv_2107_06974.rightDeg`, `Papers.arxiv_2107_06974.leftBadSum`,
  `Papers.arxiv_2107_06974.rightBadSum`.
- `Papers.arxiv_2107_06974.bipMatchingNum_le_twinLength`,
  `Papers.arxiv_2107_06974.isTranspositionLipschitz_bipMatchingNum`,
  `Papers.arxiv_2107_06974.greedy_bipMatchingNum`,
  `Papers.arxiv_2107_06974.bipMatchingNum_ge_sub_badDeg`.

## Source correspondence

Source file: `main.tex` (Section 3.2, Azuma inequality
`` and the auxiliary block bipartite graph construction).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Nat Topology

namespace Papers.arxiv_2107_06974

section Azuma

/-- Azuma–Hoeffding inequality on uniform permutations in transposition-Lipschitz form:
for $c > 0$, $\eta > 0$, and $c$-transposition-Lipschitz $h : \mathrm{Perm}(\mathrm{Fin}\,n) \to
\mathbb{R}$,
$\mathbb{P}(|h(\Pi_n) - \mathbb{E}[h(\Pi_n)]| \ge \eta) \le 2 \exp(-\eta^2 / (2 c^2 n))$. -/
theorem thm_azuma_of_isTranspositionLipschitz {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {h : Equiv.Perm (Fin n) → ℝ}
    (hh : Equiv.Perm.IsTranspositionLipschitz c h) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) |
          η ≤ |h π - ∫ τ, h τ ∂Equiv.Perm.uniformMeasure (Fin n)|} ≤
      2 * Real.exp (-η ^ 2 / (2 * c ^ 2 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hint : ∫ τ, h τ ∂Equiv.Perm.uniformMeasure (Fin 0) = h 1 := by
      rw [Equiv.Perm.integral_uniformMeasure]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
        ext π; simp [Subsingleton.elim π 1]
      simp
    have hemp : {π : Equiv.Perm (Fin 0) |
        η ≤ |h π - ∫ τ, h τ ∂Equiv.Perm.uniformMeasure (Fin 0)|} = ∅ := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [Subsingleton.elim π 1, hint, sub_self, abs_zero]; exact hη
    rw [hemp, measureReal_empty]; positivity
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (hh.uniformMeasure_real_abs_sub_integral_ge_le hc hη.le).trans ?_
    simp only [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show -2 * η ^ 2 / ((n : ℝ) * c ^ 2) = -(2 * η ^ 2 / ((n : ℝ) * c ^ 2)) by ring,
      show -η ^ 2 / (2 * c ^ 2 * (n : ℝ)) = -(η ^ 2 / (2 * c ^ 2 * (n : ℝ))) by ring,
      neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show 0 ≤ η ^ 2 * c ^ 2 * (n : ℝ) by positivity]

/-- Azuma–Hoeffding inequality for uniform permutations of `Fin n`: if swapping any two elements
(`π₂ = Equiv.swap u v * π₁`) changes $h$ by at most $c > 0$, then for every $\eta > 0$,
$\mathbb{P}(|h(\Pi_n) - \mathbb{E}[h(\Pi_n)]| \ge \eta) \le 2 \exp(-\eta^2 / (2 c^2 n))$. -/
theorem thm_azuma {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {h : Equiv.Perm (Fin n) → ℝ}
    (hh : ∀ (π₁ π₂ : Equiv.Perm (Fin n)) (u v : Fin n),
      π₂ = Equiv.swap u v * π₁ → |h π₁ - h π₂| ≤ c) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π : Equiv.Perm (Fin n) |
          η ≤ |h π - ∫ τ, h τ ∂Equiv.Perm.uniformMeasure (Fin n)|} ≤
      2 * Real.exp (-η ^ 2 / (2 * c ^ 2 * (n : ℝ))) :=
  thm_azuma_of_isTranspositionLipschitz hc hη (by
    rw [Equiv.Perm.isTranspositionLipschitz_iff_mulLeft]
    intro σ u v; rw [abs_sub_comm]; exact hh σ (Equiv.swap u v * σ) u v rfl)

end Azuma

section BlockBipartite

/-- The `i`-th consecutive block `{x : Fin n | i * a ≤ x.val ∧ x.val < (i + 1) * a}` of size `a`
inside `Fin n`. -/
def blockFin (n a i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ i * a ≤ x.val ∧ x.val < (i + 1) * a

theorem blockFin_def (n a i : ℕ) :
    blockFin n a i = Finset.univ.filter fun x : Fin n ↦ i * a ≤ x.val ∧ x.val < (i + 1) * a := rfl

@[simp, grind =]
theorem mem_blockFin {n a i : ℕ} {x : Fin n} :
    x ∈ blockFin n a i ↔ i * a ≤ x.val ∧ x.val < (i + 1) * a := by simp [blockFin_def]

theorem blockFin_lt_of_lt {n a i j : ℕ} (hij : i < j) {x y : Fin n}
    (hx : x ∈ blockFin n a i) (hy : y ∈ blockFin n a j) : x < y := by
  rw [mem_blockFin] at hx hy
  exact Fin.lt_def.mpr (lt_of_lt_of_le hx.2 (le_trans (Nat.mul_le_mul_right a hij) hy.1))

theorem blockFin_lt_iff {n a i j : ℕ} (hij : i ≠ j) {x y : Fin n}
    (hx : x ∈ blockFin n a i) (hy : y ∈ blockFin n a j) : x < y ↔ i < j :=
  ⟨fun hxy ↦ by_contra fun hnot ↦
    lt_asymm hxy (blockFin_lt_of_lt (lt_of_le_of_ne (not_lt.mp hnot) hij.symm) hy hx),
   fun hlt ↦ blockFin_lt_of_lt hlt hx hy⟩

theorem blockFin_disjoint {n a i j : ℕ} (hij : i ≠ j) :
    Disjoint (blockFin n a i) (blockFin n a j) :=
  Finset.disjoint_left.mpr fun x hxi hxj ↦ (lt_or_gt_of_ne hij).elim
    (fun hlt ↦ lt_irrefl x (blockFin_lt_of_lt hlt hxi hxj))
    (fun hgt ↦ lt_irrefl x (blockFin_lt_of_lt hgt hxj hxi))

private lemma blockFin_notMem_of_ne {n a i j : ℕ} (hij : i ≠ j) {x : Fin n}
    (hxi : x ∈ blockFin n a i) (hxj : x ∈ blockFin n a j) : False :=
  Finset.disjoint_left.mp (blockFin_disjoint hij) hxi hxj

theorem card_blockFin {n a i : ℕ} (hi : (i + 1) * a ≤ n) : (blockFin n a i).card = a := by
  let f : Fin a → Fin n := fun t ↦ ⟨i * a + t.val, by
    have ht := t.isLt; have hmul : (i + 1) * a = i * a + a := by ring
    omega⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    ext; have hval := congrArg Fin.val h; dsimp only [f] at hval; omega
  have heq : blockFin n a i = Finset.univ.image f := by
    ext x; simp only [mem_blockFin, Finset.mem_image, Finset.mem_univ, true_and]
    have hmul : (i + 1) * a = i * a + a := by ring
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨x.val - i * a, by omega⟩, by ext; dsimp only [f]; omega⟩, ?_⟩
    rintro ⟨t, rfl⟩; have ht := t.isLt; dsimp only [f]; omega
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- `blockCount a σ i j` is the number $X_{ij}$ of positions in block `i` that `σ` maps into
block `j`. -/
def blockCount {n : ℕ} (a : ℕ) (σ : Equiv.Perm (Fin n)) (i j : ℕ) : ℕ :=
  #((blockFin n a i).filter fun x ↦ σ x ∈ blockFin n a j)

theorem blockCount_def {n : ℕ} (a : ℕ) (σ : Equiv.Perm (Fin n)) (i j : ℕ) :
    blockCount a σ i j = #((blockFin n a i).filter fun x ↦ σ x ∈ blockFin n a j) := rfl

theorem blockCount_inv {n : ℕ} (a : ℕ) (σ : Equiv.Perm (Fin n)) (i j : ℕ) :
    blockCount a σ⁻¹ j i = blockCount a σ i j := by
  simp only [blockCount_def]
  refine Finset.card_bij (fun x _ ↦ σ⁻¹ x) (fun x hx ↦ by
      simp only [Finset.mem_filter, mem_blockFin] at hx ⊢; exact ⟨hx.2, by simpa using hx.1⟩)
    (fun _ _ _ _ h ↦ σ⁻¹.injective h) ?_
  intro y hy; simp only [Finset.mem_filter] at hy
  exact ⟨σ y, Finset.mem_filter.mpr ⟨by simpa using hy.2, by simpa using hy.1⟩, by simp⟩

/-- Edge set of the $q \times q$ auxiliary bipartite graph $B$: `(i, j) ∈ bipEdges a q r σ` iff
`r ≤ blockCount a σ i.val j.val`. -/
def bipEdges {n : ℕ} (a q r : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin q × Fin q) :=
  Finset.univ.filter fun e : Fin q × Fin q ↦ r ≤ blockCount a σ e.1.val e.2.val

theorem bipEdges_def {n : ℕ} (a q r : ℕ) (σ : Equiv.Perm (Fin n)) :
    bipEdges a q r σ =
      Finset.univ.filter fun e : Fin q × Fin q ↦ r ≤ blockCount a σ e.1.val e.2.val := rfl

@[simp, grind =]
theorem mem_bipEdges {n : ℕ} {a q r : ℕ} {σ : Equiv.Perm (Fin n)} {e : Fin q × Fin q} :
    e ∈ bipEdges a q r σ ↔ r ≤ blockCount a σ e.1.val e.2.val := by simp [bipEdges_def]

theorem mem_bipEdges_inv {n : ℕ} {a q r : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin q} :
    (j, i) ∈ bipEdges a q r σ⁻¹ ↔ (i, j) ∈ bipEdges a q r σ := by
  simp [mem_bipEdges, blockCount_inv]

/-- `IsBipMatching E M` holds if `M` is a matching in the bipartite edge set `E`. -/
def IsBipMatching {q : ℕ} (E M : Finset (Fin q × Fin q)) : Prop :=
  M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

theorem isBipMatching_def {q : ℕ} (E M : Finset (Fin q × Fin q)) :
    IsBipMatching E M ↔
      M ⊆ E ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := Iff.rfl

theorem isBipMatching_empty {q : ℕ} (E : Finset (Fin q × Fin q)) : IsBipMatching E ∅ :=
  ⟨Finset.empty_subset E, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Matching number $\nu(E)$ of a bipartite edge set `E : Finset (Fin q × Fin q)`. -/
noncomputable def bipMatchingNum {q : ℕ} (E : Finset (Fin q × Fin q)) : ℕ :=
  by classical exact (E.powerset.filter (IsBipMatching E)).sup Finset.card

theorem bipMatchingNum_def {q : ℕ} (E : Finset (Fin q × Fin q)) :
    bipMatchingNum E =
      by classical exact (E.powerset.filter (IsBipMatching E)).sup Finset.card := rfl

theorem card_le_bipMatchingNum {q : ℕ} {E M : Finset (Fin q × Fin q)}
    (hM : IsBipMatching E M) : M.card ≤ bipMatchingNum E := by
  classical
  rw [bipMatchingNum_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩)

theorem exists_isBipMatching_card_eq {q : ℕ} (E : Finset (Fin q × Fin q)) :
    ∃ M : Finset (Fin q × Fin q), IsBipMatching E M ∧ M.card = bipMatchingNum E := by
  classical
  have hne : (E.powerset.filter (IsBipMatching E)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, isBipMatching_empty E⟩⟩
  obtain ⟨M, hmem, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨M, (Finset.mem_filter.mp hmem).2, by rw [bipMatchingNum_def, hsup]⟩

theorem bipMatchingNum_mono {q : ℕ} {E₁ E₂ : Finset (Fin q × Fin q)} (h : E₁ ⊆ E₂) :
    bipMatchingNum E₁ ≤ bipMatchingNum E₂ := by
  obtain ⟨M, hM, hcard⟩ := exists_isBipMatching_card_eq E₁
  rw [← hcard]; exact card_le_bipMatchingNum ⟨hM.1.trans h, hM.2⟩

/-- A matching `M` of size `M.card` in `bipEdges a q r σ` induces `r`-twins of length `M.card`
in `σ`. -/
theorem containsRTwins_of_isBipMatching {n a q r : ℕ} {σ : Equiv.Perm (Fin n)}
    {M : Finset (Fin q × Fin q)} (hM : IsBipMatching (bipEdges a q r σ) M) :
    ContainsRTwins (⇑σ) r M.card := by
  classical
  let I : Finset (Fin q) := M.image Prod.fst
  have hI_card : I.card = M.card := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦
    by_contra fun hne ↦ (hM.2 e₁ he₁ e₂ he₂ hne).1 heq
  let idx : Fin M.card ↪o Fin q := I.orderEmbOfFin hI_card
  have hex : ∀ t : Fin M.card, ∃ e ∈ M, e.1 = idx t := fun t ↦
    Finset.mem_image.mp (I.orderEmbOfFin_mem hI_card t)
  let edge : Fin M.card → Fin q × Fin q := fun t ↦ Classical.choose (hex t)
  have hedge_mem : ∀ t, edge t ∈ M := fun t ↦ (Classical.choose_spec (hex t)).1
  have hedge_fst : ∀ t, (edge t).1 = idx t := fun t ↦ (Classical.choose_spec (hex t)).2
  have hedge_snd_inj : Function.Injective (fun t ↦ (edge t).2) := fun t₁ t₂ heq ↦
    by_contra fun hne ↦ (hM.2 _ (hedge_mem t₁) _ (hedge_mem t₂) (fun h ↦ by
      have hfst : (edge t₁).1 ≠ (edge t₂).1 := by
        rw [hedge_fst, hedge_fst]; exact idx.injective.ne hne
      exact hfst (congrArg Prod.fst h))).2 heq
  have hpick : ∀ t : Fin M.card, ∃ S : Finset (Fin n),
      S ⊆ (blockFin n a (edge t).1.val).filter (fun x ↦ σ x ∈ blockFin n a (edge t).2.val) ∧
      S.card = r := fun t ↦ by
    have hmem := hM.1 (hedge_mem t); rw [mem_bipEdges, blockCount_def] at hmem
    exact Finset.exists_subset_card_eq hmem
  let S : Fin M.card → Finset (Fin n) := fun t ↦ Classical.choose (hpick t)
  have hS_sub : ∀ t, S t ⊆ (blockFin n a (edge t).1.val).filter
      (fun x ↦ σ x ∈ blockFin n a (edge t).2.val) := fun t ↦ (Classical.choose_spec (hpick t)).1
  have hS_card : ∀ t, (S t).card = r := fun t ↦ (Classical.choose_spec (hpick t)).2
  let sEmb : Fin M.card → (Fin r ↪o Fin n) := fun t ↦ (S t).orderEmbOfFin (hS_card t)
  have hs_fst : ∀ t u, sEmb t u ∈ blockFin n a (edge t).1.val := fun t u ↦
    (Finset.mem_filter.mp (hS_sub t ((S t).orderEmbOfFin_mem (hS_card t) u))).1
  have hs_snd : ∀ t u, σ (sEmb t u) ∈ blockFin n a (edge t).2.val := fun t u ↦
    (Finset.mem_filter.mp (hS_sub t ((S t).orderEmbOfFin_mem (hS_card t) u))).2
  let e : Fin r → (Fin M.card ↪o Fin n) := fun u ↦
    OrderEmbedding.ofStrictMono (fun t ↦ sEmb t u) fun t₁ t₂ hlt ↦
      blockFin_lt_of_lt (by rw [hedge_fst, hedge_fst]; exact idx.strictMono hlt)
        (hs_fst t₁ u) (hs_fst t₂ u)
  refine ⟨e, fun u₁ u₂ hu ↦ ?_, fun u₁ u₂ t₁ t₂ ↦ ?_⟩
  · dsimp only; rw [Set.disjoint_left]; rintro x ⟨t₁, rfl⟩ ⟨t₂, ht₂⟩
    change sEmb t₂ u₂ = sEmb t₁ u₁ at ht₂; by_cases ht : t₁ = t₂
    · subst ht; exact hu ((sEmb t₁).injective ht₂.symm)
    · have hne : (edge t₁).1.val ≠ (edge t₂).1.val := by
        rw [hedge_fst, hedge_fst]; exact fun h ↦ ht (idx.injective (Fin.ext h))
      exact blockFin_notMem_of_ne hne (hs_fst t₁ u₁) (ht₂ ▸ hs_fst t₂ u₂)
  · change σ (sEmb t₁ u₁) < σ (sEmb t₂ u₁) ↔ σ (sEmb t₁ u₂) < σ (sEmb t₂ u₂)
    by_cases ht : t₁ = t₂
    · subst ht; simp
    · have hne : (edge t₁).2.val ≠ (edge t₂).2.val := fun h ↦ ht (hedge_snd_inj (Fin.ext h))
      rw [blockFin_lt_iff hne (hs_snd t₁ u₁) (hs_snd t₂ u₁),
        blockFin_lt_iff hne (hs_snd t₁ u₂) (hs_snd t₂ u₂)]

/-- Matching number of the block bipartite graph bounds `twinLength σ r` from below. -/
theorem bipMatchingNum_le_twinLength {n a q r : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin n)) :
    bipMatchingNum (bipEdges a q r σ) ≤ twinLength σ r := by
  obtain ⟨M, hM, hcard⟩ := exists_isBipMatching_card_eq (bipEdges a q r σ)
  rw [← hcard, le_twinLength_iff hr]; exact containsRTwins_of_isBipMatching hM

private lemma card_filter_block_pair_le_one {n a q : ℕ} (S : Finset (Fin q × Fin q))
    (x y : Fin n) :
    #(S.filter fun e ↦ x ∈ blockFin n a e.1.val ∧ y ∈ blockFin n a e.2.val) ≤ 1 := by
  rw [Finset.card_le_one]; intro e₁ he₁ e₂ he₂
  rcases (Finset.mem_filter.mp he₁).2 with ⟨h1a, h1b⟩
  rcases (Finset.mem_filter.mp he₂).2 with ⟨h2a, h2b⟩
  exact Prod.ext
    (Fin.ext (by_contra fun hne ↦ blockFin_notMem_of_ne hne h1a h2a))
    (Fin.ext (by_contra fun hne ↦ blockFin_notMem_of_ne hne h1b h2b))

private lemma card_sdiff_bipEdges_swap_le {n a q r : ℕ} (σ : Equiv.Perm (Fin n)) (i₀ j₀ : Fin n) :
    #(bipEdges a q r (σ * Equiv.swap i₀ j₀) \ bipEdges a q r σ) ≤ 2 := by
  classical
  set E := bipEdges a q r σ; set E' := bipEdges a q r (σ * Equiv.swap i₀ j₀)
  have hsub : E' \ E ⊆
      (E' \ E).filter (fun e ↦ i₀ ∈ blockFin n a e.1.val ∧ σ j₀ ∈ blockFin n a e.2.val) ∪
      (E' \ E).filter (fun e ↦ j₀ ∈ blockFin n a e.1.val ∧ σ i₀ ∈ blockFin n a e.2.val) := by
    intro e he; rcases Finset.mem_sdiff.mp he with ⟨he', he_not⟩; rw [mem_bipEdges] at he' he_not
    let S := (blockFin n a e.1.val).filter (fun x ↦ σ x ∈ blockFin n a e.2.val)
    let S' := (blockFin n a e.1.val).filter
      (fun x ↦ (σ * Equiv.swap i₀ j₀) x ∈ blockFin n a e.2.val)
    have hnot : ¬ S' ⊆ S := fun hs ↦ by
      have hc := Finset.card_le_card hs
      change blockCount a (σ * Equiv.swap i₀ j₀) e.1.val e.2.val ≤
        blockCount a σ e.1.val e.2.val at hc; omega
    obtain ⟨x, hxS', hxS⟩ := Finset.not_subset.mp hnot
    have hxi := (Finset.mem_filter.mp hxS').1
    have hxs' : σ (Equiv.swap i₀ j₀ x) ∈ blockFin n a e.2.val := (Finset.mem_filter.mp hxS').2
    rcases (by by_contra hne; push Not at hne; exact hxS (Finset.mem_filter.mpr ⟨hxi, by
        rwa [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at hxs'⟩) : x = i₀ ∨ x = j₀) with
      rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hxi, by simpa using hxs'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hxi, by simpa using hxs'⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_filter_block_pair_le_one (E' \ E) i₀ (σ j₀))
      (card_filter_block_pair_le_one (E' \ E) j₀ (σ i₀))))

private lemma bipMatchingNum_swap_le_add_two {n a q r : ℕ}
    (σ : Equiv.Perm (Fin n)) (i₀ j₀ : Fin n) :
    bipMatchingNum (bipEdges a q r (σ * Equiv.swap i₀ j₀)) ≤
      bipMatchingNum (bipEdges a q r σ) + 2 := by
  classical
  set E := bipEdges a q r σ; set E' := bipEdges a q r (σ * Equiv.swap i₀ j₀)
  obtain ⟨M', hM', _⟩ := exists_isBipMatching_card_eq E'; let M := M' ∩ E
  have hM_le := card_le_bipMatchingNum (E := E) (M := M) ⟨Finset.inter_subset_right,
    fun e₁ he₁ e₂ he₂ hne ↦ hM'.2 e₁ (Finset.mem_inter.mp he₁).1 e₂
      (Finset.mem_inter.mp he₂).1 hne⟩
  have hsdiff_le : (M' \ M).card ≤ 2 := (Finset.card_le_card fun e he ↦ by
    rcases Finset.mem_sdiff.mp he with ⟨heM', heM⟩
    exact Finset.mem_sdiff.mpr ⟨hM'.1 heM', fun heE ↦ heM (Finset.mem_inter.mpr ⟨heM', heE⟩)⟩).trans
    (card_sdiff_bipEdges_swap_le (a := a) (q := q) (r := r) σ i₀ j₀)
  have hpart : M'.card = M.card + (M' \ M).card := by
    rw [← Finset.card_sdiff_add_card_inter M' E, add_comm]
    have hs : M' \ E = M' \ M := by ext e; simp only [Finset.mem_sdiff, Finset.mem_inter, M]; tauto
    rw [hs]
  omega

/-- The matching number `σ ↦ bipMatchingNum (bipEdges a q r σ)` is $2$-transposition-Lipschitz. -/
theorem isTranspositionLipschitz_bipMatchingNum {n a q r : ℕ} :
    Equiv.Perm.IsTranspositionLipschitz 2
      (fun σ : Equiv.Perm (Fin n) ↦ (bipMatchingNum (bipEdges a q r σ) : ℝ)) := by
  rw [Equiv.Perm.isTranspositionLipschitz_iff]; intro σ i₀ j₀
  have h1 := bipMatchingNum_swap_le_add_two (a := a) (q := q) (r := r) σ i₀ j₀
  have h2 := bipMatchingNum_swap_le_add_two (a := a) (q := q) (r := r)
    (σ * Equiv.swap i₀ j₀) i₀ j₀
  simp only [mul_assoc, Equiv.swap_mul_self, mul_one] at h2
  rw [abs_le]; constructor <;> linarith [show (bipMatchingNum (bipEdges a q r
    (σ * Equiv.swap i₀ j₀)) : ℝ) ≤ (bipMatchingNum (bipEdges a q r σ) : ℝ) + 2 by exact_mod_cast h1,
    show (bipMatchingNum (bipEdges a q r σ) : ℝ) ≤ (bipMatchingNum (bipEdges a q r
      (σ * Equiv.swap i₀ j₀)) : ℝ) + 2 by exact_mod_cast h2]

/-- Left degree of vertex `i : Fin q` in the bipartite edge set `E`. -/
def leftDeg {q : ℕ} (E : Finset (Fin q × Fin q)) (i : Fin q) : ℕ :=
  #(E.filter fun e ↦ e.1 = i)

theorem leftDeg_def {q : ℕ} (E : Finset (Fin q × Fin q)) (i : Fin q) :
    leftDeg E i = #(E.filter fun e ↦ e.1 = i) := rfl

/-- Right degree of vertex `j : Fin q` in the bipartite edge set `E`. -/
def rightDeg {q : ℕ} (E : Finset (Fin q × Fin q)) (j : Fin q) : ℕ :=
  #(E.filter fun e ↦ e.2 = j)

theorem rightDeg_def {q : ℕ} (E : Finset (Fin q × Fin q)) (j : Fin q) :
    rightDeg E j = #(E.filter fun e ↦ e.2 = j) := rfl

theorem rightDeg_bipEdges_eq_leftDeg_inv {n a q r : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin q) :
    rightDeg (bipEdges a q r σ) j = leftDeg (bipEdges a q r σ⁻¹) j := by
  rw [rightDeg_def, leftDeg_def]
  refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
  · intro e he; rcases Finset.mem_filter.mp he with ⟨h, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_bipEdges_inv.mpr h, rfl⟩
  · intro e he; rcases Finset.mem_filter.mp he with ⟨heE, rfl⟩
    exact ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨mem_bipEdges_inv.mp heE, rfl⟩, Prod.ext rfl rfl⟩

/-- Greedy matching lower bound on bipartite graphs of bounded left and right degree `d`. -/
theorem greedy_bipMatchingNum {q d : ℕ} (E : Finset (Fin q × Fin q))
    (hleft : ∀ i, leftDeg E i ≤ d) (hright : ∀ j, rightDeg E j ≤ d) :
    E.card ≤ 2 * d * bipMatchingNum E := by
  classical
  have aux : ∀ m (E : Finset (Fin q × Fin q)), E.card ≤ m → (∀ i, leftDeg E i ≤ d) →
      (∀ j, rightDeg E j ≤ d) → E.card ≤ 2 * d * bipMatchingNum E := by
    intro m; induction m with
    | zero => intro E hm _ _; rw [Nat.le_zero.mp hm]; exact Nat.zero_le _
    | succ m ih =>
      intro E hm hL hR; by_cases hE_empty : E = ∅
      · subst hE_empty; simp
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE_empty
        let E₁ := E.filter fun e ↦ e.1 ≠ e₀.1 ∧ e.2 ≠ e₀.2
        have hE₁_sub : E₁ ⊆ E := Finset.filter_subset _ _
        have he₀_not : e₀ ∉ E₁ := by simp [E₁]
        have hE₁_lt : E₁.card < E.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hE₁_sub, fun h ↦ by rw [h] at he₀_not; exact he₀_not he₀⟩)
        have hIH := ih E₁ (by omega)
          (fun i ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hE₁_sub)).trans (hL i))
          (fun j ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hE₁_sub)).trans (hR j))
        obtain ⟨M₁, hM₁, hM₁_card⟩ := exists_isBipMatching_card_eq E₁
        have hM : IsBipMatching E (insert e₀ M₁) := by
          refine ⟨Finset.insert_subset_iff.mpr ⟨he₀, hM₁.1.trans hE₁_sub⟩,
            fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
          rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
            rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact absurd rfl hne
          · have hm2 := (Finset.mem_filter.mp (hM₁.1 he₂')).2; exact ⟨hm2.1.symm, hm2.2.symm⟩
          · exact (Finset.mem_filter.mp (hM₁.1 he₁')).2
          · exact hM₁.2 e₁ he₁' e₂ he₂' hne
        have hM_le : bipMatchingNum E₁ + 1 ≤ bipMatchingNum E := by
          rw [← hM₁_card, ← Finset.card_insert_of_notMem (fun h ↦ he₀_not (hM₁.1 h))]
          exact card_le_bipMatchingNum hM
        have hsdiff : E \ E₁ ⊆ E.filter (fun e ↦ e.1 = e₀.1) ∪ E.filter (fun e ↦ e.2 = e₀.2) := by
          intro e he; rcases Finset.mem_sdiff.mp he with ⟨heE, he_not⟩
          simp only [E₁, Finset.mem_filter, not_and] at he_not
          by_cases h1 : e.1 = e₀.1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, h1⟩)
          · by_cases h2 : e.2 = e₀.2
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, h2⟩)
            · exact absurd h2 (he_not heE h1)
        have hsdiff_le : (E \ E₁).card ≤ 2 * d := by
          have h1 := hL e₀.1; have h2 := hR e₀.2; rw [leftDeg_def] at h1; rw [rightDeg_def] at h2
          exact (Finset.card_le_card hsdiff).trans ((Finset.card_union_le _ _).trans (by omega))
        have hE_eq : E.card = E₁.card + (E \ E₁).card := by
          rw [← Finset.card_sdiff_add_card_inter E E₁, Finset.inter_eq_right.mpr hE₁_sub, add_comm]
        calc E.card = E₁.card + (E \ E₁).card := hE_eq
          _ ≤ 2 * d * bipMatchingNum E₁ + 2 * d := add_le_add hIH hsdiff_le
          _ = 2 * d * (bipMatchingNum E₁ + 1) := by ring
          _ ≤ 2 * d * bipMatchingNum E := Nat.mul_le_mul_left (2 * d) hM_le
  exact aux E.card E le_rfl hleft hright

/-- Sum of left degrees over vertices of degree at least `7`. -/
def leftBadSum {q : ℕ} (E : Finset (Fin q × Fin q)) : ℕ :=
  ∑ i : Fin q, if 7 ≤ leftDeg E i then leftDeg E i else 0

theorem leftBadSum_def {q : ℕ} (E : Finset (Fin q × Fin q)) :
    leftBadSum E = ∑ i : Fin q, if 7 ≤ leftDeg E i then leftDeg E i else 0 := rfl

/-- Sum of right degrees over vertices of degree at least `7`. -/
def rightBadSum {q : ℕ} (E : Finset (Fin q × Fin q)) : ℕ :=
  ∑ j : Fin q, if 7 ≤ rightDeg E j then rightDeg E j else 0

theorem rightBadSum_def {q : ℕ} (E : Finset (Fin q × Fin q)) :
    rightBadSum E = ∑ j : Fin q, if 7 ≤ rightDeg E j then rightDeg E j else 0 := rfl

theorem rightBadSum_bipEdges_eq_leftBadSum_inv {n a q r : ℕ} (σ : Equiv.Perm (Fin n)) :
    rightBadSum (bipEdges a q r σ) = leftBadSum (bipEdges a q r σ⁻¹) := by
  simp only [rightBadSum_def, leftBadSum_def, rightDeg_bipEdges_eq_leftDeg_inv]

/-- Subgraph greedy bound after deleting all vertices of degree at least `7`:
`E.card - leftBadSum E - rightBadSum E ≤ 12 * bipMatchingNum E`. -/
theorem bipMatchingNum_ge_sub_badDeg {q : ℕ} (E : Finset (Fin q × Fin q)) :
    (E.card : ℝ) - (leftBadSum E : ℝ) - (rightBadSum E : ℝ) ≤ 12 * (bipMatchingNum E : ℝ) := by
  let E' := E.filter fun e ↦ leftDeg E e.1 ≤ 6 ∧ rightDeg E e.2 ≤ 6
  have hE'_sub : E' ⊆ E := Finset.filter_subset _ _
  have hL' : ∀ i, leftDeg E' i ≤ 6 := fun i ↦ by
    by_cases hi : leftDeg E i ≤ 6
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)).trans hi
    · rw [leftDeg_def, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        simp only [E', Finset.mem_filter] at he; exact hi (he.2 ▸ he.1.2.1))]; exact Nat.zero_le 6
  have hR' : ∀ j, rightDeg E' j ≤ 6 := fun j ↦ by
    by_cases hj : rightDeg E j ≤ 6
    · exact (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)).trans hj
    · rw [rightDeg_def, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        simp only [E', Finset.mem_filter] at he; exact hj (he.2 ▸ he.1.2.2))]; exact Nat.zero_le 6
  have hleft_eq : #(E.filter fun e ↦ 7 ≤ leftDeg E e.1) = leftBadSum E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), leftBadSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 7 ≤ leftDeg E i
    · rw [ite_eq_left hi, leftDeg_def]; congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨he, _⟩, h1⟩ ↦ ⟨he, h1⟩, fun ⟨he, h1⟩ ↦ ⟨⟨he, h1 ▸ hi⟩, h1⟩⟩
    · rw [ite_eq_right (fun h ↦ absurd h hi), Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e he; simp only [Finset.mem_filter] at he; exact hi (he.2 ▸ he.1.2)
  have hright_eq : #(E.filter fun e ↦ 7 ≤ rightDeg E e.2) = rightBadSum E := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), rightBadSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 7 ≤ rightDeg E j
    · rw [ite_eq_left hj, rightDeg_def]; congr 1; ext e; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨he, _⟩, h2⟩ ↦ ⟨he, h2⟩, fun ⟨he, h2⟩ ↦ ⟨⟨he, h2 ▸ hj⟩, h2⟩⟩
    · rw [ite_eq_right (fun h ↦ absurd h hj), Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro e he; simp only [Finset.mem_filter] at he; exact hj (he.2 ▸ he.1.2)
  have hcover : E ⊆ E' ∪ E.filter (fun e ↦ 7 ≤ leftDeg E e.1) ∪
      E.filter (fun e ↦ 7 ≤ rightDeg E e.2) := fun e he ↦ by
    by_cases h1 : leftDeg E e.1 ≤ 6 <;> by_cases h2 : rightDeg E e.2 ≤ 6
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by omega⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by omega⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, by omega⟩))
  have hnat : E.card ≤ 12 * bipMatchingNum E + leftBadSum E + rightBadSum E := by
    have h2 := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [hleft_eq, hright_eq] at h2
    have h3 := (greedy_bipMatchingNum E' hL' hR').trans
      (Nat.mul_le_mul_left 12 (bipMatchingNum_mono hE'_sub)); omega
  linarith [show (E.card : ℝ) ≤ 12 * (bipMatchingNum E : ℝ) + (leftBadSum E : ℝ) +
    (rightBadSum E : ℝ) by exact_mod_cast hnat]

end BlockBipartite

end Papers.arxiv_2107_06974
