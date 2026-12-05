module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_08508.EulerianEGF

/-!
# Lowest Points and Reversal-Concatenation Bijection for Ballot Permutations

This module formalizes lowest-point positions of permutations in $\mathfrak{S}_n$ and the
lowest-point reversal-concatenation bijection decomposing $\mathfrak{S}_n$ into pairs of ballot
permutations for Tongyuan Zhao, Yue Sun, and Feng Zhao, *Refined Eulerian numbers and ballot
permutations* (`arXiv:2102.08508v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.08508».minPrefixHeight`, `Papers.«arxiv-2102.08508».IsLowestPoint`,
  `Papers.«arxiv-2102.08508».minLowestPoint`, `Papers.«arxiv-2102.08508».maxLowestPoint`:
  lowest-point positions of permutations in $\mathfrak{S}_n$.
* `Papers.«arxiv-2102.08508».gluePerm`, `Papers.«arxiv-2102.08508».glueCutIsLeft`,
  `Papers.«arxiv-2102.08508».prefixValSet`, `Papers.«arxiv-2102.08508».leftBallotPart`,
  `Papers.«arxiv-2102.08508».rightBallotPart`: reversal-concatenation gluing and lowest-point
  splitting maps reused in `BallotEnumeration` and `BallotFactorGF`.
* `Papers.«arxiv-2102.08508».eulerianSeq_add_pred_eq_sum_ballotEulerian`: convolution identity
  for $A(n, d) + A(n, d - 1)$ in terms of ballot Eulerian numbers $b(l, k)$.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 3.2, lines 576–587, and
  Section 4, lines 793–796): lowest points and reversal-concatenation decomposition.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_08508

open MvPowerSeries Equiv Equiv.Perm

/-! ### 1. Lowest Points and Reversal-Concatenation Bijection -/

section LowestPoints

/-- Minimum prefix height $\min_{0 \le i < n} h(\sigma_0 \dots \sigma_i)$ for $n \ge 1$. -/
def minPrefixHeight {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) : ℤ :=
  (Finset.univ.image (prefixHeight σ)).min'
    ⟨prefixHeight σ ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem minPrefixHeight_le {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) (k : Fin n) :
    minPrefixHeight hn σ ≤ prefixHeight σ k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- `k : Fin n` is a *lowest point* of `σ` if `prefixHeight σ k = minPrefixHeight hn σ`. -/
def IsLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) (k : Fin n) : Prop :=
  prefixHeight σ k = minPrefixHeight hn σ

theorem isLowestPoint_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) (k : Fin n) :
    IsLowestPoint hn σ k ↔ prefixHeight σ k = minPrefixHeight hn σ := by rfl

private lemma lowestPointFinset_nonempty {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    (Finset.univ.filter fun k : Fin n ↦ prefixHeight σ k = minPrefixHeight hn σ).Nonempty := by
  have hmem := Finset.min'_mem (Finset.univ.image (prefixHeight σ))
    ⟨prefixHeight σ ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩

/-- The minimal (leftmost) lowest point of `σ : Perm (Fin n)` for $n \ge 1$. -/
def minLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) : Fin n :=
  (Finset.univ.filter fun k : Fin n ↦ prefixHeight σ k = minPrefixHeight hn σ).min'
    (lowestPointFinset_nonempty hn σ)

/-- The maximal (rightmost) lowest point of `σ : Perm (Fin n)` for $n \ge 1$. -/
def maxLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) : Fin n :=
  (Finset.univ.filter fun k : Fin n ↦ prefixHeight σ k = minPrefixHeight hn σ).max'
    (lowestPointFinset_nonempty hn σ)

theorem isLowestPoint_minLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    IsLowestPoint hn σ (minLowestPoint hn σ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (lowestPointFinset_nonempty hn σ))).2

theorem isLowestPoint_maxLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    IsLowestPoint hn σ (maxLowestPoint hn σ) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (lowestPointFinset_nonempty hn σ))).2

theorem minLowestPoint_eq_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) (k : Fin n) :
    minLowestPoint hn σ = k ↔
      (∀ i : Fin n, i < k → prefixHeight σ k < prefixHeight σ i) ∧
        (∀ i : Fin n, k ≤ i → prefixHeight σ k ≤ prefixHeight σ i) := by
  have hmem := isLowestPoint_minLowestPoint hn σ
  rw [isLowestPoint_iff] at hmem
  constructor
  · rintro rfl
    refine ⟨fun i hi ↦ lt_of_le_of_ne (hmem ▸ minPrefixHeight_le hn σ i) fun heq ↦ ?_,
      fun i _ ↦ hmem ▸ minPrefixHeight_le hn σ i⟩
    have hle : minLowestPoint hn σ ≤ i :=
      Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm.trans hmem⟩)
    exact not_le_of_gt hi hle
  · rintro ⟨hlt, hle⟩
    have hk : prefixHeight σ k = minPrefixHeight hn σ := by
      refine le_antisymm ?_ (minPrefixHeight_le hn σ k)
      obtain ⟨m, hm⟩ := lowestPointFinset_nonempty hn σ
      rw [← (Finset.mem_filter.mp hm).2]
      exact (lt_or_ge m k).elim (fun h ↦ (hlt m h).le) (hle m)
    have h1 : minLowestPoint hn σ ≤ k :=
      Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    refine le_antisymm h1 ?_
    by_contra hlt'
    have := hlt (minLowestPoint hn σ) (not_le.mp hlt')
    have := minPrefixHeight_le hn σ k
    omega

theorem maxLowestPoint_eq_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) (k : Fin n) :
    maxLowestPoint hn σ = k ↔
      (∀ i : Fin n, i ≤ k → prefixHeight σ k ≤ prefixHeight σ i) ∧
        (∀ i : Fin n, k < i → prefixHeight σ k < prefixHeight σ i) := by
  have hmem := isLowestPoint_maxLowestPoint hn σ
  rw [isLowestPoint_iff] at hmem
  constructor
  · rintro rfl
    refine ⟨fun i _ ↦ hmem ▸ minPrefixHeight_le hn σ i,
      fun i hi ↦ lt_of_le_of_ne (hmem ▸ minPrefixHeight_le hn σ i) fun heq ↦ ?_⟩
    have hle : i ≤ maxLowestPoint hn σ :=
      Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.symm.trans hmem⟩)
    exact not_le_of_gt hi hle
  · rintro ⟨hle, hlt⟩
    have hk : prefixHeight σ k = minPrefixHeight hn σ := by
      refine le_antisymm ?_ (minPrefixHeight_le hn σ k)
      obtain ⟨m, hm⟩ := lowestPointFinset_nonempty hn σ
      rw [← (Finset.mem_filter.mp hm).2]
      exact (le_or_gt m k).elim (hle m) (fun h ↦ (hlt m h).le)
    have h1 : k ≤ maxLowestPoint hn σ :=
      Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    refine le_antisymm ?_ h1
    by_contra hlt'
    have := hlt (maxLowestPoint hn σ) (not_le.mp hlt')
    have := minPrefixHeight_le hn σ k
    omega

/-- Reversal-concatenation gluing of `ρ : Perm (Fin l)` (embedded into `S` and reversed) with
`τ : Perm (Fin (n - l))` (embedded into `Sᶜ`). -/
noncomputable def gluePerm {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) : Perm (Fin n) :=
  have hSc : Sᶜ.card = n - l := by rw [Finset.card_compl, Fintype.card_fin, hS]
  let f : Fin n → Fin n := fun i ↦
    if hi : (i : ℕ) < l then S.orderEmbOfFin hS (ρ ⟨l - 1 - i, by omega⟩)
    else Sᶜ.orderEmbOfFin hSc (τ ⟨(i : ℕ) - l, by omega⟩)
  have hinj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f] at hij
    split_ifs at hij with hi hj hj
    · have := congr_arg Fin.val (ρ.injective ((S.orderEmbOfFin hS).injective hij))
      exact Fin.ext (by simp at this; omega)
    · exact ((Finset.mem_compl.mp (hij ▸ Finset.orderEmbOfFin_mem Sᶜ hSc _))
        (Finset.orderEmbOfFin_mem S hS _)).elim
    · exact ((Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc _))
        (hij.symm ▸ Finset.orderEmbOfFin_mem S hS _)).elim
    · have := congr_arg Fin.val (τ.injective ((Sᶜ.orderEmbOfFin hSc).injective hij))
      exact Fin.ext (by simp at this; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem gluePerm_apply_lt {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) {i : Fin n} (hi : (i : ℕ) < l) :
    gluePerm S hS ρ τ i = S.orderEmbOfFin hS (ρ ⟨l - 1 - i, by omega⟩) := by
  simp [gluePerm, hi]

theorem gluePerm_apply_ge {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) {i : Fin n} (hi : l ≤ (i : ℕ)) :
    gluePerm S hS ρ τ i =
      Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS])
        (τ ⟨(i : ℕ) - l, by omega⟩) := by
  simp [gluePerm, not_lt_of_ge hi]

theorem gluePerm_mem_iff_lt {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) (i : Fin n) :
    gluePerm S hS ρ τ i ∈ S ↔ (i : ℕ) < l := by
  by_cases hi : (i : ℕ) < l
  · rw [gluePerm_apply_lt S hS ρ τ hi]
    exact ⟨fun _ ↦ hi, fun _ ↦ Finset.orderEmbOfFin_mem _ _ _⟩
  · rw [gluePerm_apply_ge S hS ρ τ (not_lt.mp hi)]
    exact ⟨fun h ↦ absurd h (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)),
      fun h ↦ absurd h hi⟩

/-- Cut predicate selecting the `Sum.inl` (`minLowestPoint`) branch of the reversal-concatenation
map: either `l = 0`, or `1 ≤ l < n` with a descent across the cut `σ l < σ (l - 1)`. -/
def glueCutIsLeft {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) : Prop :=
  l = 0 ∨ ∃ (hl1 : 1 ≤ l) (hln : l < n),
    gluePerm S hS ρ τ ⟨l, hln⟩ < gluePerm S hS ρ τ ⟨l - 1, by omega⟩

private lemma prefixHeight_step {n : ℕ} (σ : Perm (Fin n)) (a : ℕ) (ha : a + 1 < n) :
    prefixHeight σ ⟨a + 1, ha⟩ =
      prefixHeight σ ⟨a, by omega⟩ + if σ ⟨a, by omega⟩ < σ ⟨a + 1, ha⟩ then 1 else -1 := by
  rcases n with _ | m
  · omega
  · exact prefixHeight_succ σ ⟨a, by omega⟩

private lemma prefixHeight_zero_val {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    prefixHeight σ ⟨0, hn⟩ = 0 := by
  rcases n with _ | m
  · omega
  · exact prefixHeight_zero σ

private lemma prefixHeight_last_val {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    prefixHeight σ ⟨n - 1, by omega⟩ = permHeight σ := by
  rcases n with _ | m
  · omega
  · exact prefixHeight_last σ

theorem gluePerm_prefixHeight_sub_left {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (hl : l ≤ n) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) {t : ℕ} (ht : t < l) :
    prefixHeight (gluePerm S hS ρ τ) ⟨l - 1 - t, by omega⟩ -
      prefixHeight (gluePerm S hS ρ τ) ⟨l - 1, by omega⟩ = prefixHeight ρ ⟨t, ht⟩ := by
  induction t with
  | zero => rw [prefixHeight_zero_val (by omega)]; simp
  | succ t ih =>
    have hstep_σ := prefixHeight_step (gluePerm S hS ρ τ) (l - 1 - (t + 1)) (by omega)
    have hstep_ρ := prefixHeight_step ρ t ht
    have hidx : (⟨l - 1 - (t + 1) + 1, by omega⟩ : Fin n) = ⟨l - 1 - t, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at hstep_σ
    have hlt_iff : gluePerm S hS ρ τ ⟨l - 1 - (t + 1), by omega⟩ <
        gluePerm S hS ρ τ ⟨l - 1 - t, by omega⟩ ↔ ρ ⟨t + 1, ht⟩ < ρ ⟨t, by omega⟩ := by
      rw [gluePerm_apply_lt S hS ρ τ (by dsimp; omega),
        gluePerm_apply_lt S hS ρ τ (by dsimp; omega), OrderEmbedding.lt_iff_lt]
      have e1 : (⟨l - 1 - (l - 1 - (t + 1)), by omega⟩ : Fin l) = ⟨t + 1, ht⟩ :=
        Fin.ext (by dsimp; omega)
      have e2 : (⟨l - 1 - (l - 1 - t), by omega⟩ : Fin l) = ⟨t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e1, e2]
    have hih := ih (by omega)
    have hne : ρ ⟨t, by omega⟩ ≠ ρ ⟨t + 1, ht⟩ := fun h ↦ by
      have := congr_arg Fin.val (ρ.injective h); simp at this
    by_cases hlt : ρ ⟨t, by omega⟩ < ρ ⟨t + 1, ht⟩
    · simp only [hlt_iff.not.mpr (not_lt_of_gt hlt), ↓reduceIte] at hstep_σ
      simp only [hlt, ↓reduceIte] at hstep_ρ
      omega
    · have hgt : ρ ⟨t + 1, ht⟩ < ρ ⟨t, by omega⟩ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      simp only [hlt_iff.mpr hgt, ↓reduceIte] at hstep_σ
      simp only [hlt, ↓reduceIte] at hstep_ρ
      omega

theorem gluePerm_prefixHeight_sub_right {n l : ℕ} (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) {t : ℕ} (ht : t < n - l) :
    prefixHeight (gluePerm S hS ρ τ) ⟨l + t, by omega⟩ -
      prefixHeight (gluePerm S hS ρ τ) ⟨l, by omega⟩ = prefixHeight τ ⟨t, ht⟩ := by
  induction t with
  | zero => rw [prefixHeight_zero_val (by omega)]; simp
  | succ t ih =>
    have hstep_σ := prefixHeight_step (gluePerm S hS ρ τ) (l + t) (by omega)
    have hstep_τ := prefixHeight_step τ t ht
    have hlt_iff : gluePerm S hS ρ τ ⟨l + t, by omega⟩ <
        gluePerm S hS ρ τ ⟨l + t + 1, by omega⟩ ↔ τ ⟨t, by omega⟩ < τ ⟨t + 1, ht⟩ := by
      rw [gluePerm_apply_ge S hS ρ τ (by dsimp; omega),
        gluePerm_apply_ge S hS ρ τ (by dsimp; omega), OrderEmbedding.lt_iff_lt]
      have e1 : (⟨l + t - l, by omega⟩ : Fin (n - l)) = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
      have e2 : (⟨l + t + 1 - l, by omega⟩ : Fin (n - l)) = ⟨t + 1, ht⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e1, e2]
    have hih := ih (by omega)
    have heq : (⟨l + (t + 1), by omega⟩ : Fin n) = ⟨l + t + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    by_cases hlt : τ ⟨t, by omega⟩ < τ ⟨t + 1, ht⟩
    · simp only [hlt_iff.mpr hlt, ↓reduceIte] at hstep_σ
      simp only [hlt, ↓reduceIte] at hstep_τ
      omega
    · simp only [hlt_iff.not.mpr hlt, ↓reduceIte] at hstep_σ
      simp only [hlt, ↓reduceIte] at hstep_τ
      omega

/-- Unified descent count formula for `gluePerm S hS ρ τ` ($n \ge 1$). -/
theorem gluePerm_descentCount {n l : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) (hS : S.card = l)
    (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) [Decidable (glueCutIsLeft S hS ρ τ)] :
    ((gluePerm S hS ρ τ).descentCount : ℤ) + (if glueCutIsLeft S hS ρ τ then 0 else 1) =
      (τ.descentCount : ℤ) + (l : ℤ) - (ρ.descentCount : ℤ) := by
  have hl : l ≤ n := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n)
  by_cases h0 : l = 0
  · have hcut : glueCutIsLeft S hS ρ τ := Or.inl h0
    simp only [hcut, ↓reduceIte, add_zero]
    have hR := gluePerm_prefixHeight_sub_right S hS ρ τ (t := n - 1) (by omega)
    have h0' : (⟨l, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    have hlast : (⟨l + (n - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hlast_τ : (⟨n - 1, by omega⟩ : Fin (n - l)) = ⟨n - l - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h0', hlast, hlast_τ, prefixHeight_zero_val, prefixHeight_last_val hn,
      prefixHeight_last_val (by omega), permHeight_eq_sub_two_mul_descentCount hn,
      permHeight_eq_sub_two_mul_descentCount (by omega)] at hR
    have hρ0 : ρ.descentCount = 0 := by have := ρ.descentCount_le_pred; omega
    omega
  · by_cases hln : l < n
    · have hL := gluePerm_prefixHeight_sub_left S hS hl ρ τ (t := l - 1) (by omega)
      have hR := gluePerm_prefixHeight_sub_right S hS ρ τ (t := n - l - 1) (by omega)
      have hM := prefixHeight_step (gluePerm S hS ρ τ) (l - 1) (by omega)
      have h0' : (⟨l - 1 - (l - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      have hlast : (⟨l + (n - l - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have heqM : (⟨l - 1 + 1, by omega⟩ : Fin n) = ⟨l, hln⟩ := Fin.ext (by dsimp; omega)
      rw [h0', prefixHeight_zero_val, prefixHeight_last_val (by omega),
        permHeight_eq_sub_two_mul_descentCount (by omega)] at hL
      rw [hlast, prefixHeight_last_val hn, prefixHeight_last_val (by omega),
        permHeight_eq_sub_two_mul_descentCount hn,
        permHeight_eq_sub_two_mul_descentCount (by omega)] at hR
      rw [heqM] at hM
      have hne : gluePerm S hS ρ τ ⟨l - 1, by omega⟩ ≠ gluePerm S hS ρ τ ⟨l, hln⟩ := fun h ↦ by
        have := congr_arg Fin.val ((gluePerm S hS ρ τ).injective h); simp at this; omega
      by_cases hdesc : gluePerm S hS ρ τ ⟨l, hln⟩ < gluePerm S hS ρ τ ⟨l - 1, by omega⟩
      · have hcut : glueCutIsLeft S hS ρ τ := Or.inr ⟨by omega, hln, hdesc⟩
        simp only [hcut, ↓reduceIte, add_zero]
        simp only [not_lt_of_gt hdesc, ↓reduceIte] at hM
        omega
      · have hcut : ¬ glueCutIsLeft S hS ρ τ := fun hc ↦ hc.elim h0 fun ⟨_, _, h⟩ ↦ hdesc h
        simp only [hcut, ↓reduceIte]
        have hasc := lt_of_le_of_ne (not_lt.mp hdesc) hne
        simp only [hasc, ↓reduceIte] at hM
        omega
    · have hcut : ¬ glueCutIsLeft S hS ρ τ := fun hc ↦ hc.elim h0 fun ⟨_, h, _⟩ ↦ hln h
      simp only [hcut, ↓reduceIte]
      have hL := gluePerm_prefixHeight_sub_left S hS hl ρ τ (t := l - 1) (by omega)
      have h0' : (⟨l - 1 - (l - 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      have hlast : (⟨l - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h0', hlast, prefixHeight_zero_val, prefixHeight_last_val hn,
        prefixHeight_last_val (by omega), permHeight_eq_sub_two_mul_descentCount hn,
        permHeight_eq_sub_two_mul_descentCount (by omega)] at hL
      have hτ0 : τ.descentCount = 0 := by have := τ.descentCount_le_pred; omega
      omega

/-- On the `glueCutIsLeft` branch with ballot `ρ, τ`, `minLowestPoint` equals `l`. -/
theorem gluePerm_minLowestPoint_of_left {n l : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n))
    (hS : S.card = l) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) (hρ : IsBallot ρ)
    (hτ : IsBallot τ) (hcut : glueCutIsLeft S hS ρ τ) :
    ∃ hln : l < n, minLowestPoint hn (gluePerm S hS ρ τ) = ⟨l, hln⟩ := by
  have hl : l ≤ n := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hln : l < n := hcut.elim (fun h ↦ by omega) (fun ⟨_, h, _⟩ ↦ h)
  refine ⟨hln, (minLowestPoint_eq_iff hn _ _).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hi_lt : (i : ℕ) < l := hi
    obtain ⟨hl1, _, hdesc⟩ := hcut.resolve_left (by omega)
    have hM := prefixHeight_step (gluePerm S hS ρ τ) (l - 1) (by omega)
    have heqM : (⟨l - 1 + 1, by omega⟩ : Fin n) = ⟨l, hln⟩ := Fin.ext (by dsimp; omega)
    rw [heqM, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hdesc)] at hM
    have hL := gluePerm_prefixHeight_sub_left S hS hl ρ τ (t := l - 1 - (i : ℕ)) (by omega)
    have heq : (⟨l - 1 - (l - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hL
    have h0 := (isBallot_iff ρ).mp hρ ⟨l - 1 - (i : ℕ), by omega⟩
    omega
  · have hi_ge : l ≤ (i : ℕ) := hi
    have hR := gluePerm_prefixHeight_sub_right S hS ρ τ (t := (i : ℕ) - l) (by omega)
    have heq : (⟨l + ((i : ℕ) - l), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hR
    have h0 := (isBallot_iff τ).mp hτ ⟨(i : ℕ) - l, by omega⟩
    omega

/-- On the `¬ glueCutIsLeft` branch with ballot `ρ, τ`, `maxLowestPoint` equals `l - 1`. -/
theorem gluePerm_maxLowestPoint_of_right {n l : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n))
    (hS : S.card = l) (ρ : Perm (Fin l)) (τ : Perm (Fin (n - l))) (hρ : IsBallot ρ)
    (hτ : IsBallot τ) (hcut : ¬ glueCutIsLeft S hS ρ τ) :
    1 ≤ l ∧ ∃ hln1 : l - 1 < n, maxLowestPoint hn (gluePerm S hS ρ τ) = ⟨l - 1, hln1⟩ := by
  have hl : l ≤ n := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n)
  have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun h ↦ hcut (Or.inl h)
  refine ⟨hl1, by omega, (maxLowestPoint_eq_iff hn _ _).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hi_le : (i : ℕ) ≤ l - 1 := hi
    have hL := gluePerm_prefixHeight_sub_left S hS hl ρ τ (t := l - 1 - (i : ℕ)) (by omega)
    have heq : (⟨l - 1 - (l - 1 - (i : ℕ)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hL
    have h0 := (isBallot_iff ρ).mp hρ ⟨l - 1 - (i : ℕ), by omega⟩
    omega
  · have hi_gt : l - 1 < (i : ℕ) := hi
    have hln : l < n := by omega
    have hnot : ¬ gluePerm S hS ρ τ ⟨l, hln⟩ < gluePerm S hS ρ τ ⟨l - 1, by omega⟩ :=
      fun h ↦ hcut (Or.inr ⟨hl1, hln, h⟩)
    have hne : gluePerm S hS ρ τ ⟨l - 1, by omega⟩ ≠ gluePerm S hS ρ τ ⟨l, hln⟩ := fun h ↦ by
      have := congr_arg Fin.val ((gluePerm S hS ρ τ).injective h); simp at this; omega
    have hasc := lt_of_le_of_ne (not_lt.mp hnot) hne
    have hM := prefixHeight_step (gluePerm S hS ρ τ) (l - 1) (by omega)
    have heqM : (⟨l - 1 + 1, by omega⟩ : Fin n) = ⟨l, hln⟩ := Fin.ext (by dsimp; omega)
    rw [heqM, ite_eq_left_iff.mpr fun h ↦ (h hasc).elim] at hM
    have hR := gluePerm_prefixHeight_sub_right S hS ρ τ (t := (i : ℕ) - l) (by omega)
    have heq : (⟨l + ((i : ℕ) - l), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hR
    have h0 := (isBallot_iff τ).mp hτ ⟨(i : ℕ) - l, by omega⟩
    omega

/-- Value set `{σ i | i < l}` of the length-`l` prefix of `σ`. -/
def prefixValSet {n : ℕ} (σ : Perm (Fin n)) (l : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < l).image σ

theorem mem_prefixValSet_iff {n : ℕ} (σ : Perm (Fin n)) (l : ℕ) (x : Fin n) :
    x ∈ prefixValSet σ l ↔ (σ.symm x : ℕ) < l := by
  simp only [prefixValSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ by rw [← hix, symm_apply_apply]; exact hi,
    fun hx ↦ ⟨σ.symm x, hx, apply_symm_apply σ x⟩⟩

theorem card_prefixValSet {n l : ℕ} (σ : Perm (Fin n)) (hl : l ≤ n) :
    (prefixValSet σ l).card = l := by
  rw [prefixValSet, Finset.card_image_of_injective _ σ.injective]
  have heq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < l) =
      Finset.univ.map (Fin.castLEOrderEmb hl).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Fin.coe_castLEOrderEmb]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Standardization of the reversed length-`l` prefix $\sigma_{l-1}\dots\sigma_0$. -/
noncomputable def leftBallotPart {n l : ℕ} (σ : Perm (Fin n)) (hl : l ≤ n) : Perm (Fin l) :=
  let iso := (prefixValSet σ l).orderIsoOfFin (card_prefixValSet σ hl)
  let f : Fin l → Fin l := fun t ↦
    iso.symm ⟨σ ⟨l - 1 - t, by omega⟩,
      (mem_prefixValSet_iff σ l _).mpr (by rw [symm_apply_apply]; simp; omega)⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congr_arg Fin.val (σ.injective (congr_arg Subtype.val (iso.symm.injective hab)))
    exact Fin.ext (by simp at h; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Standardization of the length-`(n - l)` suffix $\sigma_l \dots \sigma_{n-1}$. -/
noncomputable def rightBallotPart {n l : ℕ} (σ : Perm (Fin n)) (hl : l ≤ n) : Perm (Fin (n - l)) :=
  have hSc : (prefixValSet σ l)ᶜ.card = n - l := by
    rw [Finset.card_compl, Fintype.card_fin, card_prefixValSet σ hl]
  let iso := (prefixValSet σ l)ᶜ.orderIsoOfFin hSc
  let f : Fin (n - l) → Fin (n - l) := fun t ↦
    iso.symm ⟨σ ⟨l + t, by omega⟩,
      Finset.mem_compl.mpr fun h ↦ by
        have := (mem_prefixValSet_iff σ l _).mp h; rw [symm_apply_apply] at this; simp at this⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have h := congr_arg Fin.val (σ.injective (congr_arg Subtype.val (iso.symm.injective hab)))
    exact Fin.ext (by simp at h; omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem gluePerm_splitAt {n l : ℕ} (σ : Perm (Fin n)) (hl : l ≤ n) :
    gluePerm (prefixValSet σ l) (card_prefixValSet σ hl)
      (leftBallotPart σ hl) (rightBallotPart σ hl) = σ := by
  ext i
  by_cases hi : (i : ℕ) < l
  · rw [gluePerm_apply_lt _ _ _ _ hi, ← Finset.coe_orderIsoOfFin_apply]
    simp only [leftBallotPart, Equiv.ofBijective_apply, OrderIso.apply_symm_apply]
    exact congr_arg (fun k ↦ (σ k : ℕ)) (Fin.ext (by simp; omega))
  · rw [gluePerm_apply_ge _ _ _ _ (not_lt.mp hi), ← Finset.coe_orderIsoOfFin_apply]
    simp only [rightBallotPart, Equiv.ofBijective_apply, OrderIso.apply_symm_apply]
    exact congr_arg (fun k ↦ (σ k : ℕ)) (Fin.ext (by simp; omega))

theorem gluePerm_inj_same_length {n l : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hS₁ : S₁.card = l) (hS₂ : S₂.card = l)
    {ρ₁ ρ₂ : Perm (Fin l)} {τ₁ τ₂ : Perm (Fin (n - l))}
    (heq : gluePerm S₁ hS₁ ρ₁ τ₁ = gluePerm S₂ hS₂ ρ₂ τ₂) :
    S₁ = S₂ ∧ ρ₁ = ρ₂ ∧ τ₁ = τ₂ := by
  have hS : S₁ = S₂ := by
    ext x
    obtain ⟨i, rfl⟩ := (gluePerm S₁ hS₁ ρ₁ τ₁).surjective x
    rw [gluePerm_mem_iff_lt, heq, gluePerm_mem_iff_lt]
  subst hS
  have hl : l ≤ n := hS₁ ▸ S₁.card_le_univ.trans_eq (Fintype.card_fin n)
  refine ⟨rfl, ?_, ?_⟩
  · ext t
    have h1 := DFunLike.congr_fun heq ⟨l - 1 - t, by omega⟩
    rw [gluePerm_apply_lt S₁ hS₁ ρ₁ τ₁ (by dsimp; omega),
      gluePerm_apply_lt S₁ hS₁ ρ₂ τ₂ (by dsimp; omega)] at h1
    have h2 := (S₁.orderEmbOfFin hS₁).injective h1
    have he : (⟨l - 1 - (l - 1 - (t : ℕ)), by omega⟩ : Fin l) = t := Fin.ext (by dsimp; omega)
    exact congr_arg Fin.val (by simpa [he] using h2)
  · ext t
    have h1 := DFunLike.congr_fun heq ⟨l + t, by omega⟩
    rw [gluePerm_apply_ge S₁ hS₁ ρ₁ τ₁ (by dsimp; omega),
      gluePerm_apply_ge S₁ hS₁ ρ₂ τ₂ (by dsimp; omega)] at h1
    have h2 := (S₁ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS₁])).injective h1
    have he : (⟨l + (t : ℕ) - l, by omega⟩ : Fin (n - l)) = t := Fin.ext (by dsimp; omega)
    exact congr_arg Fin.val (by simpa [he] using h2)

/-- Splitting at `l = minLowestPoint hn σ` produces two ballot permutations and satisfies
`glueCutIsLeft`. -/
theorem splitAt_minLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    let l := (minLowestPoint hn σ : ℕ)
    have hl : l ≤ n := (minLowestPoint hn σ).isLt.le
    IsBallot (leftBallotPart σ hl) ∧ IsBallot (rightBallotPart σ hl) ∧
      glueCutIsLeft (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl) := by
  dsimp only
  set k := minLowestPoint hn σ
  have hl : (k : ℕ) ≤ n := k.isLt.le
  have hglue := gluePerm_splitAt σ hl
  have ⟨hlt_min, hle_min⟩ := (minLowestPoint_eq_iff hn σ k).mp rfl
  have hcut : ∀ hl1 : 1 ≤ (k : ℕ), σ ⟨k, k.isLt⟩ < σ ⟨(k : ℕ) - 1, by omega⟩ := fun hl1 ↦ by
    have hstep := prefixHeight_step σ ((k : ℕ) - 1) (by omega)
    have hlt := hlt_min ⟨(k : ℕ) - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
    have heq1 : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rw [heq1] at hstep
    by_contra hnot
    have hne : σ ⟨(k : ℕ) - 1, by omega⟩ ≠ σ k := fun h ↦ by
      have := congr_arg Fin.val (σ.injective h); simp at this; omega
    have hlt' : σ ⟨(k : ℕ) - 1, by omega⟩ < σ k := lt_of_le_of_ne (not_lt.mp hnot) hne
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt').elim] at hstep
    omega
  refine ⟨(isBallot_iff _).mpr fun t ↦ ?_, (isBallot_iff _).mpr fun t ↦ ?_, ?_⟩
  · have htl := t.isLt
    have hL := gluePerm_prefixHeight_sub_left (prefixValSet σ k) (card_prefixValSet σ hl) hl
      (leftBallotPart σ hl) (rightBallotPart σ hl) htl
    rw [hglue, Fin.eta] at hL
    have hl1 : 1 ≤ (k : ℕ) := by omega
    have hstep := prefixHeight_step σ ((k : ℕ) - 1) (by omega)
    have heq1 : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rw [heq1] at hstep
    have hlt_cut : ¬ σ ⟨(k : ℕ) - 1, by omega⟩ < σ k := not_lt_of_gt (hcut hl1)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt_cut] at hstep
    have := hlt_min ⟨(k : ℕ) - 1 - t, by omega⟩ (by simp [Fin.lt_def]; omega)
    omega
  · have htl := t.isLt
    have hR := gluePerm_prefixHeight_sub_right (prefixValSet σ k) (card_prefixValSet σ hl)
      (leftBallotPart σ hl) (rightBallotPart σ hl) htl
    rw [hglue, Fin.eta, Fin.eta] at hR
    have := hle_min ⟨(k : ℕ) + t, by omega⟩ (by simp [Fin.le_def])
    omega
  · by_cases h0 : (k : ℕ) = 0
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, k.isLt, by rw [hglue]; exact hcut (by omega)⟩

/-- Splitting at `l = maxLowestPoint hn σ + 1` produces two ballot permutations and satisfies
`¬ glueCutIsLeft`. -/
theorem splitAt_maxLowestPoint {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    let l := (maxLowestPoint hn σ : ℕ) + 1
    have hl : l ≤ n := (maxLowestPoint hn σ).isLt
    IsBallot (leftBallotPart σ hl) ∧ IsBallot (rightBallotPart σ hl) ∧
      ¬ glueCutIsLeft (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl) := by
  dsimp only
  set k := maxLowestPoint hn σ
  have hl : (k : ℕ) + 1 ≤ n := k.isLt
  have hglue := gluePerm_splitAt σ hl
  have ⟨hle_max, hlt_max⟩ := (maxLowestPoint_eq_iff hn σ k).mp rfl
  have hcut : ∀ hln : (k : ℕ) + 1 < n, σ k < σ ⟨(k : ℕ) + 1, hln⟩ := fun hln ↦ by
    have hstep := prefixHeight_step σ k hln
    have hlt := hlt_max ⟨(k : ℕ) + 1, hln⟩ (by simp [Fin.lt_def])
    rw [Fin.eta] at hstep
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hstep
    omega
  refine ⟨(isBallot_iff _).mpr fun t ↦ ?_, (isBallot_iff _).mpr fun t ↦ ?_, ?_⟩
  · have htl := t.isLt
    have hL := gluePerm_prefixHeight_sub_left (prefixValSet σ ((k : ℕ) + 1))
      (card_prefixValSet σ hl) hl (leftBallotPart σ hl) (rightBallotPart σ hl) htl
    have heq0 : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp)
    rw [hglue, Fin.eta, heq0] at hL
    have := hle_max ⟨(k : ℕ) + 1 - 1 - t, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
    omega
  · have htl := t.isLt
    have hR := gluePerm_prefixHeight_sub_right (prefixValSet σ ((k : ℕ) + 1))
      (card_prefixValSet σ hl) (leftBallotPart σ hl) (rightBallotPart σ hl) htl
    rw [hglue, Fin.eta] at hR
    have hln : (k : ℕ) + 1 < n := by omega
    have hstep := prefixHeight_step σ k hln
    rw [Fin.eta, ite_eq_left_iff.mpr fun h ↦ (h (hcut hln)).elim] at hstep
    have := hlt_max ⟨(k : ℕ) + 1 + t, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    omega
  · rintro (h0 | ⟨_, hln, hdesc⟩)
    · omega
    · have heq0 : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp)
      rw [hglue, heq0] at hdesc
      exact lt_asymm hdesc (hcut hln)

/-- Unrefined reversal-concatenation convolution identity: for $n \ge 1$ and all $d \in \mathbb{Z}$,
$$
A(n, d) + A(n, d - 1) =
  \sum_{l = 0}^{n} \binom{n}{l} \sum_{k = 0}^{l} b(l, k)\, b(n - l, d - l + k).
$$ -/
theorem eulerianSeq_add_pred_eq_sum_ballotEulerian {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    eulerianSeq n d + eulerianSeq n (d - 1) =
      ∑ l ∈ Finset.range (n + 1), Nat.choose n l *
        ∑ k ∈ Finset.range (l + 1),
          ballotEulerian l k * ballotEulerian ((n : ℤ) - l) (d - l + k) := by
  classical
  have hLHS : ∀ z : ℤ,
      (Finset.univ.filter fun σ : Perm (Fin n) ↦ (σ.descentCount : ℤ) = z).card =
        eulerianSeq n z := fun z ↦ by
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      simp_rw [Nat.cast_inj]
      rw [card_filter_descentCount_eq_eulerianNumber, eulerianSeq_natCast]
    · rw [eulerianSeq_eq_zero_of_lt_zero_right _ (not_le.mp hz), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro σ _; omega
  let RHS := (Finset.range (n + 1)).sigma fun l ↦
    (Finset.powersetCard l (Finset.univ : Finset (Fin n)) ×ˢ
      (ballotPermFinset l ×ˢ ballotPermFinset (n - l))).filter fun p ↦
        (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ)
  have hRHS : RHS.card = ∑ l ∈ Finset.range (n + 1), Nat.choose n l *
      ∑ k ∈ Finset.range (l + 1),
        ballotEulerian l k * ballotEulerian ((n : ℤ) - l) (d - l + k) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hfilt : (Finset.powersetCard l (Finset.univ : Finset (Fin n)) ×ˢ
        (ballotPermFinset l ×ˢ ballotPermFinset (n - l))).filter (fun p ↦
          (p.2.2.descentCount : ℤ) = d - (l : ℤ) + (p.2.1.descentCount : ℤ)) =
        Finset.powersetCard l (Finset.univ : Finset (Fin n)) ×ˢ
          ((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
            (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ)) := by
      ext ⟨S, ρ, τ⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
    rw [hfilt, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hmaps : ∀ q ∈ (ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter
        (fun q ↦ (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ)),
        q.1.descentCount ∈ Finset.range (l + 1) := fun q _ ↦
      Finset.mem_range.mpr (by have := q.1.descentCount_le_pred; omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod : (((ballotPermFinset l ×ˢ ballotPermFinset (n - l)).filter fun q ↦
        (q.2.descentCount : ℤ) = d - (l : ℤ) + (q.1.descentCount : ℤ)).filter fun q ↦
          q.1.descentCount = k) =
        ((ballotPermFinset l).filter fun ρ ↦ ρ.descentCount = k) ×ˢ
          ((ballotPermFinset (n - l)).filter fun τ ↦
            (τ.descentCount : ℤ) = d - (l : ℤ) + (k : ℤ)) := by
      ext ⟨ρ, τ⟩; simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨hρ, hτ⟩, hd⟩, rfl⟩ ↦ ⟨⟨hρ, rfl⟩, ⟨hτ, hd⟩⟩,
        fun ⟨⟨hρ, rfl⟩, ⟨hτ, hd⟩⟩ ↦ ⟨⟨⟨hρ, hτ⟩, hd⟩, rfl⟩⟩
    rw [hprod, Finset.card_product, ballotEulerian_natCast]
    congr 1
    rw [show (n : ℤ) - (l : ℤ) = ((n - l : ℕ) : ℤ) by omega]
    by_cases hz : 0 ≤ d - (l : ℤ) + (k : ℤ)
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, d - (l : ℤ) + (k : ℤ) = (m : ℤ) :=
        ⟨(d - (l : ℤ) + (k : ℤ)).toNat, by omega⟩
      rw [hm, ballotEulerian_natCast]
      congr 1; ext τ; simp [Nat.cast_inj]
    · rw [ballotEulerian_eq_zero_of_lt_zero_right _ (not_le.mp hz), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro τ _; omega
  rw [← hLHS d, ← hLHS (d - 1), ← hRHS, ← Finset.card_disjSum]
  symm
  let φ : (x : Σ l : ℕ, Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) →
      x ∈ RHS → Perm (Fin n) ⊕ Perm (Fin n) := fun ⟨l, S, ρ, τ⟩ hx ↦
    have hS : S.card = l := (Finset.mem_powersetCard.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1).2
    if glueCutIsLeft S hS ρ τ then Sum.inl (gluePerm S hS ρ τ) else Sum.inr (gluePerm S hS ρ τ)
  refine Finset.card_bij φ ?_ ?_ ?_
  · rintro ⟨l, S, ρ, τ⟩ hx
    have hf := Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2
    have hS : S.card = l := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hf.1).1).2
    have hdes := gluePerm_descentCount hn S hS ρ τ
    have hrel : (τ.descentCount : ℤ) = d - (l : ℤ) + (ρ.descentCount : ℤ) := hf.2
    dsimp only [φ]
    split_ifs with hcut
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp only [hcut, ↓reduceIte] at hdes; omega⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp only [hcut, ↓reduceIte] at hdes; omega⟩
  · rintro ⟨l₁, S₁, ρ₁, τ₁⟩ hx₁ ⟨l₂, S₂, ρ₂, τ₂⟩ hx₂ heq
    have hf₁ := Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2
    have hf₂ := Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2
    have hS₁ : S₁.card = l₁ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hf₁.1).1).2
    have hS₂ : S₂.card = l₂ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hf₂.1).1).2
    have hρ₁ :=
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp hf₁.1).2).1
    have hτ₁ :=
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp hf₁.1).2).2
    have hρ₂ :=
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp hf₂.1).2).1
    have hτ₂ :=
      (mem_ballotPermFinset_iff _).mp (Finset.mem_product.mp (Finset.mem_product.mp hf₂.1).2).2
    have hl_eq : l₁ = l₂ ∧ gluePerm S₁ hS₁ ρ₁ τ₁ = gluePerm S₂ hS₂ ρ₂ τ₂ := by
      dsimp only [φ] at heq
      by_cases hc₁ : glueCutIsLeft S₁ hS₁ ρ₁ τ₁ <;> by_cases hc₂ : glueCutIsLeft S₂ hS₂ ρ₂ τ₂
      · simp only [hc₁, hc₂, ↓reduceIte, Sum.inl.injEq] at heq
        obtain ⟨_, hm₁⟩ := gluePerm_minLowestPoint_of_left hn S₁ hS₁ ρ₁ τ₁ hρ₁ hτ₁ hc₁
        obtain ⟨_, hm₂⟩ := gluePerm_minLowestPoint_of_left hn S₂ hS₂ ρ₂ τ₂ hρ₂ hτ₂ hc₂
        rw [heq] at hm₁
        exact ⟨congr_arg Fin.val (hm₁.symm.trans hm₂), heq⟩
      · simp only [hc₁, hc₂, ↓reduceIte] at heq; exact absurd heq (by simp)
      · simp only [hc₁, hc₂, ↓reduceIte] at heq; exact absurd heq (by simp)
      · simp only [hc₁, hc₂, ↓reduceIte, Sum.inr.injEq] at heq
        obtain ⟨hl₁, _, hm₁⟩ := gluePerm_maxLowestPoint_of_right hn S₁ hS₁ ρ₁ τ₁ hρ₁ hτ₁ hc₁
        obtain ⟨hl₂, _, hm₂⟩ := gluePerm_maxLowestPoint_of_right hn S₂ hS₂ ρ₂ τ₂ hρ₂ hτ₂ hc₂
        rw [heq] at hm₁
        have hv := congr_arg Fin.val (hm₁.symm.trans hm₂)
        exact ⟨by dsimp at hv; omega, heq⟩
    rcases hl_eq with ⟨rfl, hσ⟩
    obtain ⟨rfl, rfl, rfl⟩ := gluePerm_inj_same_length hS₁ hS₂ hσ
    rfl
  · rintro (σ | σ) hσ
    · have hdes : (σ.descentCount : ℤ) = d :=
        (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hσ)).2
      let l := (minLowestPoint hn σ : ℕ)
      have hl : l ≤ n := (minLowestPoint hn σ).isLt.le
      obtain ⟨hρ, hτ, hcut⟩ := splitAt_minLowestPoint hn σ
      have hglue := gluePerm_splitAt σ hl
      have hdc := gluePerm_descentCount hn (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl)
      rw [hglue, ite_eq_left_iff.mpr fun h ↦ (h hcut).elim, add_zero] at hdc
      have hmem : (⟨l, prefixValSet σ l, leftBallotPart σ hl, rightBallotPart σ hl⟩ :
          Σ l : ℕ, Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) ∈ RHS := by
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
          Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          card_prefixValSet σ hl⟩, Finset.mem_product.mpr
          ⟨(mem_ballotPermFinset_iff _).mpr hρ, (mem_ballotPermFinset_iff _).mpr hτ⟩⟩
      exact ⟨_, hmem, by dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hcut).elim, hglue]⟩
    · have hdes : (σ.descentCount : ℤ) = d - 1 :=
        (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hσ)).2
      let l := (maxLowestPoint hn σ : ℕ) + 1
      have hl : l ≤ n := (maxLowestPoint hn σ).isLt
      obtain ⟨hρ, hτ, hcut⟩ := splitAt_maxLowestPoint hn σ
      have hglue := gluePerm_splitAt σ hl
      have hdc := gluePerm_descentCount hn (prefixValSet σ l) (card_prefixValSet σ hl)
        (leftBallotPart σ hl) (rightBallotPart σ hl)
      rw [hglue, ite_eq_right_iff.mpr fun h ↦ absurd h hcut] at hdc
      have hmem : (⟨l, prefixValSet σ l, leftBallotPart σ hl, rightBallotPart σ hl⟩ :
          Σ l : ℕ, Finset (Fin n) × Perm (Fin l) × Perm (Fin (n - l))) ∈ RHS := by
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
          Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          card_prefixValSet σ hl⟩, Finset.mem_product.mpr
          ⟨(mem_ballotPermFinset_iff _).mpr hρ, (mem_ballotPermFinset_iff _).mpr hτ⟩⟩
      exact ⟨_, hmem, by dsimp only [φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcut, hglue]⟩

end LowestPoints


end Papers.arxiv_2102_08508

end
