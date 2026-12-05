module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.FindConflict
public import Papers.arxiv_2102_07089.Greedy
public import Papers.arxiv_2102_07089.Algorithm1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum Vertex Coloring Algorithm (§4: Algorithm 2, Lemma 6, Theorem 5)

This module formalizes Section 4 of Morris–Song (`main.tex:548–615`): Algorithm 2 (`Quantum-Color`),
Lemma 6 (`lemma:lemma 6`), and Theorem 5 (`theorem:theorem 5`).

Algorithm 2 colors vertices sequentially using amplified `Find-Conflict` (`findConflictAmplifiedPMF`
from `FindConflict.lean`, which runs `Cslib.Quantum.orStage` inside `runAdjQuantum` and measures via
`Cslib.Quantum.measure`) restricted to "small" color classes of size at most `⌊2n / (ε Δ)⌋`.
Theorem 5 combines Algorithm 2 (for `Δ ≥ n^{1/3} / ε`) with deterministic greedy coloring
(`findDegreesComp` and `greedyColorWithDegsComp` from `Greedy.lean`, for `Δ < n^{1/3} / ε`) to
achieve `O(ε⁻¹ n^{4/3} (log₂ n + 1)²)` total queries with high probability `1 - n⁻ᵏ`.

## Main definitions

* `Papers.arxiv_2102_07089.colorClassBefore`, `Papers.arxiv_2102_07089.smallColors`:
  prefix color classes and the finset of small colors (`|χ(c)| ≤ M`).
* `Papers.arxiv_2102_07089.quantumColorVertexPMF`,
  `Papers.arxiv_2102_07089.quantumColorPrefixPMF`,
  `Papers.arxiv_2102_07089.quantumColorPMF`: hybrid quantum-classical distribution of Algorithm 2
  (`Quantum-Color`), tracking both the output coloring and the exact number of quantum
  adjacency-matrix queries executed.
* `Papers.arxiv_2102_07089.theorem5HybridPMF`: combined hybrid algorithm of Theorem 5 switching
  at threshold `Δ = n^{1/3} / ε` between `greedyColorWithDegsComp` and `quantumColorPMF`.

## Main results

* `Papers.arxiv_2102_07089.card_small_and_valid_ge`: at every step, at least an `ε / 4` fraction
  of small colors are valid (for every `L ≥ (1 + ε) Δ` and `0 < ε ≤ 1`).
* `Papers.arxiv_2102_07089.lemma6_quantumColor`: Lemma 6 (`lemma:lemma 6`, `main.tex:574–613`) —
  Algorithm 2 uses at most `360 (k + 2)(k + 6) ε^{-3/2} (log₂ n + 1)² √(n³ / Δ)` quantum
  adjacency-matrix queries and outputs a valid `L`-coloring with probability at least `1 - 1 / n^k`.
* `Papers.arxiv_2102_07089.theorem5_quantumColor`: Theorem 5 (`theorem:theorem 5`,
  `main.tex:548–615`) — the combined hybrid algorithm uses at most
  `362 (k + 2)(k + 6) ε⁻¹ n^{4/3} (log₂ n + 1)²` total queries (classical neighbor + quantum
  adjacency-matrix) and outputs a valid `L`-coloring with probability at least `1 - 1 / n^k`.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset

/-! ### Part A: Small Color Classes and Density Bound -/

/-- The color class `χ_t(c) = {u : Fin n | u.val < t ∧ col u = c}` before vertex `t`. -/
def colorClassBefore {n L : ℕ} (col : Fin n → Fin L) (t : ℕ) (c : Fin L) : Finset (Fin n) :=
  univ.filter fun u : Fin n => u.val < t ∧ col u = c

/-- The finset of small colors (`|χ_t(c)| ≤ M`) before vertex `t`. -/
def smallColors {n L : ℕ} (col : Fin n → Fin L) (t M : ℕ) : Finset (Fin L) :=
  univ.filter fun c : Fin L => (colorClassBefore col t c).card ≤ M

/-- Sum of `|χ_t(c)|` over all colors `c : Fin L` is at most `n`. -/
private theorem sum_card_colorClassBefore_le {n L : ℕ} (col : Fin n → Fin L) (t : ℕ) :
    ∑ c : Fin L, (colorClassBefore col t c).card ≤ n := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := col)
    (s := univ.filter fun u : Fin n => u.val < t) (t := (univ : Finset (Fin L)))
    (fun _ _ => mem_univ _)
  have hEq : ∑ c : Fin L, (colorClassBefore col t c).card =
      (univ.filter fun u : Fin n => u.val < t).card := by
    rw [hfib]
    refine sum_congr rfl fun c _ => ?_
    simp only [colorClassBefore, filter_filter]
  rw [hEq]
  exact (card_le_card (subset_univ _)).trans (by simp)

/-- **Small-valid color density (`main.tex:595`)**: whenever `0 < ε ≤ 1`, `1 ≤ Δ`,
`G.maxDegree ≤ Δ`, `(1 + ε) Δ ≤ L`, and `M = ⌊2n / (ε Δ)⌋`, `smallColors col v.val M` is nonempty
and at least an `ε / 4` fraction of small colors are valid at `v`. -/
theorem card_small_and_valid_ge {n L Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔpos : 0 < Δ) (hΔ : G.maxDegree ≤ Δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : (1 + ε) * (Δ : ℝ) ≤ (L : ℝ)) (col : Fin n → Fin L) (v : Fin n) :
    let M := Nat.floor (2 * (n : ℝ) / (ε * (Δ : ℝ)))
    let small := smallColors col v.val M
    small.Nonempty ∧
    (ε / 4) * (small.card : ℝ) ≤
      ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := by
  dsimp only
  set M := Nat.floor (2 * (n : ℝ) / (ε * (Δ : ℝ)))
  set small := smallColors col v.val M
  set large := univ.filter fun c : Fin L => M < (colorClassBefore col v.val c).card
  set valid := univ.filter fun c : Fin L => isValidColorAt G col v c
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔpos
  have hLR : (0 : ℝ) < (L : ℝ) := by nlinarith
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ v)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  -- Upper bound on `large.card`: `large.card ≤ ε Δ / 2`.
  have hlarge_le : (large.card : ℝ) ≤ ε * (Δ : ℝ) / 2 := by
    have hgt : ∀ c ∈ large,
        2 * (n : ℝ) / (ε * (Δ : ℝ)) ≤ ((colorClassBefore col v.val c).card : ℝ) := by
      intro c hc
      have hlt : M < (colorClassBefore col v.val c).card := (mem_filter.mp hc).2
      have hM1 : (M : ℝ) + 1 ≤ ((colorClassBefore col v.val c).card : ℝ) := by exact_mod_cast hlt
      have hfl : 2 * (n : ℝ) / (ε * (Δ : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hsum_ge : (large.card : ℝ) * (2 * (n : ℝ) / (ε * (Δ : ℝ))) ≤ (n : ℝ) := by
      calc (large.card : ℝ) * (2 * (n : ℝ) / (ε * (Δ : ℝ)))
          = ∑ _c ∈ large, (2 * (n : ℝ) / (ε * (Δ : ℝ))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ large, ((colorClassBefore col v.val c).card : ℝ) := sum_le_sum hgt
        _ ≤ ∑ c : Fin L, ((colorClassBefore col v.val c).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
        _ ≤ (n : ℝ) := by exact_mod_cast sum_card_colorClassBefore_le col v.val
    have hmul : (large.card : ℝ) * (2 * (n : ℝ)) ≤ (n : ℝ) * (ε * (Δ : ℝ)) := by
      have h1 : (large.card : ℝ) * (2 * (n : ℝ) / (ε * (Δ : ℝ))) =
          (large.card : ℝ) * (2 * (n : ℝ)) / (ε * (Δ : ℝ)) := by ring
      rw [h1, div_le_iff₀ (mul_pos hε0 hΔR)] at hsum_ge
      exact hsum_ge
    nlinarith
  -- Lower bound on `valid.card`: `L - Δ ≤ valid.card`.
  have hvalid_ge : (L : ℝ) - (Δ : ℝ) ≤ (valid.card : ℝ) := by
    let invalid := univ.filter fun c : Fin L => ¬ isValidColorAt G col v c
    have hsub : invalid ⊆ (G.neighborFinset v).image col := by
      intro c hc
      have hne : ¬ ∀ u : Fin n, u.val < v.val → col u = c → ¬ G.Adj u v := (mem_filter.mp hc).2
      push Not at hne
      obtain ⟨u, _, hcu, hadj⟩ := hne
      exact mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm, hcu⟩
    have hinv_le : invalid.card ≤ Δ :=
      (card_le_card hsub).trans (card_image_le.trans (by
        rw [G.card_neighborFinset_eq_degree]; exact (G.degree_le_maxDegree v).trans hΔ))
    have htot : valid.card + invalid.card = L := by
      have hunion : valid ∪ invalid = univ := by
        ext c
        simp only [valid, invalid, mem_union, mem_filter, mem_univ, true_and, iff_true]
        tauto
      have hdisj : Disjoint valid invalid := disjoint_left.mpr fun c h1 h2 =>
        (mem_filter.mp h2).2 (mem_filter.mp h1).2
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have htotR : (valid.card : ℝ) + (invalid.card : ℝ) = (L : ℝ) := by exact_mod_cast htot
    have hinvR : (invalid.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hinv_le
    linarith
  -- `valid ⊆ (small ∩ valid) ∪ large`, so `(small ∩ valid).card ≥ valid.card - large.card`.
  have hsv_ge : (valid.card : ℝ) - (large.card : ℝ) ≤
      ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := by
    have hsub : valid ⊆ (small.filter fun c => isValidColorAt G col v c) ∪ large := by
      intro c hc
      rw [mem_union, mem_filter, mem_filter]
      by_cases hle : (colorClassBefore col v.val c).card ≤ M
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _, hle⟩, (mem_filter.mp hc).2⟩
      · exact Or.inr ⟨mem_univ _, by omega⟩
    have hcard : valid.card ≤ (small.filter fun c => isValidColorAt G col v c).card + large.card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hcardR : (valid.card : ℝ) ≤
        ((small.filter fun c => isValidColorAt G col v c).card : ℝ) + (large.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  -- Combine: `large.card ≤ (L - Δ) / 2`, so `(small ∩ valid).card ≥ (L - Δ) / 2 ≥ (ε / 4) * L`.
  have hsv_half : ((L : ℝ) - (Δ : ℝ)) / 2 ≤
      ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := by
    linarith
  have hratio : (ε / 4) * (L : ℝ) ≤ ((L : ℝ) - (Δ : ℝ)) / 2 := by
    have h1 : (1 + ε) * (Δ : ℝ) ≤ (L : ℝ) := hL
    have h2 : (2 - ε) * (1 + ε) * (Δ : ℝ) ≤ (2 - ε) * (L : ℝ) := by
      have hpos : 0 ≤ 2 - ε := by linarith
      nlinarith
    have h3 : 2 * (Δ : ℝ) ≤ (2 - ε) * (1 + ε) * (Δ : ℝ) := by nlinarith
    linarith
  have hsmall_le_L : (small.card : ℝ) ≤ (L : ℝ) := by
    have : small.card ≤ L := (card_le_card (subset_univ _)).trans (by simp)
    exact_mod_cast this
  have hfinal : (ε / 4) * (small.card : ℝ) ≤
      ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := by
    calc (ε / 4) * (small.card : ℝ) ≤ (ε / 4) * (L : ℝ) := by gcongr
      _ ≤ ((L : ℝ) - (Δ : ℝ)) / 2 := hratio
      _ ≤ ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := hsv_half
  have hne : small.Nonempty := by
    have hpos_sv : (0 : ℝ) < ((small.filter fun c => isValidColorAt G col v c).card : ℝ) := by
      linarith [mul_pos (div_pos hε0 (by norm_num : (0 : ℝ) < 4)) hLR]
    have hcard_pos : 0 < (small.filter fun c => isValidColorAt G col v c).card := by
      exact_mod_cast hpos_sv
    obtain ⟨c, hc⟩ := card_pos.mp hcard_pos
    exact ⟨c, (mem_filter.mp hc).1⟩
  exact ⟨hne, hfinal⟩

/-! ### Part B: Algorithm 2 (`Quantum-Color`) Hybrid Quantum-Classical `PMF` -/

/-- Uniform `PMF` over a nonempty finite set `s : Finset α`. -/
noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ENNReal)⁻¹ else 0) s
    (by
      have hne0 : (s.card : ENNReal) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      have htop : (s.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsum : ∑ a ∈ s, (if a ∈ s then (s.card : ENNReal)⁻¹ else 0) =
          ∑ _a ∈ s, (s.card : ENNReal)⁻¹ :=
        sum_congr rfl fun a ha => by simp [ha]
      rw [hsum, sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hne0 htop])
    (fun a ha => by simp [ha])

private theorem uniformFinsetPMF_apply_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} (ha : a ∈ s) :
    uniformFinsetPMF s hs a = (s.card : ENNReal)⁻¹ := by
  simp [uniformFinsetPMF, ha]

private theorem uniformFinsetPMF_apply_of_notMem {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    uniformFinsetPMF s hs a = 0 := by
  simp [uniformFinsetPMF, ha]

private theorem mem_support_uniformFinsetPMF_iff {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) {a : α} :
    a ∈ (uniformFinsetPMF s hs).support ↔ a ∈ s := by
  rw [PMF.mem_support_iff]
  by_cases ha : a ∈ s
  · rw [uniformFinsetPMF_apply_of_mem hs ha]
    simp [ha, ENNReal.natCast_ne_top]
  · rw [uniformFinsetPMF_apply_of_notMem hs ha]
    simp [ha]

/-- Single-vertex loop of Algorithm 2 (`Quantum-Color`, `main.tex:559–568`) with at most `rem`
small-color trials. Each trial uniformly samples `c ∈ smallColors col v.val M`, runs amplified
`Find-Conflict` (`findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R`, executing `R`
independent quantum `orStage` runs in `runAdjQuantum` measured via `Cslib.Quantum.measure`), and
either accepts `c` or repeats while accumulating exact quantum query counts. -/
noncomputable def quantumColorVertexPMF {n L : ℕ} (G : SimpleGraph (Fin n)) (M R : ℕ)
    (v : Fin n) (col : Fin n → Fin L) : ℕ → PMF (Option (Fin n → Fin L) × ℕ)
  | 0 => PMF.pure (none, 0)
  | rem + 1 =>
    let small := smallColors col v.val M
    if hne : small.Nonempty then
      (uniformFinsetPMF small hne).bind fun c =>
        let S := colorClassBefore col v.val c
        let q := if S.Nonempty then findConflictAmplifiedQueries R S.card else 0
        (findConflictAmplifiedPMF G S v R).bind fun conflict =>
          if conflict then
            (quantumColorVertexPMF G M R v col rem).map fun x => (x.1, q + x.2)
          else
            PMF.pure (some (Function.update col v c), q)
    else
      PMF.pure (none, 0)

/-- Sequential vertex loop of Algorithm 2 (`Quantum-Color`, `main.tex:558–569`) over vertices
`0, ..., t - 1`, allowing up to `K` `Find-Conflict` calls per vertex. -/
noncomputable def quantumColorPrefixPMF {n L : ℕ} (hL : 0 < L) (G : SimpleGraph (Fin n))
    (M R K : ℕ) : ℕ → PMF (Option (Fin n → Fin L) × ℕ)
  | 0 => PMF.pure (some (fun _ => ⟨0, hL⟩), 0)
  | t + 1 =>
    (quantumColorPrefixPMF hL G M R K t).bind fun x =>
      match x.1 with
      | none => PMF.pure (none, x.2)
      | some col =>
        if ht : t < n then
          (quantumColorVertexPMF G M R ⟨t, ht⟩ col K).map fun y => (y.1, x.2 + y.2)
        else
          PMF.pure (some col, x.2)

/-- Full output-and-query distribution of Algorithm 2 (`Quantum-Color`, `main.tex:554–571`),
returning `(coloring, quantumQueriesUsed)` (using the constant fallback coloring if the query
budget is exhausted on some vertex). -/
noncomputable def quantumColorPMF {n L : ℕ} (hL : 0 < L) (G : SimpleGraph (Fin n))
    (M R K : ℕ) : PMF ((Fin n → Fin L) × ℕ) :=
  (quantumColorPrefixPMF hL G M R K n).map fun x => (x.1.getD (fun _ => ⟨0, hL⟩), x.2)

/-! ### Part C: Deterministic Query Budget and Probabilistic Error Bounds -/

/-- Monotonicity of `findConflictAmplifiedQueries R` in the set size. -/
private theorem findConflictAmplifiedQueries_mono (R : ℕ) {a b : ℕ} (hab : a ≤ b) :
    findConflictAmplifiedQueries R a ≤ findConflictAmplifiedQueries R b := by
  rw [findConflictAmplifiedQueries_eq, findConflictAmplifiedQueries_eq]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt hab))

/-- Deterministic worst-case query bound for one vertex in `quantumColorVertexPMF`. -/
private theorem quantumColorVertexPMF_support_queries_le {n L : ℕ} (G : SimpleGraph (Fin n))
    (M R : ℕ) (v : Fin n) (col : Fin n → Fin L) :
    ∀ (rem : ℕ) (x : Option (Fin n → Fin L) × ℕ),
      x ∈ (quantumColorVertexPMF G M R v col rem).support →
      x.2 ≤ rem * findConflictAmplifiedQueries R M
  | 0, x, hx => by
    simp only [quantumColorVertexPMF, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp
  | rem + 1, x, hx => by
    dsimp only [quantumColorVertexPMF] at hx
    split_ifs at hx with hne
    · rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨c, hc_mem, hx⟩ := hx
      rw [mem_support_uniformFinsetPMF_iff] at hc_mem
      have hcard_le : (colorClassBefore col v.val c).card ≤ M := (mem_filter.mp hc_mem).2
      have hq_le : (if (colorClassBefore col v.val c).Nonempty then
          findConflictAmplifiedQueries R (colorClassBefore col v.val c).card else 0) ≤
          findConflictAmplifiedQueries R M := by
        split_ifs
        · exact findConflictAmplifiedQueries_mono R hcard_le
        · exact Nat.zero_le _
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨b, _, hx⟩ := hx
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        calc _ ≤ findConflictAmplifiedQueries R M := hq_le
          _ ≤ (rem + 1) * findConflictAmplifiedQueries R M :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos rem)
      · simp only [↓reduceIte, PMF.mem_support_map_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hy_le := quantumColorVertexPMF_support_queries_le G M R v col rem y hy
        dsimp only
        rw [Nat.succ_mul]
        omega
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp

/-- Deterministic worst-case query bound for `quantumColorPrefixPMF`. -/
private theorem quantumColorPrefixPMF_support_queries_le {n L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin n)) (M R K : ℕ) :
    ∀ (t : ℕ) (x : Option (Fin n → Fin L) × ℕ),
      x ∈ (quantumColorPrefixPMF hL G M R K t).support →
      x.2 ≤ t * (K * findConflictAmplifiedQueries R M)
  | 0, x, hx => by
    simp only [quantumColorPrefixPMF, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp
  | t + 1, x, hx => by
    unfold quantumColorPrefixPMF at hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨prev, hprev, hx⟩ := hx
    have hprev_le := quantumColorPrefixPMF_support_queries_le hL G M R K t prev hprev
    cases h1 : prev.1 with
    | none =>
      rw [h1] at hx
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      dsimp only
      exact hprev_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ t))
    | some col =>
      rw [h1] at hx
      split_ifs at hx with ht
      · rw [PMF.mem_support_map_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hy_le := quantumColorVertexPMF_support_queries_le G M R ⟨t, ht⟩ col K y hy
        dsimp only
        rw [Nat.succ_mul]
        omega
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        dsimp only
        exact hprev_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ t))

/-- Every outcome in the support of `quantumColorPMF` uses at most
`n * K * findConflictAmplifiedQueries R M` quantum adjacency-matrix queries. -/
theorem quantumColorPMF_support_queries_le {n L : ℕ} (hL : 0 < L) (G : SimpleGraph (Fin n))
    (M R K : ℕ) {x : (Fin n → Fin L) × ℕ} (hx : x ∈ (quantumColorPMF hL G M R K).support) :
    x.2 ≤ n * K * findConflictAmplifiedQueries R M := by
  unfold quantumColorPMF at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hle := quantumColorPrefixPMF_support_queries_le hL G M R K n y hy
  simpa only [Nat.mul_assoc] using hle

/-- Helper: outer measure of a `PMF.bind` equals the `tsum` of products. -/
private theorem pmf_toOuterMeasure_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (s : Set β) :
    (p.bind f).toOuterMeasure s = ∑' a : α, p a * (f a).toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply]
  simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  have hfun : ∀ b : β, s.indicator (p.bind f) b = ∑' a : α, p a * s.indicator (f a) b := by
    intro b
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, PMF.bind_apply]
    · simp [Set.indicator_of_notMem hb]
  simp_rw [hfun]
  exact tsum_comm

/-- Helper: outer measure of a `PMF.map` equals the preimage outer measure. -/
private theorem pmf_toOuterMeasure_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  rw [PMF.map, pmf_toOuterMeasure_bind]
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  simp only [Function.comp_apply]
  by_cases ha : f a ∈ s
  · rw [Set.indicator_of_mem (show a ∈ f ⁻¹' s from ha), PMF.toOuterMeasure_pure_apply]
    simp [ha]
  · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' s from ha), PMF.toOuterMeasure_pure_apply]
    simp [ha]

/-- Single-vertex bad-event probability in `quantumColorVertexPMF`: if `small` is nonempty and at
least a `p`-fraction of `small` is valid (`0 ≤ p ≤ 1`), then the probability of failing to assign
a valid color to `v` within `rem` trials is at most `(1 - p)^rem + rem * (9/16)^R`. -/
private theorem quantumColorVertexPMF_bad_le {n L : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (M R : ℕ) (v : Fin n) (col : Fin n → Fin L)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hne : (smallColors col v.val M).Nonempty)
    (hdens : p * ((smallColors col v.val M).card : ℝ) ≤
      (((smallColors col v.val M).filter fun c => isValidColorAt G col v c).card : ℝ)) :
    ∀ rem : ℕ,
      (quantumColorVertexPMF G M R v col rem).toOuterMeasure
        {x | ¬ ∃ c : Fin L, x.1 = some (Function.update col v c) ∧ isValidColorAt G col v c} ≤
      ENNReal.ofReal ((1 - p) ^ rem) + (rem : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)
  | 0 => by
    unfold quantumColorVertexPMF
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | rem + 1 => by
    let bad : Set (Option (Fin n → Fin L) × ℕ) :=
      {x | ¬ ∃ c : Fin L, x.1 = some (Function.update col v c) ∧ isValidColorAt G col v c}
    let small := smallColors col v.val M
    let validSmall := small.filter fun c => isValidColorAt G col v c
    let invalidSmall := small.filter fun c => ¬ isValidColorAt G col v c
    change (quantumColorVertexPMF G M R v col (rem + 1)).toOuterMeasure bad ≤ _
    dsimp only [quantumColorVertexPMF]
    split_ifs
    rw [pmf_toOuterMeasure_bind]
    have hsum_small : ∑' c : Fin L,
        uniformFinsetPMF small hne c *
          ((findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R).bind fun conflict =>
            if conflict then
              (quantumColorVertexPMF G M R v col rem).map fun x =>
                (x.1, (if (colorClassBefore col v.val c).Nonempty then
                  findConflictAmplifiedQueries R (colorClassBefore col v.val c).card else 0) + x.2)
            else PMF.pure (some (Function.update col v c),
              if (colorClassBefore col v.val c).Nonempty then
                findConflictAmplifiedQueries R
                  (colorClassBefore col v.val c).card else 0)).toOuterMeasure
            bad =
        ∑ c ∈ small, (small.card : ENNReal)⁻¹ *
          ((findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R).bind fun conflict =>
            if conflict then
              (quantumColorVertexPMF G M R v col rem).map fun x =>
                (x.1, (if (colorClassBefore col v.val c).Nonempty then
                  findConflictAmplifiedQueries R (colorClassBefore col v.val c).card else 0) + x.2)
            else PMF.pure (some (Function.update col v c),
              if (colorClassBefore col v.val c).Nonempty then
                findConflictAmplifiedQueries R
                  (colorClassBefore col v.val c).card else 0)).toOuterMeasure
            bad := by
      rw [tsum_eq_sum (s := small)]
      · refine sum_congr rfl fun c hc => ?_
        rw [uniformFinsetPMF_apply_of_mem hne hc]
      · intro c hc
        rw [uniformFinsetPMF_apply_of_notMem hne hc, zero_mul]
    rw [hsum_small]
    -- Split `small = validSmall ∪ invalidSmall`.
    have hterm_le : ∀ c ∈ small,
        ((findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R).bind fun conflict =>
          if conflict then
            (quantumColorVertexPMF G M R v col rem).map fun x =>
              (x.1, (if (colorClassBefore col v.val c).Nonempty then
                findConflictAmplifiedQueries R (colorClassBefore col v.val c).card else 0) + x.2)
          else PMF.pure (some (Function.update col v c),
            if (colorClassBefore col v.val c).Nonempty then
              findConflictAmplifiedQueries R
                (colorClassBefore col v.val c).card else 0)).toOuterMeasure
          bad ≤
        if isValidColorAt G col v c then 0
        else ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
          (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad := by
      intro c _
      rw [pmf_toOuterMeasure_bind, tsum_fintype, Fintype.sum_bool]
      have hspec := findConflictAmplifiedPMF_spec G (colorClassBefore col v.val c) v R
      have hmap_bad : ((quantumColorVertexPMF G M R v col rem).map fun x =>
          (x.1, (if (colorClassBefore col v.val c).Nonempty then
            findConflictAmplifiedQueries R
              (colorClassBefore col v.val c).card else 0) + x.2)).toOuterMeasure
          bad = (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad := by
        rw [pmf_toOuterMeasure_map]
        rfl
      by_cases hval : isValidColorAt G col v c
      · simp only [↓reduceIte, Bool.false_eq_true]
        have hno : ¬ ∃ u ∈ colorClassBefore col v.val c, G.Adj u v := by
          rintro ⟨u, hu, hadj⟩
          simp only [colorClassBefore, mem_filter, mem_univ, true_and] at hu
          exact hval u hu.1 hu.2 hadj
        have htrue0 : findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R true = 0 :=
          hspec.1 hno
        have hpure0 : (PMF.pure (some (Function.update col v c),
            if (colorClassBefore col v.val c).Nonempty then
              findConflictAmplifiedQueries R
                (colorClassBefore col v.val c).card else 0)).toOuterMeasure
            bad = 0 := by
          rw [PMF.toOuterMeasure_pure_apply]
          have hnot : (some (Function.update col v c),
              if (colorClassBefore col v.val c).Nonempty then
                findConflictAmplifiedQueries R
                  (colorClassBefore col v.val c).card else 0) ∉ bad := by
            simp only [bad, Set.mem_ofPred_eq, not_not]
            exact ⟨c, rfl, hval⟩
          simp [hnot]
        simp [htrue0, hpure0]
      · simp only [hval, ↓reduceIte, Bool.false_eq_true, hmap_bad]
        have hex : ∃ u ∈ colorClassBefore col v.val c, G.Adj u v := by
          have hne' : ¬ ∀ u : Fin n, u.val < v.val → col u = c → ¬ G.Adj u v := hval
          push Not at hne'
          obtain ⟨u, hlt, hcu, hadj⟩ := hne'
          exact ⟨u, mem_filter.mpr ⟨mem_univ _, hlt, hcu⟩, hadj⟩
        have hfalse_le := hspec.2 hex
        have htrue_le : findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R true ≤ 1 :=
          PMF.coe_le_one _ _
        have hpure_le : (PMF.pure (some (Function.update col v c),
            if (colorClassBefore col v.val c).Nonempty then
              findConflictAmplifiedQueries R
                (colorClassBefore col v.val c).card else 0)).toOuterMeasure
            bad ≤ 1 := by
          rw [PMF.toOuterMeasure_pure_apply]
          split_ifs <;> simp
        calc findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R true *
                (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad +
              findConflictAmplifiedPMF G (colorClassBefore col v.val c) v R false *
                (PMF.pure _).toOuterMeasure bad
            ≤ 1 * (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad +
              ENNReal.ofReal ((9 / 16 : ℝ) ^ R) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_right htrue_le zero_le)
                (mul_le_mul' hfalse_le hpure_le)
          _ = ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
              (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad := by
              rw [one_mul, mul_one, add_comm]
    have hih := quantumColorVertexPMF_bad_le G M R v col hp0 hp1 hne hdens rem
    have hinv_ratio : (invalidSmall.card : ENNReal) / (small.card : ENNReal) ≤
        ENNReal.ofReal (1 - p) := by
      have htot : validSmall.card + invalidSmall.card = small.card := by
        have hun : validSmall ∪ invalidSmall = small := by
          ext c; simp only [validSmall, invalidSmall, mem_union, mem_filter]; tauto
        have hdisj : Disjoint validSmall invalidSmall := disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp h2).2 (mem_filter.mp h1).2
        rw [← card_union_of_disjoint hdisj, hun]
      have hspos : (0 : ℝ) < (small.card : ℝ) := by exact_mod_cast hne.card_pos
      have hinvR : (invalidSmall.card : ℝ) / (small.card : ℝ) ≤ 1 - p := by
        rw [div_le_iff₀ hspos]
        have htotR : (validSmall.card : ℝ) + (invalidSmall.card : ℝ) = (small.card : ℝ) := by
          exact_mod_cast htot
        linarith [hdens]
      have hcast : (invalidSmall.card : ENNReal) / (small.card : ENNReal) =
          ENNReal.ofReal ((invalidSmall.card : ℝ) / (small.card : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hspos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [hcast]
      exact ENNReal.ofReal_le_ofReal hinvR
    calc ∑ c ∈ small, (small.card : ENNReal)⁻¹ * _
        ≤ ∑ c ∈ small, (small.card : ENNReal)⁻¹ *
            (if isValidColorAt G col v c then 0
             else ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
               (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) :=
          sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hterm_le c hc) zero_le
      _ = (small.card : ENNReal)⁻¹ * ∑ c ∈ small,
            (if isValidColorAt G col v c then 0
             else ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
               (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) := by
          rw [← mul_sum]
      _ = ((invalidSmall.card : ENNReal) / (small.card : ENNReal)) *
            (ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
              (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) := by
          have hsum_ite : (∑ c ∈ small,
              if isValidColorAt G col v c then (0 : ENNReal)
              else ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
                (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) =
              (invalidSmall.card : ENNReal) *
                (ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
                  (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) := by
            have : ∑ c ∈ small, (if isValidColorAt G col v c then (0 : ENNReal)
                else ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
                  (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) =
                ∑ _c ∈ invalidSmall, (ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
                  (quantumColorVertexPMF G M R v col rem).toOuterMeasure bad) := by
              rw [sum_filter]
              refine sum_congr rfl fun c _ => ?_
              split_ifs <;> rfl
            rw [this, sum_const, nsmul_eq_mul]
          rw [hsum_ite, ← mul_assoc, mul_comm (small.card : ENNReal)⁻¹, ← div_eq_mul_inv]
      _ ≤ ENNReal.ofReal (1 - p) *
            (ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
              (ENNReal.ofReal ((1 - p) ^ rem) +
                (rem : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R))) :=
          mul_le_mul' hinv_ratio (add_le_add le_rfl hih)
      _ ≤ ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 - p) ^ rem) +
            1 * (ENNReal.ofReal ((9 / 16 : ℝ) ^ R) +
              (rem : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)) := by
          have h1p : ENNReal.ofReal (1 - p) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
          rw [mul_add, mul_add, add_left_comm, ← mul_add]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1p zero_le)
      _ = ENNReal.ofReal ((1 - p) ^ (rem + 1)) +
            ((rem + 1 : ℕ) : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R) := by
          rw [← ENNReal.ofReal_mul (by linarith), pow_succ', one_mul, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul, add_comm (ENNReal.ofReal ((9 / 16 : ℝ) ^ R))]

/-- Inductive prefix validity bound for `quantumColorPrefixPMF`: the probability that the first `t`
vertices fail to be validly colored is at most `t * ((1 - ε / 4)^K + K * (9 / 16)^R)`. -/
private theorem quantumColorPrefixPMF_bad_le {n L Δ : ℕ} (hLpos : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔpos : 0 < Δ) (hΔ : G.maxDegree ≤ Δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : (1 + ε) * (Δ : ℝ) ≤ (L : ℝ)) (R K : ℕ) :
    let M := Nat.floor (2 * (n : ℝ) / (ε * (Δ : ℝ)))
    ∀ t : ℕ, t ≤ n →
      (quantumColorPrefixPMF hLpos G M R K t).toOuterMeasure
        {x | ¬ ∃ col : Fin n → Fin L, x.1 = some col ∧
          ∀ a b : Fin n, a.val < t → b.val < t → G.Adj a b → col a ≠ col b} ≤
      (t : ENNReal) *
        (ENNReal.ofReal ((1 - ε / 4) ^ K) + (K : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)) := by
  intro M t
  induction t with
  | zero =>
    intro _
    unfold quantumColorPrefixPMF
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | succ t ih =>
    intro ht
    have htltn : t < n := by omega
    let goodPrev : Set (Option (Fin n → Fin L) × ℕ) :=
      {x | ∃ col : Fin n → Fin L, x.1 = some col ∧
        ∀ a b : Fin n, a.val < t → b.val < t → G.Adj a b → col a ≠ col b}
    let badNext : Set (Option (Fin n → Fin L) × ℕ) :=
      {x | ¬ ∃ col : Fin n → Fin L, x.1 = some col ∧
        ∀ a b : Fin n, a.val < t + 1 → b.val < t + 1 → G.Adj a b → col a ≠ col b}
    let stepErr : ENNReal :=
      ENNReal.ofReal ((1 - ε / 4) ^ K) + (K : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)
    change (quantumColorPrefixPMF hLpos G M R K (t + 1)).toOuterMeasure badNext ≤ _
    unfold quantumColorPrefixPMF
    rw [pmf_toOuterMeasure_bind]
    let step (x : Option (Fin n → Fin L) × ℕ) : PMF (Option (Fin n → Fin L) × ℕ) :=
      match x.1 with
      | none => PMF.pure (none, x.2)
      | some col =>
        if ht' : t < n then
          (quantumColorVertexPMF G M R ⟨t, ht'⟩ col K).map fun y => (y.1, x.2 + y.2)
        else PMF.pure (some col, x.2)
    have hterm : ∀ x : Option (Fin n → Fin L) × ℕ,
        quantumColorPrefixPMF hLpos G M R K t x * (step x).toOuterMeasure badNext ≤
          (goodPrevᶜ).indicator (quantumColorPrefixPMF hLpos G M R K t) x +
            quantumColorPrefixPMF hLpos G M R K t x * stepErr := by
      intro x
      by_cases hx : x ∈ goodPrev
      · obtain ⟨col, hcol, hvalid_prev⟩ := hx
        have hstep_eq : (step x).toOuterMeasure badNext =
            (quantumColorVertexPMF G M R ⟨t, htltn⟩ col K).toOuterMeasure
              ((fun y => (y.1, x.2 + y.2)) ⁻¹' badNext) := by
          simp only [step, hcol, htltn, ↓reduceDIte, pmf_toOuterMeasure_map]
        have hsub : ((fun y : Option (Fin n → Fin L) × ℕ => (y.1, x.2 + y.2)) ⁻¹' badNext) ⊆
            {y | ¬ ∃ c : Fin L, y.1 = some (Function.update col ⟨t, htltn⟩ c) ∧
              isValidColorAt G col ⟨t, htltn⟩ c} := by
          intro y hy hgood
          apply hy
          obtain ⟨c, hy1, hvc⟩ := hgood
          refine ⟨Function.update col ⟨t, htltn⟩ c, hy1, fun a b ha hb hadj => ?_⟩
          by_cases hat : a = ⟨t, htltn⟩
          · by_cases hbt : b = ⟨t, htltn⟩
            · subst hat hbt; exact False.elim (G.loopless.irrefl _ hadj)
            · subst hat
              have hblt : b.val < t := by
                have : b.val ≠ t := fun h => hbt (Fin.ext h); omega
              rw [Function.update_self, Function.update_of_ne hbt]
              intro heq; exact hvc b hblt heq.symm hadj.symm
          · by_cases hbt : b = ⟨t, htltn⟩
            · subst hbt
              have halt : a.val < t := by
                have : a.val ≠ t := fun h => hat (Fin.ext h); omega
              rw [Function.update_self, Function.update_of_ne hat]
              intro heq; exact hvc a halt heq hadj
            · have halt : a.val < t := by
                have : a.val ≠ t := fun h => hat (Fin.ext h); omega
              have hblt : b.val < t := by
                have : b.val ≠ t := fun h => hbt (Fin.ext h); omega
              rw [Function.update_of_ne hat, Function.update_of_ne hbt]
              exact hvalid_prev a b halt hblt hadj
        have hdens := card_small_and_valid_ge G hΔpos hΔ hε0 hε1 hL col ⟨t, htltn⟩
        have hle_step : (step x).toOuterMeasure badNext ≤ stepErr := by
          rw [hstep_eq]
          exact ((quantumColorVertexPMF G M R ⟨t, htltn⟩ col K).toOuterMeasure.mono hsub).trans
            (quantumColorVertexPMF_bad_le G M R ⟨t, htltn⟩ col (by linarith) (by linarith)
              hdens.1 hdens.2 K)
        calc quantumColorPrefixPMF hLpos G M R K t x * (step x).toOuterMeasure badNext
            ≤ quantumColorPrefixPMF hLpos G M R K t x * stepErr :=
              mul_le_mul_of_nonneg_left hle_step zero_le
          _ ≤ (goodPrevᶜ).indicator (quantumColorPrefixPMF hLpos G M R K t) x +
              quantumColorPrefixPMF hLpos G M R K t x * stepErr := le_add_self
      · have hmem : x ∈ goodPrevᶜ := hx
        rw [Set.indicator_of_mem hmem]
        have hle1 : (step x).toOuterMeasure badNext ≤ 1 := by
          have huniv : (step x).toOuterMeasure Set.univ = 1 := by
            rw [PMF.toOuterMeasure_apply]; simp [(step x).tsum_coe]
          rw [← huniv]
          exact (step x).toOuterMeasure.mono (Set.subset_univ _)
        calc quantumColorPrefixPMF hLpos G M R K t x * (step x).toOuterMeasure badNext
            ≤ quantumColorPrefixPMF hLpos G M R K t x * 1 :=
              mul_le_mul_of_nonneg_left hle1 zero_le
          _ = quantumColorPrefixPMF hLpos G M R K t x := mul_one _
          _ ≤ quantumColorPrefixPMF hLpos G M R K t x +
              quantumColorPrefixPMF hLpos G M R K t x * stepErr := le_self_add
    calc ∑' x, quantumColorPrefixPMF hLpos G M R K t x * (step x).toOuterMeasure badNext
        ≤ ∑' x, ((goodPrevᶜ).indicator (quantumColorPrefixPMF hLpos G M R K t) x +
            quantumColorPrefixPMF hLpos G M R K t x * stepErr) := tsum_le_tsum hterm
      _ = (∑' x, (goodPrevᶜ).indicator (quantumColorPrefixPMF hLpos G M R K t) x) +
          ∑' x, quantumColorPrefixPMF hLpos G M R K t x * stepErr := tsum_add
      _ = (quantumColorPrefixPMF hLpos G M R K t).toOuterMeasure goodPrevᶜ +
          (∑' x, quantumColorPrefixPMF hLpos G M R K t x) * stepErr := by
          rw [← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ = (quantumColorPrefixPMF hLpos G M R K t).toOuterMeasure goodPrevᶜ + stepErr := by
          rw [(quantumColorPrefixPMF hLpos G M R K t).tsum_coe, one_mul]
      _ ≤ (t : ENNReal) * stepErr + stepErr := add_le_add (ih (by omega)) le_rfl
      _ = ((t + 1 : ℕ) : ENNReal) * stepErr := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- General failure-probability upper bound for `quantumColorPMF`. -/
theorem quantumColorPMF_failure_le {n L Δ : ℕ} (hLpos : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔpos : 0 < Δ) (hΔ : G.maxDegree ≤ Δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : (1 + ε) * (Δ : ℝ) ≤ (L : ℝ)) (R K : ℕ) :
    let M := Nat.floor (2 * (n : ℝ) / (ε * (Δ : ℝ)))
    (quantumColorPMF hLpos G M R K).toOuterMeasure {x | ¬ IsValidColoring G x.1} ≤
      (n : ENNReal) *
        (ENNReal.ofReal ((1 - ε / 4) ^ K) + (K : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)) := by
  dsimp only
  unfold quantumColorPMF
  rw [pmf_toOuterMeasure_map]
  have hsub : ((fun x : Option (Fin n → Fin L) × ℕ => (x.1.getD (fun _ => ⟨0, hLpos⟩), x.2)) ⁻¹'
      {x | ¬ IsValidColoring G x.1}) ⊆
      {x : Option (Fin n → Fin L) × ℕ | ¬ ∃ col : Fin n → Fin L, x.1 = some col ∧
        ∀ a b : Fin n, a.val < n → b.val < n → G.Adj a b → col a ≠ col b} := by
    intro x hx ⟨col, hcol, hval⟩
    apply hx
    simp only [hcol, Option.getD_some]
    exact isValidColoring_iff.mpr fun a b hadj => hval a b a.isLt b.isLt hadj
  exact ((quantumColorPrefixPMF hLpos G _ R K n).toOuterMeasure.mono hsub).trans
    (quantumColorPrefixPMF_bad_le hLpos G hΔpos hΔ hε0 hε1 hL R K n le_rfl)

/-! ### Part D: Lemma 6 (`lemma:lemma 6`, `main.tex:574–613`) -/

/-- Effective `ε' = max ε (1 / n)` used in Lemma 6 / Theorem 5 parameter selection. -/
noncomputable def quantumEffEps (n : ℕ) (ε : ℝ) : ℝ :=
  max ε (1 / (n : ℝ))

/-- Class-size threshold `M = ⌊2n / (ε' Δ)⌋` used by Algorithm 2. -/
noncomputable def quantumClassCap (n Δ : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (2 * (n : ℝ) / (quantumEffEps n ε * (Δ : ℝ)))

/-- Per-vertex trial budget `K = ⌈4 (k + 2) (log₂ n + 1) / ε'⌉` used by Algorithm 2. -/
noncomputable def quantumTrialBudget (n k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (4 * ((k + 2 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) / quantumEffEps n ε)

/-- Number of `Find-Conflict` BBHT98 repetitions `R = 2 ((k + 4) (log₂ n + 1) + (k + 6))`. -/
def quantumConflictReps (n k : ℕ) : ℕ :=
  2 * ((k + 4) * (Nat.log 2 n + 1) + (k + 6))

/-- Helper: `2 ^ (Nat.log 2 n + 1) > n` implies `(1 / 2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 / n`. -/
private theorem half_pow_log_le_inv {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 / (n : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by exact_mod_cast hn) hle

/-- Helper: `Nat.log 2 n + 1 ≤ n` for all `n ≥ 1`. -/
private theorem nat_log_succ_le {n : ℕ} (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have hlt : Nat.log 2 n < n := by
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    exact Nat.log_lt_of_lt_pow (by omega) hpow
  omega

/-- Helper: `G.maxDegree < n` for any simple graph on `Fin n` (`n ≥ 1`). -/
private theorem maxDegree_lt_n {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.maxDegree < n := by
  have hle : G.maxDegree ≤ n - 1 := G.maxDegree_le_of_forall_degree_le (n - 1) fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ univ.erase v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact mem_erase.mpr ⟨fun h => G.loopless.irrefl v (h ▸ hu), mem_univ _⟩
    exact (card_le_card hsub).trans (by simp [card_erase_of_mem])
  omega

/-- **Lemma 6 (`lemma:lemma 6`, `main.tex:574–613`)**: for every `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1`,
and graph `G : SimpleGraph (Fin n)` with `1 ≤ G.maxDegree` and `(1 + ε) G.maxDegree ≤ L`,
Algorithm 2 (`quantumColorPMF`) with `M = quantumClassCap n Δ ε`, `R = quantumConflictReps n k`,
and `K = quantumTrialBudget n k ε`:
1. deterministically makes at most
   `360 * (k + 2) * (k + 6) * ε ^ (-3/2) * (log₂ n + 1)² * √(n³ / Δ)` quantum adjacency-matrix
   queries on every outcome in its support; and
2. returns a valid `L`-coloring with probability at least `1 - 1 / n^k` (failure probability at
   most `1 / n^k`). -/
theorem lemma6_quantumColor {n L k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hLpos : 0 < L)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔpos : 0 < G.maxDegree)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : (1 + ε) * (G.maxDegree : ℝ) ≤ (L : ℝ)) :
    let alg := quantumColorPMF hLpos G (quantumClassCap n G.maxDegree ε)
      (quantumConflictReps n k) (quantumTrialBudget n k ε)
    (∀ x ∈ alg.support,
      (x.2 : ℝ) ≤ 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
        ε ^ (-(3 / 2 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) *
        Real.sqrt ((n : ℝ) ^ 3 / (G.maxDegree : ℝ))) ∧
    alg.toOuterMeasure {x | ¬ IsValidColoring G x.1} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ k) := by
  dsimp only
  set Δ := G.maxDegree
  set ε' := quantumEffEps n ε
  set logN := Nat.log 2 n + 1
  set M := quantumClassCap n Δ ε
  set R := quantumConflictReps n k
  set K := quantumTrialBudget n k ε
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
  have hΔlt : Δ < n := maxDegree_lt_n (by omega) G
  have hΔltR : (Δ : ℝ) < (n : ℝ) := by exact_mod_cast hΔlt
  have hε'_ge : ε ≤ ε' := le_max_left _ _
  have hε'_ge_inv : 1 / (n : ℝ) ≤ ε' := le_max_right _ _
  have hε'0 : 0 < ε' := lt_of_lt_of_le hε0 hε'_ge
  have hε'1 : ε' ≤ 1 := max_le hε1 (by rw [div_le_one hnpos]; linarith)
  have hL_eff : (1 + ε') * (Δ : ℝ) ≤ (L : ℝ) := by
    by_cases hcase : ε ≤ 1 / (n : ℝ)
    · have hε'_eq : ε' = 1 / (n : ℝ) := max_eq_right hcase
      rw [hε'_eq]
      have hΔltL : Δ < L := by
        have : (Δ : ℝ) < (L : ℝ) := by nlinarith
        exact_mod_cast this
      have hΔ1 : (Δ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hΔltL
      have hdiv : (Δ : ℝ) / (n : ℝ) < 1 := (div_lt_one hnpos).mpr hΔltR
      have : (1 + 1 / (n : ℝ)) * (Δ : ℝ) = (Δ : ℝ) + (Δ : ℝ) / (n : ℝ) := by ring
      linarith
    · have hε'_eq : ε' = ε := max_eq_left (le_of_not_ge hcase)
      rwa [hε'_eq]
  have hlogN_ge2 : 2 ≤ logN := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    omega
  have hlogN_le : logN ≤ n := nat_log_succ_le (by omega)
  have hlogN_R : (2 : ℝ) ≤ (logN : ℝ) := by exact_mod_cast hlogN_ge2
  -- Step 1: Deterministic query bound.
  have hK_le : (K : ℝ) ≤ 5 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' := by
    have hceil : (K : ℝ) < 4 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hone_le : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' := by
      rw [le_div_iff₀ hε'0]
      have hk2 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 2 by omega)
      nlinarith
    have hEq : 4 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' +
        ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' =
        5 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' := by ring
    linarith
  have hR_le : (R : ℝ) ≤ 6 * ((k + 6 : ℕ) : ℝ) * (logN : ℝ) := by
    have hRnat : R ≤ 6 * (k + 6) * logN := by
      change 2 * ((k + 4) * logN + (k + 6)) ≤ 6 * (k + 6) * logN
      have h1 : (k + 4) * logN ≤ (k + 6) * logN := Nat.mul_le_mul_right _ (by omega)
      have h2 : k + 6 ≤ (k + 6) * logN := Nat.le_mul_of_pos_right _ (by omega)
      have hmul : 6 * (k + 6) * logN = 6 * ((k + 6) * logN) := by ring
      omega
    exact_mod_cast hRnat
  have hM_sqrt : ((Nat.sqrt M + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))) := by
    have hMle : (M : ℝ) ≤ 2 * (n : ℝ) / (ε' * (Δ : ℝ)) := Nat.floor_le (by positivity)
    have h1 : (Nat.sqrt M : ℝ) ≤ Real.sqrt (2 * (n : ℝ) / (ε' * (Δ : ℝ))) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hMle)
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsplit : Real.sqrt (2 * (n : ℝ) / (ε' * (Δ : ℝ))) =
        Real.sqrt 2 * Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))) := by
      rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
    have hone_le_sq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rw [one_pow, one_le_div (mul_pos hε'0 (by linarith))]
      nlinarith
    push_cast
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / (ε' * (Δ : ℝ)))]
  constructor
  · intro x hx
    have hq_nat := quantumColorPMF_support_queries_le hLpos G M R K hx
    rw [findConflictAmplifiedQueries_eq] at hq_nat
    have hq_R : (x.2 : ℝ) ≤
        (n : ℝ) * (K : ℝ) * (4 * (R : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hq_nat
    have hsq_prod : (n : ℝ) * Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))) =
        Real.sqrt ((n : ℝ) ^ 3 / (Δ : ℝ)) / Real.sqrt ε' := by
      have h1 : (n : ℝ) / (ε' * (Δ : ℝ)) = ((n : ℝ) / (Δ : ℝ)) / ε' := by ring
      rw [h1, Real.sqrt_div (by positivity), mul_div_assoc']
      congr 1
      have hsq_n : (n : ℝ) * Real.sqrt ((n : ℝ) / (Δ : ℝ)) =
          Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (Δ : ℝ)) := by
        rw [Real.sqrt_sq hnpos.le]
      rw [hsq_n, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; ring
    have hpow_eps : (ε' : ℝ)⁻¹ * (Real.sqrt ε')⁻¹ = ε' ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one ε', ← Real.rpow_neg hε'0.le,
        ← Real.rpow_add hε'0]
      norm_num
    have hpow_mono : ε' ^ (-(3 / 2 : ℝ)) ≤ ε ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hε'0.le, Real.rpow_neg hε0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε0 _)
        (Real.rpow_le_rpow hε0.le hε'_ge (by norm_num))
    calc (x.2 : ℝ)
        ≤ (n : ℝ) * (K : ℝ) * (4 * (R : ℝ) * ((Nat.sqrt M + 1 : ℕ) : ℝ)) := hq_R
      _ ≤ (n : ℝ) * (5 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε') *
            (4 * (6 * ((k + 6 : ℕ) : ℝ) * (logN : ℝ)) *
              (3 * Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))))) := by gcongr
      _ = 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ((logN : ℝ) ^ 2) *
            ((ε' : ℝ)⁻¹ * ((n : ℝ) * Real.sqrt ((n : ℝ) / (ε' * (Δ : ℝ))))) := by ring
      _ = 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
            ((ε' : ℝ)⁻¹ * (Real.sqrt ε')⁻¹) * ((logN : ℝ) ^ 2) *
            Real.sqrt ((n : ℝ) ^ 3 / (Δ : ℝ)) := by
          rw [hsq_prod]; ring
      _ = 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
            ε' ^ (-(3 / 2 : ℝ)) * ((logN : ℝ) ^ 2) *
            Real.sqrt ((n : ℝ) ^ 3 / (Δ : ℝ)) := by rw [hpow_eps]
      _ ≤ 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
            ε ^ (-(3 / 2 : ℝ)) * ((logN : ℝ) ^ 2) *
            Real.sqrt ((n : ℝ) ^ 3 / (Δ : ℝ)) := by gcongr
  -- Step 2: Failure probability bound `≤ 1 / n^k`.
  · have hfail := quantumColorPMF_failure_le hLpos G hΔpos le_rfl hε'0 hε'1 hL_eff R K
    -- Bound part 1: `n * (1 - ε'/4)^K ≤ 1 / (2 * n^k)`.
    have hpart1 : (n : ℝ) * (1 - ε' / 4) ^ K ≤ 1 / (2 * (n : ℝ) ^ k) := by
      have h1e : 1 - ε' / 4 ≤ Real.exp (-(ε' / 4)) := by
        linarith [Real.add_one_le_exp (-(ε' / 4))]
      have hpow_exp : (1 - ε' / 4) ^ K ≤ Real.exp (-(ε' / 4) * (K : ℝ)) := by
        calc (1 - ε' / 4) ^ K ≤ (Real.exp (-(ε' / 4))) ^ K :=
              pow_le_pow_left₀ (by linarith) h1e K
          _ = Real.exp ((K : ℝ) * (-(ε' / 4))) := (Real.exp_nat_mul _ K).symm
          _ = Real.exp (-(ε' / 4) * (K : ℝ)) := by ring_nf
      have hK_ge : 4 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' ≤ (K : ℝ) := Nat.le_ceil _
      have hexp_arg : -((k + 2 : ℕ) * logN : ℝ) ≥ -(ε' / 4) * (K : ℝ) := by
        have hmul : 4 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) ≤ (K : ℝ) * ε' :=
          (div_le_iff₀ hε'0).mp hK_ge
        linarith
      have hexp_le_half : Real.exp (-((k + 2 : ℕ) * logN : ℝ)) ≤
          (1 / 2 : ℝ) ^ ((k + 2) * logN) := by
        have he2 : Real.exp (-1) ≤ 1 / 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        calc Real.exp (-((k + 2 : ℕ) * logN : ℝ))
            = Real.exp ((((k + 2) * logN : ℕ) : ℝ) * (-1)) := by push_cast; ring_nf
          _ = (Real.exp (-1)) ^ ((k + 2) * logN) := Real.exp_nat_mul (-1) _
          _ ≤ (1 / 2 : ℝ) ^ ((k + 2) * logN) :=
              pow_le_pow_left₀ (Real.exp_nonneg _) he2 _
      have hhalf_le_n : (1 / 2 : ℝ) ^ ((k + 2) * logN) ≤ (1 / (n : ℝ)) ^ (k + 2) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (half_pow_log_le_inv (by omega)) (k + 2)
      have hfinal1 : (n : ℝ) * (1 / (n : ℝ)) ^ (k + 2) ≤ 1 / (2 * (n : ℝ) ^ k) := by
        rw [one_div_pow, show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
        have hne0 : (n : ℝ) ≠ 0 := hnpos.ne'
        have hEq : (n : ℝ) * (1 / ((n : ℝ) ^ k * (n : ℝ) * (n : ℝ))) =
            1 / ((n : ℝ) * (n : ℝ) ^ k) := by field_simp
        rw [hEq]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hnpos k])
      calc (n : ℝ) * (1 - ε' / 4) ^ K
          ≤ (n : ℝ) * Real.exp (-(ε' / 4) * (K : ℝ)) := by gcongr
        _ ≤ (n : ℝ) * Real.exp (-((k + 2 : ℕ) * logN : ℝ)) := by gcongr
        _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ ((k + 2) * logN) := by gcongr
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) ^ (k + 2) := by gcongr
        _ ≤ 1 / (2 * (n : ℝ) ^ k) := hfinal1
    -- Bound part 2: `n * K * (9/16)^R ≤ 1 / (2 * n^k)`.
    have hpart2 : (n : ℝ) * (K : ℝ) * (9 / 16 : ℝ) ^ R ≤ 1 / (2 * (n : ℝ) ^ k) := by
      have hK_n2 : (K : ℝ) ≤ 5 * ((k + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
        have hinv : (ε' : ℝ)⁻¹ ≤ (n : ℝ) := by
          rw [inv_le_iff_one_le_mul₀ hε'0]
          have := (div_le_iff₀ hnpos).mp hε'_ge_inv
          linarith
        have hlog_le_n : (logN : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlogN_le
        calc (K : ℝ) ≤ 5 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) / ε' := hK_le
          _ = 5 * ((k + 2 : ℕ) : ℝ) * (logN : ℝ) * (ε' : ℝ)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 5 * ((k + 2 : ℕ) : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
          _ = 5 * ((k + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by ring
      have h916 : (9 / 16 : ℝ) ^ R ≤ (1 / 2 : ℝ) ^ ((k + 4) * logN + (k + 6)) := by
        dsimp only [R, quantumConflictReps]
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (9 / 16 : ℝ) ^ 2 ≤ 1 / 2) _
      have hpow_split : (1 / 2 : ℝ) ^ ((k + 4) * logN + (k + 6)) ≤
          (1 / (n : ℝ)) ^ (k + 4) * (1 / 2 : ℝ) ^ (k + 6) := by
        rw [pow_add, mul_comm (k + 4) logN, pow_mul]
        gcongr
        exact half_pow_log_le_inv (by omega)
      have h2pow : 10 * ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 6) := by
        have hnat : 10 * (k + 2) ≤ 2 ^ (k + 6) := by
          have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
          have hpow6 : 2 ^ (k + 6) = 64 * 2 ^ k := by rw [pow_add]; norm_num; ring
          omega
        exact_mod_cast hnat
      have hcoeff : 5 * ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 6) ≤ 1 / 2 := by
        rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hpow_n : (n : ℝ) ^ 3 * (1 / (n : ℝ)) ^ (k + 4) ≤ 1 / (n : ℝ) ^ k := by
        rw [one_div_pow]
        have hne0 : (n : ℝ) ≠ 0 := hnpos.ne'
        have hEq : (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ (k + 4)) = 1 / ((n : ℝ) * (n : ℝ) ^ k) := by
          rw [show k + 4 = k + 1 + 3 by omega, pow_add, pow_succ']
          field_simp
          ring
        rw [hEq]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hnpos k])
      calc (n : ℝ) * (K : ℝ) * (9 / 16 : ℝ) ^ R
          ≤ (n : ℝ) * (5 * ((k + 2 : ℕ) : ℝ) * (n : ℝ) ^ 2) *
              ((1 / (n : ℝ)) ^ (k + 4) * (1 / 2 : ℝ) ^ (k + 6)) := by
            gcongr; exact h916.trans hpow_split
        _ = ((n : ℝ) ^ 3 * (1 / (n : ℝ)) ^ (k + 4)) *
              (5 * ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 6)) := by ring
        _ ≤ (1 / (n : ℝ) ^ k) * (1 / 2) := by gcongr
        _ = 1 / (2 * (n : ℝ) ^ k) := by ring
    -- Combine both parts in `ENNReal`.
    refine hfail.trans ?_
    have hR_eq : (n : ENNReal) *
        (ENNReal.ofReal ((1 - ε' / 4) ^ K) + (K : ENNReal) * ENNReal.ofReal ((9 / 16 : ℝ) ^ R)) =
        ENNReal.ofReal ((n : ℝ) * (1 - ε' / 4) ^ K + (n : ℝ) * (K : ℝ) * (9 / 16 : ℝ) ^ R) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast K,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg K),
        ← ENNReal.ofReal_add (pow_nonneg (by linarith) K) (by positivity),
        ← ENNReal.ofReal_mul hnpos.le]
      congr 1; ring
    rw [hR_eq]
    have hsum_half : 1 / (2 * (n : ℝ) ^ k) + 1 / (2 * (n : ℝ) ^ k) = 1 / (n : ℝ) ^ k := by ring
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Part E: Theorem 5 (`theorem:theorem 5`, `main.tex:548–615`) -/

/-- Combined hybrid quantum-classical coloring algorithm of Theorem 5 (`main.tex:548–615`):
1. Runs deterministic `findDegreesComp` (`≤ n (log₂ n + 1)` classical neighbor queries) to learn
   all vertex degrees and `Δ = G.maxDegree`.
2. If `Δ < n^{1/3} / ε` (including `Δ = 0`), runs deterministic `greedyColorWithDegsComp`
   (`≤ n * Δ` classical neighbor queries, `0` error).
3. If `Δ ≥ n^{1/3} / ε`, runs Algorithm 2 (`quantumColorPMF`, `≤ 360 (k+2)(k+6) ε⁻¹ n^{4/3}
   (log₂ n + 1)²` quantum adjacency-matrix queries, error `≤ 1 / n^k`).

Returns `(coloring, totalQueries)` where `totalQueries` is the sum of classical neighbor queries
and quantum adjacency-matrix queries performed. -/
noncomputable def theorem5HybridPMF {n L : ℕ} (hLpos : 0 < L) (k : ℕ) (ε : ℝ)
    {G : SimpleGraph (Fin n)} (O : GraphOracle G) : PMF ((Fin n → Fin L) × ℕ) :=
  let degs := evalOfOracleComp O (findDegreesComp n)
  let qDeg := costOfOracleComp O (findDegreesComp n)
  let Δ := univ.sup degs
  if (Δ : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) / ε ∨ Δ = 0 then
    PMF.pure
      (evalOfOracleComp O (greedyColorWithDegsComp hLpos degs),
        qDeg + costOfOracleComp O (greedyColorWithDegsComp hLpos degs))
  else
    (quantumColorPMF hLpos G (quantumClassCap n Δ ε) (quantumConflictReps n k)
      (quantumTrialBudget n k ε)).map fun x => (x.1, qDeg + x.2)

/-- **Theorem 5 (`theorem:theorem 5`, `main.tex:548–615`)**: for `n ≥ 2`, `k ≥ 1`, `0 < ε ≤ 1`,
graph `G : SimpleGraph (Fin n)` with oracle `O : GraphOracle G`, and palette size `L ≥ 1` with
`(1 + ε) G.maxDegree ≤ L`, the hybrid quantum-classical algorithm `theorem5HybridPMF`:
1. deterministically makes at most
   `362 * (k + 2) * (k + 6) * ε⁻¹ * n ^ (4/3) * (log₂ n + 1)²` total queries (classical neighbor
   queries + quantum adjacency-matrix queries) on every outcome in its support; and
2. returns a valid `L`-coloring with probability at least `1 - 1 / n^k` (failure probability at
   most `1 / n^k`). -/
theorem theorem5_quantumColor {n L k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hLpos : 0 < L)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (O : GraphOracle G)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hL : (1 + ε) * (G.maxDegree : ℝ) ≤ (L : ℝ)) :
    let alg := theorem5HybridPMF hLpos k ε O
    (∀ x ∈ alg.support,
      (x.2 : ℝ) ≤ 362 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
        ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2)) ∧
    alg.toOuterMeasure {x | ¬ IsValidColoring G x.1} ≤ ENNReal.ofReal (1 / (n : ℝ) ^ k) := by
  dsimp only
  have hdegs : evalOfOracleComp O (findDegreesComp n) = fun v => G.degree v :=
    evalOfOracleComp_findDegreesComp O
  have hqDeg_nat : costOfOracleComp O (findDegreesComp n) ≤ n * (Nat.log 2 n + 1) :=
    costOfOracleComp_findDegreesComp_le O
  have hΔ_eq : univ.sup (evalOfOracleComp O (findDegreesComp n)) = G.maxDegree := by
    rw [hdegs]
    apply le_antisymm
    · exact Finset.sup_le fun v _ => G.degree_le_maxDegree v
    · exact G.maxDegree_le_of_forall_degree_le _ fun v =>
        Finset.le_sup (f := fun v : Fin n => G.degree v) (mem_univ v)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogN1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_pos (Nat.log 2 n))
  have hlogN_sq : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith
  have hn_le_n43 : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hεinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hk_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) := by
    have : 1 ≤ (k + 2) * (k + 6) := by nlinarith
    exact_mod_cast this
  have hqDeg_le : (costOfOracleComp O (findDegreesComp n) : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) *
        (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : (costOfOracleComp O (findDegreesComp n) : ℝ) ≤
        (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast hqDeg_nat
    calc (costOfOracleComp O (findDegreesComp n) : ℝ)
        ≤ 1 * 1 * ((n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by linarith
      _ ≤ (((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ)) * ε⁻¹ *
            ((n : ℝ) ^ (4 / 3 : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) *
            (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by ring
  unfold theorem5HybridPMF
  dsimp only
  split_ifs with hsmall
  · -- Small-degree branch: deterministic greedy coloring.
    have hΔltL : G.maxDegree < L := by
      rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
      · omega
      · have hΔR : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hpos
        have : (G.maxDegree : ℝ) < (L : ℝ) := by nlinarith
        exact_mod_cast this
    constructor
    · intro x hx
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      dsimp only
      rw [Nat.cast_add]
      have hgreedy_nat : costOfOracleComp O
          (greedyColorWithDegsComp hLpos (evalOfOracleComp O (findDegreesComp n))) ≤
          n * G.maxDegree := by
        rw [hdegs]
        exact costOfOracleComp_greedyColorWithDegsComp_le hLpos O hΔltL
      have hgreedy_le : (costOfOracleComp O
          (greedyColorWithDegsComp hLpos (evalOfOracleComp O (findDegreesComp n))) : ℝ) ≤
          ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) *
            (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by
        have hΔ_bound : (G.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / ε := by
          rw [hΔ_eq] at hsmall
          rcases hsmall with hlt | h0
          · exact hlt.le
          · rw [h0, Nat.cast_zero]; positivity
        have hmul_n : (n : ℝ) * (G.maxDegree : ℝ) ≤ ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ) := by
          have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
            calc (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hnpos _ _).symm
              _ = (n : ℝ) ^ (4 / 3 : ℝ) := by norm_num
          calc (n : ℝ) * (G.maxDegree : ℝ)
              ≤ (n : ℝ) * ((n : ℝ) ^ (1 / 3 : ℝ) / ε) := by gcongr
            _ = ε⁻¹ * ((n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
            _ = ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [hpow]
        have h1 : (costOfOracleComp O
            (greedyColorWithDegsComp hLpos (evalOfOracleComp O (findDegreesComp n))) : ℝ) ≤
            (n : ℝ) * (G.maxDegree : ℝ) := by exact_mod_cast hgreedy_nat
        have hlog2_ge1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        calc (costOfOracleComp O
              (greedyColorWithDegsComp hLpos (evalOfOracleComp O (findDegreesComp n))) : ℝ)
            ≤ 1 * (ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ)) * 1 := by linarith
          _ ≤ (((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ)) * (ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ)) *
                (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
          _ = ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) *
                (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by ring
      linarith [show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ *
        ((n : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) by positivity]
    · rw [PMF.toOuterMeasure_pure_apply]
      have hvalid : IsValidColoring G
          (evalOfOracleComp O (greedyColorWithDegsComp hLpos
            (evalOfOracleComp O (findDegreesComp n)))) := by
        rw [hdegs]
        exact isValidColoring_greedyColorWithDegsComp hLpos O hΔltL
      have hnot : (evalOfOracleComp O (greedyColorWithDegsComp hLpos
          (evalOfOracleComp O (findDegreesComp n))),
          costOfOracleComp O (findDegreesComp n) +
            costOfOracleComp O (greedyColorWithDegsComp hLpos
              (evalOfOracleComp O (findDegreesComp n)))) ∉
          {x : (Fin n → Fin L) × ℕ | ¬ IsValidColoring G x.1} := by
        simp [hvalid]
      simp [hnot]
  · -- Large-degree branch: Algorithm 2 (`quantumColorPMF`).
    rw [hΔ_eq] at hsmall ⊢
    push Not at hsmall
    obtain ⟨hΔ_large, hΔ_ne0⟩ := hsmall
    have hΔpos : 0 < G.maxDegree := Nat.pos_of_ne_zero hΔ_ne0
    have hlem6 := lemma6_quantumColor hn hk hLpos G hΔpos hε0 hε1 hL
    constructor
    · intro x hx
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      dsimp only
      rw [Nat.cast_add]
      have hy_le := hlem6.1 y hy
      have hsqrt_le : ε ^ (-(3 / 2 : ℝ)) * Real.sqrt ((n : ℝ) ^ 3 / (G.maxDegree : ℝ)) ≤
          ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ) := by
        have hΔ_posR : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔpos
        have h1 : (n : ℝ) ^ 3 / (G.maxDegree : ℝ) ≤ (n : ℝ) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ) / ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_large
        have h2 : Real.sqrt ((n : ℝ) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ) / ε)) =
            ε ^ (1 / 2 : ℝ) * (n : ℝ) ^ (4 / 3 : ℝ) := by
          have hrhs : (n : ℝ) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ) / ε) =
              ε * (n : ℝ) ^ (8 / 3 : ℝ) := by
            rw [div_div_eq_mul_div, mul_comm ((n : ℝ) ^ 3) ε, mul_div_assoc,
              ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_sub hnpos]
            norm_num
          rw [hrhs, Real.sqrt_mul hε0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hnpos.le]
          norm_num
        have h3 : ε ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ) = ε⁻¹ := by
          rw [← Real.rpow_add hε0]
          norm_num
          exact Real.rpow_neg_one ε
        calc ε ^ (-(3 / 2 : ℝ)) * Real.sqrt ((n : ℝ) ^ 3 / (G.maxDegree : ℝ))
            ≤ ε ^ (-(3 / 2 : ℝ)) * Real.sqrt ((n : ℝ) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ) / ε)) := by
              gcongr
          _ = (ε ^ (-(3 / 2 : ℝ)) * ε ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (4 / 3 : ℝ) := by
              rw [h2]; ring
          _ = ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [h3]
      have hy_43 : (y.2 : ℝ) ≤ 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
          ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by
        calc (y.2 : ℝ)
            ≤ 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
                (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) *
                (ε ^ (-(3 / 2 : ℝ)) * Real.sqrt ((n : ℝ) ^ 3 / (G.maxDegree : ℝ))) := by
              linarith
          _ ≤ 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
                (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) *
                (ε⁻¹ * (n : ℝ) ^ (4 / 3 : ℝ)) := by gcongr
          _ = 360 * ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) *
                ε⁻¹ * ((n : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) := by ring
      linarith [show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 6 : ℕ) : ℝ) * ε⁻¹ *
        ((n : ℝ) ^ (4 / 3 : ℝ)) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 2) by positivity]
    · rw [pmf_toOuterMeasure_map]
      exact hlem6.2

end Papers.arxiv_2102_07089
