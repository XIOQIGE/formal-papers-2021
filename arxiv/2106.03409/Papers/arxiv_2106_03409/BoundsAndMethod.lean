module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03409.PartialOrderingModels
public import Papers.arxiv_2106_03409.AssignmentModels

/-!
# Cross-Model Equivalences, Lower Bounds, and Two-Stage Method

Formalization of Sections 3.5 and 4.1 (plus Section 3.2–3.4 model equivalences) of Olariu and
Frăsinaru (*Improving Lower Bounds for Equitable Chromatic Number*, `arXiv:2106.03409v1`) on
`SimpleGraph` under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2106_03409`)

* **Cross-model equivalences (Sections 3.2–3.4)**: `nonempty_m1pSol_iff_nonempty_m2pSol`,
  `exists_m1Sol_obj_iff_exists_equitablyColorable`,
  `exists_m2Sol_obj_iff_exists_equitablyColorable`,
  `exists_m1Sol_obj_iff_exists_m2Sol_obj`, `m1Sol_and_m2Sol_attain_maxEquitableClassCard`.
* **Lower bounds and Corollary 1 repair (Section 3.5)**: `lemma3_lower_bound`,
  `lemma3_lower_bound_of_maxEquitableClassCard_ub`, `lemma3_lower_bound_of_m1_ub`,
  `lemma3_lower_bound_of_m2_ub`, `lemma3_lower_bound_of_m1_relaxed_ub`,
  `lemma3_lower_bound_of_m2_relaxed_ub`, `corollary1_counterexample_cycleGraph_five`,
  `corollary1_repaired_localization`.
* **Two-stage lower-bounding method (Section 4.1)**: `stage1_default_bounds_non_bipartite`,
  `stage1_updated_lower_bound`, `stage1_updated_lower_bound_of_relaxed`,
  `nonempty_m2Sol_self_bigM_of_le_ceil`, `nonempty_m2Sol_self_bigM_of_equitablyColorable`,
  `exists_equitablyColorable_of_nonempty_m2Sol`, `nonempty_m2Sol_self_bigM_iff`,
  `nonempty_m2Sol_self_bigM_iff_equitablyColorable_of_le`,
  `m2Sol_feasible_four_not_equitablyColorable_four`, `stage2_sequential_lower_bound`,
  `stage2_exact_equitableChromaticNumber_m2p`, `stage2_exact_equitableChromaticNumber_m2`.

## Source correspondence

Corresponds to `tr-template_olariu.tex` (`arXiv:2106.03409v1`):
Sections 3.2–3.4 (`(M1P)` ↔ `(M2P)`, `(M1)` ↔ `(M2)`), Section 3.5 (``, Corollary 1),
and Section 4.1 (two-stage method).

## Formalization notes

* **Section 3.5, Corollary 1**: States that $\beta_{eq}$ belongs to
  $\{\beta \in \mathbb{Z}^* : \lceil n / (\beta - 1) \rceil = \lceil n / \beta_1 \rceil\}$. On $C_5$
  (`cycleGraph 5`), $n = 5$, $\chi_=(C_5) = 3$, and $\beta_1 = \beta_=(C_5) = 2$, yet
  $\lceil 5 / (2 - 1) \rceil = 5 \ne 3 = \lceil 5 / 2 \rceil$
  (`corollary1_counterexample_cycleGraph_five`). Repaired in `corollary1_repaired_localization`.
* **Section 4.1 (`(M2)` at $k = p, M = \lceil n / p \rceil$)**: For $p > \chi_=(G)$, feasibility
  of `(M2)` with $k = p, M = \lceil n / p \rceil$ does not imply `EquitablyColorable p` (on
  $K_{3,3,3}$, $\chi_= = 3$, `(M2)` at $k = 4, M = 3$ is feasible, while `(M2P)` at $p = 4$ is
  infeasible; `m2Sol_feasible_four_not_equitablyColorable_four`). Scanning $p$ sequentially upward
  from $lb_1 \le \chi_=(G)$ (`stage2_exact_equitableChromaticNumber_m2`) still recovers $\chi_=(G)$.
-/

public section

namespace Papers.arxiv_2106_03409

open scoped Finset
open SimpleGraph

/-! ### 1. Cross-Model Equivalences (Sections 3.2–3.4) -/

section ModelsAndBounds

variable {V : Type*} [Fintype V]

/-- Feasibility of `(M1P)` and `(M2P)` are equivalent for every `p ≥ 1` (`Sections 3.2, 3.4`). -/
theorem nonempty_m1pSol_iff_nonempty_m2pSol (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) :
    Nonempty (M1PSol G p hp) ↔ Nonempty (M2PSol G p) :=
  (nonempty_m1pSol_iff_equitablyColorable G p hp).trans
    (nonempty_m2pSol_iff_equitablyColorable hp).symm

private lemma exists_equitablyColorable_ceil_of_nonemptyEquitable [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {c : G.Coloring (Fin k)}
    (hc : c.IsNonemptyEquitable) (hmax : ∀ i : Fin k, #(c.fiber i) ≤ #(c.fiber ⟨0, hk⟩)) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ k ∧ G.EquitablyColorable u ∧
      (#(c.fiber ⟨0, hk⟩) : ℤ) = ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ := by
  classical
  obtain ⟨hle, hpos, c₀, _, hc₀, _, hEq, hsup⟩ := c.exists_equitable_of_isNonemptyEquitable hc
  rw [Fintype.card_fin] at hle
  let u := #(Finset.univ.filter (fun i : Fin k ↦ (c.fiber i).Nonempty))
  have hu1 : 1 ≤ u := hpos ‹Nonempty V›
  have hsup0 : Finset.univ.sup (fun i : Fin k ↦ #(c.fiber i)) = #(c.fiber ⟨0, hk⟩) :=
    le_antisymm (Finset.sup_le fun i _ ↦ hmax i)
      (Finset.le_sup (f := fun i : Fin k ↦ #(c.fiber i)) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  have hcard0 : #(c.fiber ⟨0, hk⟩) = (Fintype.card V + u - 1) / u := by
    rw [← hsup0, hsup, c₀.sup_card_fiber_eq_ceil_div hu1 hc₀]
  exact ⟨u, hu1, hle, hEq, by rw [hcard0, nat_ceil_div_eq_int_ceil_rat hu1]⟩

/-- Characterization of the attainable objective values of `(M1)` under Lemma 2's big-`M`
hypothesis (`Sections 3.3, 3.5`). -/
theorem exists_m1Sol_obj_iff_exists_equitablyColorable [Nonempty V] {G : SimpleGraph V}
    {k k₀ : ℕ} {M : ℤ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀)
    (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (b : ℤ) :
    (∃ sol : M1Sol G k hk M, sol.obj = b) ↔
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ k ∧ G.EquitablyColorable u ∧
        b = ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ := by
  classical
  refine ⟨?_, fun ⟨u, hu1, huk, ⟨c, hc⟩, h⟩ ↦ h ▸ lemma2_m1_bigM_valid hk hk₀ hk₀_le hM hu1 huk hc⟩
  rintro ⟨sol, rfl⟩
  have hmax : ∀ i : Fin k, #(sol.toPartialOrderBaseSol.toColoring.fiber i) ≤
      #(sol.toPartialOrderBaseSol.toColoring.fiber ⟨0, hk⟩) := by
    have hcard := lemma1_colorClass_card sol.toPartialOrderBaseSol
    rintro ⟨_ | m, hm⟩
    · exact le_rfl
    · have h6 := sol.eqN_order6 (m + 1) (Nat.succ_pos m) hm
      have h0 := hcard.1; have h1 := hcard.2 (m + 1) (Nat.succ_pos m) hm
      exact Int.ofNat_le.mp (by linarith)
  obtain ⟨u, hu1, huk, hEq, hb⟩ := exists_equitablyColorable_ceil_of_nonemptyEquitable hk
    sol.toColoring_isNonemptyEquitable hmax
  exact ⟨u, hu1, huk, hEq, sol.obj_eq_card_fiber_zero.trans hb⟩

/-- Characterization of the attainable objective values of `(M2)` under Lemma 2's big-`M`
hypothesis (`Sections 3.4, 3.5`). -/
theorem exists_m2Sol_obj_iff_exists_equitablyColorable [Nonempty V] {G : SimpleGraph V}
    {k k₀ : ℕ} {M : ℤ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀)
    (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (b : ℤ) :
    (∃ sol : M2Sol G k M, sol.obj hk = b) ↔
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ k ∧ G.EquitablyColorable u ∧
        b = ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ := by
  refine ⟨?_, fun ⟨u, hu1, huk, hEq, h⟩ ↦ h ▸ lemma2_m2_bigM_valid hk hu1 huk hk₀ hk₀_le hM hEq⟩
  rintro ⟨sol, rfl⟩
  obtain ⟨hne, hmax⟩ := sol.isNonemptyEquitable_toColoring hk
  obtain ⟨u, hu1, huk, hEq, hb⟩ := exists_equitablyColorable_ceil_of_nonemptyEquitable hk hne hmax
  exact ⟨u, hu1, huk, hEq, (sol.card_fiber_toColoring ⟨0, hk⟩).symm.trans hb⟩

/-- **Equivalence of `(M1)` and `(M2)` objective spectra**: under valid bounds `k₀ ≤ χ_=(G) ≤ k`
and `⌈|V| / k₀⌉ ≤ M`, models `(M1)` and `(M2)` realize the exact same set of integer objective
values (`Sections 3.3–3.5`). -/
theorem exists_m1Sol_obj_iff_exists_m2Sol_obj [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ}
    {M : ℤ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (b : ℤ) :
    (∃ sol : M1Sol G k hk M, sol.obj = b) ↔ (∃ sol : M2Sol G k M, sol.obj hk = b) :=
  (exists_m1Sol_obj_iff_exists_equitablyColorable hk hk₀ hk₀_le hM b).trans
    (exists_m2Sol_obj_iff_exists_equitablyColorable hk hk₀ hk₀_le hM b).symm

/-- Both `(M1)` and `(M2)` are bounded above by `G.maxEquitableClassCard` and attain
`(G.maxEquitableClassCard : ℤ)` when `G.equitableChromaticNumber.toNat ≤ k`. -/
theorem m1Sol_and_m2Sol_attain_maxEquitableClassCard [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ}
    {M : ℤ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k) :
    (∀ sol : M1Sol G k hk M, sol.obj ≤ (G.maxEquitableClassCard : ℤ)) ∧
      (∀ sol : M2Sol G k M, sol.obj hk ≤ (G.maxEquitableClassCard : ℤ)) ∧
      (∃ sol : M1Sol G k hk M, sol.obj = (G.maxEquitableClassCard : ℤ)) ∧
      (∃ sol : M2Sol G k M, sol.obj hk = (G.maxEquitableClassCard : ℤ)) :=
  ⟨fun sol ↦ sol.obj_le_maxEquitableClassCard, fun sol ↦ sol.obj_le_maxEquitableClassCard hk,
    exists_m1Sol_obj_eq_maxEquitableClassCard hk hk₀ hk₀_le hM hχk,
    exists_m2Sol_obj_eq_maxEquitableClassCard hk hχk hk₀ hk₀_le hM⟩

/-! ### 2. Lower Bound for Equitable Chromatic Number (Section 3.5) -/

/-- **Lemma 3 (`\ref{lemma3}`)**: if `β₀ : ℤ` upper-bounds every color-class size across all
equitable colorings of a nonempty finite graph `G`, then `1 ≤ β₀` and
`⌈|V| / β₀⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound [Nonempty V] {G : SimpleGraph V} {β₀ : ℤ}
    (hub : ∀ (p : ℕ) (c : G.Coloring (Fin p)), c.IsEquitable →
      ∀ i : Fin p, (#(c.fiber i) : ℤ) ≤ β₀) :
    1 ≤ β₀ ∧ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) :=
  G.ceil_div_le_equitableChromaticNumber_of_ub hub

/-- **Lemma 3 (`\ref{lemma3}`) via `maxEquitableClassCard`**: any integer upper bound `β₀` on
`β_=(G) = G.maxEquitableClassCard` yields `1 ≤ β₀` and `⌈|V| / β₀⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound_of_maxEquitableClassCard_ub [Nonempty V] {G : SimpleGraph V} {β₀ : ℤ}
    (hβ : (G.maxEquitableClassCard : ℤ) ≤ β₀) :
    1 ≤ β₀ ∧ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) :=
  G.ceil_div_le_equitableChromaticNumber_of_ub fun _ _ hc i ↦
    (Int.ofNat_le.mpr (card_fiber_le_maxEquitableClassCard hc i)).trans hβ

/-- **Lemma 3 (`\ref{lemma3}`) via `(M1)`**: any integer upper bound `β₀` on all feasible
objectives of `(M1)` yields `1 ≤ β₀` and `⌈|V| / β₀⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound_of_m1_ub [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ} {M β₀ : ℤ}
    (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ sol : M1Sol G k hk M, sol.obj ≤ β₀) :
    1 ≤ β₀ ∧ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) := by
  obtain ⟨sol, hobj⟩ := exists_m1Sol_obj_eq_maxEquitableClassCard hk hk₀ hk₀_le hM hχk
  exact lemma3_lower_bound_of_maxEquitableClassCard_ub (hobj ▸ hub sol)

/-- **Lemma 3 (`\ref{lemma3}`) via `(M2)`**: any integer upper bound `β₀` on all feasible
objectives of `(M2)` yields `1 ≤ β₀` and `⌈|V| / β₀⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound_of_m2_ub [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ} {M β₀ : ℤ}
    (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ sol : M2Sol G k M, sol.obj hk ≤ β₀) :
    1 ≤ β₀ ∧ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) := by
  obtain ⟨sol, hobj⟩ := exists_m2Sol_obj_eq_maxEquitableClassCard hk hχk hk₀ hk₀_le hM
  exact lemma3_lower_bound_of_maxEquitableClassCard_ub (hobj ▸ hub sol)

/-- **Lemma 3 (`\ref{lemma3}`) via continuous LP relaxation of `(M1)`**: any rational upper
bound `ub : ℚ` on `M1RelaxedSol` yields `1 ≤ ⌊ub⌋` and `⌈|V| / ⌊ub⌋⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound_of_m1_relaxed_ub [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ} {M : ℤ}
    {ub : ℚ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ r : M1RelaxedSol G k hk (M : ℚ), r.obj ≤ ub) :
    1 ≤ ⌊ub⌋ ∧ ⌈(Fintype.card V : ℚ) / (⌊ub⌋ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) :=
  lemma3_lower_bound_of_m1_ub hk hk₀ hk₀_le hM hχk fun sol ↦ sol.obj_le_floor_of_relaxed_ub hub

/-- **Lemma 3 (`\ref{lemma3}`) via continuous LP relaxation of `(M2)`**: any rational upper
bound `ub : ℚ` on `M2RelaxedSol` yields `1 ≤ ⌊ub⌋` and `⌈|V| / ⌊ub⌋⌉ ≤ χ_=(G)`. -/
theorem lemma3_lower_bound_of_m2_relaxed_ub [Nonempty V] {G : SimpleGraph V} {k k₀ : ℕ} {M : ℤ}
    {ub : ℚ} (hk : 1 ≤ k) (hk₀ : 1 ≤ k₀) (hk₀_le : (k₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hM : ⌈(Fintype.card V : ℚ) / (k₀ : ℚ)⌉ ≤ M) (hχk : G.equitableChromaticNumber.toNat ≤ k)
    (hub : ∀ r : M2RelaxedSol G k (M : ℚ), r.obj hk ≤ ub) :
    1 ≤ ⌊ub⌋ ∧ ⌈(Fintype.card V : ℚ) / (⌊ub⌋ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) :=
  lemma3_lower_bound_of_m2_ub hk hk₀ hk₀_le hM hχk fun sol ↦ sol.obj_le_floor_of_relaxed_ub hk hub

/-- **Counterexample to Corollary 1 (`Section 3.5`)**: on the 5-cycle `cycleGraph 5`, `n = 5`,
`χ_=(C_5) = 3`, and `β_1 = β_=(C_5) = 2`, yet `⌈5 / (2 - 1)⌉ = 5 ≠ 3 = ⌈5 / 2⌉`, so `β_=(C_5)`
does not lie in Corollary 1's set `{β ∈ ℤ* : ⌈n / (β - 1)⌉ = ⌈n / β_1⌉}`. -/
theorem corollary1_counterexample_cycleGraph_five :
    Fintype.card (Fin 5) = 5 ∧
      ¬ (cycleGraph 5).IsBipartite ∧
      (cycleGraph 5).equitableChromaticNumber = 3 ∧
      (cycleGraph 5).maxEquitableClassCard = 2 ∧
      ⌈(Fintype.card (Fin 5) : ℚ) / (((cycleGraph 5).maxEquitableClassCard : ℤ) - 1 : ℚ)⌉ ≠
        ⌈(Fintype.card (Fin 5) : ℚ) / ((cycleGraph 5).maxEquitableClassCard : ℚ)⌉ := by
  refine ⟨Fintype.card_fin 5, cycleGraph_five_not_isBipartite,
    equitableChromaticNumber_cycleGraph_five, maxEquitableClassCard_cycleGraph_five, ?_⟩
  rw [Fintype.card_fin, maxEquitableClassCard_cycleGraph_five]; norm_num

/-- **Repaired Corollary 1 (`Section 3.5`)**: given any Stage-1 upper bound `β₀ ≥ β_=(G)`,
`β_=(G)` is localized to `[β_=(G), ⌈|V| / ⌈|V| / β₀⌉⌉] ⊆ [1, β₀]`, and whenever `2 ≤ β_=(G)`,
`⌈|V| / β₀⌉ ≤ ⌈|V| / β_=(G)⌉ ≤ χ_=(G) ≤ ⌊(|V| - 1) / (β_=(G) - 1)⌋ < ⌈|V| / (β_=(G) - 1)⌉`. -/
theorem corollary1_repaired_localization [Nonempty V] {G : SimpleGraph V} {β₀ : ℤ}
    (hβ₀ : (G.maxEquitableClassCard : ℤ) ≤ β₀) :
    1 ≤ β₀ ∧
      1 ≤ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ∧
      (G.maxEquitableClassCard : ℤ) ≤
        ⌈(Fintype.card V : ℚ) / (⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ : ℚ)⌉ ∧
      ⌈(Fintype.card V : ℚ) / (⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ : ℚ)⌉ ≤ β₀ ∧
      (2 ≤ G.maxEquitableClassCard →
        ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤
            ⌈(Fintype.card V : ℚ) / ((G.maxEquitableClassCard : ℤ) : ℚ)⌉ ∧
          ⌈(Fintype.card V : ℚ) / ((G.maxEquitableClassCard : ℤ) : ℚ)⌉ ≤
            (G.equitableChromaticNumber.toNat : ℤ) ∧
          (G.equitableChromaticNumber.toNat : ℤ) ≤
            (((Fintype.card V - 1) / (G.maxEquitableClassCard - 1) : ℕ) : ℤ) ∧
          (((Fintype.card V - 1) / (G.maxEquitableClassCard - 1) : ℕ) : ℤ) <
            ⌈(Fintype.card V : ℚ) / ((G.maxEquitableClassCard : ℚ) - 1)⌉) := by
  obtain ⟨hβ₀_pos, hceil_le_χ⟩ := lemma3_lower_bound_of_maxEquitableClassCard_ub hβ₀
  have hβ₀_qpos : (0 : ℚ) < (β₀ : ℚ) := by positivity
  set q : ℤ := ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉
  have hq_pos : 1 ≤ q := Int.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hβ₀_qpos)
  have hq_qpos : (0 : ℚ) < (q : ℚ) := by positivity
  have hn_le_qβ : (Fintype.card V : ℚ) ≤ (q : ℚ) * (β₀ : ℚ) :=
    (div_le_iff₀ hβ₀_qpos).mp (Int.le_ceil _)
  have hceil_q_le : ⌈(Fintype.card V : ℚ) / (q : ℚ)⌉ ≤ β₀ :=
    Int.ceil_le.mpr ((div_le_iff₀ hq_qpos).mpr (by linarith))
  have hq_le_χ : (q : ℚ) ≤ (G.equitableChromaticNumber.toNat : ℚ) := by exact_mod_cast hceil_le_χ
  have hβ_le_ceil_q : (G.maxEquitableClassCard : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (q : ℚ)⌉ := by
    rw [G.cast_maxEquitableClassCard_eq_ceil_rat]
    exact Int.ceil_mono (div_le_div_of_nonneg_left (by positivity) hq_qpos hq_le_χ)
  refine ⟨hβ₀_pos, hq_pos, hβ_le_ceil_q, hceil_q_le, fun h2 ↦ ?_⟩
  have hβ_pos : 1 ≤ G.maxEquitableClassCard := by omega
  have hβ_qpos : (0 : ℚ) < ((G.maxEquitableClassCard : ℤ) : ℚ) := by positivity
  have hβ_le_β₀_q : ((G.maxEquitableClassCard : ℤ) : ℚ) ≤ (β₀ : ℚ) := by exact_mod_cast hβ₀
  obtain ⟨hχ_le_fl, _⟩ := G.toNat_equitableChromaticNumber_le_of_two_le_maxEquitableClassCard h2
  have hden_eq : ((G.maxEquitableClassCard - 1 : ℕ) : ℚ) =
      (G.maxEquitableClassCard : ℚ) - 1 := by rw [Nat.cast_sub hβ_pos, Nat.cast_one]
  have hden_pos : (0 : ℚ) < (G.maxEquitableClassCard : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (G.maxEquitableClassCard : ℚ) := by exact_mod_cast h2
    linarith
  have hnum_lt : ((Fintype.card V - 1 : ℕ) : ℚ) < (Fintype.card V : ℚ) := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; linarith
  refine ⟨Int.ceil_mono (div_le_div_of_nonneg_left (by positivity) hβ_qpos hβ_le_β₀_q),
    (lemma3_lower_bound_of_maxEquitableClassCard_ub (le_rfl : (G.maxEquitableClassCard : ℤ) ≤ _)).2,
    Int.ofNat_le.mpr hχ_le_fl, ?_⟩
  rw [← nat_div_eq_int_floor_rat (by omega : 1 ≤ G.maxEquitableClassCard - 1)]
  refine Int.cast_lt.mp ((Int.floor_le _).trans_lt ?_)
  rw [hden_eq]; exact (div_lt_div_of_pos_right hnum_lt hden_pos).trans_le (Int.le_ceil _)

/-! ### 3. Two-Stage Lower-Bounding Method (Section 4.1) -/

/-- Default Stage-1 bounds `k₀ = 3` and `k = Δ(G) + 1` for non-bipartite graphs (`Section 4.1`). -/
theorem stage1_default_bounds_non_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnb : ¬ G.IsBipartite) :
    1 ≤ 3 ∧ ((3 : ℕ) : ℕ∞) ≤ G.equitableChromaticNumber ∧
      G.equitableChromaticNumber.toNat ≤ G.maxDegree + 1 :=
  ⟨by decide, three_le_equitableChromaticNumber_of_not_isBipartite hnb,
    G.toNat_equitableChromaticNumber_le_maxDegree_add_one⟩

/-- **Stage 1 lower-bound update (`Section 4.1`, step 1)**: from valid initial bounds
`1 ≤ lb₀ ≤ χ_=(G) ≤ ub₀` and an upper bound `β₀` on `(M1)` or `(M2)` with `M = ⌈|V| / lb₀⌉`,
`lb₁ = max lb₀ ⌈|V| / β₀⌉.toNat` is a valid lower bound `lb₀ ≤ lb₁ ≤ χ_=(G) ≤ ub₀`. -/
theorem stage1_updated_lower_bound [Nonempty V] {G : SimpleGraph V} {lb₀ ub₀ : ℕ} {β₀ : ℤ}
    (hlb₀ : 1 ≤ lb₀) (hlb₀_le : (lb₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hub₀ : G.equitableChromaticNumber.toNat ≤ ub₀)
    (hub : (∀ sol : M1Sol G ub₀ (by
        have h1 : lb₀ ≤ G.equitableChromaticNumber.toNat :=
          Nat.cast_le.mp (hlb₀_le.trans G.coe_toNat_equitableChromaticNumber.symm.le)
        omega) ⌈(Fintype.card V : ℚ) / (lb₀ : ℚ)⌉, sol.obj ≤ β₀) ∨
      (∀ sol : M2Sol G ub₀ ⌈(Fintype.card V : ℚ) / (lb₀ : ℚ)⌉, sol.obj (by
        have h1 : lb₀ ≤ G.equitableChromaticNumber.toNat :=
          Nat.cast_le.mp (hlb₀_le.trans G.coe_toNat_equitableChromaticNumber.symm.le)
        omega) ≤ β₀)) :
    let lb₁ := max lb₀ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉.toNat
    1 ≤ β₀ ∧ lb₀ ≤ lb₁ ∧ (lb₁ : ℕ∞) ≤ G.equitableChromaticNumber ∧ lb₁ ≤ ub₀ := by
  have hlb₀_χ : lb₀ ≤ G.equitableChromaticNumber.toNat :=
    Nat.cast_le.mp (hlb₀_le.trans G.coe_toNat_equitableChromaticNumber.symm.le)
  have hub₀_pos : 1 ≤ ub₀ := le_trans hlb₀ (le_trans hlb₀_χ hub₀)
  have hlem : 1 ≤ β₀ ∧
      ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉ ≤ (G.equitableChromaticNumber.toNat : ℤ) := by
    rcases hub with h1 | h2
    · exact lemma3_lower_bound_of_m1_ub hub₀_pos hlb₀ hlb₀_le le_rfl hub₀ h1
    · exact lemma3_lower_bound_of_m2_ub hub₀_pos hlb₀ hlb₀_le le_rfl hub₀ h2
  obtain ⟨hβ_pos, hceil_le⟩ := hlem
  have hmax_le : max lb₀ ⌈(Fintype.card V : ℚ) / (β₀ : ℚ)⌉.toNat ≤
      G.equitableChromaticNumber.toNat :=
    max_le hlb₀_χ ((Int.toNat_le_toNat hceil_le).trans_eq (Int.toNat_natCast _))
  exact ⟨hβ_pos, le_max_left _ _,
    (Nat.cast_le.mpr hmax_le).trans G.coe_toNat_equitableChromaticNumber.le, hmax_le.trans hub₀⟩

/-- **Stage 1 lower-bound update via LP relaxation (`Section 4.1`, step 1)**: from valid initial
bounds `1 ≤ lb₀ ≤ χ_=(G) ≤ ub₀` and a rational upper bound `UB : ℚ` on the LP relaxation of `(M1)`
or `(M2)` with `M = ⌈|V| / lb₀⌉`, setting `β₀ := ⌊UB⌋` yields `1 ≤ ⌊UB⌋` and a valid updated lower
bound `lb₁ = max lb₀ ⌈|V| / ⌊UB⌋⌉.toNat` with `lb₀ ≤ lb₁ ≤ χ_=(G) ≤ ub₀`. -/
theorem stage1_updated_lower_bound_of_relaxed [Nonempty V] {G : SimpleGraph V} {lb₀ ub₀ : ℕ}
    {UB : ℚ} (hlb₀ : 1 ≤ lb₀) (hlb₀_le : (lb₀ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hub₀ : G.equitableChromaticNumber.toNat ≤ ub₀)
    (hub : (∀ r : M1RelaxedSol G ub₀ (by
        have h1 : lb₀ ≤ G.equitableChromaticNumber.toNat :=
          Nat.cast_le.mp (hlb₀_le.trans G.coe_toNat_equitableChromaticNumber.symm.le)
        omega) (⌈(Fintype.card V : ℚ) / (lb₀ : ℚ)⌉ : ℚ), r.obj ≤ UB) ∨
      (∀ r : M2RelaxedSol G ub₀ (⌈(Fintype.card V : ℚ) / (lb₀ : ℚ)⌉ : ℚ), r.obj (by
        have h1 : lb₀ ≤ G.equitableChromaticNumber.toNat :=
          Nat.cast_le.mp (hlb₀_le.trans G.coe_toNat_equitableChromaticNumber.symm.le)
        omega) ≤ UB)) :
    let lb₁ := max lb₀ ⌈(Fintype.card V : ℚ) / (⌊UB⌋ : ℚ)⌉.toNat
    1 ≤ ⌊UB⌋ ∧ lb₀ ≤ lb₁ ∧ (lb₁ : ℕ∞) ≤ G.equitableChromaticNumber ∧ lb₁ ≤ ub₀ :=
  stage1_updated_lower_bound hlb₀ hlb₀_le hub₀ (hub.elim
    (fun h1 ↦ Or.inl fun sol ↦ sol.obj_le_floor_of_relaxed_ub h1)
    (fun h2 ↦ Or.inr fun sol ↦ sol.obj_le_floor_of_relaxed_ub _ h2))

private noncomputable def buildM2SolFromNormalizedColoring {G : SimpleGraph V} {u p : ℕ} {M : ℤ}
    (hu : 1 ≤ u) (hup : u ≤ p) (c' : G.Coloring (Fin u)) (hc'_ec : c'.IsEquitableColoring)
    (hfib0 : #(c'.fiber ⟨0, hu⟩) = (Fintype.card V + u - 1) / u)
    (hceil_add : (((Fintype.card V + u - 1) / u : ℕ) : ℤ) ≤ M + 1)
    (hfib'_ub : ∀ j : Fin u, 1 ≤ j.1 → (#(c'.fiber j) : ℤ) ≤ M) : M2Sol G p M := by
  classical
  have hp : 1 ≤ p := le_trans hu hup
  let x : V → Fin p → ℤ := fun v i ↦
    if hi : i.1 < u then (if c' v = ⟨i.1, hi⟩ then 1 else 0) else 0
  let vVar : Fin p → ℤ := fun i ↦ if i.1 < u then 0 else 1
  let wVar : Fin p → ℤ := fun i ↦ if i.1 < u then 1 else 0
  have hsum_lt : ∀ i : Fin p, (hi : i.1 < u) →
      ∑ v : V, x v i = (#(c'.fiber ⟨i.1, hi⟩) : ℤ) := fun i hi ↦ by
    rw [Coloring.fiber_def, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [x, hi]
  have hsum_ge : ∀ i : Fin p, ¬ i.1 < u → ∑ v : V, x v i = 0 := fun i hi ↦
    Finset.sum_eq_zero fun v _ ↦ by simp [x, hi]
  have hobj : ∑ v : V, x v ⟨0, hp⟩ = (((Fintype.card V + u - 1) / u : ℕ) : ℤ) := by
    rw [hsum_lt ⟨0, hp⟩ hu, hfib0]
  refine ⟨x, vVar, wVar, fun v i ↦ by dsimp only [x]; split_ifs <;> simp,
    fun i ↦ by dsimp only [vVar]; split_ifs <;> simp,
    fun i ↦ by dsimp only [wVar]; split_ifs <;> simp,
    fun v ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let i₀' : Fin p := ⟨(c' v).1, lt_of_lt_of_le (c' v).2 hup⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀'), Finset.sum_eq_zero fun i hi ↦ ?_]
    · simp [x, i₀']
    · have hne := Finset.ne_of_mem_erase hi; dsimp only [x]; split_ifs with hlt hcol <;> try rfl
      exact absurd (Fin.ext (Fin.mk.inj hcol).symm) hne
  · intro v₁ v₂ hadj i; dsimp only [x, wVar]; split_ifs with hi h1 h2 h2 <;> try omega
    exact absurd (h1.trans h2.symm) (c'.valid hadj)
  · intro i h; dsimp only [wVar]; split_ifs <;> omega
  · intro i _; rw [hobj]; by_cases hi : i.1 < u
    · rw [hsum_lt i hi]
      have hle := Int.ofNat_le.mpr (hc'_ec.card_fiber_le_ceil_div hu ⟨i.1, hi⟩); omega
    · rw [hsum_ge i hi]; omega
  · intro i _ _; rw [hobj]; dsimp only [vVar]; by_cases hi : i.1 < u
    · rw [hsum_lt i hi, ← hfib0]
      have hle := Int.ofNat_le.mpr (hc'_ec ⟨0, hu⟩ ⟨i.1, hi⟩); simp [hi]; omega
    · rw [hsum_ge i hi]; simp [hi]; omega
  · intro i hi_pos; dsimp only [vVar]; by_cases hi : i.1 < u
    · rw [hsum_lt i hi]; simp only [hi, ↓reduceIte, mul_zero, add_zero]
      exact hfib'_ub ⟨i.1, hi⟩ hi_pos
    · rw [hsum_ge i hi]; simp [hi]

private lemma swap_coloring_zero_fiber {G : SimpleGraph V} {u : ℕ} (hu : 1 ≤ u)
    (c : G.Coloring (Fin u)) (hc : c.IsEquitable) :
    ∃ c' : G.Coloring (Fin u), c'.IsEquitableColoring ∧
      #(c'.fiber ⟨0, hu⟩) = (Fintype.card V + u - 1) / u := by
  classical
  obtain ⟨i₀, hi₀⟩ := c.exists_card_fiber_eq_ceil_div hu hc
  let σ : Equiv.Perm (Fin u) := Equiv.swap ⟨0, hu⟩ i₀
  let c' : G.Coloring (Fin u) := Coloring.mk (fun v ↦ σ (c v)) fun {v₁ v₂} h e ↦
    c.valid h (σ.injective e)
  have hfib : ∀ a : Fin u, c'.fiber a = c.fiber (σ.symm a) := fun a ↦ by
    ext v; rw [c'.mem_fiber, c.mem_fiber]; exact (Equiv.eq_symm_apply σ).symm
  refine ⟨c', fun i j ↦ ?_, by rw [hfib ⟨0, hu⟩]; simp [σ, hi₀]⟩
  rw [hfib i, hfib j]; exact (Coloring.isEquitable_iff_card_filter.mp hc) (σ.symm i) (σ.symm j)

/-- If `G` admits an equitable `u`-coloring (`1 ≤ u ≤ p`) with `⌈|V| / u⌉ ≤ ⌈|V| / p⌉`, then
`(M2)` at `k = p, M = ⌈|V| / p⌉` is feasible. -/
theorem nonempty_m2Sol_self_bigM_of_le_ceil {G : SimpleGraph V} {u p : ℕ} (hu : 1 ≤ u)
    (hup : u ≤ p) (hEq : G.EquitablyColorable u)
    (hceil : ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) :
    Nonempty (M2Sol G p ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) := by
  obtain ⟨c, hc⟩ := hEq
  obtain ⟨c', hc'_ec, hfib0⟩ := swap_coloring_zero_fiber hu c hc
  have hceil_nat : (((Fintype.card V + u - 1) / u : ℕ) : ℤ) ≤
      ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := by rw [← nat_ceil_div_eq_int_ceil_rat hu]; exact hceil
  refine ⟨buildM2SolFromNormalizedColoring hu hup c' hc'_ec hfib0 (by omega) fun j _ ↦ ?_⟩
  exact (Int.ofNat_le.mpr (hc'_ec.card_fiber_le_ceil_div hu j)).trans hceil_nat

/-- Every equitable `p`-coloring (`1 ≤ p`) yields a feasible solution to `(M2)` at
`k = p, M = ⌈|V| / p⌉`. -/
theorem nonempty_m2Sol_self_bigM_of_equitablyColorable {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p)
    (hEq : G.EquitablyColorable p) :
    Nonempty (M2Sol G p ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) :=
  nonempty_m2Sol_self_bigM_of_le_ceil hp le_rfl hEq le_rfl

/-- Any feasible solution to `(M2)` on `Nonempty V` compresses to an equitable `u`-coloring for
some `1 ≤ u ≤ p`. -/
theorem exists_equitablyColorable_of_nonempty_m2Sol [Nonempty V] {G : SimpleGraph V} {p : ℕ}
    {M : ℤ} (hp : 1 ≤ p) (hne : Nonempty (M2Sol G p M)) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ p ∧ G.EquitablyColorable u := by
  obtain ⟨sol⟩ := hne
  obtain ⟨hne_eq, hmax⟩ := sol.isNonemptyEquitable_toColoring hp
  obtain ⟨u, hu1, hup, hEq, _⟩ := exists_equitablyColorable_ceil_of_nonemptyEquitable hp hne_eq hmax
  exact ⟨u, hu1, hup, hEq⟩

/-- **Exact feasibility characterization of `(M2)` at `k = p, M = ⌈|V| / p⌉`** (`Section 4.1`):
`M2Sol G p ⌈|V| / p⌉` is nonempty iff `G` admits an equitable `u`-coloring for some `1 ≤ u ≤ p`
satisfying the `(asgnRev5)`/`(asgnRev6)` cardinality balance with `M = ⌈|V| / p⌉`. -/
theorem nonempty_m2Sol_self_bigM_iff [Nonempty V] {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p) :
    Nonempty (M2Sol G p ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) ↔
      ∃ u : ℕ, 1 ≤ u ∧ u ≤ p ∧ G.EquitablyColorable u ∧
        (u = 1 → (Fintype.card V : ℤ) - 1 ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) ∧
        (2 ≤ u → (Fintype.card V : ℤ) ≤
          ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ +
            ((u : ℤ) - 1) * ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) := by
  classical
  set M : ℤ := ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉
  refine ⟨?_, ?_⟩
  · rintro ⟨sol⟩
    obtain ⟨hne_eq, hmax⟩ := sol.isNonemptyEquitable_toColoring hp
    let c := sol.toColoring
    let used : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ (c.fiber i).Nonempty)
    set u := #used
    obtain ⟨hle, hpos, c', _, hc', _, hEq, hsup⟩ :=
      c.exists_equitable_of_isNonemptyEquitable hne_eq
    rw [Fintype.card_fin] at hle
    have hneV : Nonempty V := inferInstance
    have hu1 : 1 ≤ u := hpos hneV
    have hcard_zero : ∀ i ∉ used, #(c.fiber i) = 0 := fun i hi ↦
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have h0_ne : (c.fiber ⟨0, hp⟩).Nonempty := by
      rw [← Finset.card_pos]; by_contra! h0
      have hle0 : Fintype.card V ≤ 0 := (c.sum_card_fiber.symm.trans_le
        (Finset.sum_le_sum fun i _ ↦ (hmax i).trans (by omega))).trans_eq (by simp)
      exact absurd hle0 (not_le_of_gt Fintype.card_pos)
    have h0_mem : ⟨0, hp⟩ ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne⟩
    have hsup0 : Finset.univ.sup (fun i : Fin p ↦ #(c.fiber i)) = #(c.fiber ⟨0, hp⟩) :=
      le_antisymm (Finset.sup_le fun i _ ↦ hmax i)
        (Finset.le_sup (f := fun i : Fin p ↦ #(c.fiber i)) (Finset.mem_univ (⟨0, hp⟩ : Fin p)))
    have hfib0 : (#(c.fiber ⟨0, hp⟩) : ℤ) = ⌈(Fintype.card V : ℚ) / (u : ℚ)⌉ := by
      have hc0 : #(c.fiber ⟨0, hp⟩) = (Fintype.card V + u - 1) / u := by
        have hu1' : 1 ≤ #{i : Fin p | (c.fiber i).Nonempty} := hu1
        rw [← hsup0, hsup, c'.sup_card_fiber_eq_ceil_div hu1' hc']
      rw [hc0, nat_ceil_div_eq_int_ceil_rat hu1]
    refine ⟨u, hu1, hle, hEq, ?_, ?_⟩
    · intro hu_eq1
      have hused_eq : used = {⟨0, hp⟩} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0_mem, fun i hi ↦ Finset.card_le_one.mp (by omega) i hi ⟨0, hp⟩ h0_mem⟩
      have hfib0_n : #(c.fiber ⟨0, hp⟩) = Fintype.card V := by
        rw [← c.sum_card_fiber, ← Finset.sum_subset (Finset.subset_univ used)
          (fun i _ hi ↦ hcard_zero i hi), hused_eq, Finset.sum_singleton]
      by_cases hp1 : p = 1
      · subst hp1; have hMn : M = (Fintype.card V : ℤ) := by dsimp [M]; simp
        omega
      · have hp2 : 2 ≤ p := by omega
        let i₁ : Fin p := ⟨1, hp2⟩
        have h5 := sol.asgnRev5 i₁ hp (by simp [i₁])
        rw [← sol.card_fiber_toColoring i₁, ← sol.card_fiber_toColoring ⟨0, hp⟩,
          hcard_zero i₁ (by rw [hused_eq]; simp [i₁, Fin.ext_iff]), hfib0_n] at h5
        simp only [Nat.cast_zero] at h5
        have hv1 : sol.v i₁ ≤ 1 := by rcases sol.v_bin i₁ with h | h <;> omega
        have hMv : M * sol.v i₁ ≤ M * 1 :=
          mul_le_mul_of_nonneg_left hv1 (Int.ceil_nonneg (by positivity))
        linarith
    · intro hu2
      have hfib_used_le : ∀ i ∈ used.erase ⟨0, hp⟩, (#(c.fiber i) : ℤ) ≤ M := by
        intro i hi
        have hi_pos : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        have hcard_pos : (1 : ℤ) ≤ (#(c.fiber i) : ℤ) := Int.ofNat_le.mpr
          (Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)
        have h6 := sol.asgnRev6 i hi_pos; rw [← sol.card_fiber_toColoring i] at h6
        rcases sol.v_bin i with hv0 | hv1
        · rw [hv0, mul_zero, add_zero] at h6; exact h6
        · rw [hv1, mul_one] at h6; linarith
      have hsum_used : (Fintype.card V : ℤ) = ∑ i ∈ used, (#(c.fiber i) : ℤ) := by
        rw [← Nat.cast_sum, ← c.sum_card_fiber,
          ← Finset.sum_subset (Finset.subset_univ used) (fun i _ hi ↦ hcard_zero i hi)]
      rw [hsum_used, ← Finset.add_sum_erase used _ h0_mem, hfib0]
      have hsum_le : ∑ i ∈ used.erase ⟨0, hp⟩, (#(c.fiber i) : ℤ) ≤ ((u : ℤ) - 1) * M :=
        (Finset.sum_le_sum hfib_used_le).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0_mem,
            Nat.cast_sub hu1, Nat.cast_one])
      linarith
  · rintro ⟨u, hu1, hup, hEq, hu1_cond, hu2_cond⟩
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      have hbot : G = ⊥ := equitablyColorable_one_iff.mp hEq
      let c1 : G.Coloring (Fin 1) :=
        Coloring.mk (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) fun hadj _ ↦ by simp [hbot] at hadj
      have hc1_ec : c1.IsEquitableColoring := fun i j ↦ by fin_cases i; fin_cases j; omega
      have hfib1 : #(c1.fiber ⟨0, Nat.zero_lt_one⟩) = (Fintype.card V + 1 - 1) / 1 := by
        have hset : c1.fiber ⟨0, Nat.zero_lt_one⟩ = Finset.univ := by
          ext v; rw [c1.mem_fiber]; exact ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ rfl⟩
        rw [hset, Finset.card_univ]; omega
      exact ⟨buildM2SolFromNormalizedColoring Nat.zero_lt_one hp c1 hc1_ec hfib1
        (by simpa using hu1_cond rfl) fun j hj ↦ by omega⟩
    · have hu2 : 2 ≤ u := by omega
      have hM2 := hu2_cond hu2; rw [nat_ceil_div_eq_int_ceil_rat hu1] at hM2
      obtain ⟨c, hc⟩ := hEq
      obtain ⟨c', hc'_ec, hfib0⟩ := swap_coloring_zero_fiber hu1 c hc
      have hfib_le_M : ∀ j : Fin u, 1 ≤ j.1 → (#(c'.fiber j) : ℤ) ≤ M := fun j hj ↦ by
        by_contra! hgt
        let rest := Finset.univ.erase (⟨0, hu1⟩ : Fin u)
        have hj_mem : j ∈ rest := Finset.mem_erase.mpr
          (And.intro (fun h0 ↦ by simp [Fin.ext_iff] at h0; omega) (Finset.mem_univ j))
        have hrest_ge : ∀ a ∈ rest, M ≤ (#(c'.fiber a) : ℤ) := fun a _ ↦ by
          have hja : (#(c'.fiber j) : ℤ) ≤ (#(c'.fiber a) : ℤ) + 1 := by exact_mod_cast hc'_ec j a
          linarith
        have hsum_all : (Fintype.card V : ℤ) =
            (#(c'.fiber ⟨0, hu1⟩) : ℤ) + ∑ a ∈ rest, (#(c'.fiber a) : ℤ) := by
          rw [← Nat.cast_sum, ← c'.sum_card_fiber,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hu1⟩ : Fin u))]
          push_cast; rfl
        rw [hfib0] at hsum_all
        have hrest2 : ((u : ℤ) - 2) * M ≤ ∑ a ∈ rest.erase j, (#(c'.fiber a) : ℤ) :=
          (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj_mem,
            Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hu1⟩ : Fin u)),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ u - 1),
            Nat.cast_sub hu1]; push_cast; ring :
            ((u : ℤ) - 2) * M = ∑ _a ∈ rest.erase j, M).trans_le
            (Finset.sum_le_sum fun a ha ↦ hrest_ge a (Finset.mem_of_mem_erase ha))
        have herase := Finset.add_sum_erase rest (fun a ↦ (#(c'.fiber a) : ℤ)) hj_mem
        linarith
      have hceil_add : (((Fintype.card V + u - 1) / u : ℕ) : ℤ) ≤ M + 1 := by
        have h1 : (((Fintype.card V + u - 1) / u : ℕ) : ℤ) - 1 ≤
            (#(c'.fiber ⟨1, hu2⟩) : ℤ) := by
          have := Int.ofNat_le.mpr (hc'_ec ⟨0, hu1⟩ ⟨1, hu2⟩); rw [hfib0] at this; omega
        have := hfib_le_M ⟨1, hu2⟩ le_rfl; omega
      exact ⟨buildM2SolFromNormalizedColoring hu1 hup c' hc'_ec hfib0 hceil_add hfib_le_M⟩

/-- In the Stage-2 sequential regime `1 ≤ p ≤ χ_=(G)`, feasibility of `(M2)` with `k = p` and
`M = ⌈|V| / p⌉` is equivalent to `G.EquitablyColorable p` (`Section 4.1`). -/
theorem nonempty_m2Sol_self_bigM_iff_equitablyColorable_of_le [Nonempty V] {G : SimpleGraph V}
    {p : ℕ} (hp : 1 ≤ p) (hpχ : (p : ℕ∞) ≤ G.equitableChromaticNumber) :
    Nonempty (M2Sol G p ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) ↔ G.EquitablyColorable p := by
  refine ⟨fun hne ↦ ?_, nonempty_m2Sol_self_bigM_of_equitablyColorable hp⟩
  obtain ⟨u, _, hup, hEq⟩ := exists_equitablyColorable_of_nonempty_m2Sol hp hne
  obtain rfl : u = p :=
    le_antisymm hup (Nat.cast_le.mp (hpχ.trans hEq.equitableChromaticNumber_le))
  exact hEq

/-- **Separation between `(M2)` at `k = p, M = ⌈|V| / p⌉` and `(M2P)` at `p = 4` on $K_{3,3,3}$**:
since $\chi_=(K_{3,3,3}) = 3$ and $\lceil 9 / 3 \rceil = 3 = \lceil 9 / 4 \rceil$, model `(M2)`
at $k = 4, M = 3$ is feasible via the $3$-coloring, whereas `(M2P)` at $p = 4$ is infeasible. -/
theorem m2Sol_feasible_four_not_equitablyColorable_four :
    ⌈(Fintype.card (Σ _ : Fin 3, Fin 3) : ℚ) / (4 : ℚ)⌉ = 3 ∧
      Nonempty (M2Sol (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)) 4 3) ∧
      ¬ Nonempty (M2PSol (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)) 4) := by
  have hceil4 : ⌈(Fintype.card (Σ _ : Fin 3, Fin 3) : ℚ) / (4 : ℚ)⌉ = 3 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]; norm_num
  have hceil3 : ⌈(Fintype.card (Σ _ : Fin 3, Fin 3) : ℚ) / (3 : ℚ)⌉ = 3 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]; norm_num
  have hEq3 : (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 3)).EquitablyColorable 3 := by
    have h := (completeMultipartiteGraph
      (fun _ : Fin 3 ↦ Fin 3)).equitablyColorable_toNat_equitableChromaticNumber
    rwa [equitableChromaticNumber_completeMultipartiteGraph_fin_three] at h
  refine ⟨hceil4, ?_, ?_⟩
  · rw [← hceil4]
    exact nonempty_m2Sol_self_bigM_of_le_ceil (by decide) (by decide) hEq3
      (hceil3.trans hceil4.symm).le
  · rw [nonempty_m2pSol_iff_equitablyColorable (by decide)]
    exact not_equitablyColorable_completeMultipartiteGraph_fin_three_four

end ModelsAndBounds

/-- **Stage 2 sequential lower bound (`Section 4.1`, step 2)**: if `(lb₁ : ℕ∞) ≤ χ_=(G)` and
no `p ∈ [lb₁, lb₂)` admits an equitable `p`-coloring, then `(lb₂ : ℕ∞) ≤ χ_=(G)`. -/
theorem stage2_sequential_lower_bound {V : Type*} {G : SimpleGraph V} {lb₁ lb₂ : ℕ}
    (hlb₁ : (lb₁ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hfail : ∀ p : ℕ, lb₁ ≤ p → p < lb₂ → ¬ G.EquitablyColorable p) :
    (lb₂ : ℕ∞) ≤ G.equitableChromaticNumber := by
  rw [le_equitableChromaticNumber_iff] at hlb₁ ⊢
  intro m hm; by_contra! hlt; exact hfail m (hlb₁ m hm) hlt hm

/-- **Stage 2 exact certification via `(M2P)` (`Section 4.1`, step 2)**: if `(lb₁ : ℕ∞) ≤ χ_=(G)`,
`(M2P)` is infeasible for all `lb₁ ≤ p < lb₂`, and `(M2P)` is feasible at `lb₂ ≥ 1`, then
`χ_=(G) = lb₂`. -/
theorem stage2_exact_equitableChromaticNumber_m2p {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {lb₁ lb₂ : ℕ} (hlb₁ : (lb₁ : ℕ∞) ≤ G.equitableChromaticNumber)
    (hlb₂ : 1 ≤ lb₂) (hfail : ∀ p : ℕ, lb₁ ≤ p → p < lb₂ → ¬ Nonempty (M2PSol G p))
    (hsucc : Nonempty (M2PSol G lb₂)) :
    G.equitableChromaticNumber = lb₂ := by
  have hge : (lb₂ : ℕ∞) ≤ G.equitableChromaticNumber :=
    stage2_sequential_lower_bound hlb₁ fun p hp1 hp2 hEq ↦ by
      have hpos : 1 ≤ p := by
        by_contra! hp0; obtain rfl : p = 0 := by omega
        exact not_isEmpty_of_nonempty V (equitablyColorable_zero_iff.mp hEq)
      exact hfail p hp1 hp2 ((nonempty_m2pSol_iff_equitablyColorable hpos).mpr hEq)
  exact le_antisymm
    ((nonempty_m2pSol_iff_equitablyColorable hlb₂).mp hsucc).equitableChromaticNumber_le hge

/-- **Stage 2 exact certification via `(M2)` (`Section 4.1`, step 2)**: if `(lb₁ : ℕ∞) ≤ χ_=(G)`,
`(M2)` with `k = p, M = ⌈|V| / p⌉` is infeasible for all `1 ≤ p` in `[lb₁, lb₂)`, and feasible at
`lb₂ ≥ 1`, then `χ_=(G) = lb₂`. -/
theorem stage2_exact_equitableChromaticNumber_m2 {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {lb₁ lb₂ : ℕ}
    (hlb₁ : (lb₁ : ℕ∞) ≤ G.equitableChromaticNumber) (hlb₂ : 1 ≤ lb₂)
    (hfail : ∀ p : ℕ, lb₁ ≤ p → p < lb₂ → (hp : 1 ≤ p) →
      ¬ Nonempty (M2Sol G p ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉))
    (hsucc : Nonempty (M2Sol G lb₂ ⌈(Fintype.card V : ℚ) / (lb₂ : ℚ)⌉)) :
    G.equitableChromaticNumber = lb₂ := by
  have hge : (lb₂ : ℕ∞) ≤ G.equitableChromaticNumber :=
    stage2_sequential_lower_bound hlb₁ fun p hp1 hp2 hEq ↦ by
      have hp : 1 ≤ p := by
        by_contra! hp0; obtain rfl : p = 0 := by omega
        exact not_isEmpty_of_nonempty V (equitablyColorable_zero_iff.mp hEq)
      exact hfail p hp1 hp2 hp (nonempty_m2Sol_self_bigM_of_equitablyColorable hp hEq)
  obtain ⟨u, _, hulb₂, hEq⟩ := exists_equitablyColorable_of_nonempty_m2Sol hlb₂ hsucc
  exact le_antisymm (hEq.equitableChromaticNumber_le.trans (Nat.cast_le.mpr hulb₂)) hge

end Papers.arxiv_2106_03409
