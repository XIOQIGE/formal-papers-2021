module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

import Papers.arxiv_2102_07535.Symmetry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Mixed Integer Linear Program Formulation for Realizability

Formalization of Section 5 of Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`):
- Cut-cardinality and cut-count identities (`card_cutEdges`, `cutWeight_le_card_mul`,
  `card_cutsFor`).
- The literal system $\mathrm{ILP}_{N, n}$ (equations (5.1)-(5.5)), whose cut-sum constraint
  uses $2^{N - |I| - 1} - 1$ instead of $2^{N - n - 1} - 1$, together with a disproof of the
  literal statement of Proposition 9 under all standing hypotheses $N > n \ge 3$ (and also for
  $n = 2$, $N \ge 4$).
- The repaired system $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$ with cut-sum right-hand side
  $2^{N - n - 1} - 1$, the sharp repaired Proposition 9 characterizing valid pairs with edge
  weights at most $1$, and the realizability and inequality-invalidity test corollaries.

All results are proved using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators

/-! ### Cut cardinality and cut count identities -/

/-- A cut $C(W)$ in $K_N$ contains exactly $|W| (N - |W|)$ edges. -/
theorem card_cutEdges {N : ℕ} (W : Finset (Fin N)) :
    (cutEdges W).card = W.card * (N - W.card) := by
  have hbij : (W ×ˢ Wᶜ).card = (cutEdges W).card := by
    refine Finset.card_bij
      (fun p hp ↦ mkEdge (show p.1 ≠ p.2 from fun heq ↦
        (Finset.mem_compl.mp (Finset.mem_product.mp hp).2)
          (heq ▸ (Finset.mem_product.mp hp).1)))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · rw [mem_cutEdges, crossesCut_mkEdge]
      have hp1 : p.1 ∈ W := (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∉ W := Finset.mem_compl.mp (Finset.mem_product.mp hp).2
      intro h
      exact hp2 (h.mp hp1)
    · have h1 := Finset.mem_product.mp hp₁
      have h2 := Finset.mem_product.mp hp₂
      have hsym : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := by
        simpa [mkEdge_val] using congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact False.elim ((Finset.mem_compl.mp h2.2) (ha ▸ h1.1))
    · rw [mem_cutEdges, crossesCut_iff] at he
      rcases he with ⟨u, v, heq, hu, hv⟩
      refine ⟨(u, v), Finset.mem_product.mpr ⟨hu, Finset.mem_compl.mpr hv⟩, ?_⟩
      apply Subtype.ext
      simp [mkEdge_val, heq]
  rw [← hbij, Finset.card_product, Finset.card_compl, Fintype.card_fin]

/-- If every edge weight is at most $1$, then the cut weight $\|C(W)\|$ is at most
$|W| (N - |W|)$. -/
theorem cutWeight_le_card_mul {N : ℕ} {w : Weight N} (hw1 : ∀ e, w e ≤ 1)
    (W : Finset (Fin N)) :
    cutWeight w W ≤ (W.card : ℝ) * ((N - W.card : ℕ) : ℝ) := by
  calc cutWeight w W
      = ∑ e ∈ cutEdges W, w e := cutWeight_def w W
    _ ≤ ∑ _e ∈ cutEdges W, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ hw1 e
    _ = ((cutEdges W).card : ℝ) := by simp
    _ = (W.card : ℝ) * ((N - W.card : ℕ) : ℝ) := by
        rw [card_cutEdges W, Nat.cast_mul]

private def bulkVert {n N : ℕ} (h : n < N) (k : Fin (N - n - 1)) : Fin N :=
  ⟨n + k.1, by omega⟩

private lemma bulkVert_val {n N : ℕ} (h : n < N) (k : Fin (N - n - 1)) :
    (bulkVert h k).1 = n + k.1 := rfl

private lemma bulkVert_injective {n N : ℕ} (h : n < N) : Function.Injective (bulkVert h) := by
  intro k₁ k₂ heq
  have hv := congrArg Fin.val heq
  simp only [bulkVert_val] at hv
  exact Fin.ext (by omega)

private lemma bulkVert_ne_termVert {n N : ℕ} (h : n < N) (k : Fin (N - n - 1)) (i : Fin n) :
    bulkVert h k ≠ termVert h i := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [bulkVert_val, termVert_val] at hv
  omega

private lemma bulkVert_ne_sinkVert {n N : ℕ} (h : n < N) (k : Fin (N - n - 1)) :
    bulkVert h k ≠ sinkVert (by omega) := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [bulkVert_val, sinkVert_val] at hv
  omega

/-- For each non-empty terminal subset $I \subseteq [n]$ and $n < N$, there are exactly
$2^{N - n - 1}$ cuts $W \subseteq [N - 1]$ satisfying $W \cap [n] = I$. -/
theorem card_cutsFor {n N : ℕ} (h : n < N) (I : TermSet n) :
    (cutsFor h I).card = 2 ^ (N - n - 1) := by
  have hbij : (Finset.univ : Finset (Finset (Fin (N - n - 1)))).card = (cutsFor h I).card := by
    refine Finset.card_bij
      (fun B _ ↦ I.1.image (termVert h) ∪ B.image (bulkVert h))
      (fun B _ ↦ ?_) (fun B₁ _ B₂ _ heq ↦ ?_) (fun W hW ↦ ?_)
    · rw [mem_cutsFor]
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨fun j _ hj ↦ termVert_ne_sinkVert h j hj,
          fun k _ hk ↦ bulkVert_ne_sinkVert h k hk⟩
      · simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨j, hj, hij⟩ | ⟨k, _, hki⟩)
          · rwa [← termVert_injective h hij]
          · exact False.elim (bulkVert_ne_termVert h k i hki)
        · intro hi
          exact Or.inl ⟨i, hi, rfl⟩
    · ext k
      have hk : bulkVert h k ∈ I.1.image (termVert h) ∪ B₁.image (bulkVert h) ↔
          bulkVert h k ∈ I.1.image (termVert h) ∪ B₂.image (bulkVert h) := by
        rw [heq]
      simp only [Finset.mem_union, Finset.mem_image] at hk
      have hnot : ¬ ∃ i ∈ I.1, termVert h i = bulkVert h k := by
        rintro ⟨i, _, hi⟩
        exact bulkVert_ne_termVert h k i hi.symm
      simp only [hnot, false_or] at hk
      constructor
      · intro hk1
        obtain ⟨k', hk', hkk'⟩ := hk.mp ⟨k, hk1, rfl⟩
        rwa [← bulkVert_injective h hkk']
      · intro hk2
        obtain ⟨k', hk', hkk'⟩ := hk.mpr ⟨k, hk2, rfl⟩
        rwa [← bulkVert_injective h hkk']
    · rw [mem_cutsFor] at hW
      refine ⟨Finset.univ.filter (fun k ↦ bulkVert h k ∈ W), Finset.mem_univ _, ?_⟩
      ext v
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv1 : v.1 < n
      · let i : Fin n := ⟨v.1, hv1⟩
        have hvi : termVert h i = v := Fin.ext (by simp [i])
        constructor
        · rintro (⟨j, hj, hjv⟩ | ⟨k, _, hkv⟩)
          · rw [← hjv, hW.2 j]
            exact hj
          · exact False.elim (bulkVert_ne_termVert h k i (hkv.trans hvi.symm))
        · intro hvW
          left
          refine ⟨i, (hW.2 i).mp ?_, hvi⟩
          rwa [hvi]
      · by_cases hv2 : v.1 = N - 1
        · have hvs : v = sinkVert (by omega) := Fin.ext (by simpa [sinkVert_val] using hv2)
          constructor
          · rintro (⟨j, _, hjv⟩ | ⟨k, _, hkv⟩)
            · exact False.elim (termVert_ne_sinkVert h j (hjv.trans hvs))
            · exact False.elim (bulkVert_ne_sinkVert h k (hkv.trans hvs))
          · intro hvW
            exact False.elim (hW.1 (hvs ▸ hvW))
        · let k : Fin (N - n - 1) := ⟨v.1 - n, by omega⟩
          have hvk : bulkVert h k = v := Fin.ext (by simp [bulkVert_val, k]; omega)
          constructor
          · rintro (⟨j, _, hjv⟩ | ⟨k', hk'W, hk'v⟩)
            · exact False.elim (bulkVert_ne_termVert h k j (hvk.trans hjv.symm))
            · rwa [← hk'v]
          · intro hvW
            right
            exact ⟨k, hvk.symm ▸ hvW, hvk⟩
  rw [← hbij, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- The subtype of cuts for $I$ has cardinality $2^{N - n - 1}$. -/
theorem card_subtype_isCutFor {n N : ℕ} (h : n < N) (I : TermSet n) :
    Fintype.card { W : Finset (Fin N) // IsCutFor h I W } = 2 ^ (N - n - 1) := by
  have hfilt : Finset.univ.filter (IsCutFor h I) = cutsFor h I := by
    ext W
    simp [mem_cutsFor]
  rw [Fintype.card_subtype, hfilt]
  exact card_cutsFor h I

/-! ### Literal $\mathrm{ILP}_{N, n}$ and disproof of literal Proposition 9 -/

/-- The literal mixed integer linear program $\mathrm{ILP}_{N, n}$ (equations (5.1)-(5.5)),
whose cut-sum equation uses right-hand side $2^{N - |I| - 1} - 1$. -/
structure LiteralILPFeasible {n N : ℕ} (h : n < N) (S : SVec n) (w : Weight N)
    (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ) : Prop where
  /-- Lower bound $S_I \le \|C(W)\|$ for every cut $W$ of $I$ (equation (5.1)). -/
  lower_bound : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }), S I ≤ cutWeight w W.1
  /-- Slack upper bound $\|C(W)\| \le S_I + |W| (N - |W|) y_{W, I}$ (equation (5.2)). -/
  upper_bound : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }),
    cutWeight w W.1 ≤ S I + (W.1.card : ℝ) * ((N - W.1.card : ℕ) : ℝ) * (y I W : ℝ)
  /-- Literal cut-sum constraint $\sum_{W \cap [n] = I} y_{W, I} = 2^{N - |I| - 1} - 1$
  (equation (5.3)). -/
  sum_eq : ∀ I, ∑ W : { W // IsCutFor h I W }, y I W = 2 ^ (N - I.1.card - 1) - 1
  /-- Integrality constraint $y_{W, I} \in \{0, 1\}$ (equation (5.4)). -/
  binary : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }), y I W = 0 ∨ y I W = 1
  /-- Weight normalization $0 \le w(e) \le 1$ (equation (5.5)). -/
  weight_bounds : ∀ e, 0 ≤ w e ∧ w e ≤ 1

/-- If there is a terminal subset $I$ with $2^{N - n - 1} < 2^{N - |I| - 1} - 1$, then the
literal system $\mathrm{ILP}_{N, n}$ is infeasible for every $(S, w, y)$. -/
theorem not_literalILPFeasible_of_lt {n N : ℕ} {h : n < N} {I : TermSet n}
    (hlt : 2 ^ (N - n - 1) < 2 ^ (N - I.1.card - 1) - 1)
    (S : SVec n) (w : Weight N)
    (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ) :
    ¬ LiteralILPFeasible h S w y := by
  intro hfeas
  have hle : ∑ W : { W // IsCutFor h I W }, y I W ≤ 2 ^ (N - n - 1) := by
    calc ∑ W : { W // IsCutFor h I W }, y I W
        ≤ ∑ _W : { W // IsCutFor h I W }, 1 := by
          refine Finset.sum_le_sum fun W _ ↦ ?_
          rcases hfeas.binary I W with h0 | h1 <;> omega
      _ = Fintype.card { W : Finset (Fin N) // IsCutFor h I W } := by simp
      _ = 2 ^ (N - n - 1) := card_subtype_isCutFor h I
  rw [hfeas.sum_eq I] at hle
  omega

/-- Under the standing hypothesis $N > n \ge 3$ of Section 5, the literal system
$\mathrm{ILP}_{N, n}$ has no feasible solution for any $(S, w)$. -/
theorem not_literalILPFeasible_of_three_le {n N : ℕ} (hn : 3 ≤ n) (h : n < N)
    (S : SVec n) (w : Weight N)
    (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ) :
    ¬ LiteralILPFeasible h S w y := by
  let I : TermSet n := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩
  refine not_literalILPFeasible_of_lt (I := I) ?_ S w y
  have hIcard : I.1.card = 1 := Finset.card_singleton _
  rw [hIcard]
  have hpow : 4 * 2 ^ (N - n - 1) ≤ 2 ^ (N - 1 - 1) := by
    have h1 : N - n - 1 + 2 ≤ N - 1 - 1 := by omega
    calc 4 * 2 ^ (N - n - 1)
        = 2 ^ (N - n - 1 + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (N - 1 - 1) := Nat.pow_le_pow_right (by omega) h1
  have hpos : 1 ≤ 2 ^ (N - n - 1) := Nat.one_le_two_pow
  omega

/-- For $n = 2$ and $N \ge 4$, the literal system $\mathrm{ILP}_{N, 2}$ is also infeasible for
every $(S, w)$. -/
theorem not_literalILPFeasible_of_two_eq {N : ℕ} (hN : 4 ≤ N)
    (S : SVec 2) (w : Weight N)
    (y : ∀ I : TermSet 2, { W : Finset (Fin N) // IsCutFor (by omega : 2 < N) I W } → ℕ) :
    ¬ LiteralILPFeasible (by omega : 2 < N) S w y := by
  let I : TermSet 2 := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩
  refine not_literalILPFeasible_of_lt (I := I) ?_ S w y
  have hIcard : I.1.card = 1 := Finset.card_singleton _
  rw [hIcard]
  have hpow : 2 ^ (N - 1 - 1) = 2 * 2 ^ (N - 2 - 1) := by
    have heq : N - 1 - 1 = (N - 2 - 1) + 1 := by omega
    rw [heq, pow_succ]
    ring
  have hge : 2 ≤ 2 ^ (N - 2 - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N - 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Counterexample refuting the literal statement of Proposition 9 under all standing hypotheses
$N > n \ge 3$: the zero pair $(0, 0)$ is valid with weights at most $1$, yet admits no feasible
assignment for literal $\mathrm{ILP}_{N, n}$. -/
theorem prop_ilp_literal_counterexample {n N : ℕ} (hn : 3 ≤ n) (h : n < N) :
    IsValidPair h (0 : SVec n) (0 : Weight N) ∧
      (∀ e, (0 : Weight N) e ≤ 1) ∧
      ¬ ∃ y, LiteralILPFeasible h (0 : SVec n) (0 : Weight N) y := by
  refine ⟨⟨fun _ ↦ le_refl 0, (sVecOfWeight_zero h).symm⟩, fun _ ↦ zero_le_one, ?_⟩
  rintro ⟨y, hy⟩
  exact not_literalILPFeasible_of_three_le hn h 0 0 y hy

/-- Direct negation of the literal equivalence claimed in Proposition 9 for all $N > n \ge 3$. -/
theorem not_prop_ilp_literal {n N : ℕ} (hn : 3 ≤ n) (h : n < N) :
    ¬ ∀ (S : SVec n) (w : Weight N),
      (IsValidPair h S w ∧ ∀ e, w e ≤ 1) ↔ ∃ y, LiteralILPFeasible h S w y := by
  intro hall
  obtain ⟨hval, hw1, hno⟩ := prop_ilp_literal_counterexample hn h
  exact hno ((hall 0 0).mp ⟨hval, hw1⟩)

/-! ### Repaired $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$ and sharp repaired Proposition 9 -/

/-- The repaired mixed integer linear program $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$ obtained
by replacing the cut-sum right-hand side in equation (5.3) with the true cut count minus one,
$2^{N - n - 1} - 1$. -/
structure RepairedILPFeasible {n N : ℕ} (h : n < N) (S : SVec n) (w : Weight N)
    (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ) : Prop where
  /-- Lower bound $S_I \le \|C(W)\|$ for every cut $W$ of $I$. -/
  lower_bound : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }), S I ≤ cutWeight w W.1
  /-- Slack upper bound $\|C(W)\| \le S_I + |W| (N - |W|) y_{W, I}$. -/
  upper_bound : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }),
    cutWeight w W.1 ≤ S I + (W.1.card : ℝ) * ((N - W.1.card : ℕ) : ℝ) * (y I W : ℝ)
  /-- Repaired cut-sum constraint $\sum_{W \cap [n] = I} y_{W, I} = 2^{N - n - 1} - 1$. -/
  sum_eq : ∀ I, ∑ W : { W // IsCutFor h I W }, y I W = 2 ^ (N - n - 1) - 1
  /-- Integrality constraint $y_{W, I} \in \{0, 1\}$. -/
  binary : ∀ I (W : { W : Finset (Fin N) // IsCutFor h I W }), y I W = 0 ∨ y I W = 1
  /-- Weight normalization $0 \le w(e) \le 1$. -/
  weight_bounds : ∀ e, 0 ≤ w e ∧ w e ≤ 1

/-- In any feasible solution to $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$, for each $I$ there is a
unique cut $W$ with $y_{W, I} = 0$. -/
theorem existsUnique_eq_zero_of_repairedILPFeasible {n N : ℕ} {h : n < N} {S : SVec n}
    {w : Weight N} {y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ}
    (hfeas : RepairedILPFeasible h S w y) (I : TermSet n) :
    ∃! W : { W : Finset (Fin N) // IsCutFor h I W }, y I W = 0 := by
  have hcard : Fintype.card { W : Finset (Fin N) // IsCutFor h I W } = 2 ^ (N - n - 1) :=
    card_subtype_isCutFor h I
  have hpos : 1 ≤ 2 ^ (N - n - 1) := Nat.one_le_two_pow
  have hex : ∃ W : { W : Finset (Fin N) // IsCutFor h I W }, y I W = 0 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ W : { W : Finset (Fin N) // IsCutFor h I W }, y I W = 1 := fun W ↦ by
      rcases hfeas.binary I W with h0 | h1
      · exact False.elim (hall W h0)
      · exact h1
    have hsum : ∑ W : { W // IsCutFor h I W }, y I W = 2 ^ (N - n - 1) := by
      simp [hall1, hcard]
    rw [hfeas.sum_eq I] at hsum
    omega
  obtain ⟨W₀, hW₀⟩ := hex
  refine ⟨W₀, hW₀, fun W₁ hW₁ ↦ ?_⟩
  by_contra hne
  have hsum_le : ∑ W : { W // IsCutFor h I W }, y I W ≤
      ∑ W ∈ ((Finset.univ : Finset { W // IsCutFor h I W }).erase W₀).erase W₁, 1 := by
    calc ∑ W : { W // IsCutFor h I W }, y I W
        = ∑ W ∈ (Finset.univ : Finset { W // IsCutFor h I W }).erase W₀, y I W := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ W₀), hW₀, zero_add]
      _ = ∑ W ∈ ((Finset.univ : Finset { W // IsCutFor h I W }).erase W₀).erase W₁, y I W := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ W₁⟩),
            hW₁, zero_add]
      _ ≤ ∑ W ∈ ((Finset.univ : Finset { W // IsCutFor h I W }).erase W₀).erase W₁, 1 := by
          refine Finset.sum_le_sum fun W _ ↦ ?_
          rcases hfeas.binary I W with h0 | h1 <;> omega
  have hcard_erase : (((Finset.univ : Finset { W // IsCutFor h I W }).erase W₀).erase W₁).card =
      2 ^ (N - n - 1) - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ W₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ W₀), Finset.card_univ, hcard]
    omega
  have hcard_ge2 : 2 ≤ 2 ^ (N - n - 1) := by
    have htwo : ({W₀, W₁} : Finset { W // IsCutFor h I W }).card ≤
        (Finset.univ : Finset { W // IsCutFor h I W }).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair (Ne.symm hne), Finset.card_univ, hcard] at htwo
    exact htwo
  rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_erase, hfeas.sum_eq I] at hsum_le
  omega

/-- Sharp repaired Proposition 9: for any $n < N$, a pair $(S, w)$ is valid in $K_N$ with all
edge weights at most $1$ if and only if there exists a binary assignment $y$ such that
$(S, w, y)$ is feasible for $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$. -/
theorem isValidPair_and_le_one_iff_repairedILPFeasible {n N : ℕ} (h : n < N)
    (S : SVec n) (w : Weight N) :
    (IsValidPair h S w ∧ ∀ e, w e ≤ 1) ↔
      ∃ y, RepairedILPFeasible h S w y := by
  classical
  constructor
  · rintro ⟨⟨hw, rfl⟩, hw1⟩
    choose minW hminCut hminEq using fun I : TermSet n ↦ exists_cut_eq_minCutWeight h w I
    refine ⟨fun I W ↦ if W.1 = minW I then 0 else 1, ?_⟩
    refine ⟨fun I W ↦ by rw [sVecOfWeight_apply]; exact minCutWeight_le h w W.2, fun I W ↦ ?_,
      fun I ↦ ?_, fun I W ↦ ?_, fun e ↦ ⟨hw e, hw1 e⟩⟩
    · by_cases hW : W.1 = minW I
      · simp only [hW, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero, sVecOfWeight_apply]
        exact (hminEq I).le
      · simp only [hW, ↓reduceIte, Nat.cast_one, mul_one, sVecOfWeight_apply]
        have hS0 : 0 ≤ minCutWeight h w I := minCutWeight_nonneg h hw I
        have hcw := cutWeight_le_card_mul hw1 W.1
        linarith
    · let W₀ : { W : Finset (Fin N) // IsCutFor h I W } := ⟨minW I, hminCut I⟩
      have hsum : ∑ W : { W // IsCutFor h I W }, (if W.1 = minW I then 0 else 1) =
          ∑ W ∈ (Finset.univ : Finset { W // IsCutFor h I W }).erase W₀, 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ W₀)]
        have h0 : (if W₀.1 = minW I then (0 : ℕ) else 1) = 0 := by simp [W₀]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun W hW ↦ ?_
        have hne : W.1 ≠ minW I := fun heq ↦ (Finset.mem_erase.mp hW).1 (Subtype.ext heq)
        simp [hne]
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ W₀), Finset.card_univ,
        card_subtype_isCutFor h I]
    · by_cases hW : W.1 = minW I <;> simp [hW]
  · rintro ⟨y, hfeas⟩
    have hw : ∀ e, 0 ≤ w e := fun e ↦ (hfeas.weight_bounds e).1
    have hw1 : ∀ e, w e ≤ 1 := fun e ↦ (hfeas.weight_bounds e).2
    refine ⟨⟨hw, ?_⟩, hw1⟩
    ext I
    simp only [sVecOfWeight_apply]
    apply le_antisymm
    · exact (le_minCutWeight_iff h w I (S I)).mpr fun W hW ↦ hfeas.lower_bound I ⟨W, hW⟩
    · obtain ⟨W₀, hW₀, _⟩ := existsUnique_eq_zero_of_repairedILPFeasible hfeas I
      have hup := hfeas.upper_bound I W₀
      rw [hW₀, Nat.cast_zero, mul_zero, add_zero] at hup
      exact (minCutWeight_le h w W₀.2).trans hup

/-! ### Realizability and inequality-invalidity test corollaries -/

/-- Realizability test via $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$: an $S$-vector is realizable
in $K_N$ if and only if some positive rescaling $c \cdot S$ admits a feasible solution to
$\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$. -/
theorem isRealizableIn_iff_exists_pos_repairedILPFeasible {n N : ℕ} (h : n < N) (S : SVec n) :
    IsRealizableIn h S ↔
      ∃ (c : ℝ) (w : Weight N)
        (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ),
        0 < c ∧ RepairedILPFeasible h (c • S) w y := by
  constructor
  · intro hS
    rcases (isRealizableIn_iff h S).mp hS with ⟨w, hw, rfl⟩
    let M : ℝ := 1 + ∑ e : Edge N, w e
    have hsum_nonneg : 0 ≤ ∑ e : Edge N, w e := Finset.sum_nonneg fun e _ ↦ hw e
    have hM_pos : 0 < M := by dsimp [M]; linarith
    let c : ℝ := M⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hM_pos
    have hcw_nonneg : ∀ e, 0 ≤ (c • w) e := fun e ↦ mul_nonneg hc_pos.le (hw e)
    have hcw_le1 : ∀ e, (c • w) e ≤ 1 := by
      intro e
      have hwe : w e ≤ M := by
        have hle : w e ≤ ∑ e' : Edge N, w e' :=
          Finset.single_le_sum (fun e' _ ↦ hw e') (Finset.mem_univ e)
        dsimp [M]
        linarith
      change M⁻¹ * w e ≤ 1
      rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact hwe
    have hval : IsValidPair h (c • sVecOfWeight h w) (c • w) :=
      ⟨hcw_nonneg, (sVecOfWeight_smul h hc_pos.le w).symm⟩
    obtain ⟨y, hy⟩ := (isValidPair_and_le_one_iff_repairedILPFeasible h _ _).mp ⟨hval, hcw_le1⟩
    exact ⟨c, c • w, y, hc_pos, hy⟩
  · rintro ⟨c, w, y, hc, hy⟩
    have hval : IsValidPair h (c • S) w :=
      ((isValidPair_and_le_one_iff_repairedILPFeasible h _ _).mpr ⟨y, hy⟩).1
    have hR : IsRealizableIn h (c⁻¹ • (c • S)) :=
      isRealizableIn_smul h (inv_nonneg.mpr hc.le) ((isRealizableIn_iff h (c • S)).mpr ⟨w, hval⟩)
    rwa [inv_smul_smul₀ hc.ne'] at hR

/-- If no positive rescaling of $S$ is feasible for $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$, then
$S$ cannot be realized in any $K_{N'}$ with $n < N' \le N$. -/
theorem not_isRealizableIn_of_not_repairedILPFeasible {n N : ℕ} (h : n < N) {S : SVec n}
    (hno : ¬ ∃ (c : ℝ) (w : Weight N)
      (y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ),
      0 < c ∧ RepairedILPFeasible h (c • S) w y)
    {N' : ℕ} (h' : n < N') (hNN : N' ≤ N) :
    ¬ IsRealizableIn h' S := by
  intro hR'
  exact hno ((isRealizableIn_iff_exists_pos_repairedILPFeasible h S).mp
    (isRealizableIn_mono h' hNN hR'))

/-- Invalidity test for a candidate inequality $q \cdot S \ge 0$ on $H_{N, n}$: any feasible
solution $(S, w, y)$ of $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$ with $q \cdot S < 0$ certifies
that $q \cdot T \ge 0$ fails on $H_{N, n}$. -/
theorem not_forall_dotDual_nonneg_hecBoundCone_of_repairedILPFeasible {n N : ℕ} {h : n < N}
    {q S : SVec n} {w : Weight N}
    {y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ}
    (hfeas : RepairedILPFeasible h S w y) (hneg : dotDual q S < 0) :
    ¬ ∀ T ∈ hecBoundCone h, 0 ≤ dotDual q T := by
  intro hall
  have hval : IsValidPair h S w :=
    ((isValidPair_and_le_one_iff_repairedILPFeasible h S w).mpr ⟨y, hfeas⟩).1
  have hmem : S ∈ hecBoundCone h :=
    mem_hecBoundCone_of_isRealizableIn ((isRealizableIn_iff h S).mpr ⟨w, hval⟩)
  linarith [hall S hmem]

/-- Invalidity test for a candidate inequality $q \cdot S \ge 0$ on the holographic entropy cone
$H_n$: any feasible solution $(S, w, y)$ of $\mathrm{ILP}^{\mathrm{fixed}}_{N, n}$ with
$q \cdot S < 0$ certifies that $q \cdot T \ge 0$ fails on $H_n$. -/
theorem not_forall_dotDual_nonneg_hecCone_of_repairedILPFeasible {n N : ℕ} {h : n < N}
    {q S : SVec n} {w : Weight N}
    {y : ∀ I : TermSet n, { W : Finset (Fin N) // IsCutFor h I W } → ℕ}
    (hfeas : RepairedILPFeasible h S w y) (hneg : dotDual q S < 0) :
    ¬ ∀ T ∈ hecCone n, 0 ≤ dotDual q T := by
  intro hall
  exact not_forall_dotDual_nonneg_hecBoundCone_of_repairedILPFeasible hfeas hneg
    fun T hT ↦ hall T (hecBoundCone_le_hecCone h hT)

end Papers.arxiv_2102_07535
