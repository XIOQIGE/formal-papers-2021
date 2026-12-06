module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Chaira, Samih Lazaiz, "Best proximity
   points in ultrametric spaces", arXiv:2104.06748, https://arxiv.org/abs/2104.06748. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06748.Preliminaries

/-!
# Main Results and Concluding Remarks on Best Proximity Points in Ultrametric Spaces

This module formalizes Section 2 ("Main results") and the theoretical results of Section 3
("Concluding remarks") of Karim Chaira and Samih Lazaiz, *Best proximity points in ultrametric
spaces* (`arXiv:2104.06748v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06748.proximalSubset_nonempty_and_eq_of_diam_le_setInfDist`: for a
  proximinal pair $(A, B)$ in an ultrametric space with $B$ bounded and
  $\delta(B) \le \mathrm{dist}(A, B)$, one has $A_0 \ne \varnothing$ and $B_0 = B$.
- `Papers.arxiv_2104_06748.isSphericallyCompletePair_proximalSubset` and
  `Papers.arxiv_2104_06748.question1Statement_of_isSphericallyCompletePair`: for a spherically
  complete pair $(A, B)$ in an ultrametric space with $B$ bounded and
  $\delta(B) \le \mathrm{dist}(A, B)$, $(A_0, B_0)$ is a nonempty spherically complete pair.
- `Papers.arxiv_2104_06748.exists_bestProximityPair_minimalInvariantBallOn`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_or_minimalInvariantBall`, and
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fourWay_dichotomy`: existence of a best
  proximity pair $(a^*, b^*) \in A \times B$ satisfying the fixed-point or minimal $T$-invariant
  ball alternative for noncyclic nonexpansive mappings on $A \cup B$.
- `Papers.arxiv_2104_06748.exists_bestApproximation_fixedPt_or_minimalInvariantBall`: best
  approximation fixed-point or minimal $T$-invariant ball alternative for a point $b^*$ fixed by
  $T$.
- `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_hasWeakRegularProperty`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_isStrictlyContractiveOnOrbit`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_isStrictlyContractive`,
  `Papers.arxiv_2104_06748.existsUnique_fixedPt_of_isStrictlyContractive`, and
  `Papers.arxiv_2104_06748.existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive`:
  simultaneous fixed points $(a^*, b^*) \in A \times B$ attaining $\mathrm{dist}(A, B)$ and unique
  nearest fixed points under weak-regular, orbit-contractive, and strictly contractive hypotheses.
- `Papers.arxiv_2104_06748.exists_bestProximityPair_dist_apply_eq_setInfDist`,
  `Papers.arxiv_2104_06748.dist_apply_eq_setInfDist_of_isCyclicMap`,
  `Papers.arxiv_2104_06748.isBestProximityPoint_restrict_of_isCyclicMap`,
  `Papers.arxiv_2104_06748.closedBall_diam_eq_closedBall`,
  `Papers.arxiv_2104_06748.isLeast_radius_closedBall_diam`, and
  `Papers.arxiv_2104_06748.inter_nonempty_and_setInfDist_eq_zero_of_closedBall`: Section 3
  best proximity points of cyclic mappings, equality of the actual (minimal) radius of a closed
  ultrametric ball with its diameter, and intersection nonemptiness when $B$ is a closed ball.

## Source correspondence

- Lemma 2.1 (`main.tex`, lines 188–221):
  `Papers.arxiv_2104_06748.dist_eq_setInfDist_of_mem_proximalSubset`,
  `Papers.arxiv_2104_06748.proximalSubset_right_eq_of_nonempty`,
  `Papers.arxiv_2104_06748.proximalSubset_eq_inter_closedBall`,
  `Papers.arxiv_2104_06748.proximalSubset_nonempty_and_eq_of_isProximinal`,
  `Papers.arxiv_2104_06748.proximalSubset_nonempty_and_eq_of_diam_le_setInfDist`.
- Proposition 2.2 (`main.tex`, lines 243–283):
  `Papers.arxiv_2104_06748.sphericallyCompleteSpace_proximalSubset_left`,
  `Papers.arxiv_2104_06748.sphericallyCompleteSpace_proximalSubset_right`,
  `Papers.arxiv_2104_06748.isSphericallyCompletePair_proximalSubset`,
  `Papers.arxiv_2104_06748.question1Statement_of_isSphericallyCompletePair`.
- Theorem 2.3 (`main.tex`, lines 287–297 and 303–343):
  `Papers.arxiv_2104_06748.mapsTo_proximalSubset_of_isNoncyclicMap`,
  `Papers.arxiv_2104_06748.mem_proximalSubset_and_dist_eq_of_mem_inter_closedBall`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_minimalInvariantBallOn`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_or_minimalInvariantBall`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fourWay_dichotomy`.
- Corollary 2.8 (`main.tex`, lines 417–419; Kirk & Shahzad 2012, Theorem 11):
  `Papers.arxiv_2104_06748.exists_bestApproximation_fixedPt_or_minimalInvariantBall`.
- Theorem 2.9 (`main.tex`, lines 424–435):
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_hasWeakRegularProperty`.
- Corollary 2.10 (`main.tex`, lines 439–442):
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_isStrictlyContractiveOnOrbit`.
- Theorem 2.11 & preceding remark (`main.tex`, lines 444–449; Prieß-Crampe & Ribenboim 1993):
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOn.eq_of_isFixedPt`,
  `Papers.arxiv_2104_06748.existsUnique_fixedPt_of_isStrictlyContractive`,
  `Papers.arxiv_2104_06748.exists_bestProximityPair_fixedPt_of_isStrictlyContractive`.
- Corollary 2.12 (`main.tex`, lines 453–455; Kirk & Shahzad 2012, Corollary 12):
  `Papers.arxiv_2104_06748.existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive`,
  `Papers.arxiv_2104_06748.mem_of_isFixedPt_of_isStrictlyContractiveOn`.
- Section 3 Concluding remarks & Proposition 3.1 (`main.tex`, lines 459–476; Dovgoshey 2019,
  Proposition 1.2):
  `Papers.arxiv_2104_06748.exists_bestProximityPair_dist_apply_eq_setInfDist`,
  `Papers.arxiv_2104_06748.dist_apply_eq_setInfDist_of_isCyclicMap`,
  `Papers.arxiv_2104_06748.isBestProximityPoint_restrict_of_isCyclicMap`,
  `Papers.arxiv_2104_06748.closedBall_diam_eq_closedBall`,
  `Papers.arxiv_2104_06748.isLeast_radius_closedBall_diam`,
  `Papers.arxiv_2104_06748.inter_nonempty_and_setInfDist_eq_zero_of_closedBall`.

## Formalization Notes

- Corollaries 2.8 and 2.12 (`exists_bestApproximation_fixedPt_or_minimalInvariantBall` and
  `existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive`) include `hA : A.Nonempty`
  (since `SphericallyCompleteSpace ∅` holds vacuously while `A` must be nonempty to contain a
  fixed point or minimal invariant ball) and omit `b* ∉ A`. In Corollary 2.12, `b* ∈ M \ A` is
  contradictory with the remaining hypotheses (`mem_of_isFixedPt_of_isStrictlyContractiveOn` proves
  `b* ∈ A`); omitting it yields a strictly stronger, non-vacuous theorem.
- `existsUnique_fixedPt_of_isStrictlyContractive` assumes `[Nonempty M]`, and
  `isLeast_radius_closedBall_diam` assumes `hr : 0 ≤ r` (since `closedBall c r = ∅` for `r < 0`).
-/

public section

namespace Papers.arxiv_2104_06748

open Bornology Filter Function Metric NormedSpace Set TauCeti

/-! ### Nonemptiness of $A_0$ and equality $B_0 = B$ (`main.tex`, lines 188–221) -/

section Lemma1

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- In an ultrametric space, whenever $B$ is bounded with $\delta(B) \le \mathrm{dist}(A, B)$, every
$a_0 \in A_0$ and every $b \in B$ satisfy $d(a_0, b) = \mathrm{dist}(A, B)$. -/
theorem dist_eq_setInfDist_of_mem_proximalSubset {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {a₀ b : M} (ha₀ : a₀ ∈ proximalSubset A B) (hb : b ∈ B) :
    dist a₀ b = setInfDist A B := by
  obtain ⟨ha₀A, b₀, hb₀B, hdist₀⟩ := mem_proximalSubset_iff.mp ha₀
  have hle : dist a₀ b ≤ setInfDist A B := by
    calc
      dist a₀ b ≤ max (dist a₀ b₀) (dist b₀ b) := dist_triangle_max a₀ b₀ b
      _ ≤ max (setInfDist A B) (diam B) :=
        max_le_max hdist₀.le (dist_le_diam_of_mem hB_bdd hb₀B hb)
      _ = setInfDist A B := max_eq_left hdiam
  exact le_antisymm hle (setInfDist_le_dist ha₀A hb)

/-- In an ultrametric space, whenever $B$ is bounded with $\delta(B) \le \mathrm{dist}(A, B)$ and
$A_0 \ne \varnothing$, one has $B_0 = B$. -/
theorem proximalSubset_right_eq_of_nonempty {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) (hA₀ : (proximalSubset A B).Nonempty) :
    proximalSubset B A = B := by
  refine Subset.antisymm (proximalSubset_subset B A) fun b hb ↦ ?_
  obtain ⟨a₀, ha₀⟩ := hA₀
  exact mem_proximalSubset_symm_iff.mpr
    ⟨hb, a₀, (proximalSubset_subset A B) ha₀,
      dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam ha₀ hb⟩

/-- In an ultrametric space, any two points $a_1, a_2 \in A_0$ are at distance at most
$\mathrm{dist}(A, B)$ whenever $B$ is bounded with $\delta(B) \le \mathrm{dist}(A, B)$. -/
theorem dist_le_setInfDist_of_mem_proximalSubset {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {a₁ a₂ : M}
    (ha₁ : a₁ ∈ proximalSubset A B) (ha₂ : a₂ ∈ proximalSubset A B) :
    dist a₁ a₂ ≤ setInfDist A B := by
  obtain ⟨_, b, hbB, hdist₁⟩ := mem_proximalSubset_iff.mp ha₁
  have hdist₂ : dist a₂ b = setInfDist A B :=
    dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam ha₂ hbB
  calc
    dist a₁ a₂ ≤ max (dist a₁ b) (dist b a₂) := dist_triangle_max a₁ b a₂
    _ ≤ setInfDist A B := by
      rw [dist_comm b a₂, hdist₁, hdist₂, max_self]

/-- For any $a_0 \in A_0$, when $B$ is bounded and $\delta(B) \le \mathrm{dist}(A, B)$, the proximal
subset $A_0$ equals the relative closed ball $A \cap B(a_0, \mathrm{dist}(A, B))$. -/
theorem proximalSubset_eq_inter_closedBall {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {a₀ : M} (ha₀ : a₀ ∈ proximalSubset A B) :
    proximalSubset A B = A ∩ closedBall a₀ (setInfDist A B) := by
  ext a
  constructor
  · intro ha
    refine ⟨proximalSubset_subset A B ha, ?_⟩
    rw [mem_closedBall]
    exact dist_le_setInfDist_of_mem_proximalSubset hB_bdd hdiam ha ha₀
  · rintro ⟨haA, haB⟩
    obtain ⟨_, b₀, hb₀B, hdist₀⟩ := mem_proximalSubset_iff.mp ha₀
    rw [mem_closedBall] at haB
    refine mem_proximalSubset_iff.mpr ⟨haA, b₀, hb₀B, ?_⟩
    have hle : dist a b₀ ≤ setInfDist A B := by
      calc
        dist a b₀ ≤ max (dist a a₀) (dist a₀ b₀) := dist_triangle_max a a₀ b₀
        _ ≤ setInfDist A B := max_le haB hdist₀.le
    exact le_antisymm hle (setInfDist_le_dist haA hb₀B)

/-- If $A$ and $B$ are nonempty subsets of an ultrametric space $(M, d)$ such that $A$ is
proximinal, $B$ is bounded, and $\delta(B) \le \mathrm{dist}(A, B)$, then $A_0 \ne \varnothing$ and
$B_0 = B$. -/
theorem proximalSubset_nonempty_and_eq_of_isProximinal {A B : Set M} (hA : A.Nonempty)
    (hB : B.Nonempty) (hA_prox : IsProximinal A) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) :
    (proximalSubset A B).Nonempty ∧ proximalSubset B A = B := by
  have hA₀ : (proximalSubset A B).Nonempty := by
    by_cases h_eq : ∃ b ∈ B, ∃ b' ∈ B, ∃ a ∈ A, dist b b' = dist a b'
    · rcases h_eq with ⟨b, hb, b', hb', a, ha, hd_eq⟩
      have hle1 : setInfDist A B ≤ dist a b' := setInfDist_le_dist ha hb'
      have hle2 : dist a b' ≤ setInfDist A B := by
        rw [← hd_eq]
        exact (dist_le_diam_of_mem hB_bdd hb hb').trans hdiam
      exact ⟨a, mem_proximalSubset_iff.mpr ⟨ha, b', hb', le_antisymm hle2 hle1⟩⟩
    · push Not at h_eq
      have h_lt : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, dist b b' < dist a b' := by
        intro b hb b' hb' a ha
        have hle : dist b b' ≤ dist a b' :=
          ((dist_le_diam_of_mem hB_bdd hb hb').trans hdiam).trans (setInfDist_le_dist ha hb')
        exact lt_of_le_of_ne hle (h_eq b hb b' hb' a ha)
      have h_dist_eq : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, dist a b = dist a b' := by
        intro a ha b hb b' hb'
        have hlt : dist b' b < dist a b' := by
          simpa only [dist_comm b' b] using h_lt b hb b' hb' a ha
        have hne : dist a b' ≠ dist b' b := hlt.ne'
        calc
          dist a b = max (dist a b') (dist b' b) :=
            IsUltrametricDist.dist_eq_max_of_dist_ne_dist a b' b hne
          _ = dist a b' := max_eq_left hlt.le
      have ⟨b₀, hb₀⟩ := hB
      obtain ⟨a₀, ha₀A, ha₀_dist⟩ := isProximinal_iff.mp hA_prox b₀
      have hle : ∀ a ∈ A, ∀ b ∈ B, dist a₀ b₀ ≤ dist a b := by
        intro a ha b hb
        rw [h_dist_eq a ha b hb b₀ hb₀, dist_comm a₀ b₀, ha₀_dist, dist_comm a b₀]
        exact infDist_le_dist_of_mem ha
      have h_inf : dist a₀ b₀ = setInfDist A B := by
        refine le_antisymm ?_ (setInfDist_le_dist ha₀A hb₀)
        exact (le_setInfDist_iff hA hB).mpr hle
      exact ⟨a₀, mem_proximalSubset_iff.mpr ⟨ha₀A, b₀, hb₀, h_inf⟩⟩
  exact ⟨hA₀, proximalSubset_right_eq_of_nonempty hB_bdd hdiam hA₀⟩

/-- For a proximinal pair $(A, B)$ of an ultrametric space $(M, d)$ with $B$ bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, one has $A_0 \ne \varnothing$ and $B_0 = B$. -/
theorem proximalSubset_nonempty_and_eq_of_diam_le_setInfDist {A B : Set M}
    (hAB : IsProximinalPair A B) (hB_bdd : IsBounded B) (hdiam : diam B ≤ setInfDist A B) :
    (proximalSubset A B).Nonempty ∧ proximalSubset B A = B := by
  rcases isProximinalPair_iff.mp hAB with ⟨hA, hB, hA_prox, _⟩
  exact proximalSubset_nonempty_and_eq_of_isProximinal hA hB hA_prox hB_bdd hdiam

end Lemma1

/-! ### Spherical completeness of $(A_0, B_0)$ (`main.tex`, lines 243–283) -/

section Prop1

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- If $A$ is a spherically complete subspace of an ultrametric space $M$ and $B$ is a bounded
subset with $\delta(B) \le \mathrm{dist}(A, B)$, then $A_0 = \mathrm{proximalSubset}(A, B)$ is
spherically complete. -/
theorem sphericallyCompleteSpace_proximalSubset_left {A B : Set M} [SphericallyCompleteSpace A]
    (hB_bdd : IsBounded B) (hdiam : diam B ≤ setInfDist A B) :
    SphericallyCompleteSpace (proximalSubset A B) := by
  refine ⟨fun {c r} hr hballs ↦ ?_⟩
  let d : ℝ := setInfDist A B
  have hd₀ : 0 ≤ d := setInfDist_nonneg A B
  let cA : ℕ → A := fun n ↦ ⟨(c n : M), proximalSubset_subset A B (c n).2⟩
  let rA : ℕ → ℝ := fun n ↦ min d (r n)
  have hrA₀ : ∀ n : ℕ, 0 ≤ rA n := fun n ↦ le_min hd₀ (hr n)
  have hmem_iff : ∀ (n : ℕ) (x : M) (hxA : x ∈ A),
      (∃ hx₀ : x ∈ proximalSubset A B,
        (⟨x, hx₀⟩ : proximalSubset A B) ∈ closedBall (c n) (r n)) ↔
        (⟨x, hxA⟩ : A) ∈ closedBall (cA n) (rA n) := by
    intro n x hxA
    have hA₀_eq : proximalSubset A B = A ∩ closedBall (c n : M) d :=
      proximalSubset_eq_inter_closedBall hB_bdd hdiam (c n).2
    simp only [mem_closedBall, Subtype.dist_eq, cA, rA, le_min_iff]
    constructor
    · rintro ⟨hx₀, hxr⟩
      have hx_in : x ∈ A ∩ closedBall (c n : M) d := hA₀_eq ▸ hx₀
      exact ⟨mem_closedBall.mp hx_in.2, hxr⟩
    · rintro ⟨hxd, hxr⟩
      have hx₀ : x ∈ proximalSubset A B := by
        rw [hA₀_eq]
        exact ⟨hxA, mem_closedBall.mpr hxd⟩
      exact ⟨hx₀, hxr⟩
  have hballsA : Antitone (fun n : ℕ ↦ closedBall (cA n) (rA n)) := by
    intro m n hmn a ha
    obtain ⟨ha₀, han⟩ := (hmem_iff n a.1 a.2).mpr ha
    exact (hmem_iff m a.1 a.2).mp ⟨ha₀, hballs hmn han⟩
  obtain ⟨a, ha⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall hrA₀ hballsA
  obtain ⟨ha₀, _⟩ := (hmem_iff 0 a.1 a.2).mpr (mem_iInter.mp ha 0)
  refine ⟨⟨a.1, ha₀⟩, mem_iInter.mpr fun n ↦ ?_⟩
  obtain ⟨_, han⟩ := (hmem_iff n a.1 a.2).mpr (mem_iInter.mp ha n)
  exact han

/-- If $(A, B)$ is a spherically complete pair in an ultrametric space with $B$ bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, then $B_0 = \mathrm{proximalSubset}(B, A)$ is spherically
complete. -/
theorem sphericallyCompleteSpace_proximalSubset_right {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) :
    SphericallyCompleteSpace (proximalSubset B A) := by
  have hB₀ : proximalSubset B A = B :=
    (proximalSubset_nonempty_and_eq_of_diam_le_setInfDist hAB.isProximinalPair hB_bdd hdiam).2
  rcases isSphericallyCompletePair_iff.mp hAB with ⟨_, _, _, hB_sc⟩
  rwa [hB₀]

/-- For a spherically complete pair $(A, B)$ in an ultrametric space $(M, d)$ with $B$ bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, the pair $(A_0, B_0)$ is a nonempty spherically complete pair
of $M$. -/
theorem isSphericallyCompletePair_proximalSubset {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) :
    IsSphericallyCompletePair (proximalSubset A B) (proximalSubset B A) := by
  obtain ⟨hA₀, hB₀_eq⟩ :=
    proximalSubset_nonempty_and_eq_of_diam_le_setInfDist hAB.isProximinalPair hB_bdd hdiam
  rcases isSphericallyCompletePair_iff.mp hAB with ⟨_, hB, hA_sc, hB_sc⟩
  have hB₀ : (proximalSubset B A).Nonempty := hB₀_eq.symm ▸ hB
  refine isSphericallyCompletePair_iff.mpr ⟨hA₀, hB₀, ?_, ?_⟩
  · exact @sphericallyCompleteSpace_proximalSubset_left M _ _ A B hA_sc hB_bdd hdiam
  · exact hB₀_eq.symm ▸ hB_sc

/-- For a spherically complete pair $(A, B)$ in an ultrametric space with $B$ bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, there exists a best proximity pair $(a, b) \in A_0 \times B_0$
and $(A_0, B_0)$ is a proximinal pair. -/
theorem question1Statement_of_isSphericallyCompletePair {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) :
    Question1Statement A B := by
  have hA₀B₀ := isSphericallyCompletePair_proximalSubset hAB hB_bdd hdiam
  rcases isSphericallyCompletePair_iff.mp hA₀B₀ with ⟨⟨a, ha⟩, _, _, _⟩
  obtain ⟨b, hb, hdist⟩ := exists_mem_proximalSubset_of_mem ha
  have hpair : IsBestProximityPair A B (a, b) :=
    isBestProximityPair_iff.mpr
      ⟨proximalSubset_subset A B ha, proximalSubset_subset B A hb, hdist⟩
  exact question1Statement_iff.mpr ⟨⟨(a, b), hpair⟩, hA₀B₀.isProximinalPair⟩

end Prop1

/-! ### Nonexpansive best proximity pairs (`main.tex`, lines 287–419) -/

section Thm1

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

omit [IsUltrametricDist M] in
/-- If $T$ is a noncyclic nonexpansive mapping on $A \cup B$, then $T(A_0) \subseteq A_0$ and
$T(B_0) \subseteq B_0$. -/
theorem mapsTo_proximalSubset_of_isNoncyclicMap {A B : Set M} {T : M → M}
    (hnc : IsNoncyclicMap A B T) (hT : IsNonexpansiveOn (A ∪ B) T) :
    MapsTo T (proximalSubset A B) (proximalSubset A B) ∧
      MapsTo T (proximalSubset B A) (proximalSubset B A) := by
  rcases isNoncyclicMap_iff.mp hnc with ⟨hTA, hTB⟩
  have hT_le := isNonexpansiveOn_iff.mp hT
  constructor
  · intro x hx
    obtain ⟨hxA, y, hyB, hdist⟩ := mem_proximalSubset_iff.mp hx
    refine mem_proximalSubset_iff.mpr ⟨hTA hxA, T y, hTB hyB, ?_⟩
    have hle : dist (T x) (T y) ≤ setInfDist A B :=
      (hT_le (mem_union_left B hxA) (mem_union_right A hyB)).trans_eq hdist
    exact le_antisymm hle (setInfDist_le_dist (hTA hxA) (hTB hyB))
  · intro y hy
    obtain ⟨hyB, x, hxA, hdist⟩ := mem_proximalSubset_symm_iff.mp hy
    refine mem_proximalSubset_symm_iff.mpr ⟨hTB hyB, T x, hTA hxA, ?_⟩
    have hle : dist (T x) (T y) ≤ setInfDist A B :=
      (hT_le (mem_union_left B hxA) (mem_union_right A hyB)).trans_eq hdist
    exact le_antisymm hle (setInfDist_le_dist (hTA hxA) (hTB hyB))

/-- In an ultrametric space, if $B$ is bounded with $\delta(B) \le \mathrm{dist}(A, B)$,
$T(A_0) \subseteq A_0$, and $a^* \in A_0$, then every $u \in A \cap B(a^*, d(a^*, Ta^*))$ belongs to
$A_0$, and for every $v \in B$ one has $d(u, v) = \mathrm{dist}(A, B)$. -/
theorem mem_proximalSubset_and_dist_eq_of_mem_inter_closedBall {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M}
    (hTA₀ : MapsTo T (proximalSubset A B) (proximalSubset A B))
    {aStar : M} (haStar : aStar ∈ proximalSubset A B)
    {u : M} (hu : u ∈ A ∩ closedBall aStar (dist aStar (T aStar))) :
    u ∈ proximalSubset A B ∧ ∀ v ∈ B, dist u v = setInfDist A B := by
  have hTaStar : T aStar ∈ proximalSubset A B := hTA₀ haStar
  have hrad_le : dist aStar (T aStar) ≤ setInfDist A B :=
    dist_le_setInfDist_of_mem_proximalSubset hB_bdd hdiam haStar hTaStar
  have hu_in : u ∈ A ∩ closedBall aStar (setInfDist A B) :=
    ⟨hu.1, closedBall_subset_closedBall hrad_le hu.2⟩
  rw [← proximalSubset_eq_inter_closedBall hB_bdd hdiam haStar] at hu_in
  exact ⟨hu_in, fun v hv ↦ dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam hu_in hv⟩

/-- For a spherically complete pair $(A, B)$ in an ultrametric space $M$ with $B$ bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, and a noncyclic nonexpansive mapping $T$ on $A \cup B$, there
exists a best proximity pair $(a^*, b^*) \in A_0 \times B_0$ such that
$A \cap B(a^*, d(a^*, Ta^*))$ is a minimal $T$-invariant ball in $A$,
$B \cap B(b^*, d(b^*, Tb^*))$ is a minimal $T$-invariant ball in $B$, and
$d(u, v) = \mathrm{dist}(A, B)$ for all $u \in A \cap B(a^*, d(a^*, Ta^*))$ and
$v \in B \cap B(b^*, d(b^*, Tb^*))$. -/
theorem exists_bestProximityPair_minimalInvariantBallOn {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsNonexpansiveOn (A ∪ B) T) :
    ∃ aStar bStar : M,
      IsBestProximityPair A B (aStar, bStar) ∧
        IsMinimalInvariantBallOn A T aStar (dist aStar (T aStar)) ∧
          IsMinimalInvariantBallOn B T bStar (dist bStar (T bStar)) ∧
            ∀ u ∈ A ∩ closedBall aStar (dist aStar (T aStar)),
              ∀ v ∈ B ∩ closedBall bStar (dist bStar (T bStar)),
                dist u v = setInfDist A B := by
  have hA₀B₀ := isSphericallyCompletePair_proximalSubset hAB hB_bdd hdiam
  rcases isSphericallyCompletePair_iff.mp hA₀B₀ with ⟨⟨x, hx⟩, ⟨y, hy⟩, hA₀_sc, hB₀_sc⟩
  obtain ⟨hTA₀, hTB₀⟩ := mapsTo_proximalSubset_of_isNoncyclicMap hnc hT
  have hT_A₀ : IsNonexpansiveOn (proximalSubset A B) T :=
    hT.mono ((proximalSubset_subset A B).trans subset_union_left)
  have hT_B₀ : IsNonexpansiveOn (proximalSubset B A) T :=
    hT.mono ((proximalSubset_subset B A).trans subset_union_right)
  obtain ⟨aStar, haStar_mem, _, haStar_min₀⟩ :=
    @exists_minimalInvariantBallOn_subset_closedBall_dist_self M _ _ (proximalSubset A B) hA₀_sc T
      hTA₀ hT_A₀ x hx
  obtain ⟨bStar, hbStar_mem, _, hbStar_min₀⟩ :=
    @exists_minimalInvariantBallOn_subset_closedBall_dist_self M _ _ (proximalSubset B A) hB₀_sc T
      hTB₀ hT_B₀ y hy
  have haStar_A₀ : aStar ∈ proximalSubset A B := haStar_mem.1
  have hbStar_B₀ : bStar ∈ proximalSubset B A := hbStar_mem.1
  have hB₀_eq : proximalSubset B A = B :=
    (proximalSubset_nonempty_and_eq_of_diam_le_setInfDist hAB.isProximinalPair hB_bdd hdiam).2
  have hballA_eq :
      proximalSubset A B ∩ closedBall aStar (dist aStar (T aStar)) =
        A ∩ closedBall aStar (dist aStar (T aStar)) := by
    ext u
    constructor
    · rintro ⟨huA₀, huB⟩
      exact ⟨proximalSubset_subset A B huA₀, huB⟩
    · intro hu
      exact ⟨(mem_proximalSubset_and_dist_eq_of_mem_inter_closedBall hB_bdd hdiam hTA₀
        haStar_A₀ hu).1, hu.2⟩
  have haStar_min : IsMinimalInvariantBallOn A T aStar (dist aStar (T aStar)) := by
    rcases isMinimalInvariantBallOn_iff.mp haStar_min₀ with ⟨_, hr, hmaps, hdist⟩
    rw [hballA_eq] at hmaps hdist
    exact isMinimalInvariantBallOn_iff.mpr
      ⟨proximalSubset_subset A B haStar_A₀, hr, hmaps, hdist⟩
  have hbStar_min : IsMinimalInvariantBallOn B T bStar (dist bStar (T bStar)) := by
    simpa only [hB₀_eq] using hbStar_min₀
  have hpair : IsBestProximityPair A B (aStar, bStar) := by
    refine isBestProximityPair_iff.mpr
      ⟨proximalSubset_subset A B haStar_A₀, proximalSubset_subset B A hbStar_B₀, ?_⟩
    exact dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam haStar_A₀
      (proximalSubset_subset B A hbStar_B₀)
  refine ⟨aStar, bStar, hpair, haStar_min, hbStar_min, fun u hu v hv ↦ ?_⟩
  exact (mem_proximalSubset_and_dist_eq_of_mem_inter_closedBall hB_bdd hdiam hTA₀
    haStar_A₀ hu).2 v hv.1

omit [IsUltrametricDist M] in
/-- Any singleton subspace $\{b^*\} \subseteq M$ is spherically complete. -/
theorem sphericallyCompleteSpace_singleton (bStar : M) :
    SphericallyCompleteSpace ({bStar} : Set M) where
  nonempty_iInter_closedBall {c r} hr _ :=
    ⟨⟨bStar, mem_singleton bStar⟩, mem_iInter.mpr fun n ↦ by
      have hc : c n = ⟨bStar, mem_singleton bStar⟩ :=
        Subtype.ext (mem_singleton_iff.mp (c n).2)
      rw [hc]
      exact mem_closedBall_self (hr n)⟩

end Thm1

section Thm1Metric

variable {M : Type*} [MetricSpace M] [IsUltrametricDist M]

/-- Let $(A, B)$ be a spherically complete pair of an ultrametric space $M$ for which $B$ is bounded
and $\delta(B) \le \mathrm{dist}(A, B)$, and let $T : M \to M$ be a noncyclic nonexpansive mapping
on $A \cup B$. Then there exists a best proximity pair $(a^*, b^*) \in A \times B$ satisfying
$d(u, v) = \mathrm{dist}(A, B)$ for all $u \in A \cap B(a^*, d(a^*, Ta^*))$ and
$v \in B \cap B(b^*, d(b^*, Tb^*))$, and one of:
1. $a^*$ and $b^*$ are fixed points of $T$;
2. $a^*$ is a fixed point of $T$ and $B \cap B(b^*, d(b^*, Tb^*))$ is a minimal $T$-invariant ball
   in $B$ of positive radius, each point of which is a nearest point to $a^*$ in $B$;
3. $A \cap B(a^*, d(a^*, Ta^*))$ (with $d(a^*, Ta^*) > 0$) and $B \cap B(b^*, d(b^*, Tb^*))$ are
   minimal $T$-invariant balls in $A$ and $B$, respectively. -/
theorem exists_bestProximityPair_fixedPt_or_minimalInvariantBall {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsNonexpansiveOn (A ∪ B) T) :
    ∃ aStar bStar : M,
      IsBestProximityPair A B (aStar, bStar) ∧
        (∀ u ∈ A ∩ closedBall aStar (dist aStar (T aStar)),
          ∀ v ∈ B ∩ closedBall bStar (dist bStar (T bStar)),
            dist u v = setInfDist A B) ∧
        ((IsFixedPt T aStar ∧ IsFixedPt T bStar) ∨
          (IsFixedPt T aStar ∧ 0 < dist bStar (T bStar) ∧
            IsMinimalInvariantBallOn B T bStar (dist bStar (T bStar)) ∧
              ∀ v ∈ B ∩ closedBall bStar (dist bStar (T bStar)),
                IsBestApproximation B aStar v) ∨
          (0 < dist aStar (T aStar) ∧
            IsMinimalInvariantBallOn A T aStar (dist aStar (T aStar)) ∧
              IsMinimalInvariantBallOn B T bStar (dist bStar (T bStar)))) := by
  obtain ⟨aStar, bStar, hpair, ha_min, hb_min, hdist_all⟩ :=
    exists_bestProximityPair_minimalInvariantBallOn hAB hB_bdd hdiam hnc hT
  refine ⟨aStar, bStar, hpair, hdist_all, ?_⟩
  by_cases ha_fix : IsFixedPt T aStar
  · by_cases hb_fix : IsFixedPt T bStar
    · exact Or.inl ⟨ha_fix, hb_fix⟩
    · have hb_pos : 0 < dist bStar (T bStar) :=
        dist_pos.mpr fun h ↦ hb_fix h.symm
      refine Or.inr (Or.inl ⟨ha_fix, hb_pos, hb_min, fun v hv ↦ ?_⟩)
      have ha_self : aStar ∈ A ∩ closedBall aStar (dist aStar (T aStar)) :=
        ⟨(isBestProximityPair_iff.mp hpair).1, mem_closedBall_self dist_nonneg⟩
      have hdist_v : dist aStar v = setInfDist A B := hdist_all aStar ha_self v hv
      have hB_ne : B.Nonempty := (isSphericallyCompletePair_iff.mp hAB).2.1
      have hinf_eq : infDist aStar B = setInfDist A B := by
        refine le_antisymm ?_ (setInfDist_le_infDist ha_self.1 hB_ne)
        rw [← hdist_v]
        exact infDist_le_dist_of_mem hv.1
      exact isBestApproximation_iff.mpr ⟨hv.1, hdist_v.trans hinf_eq.symm⟩
  · have ha_pos : 0 < dist aStar (T aStar) :=
      dist_pos.mpr fun h ↦ ha_fix h.symm
    exact Or.inr (Or.inr ⟨ha_pos, ha_min, hb_min⟩)

/-- Explicit 4-way positive-radius dichotomy for noncyclic nonexpansive mappings on a spherically
complete pair $(A, B)$ with $B$ bounded and $\delta(B) \le \mathrm{dist}(A, B)$, separating fixed
points ($d(z, Tz) = 0$) from minimal $T$-invariant balls of strictly positive radius
($d(z, Tz) > 0$) on both $A$ and $B$. -/
theorem exists_bestProximityPair_fourWay_dichotomy {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsNonexpansiveOn (A ∪ B) T) :
    ∃ aStar bStar : M,
      IsBestProximityPair A B (aStar, bStar) ∧
        (∀ u ∈ A ∩ closedBall aStar (dist aStar (T aStar)),
          ∀ v ∈ B ∩ closedBall bStar (dist bStar (T bStar)),
            dist u v = setInfDist A B) ∧
        (IsFixedPt T aStar ∨
          (0 < dist aStar (T aStar) ∧
            IsMinimalInvariantBallOn A T aStar (dist aStar (T aStar)))) ∧
        (IsFixedPt T bStar ∨
          (0 < dist bStar (T bStar) ∧
            IsMinimalInvariantBallOn B T bStar (dist bStar (T bStar)))) := by
  obtain ⟨aStar, bStar, hpair, ha_min, hb_min, hdist_all⟩ :=
    exists_bestProximityPair_minimalInvariantBallOn hAB hB_bdd hdiam hnc hT
  refine ⟨aStar, bStar, hpair, hdist_all, ?_, ?_⟩
  · rcases eq_or_lt_of_le (dist_nonneg (x := aStar) (y := T aStar)) with h0 | hpos
    · exact Or.inl (dist_eq_zero.mp h0.symm).symm
    · exact Or.inr ⟨hpos, ha_min⟩
  · rcases eq_or_lt_of_le (dist_nonneg (x := bStar) (y := T bStar)) with h0 | hpos
    · exact Or.inl (dist_eq_zero.mp h0.symm).symm
    · exact Or.inr ⟨hpos, hb_min⟩

/-- Let $A$ be a nonempty spherically complete subspace of an ultrametric space $M$, and let
$b^* \in M$. Suppose $T : M \to M$ satisfies $Tb^* = b^*$, $T$ is nonexpansive on $A \cup \{b^*\}$,
and $A$ is $T$-invariant. Then either $T$ has a fixed point in $A$ which is a nearest point of $b^*$
in $A$, or $A$ contains a minimal $T$-invariant ball of positive radius, each point of which is a
nearest point to $b^*$ in $A$. -/
theorem exists_bestApproximation_fixedPt_or_minimalInvariantBall {A : Set M} (hA : A.Nonempty)
    [SphericallyCompleteSpace A] {bStar : M} {T : M → M} (hbStar : T bStar = bStar)
    (hT : IsNonexpansiveOn (A ∪ {bStar}) T) (hTA : MapsTo T A A) :
    (∃ aStar ∈ A, IsFixedPt T aStar ∧ IsBestApproximation A bStar aStar) ∨
      ∃ aStar ∈ A,
        0 < dist aStar (T aStar) ∧
          IsMinimalInvariantBallOn A T aStar (dist aStar (T aStar)) ∧
            ∀ u ∈ A ∩ closedBall aStar (dist aStar (T aStar)),
              IsBestApproximation A bStar u := by
  have hB_sc : SphericallyCompleteSpace ({bStar} : Set M) :=
    sphericallyCompleteSpace_singleton bStar
  have hAB : IsSphericallyCompletePair A ({bStar} : Set M) :=
    isSphericallyCompletePair_iff.mpr ⟨hA, singleton_nonempty bStar, inferInstance, hB_sc⟩
  have hB_bdd : IsBounded ({bStar} : Set M) := isBounded_singleton
  have hdiam : diam ({bStar} : Set M) ≤ setInfDist A ({bStar} : Set M) := by
    rw [diam_singleton]
    exact setInfDist_nonneg A {bStar}
  have hTB : MapsTo T ({bStar} : Set M) ({bStar} : Set M) := by
    intro y hy
    rw [mem_singleton_iff] at hy ⊢
    rw [hy, hbStar]
  have hnc : IsNoncyclicMap A ({bStar} : Set M) T := isNoncyclicMap_iff.mpr ⟨hTA, hTB⟩
  obtain ⟨aStar, b', hpair, hdist_all, ha_or, _⟩ :=
    exists_bestProximityPair_fourWay_dichotomy hAB hB_bdd hdiam hnc hT
  obtain ⟨haStarA, hb'B, _⟩ := isBestProximityPair_iff.mp hpair
  have hb'_eq : b' = bStar := mem_singleton_iff.mp hb'B
  have hb_self : bStar ∈ ({bStar} : Set M) ∩ closedBall b' (dist b' (T b')) := by
    rw [hb'_eq]
    exact ⟨mem_singleton bStar, mem_closedBall_self dist_nonneg⟩
  have hnear : ∀ u ∈ A ∩ closedBall aStar (dist aStar (T aStar)),
      IsBestApproximation A bStar u := by
    intro u hu
    have hdu : dist u bStar = setInfDist A {bStar} := hdist_all u hu bStar hb_self
    rw [setInfDist_singleton_right] at hdu
    exact isBestApproximation_iff.mpr ⟨hu.1, by simpa only [dist_comm] using hdu⟩
  rcases ha_or with ha_fix | ⟨hpos, ha_min⟩
  · left
    exact ⟨aStar, haStarA, ha_fix, hnear aStar ⟨haStarA, mem_closedBall_self dist_nonneg⟩⟩
  · right
    exact ⟨aStar, haStarA, hpos, ha_min, hnear⟩

end Thm1Metric

/-! ### Fixed-point proximity pairs (`main.tex`, lines 424–455) -/

section FixedPointProximityPairs

variable {M : Type*} [MetricSpace M] [IsUltrametricDist M]

/-- Let $(A, B)$ be a spherically complete pair of an ultrametric space $M$ for which $B$ is bounded
and $\delta(B) \le \mathrm{dist}(A, B)$. Suppose $T : M \to M$ is a noncyclic nonexpansive mapping
on $A \cup B$ which has the weak-regular property on $A \cup B$. Then there exist $a \in A$ and
$b \in B$ such that $Ta = a$, $Tb = b$, and $d(a, b) = \mathrm{dist}(A, B)$. -/
theorem exists_bestProximityPair_fixedPt_of_hasWeakRegularProperty {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsNonexpansiveOn (A ∪ B) T) (hreg : HasWeakRegularPropertyOn (A ∪ B) T) :
    Question2Statement A B T := by
  have hA₀B₀ := isSphericallyCompletePair_proximalSubset hAB hB_bdd hdiam
  rcases isSphericallyCompletePair_iff.mp hA₀B₀ with ⟨⟨x, hx⟩, ⟨y, hy⟩, hA₀_sc, hB₀_sc⟩
  obtain ⟨hTA₀, hTB₀⟩ := mapsTo_proximalSubset_of_isNoncyclicMap hnc hT
  have hsubA₀ : proximalSubset A B ⊆ A ∪ B :=
    (proximalSubset_subset A B).trans subset_union_left
  have hsubB₀ : proximalSubset B A ⊆ A ∪ B :=
    (proximalSubset_subset B A).trans subset_union_right
  obtain ⟨aStar, haStar_mem, haStar_fix⟩ :=
    @exists_fixedPt_in_inter_closedBall_of_hasWeakRegularPropertyOn M _ _ (proximalSubset A B)
      hA₀_sc T hTA₀ (hT.mono hsubA₀) (hreg.mono hsubA₀) x hx
  obtain ⟨bStar, hbStar_mem, hbStar_fix⟩ :=
    @exists_fixedPt_in_inter_closedBall_of_hasWeakRegularPropertyOn M _ _ (proximalSubset B A)
      hB₀_sc T hTB₀ (hT.mono hsubB₀) (hreg.mono hsubB₀) y hy
  have haStarA : aStar ∈ A := proximalSubset_subset A B haStar_mem.1
  have hbStarB : bStar ∈ B := proximalSubset_subset B A hbStar_mem.1
  have hdist : dist aStar bStar = setInfDist A B :=
    dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam haStar_mem.1 hbStarB
  exact question2Statement_iff.mpr ⟨aStar, haStarA, bStar, hbStarB, haStar_fix, hbStar_fix, hdist⟩

/-- Let $(A, B)$ be a spherically complete pair of an ultrametric space $M$ for which $B$ is bounded
and $\delta(B) \le \mathrm{dist}(A, B)$. Suppose $T : M \to M$ is a noncyclic nonexpansive mapping
on $A \cup B$ which is strictly contractive on orbit on $A \cup B$. Then there exist $a^* \in A$ and
$b^* \in B$ such that $Ta^* = a^*$, $Tb^* = b^*$, and $d(a^*, b^*) = \mathrm{dist}(A, B)$. -/
theorem exists_bestProximityPair_fixedPt_of_isStrictlyContractiveOnOrbit {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsNonexpansiveOn (A ∪ B) T) (horb : IsStrictlyContractiveOnOrbitOn (A ∪ B) T) :
    Question2Statement A B T :=
  exists_bestProximityPair_fixedPt_of_hasWeakRegularProperty hAB hB_bdd hdiam hnc hT
    (hT.hasWeakRegularPropertyOn_of_isStrictlyContractiveOnOrbitOn hnc.mapsTo_union horb)

/-- Let $(A, B)$ be a spherically complete pair of an ultrametric space $M$ for which $B$ is bounded
and $\delta(B) \le \mathrm{dist}(A, B)$. Suppose $T : M \to M$ is a noncyclic strictly contractive
mapping on $A \cup B$. Then there exist $a^* \in A$ and $b^* \in B$ such that $Ta^* = a^*$,
$Tb^* = b^*$, and $d(a^*, b^*) = \mathrm{dist}(A, B)$. -/
theorem exists_bestProximityPair_fixedPt_of_isStrictlyContractive {A B : Set M}
    (hAB : IsSphericallyCompletePair A B) (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hnc : IsNoncyclicMap A B T)
    (hT : IsStrictlyContractiveOn (A ∪ B) T) :
    Question2Statement A B T :=
  exists_bestProximityPair_fixedPt_of_isStrictlyContractiveOnOrbit hAB hB_bdd hdiam hnc
    hT.isNonexpansiveOn (hT.isStrictlyContractiveOnOrbitOn hnc.mapsTo_union)

omit [IsUltrametricDist M] in
/-- Uniqueness of fixed points on $A \subseteq M$ for a mapping that is strictly contractive on
$A$. -/
theorem IsStrictlyContractiveOn.eq_of_isFixedPt {A : Set M} {T : M → M}
    (hT : IsStrictlyContractiveOn A T) {x y : M} (hxA : x ∈ A) (hyA : y ∈ A)
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) : x = y := by
  by_contra hne
  have hlt := isStrictlyContractiveOn_iff.mp hT hxA hyA hne
  rw [hx.eq, hy.eq] at hlt
  exact hlt.false

/-- Any strictly contractive mapping on a nonempty spherically complete ultrametric space has a
unique fixed point. -/
theorem existsUnique_fixedPt_of_isStrictlyContractive [Nonempty M] [SphericallyCompleteSpace M]
    {T : M → M} (hT : IsStrictlyContractive T) :
    ∃! x : M, IsFixedPt T x := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hreg : HasWeakRegularProperty T :=
    hT.isNonexpansive.hasWeakRegularProperty_of_isStrictlyContractiveOnOrbit
      hT.isStrictlyContractiveOnOrbit
  obtain ⟨z, _, hz_fix⟩ := exists_fixedPt_of_hasWeakRegularProperty hT.isNonexpansive hreg x₀
  refine ⟨z, hz_fix, fun y hy_fix ↦ ?_⟩
  by_contra hne
  have hlt := isStrictlyContractive_iff.mp hT hne
  rw [hy_fix.eq, hz_fix.eq] at hlt
  exact hlt.false

/-- Let $A$ be a nonempty spherically complete subspace of an ultrametric space $M$ and suppose
$T : M \to M$ has a fixed point $b^* \in M$. Assume that $T$ is strictly contractive on
$A \cup \{b^*\}$ and $A$ is $T$-invariant. Then there exists a unique fixed point $a^* \in A$ of
$T$, and $a^*$ is a nearest point of $b^*$ in $A$. -/
theorem existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive {A : Set M}
    (hA : A.Nonempty) [SphericallyCompleteSpace A] {bStar : M} {T : M → M}
    (hbStar : T bStar = bStar) (hT : IsStrictlyContractiveOn (A ∪ {bStar}) T)
    (hTA : MapsTo T A A) :
    ∃! aStar : M, aStar ∈ A ∧ IsFixedPt T aStar ∧ IsBestApproximation A bStar aStar := by
  have hB_sc : SphericallyCompleteSpace ({bStar} : Set M) :=
    sphericallyCompleteSpace_singleton bStar
  have hAB : IsSphericallyCompletePair A ({bStar} : Set M) :=
    isSphericallyCompletePair_iff.mpr ⟨hA, singleton_nonempty bStar, inferInstance, hB_sc⟩
  have hB_bdd : IsBounded ({bStar} : Set M) := isBounded_singleton
  have hdiam : diam ({bStar} : Set M) ≤ setInfDist A ({bStar} : Set M) := by
    rw [diam_singleton]
    exact setInfDist_nonneg A {bStar}
  have hTB : MapsTo T ({bStar} : Set M) ({bStar} : Set M) := by
    intro y hy
    rw [mem_singleton_iff] at hy ⊢
    rw [hy, hbStar]
  have hnc : IsNoncyclicMap A ({bStar} : Set M) T := isNoncyclicMap_iff.mpr ⟨hTA, hTB⟩
  obtain ⟨aStar, haStarA, b', hb'B, haStar_fix, _, hdist⟩ :=
    question2Statement_iff.mp
      (exists_bestProximityPair_fixedPt_of_isStrictlyContractive hAB hB_bdd hdiam hnc hT)
  have hb'_eq : b' = bStar := mem_singleton_iff.mp hb'B
  rw [hb'_eq, setInfDist_singleton_right, dist_comm] at hdist
  have hT_A : IsStrictlyContractiveOn A T := hT.mono subset_union_left
  refine ⟨aStar, ⟨haStarA, haStar_fix, isBestApproximation_iff.mpr ⟨haStarA, hdist⟩⟩, ?_⟩
  rintro a' ⟨ha'A, ha'_fix, _⟩
  exact hT_A.eq_of_isFixedPt ha'A haStarA ha'_fix haStar_fix

/-- Under the standing hypotheses of Corollary 2.12 (`main.tex`, lines 453–455)—$A$ nonempty
and spherically complete, $Tb^* = b^*$, $T$ strictly contractive on $A \cup \{b^*\}$, and
$T(A) \subseteq A$—the fixed point $b^*$ is forced to lie in $A$ (showing that the source
condition $b^* \in M \setminus A$ is contradictory with the remaining assumptions). -/
theorem mem_of_isFixedPt_of_isStrictlyContractiveOn {A : Set M} (hA : A.Nonempty)
    [SphericallyCompleteSpace A] {bStar : M} {T : M → M} (hbStar : T bStar = bStar)
    (hT : IsStrictlyContractiveOn (A ∪ {bStar}) T) (hTA : MapsTo T A A) :
    bStar ∈ A := by
  obtain ⟨aStar, ⟨haStarA, haStar_fix, _⟩, _⟩ :=
    existsUnique_bestApproximation_fixedPt_of_isStrictlyContractive hA hbStar hT hTA
  have heq : aStar = bStar :=
    hT.eq_of_isFixedPt (subset_union_left haStarA) (subset_union_right (mem_singleton bStar))
      haStar_fix hbStar
  rwa [← heq]

end FixedPointProximityPairs

/-! ### Concluding remarks and Dovgoshey's ball diameter proposition (`main.tex`, L457–476) -/

section ConcludingRemarks

variable {M : Type*} [PseudoMetricSpace M] [IsUltrametricDist M]

/-- If $(A, B)$ is a proximinal pair in an ultrametric space and $B$ is bounded with
$\delta(B) \le \mathrm{dist}(A, B)$, then for any mapping $T : M \to M$ with $T(B) \subseteq B$,
there exists a best proximity pair $(a^*, b^*) \in A_0 \times B_0$ such that
$d(a^*, Tb^*) = \mathrm{dist}(A, B)$. -/
theorem exists_bestProximityPair_dist_apply_eq_setInfDist {A B : Set M}
    (hAB : IsProximinalPair A B) (hB_bdd : IsBounded B) (hdiam : diam B ≤ setInfDist A B)
    {T : M → M} (hTB : MapsTo T B B) :
    ∃ aStar ∈ proximalSubset A B, ∃ bStar ∈ proximalSubset B A,
      IsBestProximityPair A B (aStar, bStar) ∧ dist aStar (T bStar) = setInfDist A B := by
  obtain ⟨⟨aStar, haStar⟩, _⟩ :=
    proximalSubset_nonempty_and_eq_of_diam_le_setInfDist hAB hB_bdd hdiam
  obtain ⟨bStar, hbStar, hdist⟩ := exists_mem_proximalSubset_of_mem haStar
  have hbStarB : bStar ∈ B := proximalSubset_subset B A hbStar
  have hTbStar : T bStar ∈ B := hTB hbStarB
  have hpair : IsBestProximityPair A B (aStar, bStar) :=
    isBestProximityPair_iff.mpr ⟨proximalSubset_subset A B haStar, hbStarB, hdist⟩
  refine ⟨aStar, haStar, bStar, hbStar, hpair, ?_⟩
  exact dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam haStar hTbStar

/-- For any cyclic mapping $T$ on $(A, B)$ (i.e. $T(A) \subseteq B$ and $T(B) \subseteq A$, without
any nonexpansiveness assumption) in an ultrametric space, if $B$ is bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, then every $a^* \in A_0$ satisfies
$d(a^*, Ta^*) = \mathrm{dist}(A, B)$. -/
theorem dist_apply_eq_setInfDist_of_isCyclicMap {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hcyc : IsCyclicMap A B T)
    {aStar : M} (haStar : aStar ∈ proximalSubset A B) :
    dist aStar (T aStar) = setInfDist A B := by
  have haStarA : aStar ∈ A := proximalSubset_subset A B haStar
  have hTaStarB : T aStar ∈ B := (isCyclicMap_iff.mp hcyc).1 haStarA
  exact dist_eq_setInfDist_of_mem_proximalSubset hB_bdd hdiam haStar hTaStarB

/-- For any cyclic mapping $T$ on $(A, B)$ in an ultrametric space, if $B$ is bounded and
$\delta(B) \le \mathrm{dist}(A, B)$, then every $a^* \in A_0$ is a best proximity point of the
restricted mapping $T|_A : A \to B$ (`Metric.IsBestProximityPoint`). -/
theorem isBestProximityPoint_restrict_of_isCyclicMap {A B : Set M} (hB_bdd : IsBounded B)
    (hdiam : diam B ≤ setInfDist A B) {T : M → M} (hcyc : IsCyclicMap A B T)
    {aStar : M} (haStar : aStar ∈ proximalSubset A B) :
    IsBestProximityPoint A B ((isCyclicMap_iff.mp hcyc).1.restrict T A B)
      ⟨aStar, proximalSubset_subset A B haStar⟩ := by
  rw [isBestProximityPoint_iff]
  exact dist_apply_eq_setInfDist_of_isCyclicMap hB_bdd hdiam hcyc haStar

/-- In an ultrametric space $(M, d)$, for any closed ball $B = B(c, r)$ and any $b \in B$, one has
$B = B(b, \delta(B))$ where $\delta(B) = \mathrm{diam}(B)$. -/
theorem closedBall_diam_eq_closedBall {c b : M} {r : ℝ} (hb : b ∈ closedBall c r) :
    closedBall b (diam (closedBall c r)) = closedBall c r := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hb)
  have hdiam_le : diam (closedBall c r) ≤ r := by
    refine diam_le_of_forall_dist_le hr fun x hx y hy ↦ ?_
    rw [mem_closedBall] at hx hy
    calc
      dist x y ≤ max (dist x c) (dist c y) := dist_triangle_max x c y
      _ ≤ r := max_le hx (by simpa only [dist_comm] using hy)
  refine Subset.antisymm ?_ ?_
  · exact (closedBall_subset_closedBall hdiam_le).trans
      (IsUltrametricDist.closedBall_eq_of_mem hb).symm.subset
  · intro x hx
    rw [mem_closedBall]
    exact dist_le_diam_of_mem isBounded_closedBall hx hb

/-- In an ultrametric space $(M, d)$, for any closed ball $B = B(c, r)$ with $r \ge 0$, the diameter
$\delta(B)$ is the least nonnegative radius $s$ for which $B(c, s) = B(c, r)$ ("the actual radius of
$B$ is equal to the diameter of $B$"). -/
theorem isLeast_radius_closedBall_diam {c : M} {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {s : ℝ | 0 ≤ s ∧ closedBall c s = closedBall c r} (diam (closedBall c r)) := by
  refine ⟨⟨diam_nonneg, closedBall_diam_eq_closedBall (mem_closedBall_self hr)⟩, ?_⟩
  rintro s ⟨hs, hs_eq⟩
  rw [← hs_eq]
  refine diam_le_of_forall_dist_le hs fun x hx y hy ↦ ?_
  rw [mem_closedBall] at hx hy
  calc
    dist x y ≤ max (dist x c) (dist c y) := dist_triangle_max x c y
    _ ≤ s := max_le hx (by simpa only [dist_comm] using hy)

/-- If $B = B(c, r)$ is a closed ball in an ultrametric space, $A_0 \ne \varnothing$, and
$\mathrm{dist}(A, B) \le \delta(B)$ (in particular if $\delta(B) > \mathrm{dist}(A, B)$), then
$A \cap B \ne \varnothing$ and $\mathrm{dist}(A, B) = 0$. -/
theorem inter_nonempty_and_setInfDist_eq_zero_of_closedBall {A : Set M} {c : M} {r : ℝ}
    (hA₀ : (proximalSubset A (closedBall c r)).Nonempty)
    (hdiam : setInfDist A (closedBall c r) ≤ diam (closedBall c r)) :
    (A ∩ closedBall c r).Nonempty ∧ setInfDist A (closedBall c r) = 0 := by
  obtain ⟨aStar, haStar⟩ := hA₀
  obtain ⟨haStarA, bStar, hbStarB, hdist⟩ := mem_proximalSubset_iff.mp haStar
  have haStar_in_B : aStar ∈ closedBall c r := by
    rw [← closedBall_diam_eq_closedBall hbStarB, mem_closedBall]
    exact hdist.le.trans hdiam
  have hinter : (A ∩ closedBall c r).Nonempty := ⟨aStar, haStarA, haStar_in_B⟩
  exact ⟨hinter, setInfDist_eq_zero_of_inter_nonempty hinter⟩

end ConcludingRemarks

end Papers.arxiv_2104_06748
