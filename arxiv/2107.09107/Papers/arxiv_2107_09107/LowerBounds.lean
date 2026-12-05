module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie de Koninck, Nicolas Doyon, and
   William Verreault, "Repetitions of multinomial coefficients and a generalization of Singmaster's
   conjecture", arXiv:2107.09107 (v1), https://arxiv.org/abs/2107.09107 (Integers 21 (2021), A34).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2107_09107.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic and Explicit Lower Bounds on Multinomial Multiplicities

This module formalizes Section 2.2 (Propositions 2, 3, and 4) and the explicit numerical
lower-bound witnesses at $a = 2671465728531600$ from de Koninck, Doyon, and Verreault,
*Repetitions of multinomial coefficients and a generalization of Singmaster's conjecture*
(`arXiv:2107.09107v1`), under standard Lean axioms.

## Main declarations

- `permOrbit`, `card_permOrbit_of_injective`, and `card_permOrbit_of_unique_collision`:
  permutation orbit of a $k$-tuple and exact orbit cardinalities $k!$ (for injective tuples) and
  $k! / 2$ (for tuples with a single repeated pair).
- `prop2Tuple`, `prop2Coeff`, and `isBigO_rpow_card_le_factorial_multinomialMultiplicity`
  (Proposition 2): for every $k > 2$,
  $\#\{a \le x : N_k(a) \ge k!\} \gg x^{2 / ((k - 1)(k - 2))}$.
- `prop3Tuple1`, `prop3Tuple2`, `prop3Coeff`, and
  `infinite_setOf_two_mul_factorial_add_le_multinomialMultiplicity` (Proposition 3): for every
  $k \ge 4$, infinitely many $a$ satisfy $N_k(a) \ge 2 k! + k(k - 1)$.
- `errata_prop4_fourth_denominator_mismatch`: explicit verification that the fourth denominator
  written in the source proof of Proposition 4 has $8$ arguments summing to $73 \ne 72$.
- `prop4Tuple1`–`prop4Tuple5`, `prop4Coeff`, and
  `infinite_setOf_seven_halves_factorial_add_le_multinomialMultiplicity` (Proposition 4): for
  every $k \ge 7$, infinitely many $a$ satisfy $N_k(a) \ge 7 k! / 2 + k(k - 1)$, established via
  five sum-$29$ $6$-tuples sharing factorial product $0! 1! 4! 6! 7! 11!$.
- `recordMultinomialWitness`, `thirty_le_multinomialMultiplicity_three_witness`, and
  `one_hundred_eighty_le_multinomialMultiplicity_four_witness`: explicit witnesses $N_3(a) \ge 30$
  and $N_4(a) \ge 180$ at $a = 2671465728531600$.

## Source correspondence

Source file: `main.tex` (`arXiv:2107.09107v1`):

- Proposition 2 (`\label{prop:2}`, lines 399--427): `prop2Tuple`, `prop2Coeff`, `sum_prop2Tuple`,
  `injective_prop2Tuple`, `factorial_le_multinomialMultiplicity_prop2Coeff`,
  `strictMono_prop2Coeff`, `prop2Coeff_le_pow`,
  `isBigO_rpow_card_le_factorial_multinomialMultiplicity`.
- Proposition 3 (`\label{prop:3}`, lines 430--456): `prop3Tuple1`, `prop3Tuple2`, `prop3Coeff`,
  `two_mul_factorial_add_le_multinomialMultiplicity_prop3Coeff`,
  `infinite_setOf_two_mul_factorial_add_le_multinomialMultiplicity`.
- Proposition 4 (`\label{prop:4}`, lines 459--500): `errata_prop4_fourth_denominator_mismatch`,
  `prop4Tuple1`–`prop4Tuple5`, `prop4Coeff`,
  `seven_halves_factorial_add_le_multinomialMultiplicity_prop4Coeff`,
  `infinite_setOf_seven_halves_factorial_add_le_multinomialMultiplicity`.
- Numerical lower bounds (lines 502--510): `recordMultinomialWitness`,
  `thirty_le_multinomialMultiplicity_three_witness`,
  `one_hundred_eighty_le_multinomialMultiplicity_four_witness`.
-/

@[expose] public section

open Nat
open scoped BigOperators

namespace Papers.arxiv_2107_09107

/-! ### 1. Permutation orbits and fiber sizes -/

/-- The finset of all coordinate permutations $u \circ \sigma$ ($\sigma \in S_k$) of a $k$-tuple
$u : \mathrm{Fin}\, k \to \mathbb{N}$. -/
def permOrbit (k : ℕ) (u : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ)

/-- Unfolding identity for `permOrbit`. -/
theorem permOrbit_def (k : ℕ) (u : Fin k → ℕ) :
    permOrbit k u = Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ u ∘ σ) :=
  rfl

/-- Membership characterization for `permOrbit`. -/
@[simp, grind =]
theorem mem_permOrbit {k : ℕ} {u v : Fin k → ℕ} :
    v ∈ permOrbit k u ↔ ∃ σ : Equiv.Perm (Fin k), u ∘ σ = v := by
  simp [permOrbit_def]

/-- Every tuple in `permOrbit k u` has the same multinomial coefficient as $u$, and hence lies in
`multinomialFinset k a` whenever $a = \binom{\sum_i u_i}{u_0, \ldots, u_{k-1}} > 1$. -/
theorem permOrbit_subset_multinomialFinset {k a : ℕ} {u : Fin k → ℕ} (ha : 1 < a)
    (hu : Nat.multinomial Finset.univ u = a) :
    permOrbit k u ⊆ multinomialFinset k a := by
  intro v hv
  rcases mem_permOrbit.mp hv with ⟨σ, rfl⟩
  rw [mem_multinomialFinset_of_one_lt ha, multinomial_comp_equiv, hu]

/-- If $u : \mathrm{Fin}\, k \to \mathbb{N}$ has pairwise distinct entries, its permutation orbit
has cardinality $k!$. -/
theorem card_permOrbit_of_injective {k : ℕ} {u : Fin k → ℕ} (hu : Function.Injective u) :
    (permOrbit k u).card = k.factorial := by
  rw [permOrbit_def, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  intro σ₁ σ₂ heq
  exact Equiv.ext fun i ↦ hu (congrFun heq i)

/-- For every $k \ge 2$, $2$ divides $k!$. -/
theorem two_dvd_factorial_of_two_le {k : ℕ} (hk : 2 ≤ k) : 2 ∣ k.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have h2 : 2 ∣ (m + 1 + 1) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨(c + 1) * (2 * c + 1), by ring⟩
    · exact ⟨(2 * c + 3) * (c + 1), by ring⟩
  rcases h2 with ⟨q, hq⟩
  exact ⟨q * m.factorial, by nlinarith⟩

/-- If $u : \mathrm{Fin}\, k \to \mathbb{N}$ has a unique repeated pair of coordinates
$u_{i_0} = u_{j_0}$ ($i_0 \ne j_0$), each fiber of $\sigma \mapsto u \circ \sigma$ has size $2$,
so its permutation orbit has cardinality $k! / 2$. -/
theorem card_permOrbit_of_unique_collision {k : ℕ} {u : Fin k → ℕ} {i₀ j₀ : Fin k}
    (hij : i₀ ≠ j₀) (hu : u i₀ = u j₀)
    (huniq : ∀ i j : Fin k, u i = u j → i = j ∨ (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) :
    (permOrbit k u).card = k.factorial / 2 := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap i₀ j₀
  have hu_tau : u ∘ τ = u := by
    ext x
    simp only [Function.comp_apply, τ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hu]
    · rw [h2, hu]
    · rfl
  have hfiber : ∀ σ : Equiv.Perm (Fin k),
      Finset.univ.filter (fun σ' : Equiv.Perm (Fin k) ↦ u ∘ σ' = u ∘ σ) = {σ, τ * σ} := by
    intro σ
    ext σ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro heq
      by_cases h0 : σ' (σ⁻¹ i₀) = i₀
      · left
        refine Equiv.ext fun x ↦ ?_
        have hx : u (σ' x) = u (σ x) := congrFun heq x
        rcases huniq (σ' x) (σ x) hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · have hxi : x = σ⁻¹ j₀ := σ.injective (by simp [h2])
          have hne : σ' (σ⁻¹ j₀) ≠ σ' (σ⁻¹ i₀) :=
            σ'.injective.ne (σ⁻¹.injective.ne hij.symm)
          rw [← hxi, h1, h0] at hne
          exact absurd rfl hne
        · have hxi : x = σ⁻¹ i₀ := σ.injective (by simp [h2])
          rw [hxi, h0] at h1
          exact absurd h1 hij
      · right
        have h0j : σ' (σ⁻¹ i₀) = j₀ := by
          have hx : u (σ' (σ⁻¹ i₀)) = u i₀ := by
            simpa using congrFun heq (σ⁻¹ i₀)
          rcases huniq (σ' (σ⁻¹ i₀)) i₀ hx with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h h0
          · exact absurd h2 hij
          · exact h1
        refine Equiv.ext fun x ↦ ?_
        simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_def]
        have hx : u (σ' x) = u (σ x) := congrFun heq x
        rcases huniq (σ' x) (σ x) hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hxi : σ x = i₀
          · have hx' : x = σ⁻¹ i₀ := σ.injective (by simp [hxi])
            subst hx'
            exact absurd (h.trans hxi) h0
          · by_cases hxj : σ x = j₀
            · have hx' : x = σ⁻¹ j₀ := σ.injective (by simp [hxj])
              subst hx'
              have hne : σ' (σ⁻¹ j₀) ≠ σ' (σ⁻¹ i₀) :=
                σ'.injective.ne (σ⁻¹.injective.ne hij.symm)
              rw [h, hxj, h0j] at hne
              exact absurd rfl hne
            · simp [h, hxi, hxj]
        · simp [h1, h2, hij.symm]
        · simp [h1, h2]
    · rintro (rfl | rfl)
      · rfl
      · change u ∘ (τ ∘ σ) = u ∘ σ
        rw [← Function.comp_assoc, hu_tau]
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
      ∑ v ∈ permOrbit k u,
        (Finset.univ.filter (fun σ' : Equiv.Perm (Fin k) ↦ u ∘ σ' = v)).card :=
    Finset.card_eq_sum_card_fiberwise fun σ _ ↦
      mem_permOrbit.mpr ⟨σ, rfl⟩
  have htwo : ∀ v ∈ permOrbit k u,
      (Finset.univ.filter (fun σ' : Equiv.Perm (Fin k) ↦ u ∘ σ' = v)).card = 2 := by
    intro v hv
    rcases mem_permOrbit.mp hv with ⟨σ, rfl⟩
    rw [hfiber σ, Finset.card_pair]
    intro hne
    have h0 : i₀ = j₀ := by
      have h1 := Equiv.Perm.congr_fun hne (σ⁻¹ i₀)
      simpa [τ] using h1
    exact hij h0
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul] at hsum
  omega

private def entryCount {k : ℕ} (u : Fin k → ℕ) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin k ↦ u i = c)).card

private lemma entryCount_comp_equiv {k : ℕ} (σ : Equiv.Perm (Fin k)) (u : Fin k → ℕ) (c : ℕ) :
    entryCount (u ∘ σ) c = entryCount u c := by
  simp only [entryCount, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i ↦ if u i = c then 1 else 0)

private lemma disjoint_permOrbit_of_entryCount_ne {k : ℕ} {u v : Fin k → ℕ} {c : ℕ}
    (hc : entryCount u c ≠ entryCount v c) :
    Disjoint (permOrbit k u) (permOrbit k v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases mem_permOrbit.mp hwu with ⟨σ₁, rfl⟩
  rcases mem_permOrbit.mp hwv with ⟨σ₂, h2⟩
  have h1 := entryCount_comp_equiv σ₁ u c
  have h2' := entryCount_comp_equiv σ₂ v c
  rw [h2] at h2'
  exact hc (h1.symm.trans h2')

private def twoSupportFinset (k a : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.univ : Finset (Fin k)).offDiag.image (fun p ↦ twoSupportTuple k p.1 p.2 (a - 1) 1)

private lemma twoSupportFinset_subset_multinomialFinset {k a : ℕ} (ha : 2 < a) :
    twoSupportFinset k a ⊆ multinomialFinset k a := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
  rw [Finset.mem_offDiag] at hp
  rw [mem_multinomialFinset_of_one_lt (by omega : 1 < a)]
  exact multinomial_twoSupportTuple_sub_one hp.2.2 (by omega)

private lemma card_twoSupportFinset {k a : ℕ} (hk : 2 ≤ k) (ha : 2 < a) :
    (twoSupportFinset k a).card = k * (k - 1) := by
  have hoff : (Finset.univ : Finset (Fin k)).offDiag.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    set r := k - 1
    have hr : k = r + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hk)).symm
    rw [hr, show (r + 1) * (r + 1) = r * (r + 1) + (r + 1) by ring, Nat.add_sub_cancel, mul_comm]
  rw [twoSupportFinset, Finset.card_image_of_injOn, hoff]
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_offDiag] at hp₁ hp₂
  have hi : p₁.1 = p₂.1 := by
    have h1 := congrFun heq p₁.1
    simp only [twoSupportTuple_apply, ↓reduceIte] at h1
    split_ifs at h1 with h12 <;> first | exact h12 | omega
  have hj : p₁.2 = p₂.2 := by
    have h2 := congrFun heq p₁.2
    have hne1 : p₁.2 ≠ p₁.1 := hp₁.2.2.symm
    have hne2 : p₁.2 ≠ p₂.1 := hi ▸ hne1
    simp only [twoSupportTuple_apply, hne1, hne2, ↓reduceIte] at h2
    split_ifs at h2 with h22
    exact h22
  exact Prod.ext hi hj

private lemma sub_two_le_entryCount_twoSupport {k a : ℕ} {i j : Fin k} (hij : i ≠ j) :
    k - 2 ≤ entryCount (twoSupportTuple k i j (a - 1) 1) 0 := by
  have hsub : (Finset.univ \ ({i, j} : Finset (Fin k))) ⊆
      Finset.univ.filter (fun l : Fin k ↦ twoSupportTuple k i j (a - 1) 1 l = 0) := by
    intro l hl
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hl
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ l, by simp [twoSupportTuple_apply, hl.1, hl.2]⟩
  have hcard_sdiff : k - 2 ≤ (Finset.univ \ ({i, j} : Finset (Fin k))).card := by
    have hle := Finset.le_card_sdiff ({i, j} : Finset (Fin k)) (Finset.univ : Finset (Fin k))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij] at hle
    exact hle
  exact hcard_sdiff.trans (Finset.card_le_card hsub)

private lemma disjoint_permOrbit_twoSupportFinset {k a : ℕ} {u : Fin k → ℕ}
    (hu0 : entryCount u 0 < k - 2) :
    Disjoint (permOrbit k u) (twoSupportFinset k a) := by
  rw [Finset.disjoint_left]
  intro w hwu hwt
  rcases mem_permOrbit.mp hwu with ⟨σ, rfl⟩
  rcases Finset.mem_image.mp hwt with ⟨p, hp, hp_eq⟩
  rw [Finset.mem_offDiag] at hp
  have hle := sub_two_le_entryCount_twoSupport (a := a) hp.2.2
  rw [hp_eq, entryCount_comp_equiv] at hle
  omega

private lemma disjoint_foldr_union {α : Type*} [DecidableEq α] {S : Finset α} :
    ∀ {L : List (Finset α)}, (∀ T ∈ L, Disjoint S T) → Disjoint S (L.foldr (· ∪ ·) ∅)
  | [], _ => Finset.disjoint_empty_right S
  | T :: L, h => by
      rw [List.foldr_cons, Finset.disjoint_union_right]
      exact ⟨h T (List.mem_cons_self ..),
        disjoint_foldr_union fun R hR ↦ h R (List.mem_cons_of_mem _ hR)⟩

private lemma foldr_union_subset {α : Type*} [DecidableEq α] {U : Finset α} :
    ∀ {L : List (Finset α)}, (∀ T ∈ L, T ⊆ U) → L.foldr (· ∪ ·) ∅ ⊆ U
  | [], _ => Finset.empty_subset U
  | T :: L, h => by
      rw [List.foldr_cons]
      exact Finset.union_subset (h T (List.mem_cons_self ..))
        (foldr_union_subset fun R hR ↦ h R (List.mem_cons_of_mem _ hR))

private lemma card_foldr_union_eq_sum {α : Type*} [DecidableEq α] :
    ∀ {L : List (Finset α)}, L.Pairwise Disjoint →
      (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum
  | [], _ => rfl
  | T :: L, hp => by
      rw [List.pairwise_cons] at hp
      rw [List.foldr_cons, List.map_cons, List.sum_cons,
        Finset.card_union_of_disjoint (disjoint_foldr_union hp.1),
        card_foldr_union_eq_sum hp.2]

private lemma sum_card_le_of_pairwise_disjoint {α : Type*} {U : Finset α}
    {L : List (Finset α)} (hp : L.Pairwise Disjoint) (hsub : ∀ S ∈ L, S ⊆ U) :
    (L.map Finset.card).sum ≤ U.card := by
  classical
  rw [← card_foldr_union_eq_sum hp]
  exact Finset.card_le_card (foldr_union_subset hsub)

private lemma sum_card_permOrbit_add_twoSupport_le {k a : ℕ} (hk : 2 ≤ k) (ha : 2 < a)
    (ts : List (Fin k → ℕ))
    (hm : ∀ u ∈ ts, Nat.multinomial Finset.univ u = a)
    (hz : ∀ u ∈ ts, entryCount u 0 < k - 2)
    (hdisj : ts.Pairwise (fun u v ↦ Disjoint (permOrbit k u) (permOrbit k v))) :
    (ts.map (fun u ↦ (permOrbit k u).card)).sum + k * (k - 1) ≤ multinomialMultiplicity k a := by
  have ha1 : 1 < a := Nat.lt_of_succ_lt ha
  rw [multinomialMultiplicity_eq_card_multinomialFinset ha1]
  have hp_map : (ts.map (permOrbit k)).Pairwise Disjoint :=
    List.pairwise_map.mpr hdisj
  have hp_append : (ts.map (permOrbit k) ++ [twoSupportFinset k a]).Pairwise Disjoint := by
    rw [List.pairwise_append]
    refine ⟨hp_map, List.pairwise_singleton _ _, fun S hS T hT ↦ ?_⟩
    rcases List.mem_map.mp hS with ⟨u, hu, rfl⟩
    rw [List.mem_singleton] at hT
    subst hT
    exact disjoint_permOrbit_twoSupportFinset (hz u hu)
  have hsub : ∀ S ∈ ts.map (permOrbit k) ++ [twoSupportFinset k a], S ⊆ multinomialFinset k a := by
    intro S hS
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hS
    rcases hS with ⟨u, hu, rfl⟩ | rfl
    · exact permOrbit_subset_multinomialFinset ha1 (hm u hu)
    · exact twoSupportFinset_subset_multinomialFinset ha
  have hle := sum_card_le_of_pairwise_disjoint hp_append hsub
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero, card_twoSupportFinset hk ha] at hle
  exact hle

/-! ### 2. Proposition 2: polynomial lower bound on $\{a \le x : N_k(a) \ge k!\}$
-/

/-- The witness $k$-tuple $(0, 1, \ldots, k - 2, m)$ used in Proposition 2. -/
def prop2Tuple (k m : ℕ) : Fin k → ℕ :=
  fun i ↦ if i.1 < k - 1 then i.1 else m

/-- Unfolding identity for `prop2Tuple`. -/
theorem prop2Tuple_def (k m : ℕ) :
    prop2Tuple k m = fun i : Fin k ↦ if i.1 < k - 1 then i.1 else m :=
  rfl

/-- Coordinate evaluation of `prop2Tuple`. -/
@[simp, grind =]
theorem prop2Tuple_apply (k m : ℕ) (i : Fin k) :
    prop2Tuple k m i = if i.1 < k - 1 then i.1 else m :=
  rfl

/-- The multinomial coefficient $\binom{m + (k - 1)(k - 2) / 2}{0, 1, \ldots, k - 2, m}$ from
Proposition 2. -/
def prop2Coeff (k m : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (prop2Tuple k m)

/-- Unfolding identity for `prop2Coeff`. -/
theorem prop2Coeff_def (k m : ℕ) :
    prop2Coeff k m = Nat.multinomial Finset.univ (prop2Tuple k m) :=
  rfl

/-- For $k > 2$, the entries of `prop2Tuple k m` sum to $m + (k - 1)(k - 2) / 2$. -/
theorem sum_prop2Tuple {k : ℕ} (hk : 2 < k) (m : ℕ) :
    ∑ i : Fin k, prop2Tuple k m i = m + (k - 1) * (k - 2) / 2 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [prop2Tuple_def, Fin.sum_univ_eq_sum_range (fun j ↦ if j < k - 1 then j else m)]
  conv_lhs => rw [hk_eq, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte]
  have hsum_id : ∑ x ∈ Finset.range (k - 1), (if x < k - 1 then x else m) =
      (k - 1) * (k - 2) / 2 := by
    have hcongr : ∑ x ∈ Finset.range (k - 1), (if x < k - 1 then x else m) =
        ∑ x ∈ Finset.range (k - 1), x :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_range.mp hx) hnot
    rw [hcongr, Finset.sum_range_id, show k - 1 - 1 = k - 2 by omega]
  rw [hsum_id, add_comm]

/-- For $k > 2$ and $m \ge k - 1$, `prop2Tuple k m` has pairwise distinct coordinates. -/
theorem injective_prop2Tuple {k m : ℕ} (hk : 2 < k) (hm : k - 1 ≤ m) :
    Function.Injective (prop2Tuple k m) := by
  intro i j heq
  simp only [prop2Tuple_apply] at heq
  split_ifs at heq with hi hj hj
  · exact Fin.ext heq
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- For $k > 2$ and $m \ge k - 1$, the multinomial coefficient `prop2Coeff k m` exceeds $1$. -/
theorem one_lt_prop2Coeff {k m : ℕ} (hk : 2 < k) (hm : k - 1 ≤ m) :
    1 < prop2Coeff k m := by
  have hpos : 0 < prop2Coeff k m := Nat.multinomial_pos _ _
  have hne1 : prop2Coeff k m ≠ 1 := by
    rw [prop2Coeff_def, ne_eq, multinomial_eq_one_iff]
    push Not
    refine ⟨⟨1, by omega⟩, ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp [prop2Tuple_apply, show 1 < k - 1 by omega]
    · simp [prop2Tuple_apply]
      omega
  omega

/-- For $k > 2$ and $m \ge k - 1$, $N_k(\text{prop2Coeff}\, k\, m) \ge k!$. -/
theorem factorial_le_multinomialMultiplicity_prop2Coeff {k m : ℕ} (hk : 2 < k) (hm : k - 1 ≤ m) :
    k.factorial ≤ multinomialMultiplicity k (prop2Coeff k m) := by
  have ha : 1 < prop2Coeff k m := one_lt_prop2Coeff hk hm
  rw [multinomialMultiplicity_eq_card_multinomialFinset ha,
    ← card_permOrbit_of_injective (injective_prop2Tuple hk hm)]
  exact Finset.card_le_card (permOrbit_subset_multinomialFinset ha rfl)

/-- For $k > 2$, `prop2Coeff k` is strictly increasing in $m$. -/
theorem strictMono_prop2Coeff {k : ℕ} (hk : 2 < k) : StrictMono (prop2Coeff k) := by
  let i₀ : Fin k := ⟨k - 1, by omega⟩
  let j₀ : Fin k := ⟨1, by omega⟩
  have hij : i₀ ≠ j₀ := by
    intro h; have := congrArg Fin.val h; dsimp [i₀, j₀] at this; omega
  have hmj : 0 < prop2Tuple k 0 j₀ := by
    simp [j₀, prop2Tuple_apply, show 1 < k - 1 by omega]
  have hupd : ∀ m : ℕ, prop2Tuple k m = Function.update (prop2Tuple k 0) i₀ m := by
    intro m
    ext l
    by_cases hl : l = i₀
    · subst hl; simp [i₀, prop2Tuple_apply]
    · have hlt : l.1 < k - 1 := by
        have hne : l.1 ≠ k - 1 := fun h ↦ hl (Fin.ext h)
        omega
      simp [Function.update_of_ne hl, prop2Tuple_apply, hlt]
  have heq : prop2Coeff k =
      fun m ↦ Nat.multinomial Finset.univ (Function.update (prop2Tuple k 0) i₀ m) :=
    funext fun m ↦ by rw [prop2Coeff_def, hupd m]
  rw [heq]
  exact strictMono_multinomial_update hij hmj

private lemma factorial_add_le_factorial_mul_pow (m d : ℕ) :
    (m + d).factorial ≤ m.factorial * (m + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, Nat.factorial_succ, _root_.pow_succ']
      have h1 : (m + d + 1) * (m + d).factorial ≤ (m + d + 1) * (m.factorial * (m + d) ^ d) :=
        Nat.mul_le_mul_left _ ih
      have h2 : m.factorial * (m + d) ^ d ≤ m.factorial * (m + d + 1) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d)
      calc
        (m + d + 1) * (m + d).factorial ≤ (m + d + 1) * (m.factorial * (m + d) ^ d) := h1
        _ ≤ (m + d + 1) * (m.factorial * (m + d + 1) ^ d) := Nat.mul_le_mul_left _ h2
        _ = m.factorial * ((m + d + 1) * (m + d + 1) ^ d) := by ring

/-- Upper bound $\text{prop2Coeff}\, k\, m \le (m + d)^d$ where $d = (k - 1)(k - 2) / 2$. -/
theorem prop2Coeff_le_pow {k : ℕ} (hk : 2 < k) (m : ℕ) :
    prop2Coeff k m ≤ (m + (k - 1) * (k - 2) / 2) ^ ((k - 1) * (k - 2) / 2) := by
  set d := (k - 1) * (k - 2) / 2
  let i₀ : Fin k := ⟨k - 1, by omega⟩
  have hm_dvd : m.factorial ≤ ∏ i : Fin k, (prop2Tuple k m i).factorial := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hi₀ : (prop2Tuple k m i₀).factorial = m.factorial := by simp [i₀, prop2Tuple_apply]
    rw [hi₀]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  have hspec := multinomial_univ_mul_prod_factorial (prop2Tuple k m)
  rw [← prop2Coeff_def, sum_prop2Tuple hk m] at hspec
  have hmul : prop2Coeff k m * m.factorial ≤ (m + d) ^ d * m.factorial := by
    calc
      prop2Coeff k m * m.factorial ≤
          prop2Coeff k m * ∏ i : Fin k, (prop2Tuple k m i).factorial :=
        Nat.mul_le_mul_left _ hm_dvd
      _ = (m + d).factorial := hspec
      _ ≤ m.factorial * (m + d) ^ d := factorial_add_le_factorial_mul_pow m d
      _ = (m + d) ^ d * m.factorial := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos m)

private lemma prop2_aux_bound {m₀ d₀ k₀ : ℕ} (hk : 2 < k₀) (hd : 1 ≤ d₀)
    (hM : 2 * d₀ + 2 * k₀ ≤ m₀) :
    m₀ + 1 ≤ 2 * (m₀ + 1 - (d₀ + k₀ - 1)) := by
  have hsub : (m₀ + 1 - (d₀ + k₀ - 1)) + (d₀ + k₀ - 1) = m₀ + 1 :=
    Nat.sub_add_cancel (by omega)
  omega

/-- Proposition 2: for every integer $k > 2$,
$$\#\{a \le x : N_k(a) \ge k!\} \gg x^{\frac{2}{(k - 1)(k - 2)}}.$$ -/
theorem isBigO_rpow_card_le_factorial_multinomialMultiplicity {k : ℕ} (hk : 2 < k) :
    (fun x : ℝ ↦ x ^ ((2 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ))))
      =O[Filter.atTop]
      (fun x : ℝ ↦
        (((Finset.Iic ⌊x⌋₊).filter
          (fun a ↦ k.factorial ≤ multinomialMultiplicity k a)).card : ℝ)) := by
  set d : ℕ := (k - 1) * (k - 2) / 2
  have hd_two : 2 * d = (k - 1) * (k - 2) := by
    have hch : (k - 1).choose 2 = d := by
      rw [Nat.choose_two_right]
      simp [d, show k - 1 - 1 = k - 2 by omega]
    have hfac := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ k - 1 by omega)
    rw [show k - 1 - 2 = k - 3 by omega, show (2 : ℕ).factorial = 2 by decide] at hfac
    have hmul : (k - 1).choose 2 * 2 * (k - 3).factorial =
        (k - 1) * (k - 2) * (k - 3).factorial := by
      calc
        (k - 1).choose 2 * 2 * (k - 3).factorial = (k - 1).factorial := hfac
        _ = (k - 1) * (k - 2).factorial := by
            rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
        _ = (k - 1) * ((k - 2) * (k - 3).factorial) := by
            rw [show k - 2 = (k - 3) + 1 by omega, Nat.factorial_succ]
        _ = (k - 1) * (k - 2) * (k - 3).factorial := by ring
    have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - 3)) hmul
    linarith [hch, hcancel]
  have hd_pos : 0 < d := by
    have h2 : 2 ≤ (k - 1) * (k - 2) :=
      Nat.mul_le_mul (show 2 ≤ k - 1 by omega) (show 1 ≤ k - 2 by omega)
    exact Nat.div_pos h2 (by decide)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hexp : (2 : ℝ) / (((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) = (d : ℝ)⁻¹ := by
    have hcast : ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) = 2 * (d : ℝ) := by
      exact_mod_cast hd_two.symm
    rw [hcast]
    field_simp [hd_ne]
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (((2 * d + 2 * k : ℕ) : ℝ) ^ d)] with x hx
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx
  set y : ℝ := x ^ ((d : ℝ)⁻¹)
  have hy_nn : 0 ≤ y := Real.rpow_nonneg hx_nn _
  have hy_ge : ((2 * d + 2 * k : ℕ) : ℝ) ≤ y := by
    have h1 : (((2 * d + 2 * k : ℕ) : ℝ) ^ d) ^ ((d : ℝ)⁻¹) ≤ y :=
      Real.rpow_le_rpow (by positivity) hx (by positivity)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd_pos.ne'] at h1
  set M : ℕ := ⌊y⌋₊
  have hM_ge : 2 * d + 2 * k ≤ M := (Nat.le_floor_iff hy_nn).mpr hy_ge
  let S := (Finset.Iic ⌊x⌋₊).filter (fun a ↦ k.factorial ≤ multinomialMultiplicity k a)
  have hmap : Finset.image (prop2Coeff k) (Finset.Icc (k - 1) (M - d)) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Iic]
    refine ⟨(Nat.le_floor_iff hx_nn).mpr ?_,
      factorial_le_multinomialMultiplicity_prop2Coeff hk hm.1⟩
    have hpow : ((prop2Coeff k m : ℕ) : ℝ) ≤ ((m + d : ℕ) : ℝ) ^ d := by
      exact_mod_cast prop2Coeff_le_pow hk m
    have hmd_le : ((m + d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m + d ≤ M by omega)
    have hM_le : (M : ℝ) ≤ y := Nat.floor_le hy_nn
    calc
      ((prop2Coeff k m : ℕ) : ℝ) ≤ ((m + d : ℕ) : ℝ) ^ d := hpow
      _ ≤ (M : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hmd_le d
      _ ≤ y ^ d := pow_le_pow_left₀ (by positivity) hM_le d
      _ = x := Real.rpow_inv_natCast_pow hx_nn hd_pos.ne'
  have hcard_ge : M + 1 - (d + k - 1) ≤ S.card := by
    have hcard_img : (Finset.image (prop2Coeff k) (Finset.Icc (k - 1) (M - d))).card =
        (Finset.Icc (k - 1) (M - d)).card :=
      Finset.card_image_of_injective _ (strictMono_prop2Coeff hk).injective
    rw [Nat.card_Icc] at hcard_img
    have hle := Finset.card_le_card hmap
    rw [hcard_img] at hle
    omega
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM_twice : M + 1 ≤ 2 * (M + 1 - (d + k - 1)) :=
    prop2_aux_bound hk hd_pos hM_ge
  have hS_ge : y ≤ 2 * (S.card : ℝ) := by
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M + 1 - (d + k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hM_twice
    have h2 : ((M + 1 - (d + k - 1) : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
    push_cast at h1
    linarith
  rw [hexp, Real.norm_of_nonneg hy_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hS_ge

/-! ### 3. Tail-extension helper and Proposition 3 -/

/-- Extends a prefix $r$-tuple $p : \mathrm{Fin}\, r \to \mathbb{N}$ to a $k$-tuple by appending
$\mathrm{base} + n, \mathrm{base} + n + 1, \ldots$ in coordinates $i \ge r$. -/
def tailExtend {r : ℕ} (p : Fin r → ℕ) (base k n : ℕ) : Fin k → ℕ :=
  fun i ↦ if h : i.1 < r then p ⟨i.1, h⟩ else base + n + (i.1 - r)

/-- Unfolding identity for `tailExtend`. -/
theorem tailExtend_def {r : ℕ} (p : Fin r → ℕ) (base k n : ℕ) :
    tailExtend p base k n =
      fun i : Fin k ↦ if h : i.1 < r then p ⟨i.1, h⟩ else base + n + (i.1 - r) :=
  rfl

/-- Coordinate evaluation of `tailExtend`. -/
@[simp, grind =]
theorem tailExtend_apply {r : ℕ} (p : Fin r → ℕ) (base k n : ℕ) (i : Fin k) :
    tailExtend p base k n i = if h : i.1 < r then p ⟨i.1, h⟩ else base + n + (i.1 - r) :=
  rfl

private lemma sum_filter_lt_tailExtend {r : ℕ} (p : Fin r → ℕ) (base : ℕ) {k : ℕ} (hrk : r ≤ k)
    (n : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), tailExtend p base k n i =
      ∑ j : Fin r, p j := by
  symm
  refine Finset.sum_nbij (fun j : Fin r ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 hrk⟩ : Fin k))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ ↦ by simp [tailExtend_apply, j.2])

private lemma sum_tailExtend_eq {r : ℕ} {p₁ p₂ : Fin r → ℕ}
    (hsum : ∑ j : Fin r, p₁ j = ∑ j : Fin r, p₂ j) (base : ℕ) {k : ℕ} (hrk : r ≤ k) (n : ℕ) :
    ∑ i : Fin k, tailExtend p₁ base k n i = ∑ i : Fin k, tailExtend p₂ base k n i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < r),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.1 < r),
    sum_filter_lt_tailExtend p₁ base hrk n, sum_filter_lt_tailExtend p₂ base hrk n, hsum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hnot : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
  simp [tailExtend_apply, hnot]

private lemma prod_filter_lt_tailExtend {r : ℕ} (p : Fin r → ℕ) (base : ℕ) {k : ℕ} (hrk : r ≤ k)
    (n : ℕ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < r), (tailExtend p base k n i).factorial =
      ∏ j : Fin r, (p j).factorial := by
  symm
  refine Finset.prod_nbij (fun j : Fin r ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 hrk⟩ : Fin k))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun j _ ↦ by simp [tailExtend_apply, j.2])

private lemma prod_factorial_tailExtend_eq {r : ℕ} {p₁ p₂ : Fin r → ℕ}
    (hprod : ∏ j : Fin r, (p₁ j).factorial = ∏ j : Fin r, (p₂ j).factorial) (base : ℕ) {k : ℕ}
    (hrk : r ≤ k) (n : ℕ) :
    ∏ i : Fin k, (tailExtend p₁ base k n i).factorial =
      ∏ i : Fin k, (tailExtend p₂ base k n i).factorial := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i.1 < r),
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i.1 < r),
    prod_filter_lt_tailExtend p₁ base hrk n, prod_filter_lt_tailExtend p₂ base hrk n, hprod]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hnot : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
  simp [tailExtend_apply, hnot]

private lemma multinomial_tailExtend_eq {r : ℕ} (p₁ p₂ : Fin r → ℕ)
    (hsum : ∑ j : Fin r, p₁ j = ∑ j : Fin r, p₂ j)
    (hprod : ∏ j : Fin r, (p₁ j).factorial = ∏ j : Fin r, (p₂ j).factorial) (base : ℕ) {k : ℕ}
    (hrk : r ≤ k) (n : ℕ) :
    Nat.multinomial Finset.univ (tailExtend p₁ base k n) =
      Nat.multinomial Finset.univ (tailExtend p₂ base k n) := by
  have hpos : 0 < ∏ i : Fin k, (tailExtend p₁ base k n i).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [multinomial_univ_mul_prod_factorial, sum_tailExtend_eq hsum base hrk n,
    prod_factorial_tailExtend_eq hprod base hrk n, ← multinomial_univ_mul_prod_factorial]

private lemma injective_tailExtend {r : ℕ} (p : Fin r → ℕ) {base : ℕ}
    (hp : Function.Injective p) (hbound : ∀ j : Fin r, p j < base) (k n : ℕ) :
    Function.Injective (tailExtend p base k n) := by
  intro i₁ i₂ heq
  simp only [tailExtend_apply] at heq
  split_ifs at heq with h1 h2 h2
  · exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hp heq))
  · have := hbound ⟨i₁.1, h1⟩; omega
  · have := hbound ⟨i₂.1, h2⟩; omega
  · exact Fin.ext (by omega)

private lemma unique_collision_tailExtend {r : ℕ} (p : Fin r → ℕ) {base k : ℕ} (hrk : r ≤ k)
    (hbound : ∀ j : Fin r, p j < base) {i₀ j₀ : Fin r}
    (huniq : ∀ i j : Fin r, p i = p j → i = j ∨ (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) (n : ℕ) :
    ∀ i j : Fin k, tailExtend p base k n i = tailExtend p base k n j →
      i = j ∨
        (i = ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hrk⟩ ∧ j = ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hrk⟩) ∨
        (i = ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hrk⟩ ∧ j = ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hrk⟩) := by
  intro i j heq
  simp only [tailExtend_apply] at heq
  split_ifs at heq with h1 h2 h2
  · rcases huniq ⟨i.1, h1⟩ ⟨j.1, h2⟩ heq with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    · exact Or.inr (Or.inl ⟨Fin.ext (congrArg (Fin.val : Fin r → ℕ) h1'),
        Fin.ext (congrArg (Fin.val : Fin r → ℕ) h2')⟩)
    · exact Or.inr (Or.inr ⟨Fin.ext (congrArg (Fin.val : Fin r → ℕ) h1'),
        Fin.ext (congrArg (Fin.val : Fin r → ℕ) h2')⟩)
  · have := hbound ⟨i.1, h1⟩; omega
  · have := hbound ⟨j.1, h2⟩; omega
  · exact Or.inl (Fin.ext (by omega))

private lemma entryCount_tailExtend_lt {r : ℕ} (p : Fin r → ℕ) {base c : ℕ} (hc : c < base)
    {k : ℕ} (hrk : r ≤ k) (n : ℕ) :
    entryCount (tailExtend p base k n) c = entryCount p c := by
  simp only [entryCount]
  refine Finset.card_bij (fun i (hi : i ∈ Finset.univ.filter (fun i : Fin k ↦
      tailExtend p base k n i = c)) ↦
      (⟨i.1, by
        have heq := (Finset.mem_filter.mp hi).2
        simp only [tailExtend_apply] at heq
        split_ifs at heq with h
        · exact h
        · omega⟩ : Fin r)) ?_ ?_ ?_
  · intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    simp only [tailExtend_apply] at heq
    split_ifs at heq with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    · omega
  · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
  · intro j hj
    have heq := (Finset.mem_filter.mp hj).2
    refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hrk⟩, ?_, Fin.ext rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tailExtend_apply, j.2, heq]⟩

private lemma one_lt_multinomial_tailExtend {r : ℕ} (p : Fin r → ℕ) {base : ℕ} (hbase : 0 < base)
    {k : ℕ} (hrk : r + 1 ≤ k) (j₀ : Fin r) (hj₀ : 0 < p j₀) (n : ℕ) :
    1 < Nat.multinomial Finset.univ (tailExtend p base k n) := by
  have hpos : 0 < Nat.multinomial Finset.univ (tailExtend p base k n) := Nat.multinomial_pos _ _
  have hne1 : Nat.multinomial Finset.univ (tailExtend p base k n) ≠ 1 := by
    rw [ne_eq, multinomial_eq_one_iff]
    push Not
    refine ⟨⟨j₀.1, by omega⟩, ⟨r, hrk⟩, ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · simp [tailExtend_apply, j₀.2, hj₀.ne']
    · simp only [tailExtend_apply, lt_irrefl, ↓reduceDIte, ne_eq]
      omega
  omega

private lemma infinite_of_unbounded_seq {S : Set ℕ} {f : ℕ → ℕ}
    (hmem : ∀ n, f n ∈ S) (hgrow : ∀ n, n ≤ f n) : S.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  exact ⟨f (N + 1), hmem (N + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hgrow (N + 1))⟩

/-- First witness $k$-tuple $(12, 2, 1, 28 + n, 29 + n, \ldots)$ for Proposition 3 ($k \ge 4$). -/
def prop3Tuple1 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![12, 2, 1] : Fin 3 → ℕ) 28 k n

/-- Second witness $k$-tuple $(11, 4, 0, 28 + n, 29 + n, \ldots)$ for Proposition 3 ($k \ge 4$). -/
def prop3Tuple2 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![11, 4, 0] : Fin 3 → ℕ) 28 k n

/-- Common multinomial coefficient of `prop3Tuple1 k n` and `prop3Tuple2 k n`. -/
def prop3Coeff (k n : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (prop3Tuple1 k n)

/-- For every $k \ge 4$ and $n \in \mathbb{N}$,
$N_k(\text{prop3Coeff}\, k\, n) \ge 2 k! + k(k - 1)$. -/
theorem two_mul_factorial_add_le_multinomialMultiplicity_prop3Coeff {k : ℕ}
    (hk : 4 ≤ k) (n : ℕ) :
    2 * k.factorial + k * (k - 1) ≤ multinomialMultiplicity k (prop3Coeff k n) := by
  set a := prop3Coeff k n
  have ha1 : 1 < a :=
    one_lt_multinomial_tailExtend (![12, 2, 1] : Fin 3 → ℕ) (by decide) (by omega) 0 (by decide) n
  have ha2 : 2 < a := by
    have hsum := sum_le_multinomial_of_one_lt ha1
    have hval : prop3Tuple1 k n ⟨3, by omega⟩ = 28 + n := by simp [prop3Tuple1, tailExtend_apply]
    have hle : 28 + n ≤ ∑ i, prop3Tuple1 k n i :=
      hval ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨3, by omega⟩ : Fin k))
    change 2 < Nat.multinomial Finset.univ (prop3Tuple1 k n)
    omega
  have heq_coeff : Nat.multinomial Finset.univ (prop3Tuple2 k n) = a :=
    multinomial_tailExtend_eq (![11, 4, 0] : Fin 3 → ℕ) (![12, 2, 1] : Fin 3 → ℕ)
      (by decide) (by decide) 28 (by omega) n
  have hinj1 : Function.Injective (prop3Tuple1 k n) :=
    injective_tailExtend (![12, 2, 1] : Fin 3 → ℕ)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun j ↦ by fin_cases j <;> decide) k n
  have hinj2 : Function.Injective (prop3Tuple2 k n) :=
    injective_tailExtend (![11, 4, 0] : Fin 3 → ℕ)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun j ↦ by fin_cases j <;> decide) k n
  have hzero1 : entryCount (prop3Tuple1 k n) 0 < k - 2 := by
    rw [prop3Tuple1, entryCount_tailExtend_lt _ (by decide : 0 < 28) (by omega)]
    have : entryCount (![12, 2, 1] : Fin 3 → ℕ) 0 = 0 := by decide
    omega
  have hzero2 : entryCount (prop3Tuple2 k n) 0 < k - 2 := by
    rw [prop3Tuple2, entryCount_tailExtend_lt _ (by decide : 0 < 28) (by omega)]
    have : entryCount (![11, 4, 0] : Fin 3 → ℕ) 0 = 1 := by decide
    omega
  have hdisj12 : Disjoint (permOrbit k (prop3Tuple1 k n)) (permOrbit k (prop3Tuple2 k n)) := by
    refine disjoint_permOrbit_of_entryCount_ne (c := 0) ?_
    rw [prop3Tuple1, prop3Tuple2, entryCount_tailExtend_lt _ (by decide : 0 < 28) (by omega),
      entryCount_tailExtend_lt _ (by decide : 0 < 28) (by omega)]
    decide
  have hlist := sum_card_permOrbit_add_twoSupport_le (by omega : 2 ≤ k) ha2
    [prop3Tuple1 k n, prop3Tuple2 k n]
    (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · rfl
      · exact heq_coeff)
    (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hzero1
      · exact hzero2)
    (List.pairwise_cons.mpr ⟨fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl
      exact hdisj12, List.pairwise_singleton _ _⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    card_permOrbit_of_injective hinj1, card_permOrbit_of_injective hinj2] at hlist
  omega

/-- Proposition 3: for each $k \ge 4$, infinitely many positive integers $a$
satisfy $N_k(a) \ge 2 k! + k(k - 1)$. -/
theorem infinite_setOf_two_mul_factorial_add_le_multinomialMultiplicity {k : ℕ} (hk : 4 ≤ k) :
    {a : ℕ | 2 * k.factorial + k * (k - 1) ≤ multinomialMultiplicity k a}.Infinite := by
  refine infinite_of_unbounded_seq (f := prop3Coeff k)
    (two_mul_factorial_add_le_multinomialMultiplicity_prop3Coeff hk) fun n ↦ ?_
  have ha1 : 1 < prop3Coeff k n :=
    one_lt_multinomial_tailExtend (![12, 2, 1] : Fin 3 → ℕ) (by decide) (by omega) 0 (by decide) n
  have hsum := sum_le_multinomial_of_one_lt ha1
  have hval : prop3Tuple1 k n ⟨3, by omega⟩ = 28 + n := by simp [prop3Tuple1, tailExtend_apply]
  have hle : 28 + n ≤ ∑ i, prop3Tuple1 k n i :=
    hval ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨3, by omega⟩ : Fin k))
  rw [prop3Coeff]
  omega

/-! ### 4. Proposition 4 and source discrepancy witness -/

private lemma multinomial_fin3 (a b c : ℕ) :
    Nat.multinomial Finset.univ (![a, b, c] : Fin 3 → ℕ) =
      (a + b + c).choose c * (a + b).choose b := by
  have h1 : (![a] : Fin 1 → ℕ) = Fin.snoc (![] : Fin 0 → ℕ) a := by
    ext i; fin_cases i; rfl
  have h2 : (![a, b] : Fin 2 → ℕ) = Fin.snoc (![a] : Fin 1 → ℕ) b := by
    ext i; fin_cases i <;> rfl
  have h3 : (![a, b, c] : Fin 3 → ℕ) = Fin.snoc (![a, b] : Fin 2 → ℕ) c := by
    ext i; fin_cases i <;> rfl
  rw [h3, multinomial_snoc, h2, multinomial_snoc, h1, multinomial_snoc]
  simp [Fin.sum_univ_two]

private lemma multinomial_fin4 (a b c d : ℕ) :
    Nat.multinomial Finset.univ (![a, b, c, d] : Fin 4 → ℕ) =
      (a + b + c + d).choose d * ((a + b + c).choose c * (a + b).choose b) := by
  have h4 : (![a, b, c, d] : Fin 4 → ℕ) = Fin.snoc (![a, b, c] : Fin 3 → ℕ) d := by
    ext i; fin_cases i <;> rfl
  rw [h4, multinomial_snoc, multinomial_fin3]
  simp [Fin.sum_univ_three, add_assoc]

private lemma multinomial_fin7 (a b c d e f g : ℕ) :
    Nat.multinomial Finset.univ (![a, b, c, d, e, f, g] : Fin 7 → ℕ) =
      (a + b + c + d + e + f + g).choose g *
        ((a + b + c + d + e + f).choose f *
          ((a + b + c + d + e).choose e *
            ((a + b + c + d).choose d * ((a + b + c).choose c * (a + b).choose b)))) := by
  have h5 : (![a, b, c, d, e] : Fin 5 → ℕ) = Fin.snoc (![a, b, c, d] : Fin 4 → ℕ) e := by
    ext i; fin_cases i <;> rfl
  have h6 : (![a, b, c, d, e, f] : Fin 6 → ℕ) = Fin.snoc (![a, b, c, d, e] : Fin 5 → ℕ) f := by
    ext i; fin_cases i <;> rfl
  have h7 : (![a, b, c, d, e, f, g] : Fin 7 → ℕ) =
      Fin.snoc (![a, b, c, d, e, f] : Fin 6 → ℕ) g := by
    ext i; fin_cases i <;> rfl
  rw [h7, multinomial_snoc, h6, multinomial_snoc, h5, multinomial_snoc, multinomial_fin4]
  simp [Fin.sum_univ_four, Fin.sum_univ_five, Fin.sum_univ_six, add_assoc]

private lemma multinomial_fin8 (a b c d e f g h : ℕ) :
    Nat.multinomial Finset.univ (![a, b, c, d, e, f, g, h] : Fin 8 → ℕ) =
      (a + b + c + d + e + f + g + h).choose h *
        ((a + b + c + d + e + f + g).choose g *
          ((a + b + c + d + e + f).choose f *
            ((a + b + c + d + e).choose e *
              ((a + b + c + d).choose d * ((a + b + c).choose c * (a + b).choose b))))) := by
  have h8 : (![a, b, c, d, e, f, g, h] : Fin 8 → ℕ) =
      Fin.snoc (![a, b, c, d, e, f, g] : Fin 7 → ℕ) h := by
    ext i; fin_cases i <;> rfl
  rw [h8, multinomial_snoc, multinomial_fin7]
  simp [Fin.sum_univ_seven, add_assoc]

/-- Source discrepancies verification for Proposition 4 (`arXiv:2107.09107v1`, lines 473--481): the
fourth denominator written as $23! 6! 4! 0! 11! 4! 0! (m - 47)!$ has $8$ arguments summing to
$73 \ne 72$ at $m = 72$ (whereas $(24, 12, 5, 3, 2, 1, 25)$ has $7$ arguments summing to $72$),
and yields a different multinomial coefficient. -/
theorem errata_prop4_fourth_denominator_mismatch :
    (∑ i : Fin 8, (![23, 6, 4, 0, 11, 4, 0, 25] : Fin 8 → ℕ) i) = 73 ∧
      (∑ i : Fin 7, (![24, 12, 5, 3, 2, 1, 25] : Fin 7 → ℕ) i) = 72 ∧
      Nat.multinomial Finset.univ (![23, 6, 4, 0, 11, 4, 0, 25] : Fin 8 → ℕ) ≠
        Nat.multinomial Finset.univ (![24, 12, 5, 3, 2, 1, 25] : Fin 7 → ℕ) := by
  refine ⟨by decide, by decide, ?_⟩
  rw [multinomial_fin8, multinomial_fin7]
  decide

/-- First witness $k$-tuple $(0, 1, 4, 6, 7, 11, 30 + n, 31 + n, \ldots)$ for Proposition 4
($k \ge 7$), having $k!$ distinct coordinate permutations. -/
def prop4Tuple1 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) 30 k n

/-- Second witness $k$-tuple $(0, 2, 3, 5, 7, 12, 30 + n, 31 + n, \ldots)$ for Proposition 4
($k \ge 7$), having $k!$ distinct coordinate permutations. -/
def prop4Tuple2 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![0, 2, 3, 5, 7, 12] : Fin 6 → ℕ) 30 k n

/-- Third witness $k$-tuple $(1, 1, 2, 5, 9, 11, 30 + n, 31 + n, \ldots)$ for Proposition 4
($k \ge 7$), having $k! / 2$ distinct coordinate permutations. -/
def prop4Tuple3 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![1, 1, 2, 5, 9, 11] : Fin 6 → ℕ) 30 k n

/-- Fourth witness $k$-tuple $(1, 1, 2, 6, 7, 12, 30 + n, 31 + n, \ldots)$ for Proposition 4
($k \ge 7$), having $k! / 2$ distinct coordinate permutations. -/
def prop4Tuple4 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![1, 1, 2, 6, 7, 12] : Fin 6 → ℕ) 30 k n

/-- Fifth witness $k$-tuple $(1, 2, 2, 3, 10, 11, 30 + n, 31 + n, \ldots)$ for Proposition 4
($k \ge 7$), having $k! / 2$ distinct coordinate permutations. -/
def prop4Tuple5 (k n : ℕ) : Fin k → ℕ :=
  tailExtend (![1, 2, 2, 3, 10, 11] : Fin 6 → ℕ) 30 k n

/-- Common multinomial coefficient of `prop4Tuple1 k n` through `prop4Tuple5 k n`. -/
def prop4Coeff (k n : ℕ) : ℕ :=
  Nat.multinomial Finset.univ (prop4Tuple1 k n)

/-- For every $k \ge 7$ and $n \in \mathbb{N}$,
$N_k(\text{prop4Coeff}\, k\, n) \ge 7 k! / 2 + k(k - 1)$. -/
theorem seven_halves_factorial_add_le_multinomialMultiplicity_prop4Coeff {k : ℕ} (hk : 7 ≤ k)
    (n : ℕ) :
    7 * k.factorial / 2 + k * (k - 1) ≤ multinomialMultiplicity k (prop4Coeff k n) := by
  set a := prop4Coeff k n
  have ha1 : 1 < a :=
    one_lt_multinomial_tailExtend (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by omega)
      1 (by decide) n
  have ha2 : 2 < a := by
    have hsum := sum_le_multinomial_of_one_lt ha1
    have hval : prop4Tuple1 k n ⟨6, by omega⟩ = 30 + n := by simp [prop4Tuple1, tailExtend_apply]
    have hle : 30 + n ≤ ∑ i, prop4Tuple1 k n i :=
      hval ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨6, by omega⟩ : Fin k))
    change 2 < Nat.multinomial Finset.univ (prop4Tuple1 k n)
    omega
  have heq2 : Nat.multinomial Finset.univ (prop4Tuple2 k n) = a :=
    multinomial_tailExtend_eq (![0, 2, 3, 5, 7, 12] : Fin 6 → ℕ)
      (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by decide) 30 (by omega) n
  have heq3 : Nat.multinomial Finset.univ (prop4Tuple3 k n) = a :=
    multinomial_tailExtend_eq (![1, 1, 2, 5, 9, 11] : Fin 6 → ℕ)
      (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by decide) 30 (by omega) n
  have heq4 : Nat.multinomial Finset.univ (prop4Tuple4 k n) = a :=
    multinomial_tailExtend_eq (![1, 1, 2, 6, 7, 12] : Fin 6 → ℕ)
      (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by decide) 30 (by omega) n
  have heq5 : Nat.multinomial Finset.univ (prop4Tuple5 k n) = a :=
    multinomial_tailExtend_eq (![1, 2, 2, 3, 10, 11] : Fin 6 → ℕ)
      (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by decide) 30 (by omega) n
  have hinj1 : Function.Injective (prop4Tuple1 k n) :=
    injective_tailExtend (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun j ↦ by fin_cases j <;> decide) k n
  have hinj2 : Function.Injective (prop4Tuple2 k n) :=
    injective_tailExtend (![0, 2, 3, 5, 7, 12] : Fin 6 → ℕ)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun j ↦ by fin_cases j <;> decide) k n
  have hcard3 : (permOrbit k (prop4Tuple3 k n)).card = k.factorial / 2 :=
    card_permOrbit_of_unique_collision (u := prop4Tuple3 k n) (i₀ := ⟨0, by omega⟩)
      (j₀ := ⟨1, by omega⟩) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by
        simp only [prop4Tuple3, tailExtend_apply, show (0 : ℕ) < 6 by decide,
          show (1 : ℕ) < 6 by decide, ↓reduceDIte]
        rfl)
      (unique_collision_tailExtend (![1, 1, 2, 5, 9, 11] : Fin 6 → ℕ) (base := 30) (by omega)
        (fun j ↦ by fin_cases j <;> decide) (i₀ := ⟨0, by decide⟩) (j₀ := ⟨1, by decide⟩)
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all) n)
  have hcard4 : (permOrbit k (prop4Tuple4 k n)).card = k.factorial / 2 :=
    card_permOrbit_of_unique_collision (u := prop4Tuple4 k n) (i₀ := ⟨0, by omega⟩)
      (j₀ := ⟨1, by omega⟩) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by
        simp only [prop4Tuple4, tailExtend_apply, show (0 : ℕ) < 6 by decide,
          show (1 : ℕ) < 6 by decide, ↓reduceDIte]
        rfl)
      (unique_collision_tailExtend (![1, 1, 2, 6, 7, 12] : Fin 6 → ℕ) (base := 30) (by omega)
        (fun j ↦ by fin_cases j <;> decide) (i₀ := ⟨0, by decide⟩) (j₀ := ⟨1, by decide⟩)
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all) n)
  have hcard5 : (permOrbit k (prop4Tuple5 k n)).card = k.factorial / 2 :=
    card_permOrbit_of_unique_collision (u := prop4Tuple5 k n) (i₀ := ⟨1, by omega⟩)
      (j₀ := ⟨2, by omega⟩) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by
        simp only [prop4Tuple5, tailExtend_apply, show (1 : ℕ) < 6 by decide,
          show (2 : ℕ) < 6 by decide, ↓reduceDIte]
        rfl)
      (unique_collision_tailExtend (![1, 2, 2, 3, 10, 11] : Fin 6 → ℕ) (base := 30) (by omega)
        (fun j ↦ by fin_cases j <;> decide) (i₀ := ⟨1, by decide⟩) (j₀ := ⟨2, by decide⟩)
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all) n)
  have hz1 : entryCount (prop4Tuple1 k n) 0 < k - 2 := by
    rw [prop4Tuple1, entryCount_tailExtend_lt _ (by decide : 0 < 30) (by omega)]
    have : entryCount (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) 0 = 1 := by decide
    omega
  have hz2 : entryCount (prop4Tuple2 k n) 0 < k - 2 := by
    rw [prop4Tuple2, entryCount_tailExtend_lt _ (by decide : 0 < 30) (by omega)]
    have : entryCount (![0, 2, 3, 5, 7, 12] : Fin 6 → ℕ) 0 = 1 := by decide
    omega
  have hz3 : entryCount (prop4Tuple3 k n) 0 < k - 2 := by
    rw [prop4Tuple3, entryCount_tailExtend_lt _ (by decide : 0 < 30) (by omega)]
    have : entryCount (![1, 1, 2, 5, 9, 11] : Fin 6 → ℕ) 0 = 0 := by decide
    omega
  have hz4 : entryCount (prop4Tuple4 k n) 0 < k - 2 := by
    rw [prop4Tuple4, entryCount_tailExtend_lt _ (by decide : 0 < 30) (by omega)]
    have : entryCount (![1, 1, 2, 6, 7, 12] : Fin 6 → ℕ) 0 = 0 := by decide
    omega
  have hz5 : entryCount (prop4Tuple5 k n) 0 < k - 2 := by
    rw [prop4Tuple5, entryCount_tailExtend_lt _ (by decide : 0 < 30) (by omega)]
    have : entryCount (![1, 2, 2, 3, 10, 11] : Fin 6 → ℕ) 0 = 0 := by decide
    omega
  have hdisj_base : ∀ {p q : Fin 6 → ℕ} {c : ℕ}, c < 30 → entryCount p c ≠ entryCount q c →
      Disjoint (permOrbit k (tailExtend p 30 k n)) (permOrbit k (tailExtend q 30 k n)) := by
    intro p q c hc hne
    refine disjoint_permOrbit_of_entryCount_ne (c := c) ?_
    rwa [entryCount_tailExtend_lt _ hc (by omega), entryCount_tailExtend_lt _ hc (by omega)]
  have hlist := sum_card_permOrbit_add_twoSupport_le (by omega : 2 ≤ k) ha2
    [prop4Tuple1 k n, prop4Tuple2 k n, prop4Tuple3 k n, prop4Tuple4 k n, prop4Tuple5 k n]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨rfl, heq2, heq3, heq4, heq5⟩)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hz1, hz2, hz3, hz4, hz5⟩)
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨hdisj_base (by decide : 1 < 30) (by decide),
          hdisj_base (by decide : 0 < 30) (by decide),
          hdisj_base (by decide : 0 < 30) (by decide),
          hdisj_base (by decide : 0 < 30) (by decide)⟩,
        ⟨hdisj_base (by decide : 0 < 30) (by decide),
          hdisj_base (by decide : 0 < 30) (by decide),
          hdisj_base (by decide : 0 < 30) (by decide)⟩,
        ⟨hdisj_base (by decide : 6 < 30) (by decide),
          hdisj_base (by decide : 2 < 30) (by decide)⟩,
        hdisj_base (by decide : 2 < 30) (by decide), trivial, List.Pairwise.nil⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    card_permOrbit_of_injective hinj1, card_permOrbit_of_injective hinj2,
    hcard3, hcard4, hcard5] at hlist
  have hdvd : 2 ∣ k.factorial := two_dvd_factorial_of_two_le (by omega)
  omega

/-- Proposition 4: for each $k \ge 7$, infinitely many positive integers $a$
satisfy $N_k(a) \ge 7 k! / 2 + k(k - 1)$. -/
theorem infinite_setOf_seven_halves_factorial_add_le_multinomialMultiplicity {k : ℕ} (hk : 7 ≤ k) :
    {a : ℕ | 7 * k.factorial / 2 + k * (k - 1) ≤ multinomialMultiplicity k a}.Infinite := by
  refine infinite_of_unbounded_seq (f := prop4Coeff k)
    (seven_halves_factorial_add_le_multinomialMultiplicity_prop4Coeff hk) fun n ↦ ?_
  have ha1 : 1 < prop4Coeff k n :=
    one_lt_multinomial_tailExtend (![0, 1, 4, 6, 7, 11] : Fin 6 → ℕ) (by decide) (by omega)
      1 (by decide) n
  have hsum := sum_le_multinomial_of_one_lt ha1
  have hval : prop4Tuple1 k n ⟨6, by omega⟩ = 30 + n := by simp [prop4Tuple1, tailExtend_apply]
  have hle : 30 + n ≤ ∑ i, prop4Tuple1 k n i :=
    hval ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨6, by omega⟩ : Fin k))
  rw [prop4Coeff]
  omega

/-! ### 5. Explicit lower bounds $N_3(a) \ge 30$ and $N_4(a) \ge 180$ at $a = 2671465728531600$ -/

/-- The explicit integer witness $a = 2671465728531600$ studied in Section 2.2 (lines 502--510)
with $N_3(a) \ge 30$ and $N_4(a) \ge 180$. -/
def recordMultinomialWitness : ℕ :=
  2671465728531600

/-- Unfolding identity for `recordMultinomialWitness`. -/
theorem recordMultinomialWitness_def :
    recordMultinomialWitness = 2671465728531600 :=
  rfl

/-- Explicit lower bound $N_3(2671465728531600) \ge 30$ coming from the four injective $3$-tuples
$(17, 11, 9)$, $(19, 11, 8)$, $(19, 14, 6)$, $(19, 16, 5)$ ($4 \times 6 = 24$ permutations) and
the $6$ permutations of $(a - 1, 1, 0)$. -/
theorem thirty_le_multinomialMultiplicity_three_witness :
    30 ≤ multinomialMultiplicity 3 recordMultinomialWitness := by
  have ha2 : 2 < recordMultinomialWitness := by decide
  have hm1 : Nat.multinomial Finset.univ (![17, 11, 9] : Fin 3 → ℕ) = recordMultinomialWitness := by
    rw [multinomial_fin3, recordMultinomialWitness_def]; decide
  have hm2 : Nat.multinomial Finset.univ (![19, 11, 8] : Fin 3 → ℕ) = recordMultinomialWitness := by
    rw [multinomial_fin3, recordMultinomialWitness_def]; decide
  have hm3 : Nat.multinomial Finset.univ (![19, 14, 6] : Fin 3 → ℕ) = recordMultinomialWitness := by
    rw [multinomial_fin3, recordMultinomialWitness_def]; decide
  have hm4 : Nat.multinomial Finset.univ (![19, 16, 5] : Fin 3 → ℕ) = recordMultinomialWitness := by
    rw [multinomial_fin3, recordMultinomialWitness_def]; decide
  have hlist := sum_card_permOrbit_add_twoSupport_le (by decide : 2 ≤ 3) ha2
    [(![17, 11, 9] : Fin 3 → ℕ), ![19, 11, 8], ![19, 14, 6], ![19, 16, 5]]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hm1, hm2, hm3, hm4⟩)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      decide)
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide)⟩,
        ⟨disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide)⟩,
        disjoint_permOrbit_of_entryCount_ne (c := 6) (by decide), trivial, List.Pairwise.nil⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    card_permOrbit_of_injective (by decide : Function.Injective (![17, 11, 9] : Fin 3 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 11, 8] : Fin 3 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 14, 6] : Fin 3 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 16, 5] : Fin 3 → ℕ))]
    at hlist
  exact hlist

/-- Explicit lower bound $N_4(2671465728531600) \ge 180$ coming from the seven injective $4$-tuples
$(17, 11, 9, 0)$, $(19, 11, 8, 0)$, $(19, 14, 6, 0)$, $(19, 16, 5, 0)$, $(20, 16, 3, 1)$,
$(21, 13, 4, 1)$, $(22, 10, 4, 2)$ ($7 \times 24 = 168$ permutations) and the $12$ permutations
of $(a - 1, 1, 0, 0)$. -/
theorem one_hundred_eighty_le_multinomialMultiplicity_four_witness :
    180 ≤ multinomialMultiplicity 4 recordMultinomialWitness := by
  have ha2 : 2 < recordMultinomialWitness := by decide
  have hm1 : Nat.multinomial Finset.univ (![17, 11, 9, 0] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm2 : Nat.multinomial Finset.univ (![19, 11, 8, 0] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm3 : Nat.multinomial Finset.univ (![19, 14, 6, 0] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm4 : Nat.multinomial Finset.univ (![19, 16, 5, 0] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm5 : Nat.multinomial Finset.univ (![20, 16, 3, 1] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm6 : Nat.multinomial Finset.univ (![21, 13, 4, 1] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hm7 : Nat.multinomial Finset.univ (![22, 10, 4, 2] : Fin 4 → ℕ) =
      recordMultinomialWitness := by
    rw [multinomial_fin4, recordMultinomialWitness_def]; decide
  have hlist := sum_card_permOrbit_add_twoSupport_le (by decide : 2 ≤ 4) ha2
    [(![17, 11, 9, 0] : Fin 4 → ℕ), ![19, 11, 8, 0], ![19, 14, 6, 0], ![19, 16, 5, 0],
      ![20, 16, 3, 1], ![21, 13, 4, 1], ![22, 10, 4, 2]]
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      exact ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      decide)
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 17) (by decide)⟩,
        ⟨disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 8) (by decide)⟩,
        ⟨disjoint_permOrbit_of_entryCount_ne (c := 6) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 6) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 6) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 6) (by decide)⟩,
        ⟨disjoint_permOrbit_of_entryCount_ne (c := 0) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 0) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 0) (by decide)⟩,
        ⟨disjoint_permOrbit_of_entryCount_ne (c := 20) (by decide),
          disjoint_permOrbit_of_entryCount_ne (c := 20) (by decide)⟩,
        disjoint_permOrbit_of_entryCount_ne (c := 21) (by decide), trivial, List.Pairwise.nil⟩)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    card_permOrbit_of_injective (by decide : Function.Injective (![17, 11, 9, 0] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 11, 8, 0] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 14, 6, 0] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![19, 16, 5, 0] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![20, 16, 3, 1] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![21, 13, 4, 1] : Fin 4 → ℕ)),
    card_permOrbit_of_injective (by decide : Function.Injective (![22, 10, 4, 2] : Fin 4 → ℕ))]
    at hlist
  exact hlist

end Papers.arxiv_2107_09107
