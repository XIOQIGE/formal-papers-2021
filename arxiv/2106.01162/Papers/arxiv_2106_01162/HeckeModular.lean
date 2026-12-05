module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John McKay, Yang-Hui He, "Kashiwa Lectures
   on "New Approaches to the Monster"", arXiv:2106.01162 (v1), https://arxiv.org/abs/2106.01162.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.Basic
public import PaperLib.NumberTheory.ModularForms.MoonshineGroup.GenusClassification
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Papers.arxiv_2106_01162.Defs
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import PaperLib.NumberTheory.ModularForms.HarveyMoore
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic

/-!
# Hecke Operators, Ogg's Primes, Balanced Partitions, and Replicability of $j_0$

This module formalizes the modular-forms, Hecke-operator, and arithmetic results from John McKay
and Yang-Hui He, *Kashiwa Lectures on "New Approaches to the Monster"* (`arXiv:2106.01162v1`),
under standard Lean axioms:

1. **Monster order and Ogg's 15 supersingular primes**: prime factorization of `monsterOrder`
   (`monsterOrder_primeFactors_eq`, `card_monsterOrder_primeFactors`), Ogg's characterization
   $\mathrm{genus}(\Gamma_0(p)^+) = 0 \iff p \mid |\mathbb{M}|$ (`ogg_theorem_monster_primes`),
   and generation of $\Gamma_0(p)^+$ by $\Gamma_0(p)$ and the Fricke involution $W_p$
   (`moonshineGroup_prime_eq_closure`).
2. **Balanced partitions, $S_{24}$, and Ramanujan $\Delta$**: the balanced partition $[1,2,7,14]$
   with balance number $14$ (`isBalancedPartition_1_2_7_14`), an explicit permutation in $S_{24}$
   of cycle shape $(1,2,7,14)$ (`balancedPerm24`, `balancedPerm24_cycleType_and_fixedPoints`),
   the partition count $p(24) = 1575$ (`card_partition_24`), weak multiplicativity and the
   prime-square Hecke relation for Ramanujan's $\tau$ (`ramanujanTau_weakly_multiplicative`,
   `ramanujanTau_euler_relation`), and the formal Euler-factor power-series identity
   (`formal_euler_factor_identity`, `ramanujanTau_formal_euler_factor`).
3. **Sublattice correspondence and weight-zero Hecke operators**: explicit matrix and coordinate
   formulas for $T_n$ (`heckeZero_apply`, `heckeZero_apply_eq_sum`, `heckeZero_eq_twistedHecke`),
   the $n = 2$ formula $T_2 f(z) = \tfrac{1}{2}(f(2z) + f(z/2) + f((z+1)/2))$
   (`heckeZero_two_apply`), the 3 index-2 sublattices (`reps_two_card_and_sublattices`), and the
   caption discrepancy counterexample (`sublattice_caption_printed_counterexample`).
4. **Faber polynomials and complete replicability of $j_0 = j - 744$**: the shift identity
   $F_{n,j_0}(X - 744) = F_{n,j}(X)$ (`jNormalizedFaberPoly_comp_sub`,
   `aeval_jNormalized_jNormalizedFaberPoly`), the main analytic theorem
   $T_n(j_0) = \tfrac{1}{n} F_n(j_0)$ (`heckeZero_jNormalized_eq_faber`), the Grunsky and
   divisor-sum coefficient formulas (`laurentQExpansion_heckeZero_jNormalized_coeff`),
   replicability and complete replicability of $j_0$ (`isReplicable_jNormalizedCoeff`,
   `replicateCoeff_jNormalizedCoeff`, `isCompletelyReplicable_jNormalizedCoeff`), and uniqueness
   of $j_0$ as a normalized level-one weakly holomorphic modular function
   (`jNormalized_unique_of_levelOne`).
5. **Leech lattice $II_{25,1}$ Weyl vector and mod-70 identity**: $\sum_{k=1}^{24} k^2 = 70^2$
   (`sum_sq_one_to_24_eq_70_sq`), exact values of $c_2, c_3, c_4$ of $j$ derived from
   $j \Delta = E_4^3$ (`jLaurentIntCoeff_two`, `jLaurentIntCoeff_three`, `jLaurentIntCoeff_four`),
   and $\sum_{k=1}^{24} c_k^2 \equiv 42 \pmod{70}$ (`sum_sq_jNormalizedCoeff_mod_70`).
-/

public section

open UpperHalfPlane Polynomial
open scoped Manifold MatrixGroups ModularForm PowerSeries LaurentSeries

namespace Papers.arxiv_2106_01162

local notation "𝕢" => Function.Periodic.qParam
local notation "lqExp" => TauCeti.UpperHalfPlane.laurentQExpansion 1

/-! ### Section 1: Monster Order and Ogg's 15 Supersingular Primes -/

private lemma primeFactors_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n * p).primeFactors = n.primeFactors ∪ {p} := by
  rw [Nat.primeFactors_mul hn hp.ne_zero, hp.primeFactors]

private lemma primeFactors_mul_prime_pow {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hk : k ≠ 0) :
    (n * p ^ k).primeFactors = n.primeFactors ∪ {p} := by
  rw [Nat.primeFactors_mul hn (pow_ne_zero k hp.ne_zero), Nat.primeFactors_pow p hk,
    hp.primeFactors]

/-- The prime factors of the Monster group order are precisely the 15 supersingular primes
$\{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71\}$. -/
theorem monsterOrder_primeFactors_eq :
    monsterOrder.primeFactors = ModularForm.moonshineGenusZeroPrimes := by
  rw [monsterOrder_def, ModularForm.moonshineGenusZeroPrimes_def,
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 71),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 59),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 47),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 41),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 31),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 29),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 23),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 19),
    primeFactors_mul_prime (by positivity) (by decide : Nat.Prime 17),
    primeFactors_mul_prime_pow (by positivity) (by decide : Nat.Prime 13) (by norm_num),
    primeFactors_mul_prime_pow (by positivity) (by decide : Nat.Prime 11) (by norm_num),
    primeFactors_mul_prime_pow (by positivity) (by decide : Nat.Prime 7) (by norm_num),
    primeFactors_mul_prime_pow (by positivity) (by decide : Nat.Prime 5) (by norm_num),
    primeFactors_mul_prime_pow (by positivity) (by decide : Nat.Prime 3) (by norm_num),
    Nat.primeFactors_pow 2 (by norm_num), (by decide : Nat.Prime 2).primeFactors]
  decide

/-- Exactly 15 distinct primes divide the order of the Monster group. -/
theorem card_monsterOrder_primeFactors : monsterOrder.primeFactors.card = 15 := by
  rw [monsterOrder_primeFactors_eq, ModularForm.card_moonshineGenusZeroPrimes]

/-- Ogg's theorem: for a prime $p$, the modular curve $X_0(p)^+ = \Gamma_0(p)^+ \backslash
\mathbb{H}^*$ has genus $0$ if and only if $p$ divides $|\mathbb{M}|$. -/
theorem ogg_theorem_monster_primes {p : ℕ} (hp : p.Prime) :
    ModularForm.moonshineGenus p = 0 ↔ p ∈ monsterOrder.primeFactors := by
  rw [monsterOrder_primeFactors_eq]
  exact ModularForm.moonshineGenus_eq_zero_iff_of_prime hp

/-- For every prime $p$, the moonshine group $\Gamma_0(p)^+$ is generated by $\Gamma_0(p)$ and
the rescaled Fricke involution $W_p$. -/
theorem moonshineGroup_prime_eq_closure {p : ℕ} (hp : p.Prime) :
    ModularForm.moonshineGroup p =
      Subgroup.closure
        (((↑(CongruenceSubgroup.Gamma0 p) : Subgroup (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)) ∪
          {ModularForm.frickeGL p hp.pos}) := by
  set G0 : Subgroup (GL (Fin 2) ℝ) := ↑(CongruenceSubgroup.Gamma0 p)
  set W : GL (Fin 2) ℝ := ModularForm.frickeGL p hp.pos
  set H : Subgroup (GL (Fin 2) ℝ) := Subgroup.closure ((G0 : Set (GL (Fin 2) ℝ)) ∪ {W})
  have hG0_le : G0 ≤ H := fun g hg ↦ Subgroup.subset_closure (Or.inl hg)
  have hW_mem : W ∈ H := Subgroup.subset_closure (Or.inr rfl)
  apply le_antisymm
  · intro g hg
    have hW_moon : W ∈ ModularForm.moonshineGroup p :=
      ModularForm.frickeGL_mem_moonshineGroup hp.pos
    have hex : TauCeti.Nat.IsExactDivisor p p := TauCeti.Nat.isExactDivisor_self hp.ne_zero
    have hW_hom : ModularForm.moonshineExactDivisorHom p ⟨W, hW_moon⟩ = ⟨p, hex⟩ := by
      obtain ⟨M, hM, hW_eq⟩ : ∃ (M : Matrix (Fin 2) (Fin 2) ℤ)
          (hM : TauCeti.IsAtkinLehnerMatrix p p M),
          W = ModularForm.atkinLehnerGL p p M hM hex.pos :=
        ⟨_, _, ModularForm.frickeGL_def p hp.pos⟩
      have hsub : (⟨W, hW_moon⟩ : ModularForm.moonshineGroup p) =
          ⟨ModularForm.atkinLehnerGL p p M hM hex.pos,
            ModularForm.atkinLehnerGL_mem_moonshineGroup hex M hM⟩ := Subtype.ext hW_eq
      rw [hsub, ModularForm.moonshineExactDivisorHom_atkinLehnerGL]
    set q := ModularForm.moonshineExactDivisorHom p ⟨g, hg⟩
    rcases hp.eq_one_or_self_of_dvd q.1 q.2.dvd with h1 | hp_eq
    · have hker : (⟨g, hg⟩ : ModularForm.moonshineGroup p) ∈
          (ModularForm.moonshineExactDivisorHom p).ker := by
        rw [MonoidHom.mem_ker]; exact TauCeti.Nat.ExactDivisor.ext h1
      rw [ModularForm.ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf] at hker
      exact hG0_le hker
    · have hker : (⟨g, hg⟩ * (⟨W, hW_moon⟩ : ModularForm.moonshineGroup p)⁻¹) ∈
          (ModularForm.moonshineExactDivisorHom p).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hW_hom,
          show ModularForm.moonshineExactDivisorHom p ⟨g, hg⟩ = ⟨p, hex⟩ from
            TauCeti.Nat.ExactDivisor.ext hp_eq, mul_inv_cancel]
      rw [ModularForm.ker_moonshineExactDivisorHom, Subgroup.mem_subgroupOf] at hker
      simpa using H.mul_mem (hG0_le hker) hW_mem
  · exact (Subgroup.closure_le _).mpr <| Set.union_subset
      (ModularForm.gamma0_le_moonshineGroup p)
      (Set.singleton_subset_iff.mpr (ModularForm.frickeGL_mem_moonshineGroup hp.pos))

/-! ### Section 2: Balanced Partitions, $S_{24}$, and Ramanujan $\Delta$ -/

/-- The cycle lengths $[1, 2, 7, 14]$ form a balanced partition of $24$ with balance number
$14$. -/
theorem isBalancedPartition_1_2_7_14 :
    IsBalancedPartition [1, 2, 7, 14] 14 ∧ [1, 2, 7, 14].sum = 24 := by
  rw [isBalancedPartition_def]
  refine ⟨⟨by decide, by decide, fun i hi ↦ ?_⟩, by decide⟩
  have hi4 : i < 4 := hi
  interval_cases i <;> rfl

/-- A concrete permutation in $S_{24}$ with disjoint cycle decomposition
$(0)(1,2)(3,4,5,6,7,8,9)(10,11,\dots,23)$ of balanced shape $(1, 2, 7, 14)$. -/
def balancedPerm24 : Equiv.Perm (Fin 24) :=
  List.formPerm ([1, 2] : List (Fin 24)) *
    List.formPerm ([3, 4, 5, 6, 7, 8, 9] : List (Fin 24)) *
    List.formPerm ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24))

/-- Explicit defining formula for `balancedPerm24`. -/
theorem balancedPerm24_def :
    balancedPerm24 =
      List.formPerm ([1, 2] : List (Fin 24)) *
        List.formPerm ([3, 4, 5, 6, 7, 8, 9] : List (Fin 24)) *
        List.formPerm
          ([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) := by
  rw [balancedPerm24]

private lemma cycleType_formPerm_of_nodup {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    l.formPerm.cycleType = {l.length} := by
  have hne : ∀ x : α, l ≠ [x] := fun x hx ↦ by rw [hx] at hlen; simp at hlen
  rw [(List.isCycle_formPerm hnd hlen).cycleType, List.support_formPerm_of_nodup l hnd hne,
    List.toFinset_card_of_nodup hnd]

/-- `balancedPerm24` has nontrivial cycle type $\{2, 7, 14\}$ and unique fixed point $\{0\}$,
giving full cycle-length partition $(1, 2, 7, 14)$ of $24$. -/
theorem balancedPerm24_cycleType_and_fixedPoints :
    balancedPerm24.cycleType = {2, 7, 14} ∧
      Finset.univ.filter (fun x : Fin 24 ↦ balancedPerm24 x = x) = {0} := by
  set l2 : List (Fin 24) := [1, 2]
  set l7 : List (Fin 24) := [3, 4, 5, 6, 7, 8, 9]
  set l14 : List (Fin 24) := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
  have hdisj (a b : List (Fin 24)) (h : ∀ x : Fin 24, x ∈ a → x ∉ b) : a.Disjoint b :=
    fun x hx ↦ h x hx
  have hd27 : Equiv.Perm.Disjoint l2.formPerm l7.formPerm :=
    (List.formPerm_disjoint_iff (by decide) (by decide) (by decide) (by decide)).mpr
      (hdisj l2 l7 (by decide))
  have hd214 : Equiv.Perm.Disjoint l2.formPerm l14.formPerm :=
    (List.formPerm_disjoint_iff (by decide) (by decide) (by decide) (by decide)).mpr
      (hdisj l2 l14 (by decide))
  have hd714 : Equiv.Perm.Disjoint l7.formPerm l14.formPerm :=
    (List.formPerm_disjoint_iff (by decide) (by decide) (by decide) (by decide)).mpr
      (hdisj l7 l14 (by decide))
  refine ⟨?_, by rw [balancedPerm24_def]; decide⟩
  rw [balancedPerm24_def, (hd214.mul_left hd714).cycleType_mul, hd27.cycleType_mul,
    cycleType_formPerm_of_nodup l2 (by decide) (by decide),
    cycleType_formPerm_of_nodup l7 (by decide) (by decide),
    cycleType_formPerm_of_nodup l14 (by decide) (by decide)]
  decide

/-! #### Computing $p(24) = 1575$ via the restricted-partition recurrence -/

private def partRow (prev : List ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    let cur := partRow prev k m
    cur ++ [prev.getD (m + 1) 0 + if k ≤ m + 1 then cur.getD (m + 1 - k) 0 else 0]

private def partTable (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | k + 1 => partRow (partTable N k) (k + 1) N

private lemma partRow_length (prev : List ℕ) (k m : ℕ) :
    (partRow prev k m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [partRow, ih]

private lemma card_restricted_zero (k : ℕ) :
    (Nat.Partition.restricted 0 (· ≤ k)).card = 1 := by
  have h : Nat.Partition.restricted 0 (· ≤ k) = Finset.univ := by
    ext p; simp [Nat.Partition.restricted]
  rw [h, Finset.card_univ, Fintype.card_unique]

private lemma card_restricted_succ_zero (n : ℕ) :
    (Nat.Partition.restricted (n + 1) (· ≤ 0)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.le_zero] at hp
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos := p.parts_pos hx
  have hzero := hp x hx
  omega

private lemma card_restricted_succ_step (n k : ℕ) :
    (Nat.Partition.restricted n (· ≤ k + 1)).card =
      (Nat.Partition.restricted n (· ≤ k)).card +
        if k + 1 ≤ n then (Nat.Partition.restricted (n - (k + 1)) (· ≤ k + 1)).card else 0 := by
  set S := Nat.Partition.restricted n (· ≤ k + 1)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ k + 1 ∈ p.parts), add_comm]
  congr 1
  · congr 1; ext p
    simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hle, hnot⟩ i hi ↦ by
        have := hle i hi; have : i ≠ k + 1 := fun h ↦ hnot (h ▸ hi); omega,
      fun hle ↦ ⟨fun i hi ↦ (hle i hi).trans (Nat.le_succ k),
        fun hk ↦ by have := hle (k + 1) hk; omega⟩⟩
  · split_ifs with hkn
    · refine Finset.card_bij
        (fun p hp ↦ Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn
          ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
        simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.Partition.partitionWithPartEquiv_apply_parts] at hpS ⊢
        exact fun i hi ↦ hpS i (Multiset.erase_subset _ _ hi)
      · intro p₁ _ p₂ _ heq
        exact congrArg Subtype.val
          ((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn).injective heq)
      · intro q hq
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let p := (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hkn).symm q
        refine ⟨p.1, ?_, by simp [p]⟩
        simp only [S, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i hi ↦ ?_, p.2⟩
        have h1 : p.1.parts.erase (k + 1) = q.parts := by simp [p]
        rw [← Multiset.cons_erase p.2, h1, Multiset.mem_cons] at hi
        rcases hi with rfl | hiq
        · exact le_rfl
        · exact hq i hiq
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := Nat.Partition.le_of_mem_parts (Finset.mem_filter.mp hp).2
      omega

private lemma partRow_getD_eq {prev : List ℕ} {k N : ℕ}
    (hprev : ∀ i ≤ N, prev.getD i 0 = (Nat.Partition.restricted i (· ≤ k)).card) :
    ∀ m ≤ N, ∀ i ≤ m,
      (partRow prev (k + 1) m).getD i 0 = (Nat.Partition.restricted i (· ≤ k + 1)).card := by
  intro m hm
  induction m with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simpa [partRow] using (card_restricted_zero (k + 1)).symm
  | succ m ih =>
    intro i hi
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have hlen : (partRow prev (k + 1) m).length = m + 1 := partRow_length prev (k + 1) m
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simp only [partRow]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hmN i (Nat.lt_succ_iff.mp hlt)
    · simp only [partRow]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
        hprev (m + 1) hm, card_restricted_succ_step (m + 1) k]
      congr 1
      split_ifs with hk
      · exact ih hmN (m + 1 - (k + 1)) (by omega)
      · rfl

private lemma partTable_getD_eq (N k : ℕ) :
    ∀ n ≤ N, (partTable N k).getD n 0 = (Nat.Partition.restricted n (· ≤ k)).card := by
  induction k with
  | zero =>
    intro n hn
    cases n with
    | zero => simpa [partTable] using (card_restricted_zero 0).symm
    | succ n =>
      rw [card_restricted_succ_zero]
      simp [partTable, List.getD_eq_getElem?_getD, Nat.lt_of_succ_le hn]
  | succ k ih =>
    intro n hn
    exact partRow_getD_eq ih N le_rfl n hn

/-- The number of unrestricted integer partitions of $24$ (and hence the number of conjugacy
classes of $S_{24}$) is $p(24) = 1575$. -/
theorem card_partition_24 : Fintype.card (Nat.Partition 24) = 1575 := by
  have hall : Nat.Partition.restricted 24 (· ≤ 24) = Finset.univ := by
    ext p
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun _ hi ↦ Nat.Partition.le_of_mem_parts hi
  rw [← Finset.card_univ, ← hall, ← partTable_getD_eq 24 24 24 le_rfl]
  decide

/-- Ramanujan's $\tau$-function is weakly multiplicative: $\tau(mn) = \tau(m)\tau(n)$ whenever
$\gcd(m, n) = 1$. -/
theorem ramanujanTau_weakly_multiplicative {m n : ℕ} (hmn : Nat.Coprime m n) :
    ModularForm.ramanujanTau (m * n) =
      ModularForm.ramanujanTau m * ModularForm.ramanujanTau n :=
  ModularForm.ramanujanTau_mul hmn

/-- For every prime $p$, Ramanujan's $\tau$-function satisfies the weight-12 Euler relation
$\tau(p)^2 - \tau(p^2) = p^{11}$. -/
theorem ramanujanTau_euler_relation {p : ℕ} (hp : p.Prime) :
    ModularForm.ramanujanTau p ^ 2 - ModularForm.ramanujanTau (p ^ 2) = (p : ℤ) ^ 11 := by
  have h := ModularForm.ramanujanTau_prime_pow_add_two hp 0
  simp only [zero_add, pow_one, pow_zero, ModularForm.ramanujanTau_one, mul_one] at h
  linarith

/-- Formal Euler-factor power-series identity: if a sequence $a : \mathbb{N} \to R$ over a
commutative ring satisfies $a(1) = 1$ and the prime-power recurrence
$a(p^{r+2}) = a(p) a(p^{r+1}) - b a(p^r)$, then
$(1 - a(p) X + b X^2) \sum_{r \ge 0} a(p^r) X^r = 1$. -/
theorem formal_euler_factor_identity {R : Type*} [CommRing R] {a : ℕ → R} {p : ℕ} {b : R}
    (ha1 : a 1 = 1)
    (hrec : ∀ r : ℕ, a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - b * a (p ^ r)) :
    (1 - PowerSeries.C (a p) * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun r ↦ a (p ^ r)) = 1 := by
  ext n
  cases n with
  | zero => simp [sub_mul, add_mul, ha1]
  | succ n =>
    cases n with
    | zero =>
      simp [sub_mul, add_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ha1,
        pow_two, mul_assoc]
    | succ r =>
      have hX2 : (PowerSeries.C b * PowerSeries.X ^ 2 *
          PowerSeries.mk (fun k ↦ a (p ^ k))).coeff (r + 2) = b * a (p ^ r) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, pow_two, mul_assoc,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have hX1 : (PowerSeries.C (a p) * PowerSeries.X *
          PowerSeries.mk (fun k ↦ a (p ^ k))).coeff (r + 2) = a p * a (p ^ (r + 1)) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk, hX1, hX2, hrec r,
        PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
      ring

/-- Formal Euler-factor identity instantiated on Ramanujan's $\tau$-function with weight-12
character term $b_p = p^{11}$. -/
theorem ramanujanTau_formal_euler_factor {p : ℕ} (hp : p.Prime) :
    (1 - PowerSeries.C (ModularForm.ramanujanTau p) * PowerSeries.X +
        PowerSeries.C ((p : ℤ) ^ 11) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun r ↦ ModularForm.ramanujanTau (p ^ r)) = 1 :=
  formal_euler_factor_identity ModularForm.ramanujanTau_one
    (ModularForm.ramanujanTau_prime_pow_add_two hp)

/-! ### Section 3: Sublattice Correspondence and Weight-Zero Hecke Operator $T_n$ -/

/-- Matrix-representative formula for the weight-zero Hecke operator $T_n$:
$$(T_n f)(z) = \frac{1}{n} \sum_{A \in \mathrm{reps}(n)} f(A \cdot z).$$ -/
theorem heckeZero_apply (n : ℕ) [NeZero n] (f : ℍ → ℂ) (z : ℍ) :
    heckeZero n f z =
      (1 / (n : ℂ)) * ∑ A : FixedDetMatrices.reps (n : ℤ),
        f (FixedDetMatrices.toGLReal (Int.natCast_ne_zero.2 (NeZero.ne n)) A.1 • z) := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [heckeZero_def, TauCeti.heckeSlashLevelOne_def, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [ModularForm.rat_slash, ← FixedDetMatrices.toGLReal_eq_map_toGL, ModularForm.slash_apply]
  have hdet : ((FixedDetMatrices.toGLReal hn A.1).det : ℝ) = (n : ℝ) := by
    simpa using FixedDetMatrices.det_toGLReal hn A.1
  have hsig :
      UpperHalfPlane.σ (FixedDetMatrices.toGLReal hn A.1) = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ, hdet, Nat.pos_of_ne_zero (NeZero.ne n)]
  rw [hsig, ContinuousAlgEquiv.refl_apply, hdet, abs_of_pos hn_pos, neg_zero, zpow_zero, mul_one,
    zero_sub, zpow_neg_one, Complex.ofReal_natCast, one_div, mul_comm]

/-- Explicit divisor-coordinate formula for the weight-zero Hecke operator $T_n$:
$$(T_n f)(z) = \frac{1}{n} \sum_{a \mid n} \sum_{0 \le b < n/a}
f\!\left(\frac{az + b}{n/a}\right).$$ -/
theorem heckeZero_apply_eq_sum (n : ℕ) [NeZero n] (f : ℍ → ℂ) (z : ℍ) :
    heckeZero n f z =
      (1 / (n : ℂ)) * ∑ a ∈ n.divisors.attach, ∑ b ∈ Finset.range (n / a.1),
        f ⟨((a.1 : ℂ) * (z : ℂ) + (b : ℂ)) / ((n / a.1 : ℕ) : ℂ), by
          simpa [mul_comm] using UpperHalfPlane.im_add_natCast_div_pos
            ⟨(a.1 : ℂ) * (z : ℂ),
              UpperHalfPlane.im_natCast_mul_pos (Nat.pos_of_mem_divisors a.2) z⟩ b
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n))
              (Nat.dvd_of_mem_divisors a.2)) (Nat.pos_of_mem_divisors a.2))⟩ := by
  rw [heckeZero_def, TauCeti.heckeSlashLevelOne_eq_sum_heckeSlashUpperTri_slash,
    Finset.sum_apply, Finset.mul_sum, ← Finset.sum_attach (s := n.divisorsAntidiagonal)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1.1, Nat.mem_divisors.mpr
    ⟨⟨p.1.2, (Nat.mem_divisorsAntidiagonal.mp p.2).1.symm⟩, NeZero.ne n⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1.1 = p₂.1.1 := congrArg Subtype.val h
    have hmul1 : p₁.1.1 * p₁.1.2 = n := (Nat.mem_divisorsAntidiagonal.mp p₁.2).1
    have hmul2 : p₂.1.1 * p₂.1.2 = n := (Nat.mem_divisorsAntidiagonal.mp p₂.2).1
    have ha1 : 0 < p₁.1.1 :=
      Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal p₁.2)
    have h2 : p₁.1.2 = p₂.1.2 := Nat.eq_of_mul_eq_mul_left ha1
      (calc p₁.1.1 * p₁.1.2 = n := hmul1
        _ = p₂.1.1 * p₂.1.2 := hmul2.symm
        _ = p₁.1.1 * p₂.1.2 := by rw [h1])
    exact Subtype.ext (Prod.ext h1 h2)
  · intro a _
    have had : a.1 * (n / a.1) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a.2)
    exact ⟨⟨(a.1, n / a.1), Nat.mem_divisorsAntidiagonal.mpr ⟨had, NeZero.ne n⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  · intro p _
    have hmul : p.1.1 * p.1.2 = n := (Nat.mem_divisorsAntidiagonal.mp p.2).1
    have ha : 0 < p.1.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal p.2)
    have hd : 0 < p.1.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal p.2)
    have hdiv : n / p.1.1 = p.1.2 := Nat.eq_of_mul_eq_mul_left ha
      (by rw [Nat.mul_div_cancel' ⟨p.1.2, hmul.symm⟩, hmul])
    have : NeZero p.1.1 := ⟨ha.ne'⟩
    rw [TauCeti.slash_natDiagGL_d_one_apply,
      PaperLib.ModularForm.heckeSlashUpperTri_apply_eq_inv_mul_sum 0 hd]
    have hfac : (p.1.1 : ℂ) ^ ((0 : ℤ) - 1) * (p.1.2 : ℂ)⁻¹ = 1 / (n : ℂ) := by
      rw [zero_sub, zpow_neg_one, ← mul_inv, ← Nat.cast_mul, hmul, one_div]
    rw [← mul_assoc, hfac]
    congr 1
    refine Finset.sum_bij (fun (b : Fin p.1.2) _ ↦ (b : ℕ))
      (fun b _ ↦ Finset.mem_range.mpr (by rw [hdiv]; exact b.2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, by rw [← hdiv]; exact Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
      (fun b _ ↦ congrArg f <| UpperHalfPlane.ext <| by
        simp only [TauCeti.coe_scaleGL_smul, hdiv])

/-- The classical weight-zero Hecke operator $T_n$ coincides with the untwisted specialization
of `twistedHecke` to the constant family $a \mapsto f$. -/
theorem heckeZero_eq_twistedHecke (n : ℕ) [NeZero n] (f : ℍ → ℂ) (z : ℍ) :
    heckeZero n f z = twistedHecke n (fun _ ↦ f) z := by
  rw [heckeZero_apply_eq_sum, twistedHecke_apply, ← Finset.sum_attach (s := n.divisors)]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have ha : 0 < a.1 := Nat.pos_of_mem_divisors a.2
  have hd : 0 < n / a.1 := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.dvd_of_mem_divisors a.2)) ha
  simp [ha, hd]

/-- Explicit $n = 2$ weight-zero Hecke operator formula:
$$T_2 f(z) = \frac{1}{2}\left(f(2z) + f\!\left(\frac{z}{2}\right) +
f\!\left(\frac{z + 1}{2}\right)\right).$$ -/
theorem heckeZero_two_apply (f : ℍ → ℂ) (z : ℍ) :
    heckeZero 2 f z =
      (1 / 2 : ℂ) *
        (f ⟨2 * (z : ℂ), UpperHalfPlane.im_natCast_mul_pos (by norm_num : 0 < 2) z⟩ +
         f ⟨(z : ℂ) / 2, by
           simpa using UpperHalfPlane.im_add_natCast_div_pos (p := 2) z 0 (by norm_num)⟩ +
         f ⟨((z : ℂ) + 1) / 2, by
           simpa using UpperHalfPlane.im_add_natCast_div_pos (p := 2) z 1 (by norm_num)⟩) := by
  rw [heckeZero_eq_twistedHecke, twistedHecke_apply]
  have hdiv2 : Nat.divisors 2 = {1, 2} := by decide
  rw [hdiv2, Finset.sum_pair (by norm_num)]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, one_mul, add_zero, div_one,
    Nat.zero_lt_succ, and_self, ↓reduceDIte]
  ring

private lemma int_z_linear_indep (z : ℍ) {a b : ℤ}
    (h : (a : ℂ) * (z : ℂ) + (b : ℂ) = 0) : a = 0 ∧ b = 0 := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have ha : a = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right z.im_pos.ne')
  subst ha
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
  exact ⟨rfl, h⟩

private lemma mem_closure_pair_iff (u v x : ℂ) :
    x ∈ AddSubgroup.closure ({u, v} : Set ℂ) ↔ ∃ k m : ℤ, x = (k : ℂ) * u + (m : ℂ) * v := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨k₁, m₁, rfl⟩ := ihx; obtain ⟨k₂, m₂, rfl⟩ := ihy
      exact ⟨k₁ + k₂, m₁ + m₂, by push_cast; ring⟩
    | neg x _ ihx =>
      obtain ⟨k, m, rfl⟩ := ihx
      exact ⟨-k, -m, by push_cast; ring⟩
  · rintro ⟨k, m, rfl⟩
    refine AddSubgroup.add_mem _ ?_ ?_
    · simpa [zsmul_eq_mul] using
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp : u ∈ ({u, v} : Set ℂ))) k
    · simpa [zsmul_eq_mul] using
        AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp : v ∈ ({u, v} : Set ℂ))) m

private noncomputable def latticeEquiv (z : ℍ) :
    (ℤ × ℤ) ≃+ AddSubgroup.closure ({(z : ℂ), 1} : Set ℂ) :=
  AddEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ),
        (mem_closure_pair_iff (z : ℂ) 1 _).mpr ⟨p.1, p.2, by ring⟩⟩
       map_zero' := by ext; simp
       map_add' := fun p q ↦ by ext; simp; ring } :
      (ℤ × ℤ) →+ AddSubgroup.closure ({(z : ℂ), 1} : Set ℂ))
    ⟨fun p q h ↦ by
      have hval := congrArg Subtype.val h
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hval
      have ⟨h1, h2⟩ := int_z_linear_indep z (a := p.1 - q.1) (b := p.2 - q.2) (by
        push_cast; linear_combination hval)
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2),
     fun ⟨w, hw⟩ ↦ by
      obtain ⟨k, m, rfl⟩ := (mem_closure_pair_iff (z : ℂ) 1 w).mp hw
      exact ⟨(k, m), by ext; simp⟩⟩

private lemma index_two_of_surj_zmod2 {G : Type*} [AddCommGroup G]
    (L : AddSubgroup G) (φ : G →+ ZMod 2) (hker : φ.ker = L) (hsurj : Function.Surjective φ) :
    L.index = 2 := by
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- There are exactly $3$ determinant-$2$ upper-triangular Hecke representatives in
`FixedDetMatrices.reps 2`, corresponding to the $3$ pairwise distinct index-$2$ sublattices
$2z\mathbb{Z} + \mathbb{Z}$, $z\mathbb{Z} + 2\mathbb{Z}$, and $(z + 1)\mathbb{Z} + 2\mathbb{Z}$
of $L_z = z\mathbb{Z} + \mathbb{Z}$. -/
theorem reps_two_card_and_sublattices (z : ℍ) :
    Fintype.card (FixedDetMatrices.reps (2 : ℤ)) = 3 ∧
      let L := AddSubgroup.closure ({(z : ℂ), 1} : Set ℂ)
      let L₁ := AddSubgroup.closure ({2 * (z : ℂ), 1} : Set ℂ)
      let L₂ := AddSubgroup.closure ({(z : ℂ), 2} : Set ℂ)
      let L₃ := AddSubgroup.closure ({(z : ℂ) + 1, 2} : Set ℂ)
      (L₁.addSubgroupOf L).index = 2 ∧
        (L₂.addSubgroupOf L).index = 2 ∧
        (L₃.addSubgroupOf L).index = 2 ∧
        L₁ ≠ L₂ ∧ L₁ ≠ L₃ ∧ L₂ ≠ L₃ := by
  have hcard : Fintype.card (FixedDetMatrices.reps (2 : ℤ)) = 3 := by
    have hnc := FixedDetMatrices.ncard_reps (2 : ℤ)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hnc
    exact hnc.trans (by decide : ArithmeticFunction.sigma 1 (2 : ℤ).natAbs = 3)
  refine ⟨hcard, ?_⟩
  dsimp only
  set L := AddSubgroup.closure ({(z : ℂ), 1} : Set ℂ)
  set L₁ := AddSubgroup.closure ({2 * (z : ℂ), 1} : Set ℂ)
  set L₂ := AddSubgroup.closure ({(z : ℂ), 2} : Set ℂ)
  set L₃ := AddSubgroup.closure ({(z : ℂ) + 1, 2} : Set ℂ)
  let e := (latticeEquiv z).symm
  let p1 : (ℤ × ℤ) →+ ZMod 2 :=
    { toFun := fun p ↦ (p.1 : ZMod 2), map_zero' := by simp, map_add' := by simp }
  let p2 : (ℤ × ℤ) →+ ZMod 2 :=
    { toFun := fun p ↦ (p.2 : ZMod 2), map_zero' := by simp, map_add' := by simp }
  let p3 : (ℤ × ℤ) →+ ZMod 2 :=
    { toFun := fun p ↦ ((p.1 + p.2 : ℤ) : ZMod 2),
      map_zero' := by simp,
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
  have hker1 : (p1.comp e.toAddMonoidHom).ker = L₁.addSubgroupOf L := by
    ext ⟨w, hw⟩
    obtain ⟨⟨a, b⟩, hab⟩ := (latticeEquiv z).surjective ⟨w, hw⟩
    have hval : w = (a : ℂ) * (z : ℂ) + (b : ℂ) := (congrArg Subtype.val hab).symm
    have hew : e ⟨w, hw⟩ = (a, b) := by simp [e, ← hab]
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hew,
      p1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.mem_addSubgroupOf,
      ZMod.intCast_zmod_eq_zero_iff_dvd, L₁, mem_closure_pair_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, b, by rw [hval, hk]; push_cast; ring⟩, fun ⟨k, m, hkm⟩ ↦ ?_⟩
    have ⟨h1, _⟩ := int_z_linear_indep z (a := a - 2 * k) (b := b - m) (by
      push_cast; linear_combination hval.symm.trans hkm)
    exact ⟨k, by omega⟩
  have hker2 : (p2.comp e.toAddMonoidHom).ker = L₂.addSubgroupOf L := by
    ext ⟨w, hw⟩
    obtain ⟨⟨a, b⟩, hab⟩ := (latticeEquiv z).surjective ⟨w, hw⟩
    have hval : w = (a : ℂ) * (z : ℂ) + (b : ℂ) := (congrArg Subtype.val hab).symm
    have hew : e ⟨w, hw⟩ = (a, b) := by simp [e, ← hab]
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hew,
      p2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.mem_addSubgroupOf,
      ZMod.intCast_zmod_eq_zero_iff_dvd, L₂, mem_closure_pair_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨a, k, by rw [hval, hk]; push_cast; ring⟩, fun ⟨k, m, hkm⟩ ↦ ?_⟩
    have ⟨_, h2⟩ := int_z_linear_indep z (a := a - k) (b := b - 2 * m) (by
      push_cast; linear_combination hval.symm.trans hkm)
    exact ⟨m, by omega⟩
  have hker3 : (p3.comp e.toAddMonoidHom).ker = L₃.addSubgroupOf L := by
    ext ⟨w, hw⟩
    obtain ⟨⟨a, b⟩, hab⟩ := (latticeEquiv z).surjective ⟨w, hw⟩
    have hval : w = (a : ℂ) * (z : ℂ) + (b : ℂ) := (congrArg Subtype.val hab).symm
    have hew : e ⟨w, hw⟩ = (a, b) := by simp [e, ← hab]
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hew,
      p3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.mem_addSubgroupOf,
      ZMod.intCast_zmod_eq_zero_iff_dvd, L₃, mem_closure_pair_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨a, k - a, by
        have hb : b = a + 2 * (k - a) := by omega
        rw [hval, hb]; push_cast; ring⟩,
      fun ⟨k, m, hkm⟩ ↦ ?_⟩
    have ⟨h1, h2⟩ := int_z_linear_indep z (a := a - k) (b := b - k - 2 * m) (by
      push_cast; linear_combination hval.symm.trans hkm)
    exact ⟨k + m, by omega⟩
  have hsurj1 : Function.Surjective (p1.comp e.toAddMonoidHom) :=
    fun r ↦ ⟨latticeEquiv z (r.val, 0), by simp [e, p1]⟩
  have hsurj2 : Function.Surjective (p2.comp e.toAddMonoidHom) :=
    fun r ↦ ⟨latticeEquiv z (0, r.val), by simp [e, p2]⟩
  have hsurj3 : Function.Surjective (p3.comp e.toAddMonoidHom) :=
    fun r ↦ ⟨latticeEquiv z (r.val, 0), by simp [e, p3]⟩
  have h1_not_L2 : (1 : ℂ) ∉ L₂ := by
    rw [mem_closure_pair_iff]; rintro ⟨k, m, hkm⟩
    have ⟨_, h2⟩ := int_z_linear_indep z (a := -k) (b := 1 - 2 * m) (by
      push_cast; linear_combination hkm)
    omega
  have h1_not_L3 : (1 : ℂ) ∉ L₃ := by
    rw [mem_closure_pair_iff]; rintro ⟨k, m, hkm⟩
    have ⟨h1, h2⟩ := int_z_linear_indep z (a := -k) (b := 1 - k - 2 * m) (by
      push_cast; linear_combination hkm)
    omega
  have hz_not_L3 : (z : ℂ) ∉ L₃ := by
    rw [mem_closure_pair_iff]; rintro ⟨k, m, hkm⟩
    have ⟨h1, h2⟩ := int_z_linear_indep z (a := 1 - k) (b := -k - 2 * m) (by
      push_cast; linear_combination hkm)
    omega
  exact ⟨index_two_of_surj_zmod2 _ _ hker1 hsurj1,
    index_two_of_surj_zmod2 _ _ hker2 hsurj2,
    index_two_of_surj_zmod2 _ _ hker3 hsurj3,
    fun h ↦ h1_not_L2 (h ▸ AddSubgroup.subset_closure (by simp)),
    fun h ↦ h1_not_L3 (h ▸ AddSubgroup.subset_closure (by simp)),
    fun h ↦ hz_not_L3 (h ▸ AddSubgroup.subset_closure (by simp))⟩

/-- Counterexample to the printed index-$2$ sublattice triple in Figure 2(b) and its footnote
($\mathbb{Z} + 2z\mathbb{Z}$, $\mathbb{Z} + (1 + 2z)\mathbb{Z}$, $2\mathbb{Z} + z\mathbb{Z}$):
for every $z \in \mathbb{H}$, because $1 \in \mathbb{Z}$, the second sublattice collapses to the
first: $\mathbb{Z} + (1 + 2z)\mathbb{Z} = \mathbb{Z} + 2z\mathbb{Z}$. -/
theorem sublattice_caption_printed_counterexample (z : ℍ) :
    AddSubgroup.closure ({1 + 2 * (z : ℂ), 1} : Set ℂ) =
      AddSubgroup.closure ({2 * (z : ℂ), 1} : Set ℂ) := by
  refine le_antisymm (AddSubgroup.closure_le _ |>.mpr ?_) (AddSubgroup.closure_le _ |>.mpr ?_)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact AddSubgroup.add_mem _
        (AddSubgroup.subset_closure (by simp))
        (AddSubgroup.subset_closure (by simp))
    · rw [Set.mem_singleton_iff.mp hx1]
      exact AddSubgroup.subset_closure (by simp)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · have hsub : (2 * (z : ℂ)) = (1 + 2 * (z : ℂ)) - 1 := by ring
      rw [hsub]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.subset_closure (by simp))
        (AddSubgroup.subset_closure (by simp))
    · rw [Set.mem_singleton_iff.mp hx1]
      exact AddSubgroup.subset_closure (by simp)

/-! ### Section 4: $T_n(j_0) = \tfrac{1}{n} F_n(j_0)$, Uniqueness, and Complete Replicability -/

private lemma jNormalized_eq_sub :
    ModularForm.jNormalized = TauCeti.ModularForm.j - fun _ ↦ (744 : ℂ) := by
  funext τ; exact ModularForm.jNormalized_def τ

private lemma laurentQExpansion_jNormalized_eq_sub :
    lqExp ModularForm.jNormalized = lqExp TauCeti.ModularForm.j - HahnSeries.C (744 : ℂ) := by
  rw [jNormalized_eq_sub, TauCeti.UpperHalfPlane.laurentQExpansion_sub
      TauCeti.ModularForm.meromorphicAt_cuspFunction_j
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 744),
    TauCeti.UpperHalfPlane.laurentQExpansion_const]

private lemma laurentQExpansion_jNormalized_eq_simplePoleLaurent :
    lqExp ModularForm.jNormalized =
      LaurentSeries.simplePoleLaurent ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff) := by
  rw [laurentQExpansion_jNormalized_eq_sub, ModularForm.laurentQExpansion_j_eq_simplePoleLaurent]
  ext m
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
  rcases lt_or_ge m (-1) with hlt | hge
  · simp [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt, show m ≠ 0 by omega]
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · simp [LaurentSeries.coeff_simplePoleLaurent_neg_one]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
      cases k with
      | zero =>
        simp [LaurentSeries.coeff_simplePoleLaurent_zero, ModularForm.jLaurentIntCoeff_zero]
      | succ k =>
        simp only [Nat.cast_eq_zero, Nat.succ_ne_zero, ↓reduceIte, sub_zero,
          LaurentSeries.coeff_simplePoleLaurent_natCast, Function.comp_apply,
          ModularForm.jNormalizedCoeff_succ]

private lemma lqExp_j_sub_C_744 :
    lqExp TauCeti.ModularForm.j - (HahnSeries.C.comp (algebraMap ℤ ℂ)) 744 =
      LaurentSeries.simplePoleLaurent ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff) := by
  rw [← laurentQExpansion_jNormalized_eq_simplePoleLaurent, laurentQExpansion_jNormalized_eq_sub]
  simp only [map_ofNat]

/-- Shifting the variable by $744$ turns the Faber polynomial of $j_0 = j - 744$ into the
Faber polynomial of $j$: $F_{n, j_0}(X - 744) = F_{n, j}(X)$ for all $n \in \mathbb{N}$. -/
theorem jNormalizedFaberPoly_comp_sub (n : ℕ) :
    (jNormalizedFaberPoly n).comp (X - C 744) = ModularForm.jFaberPoly n := by
  rw [ModularForm.eq_jFaberPoly_iff]
  intro m hm
  rw [Polynomial.laurentQExpansion_aeval_j, jNormalizedFaberPoly_def, Polynomial.eval₂_comp,
    Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, lqExp_j_sub_C_744,
    ← Polynomial.eval₂_map, Polynomial.map_faberPoly]
  exact Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos
    ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff) n hm

/-- Evaluating the $n$-th Faber polynomial of $j_0$ at $j_0(\tau)$ equals evaluating the $n$-th
Faber polynomial of $j$ at $j(\tau)$. -/
theorem aeval_jNormalized_jNormalizedFaberPoly (n : ℕ) (τ : ℍ) :
    Polynomial.aeval (ModularForm.jNormalized τ) (jNormalizedFaberPoly n) =
      Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly n) := by
  rw [← jNormalizedFaberPoly_comp_sub, Polynomial.aeval_comp, map_sub, aeval_X, aeval_C,
    ModularForm.jNormalized_def]
  simp

private lemma jNormalized_periodic :
    Function.Periodic (ModularForm.jNormalized ∘ ofComplex) 1 := by
  intro x
  simp only [Function.comp_apply, ModularForm.jNormalized_def]
  simpa only [Function.comp_apply] using congrArg (· - (744 : ℂ))
    (TauCeti.ModularForm.periodic_j_comp_ofComplex x)

private lemma jNormalized_mdiff : MDiff ModularForm.jNormalized := by
  rw [jNormalized_eq_sub]
  exact TauCeti.ModularForm.j_mdifferentiable.sub mdifferentiable_const

private lemma jNormalized_meromorphic :
    MeromorphicAt (cuspFunction 1 ModularForm.jNormalized) 0 := by
  rw [jNormalized_eq_sub]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub
    TauCeti.ModularForm.meromorphicAt_cuspFunction_j
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 744)

private lemma jNormalized_slash_SL2Z {γ : GL (Fin 2) ℝ}
    (hγ : γ ∈ (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range) :
    ModularForm.jNormalized ∣[(0 : ℤ)] γ = ModularForm.jNormalized := by
  obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.mp hγ
  ext τ
  change (ModularForm.jNormalized ∣[(0 : ℤ)] σ) τ = ModularForm.jNormalized τ
  rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one,
    ModularForm.jNormalized_def, ModularForm.jNormalized_def, TauCeti.ModularForm.j_smul_SL2Z]

private lemma laurentQExpansion_heckeZero_jNormalized_coeff_of_nonpos (n : ℕ) [NeZero n]
    {m : ℤ} (hm : m ≤ 0) :
    (lqExp (heckeZero n ModularForm.jNormalized)).coeff m =
      if m = -(n : ℤ) then 1 / (n : ℂ) else 0 := by
  rw [heckeZero_def, ModularForm.laurentQExpansion_heckeSlashLevelOne_coeff 0 n
    jNormalized_periodic jNormalized_mdiff jNormalized_meromorphic,
    laurentQExpansion_jNormalized_eq_simplePoleLaurent]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  split_ifs with hmn
  · subst hmn
    have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, NeZero.ne n⟩
    rw [Finset.sum_eq_single (n, 1)]
    · simp only [dvd_neg, dvd_refl, ↓reduceIte, zero_sub, zpow_neg_one, one_div]
      rw [Int.neg_ediv_of_dvd (dvd_refl _), Int.ediv_self (Int.natCast_ne_zero.mpr (NeZero.ne n)),
        Nat.cast_one, mul_one, LaurentSeries.coeff_simplePoleLaurent_neg_one, mul_one]
    · intro p hp hne
      split_ifs with hdvd
      · have ha : 0 < p.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
        have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hdiv : -(n : ℤ) / (p.1 : ℤ) = -(p.2 : ℤ) := by
          have : -(n : ℤ) = (p.1 : ℤ) * -(p.2 : ℤ) := by rw [← hmul]; push_cast; ring
          rw [this, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr ha.ne')]
        rw [hdiv]
        have hd_gt : 1 < p.2 := by
          by_contra hle
          have hd1 : p.2 = 1 := by omega
          exact hne (Prod.ext (by rw [← hmul, hd1, mul_one]) hd1)
        rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ (by nlinarith), mul_zero]
      · rfl
    · exact fun h ↦ absurd hmem h
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    split_ifs with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have ha : 0 < p.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
      have hd : 0 < p.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
      have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [hq, Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr ha.ne')]
      have hq_nonpos : q ≤ 0 := by nlinarith
      rcases eq_or_lt_of_le hq_nonpos with rfl | hq_neg
      · simp [LaurentSeries.coeff_simplePoleLaurent_zero]
      · have hqd_ne : q * (p.2 : ℤ) ≠ -1 := fun heq ↦ hmn <| by
          have hq1 : q = -1 := by nlinarith
          have hd1 : p.2 = 1 := by nlinarith
          have ha1 : p.1 = n := by rw [← hmul, hd1, mul_one]
          rw [hq, ha1, hq1]; ring
        have hle : q * (p.2 : ℤ) ≤ -1 := by nlinarith
        rw [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ (by omega), mul_zero]
    · rfl

/-- **Main analytic theorem**: for every $n \ge 1$ and $\tau \in \mathbb{H}$,
$$T_n(j_0)(\tau) = \frac{1}{n} F_n(j_0(\tau)),$$
where $F_n$ is the $n$-th Faber polynomial of $j_0 = j - 744$. -/
theorem heckeZero_jNormalized_eq_faber (n : ℕ) [NeZero n] (τ : ℍ) :
    heckeZero n ModularForm.jNormalized τ =
      (1 / (n : ℂ)) * Polynomial.aeval (ModularForm.jNormalized τ) (jNormalizedFaberPoly n) := by
  have hhol : MDiff (heckeZero n ModularForm.jNormalized) := by
    rw [heckeZero_def]
    exact TauCeti.mdifferentiable_heckeSlashLevelOne 0 n jNormalized_mdiff
  have hinv : ∀ (γ : SL(2, ℤ)) (z : ℍ),
      heckeZero n ModularForm.jNormalized (γ • z) = heckeZero n ModularForm.jNormalized z := by
    intro γ z
    have hsl : heckeZero n ModularForm.jNormalized ∣[(0 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ γ) =
        heckeZero n ModularForm.jNormalized := by
      rw [heckeZero_def]
      exact TauCeti.heckeSlashLevelOne_slash_eq 0 n (fun _ h ↦ jNormalized_slash_SL2Z h) ⟨γ, rfl⟩
    have hpt : (heckeZero n ModularForm.jNormalized ∣[(0 : ℤ)] γ) z =
        heckeZero n ModularForm.jNormalized z := congrFun hsl z
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] at hpt
    exact hpt
  have hmer : MeromorphicAt (cuspFunction 1 (heckeZero n ModularForm.jNormalized)) 0 := by
    rw [heckeZero_def]
    exact ModularForm.meromorphicAt_cuspFunction_heckeSlashLevelOne 0 n
      jNormalized_periodic jNormalized_mdiff jNormalized_meromorphic
  have hN : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction 1 (heckeZero n ModularForm.jNormalized)) 0 := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer,
      HahnSeries.le_orderTop_iff_forall]
    intro k hk
    have hlt : k < -(n : ℤ) := WithTop.coe_lt_coe.mp hk
    exact (laurentQExpansion_heckeZero_jNormalized_coeff_of_nonpos n (by omega)).trans
      (ite_eq_right_iff.mpr (by omega))
  rw [ModularForm.eq_sum_laurentQExpansion_coeff_jFaberPoly hhol hinv hmer hN τ,
    aeval_jNormalized_jNormalizedFaberPoly, Finset.sum_eq_single n]
  · rw [laurentQExpansion_heckeZero_jNormalized_coeff_of_nonpos n (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · intro m _ hmn
    rw [laurentQExpansion_heckeZero_jNormalized_coeff_of_nonpos n (by omega),
      ite_eq_right_iff.mpr (by omega), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- For $m \in \mathbb{N}$ and $n \ge 1$, the $q^m$-coefficient of $T_n(j_0)$ simultaneously
equals the Norton–Grunsky coefficient $h_{m,n}(j_0)$ and the classical Hecke divisor sum
$\sum_{d \mid \gcd(m,n)} d^{-1} c_{mn/d^2}$. -/
theorem laurentQExpansion_heckeZero_jNormalized_coeff (m n : ℕ) [NeZero n] :
    (lqExp (heckeZero n ModularForm.jNormalized)).coeff (m : ℤ) =
        ((ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) m n : ℚ) :
          ℂ) ∧
      (lqExp (heckeZero n ModularForm.jNormalized)).coeff (m : ℤ) =
        ∑ d ∈ (Nat.gcd m n).divisors,
          (1 / (d : ℂ)) * (ModularForm.jNormalizedCoeff (m * n / d ^ 2) : ℂ) := by
  constructor
  · have hfun : heckeZero n ModularForm.jNormalized =
        (1 / (n : ℂ)) • fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ)
          (ModularForm.jFaberPoly n) := by
      funext τ
      simp only [Pi.smul_apply, smul_eq_mul, heckeZero_jNormalized_eq_faber,
        aeval_jNormalized_jNormalizedFaberPoly]
    rw [hfun, TauCeti.UpperHalfPlane.laurentQExpansion_smul
        (Polynomial.meromorphicAt_cuspFunction_aeval_j _),
      HahnSeries.coeff_smul, smul_eq_mul, Polynomial.laurentQExpansion_aeval_j,
      ← jNormalizedFaberPoly_comp_sub, jNormalizedFaberPoly_def, Polynomial.eval₂_comp,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, lqExp_j_sub_C_744,
      ← Polynomial.eval₂_map, Polynomial.map_faberPoly,
      show (algebraMap ℤ ℂ : ℤ →+* ℂ) = Int.castRingHom ℂ from rfl,
      ← Polynomial.grunskyCoeff_def]
    have hmap := ModularForm.map_nortonGrunsky (Algebra.ofId ℚ ℂ)
      ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) m n
    have hcomp : ((Algebra.ofId ℚ ℂ) ∘ ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff)) =
        (Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff := by
      funext k; simp
    have hrhs :
        ModularForm.nortonGrunsky ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff) m n =
          (1 / (n : ℂ)) *
            Polynomial.grunskyCoeff ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff) n m := by
      rw [ModularForm.nortonGrunsky_def, map_inv₀, map_natCast, one_div]
    rw [← hrhs, ← hcomp]
    exact hmap.symm
  · rw [heckeZero_def, ModularForm.laurentQExpansion_heckeSlashLevelOne_coeff 0 n
      jNormalized_periodic jNormalized_mdiff jNormalized_meromorphic,
      laurentQExpansion_jNormalized_eq_simplePoleLaurent]
    have hsum :
        (∑ p ∈ n.divisorsAntidiagonal,
          if (p.1 : ℤ) ∣ (m : ℤ) then
            (p.1 : ℂ) ^ ((0 : ℤ) - 1) *
              (LaurentSeries.simplePoleLaurent
                ((Int.castRingHom ℂ) ∘ ModularForm.jNormalizedCoeff)).coeff
                ((m : ℤ) / (p.1 : ℤ) * (p.2 : ℤ))
          else 0) =
        ∑ p ∈ n.divisorsAntidiagonal,
          if p.1 ∣ m then
            (1 / (p.1 : ℂ)) * (ModularForm.jNormalizedCoeff (p.2 * (m / p.1)) : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Int.ofNat_dvd]
      split_ifs with hdv
      · rw [zero_sub, zpow_neg_one, one_div, ← Int.natCast_ediv, ← Nat.cast_mul,
          mul_comm (m / p.1), LaurentSeries.coeff_simplePoleLaurent_natCast]
        rfl
      · rfl
    rw [hsum]
    simpa [Nat.gcd_comm] using
      Nat.sum_divisorsAntidiagonal_ite_dvd (NeZero.ne n) m
        (fun a j ↦ (1 / (a : ℂ)) * (ModularForm.jNormalizedCoeff j : ℂ))

private lemma replicability_bundle_jNormalizedCoeff :
    ModularForm.IsReplicable ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) ∧
      ∀ ⦃k i : ℕ⦄, 1 ≤ k → 1 ≤ i →
        ((ModularForm.jNormalizedCoeff i : ℤ) : ℚ) =
          ModularForm.replicateCoeff ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) k i := by
  refine ModularForm.isReplicable_of_exists_replicate_sum
    (by simp) (fun _ i ↦ (ModularForm.jNormalizedCoeff i : ℚ)) ?_
  intro m n _ hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := laurentQExpansion_heckeZero_jNormalized_coeff m n
  apply Rat.cast_injective (α := ℂ)
  rw [h1.symm.trans h2]
  push_cast
  simp [one_div]

/-- The normalized $j$-invariant $j_0 = j - 744$ is replicable. -/
theorem isReplicable_jNormalizedCoeff :
    ModularForm.IsReplicable ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) :=
  replicability_bundle_jNormalizedCoeff.1

/-- Every replicate $j_0^{(k)}$ ($k \ge 1$) of $j_0 = j - 744$ coincides with $j_0$ itself. -/
theorem replicateCoeff_jNormalizedCoeff {k : ℕ} (hk : 1 ≤ k) :
    ModularForm.replicateCoeff ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) k =
      (Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff := by
  funext i
  cases i with
  | zero => simp [ModularForm.replicateCoeff_zero]
  | succ i => exact (replicability_bundle_jNormalizedCoeff.2 hk (Nat.succ_pos i)).symm

/-- The normalized $j$-invariant $j_0 = j - 744$ is completely replicable. -/
theorem isCompletelyReplicable_jNormalizedCoeff :
    ModularForm.IsCompletelyReplicable ((Int.cast : ℤ → ℚ) ∘ ModularForm.jNormalizedCoeff) := by
  rw [ModularForm.isCompletelyReplicable_def]
  intro k hk
  rw [replicateCoeff_jNormalizedCoeff hk]
  exact isReplicable_jNormalizedCoeff

/-- Uniqueness of $j_0 = j - 744$: any $\mathrm{SL}_2(\mathbb{Z})$-invariant holomorphic function
on $\mathbb{H}$ meromorphic at $i\infty$ with principal part $q^{-1}$ and zero constant term
equals $j_0$. -/
theorem jNormalized_unique_of_levelOne {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ)
    (hmer : MeromorphicAt (cuspFunction 1 f) 0)
    (hcoeff : ∀ n : ℤ, n ≤ 0 → (lqExp f).coeff n = if n = -1 then 1 else 0) :
    f = ModularForm.jNormalized := by
  have hN : ((-(1 : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 f) 0 := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer,
      HahnSeries.le_orderTop_iff_forall]
    intro k hk
    have hlt : k < -1 := WithTop.coe_lt_coe.mp hk
    exact (hcoeff k (by omega)).trans (ite_eq_right_iff.mpr (by omega))
  funext τ
  rw [ModularForm.eq_sum_laurentQExpansion_coeff_jFaberPoly hf hinv hmer hN τ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, neg_zero,
    Nat.cast_one, ModularForm.jFaberPoly_zero, ModularForm.jFaberPoly_one, map_one, map_sub,
    aeval_X, map_ofNat, hcoeff 0 le_rfl, hcoeff (-1) (by omega), ModularForm.jNormalized_def]
  norm_num

/-! ### Section 5: Leech Lattice $II_{25,1}$ Weyl Vector and Mod-70 Sum of Squares -/

/-- The Lucas cannonball identity $1^2 + 2^2 + \dots + 24^2 = 70^2$ witnessing the isotropic
Weyl vector $w = (0, 1, 2, \dots, 24; 70)$ in $II_{25,1}$. -/
theorem sum_sq_one_to_24_eq_70_sq : ∑ k ∈ Finset.Icc 1 24, k ^ 2 = 70 ^ 2 := by
  decide

/-! #### Integral $q$-expansion recurrence from $j \Delta = E_4^3$ and $1728 \Delta$ -/

private noncomputable def e4ZSeries : ℤ⟦X⟧ := 1 + 240 * TauCeti.divisorSumSeries 3
private noncomputable def e6ZSeries : ℤ⟦X⟧ := 1 - 504 * TauCeti.divisorSumSeries 5
private noncomputable def deltaZSeries : ℤ⟦X⟧ := PowerSeries.mk ModularForm.ramanujanTau
private noncomputable def qjZSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ match n with
    | 0 => 1
    | k + 1 => ModularForm.jLaurentIntCoeff k

private lemma qjZSeries_coeff_succ (k : ℕ) :
    qjZSeries.coeff (k + 1) = ModularForm.jLaurentIntCoeff k := by
  simp [qjZSeries]

private lemma map_deltaZSeries :
    deltaZSeries.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.discriminant := by
  ext n
  rw [PowerSeries.coeff_map, deltaZSeries, PowerSeries.coeff_mk, eq_intCast,
    ← ModularForm.ramanujanTau_spec]

private lemma map_qjZSeries :
    qjZSeries.map (Int.castRingHom ℂ) =
      qExpansion 1 (fun τ : ℍ ↦ 𝕢 1 τ * TauCeti.ModularForm.j τ) := by
  ext n
  cases n with
  | zero => simp [qjZSeries, TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero]
  | succ k =>
    have h := TauCeti.ModularForm.laurentQExpansion_j_coeff_natCast_sub_one (k + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    simp [qjZSeries, ← h, ModularForm.cast_jLaurentIntCoeff]

private lemma deltaZSeries_eq :
    1728 * deltaZSeries = e4ZSeries ^ 3 - e6ZSeries ^ 2 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_mul, map_ofNat, map_sub, map_pow, map_deltaZSeries,
    show e4ZSeries.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.E₄ from
      TauCeti.ModularForm.qExpansion_E₄_eq.symm,
    show e6ZSeries.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.E₆ from
      TauCeti.ModularForm.qExpansion_E₆_eq.symm]
  rw [TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq]
  ext n
  rw [show (1728 : ℂ⟦X⟧) = PowerSeries.C (1728 : ℂ) by rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_smul, smul_eq_mul, ← mul_assoc,
    show (1728 : ℂ) * (1728 : ℂ)⁻¹ = 1 by norm_num, one_mul]

private lemma qjZSeries_mul_deltaZSeries :
    qjZSeries * deltaZSeries = PowerSeries.X * e4ZSeries ^ 3 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_mul, map_pow, PowerSeries.map_X, map_qjZSeries, map_deltaZSeries,
    show e4ZSeries.map (Int.castRingHom ℂ) = qExpansion 1 ModularForm.E₄ from
      TauCeti.ModularForm.qExpansion_E₄_eq.symm]
  exact TauCeti.ModularForm.qExpansion_qParam_mul_j_mul_qExpansion_discriminant

private lemma ramanujanTau_eq_e4_sub_e6_div (n : ℕ) :
    1728 * ModularForm.ramanujanTau n =
      (e4ZSeries ^ 3).coeff n - (e6ZSeries ^ 2).coeff n := by
  have h := congrArg (PowerSeries.coeff n) deltaZSeries_eq
  simpa [deltaZSeries] using h

private lemma qjZSeries_coeff_rec (n : ℕ) :
    qjZSeries.coeff n =
      (e4ZSeries ^ 3).coeff n -
        ∑ k ∈ Finset.range n, qjZSeries.coeff k * ModularForm.ramanujanTau (n + 1 - k) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) qjZSeries_mul_deltaZSeries
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ qjZSeries.coeff i * deltaZSeries.coeff j),
    Finset.sum_range_succ, Finset.sum_range_succ] at h
  simp only [Nat.sub_self, Nat.add_sub_cancel_left, deltaZSeries, PowerSeries.coeff_mk,
    ModularForm.ramanujanTau_zero, mul_zero, add_zero, ModularForm.ramanujanTau_one, mul_one] at h
  linarith

/-! #### Fast computable evaluators verified against `e4ZSeries`, `e6ZSeries`, `qjZSeries` -/

private def foldlAdd {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : M :=
  (List.range n).foldl (fun acc k ↦ acc + f k) 0

private lemma foldlAdd_eq_finset_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    foldlAdd n f = ∑ k ∈ Finset.range n, f k := by
  have hgen : ∀ (l : List ℕ) (init : M),
      l.foldl (fun acc k ↦ acc + f k) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp [List.foldl_cons, ih, add_assoc]
  rw [foldlAdd, hgen, zero_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private def sigmaAux (k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => sigmaAux k n d + if (d + 1) ∣ n then (d + 1) ^ k else 0

private lemma sigmaAux_eq_sum (k n m : ℕ) :
    sigmaAux k n m = ∑ d ∈ Finset.range m, if (d + 1) ∣ n then (d + 1) ^ k else 0 := by
  induction m with
  | zero => simp [sigmaAux]
  | succ m ih => rw [sigmaAux, ih, Finset.sum_range_succ]

private def sigmaNat (k n : ℕ) : ℕ := sigmaAux k n n

private lemma sigmaNat_eq (k n : ℕ) : sigmaNat k n = ArithmeticFunction.sigma k n := by
  rw [sigmaNat, sigmaAux_eq_sum, ArithmeticFunction.sigma_apply]
  cases n with
  | zero => simp
  | succ m =>
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      exact Nat.mem_divisors.mpr ⟨hd.2, Nat.succ_ne_zero m⟩
    · intro d hd
      have hdvd : d ∣ m + 1 := Nat.dvd_of_mem_divisors hd
      have hpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hle : d ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      refine ⟨d - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rwa [Nat.sub_add_cancel hpos]⟩

private def e4CoeffZ (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (sigmaNat 3 n : ℤ)
private def e6CoeffZ (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (sigmaNat 5 n : ℤ)

private lemma e4CoeffZ_eq (n : ℕ) : e4CoeffZ n = e4ZSeries.coeff n := by
  cases n with
  | zero => simp [e4CoeffZ, e4ZSeries, TauCeti.constantCoeff_divisorSumSeries]
  | succ n =>
    rw [e4CoeffZ, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), sigmaNat_eq,
      e4ZSeries, map_add (PowerSeries.coeff (n + 1)), PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), zero_add,
      show (240 : ℤ⟦X⟧) = PowerSeries.C 240 by rfl, PowerSeries.coeff_C_mul,
      TauCeti.coeff_divisorSumSeries]

private lemma e6CoeffZ_eq (n : ℕ) : e6CoeffZ n = e6ZSeries.coeff n := by
  cases n with
  | zero => simp [e6CoeffZ, e6ZSeries, TauCeti.constantCoeff_divisorSumSeries]
  | succ n =>
    rw [e6CoeffZ, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), sigmaNat_eq,
      e6ZSeries, map_sub (PowerSeries.coeff (n + 1)), PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), zero_sub,
      show (504 : ℤ⟦X⟧) = PowerSeries.C 504 by rfl, PowerSeries.coeff_C_mul,
      TauCeti.coeff_divisorSumSeries, neg_mul]

private def listMulZ (a b : List ℤ) (N : ℕ) : List ℤ :=
  List.ofFn fun i : Fin N ↦ foldlAdd (i.1 + 1) fun k ↦ a.getD k 0 * b.getD (i.1 - k) 0

private lemma listMulZ_getD_eq {a b : List ℤ} {F G : ℤ⟦X⟧} {N n : ℕ}
    (ha : ∀ k < N, a.getD k 0 = F.coeff k) (hb : ∀ k < N, b.getD k 0 = G.coeff k)
    (hn : n < N) : (listMulZ a b N).getD n 0 = (F * G).coeff n := by
  rw [listMulZ, List.getD_eq_getElem _ _ (by simp [hn]), List.getElem_ofFn,
    foldlAdd_eq_finset_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ F.coeff i * G.coeff j)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k (by omega), hb (n - k) (by omega)]

private def qjBuildZ (e4c tau : List ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 =>
    let prev := qjBuildZ e4c tau m
    prev ++ [e4c.getD m 0 - foldlAdd m fun k ↦ prev.getD k 0 * tau.getD (m + 1 - k) 0]

private lemma qjBuildZ_length (e4c tau : List ℤ) (m : ℕ) : (qjBuildZ e4c tau m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [qjBuildZ, ih]

private lemma qjBuildZ_getD_eq {e4c tau : List ℤ} {M : ℕ}
    (he4c : ∀ k < M, e4c.getD k 0 = (e4ZSeries ^ 3).coeff k)
    (htau : ∀ k ≤ M, tau.getD k 0 = ModularForm.ramanujanTau k) :
    ∀ m ≤ M, ∀ n < m, (qjBuildZ e4c tau m).getD n 0 = qjZSeries.coeff n := by
  intro m hm
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    have hmM : m ≤ M := Nat.le_of_succ_le hm
    have hlen : (qjBuildZ e4c tau m).length = m := qjBuildZ_length e4c tau m
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | hEq
    · simp only [qjBuildZ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hmM n hlt
    · subst hEq
      simp only [qjBuildZ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
        he4c n (Nat.lt_of_succ_le hm), foldlAdd_eq_finset_sum, qjZSeries_coeff_rec n]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [ih hmM k hkn, htau (n + 1 - k) (by omega)]

private def qjExactList6 : List ℤ :=
  let e4L := List.ofFn fun i : Fin 7 ↦ e4CoeffZ i.1
  let e6L := List.ofFn fun i : Fin 7 ↦ e6CoeffZ i.1
  let e4_3L := listMulZ (listMulZ e4L e4L 7) e4L 7
  let e6_2L := listMulZ e6L e6L 7
  let tauL := List.ofFn fun i : Fin 7 ↦ (e4_3L.getD i.1 0 - e6_2L.getD i.1 0) / 1728
  qjBuildZ e4_3L tauL 6

private lemma qjExactList6_getD_eq {n : ℕ} (hn : n < 6) :
    qjExactList6.getD n 0 = qjZSeries.coeff n := by
  let e4L := List.ofFn fun i : Fin 7 ↦ e4CoeffZ i.1
  let e6L := List.ofFn fun i : Fin 7 ↦ e6CoeffZ i.1
  let e4_2L := listMulZ e4L e4L 7
  let e4_3L := listMulZ e4_2L e4L 7
  let e6_2L := listMulZ e6L e6L 7
  have he4 : ∀ k < 7, e4L.getD k 0 = e4ZSeries.coeff k := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [e4L, hk]), List.getElem_ofFn, e4CoeffZ_eq]
  have he6 : ∀ k < 7, e6L.getD k 0 = e6ZSeries.coeff k := fun k hk ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [e6L, hk]), List.getElem_ofFn, e6CoeffZ_eq]
  have he4_2 : ∀ k < 7, e4_2L.getD k 0 = (e4ZSeries * e4ZSeries).coeff k :=
    fun k hk ↦ listMulZ_getD_eq he4 he4 hk
  have he4_3 : ∀ k < 7, e4_3L.getD k 0 = (e4ZSeries ^ 3).coeff k := fun k hk ↦ by
    rw [show e4ZSeries ^ 3 = e4ZSeries * e4ZSeries * e4ZSeries by ring]
    exact listMulZ_getD_eq he4_2 he4 hk
  have he6_2 : ∀ k < 7, e6_2L.getD k 0 = (e6ZSeries ^ 2).coeff k := fun k hk ↦ by
    rw [pow_two]; exact listMulZ_getD_eq he6 he6 hk
  refine qjBuildZ_getD_eq (M := 6) (fun k hk ↦ he4_3 k (by omega)) (fun k hk ↦ ?_) 6 le_rfl n hn
  have hk7 : k < 7 := by omega
  rw [List.getD_eq_getElem _ _ (by simp [hk7]), List.getElem_ofFn,
    he4_3 k hk7, he6_2 k hk7, ← ramanujanTau_eq_e4_sub_e6_div k]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- The $q^2$-coefficient of the modular $j$-invariant is $21493760$. -/
theorem jLaurentIntCoeff_two : ModularForm.jLaurentIntCoeff 2 = 21493760 := by
  rw [← qjZSeries_coeff_succ 2, ← qjExactList6_getD_eq (by norm_num)]
  decide

/-- The $q^3$-coefficient of the modular $j$-invariant is $864299970$. -/
theorem jLaurentIntCoeff_three : ModularForm.jLaurentIntCoeff 3 = 864299970 := by
  rw [← qjZSeries_coeff_succ 3, ← qjExactList6_getD_eq (by norm_num)]
  decide

/-- The $q^4$-coefficient of the modular $j$-invariant is $20245856256$. -/
theorem jLaurentIntCoeff_four : ModularForm.jLaurentIntCoeff 4 = 20245856256 := by
  rw [← qjZSeries_coeff_succ 4, ← qjExactList6_getD_eq (by norm_num)]
  decide

/-! #### Shallow pure-`Nat` modular evaluator modulo $120960 = 1728 \cdot 70$ and modulo $70$ -/

private def tabulateNat (f : ℕ → ℕ) (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | len + 1 => f start :: tabulateNat f (start + 1) len

private def getNat : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, n + 1 => getNat t n

private lemma getNat_tabulateNat (f : ℕ → ℕ) (start len : ℕ) :
    ∀ n < len, getNat (tabulateNat f start len) n = f (start + n) := by
  induction len generalizing start with
  | zero => intro n hn; omega
  | succ len ih =>
    intro n hn
    cases n with
    | zero => simp [tabulateNat, getNat]
    | succ n =>
      simpa [tabulateNat, getNat, Nat.add_assoc, Nat.add_comm 1 n] using
        ih (start + 1) n (Nat.lt_of_succ_lt_succ hn)

private def sumMod (m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (sumMod m f n + f n) % m

private lemma sumMod_cast (m : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ((sumMod m f n : ℕ) : ZMod m) = ∑ k ∈ Finset.range n, ((f k : ℕ) : ZMod m) := by
  induction n with
  | zero => simp [sumMod]
  | succ n ih => rw [sumMod, ZMod.natCast_mod, Nat.cast_add, ih, Finset.sum_range_succ]

private def listMulMod (m : ℕ) (a b : List ℕ) (N : ℕ) : List ℕ :=
  tabulateNat (fun i ↦ sumMod m (fun k ↦ (getNat a k * getNat b (i - k)) % m) (i + 1)) 0 N

private lemma listMulMod_cast {m N n : ℕ} {a b : List ℕ} {F G : (ZMod m)⟦X⟧}
    (ha : ∀ k < N, ((getNat a k : ℕ) : ZMod m) = F.coeff k)
    (hb : ∀ k < N, ((getNat b k : ℕ) : ZMod m) = G.coeff k) (hn : n < N) :
    ((getNat (listMulMod m a b N) n : ℕ) : ZMod m) = (F * G).coeff n := by
  rw [listMulMod, getNat_tabulateNat _ 0 N n hn, zero_add, sumMod_cast, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ F.coeff i * G.coeff j)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ZMod.natCast_mod, Nat.cast_mul, ha k (by omega), hb (n - k) (by omega)]

private lemma qjMod70_of_rec {e4c tau qL : List ℕ} {M : ℕ}
    (he4c : ∀ k < M, ((getNat e4c k : ℕ) : ZMod 70) = ((e4ZSeries ^ 3).coeff k : ZMod 70))
    (htau : ∀ k ≤ M, ((getNat tau k : ℕ) : ZMod 70) = (ModularForm.ramanujanTau k : ZMod 70))
    (hrec : ∀ n : Fin M,
      (getNat qL n.1 +
        sumMod 70 (fun k ↦ (getNat qL k * getNat tau (n.1 + 1 - k)) % 70) n.1) % 70 =
      getNat e4c n.1) :
    ∀ n < M, ((getNat qL n : ℕ) : ZMod 70) = (qjZSeries.coeff n : ZMod 70) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hstep := congrArg (Nat.cast : ℕ → ZMod 70) (hrec ⟨n, hn⟩)
    rw [ZMod.natCast_mod, Nat.cast_add, sumMod_cast, he4c n hn] at hstep
    have hsum :
        (∑ k ∈ Finset.range n,
          (((getNat qL k * getNat tau (n + 1 - k)) % 70 : ℕ) : ZMod 70)) =
        ((∑ k ∈ Finset.range n,
          qjZSeries.coeff k * ModularForm.ramanujanTau (n + 1 - k) : ℤ) : ZMod 70) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [ZMod.natCast_mod, Nat.cast_mul, ih k hkn (by omega),
        htau (n + 1 - k) (by omega), Int.cast_mul]
    rw [hsum] at hstep
    rw [qjZSeries_coeff_rec n, Int.cast_sub]
    exact eq_sub_of_add_eq hstep

private lemma zmod70_of_mul_1728 {t : ℤ} {v : ℕ}
    (hv : (v : ZMod 120960) = ((1728 * t : ℤ) : ZMod 120960)) :
    ((v / 1728 : ℕ) : ZMod 70) = (t : ZMod 70) := by
  have hvZ : ((v : ℤ) : ZMod 120960) = ((1728 * t : ℤ) : ZMod 120960) := by
    simpa [Int.cast_natCast] using hv
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (1728 * t) (v : ℤ) 120960).mp hvZ.symm
  push_cast at hq
  have hv_div : (v : ℤ) = 1728 * (t + 70 * q) := by linarith
  have hv_nat : ((v / 1728 : ℕ) : ℤ) = t + 70 * q := by
    rw [Int.natCast_ediv, hv_div]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hcast := congrArg (Int.cast : ℤ → ZMod 70) hv_nat
  rw [Int.cast_natCast, Int.cast_add, Int.cast_mul, show ((70 : ℤ) : ZMod 70) = 0 from by decide,
    zero_mul, add_zero] at hcast
  exact hcast

private def e4ModM (n : ℕ) : ℕ := if n = 0 then 1 else (240 * sigmaNat 3 n) % 120960
private def e6ModM (n : ℕ) : ℕ := if n = 0 then 1 else (120456 * sigmaNat 5 n) % 120960

/-- The sum of the squares of the first $24$ positive-degree $q$-expansion coefficients of
$j_0 = j - 744$ is congruent to $42$ modulo $70$. -/
theorem sum_sq_jNormalizedCoeff_mod_70 :
    (∑ k ∈ Finset.Icc 1 24, ModularForm.jNormalizedCoeff k ^ 2) % 70 = 42 := by
  let φM : ℤ →+* ZMod 120960 := Int.castRingHom (ZMod 120960)
  let e4L : List ℕ :=
    [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 19440, 60720, 30240, 77760, 6720, 43680,
      17280, 0, 34800, 90720, 62640, 73920, 30240, 13440, 95040, 17280, 60480, 30480, 30240]
  let e4_2L : List ℕ :=
    [1, 480, 61920, 82560, 63840, 2880, 5760, 3840, 67680, 86880, 8640, 5760, 94080, 6720, 11520,
      11520, 75360, 8640, 79200, 9600, 20160, 55680, 17280, 11520, 28800, 14880, 20160]
  let e4_3L : List ℕ :=
    [1, 720, 58320, 20160, 104400, 90720, 60480, 40320, 58320, 26640, 90720, 25920, 20160, 10080,
      0, 0, 52560, 30240, 101520, 100800, 90720, 40320, 43200, 103680, 60480, 108720, 90720]
  let e6L : List ℕ :=
    [1, 120456, 104328, 118944, 72072, 117936, 54432, 116928, 7560, 114408, 21168, 114912, 46368,
      113904, 108864, 108864, 120456, 111888, 25704, 110880, 69552, 104832, 42336, 108864, 30240,
      105336, 9072]
  let e6_2L : List ℕ :=
    [1, 119952, 99792, 68544, 107856, 90720, 108864, 64512, 75600, 83664, 90720, 108864, 44352,
      58464, 24192, 0, 59472, 54432, 63504, 100800, 90720, 88704, 108864, 48384, 60480, 65520,
      18144]
  let tauL : List ℕ :=
    [0, 1, 46, 42, 68, 0, 42, 56, 60, 37, 0, 22, 56, 42, 56, 0, 66, 56, 22, 0, 0, 42, 32, 32, 0,
      25, 42]
  let e4c70L : List ℕ :=
    [1, 20, 10, 0, 30, 0, 0, 0, 10, 40, 0, 20, 0, 0, 0, 0, 60, 0, 20, 0, 0, 0, 10, 10, 0, 10]
  let qL : List ℕ :=
    [1, 44, 44, 50, 30, 66, 60, 26, 35, 50, 60, 20, 44, 40, 60, 14, 35, 20, 50, 30, 50, 60, 56,
      50, 50, 56]
  have he4L_eq : tabulateNat e4ModM 0 27 = e4L := by decide
  have he4_2L_eq : listMulMod 120960 e4L e4L 27 = e4_2L := by decide
  have he4_3L_eq : listMulMod 120960 e4_2L e4L 27 = e4_3L := by decide
  have he6L_eq : tabulateNat e6ModM 0 27 = e6L := by decide
  have he6_2L_eq : listMulMod 120960 e6L e6L 27 = e6_2L := by decide
  have htauL_eq :
      tabulateNat (fun i ↦
        ((getNat e4_3L i + (120960 - getNat e6_2L i % 120960)) % 120960) / 1728) 0 27 = tauL := by
    decide
  have he4c70L_eq : tabulateNat (fun i ↦ getNat e4_3L i % 70) 0 26 = e4c70L := by decide
  have hqL_rec : ∀ n : Fin 26,
      (getNat qL n.1 +
        sumMod 70 (fun k ↦ (getNat qL k * getNat tauL (n.1 + 1 - k)) % 70) n.1) % 70 =
      getNat e4c70L n.1 := by decide
  have hsum42 : sumMod 70 (fun k ↦ (getNat qL (k + 2) * getNat qL (k + 2)) % 70) 24 = 42 := by
    decide
  have he4 : ∀ j < 27, ((getNat e4L j : ℕ) : ZMod 120960) = (e4ZSeries.map φM).coeff j := by
    intro j hj
    rw [← he4L_eq, getNat_tabulateNat _ 0 27 j hj, zero_add, PowerSeries.coeff_map, ← e4CoeffZ_eq]
    cases j with
    | zero => simp [e4ModM, e4CoeffZ, φM]
    | succ j => simp [e4ModM, e4CoeffZ, φM, ZMod.natCast_mod]
  have he4_2 : ∀ j < 27,
      ((getNat e4_2L j : ℕ) : ZMod 120960) = (e4ZSeries.map φM * e4ZSeries.map φM).coeff j :=
    fun j hj ↦ by rw [← he4_2L_eq]; exact listMulMod_cast he4 he4 hj
  have he4_3 : ∀ j < 27,
      ((getNat e4_3L j : ℕ) : ZMod 120960) = (((e4ZSeries ^ 3).coeff j : ℤ) : ZMod 120960) := by
    intro j hj
    have h := listMulMod_cast he4_2 he4 hj
    rw [he4_3L_eq,
      show e4ZSeries.map φM * e4ZSeries.map φM * e4ZSeries.map φM = (e4ZSeries ^ 3).map φM by
        rw [map_pow]; ring,
      PowerSeries.coeff_map] at h
    exact h
  have he6 : ∀ j < 27, ((getNat e6L j : ℕ) : ZMod 120960) = (e6ZSeries.map φM).coeff j := by
    intro j hj
    rw [← he6L_eq, getNat_tabulateNat _ 0 27 j hj, zero_add, PowerSeries.coeff_map, ← e6CoeffZ_eq]
    cases j with
    | zero => simp [e6ModM, e6CoeffZ, φM]
    | succ j =>
      simp only [e6ModM, e6CoeffZ, Nat.succ_ne_zero, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul,
        Nat.cast_ofNat, φM, Int.coe_castRingHom, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
        Int.cast_natCast]
      rw [show (120456 : ZMod 120960) = -(504 : ZMod 120960) by decide]
  have he6_2 : ∀ j < 27,
      ((getNat e6_2L j : ℕ) : ZMod 120960) = (((e6ZSeries ^ 2).coeff j : ℤ) : ZMod 120960) := by
    intro j hj
    have h := listMulMod_cast he6 he6 hj
    rw [he6_2L_eq,
      show e6ZSeries.map φM * e6ZSeries.map φM = (e6ZSeries ^ 2).map φM by rw [map_pow, pow_two],
      PowerSeries.coeff_map] at h
    exact h
  have he4c70 : ∀ k < 26,
      ((getNat e4c70L k : ℕ) : ZMod 70) = ((e4ZSeries ^ 3).coeff k : ZMod 70) := by
    intro k hk
    rw [← he4c70L_eq, getNat_tabulateNat _ 0 26 k hk, zero_add, ZMod.natCast_mod]
    have hcast := congrArg (ZMod.castHom (by decide : 70 ∣ 120960) (ZMod 70)) (he4_3 k (by omega))
    simpa [ZMod.castHom_apply] using hcast
  have htau : ∀ k ≤ 26,
      ((getNat tauL k : ℕ) : ZMod 70) = (ModularForm.ramanujanTau k : ZMod 70) := by
    intro k hk
    have hk27 : k < 27 := by omega
    rw [← htauL_eq, getNat_tabulateNat _ 0 27 k hk27, zero_add]
    refine zmod70_of_mul_1728 ?_
    have hle : getNat e6_2L k % 120960 ≤ 120960 := (Nat.mod_lt _ (by norm_num)).le
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
      zero_sub, ← sub_eq_add_neg, he4_3 k hk27, he6_2 k hk27, ← Int.cast_sub,
      ← ramanujanTau_eq_e4_sub_e6_div k]
  have hq : ∀ n < 26, ((getNat qL n : ℕ) : ZMod 70) = (qjZSeries.coeff n : ZMod 70) :=
    qjMod70_of_rec he4c70 htau hqL_rec
  have hzmod :
      ((∑ k ∈ Finset.Icc 1 24, ModularForm.jNormalizedCoeff k ^ 2 : ℤ) : ZMod 70) =
        (42 : ZMod 70) := by
    rw [show (42 : ZMod 70) =
        ((sumMod 70 (fun k ↦ (getNat qL (k + 2) * getNat qL (k + 2)) % 70) 24 : ℕ) : ZMod 70) by
      rw [hsum42]; rfl, sumMod_cast, Int.cast_sum]
    symm
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
        by have := Finset.mem_Icc.mp hm; omega⟩) ?_
    intro k hk
    have hk24 : k < 24 := Finset.mem_range.mp hk
    rw [ZMod.natCast_mod, Nat.cast_mul, hq (k + 2) (by omega), Int.cast_pow,
      qjZSeries_coeff_succ (k + 1), ModularForm.jNormalizedCoeff_succ, sq]
  have hmod : (∑ k ∈ Finset.Icc 1 24, ModularForm.jNormalizedCoeff k ^ 2) ≡ 42 [ZMOD 70] :=
    (ZMod.intCast_eq_intCast_iff _ _ 70).mp (by simpa using hzmod)
  simpa [Int.ModEq] using hmod

end Papers.arxiv_2106_01162
