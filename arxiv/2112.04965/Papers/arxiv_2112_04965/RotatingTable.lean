module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Permutations of counters on
   a table", arXiv:2112.04965, https://arxiv.org/abs/2112.04965. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2112_04965.Game
public import Papers.arxiv_2112_04965.Impossibility
public import Papers.arxiv_2112_04965.TriangularStrategy

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Multiplicity

/-!
# Rotating-Table Characterization and Optimality

Complete constructive characterization and move-count optimality for the rotating-table
counter-permutation game from Sections 1, 4, and 5 of Samuel Korsky's "Permutations of counters
on a table" (`arXiv:2112.04965`).

## Main declarations

- `Papers.arxiv_2112_04965.binomialVec`,
  `Papers.arxiv_2112_04965.span_binomialVec_eq_top`: lower-triangular binomial-coefficient
  basis `(i ↦ (i.choose j : ZMod p))` of $\mathbb{Z}_p^{p^a}$.
- `Papers.arxiv_2112_04965.claim_4_2`,
  `Papers.arxiv_2112_04965.permAct_binomialVec_sub_mem`: cyclic-rotation upper-triangularity
  of `binomialVec` via Pascal's rule and prime-power divisibility of binomial coefficients.
- `Papers.arxiv_2112_04965.lemma_4_1_explicit`, `Papers.arxiv_2112_04965.lemma_4_1`:
  constructive winning strategy of length $p^{p^a} - 1$ for $(n, m) = (p^a, p)$.
- `Papers.arxiv_2112_04965.wins_fourCoinMoves`,
  `Papers.arxiv_2112_04965.canWinRotating_four_two`: verification of the 15-move four-coin
  brainteaser strategy by identification with the 2-adic binomial construction for $(4, 2)$.
- `Papers.arxiv_2112_04965.theorem_1_1`: full rotating-table characterization (`n = 1`, `m = 1`,
  or `(n, m) = (p^a, p^b)` for a common prime `p`).
- `Papers.arxiv_2112_04965.theorem_5_1`: move-count lower bound `m ^ n - 1` and exact
  optimality of the winning construction for all winnable `(n, m)`.

## Source correspondence

- Section 1 (`main.tex`): four-coin brainteaser (`wins_fourCoinMoves`, `canWinRotating_four_two`)
  and Theorem 1.1 (`theorem_1_1`).
- Section 4 (`main.tex`): Claim 4.2 (`claim_4_2`) and Lemma 4.1 (`lemma_4_1`,
  `lemma_4_1_explicit`).
- Section 5 (`main.tex`): Theorem 1.1 inductive prime-power completion and Theorem 5.1
  (`theorem_5_1`).
-/

@[expose] public section

namespace Papers.arxiv_2112_04965

section BinomialBasis

/-- Binomial-coefficient vector of length `p ^ a` over `ZMod p`, whose `i`-th entry is
`i.choose j (mod p)`. -/
def binomialVec (p a : ℕ) (j : Fin (p ^ a)) : Fin (p ^ a) → ZMod p :=
  fun i ↦ ((i.1.choose j.1 : ℕ) : ZMod p)

lemma binomialVec_def (p a : ℕ) (j : Fin (p ^ a)) :
    binomialVec p a j = fun i ↦ ((i.1.choose j.1 : ℕ) : ZMod p) := rfl

@[simp, grind =]
lemma binomialVec_apply (p a : ℕ) (j i : Fin (p ^ a)) :
    binomialVec p a j i = ((i.1.choose j.1 : ℕ) : ZMod p) := rfl

/-- The binomial vectors `binomialVec p a j` span `Fin (p ^ a) → ZMod p` over `ZMod p`. -/
theorem span_binomialVec_eq_top (p a : ℕ) (hp : 0 < p) :
    Submodule.span (ZMod p) (Set.range (binomialVec p a)) = ⊤ := by
  let S := Submodule.span (ZMod p) (Set.range (binomialVec p a))
  have hpa : 0 < p ^ a := Nat.pow_pos hp
  have hsingle : ∀ d : ℕ, d < p ^ a →
      Pi.single ⟨p ^ a - 1 - d, by omega⟩ (1 : ZMod p) ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      let k : Fin (p ^ a) := ⟨p ^ a - 1 - d, by omega⟩
      have hkS : binomialVec p a k ∈ S := Submodule.subset_span ⟨k, rfl⟩
      let tail : Fin (p ^ a) → ZMod p :=
        ∑ j ∈ Finset.univ.filter (fun j : Fin (p ^ a) ↦ k < j),
          (binomialVec p a k j) • Pi.single j (1 : ZMod p)
      have htail : tail ∈ S := by
        refine Submodule.sum_mem S fun j hj ↦ Submodule.smul_mem S _ ?_
        have hkj : k < j := (Finset.mem_filter.mp hj).2
        have hlt : p ^ a - 1 - j.1 < d := by
          have hjlt : j.1 < p ^ a := j.2
          have hklt : k.1 < j.1 := hkj
          dsimp [k] at hklt
          omega
        have hjEq : (⟨p ^ a - 1 - (p ^ a - 1 - j.1), by omega⟩ : Fin (p ^ a)) = j := by
          apply Fin.ext
          dsimp only
          have hjlt : j.1 < p ^ a := j.2
          omega
        rw [← hjEq]
        exact ih (p ^ a - 1 - j.1) hlt (by omega)
      have heq : Pi.single k (1 : ZMod p) = binomialVec p a k - tail := by
        ext i
        rcases lt_trichotomy i k with hik | rfl | hki
        · have hsum0 : tail i = 0 := by
            simp only [tail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hkj : k < j := (Finset.mem_filter.mp hj).2
            have hij : i ≠ j := ne_of_lt (lt_trans hik hkj)
            simp [Pi.single_eq_of_ne hij]
          rw [Pi.single_eq_of_ne hik.ne, Pi.sub_apply, hsum0, sub_zero, binomialVec_apply,
            Nat.choose_eq_zero_of_lt hik, Nat.cast_zero]
        · have hsum0 : tail k = 0 := by
            simp only [tail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hkj : k < j := (Finset.mem_filter.mp hj).2
            simp [Pi.single_eq_of_ne hkj.ne]
          rw [Pi.single_eq_same, Pi.sub_apply, hsum0, sub_zero, binomialVec_apply,
            Nat.choose_self, Nat.cast_one]
        · have hsumi : tail i = binomialVec p a k i := by
            simp only [tail, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              simp [Pi.single_eq_of_ne hji.symm]
            · intro hi_not
              exfalso
              exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩)
          rw [Pi.single_eq_of_ne hki.ne', Pi.sub_apply, hsumi, sub_self]
      rw [heq]
      exact Submodule.sub_mem S hkS htail
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ k : Fin (p ^ a), v k • Pi.single k (1 : ZMod p) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem S fun k _ ↦ Submodule.smul_mem S _ ?_
  have hkEq : (⟨p ^ a - 1 - (p ^ a - 1 - k.1), by omega⟩ : Fin (p ^ a)) = k := by
    apply Fin.ext
    dsimp only
    have hklt : k.1 < p ^ a := k.2
    omega
  rw [← hkEq]
  exact hsingle (p ^ a - 1 - k.1) (by omega)

end BinomialBasis

section CyclicTriangularity

private lemma permAct_rotateStep_inv_binomialVec_sub_mem {p a : ℕ} (hp : Nat.Prime p)
    (j : Fin (p ^ a)) :
    permAct (rotateStep (p ^ a))⁻¹ (binomialVec p a j) - binomialVec p a j ∈
      Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}) := by
  have hpa : 0 < p ^ a := Nat.pow_pos hp.pos
  by_cases hj0 : j.1 = 0
  · have hzero : permAct (rotateStep (p ^ a))⁻¹ (binomialVec p a j) - binomialVec p a j = 0 := by
      ext i
      rw [Pi.sub_apply, permAct_inv_apply, binomialVec_apply, binomialVec_apply, hj0,
        Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, sub_self, Pi.zero_apply]
    rw [hzero]
    exact Submodule.zero_mem _
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    let j' : ℕ := j.1 - 1
    have hj' : j.1 = j' + 1 := (Nat.sub_add_cancel hjpos).symm
    have hjPredLt : j' < p ^ a := lt_of_lt_of_le (by omega) j.2.le
    let jPred : Fin (p ^ a) := ⟨j', hjPredLt⟩
    have hdiff : permAct (rotateStep (p ^ a))⁻¹ (binomialVec p a j) - binomialVec p a j =
        binomialVec p a jPred := by
      ext i
      rw [Pi.sub_apply, permAct_inv_apply, rotateStep_apply hpa, binomialVec_apply,
        binomialVec_apply, binomialVec_apply]
      dsimp only
      by_cases hi : i.1 + 1 < p ^ a
      · rw [Nat.mod_eq_of_lt hi, hj', Nat.choose_succ_succ i.1 j', Nat.cast_add,
          add_sub_cancel_right]
      · have hieq : i.1 + 1 = p ^ a := by omega
        rw [hieq, Nat.mod_self]
        conv_lhs => rw [hj', Nat.choose_zero_succ, Nat.cast_zero, zero_sub]
        rw [neg_eq_iff_add_eq_zero]
        have hsum : ((i.1.choose (j' + 1) : ℕ) : ZMod p) +
            ((i.1.choose jPred.1 : ℕ) : ZMod p) = 0 := by
          change ((i.1.choose (j' + 1) : ℕ) : ZMod p) + ((i.1.choose j' : ℕ) : ZMod p) = 0
          rw [← Nat.cast_add, add_comm, ← Nat.choose_succ_succ i.1 j',
            Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hj', hieq, ZMod.natCast_eq_zero_iff]
          exact Nat.Prime.dvd_choose_pow hp hj0 j.2.ne
        exact hsum
    rw [hdiff]
    refine Submodule.subset_span ⟨jPred, ?_, rfl⟩
    change jPred.1 < j.1
    dsimp [jPred, j']
    omega

private lemma permAct_rotateStep_inv_mem_span {p a : ℕ} (hp : Nat.Prime p) (j : Fin (p ^ a)) :
    ∀ u ∈ Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}),
      permAct (rotateStep (p ^ a))⁻¹ u ∈
        Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}) := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨i, hi, rfl⟩
    have hsub : permAct (rotateStep (p ^ a))⁻¹ (binomialVec p a i) - binomialVec p a i ∈
        Submodule.span (ZMod p) ((fun l : Fin (p ^ a) ↦ binomialVec p a l) '' {l | l < j}) :=
      Submodule.span_mono
        (Set.image_mono (show {l : Fin (p ^ a) | l < i} ⊆ {l | l < j} from
          fun _ hl ↦ Set.mem_ofPred.mpr (lt_trans (Set.mem_ofPred.mp hl) hi)))
        (permAct_rotateStep_inv_binomialVec_sub_mem hp i)
    have hiMem : binomialVec p a i ∈
        Submodule.span (ZMod p) ((fun l : Fin (p ^ a) ↦ binomialVec p a l) '' {l | l < j}) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    simpa [sub_add_cancel] using Submodule.add_mem _ hsub hiMem
  | zero =>
    rw [permAct_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [permAct_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [permAct_smul]
    exact Submodule.smul_mem _ c hx

private lemma permAct_rotateStep_inv_pow_sub_mem {p a : ℕ} (hp : Nat.Prime p)
    (j : Fin (p ^ a)) (k : ℕ) :
    permAct (((rotateStep (p ^ a))⁻¹) ^ k) (binomialVec p a j) - binomialVec p a j ∈
      Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : permAct (((rotateStep (p ^ a))⁻¹) ^ (k + 1)) (binomialVec p a j) -
          binomialVec p a j =
        permAct (rotateStep (p ^ a))⁻¹
          (permAct (((rotateStep (p ^ a))⁻¹) ^ k) (binomialVec p a j) - binomialVec p a j) +
          (permAct (rotateStep (p ^ a))⁻¹ (binomialVec p a j) - binomialVec p a j) := by
      rw [pow_succ', permAct_mul, permAct_sub, sub_add_sub_cancel]
    rw [heq]
    exact Submodule.add_mem _ (permAct_rotateStep_inv_mem_span hp j _ ih)
      (permAct_rotateStep_inv_binomialVec_sub_mem hp j)

/-- For every rotation `g` of the `p ^ a`-gon table, the difference `permAct g (binomialVec p a j)
- binomialVec p a j` lies in the span of earlier binomial vectors `binomialVec p a i` (`i < j`). -/
lemma permAct_binomialVec_sub_mem {p a : ℕ} (hp : Nat.Prime p) (j : Fin (p ^ a))
    {g : Equiv.Perm (Fin (p ^ a))} (hg : g ∈ rotationSubgroup (p ^ a)) :
    permAct g (binomialVec p a j) - binomialVec p a j ∈
      Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}) := by
  have hg' : g ∈ rotationSet (p ^ a) := hg
  obtain ⟨k, rfl⟩ := (mem_rotationSet_iff_exists_pow (Nat.pow_pos hp.pos) g).mp hg'
  rw [← inv_pow]
  exact permAct_rotateStep_inv_pow_sub_mem hp j k.1

/-- For every rotation `g` of the `p ^ a`-gon table, the difference `binomialVec p a j - permAct g
(binomialVec p a j)` lies in the span of earlier binomial vectors `binomialVec p a i` (`i < j`). -/
theorem claim_4_2 {p a : ℕ} (hp : Nat.Prime p) (j : Fin (p ^ a))
    {g : Equiv.Perm (Fin (p ^ a))} (hg : g ∈ rotationSubgroup (p ^ a)) :
    binomialVec p a j - permAct g (binomialVec p a j) ∈
      Submodule.span (ZMod p) ((fun i : Fin (p ^ a) ↦ binomialVec p a i) '' {i | i < j}) := by
  rw [← neg_sub]
  exact Submodule.neg_mem _ (permAct_binomialVec_sub_mem hp j hg)

end CyclicTriangularity

section PrimeModulusAndBrainteaser

/-- Explicit constructive winning sequence of length `p ^ (p ^ a) - 1` for the rotating-table
game with `p ^ a` counters modulo a prime `p`. -/
theorem lemma_4_1_explicit {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    ∃ moves : List (Fin (p ^ a) → ZMod p),
      RotatingWins (p ^ a) p moves ∧ moves.length = p ^ (p ^ a) - 1 := by
  let x : ℕ → Fin (p ^ a) → ZMod p :=
    fun k ↦ if h : k < p ^ a then binomialVec p a ⟨k, h⟩ else 0
  refine ⟨padicBlock p x (p ^ a), ?_, padicBlock_length hp.pos x (p ^ a)⟩
  rw [rotatingWins_def]
  refine Wins.of_subset (fun _ hx ↦ hx) ?_
  exact wins_padicBlock_of_triangular hp (rotationSubgroup (p ^ a)) (binomialVec p a)
    (span_binomialVec_eq_top p a hp.pos) (fun j g hg ↦ permAct_binomialVec_sub_mem hp j hg)

/-- The rotating-table game is winnable whenever `(n, m) = (p ^ a, p)` for a prime `p`. -/
theorem lemma_4_1 {p : ℕ} (hp : Nat.Prime p) (a : ℕ) : CanWinRotating (p ^ a) p := by
  obtain ⟨moves, hmoves, _⟩ := lemma_4_1_explicit hp a
  exact (canWinRotating_def (p ^ a) p).mpr ⟨moves, (rotatingWins_def (p ^ a) p moves).mp hmoves⟩

/-- The explicit 15-move four-coin brainteaser sequence `fourCoinMoves` wins the `(4, 2)`
rotating-table game. -/
theorem wins_fourCoinMoves : RotatingWins 4 2 fourCoinMoves := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hEq : fourCoinMoves =
      padicBlock 2 (fun k ↦ if h : k < 4 then binomialVec 2 2 ⟨k, h⟩ else 0) 4 := by
    decide
  have hwin : Wins (rotationSubgroup (2 ^ 2) : Set (Equiv.Perm (Fin (2 ^ 2))))
      (padicBlock 2 (fun k ↦ if h : k < 4 then binomialVec 2 2 ⟨k, h⟩ else 0) 4) :=
    wins_padicBlock_of_triangular hp (rotationSubgroup (2 ^ 2)) (binomialVec 2 2)
      (span_binomialVec_eq_top 2 2 hp.pos) (fun j g hg ↦ permAct_binomialVec_sub_mem hp j hg)
  rw [hEq, rotatingWins_def]
  exact Wins.of_subset (fun _ hx ↦ hx) hwin

/-- The four-coin rotating-table brainteaser (`n = 4`, `m = 2`) is winnable. -/
theorem canWinRotating_four_two : CanWinRotating 4 2 :=
  (canWinRotating_def 4 2).mpr ⟨fourCoinMoves, (rotatingWins_def 4 2 fourCoinMoves).mp
    wins_fourCoinMoves⟩

end PrimeModulusAndBrainteaser

section MainTheorems

/-- Full characterization of winnable rotating-table games with `0 < n` counters modulo `0 < m`:
the player can win if and only if `n = 1`, `m = 1`, or `(n, m) = (p ^ a, p ^ b)` for some prime
`p` and exponents `a, b : ℕ`. -/
theorem theorem_1_1 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    CanWinRotating n m ↔ n = 1 ∨ m = 1 ∨ ∃ p a b : ℕ, Nat.Prime p ∧ n = p ^ a ∧ m = p ^ b := by
  constructor
  · exact corollary_3_3 hn hm
  · rintro (rfl | rfl | ⟨p, a, b, hp, rfl, rfl⟩)
    · exact canWinRotating_one_left hm
    · exact canWinRotating_one_right n
    · obtain ⟨yMoves, hyWins, hyLen⟩ := lemma_4_1_explicit hp a
      have hySub : Wins (rotationSubgroup (p ^ a) : Set (Equiv.Perm (Fin (p ^ a)))) yMoves :=
        Wins.of_subset (fun _ hx ↦ hx) ((rotatingWins_def (p ^ a) p yMoves).mp hyWins)
      obtain ⟨moves, hmoves, _⟩ :=
        exists_wins_pow_of_wins_prime hp (rotationSubgroup (p ^ a)) hySub hyLen b
      exact (canWinRotating_def (p ^ a) (p ^ b)).mpr ⟨moves, Wins.of_subset (fun _ hx ↦ hx) hmoves⟩

private lemma winsFrom_replicate_one_fin1 {m : ℕ} :
    ∀ (k : ℕ) (x : Fin 1 → ZMod m),
      (∃ t ≤ k, x + (fun _ ↦ (t : ZMod m)) = 0) →
      WinsFrom (rotationSet 1) x (List.replicate k (fun _ ↦ (1 : ZMod m)))
  | 0, x, ⟨t, ht, hxt⟩ => by
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    ext i
    simpa using congrFun hxt i
  | k + 1, x, ⟨t, ht, hxt⟩ => by
    rw [List.replicate_succ, winsFrom_cons]
    cases t with
    | zero =>
      left
      ext i
      simpa using congrFun hxt i
    | succ t' =>
      right
      intro s _
      have hs1 : s = 1 := Subsingleton.elim s 1
      subst hs1
      rw [permAct_one]
      refine winsFrom_replicate_one_fin1 k (x + fun _ ↦ (1 : ZMod m))
        ⟨t', Nat.le_of_succ_le_succ ht, ?_⟩
      ext i
      have hi := congrFun hxt i
      simp only [Pi.add_apply, Pi.zero_apply, Nat.cast_succ] at hi ⊢
      rw [add_assoc, add_comm 1, hi]

/-- Lower bound and exact move-count optimality for the rotating-table game (`0 < n`, `0 < m`):
every winning sequence has length at least `m ^ n - 1`, and every winnable pair `(n, m)` admits
a winning sequence of exact length `m ^ n - 1`. -/
theorem theorem_5_1 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (∀ moves : List (Fin n → ZMod m), RotatingWins n m moves → m ^ n - 1 ≤ moves.length) ∧
      (CanWinRotating n m →
        ∃ moves : List (Fin n → ZMod m), RotatingWins n m moves ∧ moves.length = m ^ n - 1) := by
  refine ⟨fun moves hmoves ↦ ?_, fun hw ↦ ?_⟩
  · exact theorem_5_1_lower_bound hm (one_mem_rotationSet n) moves
      ((rotatingWins_def n m moves).mp hmoves)
  · rcases (theorem_1_1 hn hm).mp hw with rfl | rfl | ⟨p, a, b, hp, rfl, rfl⟩
    · refine ⟨List.replicate (m - 1) (fun _ ↦ (1 : ZMod m)), ?_, ?_⟩
      · intro x
        have _ : NeZero m := ⟨hm.ne'⟩
        let t : ℕ := (-x 0).val
        have ht : t ≤ m - 1 := Nat.le_pred_of_lt (ZMod.val_lt (-x 0))
        refine winsFrom_replicate_one_fin1 (m - 1) x ⟨t, ht, ?_⟩
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [t]
      · simp
    · refine ⟨[], fun x ↦ ?_, by simp⟩
      rw [winsFrom_nil]
      ext i
      exact Subsingleton.elim _ _
    · obtain ⟨yMoves, hyWins, hyLen⟩ := lemma_4_1_explicit hp a
      have hySub : Wins (rotationSubgroup (p ^ a) : Set (Equiv.Perm (Fin (p ^ a)))) yMoves :=
        Wins.of_subset (fun _ hx ↦ hx) ((rotatingWins_def (p ^ a) p yMoves).mp hyWins)
      obtain ⟨moves, hmoves, hlen⟩ :=
        exists_wins_pow_of_wins_prime hp (rotationSubgroup (p ^ a)) hySub hyLen b
      exact ⟨moves, (rotatingWins_def (p ^ a) (p ^ b) moves).mpr
        (Wins.of_subset (fun _ hx ↦ hx) hmoves), hlen⟩

end MainTheorems

end Papers.arxiv_2112_04965

end
