module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.NaturalRPF

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import TauCeti.NumberTheory.PrimeCounting

/-!
# Linear-Time Dyck Prime Factorization and Permuted Minimal Natural Interpretations

Formalization of Sections 2.6–2.7 (plus Section 5.9 retained from `v1`) from Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), under standard Lean
axioms.

## Main declarations

* `rpfNatSpellWord_nthPrime`, `rpfNatSpellWord_nthPrime_succ`, `dyckPrimeFactorizeAux`,
  `dyckPrimeFactorize`, `mem_dyckPrimeFactorize`, `dyckPrimeFactorize_bases_isChain`,
  `dyckPrimeFactorize_prod_eq`, `mem_dyckPrimeFactorize_of_mem_stdMinNatRPFLang`,
  `exists_mem_dyckPrimeFactorize_of_mem_primeFactors`: closed-form RPF spelling of primes and
  chunk-scanning prime factorization algorithm on Dyck words.
* `PythonFactorState`, `pythonFactorStep`, `pythonPrimeFactorize`,
  `pythonPrimeFactorize_eq_dyckPrimeFactorize`, `rpfNatSpellWord_83006`, `dyckPrimeFactorize_83006`:
  single-pass `List.foldl` state-machine implementation (`anc/reference_implementations/`) and
  worked `83006 = 2^1 * 7^3 * 11^2` factorization example.
* `isLeast_maxPermPrimeCount`, `permNatSpellWord`, `permNatTranscribe`, `permMinNatRPFLang`,
  `permNatSpell`, `permNatEval`, `permNatEvalMin`, `permNatEquiv`, `permMinimalNatInterp`:
  `σ`-permuted minimal natural RPF spelling, evaluation, mutual inverse, and numeral system.
* `permMinNatRPFLang_eq_stdMinNatRPFLang`, `iSup_permMinNatRPFLang`, `iInf_permMinNatRPFLang`,
  `convertPermSpelling`, `convertPermEval`, `swapTwoThreePerm`: permutation invariance of
  `𝒟_{σ_min}`, union/intersection results, and inter-permutation conversion equations.

## Source correspondence

* `RPFs.tex` Section 2.6 (`alg:PrimeFactOfDyckNumber`, example `83006 = 2^1 * 7^3 * 11^2`),
  Section 2.7 (`def:GeneralNonsurjectiveNaturalTranscriptionFunction`–
  `def:SigmaPermutedMinimalNaturalEvaluationFunction`, `eqn:ConvertSpellingsBetweenPermutations`,
  `eqn:ConvertEvaluationsBetweenPermutations`), and Section 5.9 (from `v1`).

## Source notes

None for these sections.
-/

public section

namespace Papers.arxiv_2102_02777

private lemma dyckWord_toList_zero : ((0 : DyckWord) : List DyckStep) = [] := rfl
private lemma dyckWord_toList_add (p q : DyckWord) :
    ((p + q : DyckWord) : List DyckStep) = (p : List DyckStep) ++ (q : List DyckStep) := rfl
private lemma dyckWord_toList_nest (p : DyckWord) :
    (p.nest : List DyckStep) = [DyckStep.U] ++ (p : List DyckStep) ++ [DyckStep.D] := rfl
private lemma nest_injective : Function.Injective DyckWord.nest := fun _ _ hab ↦ by
  simpa only [chunkContent_nest] using congrArg chunkContent hab
private lemma nest_chunkContent_of_isNested {c : DyckWord} (hc : c.IsNested) :
    (chunkContent c).nest = c := by
  have h1 := DyckWord.nest_insidePart_add_outsidePart hc.1
  have h2 : c.outsidePart = 0 := by rw [← DyckWord.nest_denest _ hc, DyckWord.outsidePart_nest]
  simpa [chunkContent_def, h2] using h1
private lemma prod_fin_eq_len_eq_helper {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hf : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h; exact congrArg (Finset.prod Finset.univ) (funext fun i ↦ hf i.1 i.2)
private lemma prod_fin_eq_prod_range (n : ℕ) (f : ℕ → ℕ) :
    (∏ i : Fin n, f i.1) = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.prod_univ_castSucc, Finset.prod_range_succ, ih]
private lemma prime_dvd_fin_prod {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (f : ι → ℕ) (hdvd : p ∣ ∏ i, f i) : ∃ i, p ∣ f i := by
  classical
  suffices ∀ s : Finset ι, p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i from
    let ⟨i, _, hi⟩ := this Finset.univ hdvd; ⟨i, hi⟩
  intro s hs; induction s using Finset.induction with
  | empty => rw [Finset.prod_empty] at hs; exact absurd hs hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hs
    rcases hp.dvd_mul.mp hs with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · obtain ⟨i, hi, hpi⟩ := ih hs'; exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
private lemma nth_prime_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := hc ▸ Nat.nth_count hp
private lemma semilength_mem_sum_le :
    ∀ {cs : List DyckWord} {c : DyckWord}, c ∈ cs → c.semilength ≤ cs.sum.semilength
  | [], _, hc => by simp at hc
  | a :: as, c, hc => by
    rw [List.sum_cons, DyckWord.semilength_add]
    exact (List.mem_cons.mp hc).elim (fun h ↦ h ▸ Nat.le_add_right _ _) fun h ↦
      le_trans (semilength_mem_sum_le h) (Nat.le_add_left _ _)
private lemma semilength_mem_dyckChunks_le (w c : DyckWord) (hc : c ∈ dyckChunks w) :
    c.semilength ≤ w.semilength := by simpa [dyckChunks_sum w] using semilength_mem_sum_le hc

/-! ### Closed-form spelling of primes and linear-time Dyck prime factorization -/

/-- The standard RPF natural spelling of `Nat.nth Nat.Prime k` is `k` empty pairs `()` followed
by `(())`. -/
theorem rpfNatSpellWord_nthPrime (k : ℕ) :
    rpfNatSpellWord (Nat.nth Nat.Prime k) = k • (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  set exps : List ℕ := List.replicate k 0 ++ [1]
  have hne : exps ≠ [] := by simp [exps]
  have hlast : exps.getLast hne ≠ 0 := by simp [exps]
  have hprod : (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]) =
      Nat.nth Nat.Prime k := by
    have hlen : k < exps.length := by simp [exps]
    rw [Finset.prod_eq_single ⟨k, hlen⟩]
    · have hget : exps[k] = 1 := by simp [exps]
      simp [hget]
    · intro i _ hi
      have hne_idx : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
      have hlen_rep : i.1 < (List.replicate k 0).length := by
        have hi2 : i.1 < k + 1 := by simpa [exps] using i.2
        simp; omega
      have hget : exps[i.1] = 0 := by
        dsimp [exps]; rw [List.getElem_append_left hlen_rep, List.getElem_replicate]
      change (Nat.nth Nat.Prime i.1) ^ exps[i.1] = 1; rw [hget, pow_zero]
    · simp
  have hspell := rpfNatSpellWord_prod_nthPrime hne hlast
  rw [hprod] at hspell; rw [hspell]; simp [exps, List.map_replicate]

/-- Prepending `()` advances the RPF spelling of the `(k + 1)`-th prime to the `(k + 2)`-th
prime. -/
theorem rpfNatSpellWord_nthPrime_succ (k : ℕ) :
    rpfNatSpellWord (Nat.nth Nat.Prime (k + 1)) =
      (0 : DyckWord).nest + rpfNatSpellWord (Nat.nth Nat.Prime k) := by
  rw [rpfNatSpellWord_nthPrime, rpfNatSpellWord_nthPrime, succ_nsmul', add_assoc]

/-- Explicit `List DyckStep` form of the standard RPF spelling of `Nat.nth Nat.Prime k`. -/
theorem rpfNatSpellWord_nthPrime_toList (k : ℕ) :
    (rpfNatSpellWord (Nat.nth Nat.Prime k)).toList =
      (List.replicate k [DyckStep.U, DyckStep.D]).flatten ++
        [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D] := by
  induction k with
  | zero =>
    simp [Nat.nth_prime_zero_eq_two, rpfNatSpellWord_two, dyckWord_toList_nest,
      dyckWord_toList_zero]
  | succ k ih =>
    rw [rpfNatSpellWord_nthPrime_succ, List.replicate_succ, List.flatten_cons, List.append_assoc,
      ← ih]; rfl

/-- Tail-advancing chunk scanner emitting `(base, chunkContent c)` pairs for non-`()` chunks. -/
def dyckPrimeFactorizeAux (base : DyckWord) : List DyckWord → List (DyckWord × DyckWord)
  | [] => []
  | c :: cs =>
    if c = (0 : DyckWord).nest then dyckPrimeFactorizeAux ((0 : DyckWord).nest + base) cs
    else (base, chunkContent c) :: dyckPrimeFactorizeAux ((0 : DyckWord).nest + base) cs
@[simp] theorem dyckPrimeFactorizeAux_nil (base : DyckWord) :
    dyckPrimeFactorizeAux base [] = [] := by rfl
@[simp] theorem dyckPrimeFactorizeAux_cons (base c : DyckWord) (cs : List DyckWord) :
    dyckPrimeFactorizeAux base (c :: cs) =
      if c = (0 : DyckWord).nest then dyckPrimeFactorizeAux ((0 : DyckWord).nest + base) cs
      else (base, chunkContent c) :: dyckPrimeFactorizeAux ((0 : DyckWord).nest + base) cs := by
  rfl

/-- Prime factorization of a `DyckWord` into `(primeBaseWord, exponentWord)` pairs by scanning its
outermost chunks starting from base `(())`. -/
def dyckPrimeFactorize (w : DyckWord) : List (DyckWord × DyckWord) :=
  dyckPrimeFactorizeAux (0 : DyckWord).nest.nest (dyckChunks w)
theorem dyckPrimeFactorize_def (w : DyckWord) :
    dyckPrimeFactorize w = dyckPrimeFactorizeAux (0 : DyckWord).nest.nest (dyckChunks w) := by rfl
@[simp] theorem dyckPrimeFactorize_zero : dyckPrimeFactorize 0 = [] := by
  simp [dyckPrimeFactorize_def]
@[simp] theorem dyckPrimeFactorize_emptyPair : dyckPrimeFactorize (0 : DyckWord).nest = [] := by
  simp [dyckPrimeFactorize_def]

private lemma mem_dyckPrimeFactorizeAux_iff :
    ∀ {cs : List DyckWord} (k : ℕ) {p : DyckWord × DyckWord},
      p ∈ dyckPrimeFactorizeAux (rpfNatSpellWord (Nat.nth Nat.Prime k)) cs ↔
        ∃ (j : ℕ) (hj : j < cs.length), cs[j] ≠ (0 : DyckWord).nest ∧
          p = (rpfNatSpellWord (Nat.nth Nat.Prime (k + j)), chunkContent cs[j])
  | [], k, p => by simp
  | c :: cs, k, p => by
    rw [dyckPrimeFactorizeAux_cons, ← rpfNatSpellWord_nthPrime_succ]
    by_cases hc : c = (0 : DyckWord).nest
    · simp only [hc, ↓reduceIte, mem_dyckPrimeFactorizeAux_iff (k + 1)]
      refine ⟨fun ⟨j, hj, hne, hp⟩ ↦ ⟨j + 1, Nat.succ_lt_succ hj, hne, ?_⟩,
        fun ⟨j, hj, hne, hp⟩ ↦ ?_⟩
      · have hk : k + 1 + j = k + (j + 1) := by omega
        simpa [hk] using hp
      · cases j with
        | zero => exact absurd rfl hne
        | succ j =>
          have hk : k + 1 + j = k + (j + 1) := by omega
          exact ⟨j, Nat.lt_of_succ_lt_succ hj, hne, by simpa [hk] using hp⟩
    · simp only [hc, ↓reduceIte, List.mem_cons, mem_dyckPrimeFactorizeAux_iff (k + 1)]
      refine ⟨?_, fun ⟨j, hj, hne, hp⟩ ↦ ?_⟩
      · rintro (rfl | ⟨j, hj, hne, hp⟩)
        · exact ⟨0, Nat.zero_lt_succ _, hc, by simp⟩
        · have hk : k + 1 + j = k + (j + 1) := by omega
          exact ⟨j + 1, Nat.succ_lt_succ hj, hne, by simpa [hk] using hp⟩
      · cases j with
        | zero => exact Or.inl (by simpa using hp)
        | succ j =>
          have hk : k + 1 + j = k + (j + 1) := by omega
          exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hne, by simpa [hk] using hp⟩

/-- Every `(b, e)` emitted by `dyckPrimeFactorize w` has `b` in `stdMinNatRPFLang` evaluating to a
prime number and `e` evaluating to a strictly positive exponent. -/
theorem mem_dyckPrimeFactorize {w b e : DyckWord} (h : (b, e) ∈ dyckPrimeFactorize w) :
    b.toList ∈ stdMinNatRPFLang ∧ (rpfNatEval b).Prime ∧ 0 < rpfNatEval e := by
  rw [dyckPrimeFactorize_def, ← rpfNatSpellWord_two, ← Nat.nth_prime_zero_eq_two,
    mem_dyckPrimeFactorizeAux_iff] at h
  obtain ⟨j, hj, hne, hpair⟩ := h; rw [Prod.mk.injEq, zero_add] at hpair
  rcases hpair with ⟨rfl, rfl⟩
  refine ⟨rpfNatSpellWord_mem_stdMinNatRPFLang _, ?_, rpfNatEval_pos fun h0 ↦ ?_⟩
  · rw [rpfNatEval_rpfNatSpellWord]; exact Nat.prime_nth_prime j
  · have heq := nest_chunkContent_of_isNested (mem_dyckChunks_isNested (List.getElem_mem hj))
    rw [h0] at heq; exact hne heq.symm

private lemma dyckPrimeFactorizeAux_bases_pairwise :
    ∀ (cs : List DyckWord) (k : ℕ),
      ((dyckPrimeFactorizeAux (rpfNatSpellWord (Nat.nth Nat.Prime k)) cs).map
        fun p ↦ rpfNatEval p.1).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | c :: cs, k => by
    rw [dyckPrimeFactorizeAux_cons, ← rpfNatSpellWord_nthPrime_succ]
    split_ifs with hc
    · exact dyckPrimeFactorizeAux_bases_pairwise cs (k + 1)
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, dyckPrimeFactorizeAux_bases_pairwise cs (k + 1)⟩
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      obtain ⟨j, _, _, rfl⟩ := (mem_dyckPrimeFactorizeAux_iff (k + 1)).mp hp
      rw [rpfNatEval_rpfNatSpellWord, rpfNatEval_rpfNatSpellWord]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- Prime bases emitted by `dyckPrimeFactorize w` evaluate to pairwise strictly increasing
primes. -/
theorem dyckPrimeFactorize_bases_pairwise (w : DyckWord) :
    ((dyckPrimeFactorize w).map fun p ↦ rpfNatEval p.1).Pairwise (· < ·) := by
  rw [dyckPrimeFactorize_def, ← rpfNatSpellWord_two, ← Nat.nth_prime_zero_eq_two]
  exact dyckPrimeFactorizeAux_bases_pairwise (dyckChunks w) 0

/-- Adjacent prime bases emitted by `dyckPrimeFactorize w` evaluate to strictly increasing
primes. -/
theorem dyckPrimeFactorize_bases_isChain (w : DyckWord) :
    ((dyckPrimeFactorize w).map fun p ↦ rpfNatEval p.1).IsChain (· < ·) :=
  (dyckPrimeFactorize_bases_pairwise w).isChain

private lemma dyckPrimeFactorizeAux_prod_eq :
    ∀ {cs : List DyckWord}, (∀ c ∈ cs, c.IsNested) → ∀ k : ℕ,
      ((dyckPrimeFactorizeAux (rpfNatSpellWord (Nat.nth Nat.Prime k)) cs).map
        fun p ↦ (rpfNatEval p.1) ^ (rpfNatEval p.2)).prod =
        ∏ i : Fin cs.length, (Nat.nth Nat.Prime (k + i.1)) ^ rpfNatEval cs[i].insidePart
  | [], _, _ => by simp
  | c :: cs, hnest, k => by
    have hcs : ∀ d ∈ cs, d.IsNested := fun d hd ↦ hnest d (List.mem_cons_of_mem c hd)
    have hrhs : (∏ i : Fin (c :: cs).length,
        (Nat.nth Nat.Prime (k + i.1)) ^ rpfNatEval (c :: cs)[i].insidePart) =
        (Nat.nth Nat.Prime k) ^ rpfNatEval c.insidePart *
          ∏ i : Fin cs.length, (Nat.nth Nat.Prime (k + 1 + i.1)) ^ rpfNatEval cs[i].insidePart := by
      have hlen_c := prod_fin_eq_len_eq_helper List.length_cons
        (fun i : Fin (c :: cs).length ↦
          (Nat.nth Nat.Prime (k + i.1)) ^ rpfNatEval (c :: cs)[i].insidePart)
        (fun i : Fin (cs.length + 1) ↦
          (Nat.nth Nat.Prime (k + i.1)) ^ rpfNatEval (c :: cs)[i.1].insidePart) (fun _ _ ↦ rfl)
      rw [hlen_c, Fin.prod_univ_succ]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hk : k + (i.1 + 1) = k + 1 + i.1 := by omega
      simp [hk]
    rw [hrhs, dyckPrimeFactorizeAux_cons, ← rpfNatSpellWord_nthPrime_succ]
    split_ifs with hce
    · rw [dyckPrimeFactorizeAux_prod_eq hcs (k + 1), hce]; simp
    · rw [List.map_cons, List.prod_cons, rpfNatEval_rpfNatSpellWord, chunkContent_def,
        dyckPrimeFactorizeAux_prod_eq hcs (k + 1)]

/-- Product reconstruction: for nonzero `w`, multiplying `b ^ e` over `dyckPrimeFactorize w`
recovers `rpfNatEval w`. -/
theorem dyckPrimeFactorize_prod_eq {w : DyckWord} (hw : w ≠ 0) :
    ((dyckPrimeFactorize w).map fun p ↦ (rpfNatEval p.1) ^ (rpfNatEval p.2)).prod =
      rpfNatEval w := by
  rw [dyckPrimeFactorize_def, ← rpfNatSpellWord_two, ← Nat.nth_prime_zero_eq_two,
    dyckPrimeFactorizeAux_prod_eq (fun _ hc ↦ mem_dyckChunks_isNested hc) 0,
    rpfNatEval_of_ne_zero hw]; simp

/-- Minimal-input preservation: for `w` in `stdMinNatRPFLang`, every emitted exponent `e` belongs
to `stdMinNatRPFLang` and evaluates to the exact prime multiplicity of `rpfNatEval b`. -/
theorem mem_dyckPrimeFactorize_of_mem_stdMinNatRPFLang {w b e : DyckWord}
    (hw : w.toList ∈ stdMinNatRPFLang) (h : (b, e) ∈ dyckPrimeFactorize w) :
    e.toList ∈ stdMinNatRPFLang ∧
      rpfNatEval e = (rpfNatEval w).factorization (rpfNatEval b) := by
  set n := rpfNatEval w
  have hwn : rpfNatSpellWord n = w := rpfNatSpellWord_rpfNatEval hw
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn_gt
  · have hz : n = 0 := by omega
    rw [hz, rpfNatSpellWord_zero] at hwn; subst hwn; simp at h
  · rw [hn1, rpfNatSpellWord_one] at hwn; subst hwn; simp at h
  · have hchunks : dyckChunks w = (List.range (maxPrimeCount n)).map fun i ↦
        (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest := by
      rw [← hwn, rpfNatSpellWord_of_one_lt hn_gt, dyckChunks_sum_nest]
    rw [dyckPrimeFactorize_def, ← rpfNatSpellWord_two, ← Nat.nth_prime_zero_eq_two,
      mem_dyckPrimeFactorizeAux_iff] at h
    obtain ⟨j, hj, _, hpair⟩ := h; rw [Prod.mk.injEq, zero_add] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    have hj_lt : j < maxPrimeCount n := by simpa [hchunks] using hj
    have hget : (dyckChunks w)[j] =
        (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime j))).nest := by simp [hchunks]
    rw [hget, chunkContent_nest]
    exact ⟨rpfNatSpellWord_mem_stdMinNatRPFLang _, by
      rw [rpfNatEval_rpfNatSpellWord, rpfNatEval_rpfNatSpellWord]⟩

/-- Converse completeness on `stdMinNatRPFLang`: every prime factor `p` of `rpfNatEval w` is
emitted by `dyckPrimeFactorize w` with the RPF spelling of its multiplicity. -/
theorem exists_mem_dyckPrimeFactorize_of_mem_primeFactors {w : DyckWord}
    (hw : w.toList ∈ stdMinNatRPFLang) {p : ℕ} (hp : p ∈ (rpfNatEval w).primeFactors) :
    (rpfNatSpellWord p, rpfNatSpellWord ((rpfNatEval w).factorization p)) ∈
      dyckPrimeFactorize w := by
  set n := rpfNatEval w
  have hwn : rpfNatSpellWord n = w := rpfNatSpellWord_rpfNatEval hw
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hn1 : 1 < n := lt_of_lt_of_le (by omega : 1 < 2) (le_trans hpp.two_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)))
  have hchunks : dyckChunks w = (List.range (maxPrimeCount n)).map fun i ↦
      (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest := by
    rw [← hwn, rpfNatSpellWord_of_one_lt hn1, dyckChunks_sum_nest]
  let j := Nat.primeCounting' p
  have hj_lt : j < maxPrimeCount n := mem_primeFactors_lt_maxPrimeCount hp
  have hnth : Nat.nth Nat.Prime j = p := Nat.nth_count hpp
  have hfz_ne : n.factorization p ≠ 0 :=
    (hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hj_len : j < (dyckChunks w).length := by simp [hchunks, hj_lt]
  have hget : (dyckChunks w)[j] = (rpfNatSpellWord (n.factorization p)).nest := by
    simp only [hchunks, List.getElem_map, List.getElem_range, hnth]
  rw [dyckPrimeFactorize_def, ← rpfNatSpellWord_two, ← Nat.nth_prime_zero_eq_two,
    mem_dyckPrimeFactorizeAux_iff]
  refine ⟨j, hj_len, ?_, ?_⟩
  · rw [hget]; exact fun h ↦ hfz_ne ((rpfNatSpellWord_eq_zero_iff _).mp (nest_injective h))
  · rw [zero_add, hnth, hget, chunkContent_nest]

/-! ### Single-pass linear-time state machine for Dyck prime factorization -/

/-- State record for the single-pass `List.foldl` prime factorization machine over
`List DyckStep`. -/
@[ext]
structure PythonFactorState where
  /-- Current prime-base spelling (`'(())'`, `'()(())'`, ...). -/
  base : List DyckStep
  /-- Current excess of `'('` over `')'`. -/
  parenDiff : ℕ
  /-- Reversed slice of characters strictly inside the current outermost chunk. -/
  currentContentRev : List DyckStep
  /-- Flag recording whether the current outermost chunk has remained empty (`'()'`) so far. -/
  ignoreChunk : Bool
  /-- Reversed accumulator of emitted `(base, content)` pairs. -/
  acc : List (List DyckStep × List DyckStep)
  deriving DecidableEq

/-- Initial state of the single-pass prime factorization machine before reading input characters. -/
def initPythonFactorState : PythonFactorState :=
  ⟨[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D], 0, [], true, []⟩
theorem initPythonFactorState_def :
    initPythonFactorState =
      ⟨[DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D], 0, [], true, []⟩ := by rfl

/-- Single-character state transition processing one parenthesis step of the input word. -/
def pythonFactorStep (st : PythonFactorState) (s : DyckStep) : PythonFactorState :=
  match s with
  | .U =>
    let d := st.parenDiff + 1
    { st with
      parenDiff := d
      currentContentRev := if 1 < d then .U :: st.currentContentRev else st.currentContentRev
      ignoreChunk := if 1 < d then false else st.ignoreChunk }
  | .D =>
    let d := st.parenDiff - 1
    if d = 0 then
      ⟨[DyckStep.U, DyckStep.D] ++ st.base, 0, [], true,
        if st.ignoreChunk then st.acc else (st.base, st.currentContentRev.reverse) :: st.acc⟩
    else { st with parenDiff := d, currentContentRev := .D :: st.currentContentRev }
theorem pythonFactorStep_def (st : PythonFactorState) (s : DyckStep) :
    pythonFactorStep st s =
      match s with
      | .U =>
        let d := st.parenDiff + 1
        { st with
          parenDiff := d
          currentContentRev := if 1 < d then .U :: st.currentContentRev else st.currentContentRev
          ignoreChunk := if 1 < d then false else st.ignoreChunk }
      | .D =>
        let d := st.parenDiff - 1
        if d = 0 then
          ⟨[DyckStep.U, DyckStep.D] ++ st.base, 0, [], true,
            if st.ignoreChunk then st.acc else (st.base, st.currentContentRev.reverse) :: st.acc⟩
        else { st with parenDiff := d, currentContentRev := .D :: st.currentContentRev } := by rfl

/-- Single-pass linear-time prime factorization over `List DyckStep`, executing `w.length` step
transitions via `List.foldl`. -/
def pythonPrimeFactorize (w : List DyckStep) : List (List DyckStep × List DyckStep) :=
  (w.foldl pythonFactorStep initPythonFactorState).acc.reverse
theorem pythonPrimeFactorize_def (w : List DyckStep) :
    pythonPrimeFactorize w = (w.foldl pythonFactorStep initPythonFactorState).acc.reverse := by rfl
@[simp] theorem pythonPrimeFactorize_nil : pythonPrimeFactorize [] = [] := by rfl

private lemma foldl_pythonFactorStep_inner (d : DyckWord) {k : ℕ} (st : PythonFactorState)
    (hdiff : st.parenDiff = k + 1) :
    d.toList.foldl pythonFactorStep st =
      { st with
        currentContentRev := d.toList.reverse ++ st.currentContentRev
        ignoreChunk := if d = 0 then st.ignoreChunk else false } := by
  by_cases hd : d = 0
  · subst hd; simp [dyckWord_toList_zero]
  · have hdecomp : d.toList =
        [DyckStep.U] ++ d.insidePart.toList ++ [DyckStep.D] ++ d.outsidePart.toList := by
      have h := congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hd)
      simpa [dyckWord_toList_add, dyckWord_toList_nest, List.append_assoc] using h.symm
    rw [hdecomp, List.foldl_append, List.foldl_append, List.foldl_append]
    have h1 : [DyckStep.U].foldl pythonFactorStep st =
        { st with
          parenDiff := (k + 1) + 1
          currentContentRev := DyckStep.U :: st.currentContentRev
          ignoreChunk := false } := by simp [pythonFactorStep_def, hdiff]
    rw [h1, foldl_pythonFactorStep_inner d.insidePart (k := k + 1) _ rfl]
    let st3 : PythonFactorState :=
      { st with
        currentContentRev :=
          DyckStep.D :: (d.insidePart.toList.reverse ++ DyckStep.U :: st.currentContentRev)
        ignoreChunk := false }
    have h3 : [DyckStep.D].foldl pythonFactorStep
        { st with
          parenDiff := (k + 1) + 1
          currentContentRev := d.insidePart.toList.reverse ++ DyckStep.U :: st.currentContentRev
          ignoreChunk := if d.insidePart = 0 then false else false } = st3 := by
      ext <;> simp [st3, pythonFactorStep_def, hdiff]
    rw [h3, foldl_pythonFactorStep_inner d.outsidePart (k := k) st3 hdiff]
    have hrev : d.outsidePart.toList.reverse ++
        DyckStep.D :: (d.insidePart.toList.reverse ++ DyckStep.U :: st.currentContentRev) =
        d.toList.reverse ++ st.currentContentRev := by rw [hdecomp]; simp [List.append_assoc]
    ext <;> simp [st3, hd, hrev]
termination_by d.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt hd
  · exact DyckWord.semilength_outsidePart_lt hd

private lemma foldl_pythonFactorStep_chunk (d base : DyckWord)
    (acc : List (List DyckStep × List DyckStep)) :
    d.nest.toList.foldl pythonFactorStep ⟨base.toList, 0, [], true, acc⟩ =
      ⟨((0 : DyckWord).nest + base).toList, 0, [], true,
        if d = 0 then acc else (base.toList, d.toList) :: acc⟩ := by
  rw [dyckWord_toList_nest, List.foldl_append, List.foldl_append]
  have h1 : [DyckStep.U].foldl pythonFactorStep ⟨base.toList, 0, [], true, acc⟩ =
      ⟨base.toList, 1, [], true, acc⟩ := rfl
  rw [h1, foldl_pythonFactorStep_inner d (k := 0) _ rfl]
  by_cases hd : d = 0
  · subst hd; rfl
  · simp [hd, pythonFactorStep_def, dyckWord_toList_add, dyckWord_toList_nest, dyckWord_toList_zero]

private lemma foldl_pythonFactorStep_chunks :
    ∀ {cs : List DyckWord}, (∀ c ∈ cs, c.IsNested) →
      ∀ (base : DyckWord) (acc : List (List DyckStep × List DyckStep)),
        cs.sum.toList.foldl pythonFactorStep ⟨base.toList, 0, [], true, acc⟩ =
          ⟨(cs.length • (0 : DyckWord).nest + base).toList, 0, [], true,
            ((dyckPrimeFactorizeAux base cs).map
              fun p ↦ (p.1.toList, p.2.toList)).reverse ++ acc⟩
  | [], _, base, acc => by simp [dyckWord_toList_zero]
  | c :: cs, hnest, base, acc => by
    have hc : c.IsNested := hnest c List.mem_cons_self
    have hcs : ∀ d ∈ cs, d.IsNested := fun d hd ↦ hnest d (List.mem_cons_of_mem c hd)
    have hcn : (chunkContent c).nest = c := nest_chunkContent_of_isNested hc
    rw [List.sum_cons, dyckWord_toList_add, List.foldl_append, ← hcn, foldl_pythonFactorStep_chunk,
      foldl_pythonFactorStep_chunks hcs ((0 : DyckWord).nest + base)]
    have hbase : cs.length • (0 : DyckWord).nest + ((0 : DyckWord).nest + base) =
        (cs.length + 1) • (0 : DyckWord).nest + base := by rw [← add_assoc, ← succ_nsmul]
    rw [hcn, dyckPrimeFactorizeAux_cons, hbase]
    by_cases h0 : chunkContent c = 0
    · have hce : c = (0 : DyckWord).nest := by rw [← hcn, h0]
      simp [hce]
    · have hce : c ≠ (0 : DyckWord).nest := fun heq ↦ h0 (by simp [heq])
      simp [h0, hce, List.append_assoc]

/-- Exact equivalence between the single-pass `List.foldl` state machine `pythonPrimeFactorize` and
the chunk-scanning factorization algorithm `dyckPrimeFactorize` on every `DyckWord`. -/
theorem pythonPrimeFactorize_eq_dyckPrimeFactorize (w : DyckWord) :
    pythonPrimeFactorize w.toList =
      (dyckPrimeFactorize w).map fun p ↦ (p.1.toList, p.2.toList) := by
  have hinit : initPythonFactorState = ⟨((0 : DyckWord).nest.nest).toList, 0, [], true, []⟩ := rfl
  rw [pythonPrimeFactorize_def, hinit, ← dyckChunks_sum w,
    foldl_pythonFactorStep_chunks (fun _ hc ↦ mem_dyckChunks_isNested hc), dyckPrimeFactorize_def]
  simp

/-! ### Worked example: prime factorization of `83006 = 2^1 * 7^3 * 11^2` -/

/-- Standard RPF natural spelling of `7` is `()()()(())`. -/
theorem rpfNatSpellWord_seven :
    rpfNatSpellWord 7 = 3 • (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  rw [← nth_prime_eq_of_count (p := 7) (k := 3) (by decide) (by decide), rpfNatSpellWord_nthPrime]

/-- Standard RPF natural spelling of `11` is `()()()()(())`. -/
theorem rpfNatSpellWord_eleven :
    rpfNatSpellWord 11 = 4 • (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  rw [← nth_prime_eq_of_count (p := 11) (k := 4) (by decide) (by decide), rpfNatSpellWord_nthPrime]

/-- Standard RPF natural spelling of `83006 = 2^1 * 7^3 * 11^2` is `(())()()(()(()))((()))`. -/
theorem rpfNatSpellWord_83006 :
    rpfNatSpellWord 83006 =
      (rpfNatSpellWord 1).nest + (0 : DyckWord).nest + (0 : DyckWord).nest +
        (rpfNatSpellWord 3).nest + (rpfNatSpellWord 2).nest := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq_of_count (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq_of_count (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq_of_count (by decide) (by decide)
  have h := rpfNatSpellWord_prod_nthPrime (exps := [1, 0, 0, 3, 2]) (by simp) (by simp)
  have hval : (∏ i : Fin ([1, 0, 0, 3, 2] : List ℕ).length,
      (Nat.nth Nat.Prime i.1) ^ ([1, 0, 0, 3, 2] : List ℕ)[i]) = 83006 := by
    simp [Fin.prod_univ_five, Nat.nth_prime_zero_eq_two, hp1, hp2, hp3, hp4]
  rw [hval] at h; simpa [add_assoc] using h

/-- Applying `dyckPrimeFactorize` to `rpfNatSpellWord 83006` emits the prime-power pairs for
`2^1`, `7^3`, and `11^2`. -/
theorem dyckPrimeFactorize_83006 :
    dyckPrimeFactorize (rpfNatSpellWord 83006) =
      [(rpfNatSpellWord 2, rpfNatSpellWord 1), (rpfNatSpellWord 7, rpfNatSpellWord 3),
       (rpfNatSpellWord 11, rpfNatSpellWord 2)] := by
  have hchunks : dyckChunks (rpfNatSpellWord 83006) =
      [(rpfNatSpellWord 1).nest, (0 : DyckWord).nest, (0 : DyckWord).nest,
       (rpfNatSpellWord 3).nest, (rpfNatSpellWord 2).nest] := by
    have hsum : rpfNatSpellWord 83006 =
        ([(1 : ℕ), 0, 0, 3, 2].map fun e ↦ (rpfNatSpellWord e).nest).sum := by
      simpa [add_assoc] using rpfNatSpellWord_83006
    rw [hsum, dyckChunks_sum_nest]; simp
  have hne {n : ℕ} (hn : n ≠ 0) : (rpfNatSpellWord n).nest ≠ (0 : DyckWord).nest :=
    fun h ↦ hn ((rpfNatSpellWord_eq_zero_iff n).mp (nest_injective h))
  rw [dyckPrimeFactorize_def, hchunks]
  simp only [dyckPrimeFactorizeAux_cons, dyckPrimeFactorizeAux_nil, hne (by decide : 1 ≠ 0),
    hne (by decide : 3 ≠ 0), hne (by decide : 2 ≠ 0), ↓reduceIte, chunkContent_nest]
  rw [rpfNatSpellWord_two, rpfNatSpellWord_seven, rpfNatSpellWord_eleven]
  simp [succ_nsmul', add_assoc]

/-! ### Permuted minimal natural RPF interpretations -/

/-- For `n > 1`, `maxPermPrimeCount σ n` is the least prefix length `m` admitting `a : Fin m → ℕ`
with `∏ i : Fin m, (permPrime σ i.1) ^ a i = n`. -/
theorem isLeast_maxPermPrimeCount (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {n : ℕ} (hn : 1 < n) :
    IsLeast { m : ℕ | ∃ a : Fin m → ℕ, (∏ i : Fin m, (permPrime σ i.1) ^ a i) = n }
      (maxPermPrimeCount σ n) := by
  refine ⟨⟨fun i ↦ n.factorization (permPrime σ i.1), ?_⟩, fun m ⟨a, ha⟩ ↦ ?_⟩
  · rw [prod_fin_eq_prod_range (maxPermPrimeCount σ n)
      (fun i ↦ (permPrime σ i) ^ (n.factorization (permPrime σ i)))]
    exact prod_permPrime_pow_factorization σ (by omega)
  · have hm_pos : 0 < maxPermPrimeCount σ n := maxPermPrimeCount_pos_of_one_lt σ hn
    set k := maxPermPrimeCount σ n - 1
    have hdvd : permPrime σ k ∣ n := dvd_trans
      (dvd_pow_self _ (last_permPrime_factorization_ne_zero σ hn)) (Nat.ordProj_dvd n _)
    rw [← ha] at hdvd
    obtain ⟨i, hi⟩ := prime_dvd_fin_prod (permPrime_prime σ k) _ hdvd
    have hp_eq : permPrime σ k = permPrime σ i.1 :=
      ((permPrime_prime σ i.1).eq_one_or_self_of_dvd _
        ((permPrime_prime σ k).dvd_of_dvd_pow hi)).resolve_left (permPrime_prime σ k).ne_one
    have hi_lt : k < m := permPrime_injective σ hp_eq ▸ i.2
    omega

/-- Uniqueness of exponents in a `σ`-permuted prime-power product representation of `n`. -/
theorem eq_factorization_of_prod_permPrime_pow (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {m n : ℕ} {a : Fin m → ℕ} (ha : (∏ i : Fin m, (permPrime σ i.1) ^ a i) = n) (i : Fin m) :
    a i = n.factorization (permPrime σ i.1) := by
  subst ha
  have hnz : ∀ j ∈ (Finset.univ : Finset (Fin m)), (permPrime σ j.1) ^ a j ≠ 0 :=
    fun j _ ↦ pow_ne_zero _ (permPrime_prime σ j.1).ne_zero
  rw [Nat.factorization_prod_apply hnz, Finset.sum_eq_single i]
  · simp [(permPrime_prime σ i.1).factorization_self]
  · intro j _ hji
    have hne : permPrime σ j.1 ≠ permPrime σ i.1 :=
      fun heq ↦ hji (Fin.ext (permPrime_injective σ heq))
    have hfz : (permPrime σ j.1).factorization (permPrime σ i.1) = 0 := by
      rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq (permPrime_prime σ i.1)
        (permPrime_prime σ j.1)).mp hdvd).symm
    simp [hfz]
  · simp

/-- The `σ`-permuted RPF natural spelling of `n : ℕ` as a `DyckWord`. -/
noncomputable def permNatSpellWord (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) : DyckWord :=
  if _ : n = 0 then 0
  else if _ : n = 1 then (0 : DyckWord).nest
  else ((List.range (maxPermPrimeCount σ n)).map fun i ↦
    (permNatSpellWord σ (n.factorization (permPrime σ i))).nest).sum
termination_by n
decreasing_by exact factorization_lt_self (by omega)
@[simp] theorem permNatSpellWord_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatSpellWord σ 0 = 0 := by rw [permNatSpellWord]; simp
@[simp] theorem permNatSpellWord_one (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatSpellWord σ 1 = (0 : DyckWord).nest := by rw [permNatSpellWord]; simp

/-- Recursive unfolding of `permNatSpellWord σ n` for `n > 1`. -/
theorem permNatSpellWord_of_one_lt (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {n : ℕ} (hn : 1 < n) :
    permNatSpellWord σ n = ((List.range (maxPermPrimeCount σ n)).map fun i ↦
      (permNatSpellWord σ (n.factorization (permPrime σ i))).nest).sum := by
  conv_lhs => rw [permNatSpellWord]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Indexed `bigOPlus` concatenation formula for `(permNatSpellWord σ n).toList` when `n > 1`. -/
theorem permNatSpellWord_toList_of_one_lt (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {n : ℕ} (hn : 1 < n) :
    (permNatSpellWord σ n).toList =
      bigOPlus 1 (maxPermPrimeCount σ n) fun k ↦
        [DyckStep.U] ++ (permNatSpellWord σ (n.factorization (permPrime σ (k - 1)))).toList ++
          [DyckStep.D] := by
  rw [permNatSpellWord_of_one_lt σ hn, dyckWord_toList_sum, List.map_map, bigOPlus_def]
  have hm : 1 ≤ maxPermPrimeCount σ n := maxPermPrimeCount_pos_of_one_lt σ hn
  simp only [hm, ↓reduceIte, Nat.add_sub_cancel_left]; rfl

@[simp] theorem permNatSpellWord_eq_zero_iff (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatSpellWord σ n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ permNatSpellWord_zero σ⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · omega
  · simp at h
  · rw [permNatSpellWord_of_one_lt σ hn1] at h
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (maxPermPrimeCount_pos_of_one_lt σ hn1).ne'
    rw [hm', List.range_succ_eq_map, List.map_cons, List.sum_cons, add_eq_zero] at h
    exact absurd h.1 DyckWord.nest_ne_zero

@[simp] theorem permNatSpellWord_std (n : ℕ) :
    permNatSpellWord stdPrimePerm n = rpfNatSpellWord n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · obtain rfl : n = 0 := by omega
      simp
    · simp
    · rw [permNatSpellWord_of_one_lt stdPrimePerm hn1, rpfNatSpellWord_of_one_lt hn1,
        maxPermPrimeCount_std]
      congr 1; exact List.map_congr_left fun i _ ↦ by
        rw [permPrime_std, ih _ (factorization_lt_self hn1)]

/-- The `σ`-permuted nonsurjective RPF natural transcription function
`γ'_{ℕ_σ} : ℕ → List DyckStep`. -/
noncomputable def permNatTranscribe (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    List DyckStep := (permNatSpellWord σ n).toList
theorem permNatTranscribe_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatTranscribe σ n = (permNatSpellWord σ n).toList := by rfl
@[simp] theorem permNatTranscribe_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatTranscribe σ 0 = [] := by simp [permNatTranscribe_def, dyckWord_toList_zero]
@[simp] theorem permNatTranscribe_one (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatTranscribe σ 1 = [DyckStep.U, DyckStep.D] := by
  simp [permNatTranscribe_def, dyckWord_toList_nest, dyckWord_toList_zero]
@[simp] theorem permNatTranscribe_std (n : ℕ) :
    permNatTranscribe stdPrimePerm n = rpfNatTranscribe n := by
  simp [permNatTranscribe_def, rpfNatTranscribe_def]

/-- `permNatTranscribe σ` is not surjective onto `List DyckStep`. -/
theorem permNatTranscribe_not_surjective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    ¬ Function.Surjective (permNatTranscribe σ) := by
  intro hsurj; obtain ⟨n, hn⟩ := hsurj [DyckStep.D]
  have hmem : [DyckStep.D] ∈ dyckLanguage := hn ▸ toList_mem_dyckLanguage (permNatSpellWord σ n)
  have htot := ((mem_dyckLanguage_iff [DyckStep.D]).mp hmem).2; simp at htot

/-- The `σ`-permuted minimal RPF language `𝒟_{σ_min}`, defined as the image of
`permNatTranscribe σ`. -/
def permMinNatRPFLang (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) : Language DyckStep :=
  { w : List DyckStep | ∃ n : ℕ, (permNatSpellWord σ n).toList = w }
theorem permMinNatRPFLang_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permMinNatRPFLang σ = { w : List DyckStep | ∃ n : ℕ, (permNatSpellWord σ n).toList = w } := by
  rfl
@[simp] theorem mem_permMinNatRPFLang_iff (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : List DyckStep) :
    w ∈ permMinNatRPFLang σ ↔ ∃ n : ℕ, (permNatSpellWord σ n).toList = w := by rfl

/-- Every word `permNatSpellWord σ n` belongs to `permMinNatRPFLang σ`. -/
theorem permNatSpellWord_mem_permMinNatRPFLang (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    (permNatSpellWord σ n).toList ∈ permMinNatRPFLang σ := ⟨n, rfl⟩

/-- Every word in `permMinNatRPFLang σ` belongs to `dyckLanguage`. -/
theorem permMinNatRPFLang_le_dyckLanguage (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permMinNatRPFLang σ ≤ dyckLanguage := by rintro w ⟨n, rfl⟩; exact toList_mem_dyckLanguage _

/-- The `σ`-permuted RPF natural spelling function `γ_{ℕ_σ} : ℕ → 𝒟_{σ_min}`. -/
noncomputable def permNatSpell (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    { w : List DyckStep // w ∈ permMinNatRPFLang σ } :=
  ⟨(permNatSpellWord σ n).toList, permNatSpellWord_mem_permMinNatRPFLang σ n⟩
theorem permNatSpell_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatSpell σ n =
      ⟨(permNatSpellWord σ n).toList, permNatSpellWord_mem_permMinNatRPFLang σ n⟩ := by rfl
@[simp] theorem permNatSpell_coe (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    (permNatSpell σ n : List DyckStep) = (permNatSpellWord σ n).toList := by rfl

/-- `permNatSpell σ` is surjective onto `permMinNatRPFLang σ`. -/
theorem permNatSpell_surjective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Surjective (permNatSpell σ) := fun ⟨_, ⟨n, rfl⟩⟩ ↦ ⟨n, rfl⟩

/-- The `σ`-permuted RPF natural evaluation function `α_{ℕ_σ} : DyckWord → ℕ`. -/
noncomputable def permNatEval (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (w : DyckWord) : ℕ :=
  if _ : w = 0 then 0
  else ∏ i : Fin (dyckChunks w).length,
    (permPrime σ i.1) ^ permNatEval σ ((dyckChunks w)[i].insidePart)
termination_by w.semilength
decreasing_by
  have hmem : (dyckChunks w)[i] ∈ dyckChunks w := List.getElem_mem _
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
    (semilength_mem_dyckChunks_le w _ hmem)
@[simp] theorem permNatEval_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatEval σ 0 = 0 := by rw [permNatEval]; simp

/-- Recursive product formula for `permNatEval σ w` on nonzero `DyckWord`s. -/
theorem permNatEval_of_ne_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {w : DyckWord} (hw : w ≠ 0) :
    permNatEval σ w = ∏ i : Fin (dyckChunks w).length,
      (permPrime σ i.1) ^ permNatEval σ ((dyckChunks w)[i].insidePart) := by
  conv_lhs => rw [permNatEval]
  simp [hw]

@[simp] theorem permNatEval_nest (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (d : DyckWord) :
    permNatEval σ d.nest = (permPrime σ 0) ^ permNatEval σ d := by
  rw [permNatEval_of_ne_zero σ DyckWord.nest_ne_zero]
  have hlen : (dyckChunks d.nest).length = 1 := by simp
  have h := prod_fin_eq_len_eq_helper hlen
    (fun i ↦ (permPrime σ i.1) ^ permNatEval σ ((dyckChunks d.nest)[i].insidePart))
    (fun _ : Fin 1 ↦ (permPrime σ 0) ^ permNatEval σ d)
    (fun i hi ↦ by have hi0 : i = 0 := (by omega); subst hi0; simp)
  rw [h, Fin.prod_univ_one]

/-- An empty pair `()` evaluates to `1` under every `σ`-permuted natural evaluation. -/
theorem permNatEval_emptyPair (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permNatEval σ (0 : DyckWord).nest = 1 := by simp

/-- Evaluation of a nonempty sum of nested chunks under `permNatEval σ`. -/
theorem permNatEval_sum_nest (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {α : Type*}
    (xs : List α) (f : α → DyckWord) (hne : xs ≠ []) :
    permNatEval σ (xs.map fun a ↦ (f a).nest).sum =
      ∏ i : Fin xs.length, (permPrime σ i.1) ^ permNatEval σ (f xs[i]) := by
  have hsum_ne : (xs.map fun a ↦ (f a).nest).sum ≠ 0 := by
    cases xs with | nil => exact absurd rfl hne | cons _ _ => simp [DyckWord.nest_ne_zero]
  rw [permNatEval_of_ne_zero σ hsum_ne]
  have hchunks := dyckChunks_sum_nest xs f
  refine prod_fin_eq_len_eq_helper (by simp [hchunks]) _ _ fun i _ ↦ ?_
  congr 2; simp [hchunks]

@[simp] theorem permNatEval_std (w : DyckWord) : permNatEval stdPrimePerm w = rpfNatEval w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [permNatEval_of_ne_zero stdPrimePerm hw, rpfNatEval_of_ne_zero hw]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [permPrime_std, permNatEval_std]
termination_by w.semilength
decreasing_by
  have hmem : (dyckChunks w)[i] ∈ dyckChunks w := List.getElem_mem _
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
    (semilength_mem_dyckChunks_le w _ hmem)

/-- The `σ`-permuted minimal RPF natural evaluation function `α_{ℕ_{σ_min}}` restricted to
`𝒟_{σ_min}`. -/
noncomputable def permNatEvalMin (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) : ℕ :=
  permNatEval σ ⟨w.1,
    ((mem_dyckLanguage_iff w.1).mp (permMinNatRPFLang_le_dyckLanguage σ w.2)).2,
    ((mem_dyckLanguage_iff w.1).mp (permMinNatRPFLang_le_dyckLanguage σ w.2)).1⟩
theorem permNatEvalMin_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    permNatEvalMin σ w = permNatEval σ ⟨w.1,
      ((mem_dyckLanguage_iff w.1).mp (permMinNatRPFLang_le_dyckLanguage σ w.2)).2,
      ((mem_dyckLanguage_iff w.1).mp (permMinNatRPFLang_le_dyckLanguage σ w.2)).1⟩ := by rfl
@[simp] theorem permNatEvalMin_apply (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (d : DyckWord)
    (hd : d.toList ∈ permMinNatRPFLang σ) :
    permNatEvalMin σ ⟨d.toList, hd⟩ = permNatEval σ d := by rfl

/-- Evaluating `permNatSpellWord σ n` under `permNatEval σ` recovers `n` for every `n : ℕ`. -/
theorem permNatEval_permNatSpellWord (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatEval σ (permNatSpellWord σ n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · obtain rfl : n = 0 := by omega
      simp
    · simp
    · rw [permNatSpellWord_of_one_lt σ hn1]
      have hne : List.range (maxPermPrimeCount σ n) ≠ [] := by
        simp [(maxPermPrimeCount_pos_of_one_lt σ hn1).ne']
      rw [permNatEval_sum_nest σ (List.range (maxPermPrimeCount σ n))
        (fun i ↦ permNatSpellWord σ (n.factorization (permPrime σ i))) hne]
      have hterm : ∀ i : Fin (List.range (maxPermPrimeCount σ n)).length,
          (permPrime σ i.1) ^ permNatEval σ (permNatSpellWord σ
            (n.factorization (permPrime σ (List.range (maxPermPrimeCount σ n))[i]))) =
          (permPrime σ i.1) ^ (n.factorization (permPrime σ i.1)) := fun i ↦ by
        have hget : (List.range (maxPermPrimeCount σ n))[i] = i.1 := List.getElem_range _
        rw [hget, ih _ (factorization_lt_self hn1)]
      simp_rw [hterm]
      have hfin := prod_fin_eq_len_eq_helper List.length_range
        (fun i : Fin (List.range (maxPermPrimeCount σ n)).length ↦
          (permPrime σ i.1) ^ (n.factorization (permPrime σ i.1)))
        (fun i : Fin (maxPermPrimeCount σ n) ↦
          (permPrime σ i.1) ^ (n.factorization (permPrime σ i.1))) (fun _ _ ↦ rfl)
      have hpr := prod_fin_eq_prod_range (maxPermPrimeCount σ n)
        (fun i ↦ (permPrime σ i) ^ (n.factorization (permPrime σ i)))
      rw [hfin, hpr]; exact prod_permPrime_pow_factorization σ (by omega)

/-- `permNatSpellWord σ` is injective on `ℕ`. -/
theorem permNatSpellWord_injective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Injective (permNatSpellWord σ) := fun _ _ hab ↦ by
  have h := congrArg (permNatEval σ) hab
  rwa [permNatEval_permNatSpellWord, permNatEval_permNatSpellWord] at h

/-- `permNatSpell σ` is injective on `ℕ`. -/
theorem permNatSpell_injective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Injective (permNatSpell σ) :=
  fun _ _ hab ↦ permNatSpellWord_injective σ (DyckWord.ext (congrArg Subtype.val hab))

/-- `permNatSpell σ` is a bijection between `ℕ` and `permMinNatRPFLang σ`. -/
theorem permNatSpell_bijective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Bijective (permNatSpell σ) :=
  ⟨permNatSpell_injective σ, permNatSpell_surjective σ⟩

@[simp] theorem permNatEvalMin_permNatSpell (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatEvalMin σ (permNatSpell σ n) = n := by
  rw [permNatSpell_def, permNatEvalMin_apply, permNatEval_permNatSpellWord]

/-- For every `w` in `permMinNatRPFLang σ`, spelling `permNatEval σ w` recovers `w`. -/
theorem permNatSpellWord_permNatEval (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {w : DyckWord}
    (hw : w.toList ∈ permMinNatRPFLang σ) :
    permNatSpellWord σ (permNatEval σ w) = w := by
  obtain ⟨n, hn⟩ := hw
  rw [← (DyckWord.ext hn : permNatSpellWord σ n = w), permNatEval_permNatSpellWord]

@[simp] theorem permNatSpell_permNatEvalMin (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    permNatSpell σ (permNatEvalMin σ w) = w := by
  rcases w with ⟨l, ⟨n, rfl⟩⟩
  change permNatSpell σ (permNatEvalMin σ (permNatSpell σ n)) = permNatSpell σ n
  rw [permNatEvalMin_permNatSpell]

/-- `permNatEvalMin σ` is a bijection from `permMinNatRPFLang σ` onto `ℕ`. -/
theorem permNatEvalMin_bijective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Bijective (permNatEvalMin σ) :=
  ⟨fun _ _ hab ↦ by simpa using congrArg (permNatSpell σ) hab,
    fun n ↦ ⟨permNatSpell σ n, permNatEvalMin_permNatSpell σ n⟩⟩

/-- Mutual-inverse equivalence `ℕ ≃ 𝒟_{σ_min}` pairing `permNatSpell σ` and `permNatEvalMin σ`. -/
noncomputable def permNatEquiv (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    ℕ ≃ { w : List DyckStep // w ∈ permMinNatRPFLang σ } where
  toFun := permNatSpell σ
  invFun := permNatEvalMin σ
  left_inv := permNatEvalMin_permNatSpell σ
  right_inv := permNatSpell_permNatEvalMin σ
@[simp] theorem permNatEquiv_apply (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    permNatEquiv σ n = permNatSpell σ n := by rfl
@[simp] theorem permNatEquiv_symm_apply (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    (permNatEquiv σ).symm w = permNatEvalMin σ w := by rfl

/-- The `σ`-permuted minimal RPF natural interpretation `RPF_{ℕ_{σ_min}}`. -/
noncomputable def permMinimalNatInterp (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Interpretation DyckStep ℕ where
  lang := permMinNatRPFLang σ
  eval := permNatEvalMin σ
  surjective := (permNatEvalMin_bijective σ).2
@[simp] theorem permMinimalNatInterp_lang (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    (permMinimalNatInterp σ).lang = permMinNatRPFLang σ := by rfl
@[simp] theorem permMinimalNatInterp_eval_apply (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ (permMinimalNatInterp σ).lang }) :
    (permMinimalNatInterp σ).eval w =
      permNatEvalMin σ ⟨w.1, permMinimalNatInterp_lang σ ▸ w.2⟩ := by rfl

/-- `permMinimalNatInterp σ` is a minimal interpretation (bijective evaluation). -/
theorem permMinimalNatInterp_isMinimal (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    (permMinimalNatInterp σ).IsMinimal :=
  (Interpretation.isMinimal_iff _).mpr (permNatEvalMin_bijective σ)

/-- `permMinimalNatInterp σ` is a numeral system. -/
theorem permMinimalNatInterp_isNumeralSystem (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    (permMinimalNatInterp σ).IsNumeralSystem :=
  (permMinimalNatInterp σ).isNumeralSystem_of_charZero

/-! ### Permutation invariance of `𝒟_{σ_min}` and union/intersection theorems -/

private lemma factorization_prod_permPrime_eq (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {exps : List ℕ} {j : ℕ} :
    (∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i]).factorization (permPrime σ j) =
      if h : j < exps.length then exps[j] else 0 := by
  by_cases hj : j < exps.length
  · simp only [hj, ↓reduceDIte]
    exact (eq_factorization_of_prod_permPrime_pow σ (a := fun i ↦ exps[i]) rfl ⟨j, hj⟩).symm
  · simp only [hj, ↓reduceDIte]
    have hnz : ∀ i ∈ (Finset.univ : Finset (Fin exps.length)),
        (permPrime σ i.1) ^ exps[i] ≠ 0 :=
      fun i _ ↦ pow_ne_zero _ (permPrime_prime σ i.1).ne_zero
    rw [Nat.factorization_prod_apply hnz]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : permPrime σ i.1 ≠ permPrime σ j :=
      fun heq ↦ hj (permPrime_injective σ heq ▸ i.2)
    have hfz : (permPrime σ i.1).factorization (permPrime σ j) = 0 := by
      rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq (permPrime_prime σ j)
        (permPrime_prime σ i.1)).mp hdvd).symm
    simp [hfz]

private lemma one_lt_prod_permPrime (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {exps : List ℕ} (hne : exps ≠ []) (hlast : exps.getLast hne ≠ 0) :
    1 < ∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i] := by
  have hpos : 0 < ∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i] :=
    Finset.prod_pos fun i _ ↦ pow_pos (permPrime_prime σ i.1).pos _
  let idx : Fin exps.length := ⟨exps.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos⟩
  have hexp : exps[idx.1] ≠ 0 := by simpa [idx, List.getLast_eq_getElem] using hlast
  have hdvd := Finset.dvd_prod_of_mem (fun i : Fin exps.length ↦ (permPrime σ i.1) ^ exps[i])
    (Finset.mem_univ idx)
  have hge2 : 2 ≤ (permPrime σ idx.1) ^ exps[idx.1] :=
    le_trans (two_le_permPrime σ idx.1) (Nat.le_self_pow hexp _)
  exact lt_of_lt_of_le (by omega : 1 < 2) (le_trans hge2 (Nat.le_of_dvd hpos hdvd))

private lemma maxPermPrimeCount_prod_permPrime (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {exps : List ℕ} (hne : exps ≠ []) (hlast : exps.getLast hne ≠ 0) :
    maxPermPrimeCount σ (∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i]) = exps.length := by
  set n := ∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i]
  have hm_le : maxPermPrimeCount σ n ≤ exps.length :=
    (isLeast_maxPermPrimeCount σ (one_lt_prod_permPrime σ hne hlast)).2 ⟨fun i ↦ exps[i], rfl⟩
  refine le_antisymm hm_le (by_contra fun hlt ↦ ?_)
  have hlen_pos : 0 < exps.length := List.length_pos_iff.mpr hne
  have hfz := permPrime_factorization_eq_zero_of_le σ (n := n) (i := exps.length - 1) (by omega)
  rw [factorization_prod_permPrime_eq] at hfz
  simp only [Nat.sub_lt hlen_pos one_pos, ↓reduceDIte] at hfz
  exact hlast (by simpa [List.getLast_eq_getElem] using hfz)

/-- Spelling of a `σ`-permuted prime-power product `∏ s_i^{exps[i]}` with nonzero final exponent as
the sum of nested spellings of `exps`. -/
theorem permNatSpellWord_prod_permPrime (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {exps : List ℕ} (hne : exps ≠ []) (hlast : exps.getLast hne ≠ 0) :
    permNatSpellWord σ (∏ i : Fin exps.length, (permPrime σ i.1) ^ exps[i]) =
      (exps.map fun e ↦ (permNatSpellWord σ e).nest).sum := by
  rw [permNatSpellWord_of_one_lt σ (one_lt_prod_permPrime σ hne hlast),
    maxPermPrimeCount_prod_permPrime σ hne hlast]
  congr 1; refine List.ext_getElem (by simp) fun i _ hi2 ↦ ?_
  have hi : i < exps.length := by simpa using hi2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, factorization_prod_permPrime_eq]
  simp only [hi, ↓reduceDIte]

private lemma exists_permNatSpellWord_eq (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    ∀ n : ℕ, ∃ m : ℕ, permNatSpellWord τ m = permNatSpellWord σ n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · obtain rfl : n = 0 := by omega
      exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · classical
      set k := maxPermPrimeCount σ n
      have hk : 0 < k := maxPermPrimeCount_pos_of_one_lt σ hn1
      let f : ℕ → ℕ := fun i ↦
        if h : n.factorization (permPrime σ i) < n then
          Classical.choose (ih (n.factorization (permPrime σ i)) h) else 0
      have hf : ∀ i : ℕ, permNatSpellWord τ (f i) =
          permNatSpellWord σ (n.factorization (permPrime σ i)) := fun i ↦ by
        have hlt : n.factorization (permPrime σ i) < n := factorization_lt_self hn1
        simp only [f, hlt, ↓reduceDIte]; exact Classical.choose_spec (ih _ hlt)
      set exps := (List.range k).map f
      have hne : exps ≠ [] := by simp [exps, hk.ne']
      have hlast : exps.getLast hne ≠ 0 := by
        have hget : exps.getLast hne = f (k - 1) := by rw [List.getLast_eq_getElem]; simp [exps]
        rw [hget, ne_eq, ← permNatSpellWord_eq_zero_iff τ, hf, permNatSpellWord_eq_zero_iff σ]
        exact last_permPrime_factorization_ne_zero σ hn1
      refine ⟨∏ i : Fin exps.length, (permPrime τ i.1) ^ exps[i], ?_⟩
      rw [permNatSpellWord_prod_permPrime τ hne hlast, permNatSpellWord_of_one_lt σ hn1]
      congr 1; simp only [exps, k, List.map_map]
      exact List.map_congr_left fun i _ ↦ by rw [Function.comp_apply, hf]

/-- Underlying language invariance: for every prime permutation `σ`, `permMinNatRPFLang σ` equals
`stdMinNatRPFLang`. -/
theorem permMinNatRPFLang_eq_stdMinNatRPFLang (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    permMinNatRPFLang σ = stdMinNatRPFLang := by
  ext w; simp only [mem_permMinNatRPFLang_iff, mem_stdMinNatRPFLang_iff]
  refine ⟨fun ⟨n, hw⟩ ↦ ?_, fun ⟨m, hw⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_permNatSpellWord_eq σ stdPrimePerm n
    exact ⟨m, by rw [← permNatSpellWord_std, hm, hw]⟩
  · obtain ⟨n, hn⟩ := exists_permNatSpellWord_eq stdPrimePerm σ m
    exact ⟨n, by rw [hn, permNatSpellWord_std, hw]⟩

/-- The union of `permMinNatRPFLang σ` over all prime permutations `σ` equals `stdMinNatRPFLang`. -/
theorem iSup_permMinNatRPFLang :
    (⨆ σ : Equiv.Perm {p : ℕ // Nat.Prime p}, permMinNatRPFLang σ) = stdMinNatRPFLang := by
  simp [permMinNatRPFLang_eq_stdMinNatRPFLang]

/-- Negative answer to the union question: the union of all `σ`-permuted minimal natural RPF
languages is strictly smaller than `dyckLanguage` (witnessed by `(())()`). -/
theorem iSup_permMinNatRPFLang_ne_dyckLanguage :
    (⨆ σ : Equiv.Perm {p : ℕ // Nat.Prime p}, permMinNatRPFLang σ) ≠ dyckLanguage := by
  rw [iSup_permMinNatRPFLang]; intro heq
  set w : DyckWord := (0 : DyckWord).nest.nest + (0 : DyckWord).nest
  have hspell := rpfNatSpellWord_rpfNatEval (heq ▸ toList_mem_dyckLanguage w)
  have heval : rpfNatEval w = 2 := by rw [rpfNatEval_append_emptyPair DyckWord.nest_ne_zero]; simp
  rw [heval, rpfNatSpellWord_two] at hspell
  have hlen := congrArg (fun d : DyckWord ↦ d.toList.length) hspell
  simp [w, dyckWord_toList_add, dyckWord_toList_nest, dyckWord_toList_zero] at hlen

/-- The intersection of `permMinNatRPFLang σ` over all prime permutations `σ` equals
`stdMinNatRPFLang`. -/
theorem iInf_permMinNatRPFLang :
    (⨅ σ : Equiv.Perm {p : ℕ // Nat.Prime p}, permMinNatRPFLang σ) = stdMinNatRPFLang := by
  simp [permMinNatRPFLang_eq_stdMinNatRPFLang]

/-- Negative answer to the intersection question: the intersection of all `σ`-permuted minimal
natural RPF languages is strictly larger than `{ε, ()}` (witnessed by `(())`). -/
theorem iInf_permMinNatRPFLang_ne_pair :
    (⨅ σ : Equiv.Perm {p : ℕ // Nat.Prime p}, permMinNatRPFLang σ) ≠
      ({[], [DyckStep.U, DyckStep.D]} : Language DyckStep) := by
  rw [iInf_permMinNatRPFLang]; intro heq
  have hmem : (rpfNatSpellWord 2).toList ∈ ({[], [DyckStep.U, DyckStep.D]} : Language DyckStep) :=
    heq ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 2
  rw [rpfNatSpellWord_two] at hmem
  change [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D] ∈
      ({[], [DyckStep.U, DyckStep.D]} : Set (List DyckStep)) at hmem
  simp at hmem

/-! ### Conversion equations between permuted minimal natural interpretations -/

/-- Converts a minimal spelling `w` from the `σ`-permuted natural interpretation to the spelling
representing the same natural number in the `τ`-permuted natural interpretation. -/
noncomputable def convertPermSpelling (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    { w : List DyckStep // w ∈ permMinNatRPFLang τ } :=
  permNatSpell τ (permNatEvalMin σ w)
theorem convertPermSpelling_def (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    convertPermSpelling σ τ w = permNatSpell τ (permNatEvalMin σ w) := by rfl
@[simp] theorem permNatEvalMin_convertPermSpelling (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    permNatEvalMin τ (convertPermSpelling σ τ w) = permNatEvalMin σ w := by
  simp [convertPermSpelling_def]
@[simp] theorem convertPermSpelling_self (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    convertPermSpelling σ σ w = w := by simp [convertPermSpelling_def]
@[simp] theorem convertPermSpelling_symm_apply (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    convertPermSpelling τ σ (convertPermSpelling σ τ w) = w := by simp [convertPermSpelling_def]

/-- Transitivity of `convertPermSpelling` across three prime permutations. -/
theorem convertPermSpelling_comp (σ τ ρ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (w : { w : List DyckStep // w ∈ permMinNatRPFLang σ }) :
    convertPermSpelling τ ρ (convertPermSpelling σ τ w) = convertPermSpelling σ ρ w := by
  simp [convertPermSpelling_def]

/-- `convertPermSpelling σ τ` is a bijection from `permMinNatRPFLang σ` onto
`permMinNatRPFLang τ`. -/
theorem convertPermSpelling_bijective (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Bijective (convertPermSpelling σ τ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨convertPermSpelling τ σ, convertPermSpelling_symm_apply σ τ,
      convertPermSpelling_symm_apply τ σ⟩

/-- Converts a natural number `n` whose `σ`-permuted minimal spelling is `w` into the natural
number having that same minimal spelling `w` under the `τ`-permuted interpretation. -/
noncomputable def convertPermEval (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) : ℕ :=
  permNatEvalMin τ ⟨(permNatSpell σ n).1, by
    rw [permMinNatRPFLang_eq_stdMinNatRPFLang, ← permMinNatRPFLang_eq_stdMinNatRPFLang σ]
    exact (permNatSpell σ n).2⟩
theorem convertPermEval_def (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    convertPermEval σ τ n = permNatEvalMin τ ⟨(permNatSpell σ n).1, by
      rw [permMinNatRPFLang_eq_stdMinNatRPFLang, ← permMinNatRPFLang_eq_stdMinNatRPFLang σ]
      exact (permNatSpell σ n).2⟩ := by rfl

/-- `convertPermEval σ τ n` equals `permNatEval τ (permNatSpellWord σ n)`. -/
theorem convertPermEval_eq_permNatEval (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    convertPermEval σ τ n = permNatEval τ (permNatSpellWord σ n) := by
  rw [convertPermEval_def]; exact permNatEvalMin_apply τ (permNatSpellWord σ n) _

/-- The `τ`-permuted minimal spelling of `convertPermEval σ τ n` has the exact same underlying word
as the `σ`-permuted minimal spelling of `n`. -/
theorem permNatSpell_convertPermEval_coe (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    (permNatSpell τ (convertPermEval σ τ n)).1 = (permNatSpell σ n).1 :=
  congrArg Subtype.val (permNatSpell_permNatEvalMin τ ⟨(permNatSpell σ n).1, by
    rw [permMinNatRPFLang_eq_stdMinNatRPFLang, ← permMinNatRPFLang_eq_stdMinNatRPFLang σ]
    exact (permNatSpell σ n).2⟩)

/-- `DyckWord` form of spelling preservation under `convertPermEval`. -/
@[simp] theorem permNatSpellWord_convertPermEval (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p})
    (n : ℕ) :
    permNatSpellWord τ (convertPermEval σ τ n) = permNatSpellWord σ n :=
  DyckWord.ext (permNatSpell_convertPermEval_coe σ τ n)
@[simp] theorem convertPermEval_self (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    convertPermEval σ σ n = n := by
  rw [convertPermEval_eq_permNatEval, permNatEval_permNatSpellWord]
@[simp] theorem convertPermEval_symm_apply (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    convertPermEval τ σ (convertPermEval σ τ n) = n := by
  rw [convertPermEval_eq_permNatEval, permNatSpellWord_convertPermEval,
    permNatEval_permNatSpellWord]

/-- Transitivity of `convertPermEval` across three prime permutations. -/
theorem convertPermEval_comp (σ τ ρ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    convertPermEval τ ρ (convertPermEval σ τ n) = convertPermEval σ ρ n := by
  rw [convertPermEval_eq_permNatEval, permNatSpellWord_convertPermEval,
    ← convertPermEval_eq_permNatEval]

/-- `convertPermEval σ τ` is a bijection on `ℕ`. -/
theorem convertPermEval_bijective (σ τ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Bijective (convertPermEval σ τ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨convertPermEval τ σ, convertPermEval_symm_apply σ τ, convertPermEval_symm_apply τ σ⟩

/-- Prime permutation swapping the first two primes `2 ↔ 3` and fixing all primes `p ≥ 5`. -/
noncomputable def swapTwoThreePerm : Equiv.Perm {p : ℕ // Nat.Prime p} :=
  Equiv.swap ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩
theorem swapTwoThreePerm_def :
    swapTwoThreePerm = Equiv.swap ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ := by rfl

private lemma permPrime_swapTwoThreePerm :
    permPrime swapTwoThreePerm 0 = 3 ∧ permPrime swapTwoThreePerm 1 = 2 := by
  classical
  have h0 : (⟨Nat.nth Nat.Prime 0, Nat.prime_nth_prime 0⟩ : {p : ℕ // Nat.Prime p}) =
      ⟨2, Nat.prime_two⟩ := Subtype.ext Nat.nth_prime_zero_eq_two
  have h1 : (⟨Nat.nth Nat.Prime 1, Nat.prime_nth_prime 1⟩ : {p : ℕ // Nat.Prime p}) =
      ⟨3, Nat.prime_three⟩ := Subtype.ext (nth_prime_eq_of_count (by decide) (by decide))
  refine ⟨?_, ?_⟩ <;> rw [permPrime_def, swapTwoThreePerm_def]
  · rw [h0, Equiv.swap_apply_left]
  · rw [h1, Equiv.swap_apply_right]

/-- Under `swapTwoThreePerm`, the standard RPF spelling `(())` of `2` evaluates to `3`. -/
theorem convertPermEval_swapTwoThreePerm_two :
    convertPermEval stdPrimePerm swapTwoThreePerm 2 = 3 := by
  rw [convertPermEval_eq_permNatEval, permNatSpellWord_std, rpfNatSpellWord_two,
    permNatEval_nest, permNatEval_emptyPair, pow_one, permPrime_swapTwoThreePerm.1]

/-- Under `swapTwoThreePerm`, the number `2` is spelled `()(())` (matching the standard spelling
of `3`). -/
theorem convertPermSpelling_swapTwoThreePerm_two :
    (convertPermSpelling stdPrimePerm swapTwoThreePerm (permNatSpell stdPrimePerm 2)).1 =
      (rpfNatSpellWord 3).toList := by
  rw [convertPermSpelling_def, permNatEvalMin_permNatSpell, permNatSpell_coe]
  have h := permNatSpellWord_prod_permPrime swapTwoThreePerm (exps := [0, 1]) (by simp) (by simp)
  have hprod : (∏ i : Fin ([0, 1] : List ℕ).length,
      (permPrime swapTwoThreePerm i.1) ^ ([0, 1] : List ℕ)[i]) = 2 := by
    simp [Fin.prod_univ_two, permPrime_swapTwoThreePerm.1, permPrime_swapTwoThreePerm.2]
  rw [hprod] at h; rw [h, rpfNatSpellWord_three]; simp

end Papers.arxiv_2102_02777
