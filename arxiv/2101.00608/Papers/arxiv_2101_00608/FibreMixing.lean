module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.GMeasure
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Fibre Mixing, Non-Homogeneous SFT Fibres, and Yoo's Sub-Positivity Equivalence

This module formalizes §2.4 (lines 342–350) and §4.1 (lines 580–675) of S. Berghout and
E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`), building on `Papers.«arxiv-2101.00608».GMeasure`.

## Main declarations

1. **Fibre mixing (`§2.4`)**: `Dynamics.IsFibreMixing`, `Dynamics.IsFibreMixing.exists_pos`,
   `Dynamics.isFibreMixing_of_injective`, `Dynamics.isFibreMixing_id`,
   `Dynamics.exists_mem_oneSidedFactorFiber_fullRel_one`, `Dynamics.isFibreMixing_fullRel`.
2. **Allowed words & sub-positivity (`§4.1`)**: `Dynamics.IsAllowedWord`,
   `Dynamics.isAllowedWord_iff_isMarkovWord_of_forall_exists`,
   `Dynamics.isAllowedWord_iff_isMarkovWord_of_isIrreducible`, `Dynamics.IsSubPositiveAt`,
   `Dynamics.IsSubPositive`, `Dynamics.IsSubPositiveAt.mono`.
3. **Yoo's equivalence (`§4.1`, `\label{lemmayoo}`)**: `Dynamics.IsSubPositive.isFibreMixing`,
   `Dynamics.IsFibreMixing.isSubPositive`, `Dynamics.isFibreMixing_iff_isSubPositive`,
   `Dynamics.isFibreMixing_iff_exists_isMarkovWord_of_isIrreducible`.
4. **Non-homogeneous SFTs & transitivity (`§4.1`)**: `Dynamics.IsReducedNonhomogMatrixSeq`,
   `Dynamics.NonhomogSFT`, `Dynamics.nonempty_nonhomogSFT_of_isReduced`,
   `Dynamics.nonhomogMatrixProd`, `Dynamics.nonhomogMatrixProd_pos_iff_exists_path`,
   `Dynamics.nonhomogMatrixProd_pos_iff_exists_one_path`, `Dynamics.IsTransitiveNonhomogSFT`,
   `Dynamics.nonhomogTransitivityIndex`, `Dynamics.nonhomogTransitivityIndex_spec`,
   `Dynamics.nonhomogTransitivityIndex_le`.
5. **Active vs naive fibre alphabets, homeomorphism, uniform transitivity, & counterexamples**:
   `Dynamics.activeFiberAlphabet`, `Dynamics.activeFiberMatrixSeq`,
   `Dynamics.nonempty_activeFiberAlphabet_of_nonempty`,
   `Dynamics.nonempty_activeFiberAlphabet_of_surjective`, `Dynamics.card_activeFiberAlphabet_le`,
   `Dynamics.isReducedNonhomogMatrixSeq_activeFiberMatrixSeq`,
   `Dynamics.oneSidedFactorFiberEquivNonhomogSFT`,
   `Dynamics.oneSidedFactorFiberHomeomorphNonhomogSFT`, `Dynamics.naiveFiberAlphabet`,
   `Dynamics.naiveFiberMatrixSeq`,
   `Dynamics.activeFiberAlphabet_eq_naiveFiberAlphabet_of_isReduced`,
   `Dynamics.exists_mem_oneSidedFactorFiber_of_nonhomogMatrixProd_pos`,
   `Dynamics.isFibreMixing_iff_forall_isTransitiveNonhomogSFT`,
   `Dynamics.isFibreMixing_iff_forall_nonempty_reduced_transitive_of_surjective`,
   `Dynamics.exists_uniform_nonhomogTransitivityIndex_le`, `Dynamics.ErratumFiberRel`,
   `Dynamics.exists_mixing_isFibreMixing_naiveFiberMatrixSeq_not_reduced`,
   `Dynamics.DisjointZeroFiberRel`, `Dynamics.exists_mixing_surjective_not_isFibreMixing`.

## Source correspondence

- `§2.4`, Definition of fibre mixing (`main.tex`, `\label{sec:fibremixing}`, lines 347–350):
  `Dynamics.IsFibreMixing`.
- `§4.1`, Definitions of non-homogeneous SFT and transitive non-homogeneous SFT (`main.tex`,
  `\label{transdef}`, `\label{transdef2}`, lines 585–624): `Dynamics.IsReducedNonhomogMatrixSeq`,
  `Dynamics.NonhomogSFT`, `Dynamics.nonhomogMatrixProd`, `Dynamics.IsTransitiveNonhomogSFT`,
  `Dynamics.nonhomogTransitivityIndex`.
- `§4.1`, Allowed words and Yoo's equivalence (`main.tex`, `\label{lemmayoo}`, lines 626–644):
  `Dynamics.IsAllowedWord`, `Dynamics.IsSubPositiveAt`, `Dynamics.IsSubPositive`,
  `Dynamics.isFibreMixing_iff_isSubPositive`.
- `§4.1`, Fibre transitivity equivalence and uniform transitivity index (`main.tex`,
  `\label{lem:lemma_mixing_primitive}`, `\label{prodmat}`, `\label{transdef2}`, lines 648–675):
  `Dynamics.isFibreMixing_iff_forall_isTransitiveNonhomogSFT`,
  `Dynamics.exists_uniform_nonhomogTransitivityIndex_le`.

## Formalization notes

4. **Naive preimage alphabet $S_n^y = \pi^{-1}(y_n)$ vs active fibre alphabet (`main.tex`,
   lines 599–605 & 658–661)**:
   Lines 599–605 define $S_n^y = \pi^{-1}(y_n)$ and claim $M_n^y$ is reduced in the sense of
   lines 588–589 (no all-zero rows or columns), and lines 658–661 claim every
   $a_n \in \pi^{-1}(y_n)$ and $b_{n+k} \in \pi^{-1}(y_{n+k})$ extend to configurations
   $x, \tilde{x} \in \Omega_y$. Even for a surjective fibre-mixing $1$-block factor map between
   mixing SFTs (`Dynamics.ErratumFiberRel` on `Fin 3` factoring onto `FullRel (Fin 2)` via
   `0, 1 ↦ 0` and `2 ↦ 1`), symbol $1 \in \pi^{-1}(0)$ has no transition into $\pi^{-1}(1) = \{2\}$
   over $y = 0 1^\infty$, producing an identically zero row in the naive fibre matrix and refuting
   both reducedness and naive-matrix transitivity
   (`Dynamics.exists_mixing_isFibreMixing_naiveFiberMatrixSeq_not_reduced`). Passing to the active
   fibre alphabet $S_n^y = \{x_n : x \in \Omega_y\}$ (`Dynamics.activeFiberAlphabet`) restores
   reducedness (`Dynamics.isReducedNonhomogMatrixSeq_activeFiberMatrixSeq`), the canonical
   homeomorphism $\Omega_y \cong \Omega_{\mathbb{M}^y}$
   (`Dynamics.oneSidedFactorFiberHomeomorphNonhomogSFT`), and full equivalence with fibre mixing
   (`Dynamics.isFibreMixing_iff_forall_isTransitiveNonhomogSFT`), while coinciding with
   $\pi^{-1}(y_n)$ whenever the naive matrix sequence is reduced
   (`Dynamics.activeFiberAlphabet_eq_naiveFiberAlphabet_of_isReduced`).
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics

namespace Dynamics

/-! ### 1. Fibre Mixing for One-Sided `1`-Block Factor Maps -/

section FibreMixing
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- A `1`-block factor map `oneSidedFactorMap π hπ` is **fibre mixing** if for every base point `y`,
every pair `x, x'` in the fibre over `y`, and every horizon `n : ℕ`, there exist a lag `m : ℕ` and
`xHat` in the fibre over `y` agreeing with `x` on `{0, …, n}` and with `x'` from `n + m` onwards. -/
def IsFibreMixing (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) : Prop :=
  ∀ (y : OneSidedMarkovSpace T') (x x' : OneSidedMarkovSpace T),
    x ∈ oneSidedFactorFiber π hπ y → x' ∈ oneSidedFactorFiber π hπ y →
    ∀ n : ℕ, ∃ m : ℕ, ∃ xHat ∈ oneSidedFactorFiber π hπ y,
      (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + m + j) = x'.1 (n + m + j)
lemma isFibreMixing_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    IsFibreMixing π hπ = ∀ (y : OneSidedMarkovSpace T') (x x' : OneSidedMarkovSpace T),
      x ∈ oneSidedFactorFiber π hπ y → x' ∈ oneSidedFactorFiber π hπ y →
      ∀ n : ℕ, ∃ m : ℕ, ∃ xHat ∈ oneSidedFactorFiber π hπ y,
        (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + m + j) = x'.1 (n + m + j) := rfl
@[simp, grind =] lemma isFibreMixing_iff {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} :
    IsFibreMixing π hπ ↔ ∀ (y : OneSidedMarkovSpace T') (x x' : OneSidedMarkovSpace T),
      x ∈ oneSidedFactorFiber π hπ y → x' ∈ oneSidedFactorFiber π hπ y →
      ∀ n : ℕ, ∃ m : ℕ, ∃ xHat ∈ oneSidedFactorFiber π hπ y,
        (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + m + j) = x'.1 (n + m + j) := Iff.rfl

/-- Under `IsFibreMixing`, the splicing lag `m` can always be chosen strictly positive (`0 < m`). -/
theorem IsFibreMixing.exists_pos {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    (hmix : IsFibreMixing π hπ) (y : OneSidedMarkovSpace T')
    {x x' : OneSidedMarkovSpace T} (hx : x ∈ oneSidedFactorFiber π hπ y)
    (hx' : x' ∈ oneSidedFactorFiber π hπ y) (n : ℕ) :
    ∃ m > 0, ∃ xHat ∈ oneSidedFactorFiber π hπ y,
      (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + m + j) = x'.1 (n + m + j) := by
  obtain ⟨m, xHat, hxHat, hpre, htail⟩ := hmix y x x' hx hx' n
  rcases m with _ | m
  · exact ⟨1, Nat.one_pos, xHat, hxHat, hpre, fun j ↦ by
      simpa only [Nat.add_zero, show n + 1 + j = n + (1 + j) by omega] using htail (1 + j)⟩
  · exact ⟨m + 1, Nat.succ_pos m, xHat, hxHat, hpre, htail⟩

/-- Any `1`-block factor map induced by an injective symbol map `π : A → B` is fibre mixing, since
each fibre contains at most one configuration. -/
theorem isFibreMixing_of_injective {π : A → B} (hπ_inj : Function.Injective π)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) : IsFibreMixing π hπ := by
  intro y x x' hx hx' n
  have hxx' : ∀ k : ℕ, x.1 k = x'.1 k := fun k ↦
    hπ_inj ((mem_oneSidedFactorFiber_iff.mp hx k).trans
      (mem_oneSidedFactorFiber_iff.mp hx' k).symm)
  exact ⟨0, x, hx, fun _ _ ↦ rfl, fun j ↦ hxx' (n + 0 + j)⟩

/-- The identity `1`-block factor map on `OneSidedMarkovSpace T` is fibre mixing. -/
theorem isFibreMixing_id (T : A → A → Prop) :
    IsFibreMixing (T := T) (T' := T) id (fun _ _ h ↦ h) :=
  isFibreMixing_of_injective Function.injective_id _

/-- Between full shifts `FullRel A` and `FullRel B`, any symbol map `π : A → B` splices fibre
configurations with uniform lag `m = 1`. -/
theorem exists_mem_oneSidedFactorFiber_fullRel_one (π : A → B)
    (y : OneSidedMarkovSpace (FullRel B)) {x x' : OneSidedMarkovSpace (FullRel A)}
    (hx : x ∈ oneSidedFactorFiber π (fun _ _ _ ↦ trivial) y)
    (hx' : x' ∈ oneSidedFactorFiber π (fun _ _ _ ↦ trivial) y) (n : ℕ) :
    ∃ xHat ∈ oneSidedFactorFiber (T := FullRel A) π (fun _ _ _ ↦ trivial) y,
      (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + 1 + j) = x'.1 (n + 1 + j) := by
  refine ⟨⟨fun k ↦ if k ≤ n then x.1 k else x'.1 k, fun _ ↦ trivial⟩,
    mem_oneSidedFactorFiber_iff.mpr fun k ↦ ?_,
    fun i hi ↦ ite_eq_left hi, fun j ↦ ite_eq_right (by omega)⟩
  dsimp only; split_ifs
  · exact mem_oneSidedFactorFiber_iff.mp hx k
  · exact mem_oneSidedFactorFiber_iff.mp hx' k

/-- Every `1`-block factor map `FullRel A → FullRel B` between full one-sided shifts is fibre
mixing. -/
theorem isFibreMixing_fullRel (π : A → B) :
    IsFibreMixing (T := FullRel A) (T' := FullRel B) π (fun _ _ _ ↦ trivial) :=
  fun y _ _ hx hx' n ↦ ⟨1, exists_mem_oneSidedFactorFiber_fullRel_one π y hx hx' n⟩

end FibreMixing

/-! ### 2. Allowed Words, One-Sided Word Splicing, and Sub-Positivity -/

section AllowedWordsAndSubPositivity
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- A finite word `w : Fin n → A` belongs to the language of `OneSidedMarkovSpace T` if its prefix
cylinder `oneSidedCylinder T w` is nonempty. -/
def IsAllowedWord (T : A → A → Prop) {n : ℕ} (w : Fin n → A) : Prop :=
  (oneSidedCylinder T w).Nonempty
lemma isAllowedWord_def (T : A → A → Prop) {n : ℕ} (w : Fin n → A) :
    IsAllowedWord T w = (oneSidedCylinder T w).Nonempty := rfl
@[simp, grind =] lemma isAllowedWord_iff {n : ℕ} {w : Fin n → A} :
    IsAllowedWord T w ↔ ∃ x : OneSidedMarkovSpace T, ∀ j : Fin n, x.1 j.1 = w j := by
  simp only [isAllowedWord_def, Set.Nonempty, mem_oneSidedCylinder_iff]

/-- Slicing any configuration `x : OneSidedMarkovSpace T` at offset `m` produces an allowed word. -/
theorem isAllowedWord_shift_slice (x : OneSidedMarkovSpace T) (m n : ℕ) :
    IsAllowedWord T (fun j : Fin n ↦ x.1 (m + j.1)) :=
  ⟨(oneSidedMarkovShift T)^[m] x, fun j ↦ by
    rw [mem_oneSidedCylinder_iff.mp (fun _ ↦ rfl) j, oneSidedMarkovShift_iterate_val_apply,
      Nat.add_comm]⟩

/-- Every allowed word of length `k + 1` in `OneSidedMarkovSpace T` is a `T`-Markov word. -/
theorem IsAllowedWord.isMarkovWord {k : ℕ} {w : Fin (k + 1) → A} (hw : IsAllowedWord T w) :
    IsMarkovWord T w := by
  obtain ⟨x, hx⟩ := isAllowedWord_iff.mp hw
  intro j
  have h1 := hx j.castSucc; rw [Fin.val_castSucc] at h1
  have h2 := hx j.succ; rw [Fin.val_succ] at h2
  exact h1 ▸ h2 ▸ x.2 j.1

/-- Applying a `1`-block factor map symbolwise preserves `IsAllowedWord`. -/
theorem IsAllowedWord.map_factor {n : ℕ} {w : Fin n → A} (hw : IsAllowedWord T w)
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    IsAllowedWord T' (fun j ↦ π (w j)) := by
  obtain ⟨x, hx⟩ := isAllowedWord_iff.mp hw
  exact isAllowedWord_iff.mpr ⟨oneSidedFactorMap π hπ x, fun j ↦ by simp [hx j]⟩

/-- When every symbol in `A` admits at least one `T`-successor, `IsAllowedWord T w` for
`w : Fin (k + 1) → A` is equivalent to `IsMarkovWord T w`. -/
theorem isAllowedWord_iff_isMarkovWord_of_forall_exists (hsucc : ∀ a : A, ∃ b : A, T a b)
    {k : ℕ} {w : Fin (k + 1) → A} : IsAllowedWord T w ↔ IsMarkovWord T w := by
  refine ⟨IsAllowedWord.isMarkovWord, fun hw ↦ isAllowedWord_iff.mpr ?_⟩
  let tail : ℕ → A := fun m ↦ Nat.rec (w (Fin.last k)) (fun _ a ↦ (hsucc a).choose) m
  have htail_step : ∀ m : ℕ, T (tail m) (tail (m + 1)) := fun m ↦ (hsucc (tail m)).choose_spec
  let xSeq : ℕ → A := fun n ↦ if h : n < k + 1 then w ⟨n, h⟩ else tail (n - k)
  refine ⟨⟨xSeq, fun n ↦ ?_⟩, fun j ↦ dite_eq_left j.2⟩
  dsimp only [xSeq]
  by_cases hn : n < k
  · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact hw ⟨n, hn⟩
  · by_cases hnk : n = k
    · subst n
      rw [dite_eq_left (Nat.lt_succ_self k), dite_eq_right (by omega),
        show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
        show k + 1 - k = 1 by omega]
      exact htail_step 0
    · rw [dite_eq_right (by omega), dite_eq_right (by omega),
        show n + 1 - k = (n - k) + 1 by omega]
      exact htail_step (n - k)

/-- If `Matrix.transitionMatrix ℝ T` is irreducible on a finite alphabet `A`, every state `a : A`
has at least one admissible outgoing transition `T a b`. -/
theorem exists_outgoing_of_isIrreducible [Finite A]
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (a : A) : ∃ b : A, T a b := by
  cases nonempty_fintype A; classical
  obtain ⟨m, hm_pos, hpow⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr a a
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [pow_succ', Matrix.mul_apply] at hpow
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpow.ne'
  exact ⟨b, (Matrix.transitionMatrix_eq_zero_iff ℝ).not_left.mp (left_ne_zero_of_mul hb)⟩

/-- On a finite alphabet with irreducible transition matrix, `IsAllowedWord T w` for
`w : Fin (k + 1) → A` coincides with `IsMarkovWord T w`. -/
theorem isAllowedWord_iff_isMarkovWord_of_isIrreducible [Finite A]
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {k : ℕ} {w : Fin (k + 1) → A} :
    IsAllowedWord T w ↔ IsMarkovWord T w :=
  isAllowedWord_iff_isMarkovWord_of_forall_exists (exists_outgoing_of_isIrreducible hirr)

private def spliceWordSeq (x x' : ℕ → A) (n : ℕ) {k : ℕ} (cw : Fin (k + 1) → A) (r : ℕ) : A :=
  if r < n then x r else if h : r ≤ n + k then cw ⟨r - n, by omega⟩ else x' r

private def spliceWordOneSided (x x' : OneSidedMarkovSpace T) (n : ℕ) {k : ℕ}
    (cw : Fin (k + 1) → A) (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x.1 n)
    (hck : cw (Fin.last k) = x'.1 (n + k)) : OneSidedMarkovSpace T :=
  ⟨spliceWordSeq x.1 x'.1 n cw, fun r ↦ by
    dsimp only [spliceWordSeq]
    by_cases hr1 : r + 1 < n
    · rw [ite_eq_left (by omega), ite_eq_left hr1]; exact x.2 r
    · by_cases hrn : r < n
      · have hreq : r + 1 = n := by omega
        rw [ite_eq_left hrn, ite_eq_right hr1, dite_eq_left (by omega),
          show (⟨r + 1 - n, _⟩ : Fin (k + 1)) = 0 from Fin.ext (by dsimp; omega), hc0, ← hreq]
        exact x.2 r
      · rw [ite_eq_right hrn, ite_eq_right hr1]
        by_cases hrk : r < n + k
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          have hstep := hcw ⟨r - n, by omega⟩
          rwa [show (⟨r - n, _⟩ : Fin k).castSucc = ⟨r - n, _⟩ from rfl,
            show (⟨r - n, _⟩ : Fin k).succ = ⟨r + 1 - n, _⟩ from Fin.ext (by dsimp; omega)]
            at hstep
        · by_cases hrek : r ≤ n + k
          · have hreq : r = n + k := by omega
            rw [dite_eq_left hrek, dite_eq_right (by omega),
              show (⟨r - n, _⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by dsimp; omega),
              hck, ← hreq]
            exact x'.2 r
          · rw [dite_eq_right hrek, dite_eq_right (by omega)]; exact x'.2 r⟩

private lemma spliceWordOneSided_val_le (x x' : OneSidedMarkovSpace T) (n : ℕ) {k : ℕ}
    (cw : Fin (k + 1) → A) (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x.1 n)
    (hck : cw (Fin.last k) = x'.1 (n + k)) {i : ℕ} (hi : i ≤ n) :
    (spliceWordOneSided x x' n cw hcw hc0 hck).1 i = x.1 i := by
  change spliceWordSeq x.1 x'.1 n cw i = x.1 i; dsimp only [spliceWordSeq]
  rcases hi.lt_or_eq with hlt | rfl
  · exact ite_eq_left hlt
  · rw [ite_eq_right (lt_irrefl i), dite_eq_left (Nat.le_add_right i k),
      show (⟨i - i, _⟩ : Fin (k + 1)) = 0 from Fin.ext (Nat.sub_self i), hc0]

private lemma spliceWordOneSided_val_mid (x x' : OneSidedMarkovSpace T) (n : ℕ) {k : ℕ}
    (cw : Fin (k + 1) → A) (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x.1 n)
    (hck : cw (Fin.last k) = x'.1 (n + k)) (i : Fin (k + 1)) :
    (spliceWordOneSided x x' n cw hcw hc0 hck).1 (n + i.1) = cw i := by
  change spliceWordSeq x.1 x'.1 n cw (n + i.1) = cw i; dsimp only [spliceWordSeq]
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]
  exact congrArg cw (Fin.ext (Nat.add_sub_cancel_left n i.1))

private lemma spliceWordOneSided_val_tail (x x' : OneSidedMarkovSpace T) (n : ℕ) {k : ℕ}
    (cw : Fin (k + 1) → A) (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x.1 n)
    (hck : cw (Fin.last k) = x'.1 (n + k)) (j : ℕ) :
    (spliceWordOneSided x x' n cw hcw hc0 hck).1 (n + k + j) = x'.1 (n + k + j) := by
  change spliceWordSeq x.1 x'.1 n cw (n + k + j) = x'.1 (n + k + j); dsimp only [spliceWordSeq]
  rw [ite_eq_right (by omega)]
  rcases j with _ | j
  · rw [Nat.add_zero, dite_eq_left le_rfl,
      show (⟨n + k - n, _⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (Nat.add_sub_cancel_left n k),
      hck]
  · exact dite_eq_right (by omega)

private lemma spliceWordOneSided_mem_oneSidedFactorFiber {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {x x' : OneSidedMarkovSpace T} (hx : x ∈ oneSidedFactorFiber π hπ y)
    (hx' : x' ∈ oneSidedFactorFiber π hπ y) (n : ℕ) {k : ℕ} (cw : Fin (k + 1) → A)
    (hcw : IsMarkovWord T cw) (hc0 : cw 0 = x.1 n) (hck : cw (Fin.last k) = x'.1 (n + k))
    (hπc : ∀ i : Fin (k + 1), π (cw i) = y.1 (n + i.1)) :
    spliceWordOneSided x x' n cw hcw hc0 hck ∈ oneSidedFactorFiber π hπ y := by
  rw [mem_oneSidedFactorFiber_iff]; intro r
  by_cases hrn : r ≤ n
  · rw [spliceWordOneSided_val_le x x' n cw hcw hc0 hck hrn]
    exact mem_oneSidedFactorFiber_iff.mp hx r
  · by_cases hrk : r ≤ n + k
    · let i : Fin (k + 1) := ⟨r - n, by omega⟩
      rw [show r = n + i.1 by dsimp [i]; omega,
        spliceWordOneSided_val_mid x x' n cw hcw hc0 hck i, hπc i]
    · rw [show r = n + k + (r - (n + k)) by omega,
        spliceWordOneSided_val_tail x x' n cw hcw hc0 hck (r - (n + k))]
      exact mem_oneSidedFactorFiber_iff.mp hx' _

/-- Word-level **sub-positivity at horizon `k`**: for every allowed base word
`yw : Fin (k + 1) → B` and every pair of allowed words `aw, bw : Fin (k + 1) → A` projecting to
`yw` under `π`, there exists an allowed word `cw : Fin (k + 1) → A` projecting to `yw` with
`cw 0 = aw 0` and `cw (Fin.last k) = bw (Fin.last k)`. -/
def IsSubPositiveAt (T : A → A → Prop) (T' : B → B → Prop) (k : ℕ) (π : A → B) : Prop :=
  ∀ (yw : Fin (k + 1) → B), IsAllowedWord T' yw →
    ∀ (aw bw : Fin (k + 1) → A), IsAllowedWord T aw → IsAllowedWord T bw →
      (∀ i, π (aw i) = yw i) → (∀ i, π (bw i) = yw i) →
      ∃ cw : Fin (k + 1) → A, IsAllowedWord T cw ∧ (∀ i, π (cw i) = yw i) ∧
        cw 0 = aw 0 ∧ cw (Fin.last k) = bw (Fin.last k)
lemma isSubPositiveAt_def (T : A → A → Prop) (T' : B → B → Prop) (k : ℕ) (π : A → B) :
    IsSubPositiveAt T T' k π = ∀ (yw : Fin (k + 1) → B), IsAllowedWord T' yw →
      ∀ (aw bw : Fin (k + 1) → A), IsAllowedWord T aw → IsAllowedWord T bw →
        (∀ i, π (aw i) = yw i) → (∀ i, π (bw i) = yw i) →
        ∃ cw : Fin (k + 1) → A, IsAllowedWord T cw ∧ (∀ i, π (cw i) = yw i) ∧
          cw 0 = aw 0 ∧ cw (Fin.last k) = bw (Fin.last k) := rfl
@[simp, grind =] lemma isSubPositiveAt_iff {k : ℕ} {π : A → B} :
    IsSubPositiveAt T T' k π ↔ ∀ (yw : Fin (k + 1) → B), IsAllowedWord T' yw →
      ∀ (aw bw : Fin (k + 1) → A), IsAllowedWord T aw → IsAllowedWord T bw →
        (∀ i, π (aw i) = yw i) → (∀ i, π (bw i) = yw i) →
        ∃ cw : Fin (k + 1) → A, IsAllowedWord T cw ∧ (∀ i, π (cw i) = yw i) ∧
          cw 0 = aw 0 ∧ cw (Fin.last k) = bw (Fin.last k) := Iff.rfl

/-- A symbol map `π : A → B` is **sub-positive** from `OneSidedMarkovSpace T` to
`OneSidedMarkovSpace T'` if `IsSubPositiveAt T T' k π` holds for some `k : ℕ`. -/
def IsSubPositive (T : A → A → Prop) (T' : B → B → Prop) (π : A → B) : Prop :=
  ∃ k : ℕ, IsSubPositiveAt T T' k π
lemma isSubPositive_def (T : A → A → Prop) (T' : B → B → Prop) (π : A → B) :
    IsSubPositive T T' π = ∃ k : ℕ, IsSubPositiveAt T T' k π := rfl
@[simp, grind =] lemma isSubPositive_iff {π : A → B} :
    IsSubPositive T T' π ↔ ∃ k : ℕ, IsSubPositiveAt T T' k π := Iff.rfl

/-- Monotonicity of `IsSubPositiveAt`: if `π` is sub-positive at horizon `k` and `k ≤ k'`, then `π`
is also sub-positive at horizon `k'`. -/
theorem IsSubPositiveAt.mono {k k' : ℕ} (hkk' : k ≤ k') {π : A → B}
    (hk : IsSubPositiveAt T T' k π) : IsSubPositiveAt T T' k' π := by
  intro yw hyw aw bw haw hbw hπa hπb
  let ι : Fin (k + 1) → Fin (k' + 1) := Fin.castLE (Nat.add_le_add_right hkk' 1)
  obtain ⟨y, hy⟩ := isAllowedWord_iff.mp hyw
  obtain ⟨xa, hxa⟩ := isAllowedWord_iff.mp haw
  obtain ⟨xb, hxb⟩ := isAllowedWord_iff.mp hbw
  obtain ⟨cw₀, hcw₀, hπc₀, hc0, hck⟩ := hk (yw ∘ ι)
    (isAllowedWord_iff.mpr ⟨y, fun i ↦ hy (ι i)⟩) (aw ∘ ι) (bw ∘ ι)
    (isAllowedWord_iff.mpr ⟨xa, fun i ↦ hxa (ι i)⟩)
    (isAllowedWord_iff.mpr ⟨xb, fun i ↦ hxb (ι i)⟩)
    (fun i ↦ hπa (ι i)) (fun i ↦ hπb (ι i))
  obtain ⟨xc, hxc⟩ := isAllowedWord_iff.mp hcw₀
  have hck_xb : cw₀ (Fin.last k) = xb.1 (0 + k) := by
    rw [hck, Nat.zero_add]; exact (hxb (ι (Fin.last k))).symm
  let z := spliceWordOneSided xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb
  refine ⟨fun i ↦ z.1 i.1, isAllowedWord_iff.mpr ⟨z, fun _ ↦ rfl⟩, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only
    by_cases hi : i.1 ≤ k
    · let j : Fin (k + 1) := ⟨i.1, Nat.lt_succ_of_le hi⟩
      rw [show z.1 i.1 = (spliceWordOneSided xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb).1
          (0 + j.1) from congrArg z.1 (Nat.zero_add j.1).symm,
        spliceWordOneSided_val_mid xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb j, hπc₀ j]
      exact congrArg yw (Fin.ext rfl)
    · rw [show z.1 i.1 = (spliceWordOneSided xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb).1
          (0 + k + (i.1 - k)) from congrArg z.1 (by omega),
        spliceWordOneSided_val_tail xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb (i.1 - k)]
      have hb := hxb i; rw [show i.1 = 0 + k + (i.1 - k) by omega] at hb; rw [hb, hπb i]
  · dsimp only
    rw [show z.1 (0 : Fin (k' + 1)).1 =
        (spliceWordOneSided xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb).1
          (0 + (0 : Fin (k + 1)).1) from rfl,
      spliceWordOneSided_val_mid xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb 0, hc0]; rfl
  · dsimp only
    rw [Fin.val_last, show z.1 k' =
        (spliceWordOneSided xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb).1
          (0 + k + (k' - k)) from congrArg z.1 (by omega),
      spliceWordOneSided_val_tail xc xb 0 cw₀ hcw₀.isMarkovWord (hxc 0).symm hck_xb (k' - k)]
    simpa only [show 0 + k + (k' - k) = (Fin.last k').1 by rw [Fin.val_last]; omega] using
      hxb (Fin.last k')

/-- Every sub-positive symbol map admits a sub-positivity horizon `k ≥ k₀` for any prescribed lower
bound `k₀ : ℕ`. -/
theorem IsSubPositive.exists_ge {π : A → B} (hsub : IsSubPositive T T' π) (k₀ : ℕ) :
    ∃ k ≥ k₀, IsSubPositiveAt T T' k π := by
  obtain ⟨k, hk⟩ := hsub; exact ⟨max k k₀, le_max_right k k₀, hk.mono (le_max_left k k₀)⟩

end AllowedWordsAndSubPositivity

/-! ### 3. Yoo's Sub-Positivity Characterization of Fibre Mixing -/

section YooEquivalence
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- Every sub-positive `1`-block factor map is fibre mixing (over arbitrary alphabets, with uniform
lag `m = k`). -/
theorem IsSubPositive.isFibreMixing {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    (hsub : IsSubPositive T T' π) : IsFibreMixing π hπ := by
  obtain ⟨k, hk⟩ := hsub; intro y x x' hx hx' n
  obtain ⟨cw, hcw, hπc, hc0, hck⟩ := hk
    (fun i ↦ y.1 (n + i.1)) (isAllowedWord_shift_slice y n (k + 1))
    (fun i ↦ x.1 (n + i.1)) (fun i ↦ x'.1 (n + i.1))
    (isAllowedWord_shift_slice x n (k + 1)) (isAllowedWord_shift_slice x' n (k + 1))
    (fun i ↦ mem_oneSidedFactorFiber_iff.mp hx (n + i.1))
    (fun i ↦ mem_oneSidedFactorFiber_iff.mp hx' (n + i.1))
  have hc0' : cw 0 = x.1 n := by simpa using hc0
  have hck' : cw (Fin.last k) = x'.1 (n + k) := by simpa using hck
  exact ⟨k, spliceWordOneSided x x' n cw hcw.isMarkovWord hc0' hck',
    spliceWordOneSided_mem_oneSidedFactorFiber hx hx' n cw hcw.isMarkovWord hc0' hck' hπc,
    fun i hi ↦ spliceWordOneSided_val_le x x' n cw hcw.isMarkovWord hc0' hck' hi,
    spliceWordOneSided_val_tail x x' n cw hcw.isMarkovWord hc0' hck'⟩

/-- Over a finite source alphabet `A`, every fibre-mixing `1`-block factor map is sub-positive. -/
theorem IsFibreMixing.isSubPositive [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} (hmix : IsFibreMixing π hπ) :
    IsSubPositive T T' π := by
  by_contra hnot
  have hfail : ∀ k : ℕ, ∃ x x' : OneSidedMarkovSpace T,
      (∀ i : Fin (k + 1), π (x.1 i.1) = π (x'.1 i.1)) ∧
      ∀ z : OneSidedMarkovSpace T, (∀ i : Fin (k + 1), π (z.1 i.1) = π (x.1 i.1)) →
        z.1 0 = x.1 0 → z.1 k ≠ x'.1 k := by
    intro k; have hk := (not_exists.mp hnot) k; rw [isSubPositiveAt_iff] at hk; push Not at hk
    obtain ⟨yw, -, aw, bw, haw, hbw, hπa, hπb, hno⟩ := hk
    obtain ⟨x, hx⟩ := isAllowedWord_iff.mp haw
    obtain ⟨x', hx'⟩ := isAllowedWord_iff.mp hbw
    refine ⟨x, x', fun i ↦ by rw [hx i, hx' i, hπa i, hπb i], fun z hzπ hz0 hzk ↦ ?_⟩
    exact hno (fun i ↦ z.1 i.1) (isAllowedWord_iff.mpr ⟨z, fun _ ↦ rfl⟩)
      (fun i ↦ (hzπ i).trans ((congrArg π (hx i)).trans (hπa i)))
      (hz0.trans (hx 0)) (hzk.trans (hx' (Fin.last k)))
  choose xSeq xSeq' hagree hnoBridge using hfail
  let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  obtain ⟨⟨x, x'⟩, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun k ↦ (xSeq k, xSeq' k))
  have hev₁ : ∀ i : ℕ, ∀ᶠ r in atTop, (xSeq (φ r)).1 i = x.1 i := fun i ↦
    (((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp hφ_lim)
      ((isOpen_discrete {x.1 i}).mem_nhds rfl)
  have hev₂ : ∀ i : ℕ, ∀ᶠ r in atTop, (xSeq' (φ r)).1 i = x'.1 i := fun i ↦
    (((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim)
      ((isOpen_discrete {x'.1 i}).mem_nhds rfl)
  let y : OneSidedMarkovSpace T' := oneSidedFactorMap π hπ x
  have hx_mem : x ∈ oneSidedFactorFiber π hπ y := mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
  have hx'_mem : x' ∈ oneSidedFactorFiber π hπ y := mem_oneSidedFactorFiber_iff.mpr fun i ↦ by
    obtain ⟨r, hir, hr₁, hr₂⟩ :=
      ((Filter.eventually_ge_atTop i).and ((hev₁ i).and (hev₂ i))).exists
    have hiφ : i < φ r + 1 := Nat.lt_succ_of_le (hir.trans (hφ_mono.id_le r))
    exact (congrArg π hr₂.symm).trans ((hagree (φ r) ⟨i, hiφ⟩).symm.trans (congrArg π hr₁))
  obtain ⟨m, xHat, hxHat_mem, hxHat0, hxHat_tail⟩ := hmix y x x' hx_mem hx'_mem 0
  have hev_fin₁ : ∀ᶠ r in atTop, ∀ i : Fin (m + 1), (xSeq (φ r)).1 i.1 = x.1 i.1 :=
    Filter.eventually_all.mpr fun i ↦ hev₁ i.1
  have hev_fin₂ : ∀ᶠ r in atTop, ∀ i : Fin (m + 1), (xSeq' (φ r)).1 i.1 = x'.1 i.1 :=
    Filter.eventually_all.mpr fun i ↦ hev₂ i.1
  obtain ⟨r, hmr, hr_fin₁, hr_fin₂⟩ :=
    ((Filter.eventually_ge_atTop m).and (hev_fin₁.and hev_fin₂)).exists
  let K : ℕ := φ r; have hmK : m ≤ K := hmr.trans (hφ_mono.id_le r)
  let cwHat : Fin (m + 1) → A := fun i ↦ xHat.1 i.1
  have hcwHat : IsMarkovWord T cwHat := fun j ↦ xHat.2 j.1
  have hcw_last : cwHat (Fin.last m) = (xSeq' K).1 (0 + m) := by
    change xHat.1 m = (xSeq' K).1 (0 + m)
    rw [Nat.zero_add, show xHat.1 m = xHat.1 (0 + m + 0) by simp, hxHat_tail 0, Nat.zero_add,
      Nat.add_zero]
    exact (hr_fin₂ (Fin.last m)).symm
  let z := spliceWordOneSided xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last
  refine hnoBridge K z (fun i ↦ ?_) ?_ ?_
  · by_cases him : i.1 ≤ m
    · let j : Fin (m + 1) := ⟨i.1, Nat.lt_succ_of_le him⟩
      rw [show z.1 i.1 = (spliceWordOneSided xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last).1
          (0 + j.1) from congrArg z.1 (Nat.zero_add j.1).symm,
        spliceWordOneSided_val_mid xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last j,
        show cwHat j = xHat.1 i.1 from rfl,
        mem_oneSidedFactorFiber_iff.mp hxHat_mem i.1, oneSidedFactorMap_val_apply, ← hr_fin₁ j]
    · rw [show z.1 i.1 = (spliceWordOneSided xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last).1
          (0 + m + (i.1 - m)) from congrArg z.1 (by omega),
        spliceWordOneSided_val_tail xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last (i.1 - m),
        show 0 + m + (i.1 - m) = i.1 by omega]
      exact (hagree K i).symm
  · change (spliceWordOneSided xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last).1 0 = (xSeq K).1 0
    rw [spliceWordOneSided_val_le xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last le_rfl,
      hxHat0 0 le_rfl]
    exact (hr_fin₁ ⟨0, Nat.zero_lt_succ m⟩).symm
  · change (spliceWordOneSided xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last).1 K = (xSeq' K).1 K
    simpa only [show 0 + m + (K - m) = K by omega] using
      spliceWordOneSided_val_tail xHat (xSeq' K) 0 cwHat hcwHat rfl hcw_last (K - m)

/-- **Yoo's Sub-Positivity Equivalence**: over a finite source alphabet `A`, a `1`-block factor map
`oneSidedFactorMap π hπ` is fibre mixing if and only if `π` is sub-positive. -/
theorem isFibreMixing_iff_isSubPositive [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} :
    IsFibreMixing π hπ ↔ IsSubPositive T T' π :=
  ⟨IsFibreMixing.isSubPositive, IsSubPositive.isFibreMixing⟩

/-- On an irreducible finite-alphabet SFT, fibre mixing is equivalent to finite `IsMarkovWord`
sub-positivity without infinite-extension witnesses on `OneSidedMarkovSpace T`. -/
theorem isFibreMixing_iff_exists_isMarkovWord_of_isIrreducible [Finite A]
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} :
    IsFibreMixing π hπ ↔
      ∃ k : ℕ, ∀ (yw : Fin (k + 1) → B), IsAllowedWord T' yw →
        ∀ (aw bw : Fin (k + 1) → A), IsMarkovWord T aw → IsMarkovWord T bw →
          (∀ i, π (aw i) = yw i) → (∀ i, π (bw i) = yw i) →
          ∃ cw : Fin (k + 1) → A, IsMarkovWord T cw ∧ (∀ i, π (cw i) = yw i) ∧
            cw 0 = aw 0 ∧ cw (Fin.last k) = bw (Fin.last k) := by
  rw [isFibreMixing_iff_isSubPositive, isSubPositive_iff]
  refine exists_congr fun k ↦ ?_
  simp_rw [isSubPositiveAt_iff, isAllowedWord_iff_isMarkovWord_of_isIrreducible hirr]

end YooEquivalence

/-! ### 4. Non-Homogeneous Subshifts of Finite Type and Transitivity -/

section NonhomogeneousSFT

section MatrixSeqAndLocus
variable {S : ℕ → Type*}

/-- A sequence of rectangular matrices `M : ∀ n, Matrix (S n) (S (n + 1)) ℕ` is **reduced** if
every entry belongs to `{0, 1}` and no matrix `M n` has an all-zero row or an all-zero column. -/
def IsReducedNonhomogMatrixSeq (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) : Prop :=
  (∀ (n : ℕ) (a : S n) (b : S (n + 1)), M n a b = 0 ∨ M n a b = 1) ∧
    ∀ n : ℕ, (∀ a : S n, ∃ b : S (n + 1), M n a b = 1) ∧
      ∀ b : S (n + 1), ∃ a : S n, M n a b = 1
lemma isReducedNonhomogMatrixSeq_def (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) :
    IsReducedNonhomogMatrixSeq M =
      ((∀ (n : ℕ) (a : S n) (b : S (n + 1)), M n a b = 0 ∨ M n a b = 1) ∧
        ∀ n : ℕ, (∀ a : S n, ∃ b : S (n + 1), M n a b = 1) ∧
          ∀ b : S (n + 1), ∃ a : S n, M n a b = 1) := rfl
@[simp, grind =] lemma isReducedNonhomogMatrixSeq_iff {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} :
    IsReducedNonhomogMatrixSeq M ↔
      (∀ (n : ℕ) (a : S n) (b : S (n + 1)), M n a b = 0 ∨ M n a b = 1) ∧
        ∀ n : ℕ, (∀ a : S n, ∃ b : S (n + 1), M n a b = 1) ∧
          ∀ b : S (n + 1), ∃ a : S n, M n a b = 1 := Iff.rfl

/-- The **non-homogeneous subshift of finite type** determined by `M`, consisting of all sequences
`x : ∀ n, S n` satisfying `M n (x n) (x (n + 1)) = 1` at every step `n : ℕ`. -/
def NonhomogSFT (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) : Set (∀ n, S n) :=
  {x | ∀ n : ℕ, M n (x n) (x (n + 1)) = 1}
lemma nonhomogSFT_def (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) :
    NonhomogSFT M = {x | ∀ n : ℕ, M n (x n) (x (n + 1)) = 1} := rfl
@[simp, grind =] lemma mem_nonhomogSFT_iff {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} {x : ∀ n, S n} :
    x ∈ NonhomogSFT M ↔ ∀ n : ℕ, M n (x n) (x (n + 1)) = 1 := Iff.rfl

/-- Every reduced matrix sequence with nonempty initial alphabet `S 0` defines a nonempty
`NonhomogSFT`. -/
theorem nonempty_nonhomogSFT_of_isReduced [Nonempty (S 0)]
    {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} (hM : IsReducedNonhomogMatrixSeq M) :
    (NonhomogSFT M).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty (S 0)›
  let x : ∀ n : ℕ, S n := fun n ↦ @Nat.rec S a₀ (fun k a ↦ ((hM.2 k).1 a).choose) n
  exact ⟨x, fun n ↦ ((hM.2 n).1 (x n)).choose_spec⟩

end MatrixSeqAndLocus

section ProductsAndTransitivity
variable {S : ℕ → Type*} [∀ n, Fintype (S n)]

/-- Multi-step rectangular matrix product $\prod_{j = n}^{n + m} M_j$ of type
`Matrix (S n) (S (n + m + 1)) ℕ`. -/
def nonhomogMatrixProd (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) (n : ℕ) :
    ∀ m : ℕ, Matrix (S n) (S (n + m + 1)) ℕ
  | 0 => M n
  | m + 1 => nonhomogMatrixProd M n m * M (n + m + 1)
lemma nonhomogMatrixProd_def (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) (n m : ℕ) :
    nonhomogMatrixProd M n m =
      @Nat.rec (fun k ↦ Matrix (S n) (S (n + k + 1)) ℕ) (M n)
        (fun k P ↦ P * M (n + k + 1)) m := by
  induction m with | zero => rfl | succ m ih => exact congrArg (· * M (n + m + 1)) ih
@[simp, grind =] lemma nonhomogMatrixProd_zero (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) (n : ℕ) :
    nonhomogMatrixProd M n 0 = M n := rfl
@[simp, grind =] lemma nonhomogMatrixProd_succ (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) (n m : ℕ) :
    nonhomogMatrixProd M n (m + 1) = nonhomogMatrixProd M n m * M (n + m + 1) := rfl

/-- **Path characterization of `nonhomogMatrixProd` positivity**: `0 < nonhomogMatrixProd M n m a b`
holds if and only if there exists a path `p : ∀ j : Fin (m + 2), S (n + j.1)` from `a` to `b`
along positive entries of `M`. -/
theorem nonhomogMatrixProd_pos_iff_exists_path (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ)
    (n m : ℕ) (a : S n) (b : S (n + m + 1)) :
    0 < nonhomogMatrixProd M n m a b ↔
      ∃ p : ∀ j : Fin (m + 2), S (n + j.1),
        p ⟨0, Nat.zero_lt_succ (m + 1)⟩ = a ∧ p (Fin.last (m + 1)) = b ∧
          ∀ j : Fin (m + 1), 0 < M (n + j.1) (p j.castSucc) (p j.succ) := by
  induction m with
  | zero =>
    rw [nonhomogMatrixProd_zero]; refine ⟨fun hpos ↦ ?_, fun ⟨p, hp0, hp1, hstep⟩ ↦ ?_⟩
    · let α₁ : Fin 1 → Type _ := fun i ↦ S (n + i.1)
      let α₂ : Fin 2 → Type _ := fun i ↦ S (n + i.1)
      let p₀ : ∀ i : Fin 1, α₁ i := Fin.snoc (α := α₁) (fun i ↦ i.elim0) a
      let p : ∀ i : Fin 2, α₂ i := Fin.snoc (α := α₂) p₀ b
      have hp0_eq : p (Fin.last 0).castSucc = a :=
        (Fin.snoc_castSucc (α := α₂) b p₀ (Fin.last 0)).trans
          (Fin.snoc_last (α := α₁) a (fun i ↦ i.elim0))
      have hp1_eq : p (Fin.last 1) = b := Fin.snoc_last (α := α₂) b p₀
      refine ⟨p, hp0_eq, hp1_eq, fun j ↦ ?_⟩
      have hj0 : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp j.2); subst hj0
      change 0 < M n (p (Fin.last 0).castSucc) (p (Fin.last 1))
      rwa [hp0_eq, hp1_eq]
    · have h0 := hstep ⟨0, Nat.one_pos⟩
      change 0 < M n (p ⟨0, Nat.zero_lt_succ 1⟩) (p (Fin.last 1)) at h0
      rwa [hp0, hp1] at h0
  | succ m ih =>
    rw [nonhomogMatrixProd_succ, Matrix.mul_apply, Finset.sum_pos_iff]
    refine ⟨?_, fun ⟨p, hp0, hplast, hstep⟩ ↦ ?_⟩
    · rintro ⟨c, -, hmul⟩
      have hne : nonhomogMatrixProd M n m a c * M (n + m + 1) c b ≠ 0 := Nat.pos_iff_ne_zero.mp hmul
      have hac : 0 < nonhomogMatrixProd M n m a c :=
        Nat.pos_iff_ne_zero.mpr (left_ne_zero_of_mul hne)
      have hcb : 0 < M (n + m + 1) c b := Nat.pos_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
      obtain ⟨p₀, hp₀0, hp₀last, hp₀step⟩ := (ih c).mp hac
      let α : Fin (m + 3) → Type _ := fun i ↦ S (n + i.1)
      let p : ∀ i : Fin (m + 3), α i := Fin.snoc (α := α) p₀ b
      have hp_zero : p ⟨0, Nat.zero_lt_succ (m + 2)⟩ = a :=
        (Fin.snoc_castSucc (α := α) b p₀ ⟨0, Nat.zero_lt_succ (m + 1)⟩).trans hp₀0
      have hp_last : p (Fin.last (m + 2)) = b := Fin.snoc_last (α := α) b p₀
      refine ⟨p, hp_zero, hp_last, ?_⟩
      rintro ⟨jval, hjval⟩
      by_cases hj : jval < m + 1
      · let i : Fin (m + 1) := ⟨jval, hj⟩
        change 0 < M (n + i.1) (p i.castSucc.castSucc) (p i.succ.castSucc)
        rw [show p i.castSucc.castSucc = p₀ i.castSucc from
            Fin.snoc_castSucc (α := α) b p₀ i.castSucc,
          show p i.succ.castSucc = p₀ i.succ from Fin.snoc_castSucc (α := α) b p₀ i.succ]
        exact hp₀step i
      · have hjm : jval = m + 1 := by omega
        subst hjm
        change 0 < M (n + m + 1) (p (Fin.last (m + 1)).castSucc) (p (Fin.last (m + 2)))
        rw [show p (Fin.last (m + 1)).castSucc = p₀ (Fin.last (m + 1)) from
            Fin.snoc_castSucc (α := α) b p₀ (Fin.last (m + 1)),
          hp₀last, hp_last]
        exact hcb
    · let p₀ : ∀ i : Fin (m + 2), S (n + i.1) := fun i ↦ p i.castSucc
      let c : S (n + m + 1) := p₀ (Fin.last (m + 1))
      have hac : 0 < nonhomogMatrixProd M n m a c :=
        (ih c).mpr ⟨p₀, hp0, rfl, fun i ↦ hstep i.castSucc⟩
      have hcb : 0 < M (n + m + 1) c b := by
        have hl := hstep (Fin.last (m + 1))
        change 0 < M (n + m + 1) c (p (Fin.last (m + 2))) at hl
        rwa [hplast] at hl
      exact ⟨c, Finset.mem_univ c, Nat.mul_pos hac hcb⟩

/-- For a `{0, 1}`-valued matrix sequence `M`, positivity of `nonhomogMatrixProd M n m a b` is
equivalent to existence of a unit-weight (`= 1`) path from `a` to `b`. -/
theorem nonhomogMatrixProd_pos_iff_exists_one_path {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ}
    (h01 : ∀ (n : ℕ) (a : S n) (b : S (n + 1)), M n a b = 0 ∨ M n a b = 1)
    (n m : ℕ) (a : S n) (b : S (n + m + 1)) :
    0 < nonhomogMatrixProd M n m a b ↔
      ∃ p : ∀ j : Fin (m + 2), S (n + j.1),
        p ⟨0, Nat.zero_lt_succ (m + 1)⟩ = a ∧ p (Fin.last (m + 1)) = b ∧
          ∀ j : Fin (m + 1), M (n + j.1) (p j.castSucc) (p j.succ) = 1 := by
  rw [nonhomogMatrixProd_pos_iff_exists_path]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ ?_
  rcases h01 (n + j.1) (p j.castSucc) (p j.succ) with h | h <;> simp [h]

/-- For a reduced matrix sequence `M`, strict positivity of `nonhomogMatrixProd M n m` at lag `m`
persists for all larger lags `m' ≥ m`. -/
theorem IsReducedNonhomogMatrixSeq.nonhomogMatrixProd_pos_of_le
    {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} (hM : IsReducedNonhomogMatrixSeq M) {n m m' : ℕ}
    (hmm' : m ≤ m') (hpos : ∀ (a : S n) (b : S (n + m + 1)), 0 < nonhomogMatrixProd M n m a b)
    (a : S n) (b : S (n + m' + 1)) : 0 < nonhomogMatrixProd M n m' a b := by
  induction m' with
  | zero => cases Nat.eq_zero_of_le_zero hmm'; exact hpos a b
  | succ k ih =>
    rcases hmm'.eq_or_lt with rfl | hlt
    · exact hpos a b
    · rw [nonhomogMatrixProd_succ, Matrix.mul_apply, Finset.sum_pos_iff]
      obtain ⟨c, hcb⟩ := (hM.2 (n + k + 1)).2 b
      refine ⟨c, Finset.mem_univ c, Nat.mul_pos (ih (Nat.le_of_lt_succ hlt) c) ?_⟩
      rw [hcb]; exact Nat.one_pos

/-- A non-homogeneous matrix sequence `M` is **transitive** if there exists a uniform lag `m : ℕ`
such that every entry of `nonhomogMatrixProd M n m` is strictly positive for every `n : ℕ`. -/
def IsTransitiveNonhomogSFT (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) : Prop :=
  ∃ m : ℕ, ∀ (n : ℕ) (a : S n) (b : S (n + m + 1)), 0 < nonhomogMatrixProd M n m a b
lemma isTransitiveNonhomogSFT_def (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) :
    IsTransitiveNonhomogSFT M =
      ∃ m : ℕ, ∀ (n : ℕ) (a : S n) (b : S (n + m + 1)), 0 < nonhomogMatrixProd M n m a b := rfl
@[simp, grind =] lemma isTransitiveNonhomogSFT_iff {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} :
    IsTransitiveNonhomogSFT M ↔
      ∃ m : ℕ, ∀ (n : ℕ) (a : S n) (b : S (n + m + 1)), 0 < nonhomogMatrixProd M n m a b := Iff.rfl

/-- The **transitivity index** of `M`, equal to the minimal `m : ℕ` with strictly positive
`nonhomogMatrixProd M n m` for all `n` when `IsTransitiveNonhomogSFT M` holds, and `0` otherwise. -/
noncomputable def nonhomogTransitivityIndex (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) : ℕ := by
  classical exact if h : IsTransitiveNonhomogSFT M then Nat.find h else 0
lemma nonhomogTransitivityIndex_def (M : ∀ n, Matrix (S n) (S (n + 1)) ℕ) :
    nonhomogTransitivityIndex M =
      (by classical exact if h : IsTransitiveNonhomogSFT M then Nat.find h else 0) := rfl

/-- Specification of `nonhomogTransitivityIndex`: when `M` is transitive, every entry of
`nonhomogMatrixProd M n (nonhomogTransitivityIndex M)` is strictly positive. -/
theorem nonhomogTransitivityIndex_spec {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ}
    (h : IsTransitiveNonhomogSFT M) (n : ℕ) (a : S n)
    (b : S (n + nonhomogTransitivityIndex M + 1)) :
    0 < nonhomogMatrixProd M n (nonhomogTransitivityIndex M) a b := by
  classical
  have heq : nonhomogTransitivityIndex M = Nat.find h := by
    rw [nonhomogTransitivityIndex_def, dite_eq_left h]
  revert b; rw [heq]; exact Nat.find_spec h n a

/-- Minimality of `nonhomogTransitivityIndex`: any uniform positivity lag `m` bounds
`nonhomogTransitivityIndex M` from above. -/
theorem nonhomogTransitivityIndex_le {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ} {m : ℕ}
    (hm : ∀ (n : ℕ) (a : S n) (b : S (n + m + 1)), 0 < nonhomogMatrixProd M n m a b) :
    nonhomogTransitivityIndex M ≤ m := by
  classical
  have h : IsTransitiveNonhomogSFT M := ⟨m, hm⟩
  rw [nonhomogTransitivityIndex_def, dite_eq_left h]; exact Nat.find_min' h hm

/-- When `M` is not transitive, `nonhomogTransitivityIndex M` evaluates to `0`. -/
theorem nonhomogTransitivityIndex_of_not {M : ∀ n, Matrix (S n) (S (n + 1)) ℕ}
    (h : ¬ IsTransitiveNonhomogSFT M) : nonhomogTransitivityIndex M = 0 := by
  classical rw [nonhomogTransitivityIndex_def, dite_eq_right h]

end ProductsAndTransitivity
end NonhomogeneousSFT

/-! ### 5. Active vs Naive Fibre Alphabets, Homeomorphism, Corollary, and Counterexamples -/

section FibreNonhomogeneousSFT

section ActiveAndNaiveFibers
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- The **active fibre alphabet** $\{x_n : x \in \Omega_y\} \subseteq A$ at time `n` over
`y : OneSidedMarkovSpace T'`. -/
def activeFiberAlphabet (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) : Set A :=
  {a : A | ∃ x ∈ oneSidedFactorFiber π hπ y, x.1 n = a}
lemma activeFiberAlphabet_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) :
    activeFiberAlphabet π hπ y n = {a : A | ∃ x ∈ oneSidedFactorFiber π hπ y, x.1 n = a} := rfl
@[simp, grind =] lemma mem_activeFiberAlphabet_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'} {n : ℕ} {a : A} :
    a ∈ activeFiberAlphabet π hπ y n ↔ ∃ x ∈ oneSidedFactorFiber π hπ y, x.1 n = a := Iff.rfl

/-- Canonical `Fintype` instance on `↥(activeFiberAlphabet π hπ y n)` over a finite alphabet `A`. -/
noncomputable scoped instance instFintypeActiveFiberAlphabet [Finite A] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') (n : ℕ) :
    Fintype ↥(activeFiberAlphabet π hπ y n) := Fintype.ofFinite _

/-- The **active fibre matrix sequence** `M_n^y` on `activeFiberAlphabet π hπ y`, with entry `1` if
`T a.1 b.1` and `0` otherwise. -/
noncomputable def activeFiberMatrixSeq (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) :
    Matrix ↥(activeFiberAlphabet π hπ y n) ↥(activeFiberAlphabet π hπ y (n + 1)) ℕ := by
  classical exact Matrix.of fun a b ↦ if T a.1 b.1 then 1 else 0
lemma activeFiberMatrixSeq_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) :
    activeFiberMatrixSeq π hπ y n =
      (by classical exact Matrix.of fun a b ↦ if T a.1 b.1 then 1 else 0) := rfl
@[simp, grind =] lemma activeFiberMatrixSeq_apply (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') (n : ℕ)
    (a : ↥(activeFiberAlphabet π hπ y n)) (b : ↥(activeFiberAlphabet π hπ y (n + 1)))
    [Decidable (T a.1 b.1)] :
    activeFiberMatrixSeq π hπ y n a b = if T a.1 b.1 then 1 else 0 := by
  rw [activeFiberMatrixSeq_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl
@[simp, grind =] lemma activeFiberMatrixSeq_eq_one_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'} {n : ℕ}
    {a : ↥(activeFiberAlphabet π hπ y n)} {b : ↥(activeFiberAlphabet π hπ y (n + 1))} :
    activeFiberMatrixSeq π hπ y n a b = 1 ↔ T a.1 b.1 := by
  classical rw [activeFiberMatrixSeq_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma activeFiberMatrixSeq_eq_zero_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'} {n : ℕ}
    {a : ↥(activeFiberAlphabet π hπ y n)} {b : ↥(activeFiberAlphabet π hπ y (n + 1))} :
    activeFiberMatrixSeq π hπ y n a b = 0 ↔ ¬ T a.1 b.1 := by
  classical rw [activeFiberMatrixSeq_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma activeFiberMatrixSeq_pos_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'} {n : ℕ}
    {a : ↥(activeFiberAlphabet π hπ y n)} {b : ↥(activeFiberAlphabet π hπ y (n + 1))} :
    0 < activeFiberMatrixSeq π hπ y n a b ↔ T a.1 b.1 := by
  classical rw [activeFiberMatrixSeq_apply]; split_ifs with h <;> simp [h]

/-- Whenever `oneSidedFactorFiber π hπ y` is nonempty, `activeFiberAlphabet π hπ y n` is nonempty
at every time `n : ℕ`. -/
theorem nonempty_activeFiberAlphabet_of_nonempty {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    (hy : (oneSidedFactorFiber π hπ y).Nonempty) (n : ℕ) :
    Nonempty ↥(activeFiberAlphabet π hπ y n) := by
  obtain ⟨x, hx⟩ := hy; exact ⟨⟨x.1 n, x, hx, rfl⟩⟩

/-- When `oneSidedFactorMap π hπ` is surjective, every active fibre alphabet is nonempty. -/
theorem nonempty_activeFiberAlphabet_of_surjective {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    (y : OneSidedMarkovSpace T') (n : ℕ) :
    Nonempty ↥(activeFiberAlphabet π hπ y n) :=
  let ⟨x, hx⟩ := hsurj y; nonempty_activeFiberAlphabet_of_nonempty ⟨x, hx⟩ n

/-- Uniform cardinality bound `|S_n^y| ≤ |A|` for every active fibre alphabet. -/
theorem card_activeFiberAlphabet_le [Fintype A] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') (n : ℕ) :
    Fintype.card ↥(activeFiberAlphabet π hπ y n) ≤ Fintype.card A :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Every active fibre matrix sequence `activeFiberMatrixSeq π hπ y` is reduced. -/
theorem isReducedNonhomogMatrixSeq_activeFiberMatrixSeq (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    IsReducedNonhomogMatrixSeq (activeFiberMatrixSeq π hπ y) := by
  refine ⟨fun n a b ↦ ?_, fun n ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩⟩
  · classical rw [activeFiberMatrixSeq_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · obtain ⟨x, hx, hxn⟩ := a.2
    exact ⟨⟨x.1 (n + 1), x, hx, rfl⟩, activeFiberMatrixSeq_eq_one_iff.mpr (hxn ▸ x.2 n)⟩
  · obtain ⟨x, hx, hxn1⟩ := b.2
    exact ⟨⟨x.1 n, x, hx, rfl⟩, activeFiberMatrixSeq_eq_one_iff.mpr (hxn1 ▸ x.2 n)⟩

/-- Canonical bijection identifying the factor fibre `oneSidedFactorFiber π hπ y` with the
non-homogeneous SFT `NonhomogSFT (activeFiberMatrixSeq π hπ y)`. -/
def oneSidedFactorFiberEquivNonhomogSFT (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    ↥(oneSidedFactorFiber π hπ y) ≃ ↥(NonhomogSFT (activeFiberMatrixSeq π hπ y)) where
  toFun x := ⟨fun n ↦ ⟨x.1.1 n, x.1, x.2, rfl⟩,
    fun n ↦ activeFiberMatrixSeq_eq_one_iff.mpr (x.1.2 n)⟩
  invFun z := ⟨⟨fun n ↦ (z.1 n).1, fun n ↦ activeFiberMatrixSeq_eq_one_iff.mp (z.2 n)⟩,
    mem_oneSidedFactorFiber_iff.mpr fun n ↦ by
      obtain ⟨x, hx, hxn⟩ := (z.1 n).2
      exact (congrArg π hxn.symm).trans (mem_oneSidedFactorFiber_iff.mp hx n)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
lemma oneSidedFactorFiberEquivNonhomogSFT_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (x : ↥(oneSidedFactorFiber π hπ y)) :
    oneSidedFactorFiberEquivNonhomogSFT π hπ y x =
      ⟨fun n ↦ ⟨x.1.1 n, x.1, x.2, rfl⟩,
        fun n ↦ activeFiberMatrixSeq_eq_one_iff.mpr (x.1.2 n)⟩ := rfl
@[simp, grind =] lemma oneSidedFactorFiberEquivNonhomogSFT_apply_coe_val (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (x : ↥(oneSidedFactorFiber π hπ y)) (n : ℕ) :
    ((oneSidedFactorFiberEquivNonhomogSFT π hπ y x).1 n).1 = x.1.1 n := rfl
@[simp, grind =] lemma oneSidedFactorFiberEquivNonhomogSFT_symm_apply_coe_val (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (z : ↥(NonhomogSFT (activeFiberMatrixSeq π hπ y))) (n : ℕ) :
    ((oneSidedFactorFiberEquivNonhomogSFT π hπ y).symm z).1.1 n = (z.1 n).1 := rfl

/-- Canonical homeomorphism identifying the topological factor fibre `oneSidedFactorFiber π hπ y`
with the subspace `NonhomogSFT (activeFiberMatrixSeq π hπ y)` of the product space
`∀ n, ↥(activeFiberAlphabet π hπ y n)`. -/
def oneSidedFactorFiberHomeomorphNonhomogSFT [TopologicalSpace A] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    ↥(oneSidedFactorFiber π hπ y) ≃ₜ ↥(NonhomogSFT (activeFiberMatrixSeq π hπ y)) where
  toEquiv := oneSidedFactorFiberEquivNonhomogSFT π hπ y
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun n ↦ Continuous.subtype_mk ?_ _) _
    exact (continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _) _
    exact continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)
lemma oneSidedFactorFiberHomeomorphNonhomogSFT_def [TopologicalSpace A] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    (oneSidedFactorFiberHomeomorphNonhomogSFT π hπ y).toEquiv =
      oneSidedFactorFiberEquivNonhomogSFT π hπ y := rfl
@[simp, grind =] lemma oneSidedFactorFiberHomeomorphNonhomogSFT_apply_coe_val [TopologicalSpace A]
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (x : ↥(oneSidedFactorFiber π hπ y)) (n : ℕ) :
    ((oneSidedFactorFiberHomeomorphNonhomogSFT π hπ y x).1 n).1 = x.1.1 n := rfl
@[simp, grind =] lemma oneSidedFactorFiberHomeomorphNonhomogSFT_symm_apply_coe_val
    [TopologicalSpace A] (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (z : ↥(NonhomogSFT (activeFiberMatrixSeq π hπ y))) (n : ℕ) :
    ((oneSidedFactorFiberHomeomorphNonhomogSFT π hπ y).symm z).1.1 n = (z.1 n).1 := rfl

/-- The **naive preimage fibre alphabet** $\pi^{-1}(y_n) \subseteq A$ at time `n`. -/
def naiveFiberAlphabet (π : A → B) (y : OneSidedMarkovSpace T') (n : ℕ) : Set A :=
  {a : A | π a = y.1 n}
lemma naiveFiberAlphabet_def (π : A → B) (y : OneSidedMarkovSpace T') (n : ℕ) :
    naiveFiberAlphabet π y n = {a : A | π a = y.1 n} := rfl
@[simp, grind =] lemma mem_naiveFiberAlphabet_iff {π : A → B} {y : OneSidedMarkovSpace T'} {n : ℕ}
    {a : A} : a ∈ naiveFiberAlphabet π y n ↔ π a = y.1 n := Iff.rfl

/-- Canonical `Fintype` instance on `↥(naiveFiberAlphabet π y n)` over a finite alphabet `A`. -/
noncomputable scoped instance instFintypeNaiveFiberAlphabet [Finite A] (π : A → B)
    (y : OneSidedMarkovSpace T') (n : ℕ) : Fintype ↥(naiveFiberAlphabet π y n) :=
  Fintype.ofFinite _

/-- Every active fibre symbol belongs to the naive preimage fibre alphabet. -/
theorem activeFiberAlphabet_subset_naiveFiberAlphabet (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') (n : ℕ) :
    activeFiberAlphabet π hπ y n ⊆ naiveFiberAlphabet π y n := by
  rintro a ⟨x, hx, rfl⟩; exact mem_oneSidedFactorFiber_iff.mp hx n

/-- The **naive fibre matrix sequence** on `naiveFiberAlphabet π y`, restricting `T` to
$\pi^{-1}(y_n) \times \pi^{-1}(y_{n+1})$. -/
noncomputable def naiveFiberMatrixSeq (T : A → A → Prop) (π : A → B) (y : OneSidedMarkovSpace T')
    (n : ℕ) : Matrix ↥(naiveFiberAlphabet π y n) ↥(naiveFiberAlphabet π y (n + 1)) ℕ := by
  classical exact Matrix.of fun a b ↦ if T a.1 b.1 then 1 else 0
lemma naiveFiberMatrixSeq_def (T : A → A → Prop) (π : A → B) (y : OneSidedMarkovSpace T') (n : ℕ) :
    naiveFiberMatrixSeq T π y n =
      (by classical exact Matrix.of fun a b ↦ if T a.1 b.1 then 1 else 0) := rfl
@[simp, grind =] lemma naiveFiberMatrixSeq_apply (T : A → A → Prop) (π : A → B)
    (y : OneSidedMarkovSpace T') (n : ℕ) (a : ↥(naiveFiberAlphabet π y n))
    (b : ↥(naiveFiberAlphabet π y (n + 1))) [Decidable (T a.1 b.1)] :
    naiveFiberMatrixSeq T π y n a b = if T a.1 b.1 then 1 else 0 := by
  rw [naiveFiberMatrixSeq_def]; simp only [Matrix.of_apply]; split_ifs <;> rfl
@[simp, grind =] lemma naiveFiberMatrixSeq_eq_one_iff {π : A → B} {y : OneSidedMarkovSpace T'}
    {n : ℕ} {a : ↥(naiveFiberAlphabet π y n)} {b : ↥(naiveFiberAlphabet π y (n + 1))} :
    naiveFiberMatrixSeq T π y n a b = 1 ↔ T a.1 b.1 := by
  classical rw [naiveFiberMatrixSeq_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma naiveFiberMatrixSeq_eq_zero_iff {π : A → B} {y : OneSidedMarkovSpace T'}
    {n : ℕ} {a : ↥(naiveFiberAlphabet π y n)} {b : ↥(naiveFiberAlphabet π y (n + 1))} :
    naiveFiberMatrixSeq T π y n a b = 0 ↔ ¬ T a.1 b.1 := by
  classical rw [naiveFiberMatrixSeq_apply]; split_ifs with h <;> simp [h]

/-- Whenever `naiveFiberMatrixSeq T π y` is reduced, the active fibre alphabet coincides with the
naive preimage alphabet $\pi^{-1}(y_n)$ at every time `n : ℕ`. -/
theorem activeFiberAlphabet_eq_naiveFiberAlphabet_of_isReduced {π : A → B}
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'}
    (hred : IsReducedNonhomogMatrixSeq (naiveFiberMatrixSeq T π y)) (n : ℕ) :
    activeFiberAlphabet π hπ y n = naiveFiberAlphabet π y n := by
  refine Set.Subset.antisymm (activeFiberAlphabet_subset_naiveFiberAlphabet π hπ y n)
    fun a₀ ha₀ ↦ ?_
  have hbwd : ∀ (m : ℕ) (a : ↥(naiveFiberAlphabet π y m)),
      ∃ w : Fin (m + 1) → A, IsMarkovWord T w ∧ (∀ j : Fin (m + 1), π (w j) = y.1 j.1) ∧
        w (Fin.last m) = a.1 := by
    intro m; induction m with
    | zero =>
      exact fun a ↦ ⟨fun _ ↦ a.1, fun j ↦ Fin.elim0 j,
        fun j ↦ by rw [Nat.lt_one_iff.mp j.2]; exact a.2, rfl⟩
    | succ m ih =>
      intro b; obtain ⟨a, hab⟩ := (hred.2 m).2 b
      obtain ⟨w₀, hw₀, hπw₀, hlast₀⟩ := ih a
      let w : Fin (m + 2) → A := fun j ↦ if h : j.1 < m + 1 then w₀ ⟨j.1, h⟩ else b.1
      refine ⟨w, fun j ↦ ?_, fun j ↦ ?_, dite_eq_right (lt_irrefl _)⟩
      · dsimp only [w]; rw [Fin.val_castSucc, Fin.val_succ]; by_cases hj : j.1 < m
        · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact hw₀ ⟨j.1, hj⟩
        · rw [dite_eq_left (by omega), dite_eq_right (by omega),
            show (⟨j.1, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by dsimp; omega), hlast₀]
          exact naiveFiberMatrixSeq_eq_one_iff.mp hab
      · dsimp only [w]; by_cases hj : j.1 < m + 1
        · rw [dite_eq_left hj]; exact hπw₀ ⟨j.1, hj⟩
        · rw [dite_eq_right hj, show j.1 = m + 1 by omega]; exact b.2
  obtain ⟨w, hw, hπw, hwlast⟩ := hbwd n ⟨a₀, ha₀⟩
  let fwd : ∀ k : ℕ, ↥(naiveFiberAlphabet π y (n + k)) := fun k ↦
    @Nat.rec (fun k ↦ ↥(naiveFiberAlphabet π y (n + k))) ⟨a₀, ha₀⟩
      (fun k c ↦ ((hred.2 (n + k)).1 c).choose) k
  have hfwd_step : ∀ k : ℕ, T (fwd k).1 (fwd (k + 1)).1 := fun k ↦
    naiveFiberMatrixSeq_eq_one_iff.mp ((hred.2 (n + k)).1 (fwd k)).choose_spec
  let xSeq : ℕ → A := fun r ↦ if h : r < n + 1 then w ⟨r, h⟩ else (fwd (r - n)).1
  refine ⟨⟨xSeq, fun r ↦ ?_⟩, mem_oneSidedFactorFiber_iff.mpr fun r ↦ ?_,
    (dite_eq_left (Nat.lt_succ_self n)).trans hwlast⟩
  · dsimp only [xSeq]; by_cases hr : r < n
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; exact hw ⟨r, hr⟩
    · by_cases hrn : r = n
      · subst r
        rw [dite_eq_left (Nat.lt_succ_self n), dite_eq_right (by omega),
          show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hwlast,
          show n + 1 - n = 1 by omega]
        exact hfwd_step 0
      · rw [dite_eq_right (by omega), dite_eq_right (by omega),
          show r + 1 - n = (r - n) + 1 by omega]
        exact hfwd_step (r - n)
  · dsimp only [xSeq]; by_cases hr : r < n + 1
    · rw [dite_eq_left hr]; exact hπw ⟨r, hr⟩
    · rw [dite_eq_right hr, (fwd (r - n)).2]; exact congrArg y.1 (by omega)

end ActiveAndNaiveFibers

section CorollaryAndUniformIndex
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- **Uniform Fibre Transitivity Bound**: over a finite source alphabet `A`, if
`oneSidedFactorMap π hπ` is fibre mixing, then there exists a single lag `m : ℕ` independent of
`y` and `n` such that every entry of `nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) n m` is
strictly positive, and consequently `nonhomogTransitivityIndex (activeFiberMatrixSeq π hπ y) ≤ m`
for all `y`. -/
theorem exists_uniform_nonhomogTransitivityIndex_le [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} (hmix : IsFibreMixing π hπ) :
    ∃ m : ℕ, (∀ (y : OneSidedMarkovSpace T') (n : ℕ)
        (a : ↥(activeFiberAlphabet π hπ y n)) (b : ↥(activeFiberAlphabet π hπ y (n + m + 1))),
        0 < nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) n m a b) ∧
      ∀ y : OneSidedMarkovSpace T',
        nonhomogTransitivityIndex (activeFiberMatrixSeq π hπ y) ≤ m := by
  obtain ⟨k, hk1, hk⟩ := hmix.isSubPositive.exists_ge 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hprod : ∀ (y : OneSidedMarkovSpace T') (n : ℕ)
      (a : ↥(activeFiberAlphabet π hπ y n)) (b : ↥(activeFiberAlphabet π hπ y (n + m + 1))),
      0 < nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) n m a b := by
    intro y n a b; obtain ⟨x, hx, hxn⟩ := a.2; obtain ⟨x', hx', hxn'⟩ := b.2
    obtain ⟨cw, hcw, hπc, hc0, hclast⟩ := hk
      (fun i ↦ y.1 (n + i.1)) (isAllowedWord_shift_slice y n (m + 2))
      (fun i ↦ x.1 (n + i.1)) (fun i ↦ x'.1 (n + i.1))
      (isAllowedWord_shift_slice x n (m + 2)) (isAllowedWord_shift_slice x' n (m + 2))
      (fun i ↦ mem_oneSidedFactorFiber_iff.mp hx (n + i.1))
      (fun i ↦ mem_oneSidedFactorFiber_iff.mp hx' (n + i.1))
    have hc0' : cw 0 = x.1 n := by simpa using hc0
    have hclast' : cw (Fin.last (m + 1)) = x'.1 (n + (m + 1)) := by simpa using hclast
    let xHat := spliceWordOneSided x x' n cw hcw.isMarkovWord hc0' hclast'
    have hxHat : xHat ∈ oneSidedFactorFiber π hπ y :=
      spliceWordOneSided_mem_oneSidedFactorFiber hx hx' n cw hcw.isMarkovWord hc0' hclast' hπc
    rw [nonhomogMatrixProd_pos_iff_exists_path]
    refine ⟨fun j ↦ ⟨xHat.1 (n + j.1), xHat, hxHat, rfl⟩, Subtype.ext ?_, Subtype.ext ?_,
      fun j ↦ activeFiberMatrixSeq_pos_iff.mpr (xHat.2 (n + j.1))⟩
    · change (spliceWordOneSided x x' n cw hcw.isMarkovWord hc0' hclast').1 n = a.1
      rw [spliceWordOneSided_val_le x x' n cw hcw.isMarkovWord hc0' hclast' le_rfl, hxn]
    · change (spliceWordOneSided x x' n cw hcw.isMarkovWord hc0' hclast').1 (n + m + 1) = b.1
      exact (spliceWordOneSided_val_tail x x' n cw hcw.isMarkovWord hc0' hclast' 0).trans hxn'
  exact ⟨m, hprod, fun y ↦ nonhomogTransitivityIndex_le (hprod y)⟩

/-- Positive entry in `nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) n m` between `x.1 n` and
`x'.1 (n + m + 1)` yields a spliced fibre point agreeing with `x` up to `n` and with `x'` from
`n + (m + 1)` onwards. -/
theorem exists_mem_oneSidedFactorFiber_of_nonhomogMatrixProd_pos [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {x x' : OneSidedMarkovSpace T} (hx : x ∈ oneSidedFactorFiber π hπ y)
    (hx' : x' ∈ oneSidedFactorFiber π hπ y) (n m : ℕ)
    (hpos : 0 < nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) n m
      ⟨x.1 n, x, hx, rfl⟩ ⟨x'.1 (n + m + 1), x', hx', rfl⟩) :
    ∃ xHat ∈ oneSidedFactorFiber π hπ y,
      (∀ i ≤ n, xHat.1 i = x.1 i) ∧ ∀ j, xHat.1 (n + (m + 1) + j) = x'.1 (n + (m + 1) + j) := by
  obtain ⟨p, hp0, hplast, hpstep⟩ :=
    (nonhomogMatrixProd_pos_iff_exists_path (activeFiberMatrixSeq π hπ y) n m _ _).mp hpos
  let cw : Fin (m + 2) → A := fun j ↦ (p j).1
  have hcw : IsMarkovWord T cw := fun j ↦ activeFiberMatrixSeq_pos_iff.mp (hpstep j)
  have hc0 : cw 0 = x.1 n := by
    have h0eq : (0 : Fin (m + 2)) = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext (Fin.val_zero _)
    exact (congrArg (fun j ↦ (p j).1) h0eq).trans (congrArg Subtype.val hp0)
  have hclast : cw (Fin.last (m + 1)) = x'.1 (n + (m + 1)) := congrArg Subtype.val hplast
  have hπc : ∀ i : Fin (m + 2), π (cw i) = y.1 (n + i.1) := fun i ↦ by
    obtain ⟨z, hz, hzn⟩ := (p i).2
    exact (congrArg π hzn.symm).trans (mem_oneSidedFactorFiber_iff.mp hz (n + i.1))
  exact ⟨spliceWordOneSided x x' n cw hcw hc0 hclast,
    spliceWordOneSided_mem_oneSidedFactorFiber hx hx' n cw hcw hc0 hclast hπc,
    fun i hi ↦ spliceWordOneSided_val_le x x' n cw hcw hc0 hclast hi,
    spliceWordOneSided_val_tail x x' n cw hcw hc0 hclast⟩

/-- **Fibre Mixing vs Transitive Non-Homogeneous Fibre SFTs**: over a finite source alphabet `A`,
`oneSidedFactorMap π hπ` is fibre mixing if and only if for every `y : OneSidedMarkovSpace T'`,
`activeFiberMatrixSeq π hπ y` is transitive. -/
theorem isFibreMixing_iff_forall_isTransitiveNonhomogSFT [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} :
    IsFibreMixing π hπ ↔
      ∀ y : OneSidedMarkovSpace T', IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y) := by
  refine ⟨fun hmix ↦ ?_, fun htrans y x x' hx hx' n ↦ ?_⟩
  · obtain ⟨m, hm, -⟩ := exists_uniform_nonhomogTransitivityIndex_le hmix; exact fun y ↦ ⟨m, hm y⟩
  · obtain ⟨m, hm⟩ := htrans y
    exact ⟨m + 1, exists_mem_oneSidedFactorFiber_of_nonhomogMatrixProd_pos hx hx' n m (hm n _ _)⟩

/-- For a surjective `1`-block factor map on a finite source alphabet `A`, fibre mixing is
equivalent to every fibre having nonempty alphabets, reduced transition matrices, and transitive
non-homogeneous SFT dynamics. -/
theorem isFibreMixing_iff_forall_nonempty_reduced_transitive_of_surjective [Finite A] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    IsFibreMixing π hπ ↔
      ∀ y : OneSidedMarkovSpace T',
        (∀ n : ℕ, Nonempty ↥(activeFiberAlphabet π hπ y n)) ∧
          IsReducedNonhomogMatrixSeq (activeFiberMatrixSeq π hπ y) ∧
          IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y) := by
  rw [isFibreMixing_iff_forall_isTransitiveNonhomogSFT]
  exact forall_congr' fun y ↦ ⟨fun htr ↦ ⟨nonempty_activeFiberAlphabet_of_surjective hsurj y,
    isReducedNonhomogMatrixSeq_activeFiberMatrixSeq π hπ y, htr⟩, fun h ↦ h.2.2⟩

end CorollaryAndUniformIndex

section CounterexamplesAndWitnesses

/-- Mixing `3`-state transition relation forbidding only `1 → 2`, separating active fibre alphabets
from naive preimage alphabets $\pi^{-1}(y_n)$. -/
def ErratumFiberRel (i j : Fin 3) : Prop := ¬ (i = 1 ∧ j = 2)
lemma erratumFiberRel_def (i j : Fin 3) : ErratumFiberRel i j = ¬ (i = 1 ∧ j = 2) := rfl
@[simp, grind =] lemma erratumFiberRel_iff {i j : Fin 3} :
    ErratumFiberRel i j ↔ ¬ (i = 1 ∧ j = 2) := Iff.rfl

/-- Symbol coding `0, 1 ↦ 0` and `2 ↦ 1` from `Fin 3` onto `Fin 2`. -/
def erratumFiberProj (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
lemma erratumFiberProj_def (i : Fin 3) : erratumFiberProj i = if i = 2 then 1 else 0 := rfl
@[simp, grind =] lemma erratumFiberProj_apply (i : Fin 3) :
    erratumFiberProj i = if i = 2 then 1 else 0 := rfl

/-- Base configuration $y = 0 1^\infty \in \{0, 1\}^{\mathbb{N}}$ witnessing an all-zero row in the
naive fibre matrix at time `0`. -/
def erratumBasePoint : OneSidedMarkovSpace (FullRel (Fin 2)) :=
  ⟨fun n ↦ if n = 0 then 0 else 1, fun _ ↦ trivial⟩
lemma erratumBasePoint_def :
    erratumBasePoint = ⟨fun n ↦ if n = 0 then 0 else 1, fun _ ↦ trivial⟩ := rfl
@[simp, grind =] lemma erratumBasePoint_val_apply (n : ℕ) :
    erratumBasePoint.1 n = if n = 0 then 0 else 1 := rfl

private lemma isPrimitive_transitionMatrix_erratumFiberRel :
    (Matrix.transitionMatrix ℝ ErratumFiberRel).IsPrimitive := by
  refine ⟨Matrix.transitionMatrix_nonneg ℝ ErratumFiberRel, 2, by norm_num, fun i j ↦ ?_⟩
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (Matrix.transitionMatrix_nonneg ℝ _ i l)
    (Matrix.transitionMatrix_nonneg ℝ _ l j)) ⟨0, Finset.mem_univ 0, mul_pos ?_ ?_⟩
  · rw [Matrix.transitionMatrix_apply_of ℝ (by rintro ⟨-, h⟩; exact absurd h (by decide))]
    exact zero_lt_one
  · rw [Matrix.transitionMatrix_apply_of ℝ (by rintro ⟨h, -⟩; exact absurd h (by decide))]
    exact zero_lt_one

private lemma isSubPositiveAt_two_erratumFiberProj :
    IsSubPositiveAt ErratumFiberRel (FullRel (Fin 2)) 2 erratumFiberProj := by
  intro yw _ aw bw haw _ hπa hπb
  let mid : Fin 3 := if yw 1 = 0 then 0 else 2
  let cw : Fin 3 → Fin 3 := fun i ↦ if i = 0 then aw 0 else if i = 1 then mid else bw 2
  refine ⟨cw, (isAllowedWord_iff_isMarkovWord_of_isIrreducible
      isPrimitive_transitionMatrix_erratumFiberRel.isIrreducible).mpr fun j ↦ ?_,
    fun i ↦ ?_, rfl, rfl⟩
  · fin_cases j
    · change ErratumFiberRel (aw 0) mid
      by_cases hy1 : yw 1 = 0
      · rw [show mid = 0 from ite_eq_left hy1, erratumFiberRel_iff]
        rintro ⟨-, h02⟩; exact absurd h02 (by decide)
      · have haw1 : aw 1 = 2 := by
          have h := hπa 1; rw [erratumFiberProj_apply] at h
          by_cases ha2 : aw 1 = 2
          · exact ha2
          · rw [ite_eq_right ha2] at h; exact absurd h.symm hy1
        rw [show mid = 2 from ite_eq_right hy1, ← haw1]; exact haw.isMarkovWord 0
    · change ErratumFiberRel mid (bw 2); rw [erratumFiberRel_iff]
      rintro ⟨hm1, -⟩; dsimp only [mid] at hm1; split_ifs at hm1 <;> exact absurd hm1 (by decide)
  · fin_cases i
    · exact hπa 0
    · change erratumFiberProj mid = yw 1
      dsimp only [mid]; rw [erratumFiberProj_apply]; generalize yw 1 = b; fin_cases b <;> decide
    · exact hπb 2

/-- **Counterexample refuting naive preimage fibre reducedness and transitivity**: on the mixing SFT
`ErratumFiberRel` factoring surjectively onto `FullRel (Fin 2)` via `erratumFiberProj`, the factor
map is fibre mixing, yet over `erratumBasePoint` ($0 1^\infty$) the naive fibre matrix sequence has
an identically zero row at `n = 0`, failing both `IsReducedNonhomogMatrixSeq` and
`IsTransitiveNonhomogSFT` while `activeFiberMatrixSeq` is both reduced and transitive. -/
theorem exists_mixing_isFibreMixing_naiveFiberMatrixSeq_not_reduced :
    let hπ : ∀ a a', ErratumFiberRel a a' →
      FullRel (Fin 2) (erratumFiberProj a) (erratumFiberProj a') := fun _ _ _ ↦ trivial
    (Matrix.transitionMatrix ℝ ErratumFiberRel).IsPrimitive ∧
      (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive ∧
      Function.Surjective (oneSidedFactorMap erratumFiberProj hπ) ∧
      IsFibreMixing erratumFiberProj hπ ∧
      ¬ IsReducedNonhomogMatrixSeq
        (naiveFiberMatrixSeq ErratumFiberRel erratumFiberProj erratumBasePoint) ∧
      ¬ IsTransitiveNonhomogSFT
        (naiveFiberMatrixSeq ErratumFiberRel erratumFiberProj erratumBasePoint) ∧
      IsTransitiveNonhomogSFT
        (activeFiberMatrixSeq erratumFiberProj hπ erratumBasePoint) := by
  intro hπ
  have hmix : IsFibreMixing erratumFiberProj hπ :=
    IsSubPositive.isFibreMixing ⟨2, isSubPositiveAt_two_erratumFiberProj⟩
  let a₁ : ↥(naiveFiberAlphabet erratumFiberProj erratumBasePoint 0) := ⟨1, rfl⟩
  have hrow0 : ∀ b : ↥(naiveFiberAlphabet erratumFiberProj erratumBasePoint 1),
      naiveFiberMatrixSeq ErratumFiberRel erratumFiberProj erratumBasePoint 0 a₁ b = 0 := by
    rintro ⟨bval, hb⟩
    rw [mem_naiveFiberAlphabet_iff, erratumFiberProj_apply, erratumBasePoint_val_apply] at hb
    have hb2 : bval = 2 := by fin_cases bval <;> simp at hb ⊢
    subst hb2; exact naiveFiberMatrixSeq_eq_zero_iff.mpr (not_not.mpr ⟨rfl, rfl⟩)
  refine ⟨isPrimitive_transitionMatrix_erratumFiberRel, isPrimitive_transitionMatrix_fullRel,
    fun y ↦ ?_, hmix, fun hred ↦ ?_, fun ⟨m, hm⟩ ↦ ?_,
    isFibreMixing_iff_forall_isTransitiveNonhomogSFT.mp hmix erratumBasePoint⟩
  · refine ⟨⟨fun n ↦ if y.1 n = 0 then 0 else 2, fun n ↦ ?_⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    · rw [erratumFiberRel_iff]; rintro ⟨h1, -⟩
      dsimp only at h1; split_ifs at h1 <;> exact absurd h1 (by decide)
    · rw [oneSidedFactorMap_val_apply, erratumFiberProj_apply]
      change (if (if y.1 n = 0 then (0 : Fin 3) else 2) = 2 then (1 : Fin 2) else 0) = y.1 n
      generalize y.1 n = b; fin_cases b <;> decide
  · obtain ⟨b, hb⟩ := (hred.2 0).1 a₁; exact absurd (hrow0 b ▸ hb) zero_ne_one
  · have hprod0 : ∀ (k : ℕ)
        (b : ↥(naiveFiberAlphabet erratumFiberProj erratumBasePoint (0 + k + 1))),
        nonhomogMatrixProd
          (naiveFiberMatrixSeq ErratumFiberRel erratumFiberProj erratumBasePoint) 0 k a₁ b = 0 := by
      intro k; induction k with
      | zero => exact hrow0
      | succ k ih =>
        intro b; rw [nonhomogMatrixProd_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ ↦ by rw [ih c, zero_mul]
    have hb_mem : (2 : Fin 3) ∈
        naiveFiberAlphabet erratumFiberProj erratumBasePoint (0 + m + 1) := by
      simp [mem_naiveFiberAlphabet_iff]
    exact lt_irrefl 0 (hprod0 m ⟨2, hb_mem⟩ ▸ hm 0 a₁ ⟨2, hb_mem⟩)

/-- Mixing `4`-state transition relation forbidding `0 ↔ 2`, whose projection onto `FullRel (Fin 2)`
via `0, 2 ↦ 0` and `1, 3 ↦ 1` has disconnected `0^\infty`-fibre `{0^\infty, 2^\infty}`. -/
def DisjointZeroFiberRel (i j : Fin 4) : Prop := ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
lemma disjointZeroFiberRel_def (i j : Fin 4) :
    DisjointZeroFiberRel i j = ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) := rfl
@[simp, grind =] lemma disjointZeroFiberRel_iff {i j : Fin 4} :
    DisjointZeroFiberRel i j ↔ ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)) := Iff.rfl

/-- Symbol coding `0, 2 ↦ 0` and `1, 3 ↦ 1` from `Fin 4` onto `Fin 2`. -/
def disjointZeroFiberProj (i : Fin 4) : Fin 2 := if i = 0 ∨ i = 2 then 0 else 1
lemma disjointZeroFiberProj_def (i : Fin 4) :
    disjointZeroFiberProj i = if i = 0 ∨ i = 2 then 0 else 1 := rfl
@[simp, grind =] lemma disjointZeroFiberProj_apply (i : Fin 4) :
    disjointZeroFiberProj i = if i = 0 ∨ i = 2 then 0 else 1 := rfl

/-- **Nontrivial negative witness**: a surjective `1`-block factor map between mixing SFTs over
nontrivial finite alphabets (`Fin 4 → Fin 2`) whose fibre over $0^\infty$ is reduced yet fails
`IsFibreMixing`, `IsSubPositive`, and `IsTransitiveNonhomogSFT`. -/
theorem exists_mixing_surjective_not_isFibreMixing :
    let hπ : ∀ a a', DisjointZeroFiberRel a a' →
      FullRel (Fin 2) (disjointZeroFiberProj a) (disjointZeroFiberProj a') := fun _ _ _ ↦ trivial
    (Matrix.transitionMatrix ℝ DisjointZeroFiberRel).IsPrimitive ∧
      (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive ∧
      Function.Surjective (oneSidedFactorMap disjointZeroFiberProj hπ) ∧
      IsReducedNonhomogMatrixSeq (activeFiberMatrixSeq disjointZeroFiberProj hπ
        (constOneSidedFull (0 : Fin 2))) ∧
      ¬ IsFibreMixing disjointZeroFiberProj hπ ∧
      ¬ IsSubPositive DisjointZeroFiberRel (FullRel (Fin 2)) disjointZeroFiberProj ∧
      ¬ IsTransitiveNonhomogSFT (activeFiberMatrixSeq disjointZeroFiberProj hπ
        (constOneSidedFull (0 : Fin 2))) := by
  intro hπ
  have hprim : (Matrix.transitionMatrix ℝ DisjointZeroFiberRel).IsPrimitive := by
    refine ⟨Matrix.transitionMatrix_nonneg ℝ DisjointZeroFiberRel, 2, by norm_num, fun i j ↦ ?_⟩
    rw [sq, Matrix.mul_apply]
    refine Finset.sum_pos' (fun l _ ↦ mul_nonneg (Matrix.transitionMatrix_nonneg ℝ _ i l)
      (Matrix.transitionMatrix_nonneg ℝ _ l j)) ⟨1, Finset.mem_univ 1, mul_pos ?_ ?_⟩
    · rw [Matrix.transitionMatrix_apply_of ℝ (by
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd h (by decide))]
      exact zero_lt_one
    · rw [Matrix.transitionMatrix_apply_of ℝ (by
        rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide))]
      exact zero_lt_one
  let y₀ := constOneSidedFull (0 : Fin 2)
  let x₀ : OneSidedMarkovSpace DisjointZeroFiberRel :=
    ⟨fun _ ↦ 0, fun _ ↦ by dsimp; rw [disjointZeroFiberRel_iff]; decide⟩
  let x₂ : OneSidedMarkovSpace DisjointZeroFiberRel :=
    ⟨fun _ ↦ 2, fun _ ↦ by dsimp; rw [disjointZeroFiberRel_iff]; decide⟩
  have hx₀ : x₀ ∈ oneSidedFactorFiber disjointZeroFiberProj hπ y₀ :=
    mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
  have hx₂ : x₂ ∈ oneSidedFactorFiber disjointZeroFiberProj hπ y₀ :=
    mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
  have hconst0 : ∀ z ∈ oneSidedFactorFiber disjointZeroFiberProj hπ y₀,
      z.1 0 = 0 → ∀ k : ℕ, z.1 k = 0 := by
    intro z hz hz0 k; induction k with
    | zero => exact hz0
    | succ k ih =>
      have hproj := mem_oneSidedFactorFiber_iff.mp hz (k + 1)
      rw [disjointZeroFiberProj_apply, constOneSidedFull_val_apply] at hproj
      have h02 : z.1 (k + 1) = 0 ∨ z.1 (k + 1) = 2 := by
        by_contra hne; rw [ite_eq_right hne] at hproj; exact absurd hproj.symm Fin.zero_ne_one
      rcases h02 with h0 | h2
      · exact h0
      · exact False.elim (z.2 k (Or.inl ⟨ih, h2⟩))
  have hnot_mix : ¬ IsFibreMixing disjointZeroFiberProj hπ := by
    intro hmix; obtain ⟨m, xHat, hxHat, h0, htail⟩ := hmix y₀ x₀ x₂ hx₀ hx₂ 0
    have hm0 : xHat.1 m = 0 := hconst0 xHat hxHat (h0 0 le_rfl) m
    have hm2 : xHat.1 m = 2 := by simpa using htail 0
    exact absurd (hm0.symm.trans hm2) (by decide)
  refine ⟨hprim, isPrimitive_transitionMatrix_fullRel, fun y ↦ ?_,
    isReducedNonhomogMatrixSeq_activeFiberMatrixSeq disjointZeroFiberProj hπ y₀,
    hnot_mix, mt IsSubPositive.isFibreMixing hnot_mix, fun ⟨m, hm⟩ ↦ ?_⟩
  · refine ⟨⟨fun n ↦ if y.1 n = 0 then 0 else 1, fun n ↦ ?_⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    · rw [disjointZeroFiberRel_iff]
      rintro (⟨-, h2⟩ | ⟨h2, -⟩) <;>
        (dsimp only at h2; split_ifs at h2 <;> exact absurd h2 (by decide))
    · rw [oneSidedFactorMap_val_apply, disjointZeroFiberProj_apply]
      change (if (if y.1 n = 0 then (0 : Fin 4) else 1) = 0 ∨
        (if y.1 n = 0 then (0 : Fin 4) else 1) = 2 then (0 : Fin 2) else 1) = y.1 n
      generalize y.1 n = b; fin_cases b <;> decide
  · obtain ⟨xHat, hxHat, h0, htail⟩ :=
      exists_mem_oneSidedFactorFiber_of_nonhomogMatrixProd_pos hx₀ hx₂ 0 m (hm 0 _ _)
    have hm0 : xHat.1 (m + 1) = 0 := hconst0 xHat hxHat (h0 0 le_rfl) (m + 1)
    have hm2 : xHat.1 (m + 1) = 2 := by simpa using htail 0
    exact absurd (hm0.symm.trans hm2) (by decide)

end CounterexamplesAndWitnesses
end FibreNonhomogeneousSFT

end Dynamics

end Papers.arxiv_2101_00608
