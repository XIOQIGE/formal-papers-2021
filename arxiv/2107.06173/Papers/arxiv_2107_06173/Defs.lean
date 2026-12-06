module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for NPM Signal Representations, CCPS, CCPT, and OCCPT

Core index sets, Nested Periodic Matrix (NPM) structure, DFT and Ramanujan Period Transform (RPT)
blocks, Complex Conjugate Subspaces (CCS), Complex Conjugate Pair Sums (`ccps1` and `ccps2`),
transformation matrices (`ccpt1Matrix`, `ccpt2Matrix`, `occptMatrix`), OCCPT synthesis/analysis
pairs, frequency-reinterpreted OCCPT pairs, and overcomplete dictionary matrices.

## Main declarations

* `Papers.arxiv_2107_06173.coprimeSet`, `strictCoprimeHalfSet`, `upperCoprimeHalfSet`,
  `ccpsIndexSet`: coprime frequency index sets $U_L$, $\hat{U}_L$, $\tilde{U}_L$, and the
  extended CCPS index set.
* `Papers.arxiv_2107_06173.divisorIndexEquiv`, `assembleNPM`, `IsNestedPeriodicMatrix`:
  canonical ordered divisor-totient index equivalence and Nested Periodic Matrix predicate.
* `Papers.arxiv_2107_06173.dftAtom`, `dftSynthMatrix`, `dftAnalysis`, `ramanujanSeq`,
  `ccsSubspace`: DFT synthesis/analysis primitives, Ramanujan sums, and Complex Conjugate
  Subspaces $v_{p,k}$.
* `Papers.arxiv_2107_06173.ccpsScale`, `ccps1`, `ccps2`: Complex Conjugate Pair Sums of type 1
  and type 2 and their normalization scale $M$.
* `Papers.arxiv_2107_06173.dftNPMMatrix`, `rptMatrix`, `ccpt1Matrix`, `ccpt2Matrix`,
  `occptMatrix`: the $N \times N$ matrices $\mathbf{A}$ (divisor-ordered), $\mathbf{B}$,
  $\mathbf{C}$, $\mathbf{D}$, and $\mathbf{E}$.
* `Papers.arxiv_2107_06173.occptCoeff0`, `occptCoeff1`, `occptSynth`, `circConv`: algebraic
  $N$-point OCCPT synthesis/analysis pair and circular convolution.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`):
  Section I-B notations (lines 266–284), Definition 1 `` (lines 288–305), Section III
  ``, ``, ``, `` (lines 325–412), Section IV
  ``, `` (lines 421–468), Section V ``,
  `` (lines 569–682), and Section VI ``, ``,
  `` (lines 778–1000).

## Formalization Notes

See `README.md#formalization-notes` for boundary-divisor ($p_i \in \{1, 2\}$) notes on the
algebraic OCCPT sum (`` / ``) and the $p_i = 4$
orthogonality case of $\mathbf{C}$ and $\mathbf{D}$.
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate

/-! ### Section I-B: Coprime index sets and divisor-totient equivalences -/

/-- The coprime residue set $U_L = \{k \in \mathbb{N} \mid 1 \le k \le L,\ \gcd(k, L) = 1\}$. -/
def coprimeSet (L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter (Nat.Coprime · L)

theorem coprimeSet_def (L : ℕ) :
    coprimeSet L = (Finset.Icc 1 L).filter (Nat.Coprime · L) := by
  rfl

@[simp]
theorem mem_coprimeSet_iff {L k : ℕ} :
    k ∈ coprimeSet L ↔ (1 ≤ k ∧ k ≤ L) ∧ Nat.Coprime k L := by
  simp [coprimeSet]

/-- Cardinality of $U_L$ equals Euler's totient $\varphi(L)$ for $L \ge 1$. -/
theorem card_coprimeSet {L : ℕ} (hL : 1 ≤ L) : (coprimeSet L).card = L.totient := by
  rcases eq_or_lt_of_le hL with rfl | hL2
  · decide
  · rw [Nat.totient_eq_card_coprime, coprimeSet]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hkL⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hkL ?_, hcop.symm⟩
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨hkL, hcop⟩
      refine ⟨⟨?_, le_of_lt hkL⟩, hcop.symm⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [Nat.coprime_zero_right] at hcop
        omega
      · exact hkpos

/-- The strict lower half coprime set
$\hat{U}_L = \{k \in \mathbb{N} \mid 1 \le k \le \lfloor L / 2 \rfloor,\ \gcd(k, L) = 1\}$
for $L > 2$, and $\emptyset$ for $L \le 2$. -/
def strictCoprimeHalfSet (L : ℕ) : Finset ℕ :=
  if 2 < L then (Finset.Icc 1 (L / 2)).filter (Nat.Coprime · L) else ∅

theorem strictCoprimeHalfSet_def (L : ℕ) :
    strictCoprimeHalfSet L =
      if 2 < L then (Finset.Icc 1 (L / 2)).filter (Nat.Coprime · L) else ∅ := by
  rfl

@[simp]
theorem mem_strictCoprimeHalfSet_iff {L k : ℕ} :
    k ∈ strictCoprimeHalfSet L ↔ 2 < L ∧ (1 ≤ k ∧ k ≤ L / 2) ∧ Nat.Coprime k L := by
  by_cases h : 2 < L <;> simp [strictCoprimeHalfSet, h]

/-- The upper half coprime set $\tilde{U}_L = U_L \setminus \hat{U}_L$. -/
def upperCoprimeHalfSet (L : ℕ) : Finset ℕ :=
  coprimeSet L \ strictCoprimeHalfSet L

theorem upperCoprimeHalfSet_def (L : ℕ) :
    upperCoprimeHalfSet L = coprimeSet L \ strictCoprimeHalfSet L := by
  rfl

@[simp]
theorem mem_upperCoprimeHalfSet_iff {L k : ℕ} :
    k ∈ upperCoprimeHalfSet L ↔ k ∈ coprimeSet L ∧ k ∉ strictCoprimeHalfSet L := by
  simp [upperCoprimeHalfSet]

/-- For $L \ge 3$, $U_L$ has size $2 \cdot |\hat{U}_L|$, so $|\hat{U}_L| = \varphi(L) / 2$. -/
theorem two_mul_card_strictCoprimeHalfSet {L : ℕ} (hL : 3 ≤ L) :
    2 * (strictCoprimeHalfSet L).card = L.totient := by
  have hL2 : 2 < L := by omega
  have hsub : strictCoprimeHalfSet L ⊆ coprimeSet L := by
    intro k hk
    rw [mem_strictCoprimeHalfSet_iff] at hk
    rw [mem_coprimeSet_iff]
    exact ⟨⟨hk.2.1.1, le_trans hk.2.1.2 (Nat.div_le_self L 2)⟩, hk.2.2⟩
  have hbij : (upperCoprimeHalfSet L).card = (strictCoprimeHalfSet L).card := by
    refine Finset.card_bij (fun k _ ↦ L - k) ?_ ?_ ?_
    · intro k hk
      rw [mem_upperCoprimeHalfSet_iff, mem_coprimeSet_iff, mem_strictCoprimeHalfSet_iff] at hk
      rcases hk with ⟨⟨⟨hk1, hkL⟩, hcop⟩, hnot⟩
      have hk_ne_L : k < L := by
        refine lt_of_le_of_ne hkL ?_
        rintro rfl
        rw [Nat.coprime_self] at hcop
        omega
      have hk_gt : L / 2 < k := by
        by_contra hle
        exact hnot ⟨hL2, ⟨hk1, Nat.le_of_not_lt hle⟩, hcop⟩
      have hcop' : Nat.Coprime (L - k) L :=
        (Nat.coprime_self_sub_left (le_of_lt hk_ne_L)).mpr hcop
      rw [mem_strictCoprimeHalfSet_iff]
      refine ⟨hL2, ⟨by omega, ?_⟩, hcop'⟩
      by_cases hmid : L = 2 * (L - k)
      · exfalso
        have hdvd : L - k ∣ L := ⟨2, by omega⟩
        have h1 : L - k = 1 := Nat.eq_one_of_dvd_coprimes hcop' dvd_rfl hdvd
        omega
      · omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [mem_upperCoprimeHalfSet_iff, mem_coprimeSet_iff] at hk₁ hk₂
      have h1 : k₁ ≤ L := hk₁.1.1.2
      have h2 : k₂ ≤ L := hk₂.1.1.2
      omega
    · intro k hk
      rw [mem_strictCoprimeHalfSet_iff] at hk
      rcases hk with ⟨_, ⟨hk1, hk2⟩, hcop⟩
      have hk_lt_half : 2 * k < L := by
        by_cases heq : 2 * k = L
        · exfalso
          have hdvd : k ∣ L := ⟨2, by omega⟩
          have h1 : k = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
          omega
        · omega
      refine ⟨L - k, ?_, by omega⟩
      rw [mem_upperCoprimeHalfSet_iff, mem_coprimeSet_iff, mem_strictCoprimeHalfSet_iff]
      have hcop' : Nat.Coprime (L - k) L :=
        (Nat.coprime_self_sub_left (by omega)).mpr hcop
      refine ⟨⟨⟨by omega, by omega⟩, hcop'⟩, ?_⟩
      rintro ⟨_, ⟨_, hle⟩, _⟩
      omega
  have hpart : (strictCoprimeHalfSet L).card + (upperCoprimeHalfSet L).card =
      (coprimeSet L).card := by
    rw [upperCoprimeHalfSet, add_comm, Finset.card_sdiff_add_card_eq_card hsub]
  rw [← card_coprimeSet (by omega), ← hpart, hbij, two_mul]

/-- Cardinality of $\hat{U}_L$ equals $\varphi(L) / 2$ for $L \ge 3$. -/
theorem card_strictCoprimeHalfSet {L : ℕ} (hL : 3 ≤ L) :
    (strictCoprimeHalfSet L).card = L.totient / 2 := by
  have h := two_mul_card_strictCoprimeHalfSet hL
  omega

/-- Extended CCPS index set: $\{1\}$ when $L \le 2$, and $\hat{U}_L$ when $L \ge 3$. -/
def ccpsIndexSet (L : ℕ) : Finset ℕ :=
  if L ≤ 2 then {1} else strictCoprimeHalfSet L

theorem ccpsIndexSet_def (L : ℕ) :
    ccpsIndexSet L = if L ≤ 2 then {1} else strictCoprimeHalfSet L := by
  rfl

@[simp]
theorem mem_ccpsIndexSet_iff {L k : ℕ} :
    k ∈ ccpsIndexSet L ↔ (L ≤ 2 ∧ k = 1) ∨ (2 < L ∧ k ∈ strictCoprimeHalfSet L) := by
  by_cases h : L ≤ 2
  · have hnot : ¬ 2 < L := by omega
    simp [ccpsIndexSet, h, hnot]
  · have hlt : 2 < L := by omega
    simp [ccpsIndexSet, h, hlt]

/-- Order-preserving enumeration $p_1 < p_2 < \dots < p_m$ of positive divisors $D_N$. -/
@[expose]
def divisorOrderEmb (N : ℕ) : Fin N.divisors.card ↪o ℕ :=
  N.divisors.orderEmbOfFin rfl

theorem divisorOrderEmb_def (N : ℕ) :
    divisorOrderEmb N = N.divisors.orderEmbOfFin rfl := by
  rfl

theorem divisorOrderEmb_mem (N : ℕ) (i : Fin N.divisors.card) :
    divisorOrderEmb N i ∈ N.divisors :=
  Finset.orderEmbOfFin_mem N.divisors rfl i

theorem divisorOrderEmb_dvd {N : ℕ} (i : Fin N.divisors.card) :
    divisorOrderEmb N i ∣ N :=
  Nat.dvd_of_mem_divisors (divisorOrderEmb_mem N i)

theorem divisorOrderEmb_pos {N : ℕ} (i : Fin N.divisors.card) :
    0 < divisorOrderEmb N i :=
  Nat.pos_of_mem_divisors (divisorOrderEmb_mem N i)

/-- Sum of totients along the ordered positive divisors of $N$ equals $N$. -/
theorem sum_totient_divisorOrderEmb (N : ℕ) :
    (∑ i : Fin N.divisors.card, (divisorOrderEmb N i).totient) = N := by
  have hbij : (∑ i : Fin N.divisors.card, (divisorOrderEmb N i).totient) =
      ∑ d ∈ N.divisors, d.totient := by
    refine Finset.sum_bij (fun i _ ↦ divisorOrderEmb N i) ?_ ?_ ?_ ?_
    · intro i _
      exact divisorOrderEmb_mem N i
    · intro i₁ _ i₂ _ h
      exact (divisorOrderEmb N).injective h
    · intro d hd
      have hmem : d ∈ Set.range (divisorOrderEmb N) := by
        rw [divisorOrderEmb, Finset.range_orderEmbOfFin]
        exact hd
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro _ _
      rfl
  rw [hbij, Nat.sum_totient]

/-- Canonical column-index equivalence between divisor-totient pairs
$(i, j)$ ($1 \le i \le m$, $0 \le j < \varphi(p_i)$) and $\mathrm{Fin}\ N$. -/
def divisorIndexEquiv (N : ℕ) :
    (Σ i : Fin N.divisors.card, Fin (divisorOrderEmb N i).totient) ≃ Fin N :=
  finSigmaFinEquiv.trans (finCongr (sum_totient_divisorOrderEmb N))

theorem divisorIndexEquiv_def (N : ℕ) :
    divisorIndexEquiv N =
      finSigmaFinEquiv.trans (finCongr (sum_totient_divisorOrderEmb N)) := by
  rfl

/-- Increasing enumeration of $U_L$ as $\mathrm{Fin}\ \varphi(L) \hookrightarrow_o \mathbb{N}$. -/
def coprimeOrderEmb (L : ℕ) (hL : 1 ≤ L) : Fin L.totient ↪o ℕ :=
  (coprimeSet L).orderEmbOfFin (card_coprimeSet hL)

theorem coprimeOrderEmb_def (L : ℕ) (hL : 1 ≤ L) :
    coprimeOrderEmb L hL = (coprimeSet L).orderEmbOfFin (card_coprimeSet hL) := by
  rfl

theorem coprimeOrderEmb_mem {L : ℕ} (hL : 1 ≤ L) (j : Fin L.totient) :
    coprimeOrderEmb L hL j ∈ coprimeSet L :=
  Finset.orderEmbOfFin_mem (coprimeSet L) (card_coprimeSet hL) j

/-- Increasing enumeration of $\hat{U}_L$ as
$\mathrm{Fin}\ (\varphi(L) / 2) \hookrightarrow_o \mathbb{N}$ for $L \ge 3$. -/
def halfCoprimeOrderEmb (L : ℕ) (hL : 3 ≤ L) : Fin (L.totient / 2) ↪o ℕ :=
  (strictCoprimeHalfSet L).orderEmbOfFin (card_strictCoprimeHalfSet hL)

theorem halfCoprimeOrderEmb_def (L : ℕ) (hL : 3 ≤ L) :
    halfCoprimeOrderEmb L hL =
      (strictCoprimeHalfSet L).orderEmbOfFin (card_strictCoprimeHalfSet hL) := by
  rfl

theorem halfCoprimeOrderEmb_mem {L : ℕ} (hL : 3 ≤ L) (j : Fin (L.totient / 2)) :
    halfCoprimeOrderEmb L hL j ∈ strictCoprimeHalfSet L :=
  Finset.orderEmbOfFin_mem (strictCoprimeHalfSet L) (card_strictCoprimeHalfSet hL) j

/-! ### Section II: Periodic extensions and Nested Periodic Matrix (NPM) structure -/

/-- Periodic extension of a finite-length signal $x : \mathrm{Fin}\ N \to \alpha$ to
$\mathbb{Z}$. -/
def extendPeriodic {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) (n : ℤ) : α :=
  x ⟨(n % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hlt : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hN
    have hnn : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hN)
    omega⟩

theorem extendPeriodic_def {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) (n : ℤ) :
    extendPeriodic x n =
      x ⟨(n % (N : ℤ)).toNat, by
        have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
        have hlt : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n hN
        have hnn : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (ne_of_gt hN)
        omega⟩ := by
  rfl

@[simp]
theorem extendPeriodic_coe {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) (n : Fin N) :
    extendPeriodic x (n : ℤ) = x n := by
  simp only [extendPeriodic]
  congr 1
  ext
  have h1 : ((n.1 : ℤ) % (N : ℤ)).toNat = n.1 := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  exact h1

theorem extendPeriodic_periodic {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    Function.Periodic (extendPeriodic x) (N : ℤ) := by
  intro n
  simp [extendPeriodic, Int.add_emod_right]

/-- Minimal positive integer period of the periodic extension of
$x : \mathrm{Fin}\ N \to \alpha$. -/
noncomputable def signalMinimalPeriod {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) : ℕ :=
  Function.minimalPeriod (fun f : ℤ → α ↦ fun n ↦ f (n + 1)) (extendPeriodic x)

theorem signalMinimalPeriod_def {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    signalMinimalPeriod x =
      Function.minimalPeriod (fun f : ℤ → α ↦ fun n ↦ f (n + 1)) (extendPeriodic x) := by
  rfl

/-- Concatenates divisor blocks $[\mathbf{M}_{p_1}, \dots, \mathbf{M}_{p_m}]$ in increasing
divisor order into an $N \times N$ matrix via `divisorIndexEquiv N`. -/
def assembleNPM (N : ℕ)
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n J ↦
    let ij := (divisorIndexEquiv N).symm J
    blocks ij.1 n ij.2

theorem assembleNPM_def (N : ℕ)
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ) :
    assembleNPM N blocks =
      Matrix.of fun n J ↦
        let ij := (divisorIndexEquiv N).symm J
        blocks ij.1 n ij.2 := by
  rfl

@[simp]
theorem assembleNPM_apply_equiv (N : ℕ)
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ)
    (n : Fin N) (i : Fin N.divisors.card) (j : Fin (divisorOrderEmb N i).totient) :
    assembleNPM N blocks n (divisorIndexEquiv N ⟨i, j⟩) = blocks i n j := by
  rw [assembleNPM, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Definition 1 (``): $\mathbf{M} = [\mathbf{M}_{p_1}, \dots, \mathbf{M}_{p_m}]$ has
Nested Periodic Matrix (NPM) structure if it is assembled from divisor blocks
$\mathbf{M}_{p_i} \in M_{N, \varphi(p_i)}(\mathbb{C})$ of rank $\varphi(p_i)$, $\mathbf{M}$ has
full rank $N$, and every column of $\mathbf{M}_{p_i}$ is $p_i$-periodic. -/
structure IsNestedPeriodicMatrix (N : ℕ) [NeZero N]
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- Matrix $\mathbf{M}$ is the horizontal concatenation of the divisor blocks. -/
  eq_assemble : M = assembleNPM N blocks
  /-- Each block $\mathbf{M}_{p_i}$ has rank $\varphi(p_i)$. -/
  rank_block : ∀ i : Fin N.divisors.card, (blocks i).rank = (divisorOrderEmb N i).totient
  /-- The full matrix $\mathbf{M}$ has rank $N$. -/
  rank_full : M.rank = N
  /-- Each column of $\mathbf{M}_{p_i}$ is $p_i$-periodic. -/
  col_periodic : ∀ (i : Fin N.divisors.card) (j : Fin (divisorOrderEmb N i).totient),
    Function.Periodic (extendPeriodic fun n ↦ blocks i n j) (divisorOrderEmb N i : ℤ)

/-- The divisor subspace $s_{p_i} \le \mathbb{C}^N$ spanned by the columns of $\mathbf{M}_{p_i}$. -/
def divisorSubspace (N : ℕ)
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ)
    (i : Fin N.divisors.card) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ (Set.range fun j : Fin (divisorOrderEmb N i).totient ↦ fun n ↦ blocks i n j)

theorem divisorSubspace_def (N : ℕ)
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ)
    (i : Fin N.divisors.card) :
    divisorSubspace N blocks i =
      Submodule.span ℂ
        (Set.range fun j : Fin (divisorOrderEmb N i).totient ↦ fun n ↦ blocks i n j) := by
  rfl

/-! ### Section III: DFT, circular downshift, RPT, and Complex Conjugate Subspaces -/

/-- Complex exponential sequence $S_{L, k}(n) = \exp(j 2 \pi k n / L)$. -/
noncomputable def dftAtom (L : ℕ) (k : ℤ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (L : ℂ))

theorem dftAtom_def (L : ℕ) (k : ℤ) (n : ℤ) :
    dftAtom L k n = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (n : ℂ) / (L : ℂ)) := by
  rfl

/-- Finite-length DFT basis column $S_{L, k} : \mathrm{Fin}\ N \to \mathbb{C}$. -/
noncomputable def dftVec (N L : ℕ) (k : ℤ) (n : Fin N) : ℂ :=
  dftAtom L k (n : ℤ)

theorem dftVec_def (N L : ℕ) (k : ℤ) :
    dftVec N L k = fun n : Fin N ↦ dftAtom L k (n : ℤ) := by
  rfl

@[simp]
theorem dftVec_apply (N L : ℕ) (k : ℤ) (n : Fin N) :
    dftVec N L k n = dftAtom L k (n : ℤ) := by
  rfl

/-- The $N \times N$ DFT synthesis matrix $\mathbf{A} = [S_{N, 0}, \dots, S_{N, N - 1}]$. -/
noncomputable def dftSynthMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n k ↦ dftAtom N (k : ℤ) (n : ℤ)

theorem dftSynthMatrix_def (N : ℕ) :
    dftSynthMatrix N = Matrix.of fun n k : Fin N ↦ dftAtom N (k : ℤ) (n : ℤ) := by
  rfl

@[simp]
theorem dftSynthMatrix_apply (N : ℕ) (n k : Fin N) :
    dftSynthMatrix N n k = dftAtom N (k : ℤ) (n : ℤ) := by
  rfl

/-- The $N$-point DFT analysis coefficient
$X(k) = \sum_{n=0}^{N-1} x(n) \exp(-j 2 \pi k n / N)$. -/
noncomputable def dftAnalysis (N : ℕ) (x : Fin N → ℂ) (k : ℤ) : ℂ :=
  ∑ n : Fin N, x n * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℤ) / (N : ℂ)))

theorem dftAnalysis_def (N : ℕ) (x : Fin N → ℂ) (k : ℤ) :
    dftAnalysis N x k =
      ∑ n : Fin N,
        x n * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (n : ℤ) / (N : ℂ))) := by
  rfl

/-- Circular downshift of $x : \mathrm{Fin}\ N \to \alpha$ by $j$ steps:
$x^j(n) = x(((n - j))_N)$. -/
def circDownshift {N : ℕ} [NeZero N] {α : Type*} (j : ℕ) (x : Fin N → α) (n : Fin N) : α :=
  x (n - Fin.ofNat N j)

theorem circDownshift_def {N : ℕ} [NeZero N] {α : Type*} (j : ℕ) (x : Fin N → α) :
    circDownshift j x = fun n : Fin N ↦ x (n - Fin.ofNat N j) := by
  rfl

@[simp]
theorem circDownshift_apply {N : ℕ} [NeZero N] {α : Type*} (j : ℕ) (x : Fin N → α) (n : Fin N) :
    circDownshift j x n = x (n - Fin.ofNat N j) := by
  rfl

@[simp]
theorem circDownshift_zero {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    circDownshift 0 x = x := by
  ext n
  simp [circDownshift]

/-- Ramanujan sum sequence $c_p(n)$ on canonical `ZMod.ramanujanSum`. -/
noncomputable def ramanujanSeq (p : ℕ) [NeZero p] (n : ℤ) : ℂ :=
  ZMod.ramanujanSum p (n : ZMod p)

theorem ramanujanSeq_def (p : ℕ) [NeZero p] (n : ℤ) :
    ramanujanSeq p n = ZMod.ramanujanSum p (n : ZMod p) := by
  rfl

/-- Complex Conjugate Subspace (CCS) $v_{p, k} = \mathrm{span}_{\mathbb{C}}\{S_{p, k}, S_{p, p-k}\}$
in $\mathbb{C}^N$. -/
noncomputable def ccsSubspace (N p : ℕ) (k : ℕ) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ ({dftVec N p k, dftVec N p ((p : ℤ) - (k : ℤ))} : Set (Fin N → ℂ))

theorem ccsSubspace_def (N p : ℕ) (k : ℕ) :
    ccsSubspace N p k =
      Submodule.span ℂ ({dftVec N p k, dftVec N p ((p : ℤ) - (k : ℤ))} : Set (Fin N → ℂ)) := by
  rfl

/-- Divisor block $\mathbf{A}_{p_i} \in M_{N, \varphi(p_i)}(\mathbb{C})$ of the DFT NPM. -/
noncomputable def dftNPMBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  let p := divisorOrderEmb N i
  Matrix.of fun n j ↦ dftAtom p (coprimeOrderEmb p (divisorOrderEmb_pos i) j : ℤ) (n : ℤ)

@[simp]
theorem dftNPMBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    dftNPMBlock N i n j =
      dftAtom (divisorOrderEmb N i)
        (coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i) j : ℤ) (n : ℤ) := by rfl

/-- Divisor-reordered $N \times N$ DFT Nested Periodic Matrix $\mathbf{A}_{\mathrm{NPM}}$. -/
noncomputable def dftNPMMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  assembleNPM N (dftNPMBlock N)

theorem dftNPMMatrix_def (N : ℕ) : dftNPMMatrix N = assembleNPM N (dftNPMBlock N) := by rfl

/-- Divisor block $\mathbf{B}_{p_i} \in M_{N, \varphi(p_i)}(\mathbb{C})$ of the RPT matrix,
formed by repeating circular downshifts $c_{p_i}^0, \dots, c_{p_i}^{\varphi(p_i)-1}$. -/
noncomputable def rptBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨Nat.ne_of_gt (divisorOrderEmb_pos i)⟩
  Matrix.of fun n j ↦ ramanujanSeq p ((n : ℤ) - (j : ℤ))

@[simp]
theorem rptBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    rptBlock N i n j =
      @ramanujanSeq (divisorOrderEmb N i) ⟨Nat.ne_of_gt (divisorOrderEmb_pos i)⟩
        ((n : ℤ) - (j : ℤ)) := by rfl

/-- The $N \times N$ Ramanujan Period Transform (RPT) matrix $\mathbf{B}$. -/
noncomputable def rptMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  assembleNPM N (rptBlock N)

theorem rptMatrix_def (N : ℕ) : rptMatrix N = assembleNPM N (rptBlock N) := by rfl

/-! ### Section IV: Complex Conjugate Pair Sums (`ccps1` and `ccps2`) -/

/-- Normalization factor $M(L)$: $1/2$ if $L = 1$ or $L = 2$, and $1$ if $L \ge 3$. -/
noncomputable def ccpsScale (L : ℕ) : ℝ :=
  if L = 1 ∨ L = 2 then (1 / 2 : ℝ) else 1

theorem ccpsScale_def (L : ℕ) :
    ccpsScale L = if L = 1 ∨ L = 2 then (1 / 2 : ℝ) else 1 := by rfl

@[simp] theorem ccpsScale_one : ccpsScale 1 = 1 / 2 := by simp [ccpsScale]
@[simp] theorem ccpsScale_two : ccpsScale 2 = 1 / 2 := by simp [ccpsScale]

theorem ccpsScale_of_three_le {L : ℕ} (hL : 3 ≤ L) : ccpsScale L = 1 := by
  have h1 : L ≠ 1 := by omega
  have h2 : L ≠ 2 := by omega
  simp [ccpsScale, h1, h2]

/-- Complex Conjugate Pair Sum of type 1:
$c_{L, k}^{(1)}(n) = 2 M(L) \cos(2 \pi k n / L)$. -/
noncomputable def ccps1 (L : ℕ) (k : ℤ) (n : ℤ) : ℝ :=
  2 * ccpsScale L * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ))

theorem ccps1_def (L : ℕ) (k : ℤ) (n : ℤ) :
    ccps1 L k n = 2 * ccpsScale L * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ)) := by rfl

/-- Complex Conjugate Pair Sum of type 2:
$c_{L, k}^{(2)}(n) = 1$ if $L = 1$, $(-1)^n$ if $L = 2$, and $2 \sin(2 \pi k n / L)$ if
$L \ge 3$. -/
noncomputable def ccps2 (L : ℕ) (k : ℤ) (n : ℤ) : ℝ :=
  if L = 1 then 1
  else if L = 2 then (-1 : ℝ) ^ n
  else 2 * Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ))

theorem ccps2_def (L : ℕ) (k : ℤ) (n : ℤ) :
    ccps2 L k n =
      if L = 1 then 1
      else if L = 2 then (-1 : ℝ) ^ n
      else 2 * Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ)) := by rfl

@[simp] theorem ccps2_one (k n : ℤ) : ccps2 1 k n = 1 := by simp [ccps2]
@[simp] theorem ccps2_two (k n : ℤ) : ccps2 2 k n = (-1 : ℝ) ^ n := by simp [ccps2]

theorem ccps2_of_three_le {L : ℕ} (hL : 3 ≤ L) (k n : ℤ) :
    ccps2 L k n = 2 * Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (L : ℝ)) := by
  have h1 : L ≠ 1 := by omega
  have h2 : L ≠ 2 := by omega
  simp [ccps2, h1, h2]

/-- Complex-valued length-$N$ column vector of $c_{p, k}^{(1)}$. -/
noncomputable def ccps1Vec (N p : ℕ) (k : ℤ) (n : Fin N) : ℂ := (ccps1 p k (n : ℤ) : ℂ)

theorem ccps1Vec_def (N p : ℕ) (k : ℤ) :
    ccps1Vec N p k = fun n : Fin N ↦ (ccps1 p k (n : ℤ) : ℂ) := by rfl

@[simp]
theorem ccps1Vec_apply (N p : ℕ) (k : ℤ) (n : Fin N) :
    ccps1Vec N p k n = (ccps1 p k (n : ℤ) : ℂ) := by rfl

/-- Complex-valued length-$N$ column vector of $c_{p, k}^{(2)}$. -/
noncomputable def ccps2Vec (N p : ℕ) (k : ℤ) (n : Fin N) : ℂ := (ccps2 p k (n : ℤ) : ℂ)

theorem ccps2Vec_def (N p : ℕ) (k : ℤ) :
    ccps2Vec N p k = fun n : Fin N ↦ (ccps2 p k (n : ℤ) : ℂ) := by rfl

@[simp]
theorem ccps2Vec_apply (N p : ℕ) (k : ℤ) (n : Fin N) :
    ccps2Vec N p k n = (ccps2 p k (n : ℤ) : ℂ) := by rfl

/-- Subspace $u_{p, k} = \mathrm{span}_{\mathbb{C}}\{c_{p, k}^{(1)}, c_{p, k}^{(2)}\}$ in
$\mathbb{C}^N$ (Theorem 4). -/
noncomputable def ccpsSubspace (N p : ℕ) (k : ℕ) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ ({ccps1Vec N p k, ccps2Vec N p k} : Set (Fin N → ℂ))

theorem ccpsSubspace_def (N p : ℕ) (k : ℕ) :
    ccpsSubspace N p k =
      Submodule.span ℂ ({ccps1Vec N p k, ccps2Vec N p k} : Set (Fin N → ℂ)) := by rfl

/-! ### Sections V & VI: Transformation matrices $\mathbf{C}$, $\mathbf{D}$, $\mathbf{E}$ and OCCPT
-/

/-- Frequency index $k \in \hat{U}_p$ associated with column $j : \mathrm{Fin}\ \varphi(p)$
for $p \ge 3$. -/
def ccsFreqAt (p : ℕ) (hp3 : 3 ≤ p) (j : Fin p.totient) : ℕ :=
  halfCoprimeOrderEmb p hp3 ⟨j.1 / 2, by
    have hev := two_mul_card_strictCoprimeHalfSet hp3
    rw [card_strictCoprimeHalfSet hp3] at hev
    omega⟩

theorem ccsFreqAt_def (p : ℕ) (hp3 : 3 ≤ p) (j : Fin p.totient) :
    ccsFreqAt p hp3 j =
      halfCoprimeOrderEmb p hp3 ⟨j.1 / 2, by
        have hev := two_mul_card_strictCoprimeHalfSet hp3
        rw [card_strictCoprimeHalfSet hp3] at hev
        omega⟩ := by rfl

theorem ccsFreqAt_mem {p : ℕ} (hp3 : 3 ≤ p) (j : Fin p.totient) :
    ccsFreqAt p hp3 j ∈ strictCoprimeHalfSet p :=
  halfCoprimeOrderEmb_mem hp3 _

theorem ccsFreqAt_eq_iff {p : ℕ} (hp3 : 3 ≤ p) (j₁ j₂ : Fin p.totient) :
    ccsFreqAt p hp3 j₁ = ccsFreqAt p hp3 j₂ ↔ j₁.1 / 2 = j₂.1 / 2 := by
  simp [ccsFreqAt, Fin.ext_iff]

/-- Every $k \in \hat{U}_p$ ($p \ge 3$) appears as an adjacent even/odd column pair in
`ccsFreqAt p hp3`. -/
theorem exists_ccsFreqAt_pair {p k : ℕ} (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    ∃ j₀ j₁ : Fin p.totient,
      j₀.1 % 2 = 0 ∧ j₁.1 = j₀.1 + 1 ∧
        ccsFreqAt p hp3 j₀ = k ∧ ccsFreqAt p hp3 j₁ = k := by
  have hr : k ∈ Set.range (halfCoprimeOrderEmb p hp3) := by
    rw [halfCoprimeOrderEmb, Finset.range_orderEmbOfFin]
    exact hk
  rcases hr with ⟨r, rfl⟩
  have hev := two_mul_card_strictCoprimeHalfSet hp3
  rw [card_strictCoprimeHalfSet hp3] at hev
  have hr2 : r.1 < p.totient / 2 := r.2
  let j₀ : Fin p.totient := ⟨2 * r.1, by omega⟩
  let j₁ : Fin p.totient := ⟨2 * r.1 + 1, by omega⟩
  refine ⟨j₀, j₁, by dsimp [j₀]; omega, rfl, ?_, ?_⟩
  · simp only [ccsFreqAt, OrderEmbedding.eq_iff_eq, Fin.ext_iff, j₀]
    omega
  · simp only [ccsFreqAt, OrderEmbedding.eq_iff_eq, Fin.ext_iff, j₁]
    omega

/-- Period-$p$ generator block $\mathbf{C}_p \in M_{N, \varphi(p)}(\mathbb{C})$ using
$c_{p, k}^{(1)}$ and its 1-step circular downshift for $p \ge 3$ (and $c_{p, 1}^{(1)}$ for
$p \le 2$). -/
noncomputable def ccpt1GenBlock (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  Matrix.of fun (n : Fin N) (j : Fin p.totient) ↦
    if hp3 : 3 ≤ p then
      let k := ccsFreqAt p hp3 j
      if j.1 % 2 = 0 then (ccps1 p k (n : ℤ) : ℂ) else (ccps1 p k ((n : ℤ) - 1) : ℂ)
    else (ccps1 p 1 (n : ℤ) : ℂ)

@[simp]
theorem ccpt1GenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    ccpt1GenBlock N p n j =
      if hp3 : 3 ≤ p then
        if j.1 % 2 = 0 then (ccps1 p (ccsFreqAt p hp3 j) (n : ℤ) : ℂ)
        else (ccps1 p (ccsFreqAt p hp3 j) ((n : ℤ) - 1) : ℂ)
      else (ccps1 p 1 (n : ℤ) : ℂ) := by rfl

/-- Divisor block $\mathbf{C}_{p_i}$ of $\mathbf{C}$. -/
noncomputable def ccpt1Block (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  ccpt1GenBlock N (divisorOrderEmb N i)

theorem ccpt1Block_def (N : ℕ) (i : Fin N.divisors.card) :
    ccpt1Block N i = ccpt1GenBlock N (divisorOrderEmb N i) := by rfl

@[simp]
theorem ccpt1Block_apply (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    ccpt1Block N i n j = ccpt1GenBlock N (divisorOrderEmb N i) n j := by rfl

/-- The $N \times N$ CCPT$^{(1)}$ transformation matrix $\mathbf{C}$. -/
noncomputable def ccpt1Matrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  assembleNPM N (ccpt1Block N)

theorem ccpt1Matrix_def (N : ℕ) : ccpt1Matrix N = assembleNPM N (ccpt1Block N) := by rfl

/-- Period-$p$ generator block $\mathbf{D}_p \in M_{N, \varphi(p)}(\mathbb{C})$ using
$c_{p, k}^{(2)}$ and its 1-step circular downshift for $p \ge 3$ (and $c_{p, 1}^{(2)}$ for
$p \le 2$). -/
noncomputable def ccpt2GenBlock (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  Matrix.of fun (n : Fin N) (j : Fin p.totient) ↦
    if hp3 : 3 ≤ p then
      let k := ccsFreqAt p hp3 j
      if j.1 % 2 = 0 then (ccps2 p k (n : ℤ) : ℂ) else (ccps2 p k ((n : ℤ) - 1) : ℂ)
    else (ccps2 p 1 (n : ℤ) : ℂ)

@[simp]
theorem ccpt2GenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    ccpt2GenBlock N p n j =
      if hp3 : 3 ≤ p then
        if j.1 % 2 = 0 then (ccps2 p (ccsFreqAt p hp3 j) (n : ℤ) : ℂ)
        else (ccps2 p (ccsFreqAt p hp3 j) ((n : ℤ) - 1) : ℂ)
      else (ccps2 p 1 (n : ℤ) : ℂ) := by rfl

/-- Divisor block $\mathbf{D}_{p_i}$ of $\mathbf{D}$. -/
noncomputable def ccpt2Block (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  ccpt2GenBlock N (divisorOrderEmb N i)

theorem ccpt2Block_def (N : ℕ) (i : Fin N.divisors.card) :
    ccpt2Block N i = ccpt2GenBlock N (divisorOrderEmb N i) := by rfl

@[simp]
theorem ccpt2Block_apply (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    ccpt2Block N i n j = ccpt2GenBlock N (divisorOrderEmb N i) n j := by rfl

/-- The $N \times N$ CCPT$^{(2)}$ transformation matrix $\mathbf{D}$. -/
noncomputable def ccpt2Matrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  assembleNPM N (ccpt2Block N)

theorem ccpt2Matrix_def (N : ℕ) : ccpt2Matrix N = assembleNPM N (ccpt2Block N) := by rfl

/-- Period-$p$ generator block $\mathbf{E}_p \in M_{N, \varphi(p)}(\mathbb{C})$ using paired
$(c_{p, k}^{(1)}, c_{p, k}^{(2)})$ columns for $p \ge 3$ and $c_{p, 1}^{(1)}$ for $p \le 2$. -/
noncomputable def occptGenBlock (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  Matrix.of fun (n : Fin N) (j : Fin p.totient) ↦
    if hp3 : 3 ≤ p then
      let k := ccsFreqAt p hp3 j
      if j.1 % 2 = 0 then (ccps1 p k (n : ℤ) : ℂ) else (ccps2 p k (n : ℤ) : ℂ)
    else (ccps1 p 1 (n : ℤ) : ℂ)

@[simp]
theorem occptGenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    occptGenBlock N p n j =
      if hp3 : 3 ≤ p then
        if j.1 % 2 = 0 then (ccps1 p (ccsFreqAt p hp3 j) (n : ℤ) : ℂ)
        else (ccps2 p (ccsFreqAt p hp3 j) (n : ℤ) : ℂ)
      else (ccps1 p 1 (n : ℤ) : ℂ) := by rfl

/-- Divisor block $\mathbf{E}_{p_i}$ of $\mathbf{E}$. -/
noncomputable def occptBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  occptGenBlock N (divisorOrderEmb N i)

theorem occptBlock_def (N : ℕ) (i : Fin N.divisors.card) :
    occptBlock N i = occptGenBlock N (divisorOrderEmb N i) := by rfl

@[simp]
theorem occptBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    occptBlock N i n j = occptGenBlock N (divisorOrderEmb N i) n j := by rfl

/-- The $N \times N$ Orthogonal CCPT (OCCPT) transformation matrix $\mathbf{E}$. -/
noncomputable def occptMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  assembleNPM N (occptBlock N)

theorem occptMatrix_def (N : ℕ) : occptMatrix N = assembleNPM N (occptBlock N) := by rfl

/-- Column-wise normalization weight $2 N M(p_i)$ along the columns of $\mathbf{E}$. -/
noncomputable def occptColWeight (N : ℕ) (J : Fin N) : ℂ :=
  let ij := (divisorIndexEquiv N).symm J
  (2 * (N : ℝ) * ccpsScale (divisorOrderEmb N ij.1) : ℝ)

theorem occptColWeight_def (N : ℕ) (J : Fin N) :
    occptColWeight N J =
      ((2 * (N : ℝ) * ccpsScale (divisorOrderEmb N ((divisorIndexEquiv N).symm J).1) : ℝ) : ℂ) :=
  by rfl

@[simp]
theorem occptColWeight_equiv (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    occptColWeight N (divisorIndexEquiv N ⟨i, j⟩) =
      ((2 * (N : ℝ) * ccpsScale (divisorOrderEmb N i) : ℝ) : ℂ) := by
  rw [occptColWeight, Equiv.symm_apply_apply]

/-- Type-1 OCCPT analysis coefficient
$\beta_{0, k, p} = \frac{1}{2 N M(p)} \sum_{n=0}^{N-1} x(n) c_{p, k}^{(1)}(n)$. -/
noncomputable def occptCoeff0 (N : ℕ) (x : Fin N → ℂ) (p : ℕ) (k : ℤ) : ℂ :=
  ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ * ∑ n : Fin N, x n * (ccps1 p k (n : ℤ) : ℂ)

theorem occptCoeff0_def (N : ℕ) (x : Fin N → ℂ) (p : ℕ) (k : ℤ) :
    occptCoeff0 N x p k =
      ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ * ∑ n : Fin N, x n * (ccps1 p k (n : ℤ) : ℂ) :=
  by rfl

/-- Type-2 OCCPT analysis coefficient: $0$ when $p \le 2$ (where $\mathbf{E}_p$ has a single
column), and $\frac{1}{2 N M(p)} \sum_{n=0}^{N-1} x(n) c_{p, k}^{(2)}(n)$ when $p \ge 3$. -/
noncomputable def occptCoeff1 (N : ℕ) (x : Fin N → ℂ) (p : ℕ) (k : ℤ) : ℂ :=
  if p ≤ 2 then 0
  else ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ * ∑ n : Fin N, x n * (ccps2 p k (n : ℤ) : ℂ)

theorem occptCoeff1_def (N : ℕ) (x : Fin N → ℂ) (p : ℕ) (k : ℤ) :
    occptCoeff1 N x p k =
      if p ≤ 2 then 0
      else ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ *
        ∑ n : Fin N, x n * (ccps2 p k (n : ℤ) : ℂ) := by rfl

/-- Algebraic OCCPT synthesis reconstruction of $x(n)$ from $(\beta_{0, k, p}, \beta_{1, k, p})$
across $p \in D_N$ and $k \in \mathrm{ccpsIndexSet}(p)$ (with $\beta_{1, k, p}$ active for
$p \ge 3$). -/
noncomputable def occptSynth (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (n : Fin N) : ℂ :=
  ∑ p ∈ N.divisors, ∑ k ∈ ccpsIndexSet p,
    (β0 p (k : ℤ) * (ccps1 p (k : ℤ) (n : ℤ) : ℂ) +
      (if p ≤ 2 then 0 else β1 p (k : ℤ) * (ccps2 p (k : ℤ) (n : ℤ) : ℂ)))

theorem occptSynth_def (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (n : Fin N) :
    occptSynth N β0 β1 n =
      ∑ p ∈ N.divisors, ∑ k ∈ ccpsIndexSet p,
        (β0 p (k : ℤ) * (ccps1 p (k : ℤ) (n : ℤ) : ℂ) +
          (if p ≤ 2 then 0 else β1 p (k : ℤ) * (ccps2 p (k : ℤ) (n : ℤ) : ℂ))) := by rfl

/-- $N$-point circular convolution
$(x_1 \circledast x_2)(n) = \sum_{l=0}^{N-1} x_1(l) x_2(n - l)$. -/
def circConv {N : ℕ} (x₁ x₂ : Fin N → ℂ) (n : Fin N) : ℂ :=
  ∑ l : Fin N, x₁ l * x₂ (n - l)

theorem circConv_def {N : ℕ} (x₁ x₂ : Fin N → ℂ) :
    circConv x₁ x₂ = fun n : Fin N ↦ ∑ l : Fin N, x₁ l * x₂ (n - l) := by rfl

@[simp]
theorem circConv_apply {N : ℕ} (x₁ x₂ : Fin N → ℂ) (n : Fin N) :
    circConv x₁ x₂ n = ∑ l : Fin N, x₁ l * x₂ (n - l) := by rfl

end Papers.arxiv_2107_06173
