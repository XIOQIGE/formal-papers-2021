module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.NumericalBounds

/-!
# $\nu$-Dimensional Cube and 2D Cube Disorder Models (Sections 4, 4.1, and 4.2)

This module formalizes Section 4 (``), Section 4.1 (``), and Section 4.2
(``) of `arXiv:2103.08425v1` under standard Lean axioms:
1. The $\nu$-dimensional unit cube support $\Pi_\nu = \{0, 1\}^\nu$ (`cubeSupport`), exact
   characterization of $\Phi(\Pi_\nu)$ as the $2^{\nu - 1}$ even-indexed vertices
   (`cubeSupport_phiSet`, `cubeSupport_phiSet_card`), general disorder free-energy theorems
   (`cube_eigenvector_eq`, `cube_perronRoot_eq`, `cube_tendsto_freeEnergy`), and even-spin
   reductions (`cube_even_odd_eq_zero`, `cube_even_eq_half_sum`).
2. The 2D cube model (`cube2DSupport`, `cube2DProfile`), block-alternating Perron eigenvector
   (`liftedEigenvector_cube2D_blocks`), explicit 7-coupling solution
   (`cube2D_derivedCoupling_explicit`), certified numerical verification of the 2D example
   (`` via `cube2D_example_values`), 3D-simplex comparison, and triangular /
   checkerboard-triangular reductions (`remark_2D_triangular_reduction`).
3. The spin-reversal invariant 2D cube model (`cube2DEvenProfile`), central symmetry, explicit
   3-coupling even formulas (`cube2DEven_derivedCoupling_explicit`), and even triangular reduction
   (`remark_2D_even_triangular_reduction`).

## Main declarations

- `Papers.arxiv_2103_08425.cubePos`, `Papers.arxiv_2103_08425.cubeSupport`,
  `Papers.arxiv_2103_08425.cubeSupport_eq_set`, `Papers.arxiv_2103_08425.cubeSupport_phiSet`,
  `Papers.arxiv_2103_08425.cubeProfile`: $\nu$-dimensional cube support and eigenvector ansatz.
- `Papers.arxiv_2103_08425.cube_eigenvector_eq`, `Papers.arxiv_2103_08425.cube_perronRoot_eq`,
  `Papers.arxiv_2103_08425.cube_tendsto_freeEnergy`,
  `Papers.arxiv_2103_08425.cube_even_odd_eq_zero`,
  `Papers.arxiv_2103_08425.cube_even_eq_half_sum`: Section 4 general and even-spin theorems.
- `Papers.arxiv_2103_08425.cube2DSupport`, `Papers.arxiv_2103_08425.cube2D_rank_eq_three`,
  `Papers.arxiv_2103_08425.cube2DProfile`,
  `Papers.arxiv_2103_08425.liftedEigenvector_cube2D_blocks`,
  `Papers.arxiv_2103_08425.cube2D_derivedCoupling_explicit`,
  `Papers.arxiv_2103_08425.cube2D_example_values`,
  `Papers.arxiv_2103_08425.remark_2D_triangular_reduction`: Section 4.1 2D cube results.
- `Papers.arxiv_2103_08425.cube2DEvenProfile`,
  `Papers.arxiv_2103_08425.isCentSymmProfile_cube2DEvenProfile`,
  `Papers.arxiv_2103_08425.cube2DEven_derivedCoupling_explicit`,
  `Papers.arxiv_2103_08425.remark_2D_even_triangular_reduction`: Section 4.2 even-spin 2D cube
  results.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``--``: `cubeSupport`, `cubeSupport_eq_set`,
  `cubeSupport_phiSet`, `cubeProfile`, `cube_eigenvector_eq`, `cube_tendsto_freeEnergy`,
  `cube_even_odd_eq_zero`, `cube_even_eq_half_sum`.
- ``, ``, ``,
  ``, ``: `cube2DProfile`, `liftedEigenvector_cube2D_blocks`,
  `cube2D_example_values`, `cube2D_example_tendsto_freeEnergy`, `remark_2D_triangular_reduction`.
- ``, ``, ``,
  ``, ``: `cube2DEvenProfile`,
  `cube2DEven_derivedCoupling_explicit`, `cube2DEven_rhsVec_explicit`,
  `remark_2D_even_triangular_reduction`.

## Formalization Notes

Two typographical discrepancies in Section 4.1 of `arXiv:2103.08425v1` are recorded and
formalized via `cube2D_rank_eq_three` and `cube2DExampleProfile`:
1. Line 1485 states $r = 2$ for $\Omega = \Pi_2 = \{\omega^0, \omega^1, \omega^2, \omega^3\}$,
   whereas $r = |\Omega| - 1 = 2^2 - 1 = 3$ (matching the 8-equation system invoked immediately
   below).
2. In the numerical example (lines 1526--1529), the last two eigenvector parameters are printed
   as $W_2 = 0.03, W_3 = 2.4$, whereas `(2D_eigenvector_1)` and `(2D_eigenvector_2)` label the
   four parameters $W_0, W_1, W_3, W_4$; the reported outputs `(2D_calculate)` correspond to
   $W_3 = 0.03, W_4 = 2.4$.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. $\nu$-Dimensional unit cube support $\Pi_\nu$ (``, ``) -/

section NuDimCube

private lemma latticeStride_finSucc {ν : ℕ} (L : Fin (ν + 1) → ℕ) (i : Fin ν) :
    latticeStride L i.succ = L 0 * latticeStride (fun j ↦ L j.succ) i := by
  rw [latticeStride_def, latticeStride_def, Finset.prod_filter, Finset.prod_filter,
    Fin.prod_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  simp [Fin.succ_lt_succ_iff]

/-- Mixed-radix lattice offset for the $n$-th vertex of the $\nu$-dimensional unit cube
$\Pi_\nu = \{0, 1\}^\nu$: $\sum_{i=0}^{\nu-1} \lfloor n / 2^i \rfloor_2 \prod_{j < i} L_j$. -/
def cubePos (ν : ℕ) (L : Fin ν → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin ν, if (n / 2 ^ i.1) % 2 = 1 then latticeStride L i else 0

lemma cubePos_def (ν : ℕ) (L : Fin ν → ℕ) (n : ℕ) :
    cubePos ν L n =
      ∑ i : Fin ν, if (n / 2 ^ i.1) % 2 = 1 then latticeStride L i else 0 := by
  rw [cubePos]

lemma cubePos_zero (ν : ℕ) (L : Fin ν → ℕ) : cubePos ν L 0 = 0 := by
  simp [cubePos_def]

lemma cubePos_succ {ν : ℕ} (L : Fin (ν + 1) → ℕ) (n : ℕ) :
    cubePos (ν + 1) L n = n % 2 + L 0 * cubePos ν (fun j ↦ L j.succ) (n / 2) := by
  rw [cubePos_def, Fin.sum_univ_succ, cubePos_def, mul_sum]
  have h0 : (if (n / 2 ^ (0 : Fin (ν + 1)).1) % 2 = 1 then latticeStride L 0 else 0) =
      n % 2 := by
    simp only [Fin.val_zero, pow_zero, Nat.div_one, latticeStride_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have htail :
      (∑ i : Fin ν,
        if (n / 2 ^ i.succ.1) % 2 = 1 then latticeStride L i.succ else 0) =
      ∑ i : Fin ν,
        L 0 * (if (n / 2 / 2 ^ i.1) % 2 = 1 then
          latticeStride (fun j ↦ L j.succ) i else 0) := by
    refine sum_congr rfl fun i _ ↦ ?_
    have hdiv : n / 2 ^ i.succ.1 = n / 2 / 2 ^ i.1 := by
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv, latticeStride_finSucc]
    split_ifs <;> ring
  rw [h0, htail]

lemma cubePos_all_ones (ν : ℕ) (L : Fin ν → ℕ) :
    cubePos ν L (2 ^ ν - 1) = ∑ i : Fin ν, latticeStride L i := by
  induction ν with
  | zero => simp [cubePos_def]
  | succ ν ih =>
    have hpow : 1 ≤ 2 ^ ν := Nat.one_le_pow ν 2 Nat.zero_lt_two
    have hmod : (2 ^ (ν + 1) - 1) % 2 = 1 := by
      have : 2 ^ (ν + 1) - 1 = 2 * (2 ^ ν - 1) + 1 := by rw [pow_succ']; omega
      omega
    have hdiv : (2 ^ (ν + 1) - 1) / 2 = 2 ^ ν - 1 := by
      have : 2 ^ (ν + 1) - 1 = 2 * (2 ^ ν - 1) + 1 := by rw [pow_succ']; omega
      omega
    rw [cubePos_succ, hmod, hdiv, ih (fun j ↦ L j.succ), mul_sum, Fin.sum_univ_succ,
      latticeStride_zero]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    exact (latticeStride_finSucc L j).symm

lemma cubePos_strictMono {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {m n : ℕ} (hmn : m < n) (hn : n < 2 ^ ν) :
    cubePos ν L m < cubePos ν L n := by
  induction ν generalizing m n with
  | zero => simp at hn; omega
  | succ ν ih =>
    rw [cubePos_succ, cubePos_succ]
    have hn_div : n / 2 < 2 ^ ν := by rw [pow_succ'] at hn; omega
    rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right hmn.le (c := 2)) with hdiv_lt | hdiv_eq
    · have hih := ih (fun j ↦ L j.succ) (fun j ↦ hL j.succ) hdiv_lt hn_div
      have hL0 : 2 ≤ L 0 := hL 0
      calc m % 2 + L 0 * cubePos ν (fun j ↦ L j.succ) (m / 2)
          < L 0 + L 0 * cubePos ν (fun j ↦ L j.succ) (m / 2) := by omega
        _ = L 0 * (cubePos ν (fun j ↦ L j.succ) (m / 2) + 1) := by ring
        _ ≤ L 0 * cubePos ν (fun j ↦ L j.succ) (n / 2) := Nat.mul_le_mul_left _ hih
        _ ≤ n % 2 + L 0 * cubePos ν (fun j ↦ L j.succ) (n / 2) := Nat.le_add_left _ _
    · have hmod_lt : m % 2 < n % 2 := by omega
      rw [hdiv_eq]; omega

private lemma cubePos_lt_latticeSize {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) (n : ℕ) :
    cubePos ν L n < latticeSize L := by
  have hLpos : ∀ i, 0 < L i := fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)
  let t : ∀ i : Fin ν, Fin (L i) := fun i ↦
    ⟨(n / 2 ^ i.1) % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.zero_lt_two) (hL i)⟩
  have hidx : (latticeIdx L hLpos t).1 = cubePos ν L n := by
    rw [latticeIdx_apply, cubePos_def]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [t]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i.1) with h | h <;> simp [h]
  rw [← hidx]
  exact (latticeIdx L hLpos t).isLt

/-- Hamiltonian support $\Pi_\nu = \{0, 1\}^\nu \subset \mathcal{L}_\nu$ of the $\nu$-dimensional
unit cube (``), ordered with rank $r = 2^\nu - 1$ for $\nu \ge 1$. -/
def cubeSupport {ν : ℕ} (_hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    Support (2 ^ ν - 1) where
  iMax := ∑ i : Fin ν, latticeStride L i
  pos k := cubePos ν L k.1
  strictMono_pos a b hab := cubePos_strictMono L hL hab (by
    have hpow : 1 ≤ 2 ^ ν := Nat.one_le_pow ν 2 Nat.zero_lt_two
    have hb := b.isLt; omega)
  pos_zero := cubePos_zero ν L
  pos_last := by
    have hpow : 1 ≤ 2 ^ ν := Nat.one_le_pow ν 2 Nat.zero_lt_two
    change cubePos ν L (Fin.last (2 ^ ν - 1)).1 = _
    rw [Fin.val_last]
    exact cubePos_all_ones ν L

lemma cubeSupport_iMax_def {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (cubeSupport hν L hL).iMax = ∑ i : Fin ν, latticeStride L i := by
  rw [cubeSupport]

lemma cubeSupport_pos_apply {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (k : Fin (2 ^ ν - 1 + 1)) :
    (cubeSupport hν L hL).pos k = cubePos ν L k.1 := by
  rw [cubeSupport]

lemma cubeSupport_iMax_lt {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (cubeSupport hν L hL).iMax < latticeSize L := by
  rw [← (cubeSupport hν L hL).pos_last, cubeSupport_pos_apply]
  exact cubePos_lt_latticeSize L hL _

private lemma binaryTuple_encode_lt_and_bits :
    ∀ (ν : ℕ) (L : Fin ν → ℕ) (t : ∀ i : Fin ν, Fin (L i)),
      (∀ i, (t i).1 ≤ 1) →
      (∑ i : Fin ν, (t i).1 * 2 ^ i.1) < 2 ^ ν ∧
        ∀ i : Fin ν, ((∑ j : Fin ν, (t j).1 * 2 ^ j.1) / 2 ^ i.1) % 2 = (t i).1
  | 0, _, _, _ => ⟨by norm_num, fun i ↦ Fin.elim0 i⟩
  | ν + 1, L, t, ht => by
    have ih := binaryTuple_encode_lt_and_bits ν (fun j ↦ L j.succ) (fun j ↦ t j.succ)
      (fun j ↦ ht j.succ)
    have hsum : (∑ i : Fin (ν + 1), (t i).1 * 2 ^ i.1) =
        (t 0).1 + 2 * ∑ j : Fin ν, (t j.succ).1 * 2 ^ j.1 := by
      rw [Fin.sum_univ_succ, mul_sum]
      have h0 : (t 0).1 * 2 ^ (0 : Fin (ν + 1)).1 = (t 0).1 := by simp
      rw [h0]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    have ht0 : (t 0).1 ≤ 1 := ht 0
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hsum, pow_succ']; omega
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [hsum]; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
      · rw [hsum, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv2 : ((t 0).1 + 2 * ∑ k : Fin ν, (t k.succ).1 * 2 ^ k.1) / 2 =
            ∑ k : Fin ν, (t k.succ).1 * 2 ^ k.1 := by omega
        rw [hdiv2]; exact ih.2 j

/-- Equivalence between the support set $\Pi_\nu$ (`cubeSupport`) and the unit hypercube
$\{t \in \mathcal{L}_\nu \mid \forall i, t_i \le 1\}$ (``). -/
theorem cubeSupport_eq_set {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (t : ∀ i : Fin ν, Fin (L i)) :
    (∃ k : Fin (2 ^ ν - 1 + 1),
        (cubeSupport hν L hL).pos k =
          (latticeIdx L (fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)) t).1) ↔
      ∀ i : Fin ν, (t i).1 ≤ 1 := by
  have hLpos : ∀ i, 0 < L i := fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)
  constructor
  · rintro ⟨k, hk⟩
    let s : ∀ i : Fin ν, Fin (L i) := fun i ↦
      ⟨(k.1 / 2 ^ i.1) % 2, Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.zero_lt_two) (hL i)⟩
    have hs_eq : (latticeIdx L hLpos s).1 = (cubeSupport hν L hL).pos k := by
      rw [latticeIdx_apply, cubeSupport_pos_apply, cubePos_def]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [s]
      rcases Nat.mod_two_eq_zero_or_one (k.1 / 2 ^ i.1) with h | h <;> simp [h]
    have hst : s = t := (latticeIdx L hLpos).injective (Fin.ext (hs_eq.trans hk))
    intro i
    rw [← hst]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ Nat.zero_lt_two)
  · intro ht
    have hbin := binaryTuple_encode_lt_and_bits ν L t ht
    have hpow : 1 ≤ 2 ^ ν := Nat.one_le_pow ν 2 Nat.zero_lt_two
    let k : Fin (2 ^ ν - 1 + 1) := ⟨∑ i : Fin ν, (t i).1 * 2 ^ i.1, by omega⟩
    refine ⟨k, ?_⟩
    rw [cubeSupport_pos_apply, cubePos_def, latticeIdx_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hbin.2 i]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ht i) with hval | hval <;> simp [hval]

/-- Exact characterization of $\Phi(\Pi_\nu)$ (``): when $2 \le \nu \implies
3 \le L_0$, the shift-interior indices are precisely the even indices
$\omega^0, \omega^2, \dots, \omega^{2^\nu - 2}$. -/
theorem cubeSupport_phiSet {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) (k : Fin (2 ^ ν - 1)) :
    k ∈ (cubeSupport hν L hL).phiSet ↔ Even k.1 := by
  have hk_lt_orig : k.1 < 2 ^ ν - 1 := k.isLt
  obtain ⟨ν', rfl⟩ := Nat.exists_eq_add_of_le' hν
  rw [Support.mem_phiSet_iff, cubeSupport_pos_apply, cubeSupport_pos_apply,
    cubePos_succ, cubePos_succ]
  simp only [Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro h
    by_contra hnot
    rw [Nat.even_iff] at hnot
    have hodd : k.1 % 2 = 1 := by omega
    rcases Nat.eq_zero_or_pos ν' with rfl | hν'
    · have hk0 : k.1 = 0 := by norm_num at hk_lt_orig; omega
      omega
    · have hL3 : 3 ≤ L 0 := hL0 (by omega)
      have hk_lt : k.1 < 2 * 2 ^ ν' - 1 := by rw [← pow_succ']; exact hk_lt_orig
      have hk_div : k.1 / 2 + 1 < 2 ^ ν' := by omega
      have hmono := cubePos_strictMono (fun j ↦ L j.succ) (fun j ↦ hL j.succ)
        (Nat.lt_add_one (k.1 / 2)) hk_div
      have hmod1 : (k.1 + 1) % 2 = 0 := by omega
      have hdiv1 : (k.1 + 1) / 2 = k.1 / 2 + 1 := by omega
      rw [hmod1, hdiv1, hodd] at h
      have hmul : L 0 * cubePos ν' (fun j ↦ L j.succ) (k.1 / 2) + L 0 ≤
          L 0 * cubePos ν' (fun j ↦ L j.succ) (k.1 / 2 + 1) := by
        have hmul0 := Nat.mul_le_mul_left (L 0) hmono
        rwa [Nat.mul_succ] at hmul0
      omega
  · intro hev
    have hmod0 : k.1 % 2 = 0 := Nat.even_iff.mp hev
    have hmod1 : (k.1 + 1) % 2 = 1 := by omega
    have hdiv1 : (k.1 + 1) / 2 = k.1 / 2 := by omega
    rw [hmod0, hmod1, hdiv1]; ring

/-- Bijection between $\Phi(\Pi_\nu)$ and $\mathrm{Fin}(2^{\nu - 1})$ indexing
$\phi^1, \dots, \phi^{2^{\nu - 1}}$. -/
def cubePhiEquiv {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) :
    (cubeSupport hν L hL).phiSubtype ≃ Fin (2 ^ (ν - 1)) where
  toFun φ := ⟨φ.1.1 / 2, by
    have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = ν - 1 + 1 by omega, pow_succ']
    have hlt := φ.1.isLt; omega⟩
  invFun m := ⟨⟨2 * m.1, by
    have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = ν - 1 + 1 by omega, pow_succ']
    have hm := m.isLt; omega⟩, (cubeSupport_phiSet hν L hL hL0 _).mpr ⟨m.1, by ring⟩⟩
  left_inv φ := by
    ext
    have hev : φ.1.1 % 2 = 0 := Nat.even_iff.mp ((cubeSupport_phiSet hν L hL hL0 φ.1).mp φ.2)
    dsimp; omega
  right_inv m := by ext; dsimp; omega

@[simp]
lemma cubePhiEquiv_symm_apply {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) (m : Fin (2 ^ (ν - 1))) :
    ((cubePhiEquiv hν L hL hL0).symm m).1.1 = 2 * m.1 := by
  rw [cubePhiEquiv]; rfl

theorem cubeSupport_phiSet_card {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) :
    (cubeSupport hν L hL).phiSet.card = 2 ^ (ν - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (cubePhiEquiv hν L hL hL0), Fintype.card_fin]

/-- Profile weight vector $W$ on $\Phi(\Pi_\nu)$ parametrized by $2^{\nu - 1}$ spins
(`Fin (2 ^ (ν - 1)) → Bool`) (``). -/
def cubeProfile {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) (W_phi : (Fin (2 ^ (ν - 1)) → Bool) → ℝ) :
    ((cubeSupport hν L hL).phiSubtype → Bool) → ℝ :=
  fun τ ↦ W_phi (fun m ↦ τ ((cubePhiEquiv hν L hL hL0).symm m))

lemma cubeProfile_def {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) (W_phi : (Fin (2 ^ (ν - 1)) → Bool) → ℝ)
    (τ : (cubeSupport hν L hL).phiSubtype → Bool) :
    cubeProfile hν L hL hL0 W_phi τ = W_phi (fun m ↦ τ ((cubePhiEquiv hν L hL hL0).symm m)) := by
  rw [cubeProfile]

@[simp]
lemma reducedProfileVec_cubeProfile {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, hν⟩) (W_phi : (Fin (2 ^ (ν - 1)) → Bool) → ℝ)
    (σ : Fin (2 ^ ν - 1) → Bool) :
    reducedProfileVec (cubeSupport hν L hL) (cubeProfile hν L hL hL0 W_phi) σ =
      W_phi (fun m ↦ σ ((cubePhiEquiv hν L hL hL0).symm m).1) := by
  rw [reducedProfileVec_def, cubeProfile_def]

private lemma cube_rank_pos {ν : ℕ} (hν : 2 ≤ ν) : 1 ≤ 2 ^ ν - 1 := by
  have : 4 ≤ 2 ^ ν := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ν := Nat.pow_le_pow_right Nat.zero_lt_two hν
  omega

/-- Right eigenvector theorem for the $\nu$-dimensional cube (``,
``, ``), for $\nu \ge 2$ (so $1 \le 2^\nu - 1$). -/
theorem cube_eigenvector_eq {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport (by omega : 1 ≤ ν) L hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν - 1)) → ℝ) :
    let ω := cubeSupport (by omega : 1 ≤ ν) L hL
    transferMatrix ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) *ᵥ
        liftedEigenvector ω W =
      disorderLambdaMax ω W K_free • liftedEigenvector ω W :=
  transferMatrix_mulVec_liftedEigenvector (cube_rank_pos hν) _ hW K_free

/-- Perron root theorem for the $\nu$-dimensional cube (``). -/
theorem cube_perronRoot_eq {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport (by omega : 1 ≤ ν) L hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν - 1)) → ℝ) :
    let ω := cubeSupport (by omega : 1 ≤ ν) L hL
    (transferMatrix ω
        (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))).perronRoot =
      disorderLambdaMax ω W K_free :=
  perronRoot_transferMatrix_disorder (cube_rank_pos hν) _ hW K_free

/-- Exact thermodynamic-limit free energy for the $\nu$-dimensional cube (``). -/
theorem cube_tendsto_freeEnergy {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport (by omega : 1 ≤ ν) L hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν - 1)) → ℝ) :
    let ω := cubeSupport (by omega : 1 ≤ ν) L hL
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ (2 ^ ν - 1) ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) :=
  tendsto_freeEnergy_disorder (cube_rank_pos hν) _ hW K_free

/-- Vanishing of odd-size derived couplings for spin-reversal symmetric $\nu$-cube models
(``). -/
theorem cube_even_odd_eq_zero {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport hν L hL).phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin (2 ^ ν - 1)) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset (2 ^ ν - 1)} (hodd : Odd S.1.card) :
    disorderDerivedCoupling (cubeSupport hν L hL) W K_free S = 0 :=
  disorderDerivedCoupling_odd_eq_zero (cubeSupport hν L hL) hW_sym hK_free hodd

/-- Full even-spin invariance of the combined coupling for the $\nu$-cube
(``). -/
theorem cube_even_isEvenSpinCoupling {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport hν L hL).phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin (2 ^ ν - 1)) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    IsEvenSpinCoupling
      (combinedCoupling K_free (disorderDerivedCoupling (cubeSupport hν L hL) W K_free)) :=
  combinedCoupling_isEven (cubeSupport hν L hL) hW_sym hK_free

/-- Halved even-spin disorder coupling formula for the $\nu$-dimensional cube
(``). -/
theorem cube_even_eq_half_sum {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W : ((cubeSupport (by omega : 1 ≤ ν) L hL).phiSubtype → Bool) → ℝ}
    (hW_sym : IsCentSymmProfile W) {K_free : Finset (Fin (2 ^ ν - 1)) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) {S : NonemptySubset (2 ^ ν - 1)} (heven : Even S.1.card) :
    disorderDerivedCoupling (cubeSupport (by omega : 1 ≤ ν) L hL) W K_free S =
      -(∑ τ : Fin (2 ^ ν - 2) → Bool,
          let στ : Fin (2 ^ ν - 1) → Bool := fun i ↦
            if h : i.1 < 2 ^ ν - 2 then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ * rhsVec (cubeSupport (by omega : 1 ≤ ν) L hL) W K_free στ) /
        (2 : ℝ) ^ (2 ^ ν - 2) := by
  have hr := cube_rank_pos hν
  have hsub : 2 ^ ν - 1 - 1 = 2 ^ ν - 2 := by omega
  rw [disorderDerivedCoupling_even_eq_half_sum hr (cubeSupport (by omega : 1 ≤ ν) L hL)
    hW_sym hK_free heven]
  let e : (Fin (2 ^ ν - 1 - 1) → Bool) ≃ (Fin (2 ^ ν - 2) → Bool) :=
    Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hsub)
  have hsum : (∑ τ : Fin (2 ^ ν - 1 - 1) → Bool,
        let στ : Fin (2 ^ ν - 1) → Bool := fun i ↦
          if h : i.1 < 2 ^ ν - 1 - 1 then τ ⟨i.1, h⟩ else true
        isingSpinProd S.1 στ * rhsVec (cubeSupport (by omega : 1 ≤ ν) L hL) W K_free στ) =
      ∑ τ : Fin (2 ^ ν - 2) → Bool,
        let στ : Fin (2 ^ ν - 1) → Bool := fun i ↦
          if h : i.1 < 2 ^ ν - 2 then τ ⟨i.1, h⟩ else true
        isingSpinProd S.1 στ * rhsVec (cubeSupport (by omega : 1 ≤ ν) L hL) W K_free στ := by
    refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
    have hfn : (fun i : Fin (2 ^ ν - 1) ↦ if h : i.1 < 2 ^ ν - 1 - 1 then τ ⟨i.1, h⟩ else true) =
        (fun i : Fin (2 ^ ν - 1) ↦ if h : i.1 < 2 ^ ν - 2 then e τ ⟨i.1, h⟩ else true) := by
      ext i; by_cases hi : i.1 < 2 ^ ν - 2
      · rw [dite_eq_left (by omega), dite_eq_left hi]; simp [e, Equiv.piCongrLeft, finCongr]
      · rw [dite_eq_right (by omega), dite_eq_right hi]
    dsimp only; rw [hfn]
  rw [hsum, hsub]

end NuDimCube

/-! ### 2. 2D cube model, general case (``) -/

section Cube2DGeneral

/-- Erratum record for Section 4.1 (`arXiv:2103.08425v1`, line 1485): the 2D unit cube
$\Pi_2 = \{\omega^0, \omega^1, \omega^2, \omega^3\}$ has rank $r = |\Pi_2| - 1 = 2^2 - 1 = 3$,
not $r = 2$. -/
theorem cube2D_rank_eq_three : 2 ^ 2 - 1 = 3 := by norm_num

/-- Support $\Pi_2 = \{0, 1, L_0, L_0 + 1\}$ of rank $r = 3$ for the 2D cube model
(``). -/
def cube2DSupport (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) : Support 3 :=
  cubeSupport (by norm_num : 1 ≤ 2) L fun i ↦ by
    fin_cases i
    · exact Nat.le_trans (by norm_num) hL0
    · exact hL1

lemma cube2DSupport_iMax (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    (cube2DSupport L hL0 hL1).iMax = L 0 + 1 := by
  rw [cube2DSupport, cubeSupport_iMax_def, Fin.sum_univ_two, latticeStride_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, latticeStride_succ, Fin.castSucc_zero,
    latticeStride_zero]
  ring

lemma cube2DSupport_pos (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    (cube2DSupport L hL0 hL1).pos 0 = 0 ∧
      (cube2DSupport L hL0 hL1).pos 1 = 1 ∧
      (cube2DSupport L hL0 hL1).pos 2 = L 0 ∧
      (cube2DSupport L hL0 hL1).pos 3 = L 0 + 1 := by
  simp only [cube2DSupport, cubeSupport_pos_apply, cubePos_def, Fin.sum_univ_two,
    latticeStride_zero, show (1 : Fin 2) = (0 : Fin 1).succ from rfl, latticeStride_succ,
    Fin.castSucc_zero]
  simp [add_comm]

theorem cube2DSupport_phiSet (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (k : Fin 3) :
    k ∈ (cube2DSupport L hL0 hL1).phiSet ↔ k = 0 ∨ k = 2 := by
  rw [cube2DSupport, cubeSupport_phiSet _ L _ (fun _ ↦ hL0)]
  fin_cases k <;> decide

/-- Four-parameter eigenvector profile on $\Phi(\Pi_2) = \{\omega^0, \omega^2\}$
matching `(2D_eigenvector_1)` with parameters $(W_0, W_1, W_3, W_4)$. -/
def cube2DProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) : ((cube2DSupport L hL0 hL1).phiSubtype → Bool) → ℝ :=
  fun τ ↦
    if τ ⟨2, (cube2DSupport_phiSet L hL0 hL1 2).mpr (Or.inr rfl)⟩ then
      if τ ⟨0, (cube2DSupport_phiSet L hL0 hL1 0).mpr (Or.inl rfl)⟩ then W₀ else W₁
    else
      if τ ⟨0, (cube2DSupport_phiSet L hL0 hL1 0).mpr (Or.inl rfl)⟩ then W₃ else W₄

lemma cube2DProfile_def (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (τ : (cube2DSupport L hL0 hL1).phiSubtype → Bool) :
    cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄ τ =
      if τ ⟨2, (cube2DSupport_phiSet L hL0 hL1 2).mpr (Or.inr rfl)⟩ then
        if τ ⟨0, (cube2DSupport_phiSet L hL0 hL1 0).mpr (Or.inl rfl)⟩ then W₀ else W₁
      else
        if τ ⟨0, (cube2DSupport_phiSet L hL0 hL1 0).mpr (Or.inl rfl)⟩ then W₃ else W₄ := by
  rw [cube2DProfile]

@[simp]
lemma reducedProfileVec_cube2DProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (σ : Fin 3 → Bool) :
    reducedProfileVec (cube2DSupport L hL0 hL1)
        (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) σ =
      if σ 2 then (if σ 0 then W₀ else W₁) else (if σ 0 then W₃ else W₄) := by
  rw [reducedProfileVec_def, cube2DProfile_def]

@[simp]
private lemma shiftedProfileVec_cube2DProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (σ : Fin 3 → Bool) :
    shiftedProfileVec (cube2DSupport L hL0 hL1)
        (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) σ =
      if σ 2 then (if σ 0 then W₀ else W₁) else (if σ 0 then W₃ else W₄) := by
  rw [shiftedProfileVec_def, cube2DProfile_def]

theorem reducedProfileVec_cube2DProfile_eq_formula (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (σ : Fin 3 → Bool) :
    reducedProfileVec (cube2DSupport L hL0 hL1)
        (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) σ =
      (W₀ * (isingSpin (σ 0) + 1) / 2 + W₁ * (1 - isingSpin (σ 0)) / 2) *
          (1 + isingSpin (σ 2)) / 2 +
        (W₃ * (isingSpin (σ 0) + 1) / 2 + W₄ * (1 - isingSpin (σ 0)) / 2) *
          (1 - isingSpin (σ 2)) / 2 := by
  rw [reducedProfileVec_cube2DProfile]
  cases σ 0 <;> cases σ 2 <;> simp <;> ring

lemma cube2DProfile_pos {L : Fin 2 → ℕ} {hL0 : 3 ≤ L 0} {hL1 : 2 ≤ L 1}
    {W₀ W₁ W₃ W₄ : ℝ} (h₀ : 0 < W₀) (h₁ : 0 < W₁) (h₃ : 0 < W₃) (h₄ : 0 < W₄)
    (τ : (cube2DSupport L hL0 hL1).phiSubtype → Bool) :
    0 < cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄ τ := by
  rw [cube2DProfile_def]
  split_ifs <;> assumption

private lemma sum_bool_pow2_lt :
    ∀ (n : ℕ) (f : Fin n → Bool), (∑ i : Fin n, (if f i then 0 else 1) * 2 ^ i.1) < 2 ^ n
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, pow_succ']
    have hf := sum_bool_pow2_lt n (fun i ↦ f i.castSucc)
    have hlast : (if f (Fin.last n) then 0 else 1) * 2 ^ (Fin.last n).1 ≤ 2 ^ n := by
      rw [Fin.val_last]; split_ifs <;> omega
    simp only [Fin.val_castSucc]
    omega

/-- Block-alternation structure of the lifted eigenvector $\overrightarrow{V}$
(``): the first $2^{L_0}$ entries alternate $W_0, W_1$ and the second
$2^{L_0}$ entries alternate $W_3, W_4$. (Here `L 0` denotes $L_1$ in 0-based indexing.) -/
theorem liftedEigenvector_cube2D_blocks (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (p : Fin (cube2DSupport L hL0 hL1).iMax → Bool) :
    liftedEigenvector (cube2DSupport L hL0 hL1) (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) p =
      if (spinTupleToFinIdx (cube2DSupport L hL0 hL1).iMax p).1 < 2 ^ L 0 then
        if Even (spinTupleToFinIdx (cube2DSupport L hL0 hL1).iMax p).1 then W₀ else W₁
      else
        if Even (spinTupleToFinIdx (cube2DSupport L hL0 hL1).iMax p).1 then W₃ else W₄ := by
  let ω := cube2DSupport L hL0 hL1
  have hiMax : ω.iMax = L 0 + 1 := cube2DSupport_iMax L hL0 hL1
  have hpos := cube2DSupport_pos L hL0 hL1
  have hiMax0 : 0 < (cube2DSupport L hL0 hL1).iMax := by
    change 0 < ω.iMax; rw [hiMax]; omega
  have hiMaxL0 : L 0 < (cube2DSupport L hL0 hL1).iMax := by
    change L 0 < ω.iMax; rw [hiMax]; omega
  have hp0_eq : p ⟨ω.pos (0 : Fin 3).castSucc, ω.pos_lt_iMax 0⟩ = p ⟨0, hiMax0⟩ :=
    congrArg p (Fin.ext hpos.1)
  have hp2_eq : p ⟨ω.pos (2 : Fin 3).castSucc, ω.pos_lt_iMax 2⟩ = p ⟨L 0, hiMaxL0⟩ :=
    congrArg p (Fin.ext hpos.2.2.1)
  have heq_idx :
      liftedEigenvector ω (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) p =
        if p ⟨L 0, hiMaxL0⟩ then (if p ⟨0, hiMax0⟩ then W₀ else W₁)
        else (if p ⟨0, hiMax0⟩ then W₃ else W₄) := by
    rw [liftedEigenvector_def, cube2DProfile_def]
    simp only [hp0_eq, hp2_eq]
  have hidx_sum : (spinTupleToFinIdx ω.iMax p).1 =
      ∑ k : Fin (L 0 + 1),
        (if p ⟨k.1, by change k.1 < ω.iMax; rw [hiMax]; exact k.2⟩ then 0 else 1) * 2 ^ k.1 := by
    rw [spinTupleToFinIdx_apply]
    refine Fintype.sum_equiv (finCongr hiMax) _ _ (fun k ↦ by rfl)
  have heven_iff : Even (spinTupleToFinIdx ω.iMax p).1 ↔ p ⟨0, hiMax0⟩ = true := by
    rw [hidx_sum, Fin.sum_univ_succ]
    have hrest : 2 ∣ ∑ i : Fin (L 0),
        (if p ⟨i.succ.1, by change i.succ.1 < ω.iMax; rw [hiMax]; exact i.succ.2⟩
          then 0 else 1) * 2 ^ i.succ.1 :=
      Finset.dvd_sum fun i _ ↦ by
        have hpow : 2 ^ i.succ.1 = 2 * 2 ^ i.1 := by rw [Fin.val_succ, pow_succ']
        rw [hpow]
        exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    obtain ⟨m, hm⟩ := hrest
    have hpow0 : 2 ^ (0 : Fin (L 0 + 1)).1 = 1 := rfl
    rw [hm, hpow0, mul_one]
    have h0_eq : p ⟨(0 : Fin (L 0 + 1)).1,
        by change (0 : Fin (L 0 + 1)).1 < ω.iMax; rw [hiMax]; exact (0 : Fin (L 0 + 1)).2⟩ =
        p ⟨0, hiMax0⟩ := rfl
    rw [h0_eq]
    cases p ⟨0, hiMax0⟩ <;> simp [Nat.even_iff]
  have hlt_iff : (spinTupleToFinIdx ω.iMax p).1 < 2 ^ L 0 ↔ p ⟨L 0, hiMaxL0⟩ = true := by
    rw [hidx_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfront : (∑ i : Fin (L 0),
        (if p ⟨i.1, by change i.1 < ω.iMax; rw [hiMax]; omega⟩ then 0 else 1) * 2 ^ i.1) <
        2 ^ L 0 :=
      sum_bool_pow2_lt (L 0) (fun i ↦ p ⟨i.1, by change i.1 < ω.iMax; rw [hiMax]; omega⟩)
    split_ifs with hL
    · rw [zero_mul, add_zero]; exact ⟨fun _ ↦ hL, fun _ ↦ hfront⟩
    · rw [one_mul]; exact ⟨fun hlt ↦ by omega, fun ht ↦ absurd ht hL⟩
  change liftedEigenvector ω (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) p =
    if (spinTupleToFinIdx ω.iMax p).1 < 2 ^ L 0 then
      if Even (spinTupleToFinIdx ω.iMax p).1 then W₀ else W₁
    else
      if Even (spinTupleToFinIdx ω.iMax p).1 then W₃ else W₄
  rw [heq_idx]
  by_cases hpL : p ⟨L 0, hiMaxL0⟩ = true <;> by_cases hp0 : p ⟨0, hiMax0⟩ = true <;>
    simp [hpL, hp0, hlt_iff, heven_iff]

/-- Equivalence between `cube2DSupport` with `W₃ = W₀, W₄ = W₁` and the 3D-simplex eigenvector
ansatz depending only on $\sigma_{\omega^0}$ (`main.tex` line 1509). -/
theorem cube2DProfile_simplex_special_case (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ : ℝ) (σ : Fin 3 → Bool) :
    reducedProfileVec (cube2DSupport L hL0 hL1)
        (cube2DProfile L hL0 hL1 W₀ W₁ W₀ W₁) σ =
      if σ 0 then W₀ else W₁ := by
  rw [reducedProfileVec_cube2DProfile]
  cases σ 2 <;> simp

/-- Strict separation from the 3D-simplex eigenvector ansatz (`main.tex` line 1509): whenever
$W_0 \ne W_3$, the 2D cube eigenvector depends genuinely on $\sigma_{\omega^2}$. -/
theorem cube2DProfile_not_simplex_of_ne (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    {W₀ W₁ W₃ W₄ : ℝ} (hne : W₀ ≠ W₃) :
    ∃ σ₁ σ₂ : Fin 3 → Bool, σ₁ 0 = σ₂ 0 ∧
      reducedProfileVec (cube2DSupport L hL0 hL1) (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) σ₁ ≠
        reducedProfileVec (cube2DSupport L hL0 hL1) (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) σ₂ := by
  refine ⟨![true, true, true], ![true, true, false], rfl, ?_⟩
  simp [reducedProfileVec_cube2DProfile, hne]

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ σ : Fin 3 → Bool, f σ =
      f ![true, true, true] + f ![false, true, true] +
      f ![true, false, true] + f ![false, false, true] +
      f ![true, true, false] + f ![false, true, false] +
      f ![true, false, false] + f ![false, false, false] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    ⟨fun p ↦ ![p.1, p.2.1, p.2.2], fun σ ↦ (σ 0, σ 1, σ 2),
      fun ⟨_, _, _⟩ ↦ rfl, fun σ ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [e, Equiv.coe_fn_mk]; ring

private lemma sum_nonAllTrue3 (f : (Fin 3 → Bool) → ℝ) (hf : f (fun _ ↦ true) = 0) :
    ∑ σ : NonAllTrueBool 3, f σ.1 =
      f ![false, true, true] + f ![true, false, true] + f ![false, false, true] +
      f ![true, true, false] + f ![false, true, false] + f ![true, false, false] +
      f ![false, false, false] := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun σ : Fin 3 → Bool ↦ σ ≠ fun _ ↦ true) f
  have hzero : (∑ σ : { σ : Fin 3 → Bool // ¬ (σ ≠ fun _ ↦ true) }, f σ.1) = 0 :=
    sum_eq_zero fun σ _ ↦ by rw [not_not.mp σ.2, hf]
  rw [hzero, add_zero] at hsplit
  rw [hsplit, sum_fin3_bool]
  have hall : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext i; fin_cases i <;> rfl
  rw [← hall, hf, zero_add]

private lemma isingSpinProd_fin3_simp {S : Finset (Fin 3)} (b0 b1 b2 : Bool) :
    isingSpinProd S ![b0, b1, b2] =
      (if (0 : Fin 3) ∈ S then isingSpin b0 else 1) *
      (if (1 : Fin 3) ∈ S then isingSpin b1 else 1) *
      (if (2 : Fin 3) ∈ S then isingSpin b2 else 1) := by
  have hprod : (∏ i ∈ S, isingSpin (![b0, b1, b2] i)) =
      ∏ i : Fin 3, if i ∈ S then isingSpin (![b0, b1, b2] i) else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [isingSpinProd_def, hprod, Fin.prod_univ_three]
  rfl

/-- Explicit 7-coupling disorder formulas (``) for the 2D unit cube. -/
theorem cube2D_derivedCoupling_explicit {r_ω : Support 3}
    (W : (r_ω.phiSubtype → Bool) → ℝ) (K_free : Finset (Fin 3) → ℝ) :
    let A := rhsVec r_ω W K_free
    let K := disorderDerivedCoupling r_ω W K_free
    K ⟨{0}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] + A ![true, false, true] +
        (-1 : ℝ) * A ![false, false, true] + A ![true, true, false] +
        (-1 : ℝ) * A ![false, true, false] + A ![true, false, false] +
        (-1 : ℝ) * A ![false, false, false])) / 8 ∧
    K ⟨{1}, by simp⟩ = -((A ![false, true, true] + (-1 : ℝ) * A ![true, false, true] +
        (-1 : ℝ) * A ![false, false, true] + A ![true, true, false] +
        A ![false, true, false] + (-1 : ℝ) * A ![true, false, false] +
        (-1 : ℝ) * A ![false, false, false])) / 8 ∧
    K ⟨{2}, by simp⟩ = -((A ![false, true, true] + A ![true, false, true] +
        A ![false, false, true] + (-1 : ℝ) * A ![true, true, false] +
        (-1 : ℝ) * A ![false, true, false] + (-1 : ℝ) * A ![true, false, false] +
        (-1 : ℝ) * A ![false, false, false])) / 8 ∧
    K ⟨{0, 1}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] +
        (-1 : ℝ) * A ![true, false, true] + A ![false, false, true] +
        A ![true, true, false] + (-1 : ℝ) * A ![false, true, false] +
        (-1 : ℝ) * A ![true, false, false] + A ![false, false, false])) / 8 ∧
    K ⟨{0, 2}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] + A ![true, false, true] +
        (-1 : ℝ) * A ![false, false, true] + (-1 : ℝ) * A ![true, true, false] +
        A ![false, true, false] + (-1 : ℝ) * A ![true, false, false] +
        A ![false, false, false])) / 8 ∧
    K ⟨{1, 2}, by simp⟩ = -((A ![false, true, true] + (-1 : ℝ) * A ![true, false, true] +
        (-1 : ℝ) * A ![false, false, true] + (-1 : ℝ) * A ![true, true, false] +
        (-1 : ℝ) * A ![false, true, false] + A ![true, false, false] +
        A ![false, false, false])) / 8 ∧
    K ⟨{0, 1, 2}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] +
        (-1 : ℝ) * A ![true, false, true] + A ![false, false, true] +
        (-1 : ℝ) * A ![true, true, false] + A ![false, true, false] +
        A ![true, false, false] + (-1 : ℝ) * A ![false, false, false])) / 8 := by
  intro A K
  have hsum : ∀ S : NonemptySubset 3,
      K S = -(isingSpinProd S.1 ![false, true, true] * A ![false, true, true] +
        isingSpinProd S.1 ![true, false, true] * A ![true, false, true] +
        isingSpinProd S.1 ![false, false, true] * A ![false, false, true] +
        isingSpinProd S.1 ![true, true, false] * A ![true, true, false] +
        isingSpinProd S.1 ![false, true, false] * A ![false, true, false] +
        isingSpinProd S.1 ![true, false, false] * A ![true, false, false] +
        isingSpinProd S.1 ![false, false, false] * A ![false, false, false]) / 8 := by
    intro S
    rw [show K S = disorderDerivedCoupling r_ω W K_free S from rfl, disorderDerivedCoupling_def,
      sum_nonAllTrue3 (fun σ ↦ isingSpinProd S.1 σ * rhsVec r_ω W K_free σ) (by simp)]
    norm_num; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hsum]
      simp only [isingSpinProd_fin3_simp, mem_insert, mem_singleton]
      norm_num

private lemma freeBoundaryEnergy_cube2D_eval (K_free : Finset (Fin 3) → ℝ)
    (τ : Fin 3 → Bool) (s3 : Bool) :
    freeBoundaryEnergy K_free τ s3 =
      (K_free ∅ + K_free {0} * isingSpin (τ 0) + K_free {1} * isingSpin (τ 1) +
        K_free {2} * isingSpin (τ 2) + K_free {0, 1} * isingSpin (τ 0) * isingSpin (τ 1) +
        K_free {0, 2} * isingSpin (τ 0) * isingSpin (τ 2) +
        K_free {1, 2} * isingSpin (τ 1) * isingSpin (τ 2) +
        K_free {0, 1, 2} * isingSpin (τ 0) * isingSpin (τ 1) * isingSpin (τ 2)) *
        isingSpin s3 := by
  rw [freeBoundaryEnergy_def]
  have hpow : (univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hisp : ∀ S : Finset (Fin 3), isingSpinProd S τ = isingSpinProd S ![τ 0, τ 1, τ 2] := by
    intro S; rw [isingSpinProd_def, isingSpinProd_def]
    refine prod_congr rfl fun i _ ↦ ?_; fin_cases i <;> rfl
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hisp, isingSpinProd_fin3_simp, mem_insert, mem_singleton]
  norm_num
  ring

/-- Explicit right-hand side vector $A_{(\sigma_{\omega^0},\sigma_{\omega^1},\sigma_{\omega^2})}$
for the 2D unit cube (``), in terms of $(W_0, W_1, W_3, W_4)$. -/
theorem cube2D_rhsVec_explicit (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ W₃ W₄ : ℝ) (K_free : Finset (Fin 3) → ℝ) (σ : Fin 3 → Bool) :
    let w : Bool → Bool → ℝ :=
      fun a b ↦ if b then (if a then W₀ else W₁) else (if a then W₃ else W₄)
    let E : Bool → Bool → Bool → Bool → ℝ := fun s0 s1 s2 s3 ↦
      (K_free ∅ + K_free {0} * isingSpin s0 + K_free {1} * isingSpin s1 +
        K_free {2} * isingSpin s2 + K_free {0, 1} * isingSpin s0 * isingSpin s1 +
        K_free {0, 2} * isingSpin s0 * isingSpin s2 +
        K_free {1, 2} * isingSpin s1 * isingSpin s2 +
        K_free {0, 1, 2} * isingSpin s0 * isingSpin s1 * isingSpin s2) * isingSpin s3
    rhsVec (cube2DSupport L hL0 hL1) (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) K_free σ =
      Real.log (Real.exp (E (σ 0) (σ 1) (σ 2) true) * w (σ 1) true +
        Real.exp (E (σ 0) (σ 1) (σ 2) false) * w (σ 1) false) -
      Real.log (Real.exp (E true true true true) * W₀ +
        Real.exp (E true true true false) * W₃) +
      Real.log W₀ - Real.log (w (σ 0) (σ 2)) := by
  intro w E
  rw [rhsVec_def]
  simp only [Fintype.sum_bool, shiftedProfileVec_cube2DProfile, reducedProfileVec_cube2DProfile,
    freeBoundaryEnergy_cube2D_eval]
  dsimp only [E, w]
  have ha0t : (if hk : (0 : Fin 3).1 + 1 < 3 then σ ⟨(0 : Fin 3).1 + 1, hk⟩ else true) = σ 1 := rfl
  have ha0f : (if hk : (0 : Fin 3).1 + 1 < 3 then σ ⟨(0 : Fin 3).1 + 1, hk⟩ else false) = σ 1 := rfl
  have ha2t : (if hk : (2 : Fin 3).1 + 1 < 3 then σ ⟨(2 : Fin 3).1 + 1, hk⟩ else true) = true := rfl
  have ha2f :
      (if hk : (2 : Fin 3).1 + 1 < 3 then σ ⟨(2 : Fin 3).1 + 1, hk⟩ else false) = false := rfl
  have hb0t : (if _ : (0 : Fin 3).1 + 1 < 3 then true else true) = true := rfl
  have hb0f : (if _ : (0 : Fin 3).1 + 1 < 3 then true else false) = true := rfl
  have hb2t : (if _ : (2 : Fin 3).1 + 1 < 3 then true else true) = true := rfl
  have hb2f : (if _ : (2 : Fin 3).1 + 1 < 3 then true else false) = false := rfl
  rw [ha0t, ha0f, ha2t, ha2f, hb0t, hb0f, hb2t, hb2f]
  cases σ 1 <;> simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_true, isingSpin_false]

/-! #### 2D Cube Numerical Example (``) -/

/-- Free interaction parameters for the Section 4.1 2D cube numerical example
(``): $K_{\omega^0\omega^1\omega^2\omega^3} = 1.0123$,
$K_{\omega^0\omega^1\omega^3} = -0.013$, $K_{\omega^0\omega^2\omega^3} = 1.5$,
$K_{\omega^0\omega^3} = 0.693$, $K_{\omega^1\omega^2\omega^3} = 0.64$,
$K_{\omega^1\omega^3} = 0.13$, $K_{\omega^2\omega^3} = 0.23$, $K_{\omega^3} = 1.3$. -/
noncomputable def cube2DExampleKFree : Finset (Fin 3) → ℝ
  | S =>
    if S = {0, 1, 2} then 10123 / 10000
    else if S = {0, 1} then -13 / 1000
    else if S = {0, 2} then 3 / 2
    else if S = {0} then 693 / 1000
    else if S = {1, 2} then 64 / 100
    else if S = {1} then 13 / 100
    else if S = {2} then 23 / 100
    else if S = ∅ then 13 / 10
    else 0

/-- Eigenvector profile for the Section 4.1 2D cube numerical example with
$W_0 = 1$, $W_1 = 9$, $W_3 = 0.03$, $W_4 = 2.4$ (correcting the print labels
$W_2, W_3$ in `main.tex` lines 1528--1529). -/
noncomputable def cube2DExampleProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    ((cube2DSupport L hL0 hL1).phiSubtype → Bool) → ℝ :=
  cube2DProfile L hL0 hL1 1 9 (3 / 100) (24 / 10)

lemma cube2DExampleProfile_pos (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (τ : (cube2DSupport L hL0 hL1).phiSubtype → Bool) :
    0 < cube2DExampleProfile L hL0 hL1 τ :=
  cube2DProfile_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) τ

private def exOkIvl (n₁ n₂ : ℤ) (u₁ u₂ : ℕ) (aLo aHi : ℤ) : Bool :=
  decide ((expIvlQ aLo 100000000000000).2 * 100 ≤
      u₁ * (expIvlQ n₁ 10000).1 + u₂ * (expIvlQ n₂ 10000).1) &&
  decide (u₁ * (expIvlQ n₁ 10000).2 + u₂ * (expIvlQ n₂ 10000).2 ≤
      (expIvlQ aHi 100000000000000).1 * 100)

private def exOkWIvl (u : ℕ) (aLo aHi : ℤ) : Bool :=
  decide ((expIvlQ aLo 100000000000000).2 * 100 ≤
      u * (expIvlQ 0 1).1 + 0 * (expIvlQ 0 1).1) &&
  decide (u * (expIvlQ 0 1).2 + 0 * (expIvlQ 0 1).2 ≤
      (expIvlQ aHi 100000000000000).1 * 100)

private def cube2DCheckAll : Bool :=
  exOkIvl 54923 (-54923) 100 3 549230050882680 549230050882681 &&
  exOkIvl (-12723) 12723 100 3 (-94866411624085) (-94866411624084) &&
  exOkIvl 19537 (-19537) 900 240 415626832051701 415626832051702 &&
  exOkIvl 17983 (-17983) 900 240 400280912215391 400280912215392 &&
  exOkIvl (-8923) 8923 100 3 (-72787437629566) (-72787437629565) &&
  exOkIvl 23923 (-23923) 100 3 239255069255597 239255069255598 &&
  exOkIvl (-4337) 4337 900 240 225507978495619 225507978495620 &&
  exOkIvl 13617 (-13617) 900 240 357628007182063 357628007182064 &&
  exOkWIvl 900 219722457733621 219722457733622 &&
  exOkWIvl 3 (-350655789731999) (-350655789731998) &&
  exOkWIvl 240 87546873735389 87546873735390

private lemma cube2DCheckAll_eq_true : cube2DCheckAll = true := by decide

private lemma exOkIvl_sound {n₁ n₂ : ℤ} {u₁ u₂ : ℕ} {aLo aHi : ℤ}
    (h : exOkIvl n₁ n₂ u₁ u₂ aLo aHi = true) (hu : 0 < u₁ ∨ 0 < u₂) :
    (aLo : ℝ) / 100000000000000 ≤
      Real.log (((u₁ : ℝ) / 100) * Real.exp ((n₁ : ℝ) / 10000) +
        ((u₂ : ℝ) / 100) * Real.exp ((n₂ : ℝ) / 10000)) ∧
    Real.log (((u₁ : ℝ) / 100) * Real.exp ((n₁ : ℝ) / 10000) +
        ((u₂ : ℝ) / 100) * Real.exp ((n₂ : ℝ) / 10000)) ≤
      (aHi : ℝ) / 100000000000000 := by
  rw [exOkIvl, Bool.and_eq_true] at h
  exact log_two_exp_sum_mem_Icc_of_ivl (by norm_num) (by norm_num) (by norm_num) hu
    (of_decide_eq_true h.1) (of_decide_eq_true h.2)

private lemma exOkWIvl_sound {u : ℕ} {aLo aHi : ℤ}
    (h : exOkWIvl u aLo aHi = true) (hu : 0 < u) :
    (aLo : ℝ) / 100000000000000 ≤ Real.log ((u : ℝ) / 100) ∧
      Real.log ((u : ℝ) / 100) ≤ (aHi : ℝ) / 100000000000000 := by
  rw [exOkWIvl, Bool.and_eq_true] at h
  simpa using log_two_exp_sum_mem_Icc_of_ivl (by norm_num) (by norm_num) (by norm_num)
    (Or.inl hu) (of_decide_eq_true h.1) (of_decide_eq_true h.2)

private lemma cube2D_sum_nonemptySubset (f : NonemptySubset 3 → ℝ) :
    (∑ S : NonemptySubset 3, f S) =
      f ⟨{0}, by simp⟩ + f ⟨{1}, by simp⟩ + f ⟨{2}, by simp⟩ +
      f ⟨{0, 1}, by simp⟩ + f ⟨{0, 2}, by simp⟩ + f ⟨{1, 2}, by simp⟩ +
      f ⟨{0, 1, 2}, by simp⟩ := by
  have hu : (univ : Finset (NonemptySubset 3)) = {⟨{0}, by simp⟩, ⟨{1}, by simp⟩,
      ⟨{2}, by simp⟩, ⟨{0, 1}, by simp⟩, ⟨{0, 2}, by simp⟩, ⟨{1, 2}, by simp⟩,
      ⟨{0, 1, 2}, by simp⟩} := by
    ext ⟨S, hS⟩; simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff]
    revert S hS; decide
  change ∑ S ∈ (univ : Finset (NonemptySubset 3)), f S = _
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma cube2D_exLamLo_dec :
    1391976672764 * expScaleD ≤ (expIvlQ 2106647917355365 800000000000000).1 * 10 ^ 11 := by decide

private lemma cube2D_exLamHi_dec :
    (expIvlQ 2106647917355393 800000000000000).2 * 10 ^ 11 ≤ 1391976672765 * expScaleD := by decide

private lemma cube2DExampleKFree_eval :
    cube2DExampleKFree ∅ = 13 / 10 ∧
    cube2DExampleKFree {0} = 693 / 1000 ∧
    cube2DExampleKFree {1} = 13 / 100 ∧
    cube2DExampleKFree {2} = 23 / 100 ∧
    cube2DExampleKFree {0, 1} = -13 / 1000 ∧
    cube2DExampleKFree {0, 2} = 3 / 2 ∧
    cube2DExampleKFree {1, 2} = 64 / 100 ∧
    cube2DExampleKFree {0, 1, 2} = 10123 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cube2DExampleKFree]
    simp +decide

private lemma cube2D_exE_eval (s0 s1 s2 s3 : Bool) :
    freeBoundaryEnergy cube2DExampleKFree ![s0, s1, s2] s3 =
      ((13 / 10 : ℝ) + (693 / 1000) * isingSpin s0 + (13 / 100) * isingSpin s1 +
        (23 / 100) * isingSpin s2 + (-13 / 1000) * isingSpin s0 * isingSpin s1 +
        (3 / 2) * isingSpin s0 * isingSpin s2 +
        (64 / 100) * isingSpin s1 * isingSpin s2 +
        (10123 / 10000) * isingSpin s0 * isingSpin s1 * isingSpin s2) * isingSpin s3 := by
  rw [freeBoundaryEnergy_cube2D_eval]
  rcases cube2DExampleKFree_eval with ⟨he, h0, h1', h2', h01, h02, h12, h012⟩
  rw [he, h0, h1', h2', h01, h02, h12, h012]
  have h0' : (![s0, s1, s2] : Fin 3 → Bool) 0 = s0 := rfl
  have h1'' : (![s0, s1, s2] : Fin 3 → Bool) 1 = s1 := rfl
  have h2'' : (![s0, s1, s2] : Fin 3 → Bool) 2 = s2 := rfl
  rw [h0', h1'', h2'']

private lemma cube2D_exA_bounds (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    let A := rhsVec (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree
    let D : ℝ := 100000000000000
    ((-841739946245869 : ℝ) / D ≤ A ![false, true, true] ∧
      A ![false, true, true] ≤ (-841739946245866 : ℝ) / D) ∧
    ((-133603218830980 : ℝ) / D ≤ A ![true, false, true] ∧
      A ![true, false, true] ≤ (-133603218830978 : ℝ) / D) ∧
    ((-543444530120684 : ℝ) / D ≤ A ![false, false, true] ∧
      A ![false, false, true] ≤ (-543444530120681 : ℝ) / D) ∧
    ((-293440672774768 : ℝ) / D ≤ A ![true, true, false] ∧
      A ![true, true, false] ≤ (-293440672774765 : ℝ) / D) ∧
    ((-397521855362474 : ℝ) / D ≤ A ![false, true, false] ∧
      A ![false, true, false] ≤ (-397521855362471 : ℝ) / D) ∧
    ((201706651064708 : ℝ) / D ≤ A ![true, false, false] ∧
      A ![true, false, false] ≤ (201706651064711 : ℝ) / D) ∧
    ((-279148917436008 : ℝ) / D ≤ A ![false, false, false] ∧
      A ![false, false, false] ≤ (-279148917436005 : ℝ) / D) ∧
    ((549230050882680 : ℝ) / D ≤
        Real.log (Real.exp (54923 / 10000) + (3 / 100) * Real.exp (-(54923 / 10000))) ∧
      Real.log (Real.exp (54923 / 10000) + (3 / 100) * Real.exp (-(54923 / 10000))) ≤
        (549230050882681 : ℝ) / D) := by
  intro A D
  have hchk := cube2DCheckAll_eq_true
  simp only [cube2DCheckAll, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hw1⟩, hw3⟩, hw4⟩
  have hS_111 := exOkIvl_sound h1 (Or.inl (by norm_num))
  have hS_110 := exOkIvl_sound h2 (Or.inl (by norm_num))
  have hS_101 := exOkIvl_sound h3 (Or.inl (by norm_num))
  have hS_100 := exOkIvl_sound h4 (Or.inl (by norm_num))
  have hS_011 := exOkIvl_sound h5 (Or.inl (by norm_num))
  have hS_010 := exOkIvl_sound h6 (Or.inl (by norm_num))
  have hS_001 := exOkIvl_sound h7 (Or.inl (by norm_num))
  have hS_000 := exOkIvl_sound h8 (Or.inl (by norm_num))
  have hW_1 := exOkWIvl_sound hw1 (by norm_num)
  have hW_3 := exOkWIvl_sound hw3 (by norm_num)
  have hW_4 := exOkWIvl_sound hw4 (by norm_num)
  norm_num at hS_111 hS_110 hS_101 hS_100 hS_011 hS_010 hS_001 hS_000 hW_1 hW_3 hW_4
  have hA_eq : ∀ s0 s1 s2 : Bool,
      A ![s0, s1, s2] =
        Real.log (
          (if s1 then (1 : ℝ) else 9) *
            Real.exp (freeBoundaryEnergy cube2DExampleKFree ![s0, s1, s2] true) +
          (if s1 then (3 : ℝ) / 100 else 12 / 5) *
            Real.exp (freeBoundaryEnergy cube2DExampleKFree ![s0, s1, s2] false)) -
        Real.log (
          (1 : ℝ) *
            Real.exp (freeBoundaryEnergy cube2DExampleKFree ![true, true, true] true) +
          ((3 : ℝ) / 100) *
            Real.exp (freeBoundaryEnergy cube2DExampleKFree ![true, true, true] false)) -
        Real.log (if s2 then (if s0 then 1 else 9) else (if s0 then 3 / 100 else 12 / 5)) := by
    intro s0 s1 s2
    dsimp [A]
    rw [cube2DExampleProfile, cube2D_rhsVec_explicit]
    have h0' : (![s0, s1, s2] : Fin 3 → Bool) 0 = s0 := rfl
    have h1'' : (![s0, s1, s2] : Fin 3 → Bool) 1 = s1 := rfl
    have h2'' : (![s0, s1, s2] : Fin 3 → Bool) 2 = s2 := rfl
    rw [h0', h1'', h2'']
    simp only [Real.log_one, add_zero]
    rcases cube2DExampleKFree_eval with ⟨he, h0, h1', h2', h01, h02, h12, h012⟩
    rw [he, h0, h1', h2', h01, h02, h12, h012, cube2D_exE_eval s0 s1 s2 true,
      cube2D_exE_eval s0 s1 s2 false, cube2D_exE_eval true true true true,
      cube2D_exE_eval true true true false]
    cases s0 <;> cases s1 <;> cases s2 <;> norm_num [isingSpin_true, isingSpin_false, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq := hA_eq false true true
    rw [cube2D_exE_eval false true true true, cube2D_exE_eval false true true false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_011.1, hS_011.2, hS_111.1, hS_111.2, hW_1.1, hW_1.2]
  · have hq := hA_eq true false true
    rw [cube2D_exE_eval true false true true, cube2D_exE_eval true false true false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_101.1, hS_101.2, hS_111.1, hS_111.2]
  · have hq := hA_eq false false true
    rw [cube2D_exE_eval false false true true, cube2D_exE_eval false false true false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_001.1, hS_001.2, hS_111.1, hS_111.2, hW_1.1, hW_1.2]
  · have hq := hA_eq true true false
    rw [cube2D_exE_eval true true false true, cube2D_exE_eval true true false false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_110.1, hS_110.2, hS_111.1, hS_111.2, hW_3.1, hW_3.2]
  · have hq := hA_eq false true false
    rw [cube2D_exE_eval false true false true, cube2D_exE_eval false true false false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_010.1, hS_010.2, hS_111.1, hS_111.2, hW_4.1, hW_4.2]
  · have hq := hA_eq true false false
    rw [cube2D_exE_eval true false false true, cube2D_exE_eval true false false false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_100.1, hS_100.2, hS_111.1, hS_111.2, hW_3.1, hW_3.2]
  · have hq := hA_eq false false false
    rw [cube2D_exE_eval false false false true, cube2D_exE_eval false false false false,
      cube2D_exE_eval true true true true, cube2D_exE_eval true true true false] at hq
    norm_num [isingSpin_true, isingSpin_false] at hq
    constructor <;> linarith only [hq, hS_000.1, hS_000.2, hS_111.1, hS_111.2, hW_4.1, hW_4.2]
  · constructor <;> linarith only [hS_111.1, hS_111.2]

/-- Rigorous certified verification of all 7 derived couplings, $\lambda_{\max}$, and
$-f / (k_B T) = \ln \lambda_{\max}$ for the Section 4.1 2D cube example (``)
to within $10^{-10}$. -/
theorem cube2D_example_values (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    let K := disorderDerivedCoupling (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree
    let lam := disorderLambdaMax (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree
    |K ⟨{0}, by simp⟩ - (-2.2956475107799923)| < 1 / 10 ^ 10 ∧
    |K ⟨{1}, by simp⟩ - 0.9727655738251864| < 1 / 10 ^ 10 ∧
    |K ⟨{2}, by simp⟩ - 0.9379786258612406| < 1 / 10 ^ 10 ∧
    |K ⟨{0, 1}, by simp⟩ - (-0.06890531130394228)| < 1 / 10 ^ 10 ∧
    |K ⟨{0, 2}, by simp⟩ - (-0.8333056330589352)| < 1 / 10 ^ 10 ∧
    |K ⟨{1, 2}, by simp⟩ - (-0.5610350805896709)| < 1 / 10 ^ 10 ∧
    |K ⟨{0, 1, 2}, by simp⟩ - (-1.010841276086467)| < 1 / 10 ^ 10 ∧
    |lam - 13.919766727642834| < 1 / 10 ^ 10 ∧
    |Real.log lam - 2.6333098966942203| < 1 / 10 ^ 10 := by
  rcases cube2D_exA_bounds L hL0 hL1 with
    ⟨hA011, hA101, hA001, hA110, hA010, hA100, hA000, hS_111⟩
  have hKexp := cube2D_derivedCoupling_explicit (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree
  rcases hKexp with ⟨hK0, hK1, hK2, hK01, hK02, hK12, hK012⟩
  have hlog_eq : Real.log (disorderLambdaMax (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree) =
      (∑ S : NonemptySubset 3, disorderDerivedCoupling (cube2DSupport L hL0 hL1)
        (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree S) +
      Real.log (Real.exp ((54923 : ℝ) / 10000) +
        ((3 : ℝ) / 100) * Real.exp (-(54923 / 10000 : ℝ))) := by
    simp only [disorderLambdaMax_def, cube2DExampleProfile, shiftedProfileVec_cube2DProfile,
      reducedProfileVec_cube2DProfile, Fintype.sum_bool]
    have hfbT : freeBoundaryEnergy cube2DExampleKFree (fun _ ↦ true) true =
        (54923 : ℝ) / 10000 := by
      have h1 : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext i; fin_cases i <;> rfl
      rw [h1, cube2D_exE_eval]; norm_num [isingSpin_true]
    have hfbF : freeBoundaryEnergy cube2DExampleKFree (fun _ ↦ true) false =
        -(54923 / 10000 : ℝ) := by
      have h1 : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext i; fin_cases i <;> rfl
      rw [h1, cube2D_exE_eval]; norm_num [isingSpin_true, isingSpin_false]
    have hsum_eq : (Real.exp (freeBoundaryEnergy cube2DExampleKFree (fun _ ↦ true) true) *
          (if (if hk : (2 : Fin 3).1 + 1 < 3 then true else true) then
            (if (if hk : (0 : Fin 3).1 + 1 < 3 then true else true) then (1 : ℝ) else 9)
          else if (if hk : (0 : Fin 3).1 + 1 < 3 then true else true) then 3 / 100
            else 24 / 10) +
        Real.exp (freeBoundaryEnergy cube2DExampleKFree (fun _ ↦ true) false) *
          (if (if hk : (2 : Fin 3).1 + 1 < 3 then true else false) then
            (if (if hk : (0 : Fin 3).1 + 1 < 3 then true else false) then (1 : ℝ) else 9)
          else if (if hk : (0 : Fin 3).1 + 1 < 3 then true else false) then 3 / 100
            else 24 / 10)) =
        Real.exp ((54923 : ℝ) / 10000) +
          ((3 : ℝ) / 100) * Real.exp (-(54923 / 10000 : ℝ)) := by
      rw [hfbT, hfbF, show (if (if hk : (2 : Fin 3).1 + 1 < 3 then true else true) then
            (if (if hk : (0 : Fin 3).1 + 1 < 3 then true else true) then (1 : ℝ) else 9)
          else if (if hk : (0 : Fin 3).1 + 1 < 3 then true else true) then 3 / 100
            else 24 / 10) = 1 from rfl,
        show (if (if hk : (2 : Fin 3).1 + 1 < 3 then true else false) then
            (if (if hk : (0 : Fin 3).1 + 1 < 3 then true else false) then (1 : ℝ) else 9)
          else if (if hk : (0 : Fin 3).1 + 1 < 3 then true else false) then 3 / 100
            else 24 / 10) = 3 / 100 from rfl, mul_one, mul_comm]
    have hden : (if True then (if True then (1 : ℝ) else 9)
        else if True then 3 / 100 else 24 / 10) = 1 := by simp
    have hS111_pos : 0 < Real.exp ((54923 : ℝ) / 10000) +
        ((3 : ℝ) / 100) * Real.exp (-(54923 / 10000 : ℝ)) := by positivity
    rw [hsum_eq, hden, div_one, Real.log_mul (Real.exp_ne_zero _) hS111_pos.ne', Real.log_exp]
  have hsumK_eq :
      (∑ S : NonemptySubset 3, disorderDerivedCoupling (cube2DSupport L hL0 hL1)
        (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree S) =
      (rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![false, true, true] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![true, false, true] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![false, false, true] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![true, true, false] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![false, true, false] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![true, false, false] +
        rhsVec (cube2DSupport L hL0 hL1) (cube2DExampleProfile L hL0 hL1)
          cube2DExampleKFree ![false, false, false]) / 8 := by
    rw [cube2D_sum_nonemptySubset, hK0, hK1, hK2, hK01, hK02, hK12, hK012]; ring
  have hlog_bnd :
      (2106647917355365 : ℝ) / 800000000000000 ≤
        Real.log (disorderLambdaMax (cube2DSupport L hL0 hL1)
          (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree) ∧
      Real.log (disorderLambdaMax (cube2DSupport L hL0 hL1)
        (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree) ≤
        (2106647917355393 : ℝ) / 800000000000000 := by
    rw [hlog_eq, hsumK_eq]
    constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2, hA001.1, hA001.2,
      hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2, hS_111.1, hS_111.2]
  have hexp_lo := (expIvlQ_sound 2106647917355365 800000000000000 (by norm_num)).1
  have hexp_hi := (expIvlQ_sound 2106647917355393 800000000000000 (by norm_num)).2
  have hlam_pos : 0 < disorderLambdaMax (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree :=
    disorderLambdaMax_pos _ (cube2DExampleProfile_pos L hL0 hL1) _
  have hlam_lo : ((expIvlQ 2106647917355365 800000000000000).1 : ℝ) / expScaleD ≤
      disorderLambdaMax (cube2DSupport L hL0 hL1)
        (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree :=
    hexp_lo.trans ((Real.exp_le_exp.mpr hlog_bnd.1).trans_eq (Real.exp_log hlam_pos))
  have hlam_hi : disorderLambdaMax (cube2DSupport L hL0 hL1)
      (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree ≤
      ((expIvlQ 2106647917355393 800000000000000).2 : ℝ) / expScaleD :=
    (Real.exp_log hlam_pos).symm.trans_le ((Real.exp_le_exp.mpr hlog_bnd.2).trans hexp_hi)
  have hEpos : (0 : ℝ) < expScaleD := expScaleD_pos
  have hiv_lo : (13.91976672764 : ℝ) ≤
      ((expIvlQ 2106647917355365 800000000000000).1 : ℝ) / expScaleD := by
    rw [show (13.91976672764 : ℝ) = (1391976672764 : ℝ) / 10 ^ 11 by norm_num,
      div_le_div_iff₀ (by positivity) hEpos]
    exact_mod_cast cube2D_exLamLo_dec
  have hiv_hi : ((expIvlQ 2106647917355393 800000000000000).2 : ℝ) / expScaleD ≤
      (13.91976672765 : ℝ) := by
    rw [show (13.91976672765 : ℝ) = (1391976672765 : ℝ) / 10 ^ 11 by norm_num,
      div_le_div_iff₀ hEpos (by positivity)]
    exact_mod_cast cube2D_exLamHi_dec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK0, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK1, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK2, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK01, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK02, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK12, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [hK012, abs_lt]; constructor <;> linarith only [hA011.1, hA011.2, hA101.1, hA101.2,
      hA001.1, hA001.2, hA110.1, hA110.2, hA010.1, hA010.2, hA100.1, hA100.2, hA000.1, hA000.2]
  · rw [abs_lt]; constructor <;> linarith only [hiv_lo, hlam_lo, hlam_hi, hiv_hi]
  · rw [abs_lt]; constructor <;> linarith only [hlog_bnd.1, hlog_bnd.2]

/-- Thermodynamic-limit free energy corollary for the Section 4.1 2D cube numerical example
(``). -/
theorem cube2D_example_tendsto_freeEnergy (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) :
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 3 (cube2DSupport L hL0 hL1)
            (combinedCoupling cube2DExampleKFree
              (disorderDerivedCoupling (cube2DSupport L hL0 hL1)
                (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree))))
      atTop (𝓝 (Real.log (disorderLambdaMax (cube2DSupport L hL0 hL1)
        (cube2DExampleProfile L hL0 hL1) cube2DExampleKFree))) :=
  tendsto_freeEnergy_disorder (by norm_num) (cube2DSupport L hL0 hL1)
    (cube2DExampleProfile_pos L hL0 hL1) cube2DExampleKFree

/-! #### Remark `remark_2D` (``, ``) -/

/-- Triangular and checkerboard-triangular lattice reduction (``,
``): whenever $K_{\omega^0\omega^3} = K_{\omega^0\omega^1\omega^3} =
K_{\omega^0\omega^2\omega^3} = K_{\omega^0\omega^1\omega^2\omega^3} = 0$, for ALL positive
$(W_0, W_1, W_3, W_4)$:
1. $K_{\omega^0\omega^1} = 0$ and $K_{\omega^0\omega^1\omega^2} = 0$ identically;
2. $K_{\omega^0} = \frac{1}{4}(\ln W_0 - \ln W_1 + \ln W_3 - \ln W_4)$ and
   $K_{\omega^0\omega^2} = \frac{1}{4}(\ln W_0 - \ln W_1 - \ln W_3 + \ln W_4)$;
3. When $W_3 = W_0$ and $W_4 = W_1$ (more generally $W_0 W_4 = W_1 W_3$), $K_{\omega^0\omega^2} = 0$
   as well, reducing to the complete triangular / 3D-simplex eigenvector regime;
4. If additionally $K_{\omega^1\omega^2\omega^3} = 0$, all 3-spin and 4-spin couplings vanish
   (`combinedCoupling` has $0$ on all subsets of cardinality $\ge 3$). -/
theorem remark_2D_triangular_reduction (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    {W₀ W₁ W₃ W₄ : ℝ} (h₀ : 0 < W₀) (h₁ : 0 < W₁) (h₃ : 0 < W₃) (h₄ : 0 < W₄)
    {K_free : Finset (Fin 3) → ℝ} (h03 : K_free {0} = 0) (h013 : K_free {0, 1} = 0)
    (h023 : K_free {0, 2} = 0) (h0123 : K_free {0, 1, 2} = 0) :
    let ω := cube2DSupport L hL0 hL1
    let W := cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄
    let K_der := disorderDerivedCoupling ω W K_free
    let K_full := combinedCoupling K_free K_der
    K_der ⟨{0, 1}, by simp⟩ = 0 ∧
    K_der ⟨{0, 1, 2}, by simp⟩ = 0 ∧
    K_der ⟨{0}, by simp⟩ = (Real.log W₀ - Real.log W₁ + Real.log W₃ - Real.log W₄) / 4 ∧
    K_der ⟨{0, 2}, by simp⟩ = (Real.log W₀ - Real.log W₁ - Real.log W₃ + Real.log W₄) / 4 ∧
    (W₀ * W₄ = W₁ * W₃ → K_der ⟨{0, 2}, by simp⟩ = 0) ∧
    (K_free {1, 2} = 0 → ∀ S : Finset (Fin 4), 3 ≤ S.card → K_full S = 0) := by
  intro ω W K_der K_full
  have hfb_indep : ∀ s0 s1 s2 s3 : Bool,
      freeBoundaryEnergy K_free ![s0, s1, s2] s3 =
        freeBoundaryEnergy K_free ![true, s1, s2] s3 := by
    intro s0 s1 s2 s3
    have h0' : (![s0, s1, s2] : Fin 3 → Bool) 0 = s0 := rfl
    have h1' : (![s0, s1, s2] : Fin 3 → Bool) 1 = s1 := rfl
    have h2' : (![s0, s1, s2] : Fin 3 → Bool) 2 = s2 := rfl
    have ht0 : (![true, s1, s2] : Fin 3 → Bool) 0 = true := rfl
    have ht1 : (![true, s1, s2] : Fin 3 → Bool) 1 = s1 := rfl
    have ht2 : (![true, s1, s2] : Fin 3 → Bool) 2 = s2 := rfl
    simp only [freeBoundaryEnergy_cube2D_eval, h03, h013, h023, h0123, zero_mul, add_zero,
      h0', h1', h2', ht0, ht1, ht2]
  let f : Bool → Bool → ℝ := fun s1 s2 ↦
    Real.log (
      Real.exp (freeBoundaryEnergy K_free ![true, s1, s2] true) * (if s1 then W₀ else W₁) +
      Real.exp (freeBoundaryEnergy K_free ![true, s1, s2] false) * (if s1 then W₃ else W₄)) -
    Real.log (
      Real.exp (freeBoundaryEnergy K_free ![true, true, true] true) * W₀ +
      Real.exp (freeBoundaryEnergy K_free ![true, true, true] false) * W₃) +
    Real.log W₀
  have hf_tt : f true true = Real.log W₀ := by
    dsimp [f]; simp
  have hrhs : ∀ s0 s1 s2 : Bool,
      rhsVec (cube2DSupport L hL0 hL1) (cube2DProfile L hL0 hL1 W₀ W₁ W₃ W₄) K_free
        ![s0, s1, s2] =
        f s1 s2 - Real.log (if s2 then (if s0 then W₀ else W₁) else (if s0 then W₃ else W₄)) := by
    intro s0 s1 s2
    dsimp [f]
    rw [cube2D_rhsVec_explicit]
    dsimp only
    have h0' : (![s0, s1, s2] : Fin 3 → Bool) 0 = s0 := rfl
    have h1' : (![s0, s1, s2] : Fin 3 → Bool) 1 = s1 := rfl
    have h2' : (![s0, s1, s2] : Fin 3 → Bool) 2 = s2 := rfl
    rw [h0', h1', h2']
    have hE_eq : ∀ s3 : Bool,
        (K_free ∅ + K_free {0} * isingSpin s0 + K_free {1} * isingSpin s1 +
          K_free {2} * isingSpin s2 + K_free {0, 1} * isingSpin s0 * isingSpin s1 +
          K_free {0, 2} * isingSpin s0 * isingSpin s2 +
          K_free {1, 2} * isingSpin s1 * isingSpin s2 +
          K_free {0, 1, 2} * isingSpin s0 * isingSpin s1 * isingSpin s2) * isingSpin s3 =
          freeBoundaryEnergy K_free ![true, s1, s2] s3 := fun s3 ↦ by
      rw [← hfb_indep s0 s1 s2 s3, freeBoundaryEnergy_cube2D_eval, h0', h1', h2']
    have hE_tt : ∀ s3 : Bool,
        (K_free ∅ + K_free {0} * isingSpin true + K_free {1} * isingSpin true +
          K_free {2} * isingSpin true + K_free {0, 1} * isingSpin true * isingSpin true +
          K_free {0, 2} * isingSpin true * isingSpin true +
          K_free {1, 2} * isingSpin true * isingSpin true +
          K_free {0, 1, 2} * isingSpin true * isingSpin true * isingSpin true) * isingSpin s3 =
          freeBoundaryEnergy K_free ![true, true, true] s3 := fun s3 ↦ by
      have ht0 : (![true, true, true] : Fin 3 → Bool) 0 = true := rfl
      have ht1 : (![true, true, true] : Fin 3 → Bool) 1 = true := rfl
      have ht2 : (![true, true, true] : Fin 3 → Bool) 2 = true := rfl
      rw [freeBoundaryEnergy_cube2D_eval, ht0, ht1, ht2]
    rw [hE_eq true, hE_eq false, hE_tt true, hE_tt false]
    cases s1 <;> simp
  have hKexp := cube2D_derivedCoupling_explicit W K_free
  rcases hKexp with ⟨hK0, _, _, hK01, hK02, _, hK012⟩
  have hK01_eq : K_der ⟨{0, 1}, by simp⟩ = 0 := by
    dsimp [K_der]; rw [hK01]; dsimp [W]
    simp only [hrhs, hf_tt, Bool.false_eq_true, ↓reduceIte]; ring
  have hK012_eq : K_der ⟨{0, 1, 2}, by simp⟩ = 0 := by
    dsimp [K_der]; rw [hK012]; dsimp [W]
    simp only [hrhs, hf_tt, Bool.false_eq_true, ↓reduceIte]; ring
  have hK0_eq : K_der ⟨{0}, by simp⟩ =
      (Real.log W₀ - Real.log W₁ + Real.log W₃ - Real.log W₄) / 4 := by
    dsimp [K_der]; rw [hK0]; dsimp [W]
    simp only [hrhs, hf_tt, Bool.false_eq_true, ↓reduceIte]; ring
  have hK02_eq : K_der ⟨{0, 2}, by simp⟩ =
      (Real.log W₀ - Real.log W₁ - Real.log W₃ + Real.log W₄) / 4 := by
    dsimp [K_der]; rw [hK02]; dsimp [W]
    simp only [hrhs, hf_tt, Bool.false_eq_true, ↓reduceIte]; ring
  refine ⟨hK01_eq, hK012_eq, hK0_eq, hK02_eq, fun hWrel ↦ ?_, fun h123 S hcard ↦ ?_⟩
  · rw [hK02_eq]
    have hlog : Real.log W₀ + Real.log W₄ = Real.log W₁ + Real.log W₃ := by
      rw [← Real.log_mul h₀.ne' h₄.ne', ← Real.log_mul h₁.ne' h₃.ne', hWrel]
    linarith
  · have hSlist : S ∈ ({ {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3} } :
        Finset (Finset (Fin 4))) := by
      have hsub : S ∈ (univ : Finset (Finset (Fin 4))).filter (fun T ↦ 3 ≤ T.card) :=
        mem_filter.mpr ⟨mem_univ S, hcard⟩
      have hfin : (univ : Finset (Finset (Fin 4))).filter (fun T ↦ 3 ≤ T.card) =
          {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by decide
      rwa [hfin] at hsub
    simp only [mem_insert, mem_singleton] at hSlist
    rcases hSlist with rfl | rfl | rfl | rfl | rfl
    · dsimp [K_full]; rw [show ({0, 1, 2} : Finset (Fin 4)) = (⟨{0, 1, 2}, by simp⟩ :
        NonemptySubset 3).1.map Fin.castSuccEmb from by decide, combinedCoupling_map_castSucc]
      exact hK012_eq
    · dsimp [K_full]; rw [show ({0, 1, 3} : Finset (Fin 4)) = insert (Fin.last 3)
        (({0, 1} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
        combinedCoupling_insert_last]; exact h013
    · dsimp [K_full]; rw [show ({0, 2, 3} : Finset (Fin 4)) = insert (Fin.last 3)
        (({0, 2} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
        combinedCoupling_insert_last]; exact h023
    · dsimp [K_full]; rw [show ({1, 2, 3} : Finset (Fin 4)) = insert (Fin.last 3)
        (({1, 2} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
        combinedCoupling_insert_last]; exact h123
    · dsimp [K_full]; rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = insert (Fin.last 3)
        (({0, 1, 2} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
        combinedCoupling_insert_last]; exact h0123

end Cube2DGeneral

/-! ### 3. 2D cube model, even-spin case (``) -/

section Cube2DEven

/-- Centrally symmetric two-parameter eigenvector profile for the spin-reversal invariant 2D cube
model (``): $W_3 = W_1$ and $W_4 = W_0$. -/
def cube2DEvenProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (W₀ W₁ : ℝ) :
    ((cube2DSupport L hL0 hL1).phiSubtype → Bool) → ℝ :=
  cube2DProfile L hL0 hL1 W₀ W₁ W₁ W₀

lemma cube2DEvenProfile_def (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (W₀ W₁ : ℝ)
    (τ : (cube2DSupport L hL0 hL1).phiSubtype → Bool) :
    cube2DEvenProfile L hL0 hL1 W₀ W₁ τ = cube2DProfile L hL0 hL1 W₀ W₁ W₁ W₀ τ := by
  rw [cube2DEvenProfile]

theorem reducedProfileVec_cube2DEvenProfile_eq_formula (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0)
    (hL1 : 2 ≤ L 1) (W₀ W₁ : ℝ) (σ : Fin 3 → Bool) :
    reducedProfileVec (cube2DSupport L hL0 hL1) (cube2DEvenProfile L hL0 hL1 W₀ W₁) σ =
      (W₀ * (isingSpin (σ 0) + 1) / 2 + W₁ * (1 - isingSpin (σ 0)) / 2) *
          (1 + isingSpin (σ 2)) / 2 +
        (W₁ * (isingSpin (σ 0) + 1) / 2 + W₀ * (1 - isingSpin (σ 0)) / 2) *
          (1 - isingSpin (σ 2)) / 2 :=
  reducedProfileVec_cube2DProfile_eq_formula L hL0 hL1 W₀ W₁ W₁ W₀ σ

theorem isCentSymmProfile_cube2DEvenProfile (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ : ℝ) :
    IsCentSymmProfile (cube2DEvenProfile L hL0 hL1 W₀ W₁) := by
  rw [IsCentSymmProfile_def]
  intro τ
  rw [cube2DEvenProfile_def, cube2DEvenProfile_def, cube2DProfile_def, cube2DProfile_def]
  simp only [flipSpinTuple_apply]
  cases τ ⟨0, (cube2DSupport_phiSet L hL0 hL1 0).mpr (Or.inl rfl)⟩ <;>
    cases τ ⟨2, (cube2DSupport_phiSet L hL0 hL1 2).mpr (Or.inr rfl)⟩ <;> rfl

/-- All 4 odd-size derived couplings vanish identically for the spin-reversal invariant 2D cube
model (``). -/
theorem cube2DEven_odd_eq_zero (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (W₀ W₁ : ℝ)
    {K_free : Finset (Fin 3) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    let K := disorderDerivedCoupling (cube2DSupport L hL0 hL1)
      (cube2DEvenProfile L hL0 hL1 W₀ W₁) K_free
    K ⟨{0}, by simp⟩ = 0 ∧ K ⟨{1}, by simp⟩ = 0 ∧
      K ⟨{2}, by simp⟩ = 0 ∧ K ⟨{0, 1, 2}, by simp⟩ = 0 := by
  have hsym := isCentSymmProfile_cube2DEvenProfile L hL0 hL1 W₀ W₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact disorderDerivedCoupling_odd_eq_zero _ hsym hK_free (by decide)

private lemma sum_fin2_bool_of_last_true (f : (Fin 3 → Bool) → ℝ)
    (hf : f ![true, true, true] = 0) :
    (∑ τ : Fin 2 → Bool,
        let στ : Fin 3 → Bool := fun i ↦ if h : i.1 < 2 then τ ⟨i.1, h⟩ else true
        f στ) =
      f ![false, true, true] + f ![true, false, true] + f ![false, false, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun ⟨b0, b1⟩ ↦ ![b0, b1], fun τ ↦ (τ 0, τ 1),
      fun _ ↦ rfl, fun τ ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hvec : ∀ a b : Bool,
      (fun i : Fin 3 ↦ if h : i.1 < 2 then (e (a, b)) ⟨i.1, h⟩ else true) = ![a, b, true] := by
    intro a b; ext i; fin_cases i <;> rfl
  simp only [hvec, hf]; ring

/-- Explicit 3-coupling even-spin disorder formula (``) for the 2D cube model. -/
theorem cube2DEven_derivedCoupling_explicit (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ : ℝ) {K_free : Finset (Fin 3) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    let ω := cube2DSupport L hL0 hL1
    let W := cube2DEvenProfile L hL0 hL1 W₀ W₁
    let A := rhsVec ω W K_free
    let K := disorderDerivedCoupling ω W K_free
    K ⟨{0, 1}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] +
        (-1 : ℝ) * A ![true, false, true] + A ![false, false, true])) / 4 ∧
    K ⟨{0, 2}, by simp⟩ = -(((-1 : ℝ) * A ![false, true, true] +
        A ![true, false, true] + (-1 : ℝ) * A ![false, false, true])) / 4 ∧
    K ⟨{1, 2}, by simp⟩ = -((A ![false, true, true] +
        (-1 : ℝ) * A ![true, false, true] + (-1 : ℝ) * A ![false, false, true])) / 4 := by
  intro ω W A K
  have hsym := isCentSymmProfile_cube2DEvenProfile L hL0 hL1 W₀ W₁
  have hall : (fun _ : Fin 3 ↦ true) = ![true, true, true] := by ext i; fin_cases i <;> rfl
  have hform : ∀ S : NonemptySubset 3, Even S.1.card →
      K S = -(isingSpinProd S.1 ![false, true, true] * A ![false, true, true] +
        isingSpinProd S.1 ![true, false, true] * A ![true, false, true] +
        isingSpinProd S.1 ![false, false, true] * A ![false, false, true]) / 4 := by
    intro S hev
    rw [show K S = disorderDerivedCoupling ω W K_free S from rfl,
      disorderDerivedCoupling_even_eq_half_sum (by norm_num) ω hsym hK_free hev]
    have h4 : (2 : ℝ) ^ (3 - 1) = 4 := by norm_num
    rw [h4]
    congr 2
    refine sum_fin2_bool_of_last_true (fun σ ↦ isingSpinProd S.1 σ * rhsVec ω W K_free σ) ?_
    rw [← hall, rhsVec_all_true, mul_zero]
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hform _ (by decide)]
      simp only [isingSpinProd_fin3_simp, mem_insert, mem_singleton]
      norm_num

/-- Explicit right-hand side vector $A_{(\sigma_{\omega^0},\sigma_{\omega^1},\sigma_{\omega^2})}$
for the spin-reversal invariant 2D cube model (``). -/
theorem cube2DEven_rhsVec_explicit (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (W₀ W₁ : ℝ) {K_free : Finset (Fin 3) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    (σ : Fin 3 → Bool) :
    let w : Bool → Bool → ℝ :=
      fun a b ↦ if b then (if a then W₀ else W₁) else (if a then W₁ else W₀)
    let E_even : Bool → Bool → Bool → Bool → ℝ := fun s0 s1 s2 s3 ↦
      (K_free {0} * isingSpin s0 + K_free {1} * isingSpin s1 + K_free {2} * isingSpin s2 +
        K_free {0, 1, 2} * isingSpin s0 * isingSpin s1 * isingSpin s2) * isingSpin s3
    rhsVec (cube2DSupport L hL0 hL1) (cube2DEvenProfile L hL0 hL1 W₀ W₁) K_free σ =
      Real.log (Real.exp (E_even (σ 0) (σ 1) (σ 2) true) * w (σ 1) true +
        Real.exp (E_even (σ 0) (σ 1) (σ 2) false) * w (σ 1) false) -
      Real.log (Real.exp (E_even true true true true) * W₀ +
        Real.exp (E_even true true true false) * W₁) +
      Real.log W₀ - Real.log (w (σ 0) (σ 2)) := by
  intro w E_even
  rw [IsEvenFreeCoupling_def] at hK_free
  rw [cube2DEvenProfile, cube2D_rhsVec_explicit]
  have h0 : K_free ∅ = 0 := hK_free ∅ (by decide)
  have h01 : K_free {0, 1} = 0 := hK_free {0, 1} (by decide)
  have h02 : K_free {0, 2} = 0 := hK_free {0, 2} (by decide)
  have h12 : K_free {1, 2} = 0 := hK_free {1, 2} (by decide)
  simp only [h0, h01, h02, h12, zero_mul, zero_add, add_zero]
  dsimp only [E_even, w]
  simp only [isingSpin_true]

/-- Thermodynamic-limit free energy for the even-spin 2D cube model (``). -/
theorem cube2DEven_tendsto_freeEnergy (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    {W₀ W₁ : ℝ} (h₀ : 0 < W₀) (h₁ : 0 < W₁) (K_free : Finset (Fin 3) → ℝ) :
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 3 (cube2DSupport L hL0 hL1)
            (combinedCoupling K_free
              (disorderDerivedCoupling (cube2DSupport L hL0 hL1)
                (cube2DEvenProfile L hL0 hL1 W₀ W₁) K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax (cube2DSupport L hL0 hL1)
        (cube2DEvenProfile L hL0 hL1 W₀ W₁) K_free))) :=
  tendsto_freeEnergy_disorder (by norm_num) (cube2DSupport L hL0 hL1)
    (cube2DProfile_pos h₀ h₁ h₁ h₀) K_free

/-- Even-spin triangular-lattice reduction (``, ``):
under `IsEvenFreeCoupling K_free`, when $K_{\omega^0\omega^3} = 0$ and
$K_{\omega^0\omega^1\omega^2\omega^3} = 0$, $K_{\omega^0\omega^1} = 0$ identically (together with
all odd-size couplings), and $K_{\omega^0\omega^2} = \frac{1}{2}(\ln W_0 - \ln W_1)$. -/
theorem remark_2D_even_triangular_reduction (L : Fin 2 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    {W₀ W₁ : ℝ} (h₀ : 0 < W₀) (h₁ : 0 < W₁) {K_free : Finset (Fin 3) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) (h03 : K_free {0} = 0) (h0123 : K_free {0, 1, 2} = 0) :
    let ω := cube2DSupport L hL0 hL1
    let W := cube2DEvenProfile L hL0 hL1 W₀ W₁
    let K_der := disorderDerivedCoupling ω W K_free
    let K_full := combinedCoupling K_free K_der
    K_der ⟨{0, 1}, by simp⟩ = 0 ∧
    K_der ⟨{0, 2}, by simp⟩ = (Real.log W₀ - Real.log W₁) / 2 ∧
    IsEvenSpinCoupling K_full ∧
    K_full {0, 3} = 0 ∧
    K_full {0, 1} = 0 ∧
    K_full {0, 1, 2, 3} = 0 := by
  have hK_free' := hK_free
  rw [IsEvenFreeCoupling_def] at hK_free'
  have hred := remark_2D_triangular_reduction L hL0 hL1 h₀ h₁ h₁ h₀ h03
    (hK_free' {0, 1} (by decide)) (hK_free' {0, 2} (by decide)) h0123
  rcases hred with ⟨h01, _, _, h02, _, _⟩
  refine ⟨h01, ?_, combinedCoupling_isEven _ (isCentSymmProfile_cube2DEvenProfile _ _ _ _ _)
      hK_free, ?_, ?_, ?_⟩
  · change disorderDerivedCoupling (cube2DSupport L hL0 hL1)
        (cube2DEvenProfile L hL0 hL1 W₀ W₁) K_free ⟨{0, 2}, by simp⟩ = _
    rw [cube2DEvenProfile, h02]; ring
  · rw [show ({0, 3} : Finset (Fin 4)) = insert (Fin.last 3)
      (({0} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
      combinedCoupling_insert_last]; exact h03
  · rw [show ({0, 1} : Finset (Fin 4)) = (⟨{0, 1}, by simp⟩ :
      NonemptySubset 3).1.map Fin.castSuccEmb from by decide,
      combinedCoupling_map_castSucc]; exact h01
  · rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = insert (Fin.last 3)
      (({0, 1, 2} : Finset (Fin 3)).map Fin.castSuccEmb) from by decide,
      combinedCoupling_insert_last]; exact h0123

end Cube2DEven

end Papers.arxiv_2103_08425

end
