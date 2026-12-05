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

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Helical Lattice Ising Models, Support Geometry, and Elementary Transfer Matrix

This module formalizes the foundational lattice geometry, multi-spin Hamiltonian, partition
function, elementary transfer matrix, and Perron-Frobenius thermodynamic-limit asymptotics for
$\nu$-dimensional Ising-like models on helical lattices with bounded interaction support.

## Main declarations

- `Papers.arxiv_2103_08425.latticeSize`: total site count $L = \prod_{i=1}^\nu L_i$.
- `Papers.arxiv_2103_08425.latticeIdx`: natural ordering bijection
  $\mathcal{L}_\nu \simeq \mathrm{Fin}\,L$ matching $\tau^0, \tau^1, \dots, \tau^{L-1}$.
- `Papers.arxiv_2103_08425.latticeStep`: helical carry-propagation step on $\mathcal{L}_\nu$
  satisfying $\mathrm{idx}(\mathrm{step}(t)) = \mathrm{idx}(t) + 1 \pmod L$.
- `Papers.arxiv_2103_08425.Support`: bounded support $\Omega = \{\omega^0 < \dots < \omega^r\}$
  with $\omega^0 = 0$ and $\omega^r = i_{\max}$, together with its shift-interior index set
  $\Phi(\Omega) = \{k \in \mathrm{Fin}\,r \mid \omega^{k+1} = \omega^k + 1\}$.
- `Papers.arxiv_2103_08425.localEnergy`, `Papers.arxiv_2103_08425.helicalHamiltonian`,
  `Papers.arxiv_2103_08425.parallelGroupedCoupling`,
  `Papers.arxiv_2103_08425.helicalPartition`: translation-invariant multi-spin Hamiltonian,
  parallel-transfer regrouping identity, and partition function $Z_L$.
- `Papers.arxiv_2103_08425.spinTupleToFinIdx`: explicit binary indexing equivalence
  $(\mathrm{Fin}\,M \to \mathrm{Bool}) \simeq \mathrm{Fin}\,(2^M)$ using
  $p = \sum_k \frac{1 - \sigma_k}{2} 2^k$.
- `Papers.arxiv_2103_08425.transferMatrix`,
  `Papers.arxiv_2103_08425.helicalPartition_eq_trace_pow_transferMatrix`,
  `Papers.arxiv_2103_08425.isPrimitive_transferMatrix`,
  `Papers.arxiv_2103_08425.tendsto_inv_mul_log_helicalPartition`: elementary transfer matrix
  $\Theta$, trace representation $Z_L = \mathrm{Tr}(\Theta^L)$, primitivity of $\Theta$, and
  thermodynamic-limit free energy $\lim_{L \to \infty} L^{-1} \ln Z_L = \ln \rho(\Theta)$.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``, ``, ``: `latticeSize`, `latticeIdx`,
  `latticeStep`, `latticeIdx_latticeStep`, `latticeStep_carry_eq`, `latticeStep_wrap_eq`.
- ``, ``, ``: `Support`, `Support.phiSet`,
  `Support.phiSubtype`, `Support.pos_succ_eq_add_one_iff`.
- ``, ``, ``, ``:
  `localEnergy`, `helicalHamiltonian`, `parallelGroupedCoupling`,
  `helicalHamiltonian_eq_parallelGrouped`, `reducedCoupling`.
- ``, ``, ``, ``,
  ``, ``, ``:
  `helicalPartition`, `spinTupleToFinIdx`, `transferMatrix`,
  `helicalPartition_eq_trace_pow_transferMatrix`, `pow_transferMatrix_pos`,
  `isPrimitive_transferMatrix`, `isIrreducible_transferMatrix`,
  `tendsto_inv_mul_log_helicalPartition`.

## Formalization Notes

None for this module; edge cases with $|\Omega| = 1$ ($i_{\max} = 0$) are handled cleanly by
representing the $1 \times 1$ transfer matrix over `Fin 0 → Bool` as $\sum_{\sigma} \exp(\dots)$.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Helical $\nu$-dimensional lattice (``--``) -/

section HelicalLattice

/-- Mixed-radix stride $\prod_{j < i} L_j$ for the natural linear ordering of $\mathcal{L}_\nu$. -/
def latticeStride {ν : ℕ} (L : Fin ν → ℕ) (i : Fin ν) : ℕ :=
  ∏ j : Fin ν with j < i, L j

lemma latticeStride_def {ν : ℕ} (L : Fin ν → ℕ) (i : Fin ν) :
    latticeStride L i = ∏ j : Fin ν with j < i, L j := by
  rw [latticeStride]

@[simp]
lemma latticeStride_zero {ν : ℕ} (L : Fin (ν + 1) → ℕ) :
    latticeStride L 0 = 1 := by
  simp [latticeStride_def]

lemma latticeStride_succ {ν : ℕ} (L : Fin (ν + 1) → ℕ) (i : Fin ν) :
    latticeStride L i.succ = latticeStride L i.castSucc * L i.castSucc := by
  have hsub : (univ.filter fun j : Fin (ν + 1) ↦ j < i.succ) =
      insert i.castSucc (univ.filter fun j : Fin (ν + 1) ↦ j < i.castSucc) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
  have hnot : i.castSucc ∉ univ.filter fun j : Fin (ν + 1) ↦ j < i.castSucc := by
    simp
  rw [latticeStride_def, latticeStride_def, hsub, prod_insert hnot, mul_comm]

/-- Total number of sites $L = L_1 L_2 \cdots L_\nu$ in the helical lattice $\mathcal{L}_\nu$. -/
def latticeSize {ν : ℕ} (L : Fin ν → ℕ) : ℕ :=
  ∏ i : Fin ν, L i

lemma latticeSize_def {ν : ℕ} (L : Fin ν → ℕ) :
    latticeSize L = ∏ i : Fin ν, L i := by
  rw [latticeSize]

lemma latticeSize_pos {ν : ℕ} {L : Fin ν → ℕ} (hL : ∀ i, 0 < L i) :
    0 < latticeSize L := by
  rw [latticeSize_def]
  exact Finset.prod_pos fun i _ ↦ hL i

lemma latticeStride_pos {ν : ℕ} {L : Fin ν → ℕ} (hL : ∀ i, 0 < L i) (i : Fin ν) :
    0 < latticeStride L i := by
  rw [latticeStride_def]
  exact Finset.prod_pos fun j _ ↦ hL j

private lemma latticeStride_castSucc {ν : ℕ} (L : Fin (ν + 1) → ℕ) (i : Fin ν) :
    latticeStride L i.castSucc = latticeStride (fun k ↦ L k.castSucc) i := by
  simp only [latticeStride_def]
  refine prod_bij (fun j hj ↦ ⟨j.1, by
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_castSucc] at hj
    exact hj.trans i.isLt⟩) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_castSucc] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hj
    refine ⟨j.castSucc, ?_, by ext; rfl⟩
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_castSucc]
    exact hj
  · intro _ _; rfl

private lemma latticeStride_last {ν : ℕ} (L : Fin (ν + 1) → ℕ) :
    latticeStride L (Fin.last ν) = latticeSize (fun k ↦ L k.castSucc) := by
  simp only [latticeStride_def, latticeSize_def]
  refine prod_bij (fun j hj ↦ ⟨j.1, by
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_last] at hj
    exact hj⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    refine ⟨j.castSucc, ?_, by ext; rfl⟩
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
    exact j.isLt
  · intro _ _; rfl

private lemma latticeSize_succ {ν : ℕ} (L : Fin (ν + 1) → ℕ) :
    latticeSize L = latticeSize (fun k ↦ L k.castSucc) * L (Fin.last ν) := by
  rw [latticeSize_def, latticeSize_def, Fin.prod_univ_castSucc]

private lemma sum_stride_mul_lt {ν : ℕ} (L : Fin ν → ℕ) (t : ∀ i : Fin ν, Fin (L i)) :
    ∑ i : Fin ν, (t i).1 * latticeStride L i < latticeSize L := by
  induction ν with
  | zero => simp [latticeSize_def]
  | succ ν ih =>
    let L' : Fin ν → ℕ := fun i ↦ L i.castSucc
    let t' : ∀ i : Fin ν, Fin (L' i) := fun i ↦ t i.castSucc
    have hlt' : ∑ i : Fin ν, (t' i).1 * latticeStride L' i < latticeSize L' := ih L' t'
    have hfront_eq : ∑ i : Fin ν, (t i.castSucc).1 * latticeStride L i.castSucc =
        ∑ i : Fin ν, (t' i).1 * latticeStride L' i := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [latticeStride_castSucc]
    rw [Fin.sum_univ_castSucc, hfront_eq, latticeStride_last, latticeSize_succ]
    have hrem : (t (Fin.last ν)).1 < L (Fin.last ν) := (t (Fin.last ν)).isLt
    nlinarith

private lemma sum_stride_mul_inj {ν : ℕ} (L : Fin ν → ℕ)
    {s t : ∀ i : Fin ν, Fin (L i)}
    (h : ∑ i : Fin ν, (s i).1 * latticeStride L i =
         ∑ i : Fin ν, (t i).1 * latticeStride L i) :
    s = t := by
  induction ν with
  | zero => ext i; exact Fin.elim0 i
  | succ ν ih =>
    let L' : Fin ν → ℕ := fun i ↦ L i.castSucc
    let s' : ∀ i : Fin ν, Fin (L' i) := fun i ↦ s i.castSucc
    let t' : ∀ i : Fin ν, Fin (L' i) := fun i ↦ t i.castSucc
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, latticeStride_last] at h
    have hs_front : ∑ i : Fin ν, (s i.castSucc).1 * latticeStride L i.castSucc =
        ∑ i : Fin ν, (s' i).1 * latticeStride L' i :=
      sum_congr rfl fun i _ ↦ by rw [latticeStride_castSucc]
    have ht_front : ∑ i : Fin ν, (t i.castSucc).1 * latticeStride L i.castSucc =
        ∑ i : Fin ν, (t' i).1 * latticeStride L' i :=
      sum_congr rfl fun i _ ↦ by rw [latticeStride_castSucc]
    rw [hs_front, ht_front] at h
    have hs'_lt := sum_stride_mul_lt L' s'
    have ht'_lt := sum_stride_mul_lt L' t'
    have hdiv := congrArg (· / latticeSize L') h
    have hmod := congrArg (· % latticeSize L') h
    have hpos : 0 < latticeSize L' := (Nat.zero_le _).trans_lt hs'_lt
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hs'_lt, Nat.div_eq_of_lt ht'_lt, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs'_lt, Nat.mod_eq_of_lt ht'_lt] at hmod
    have h' : s' = t' := ih L' hmod
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact hdiv
    · exact congrArg Fin.val (congrFun h' j)

private def decomposeIdx {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i) (m : ℕ) :
    ∀ i : Fin ν, Fin (L i) :=
  fun i ↦ ⟨(m / latticeStride L i) % L i, Nat.mod_lt _ (hL i)⟩

private lemma sum_stride_decomposeIdx {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i) (m : ℕ) :
    ∑ i : Fin ν, (decomposeIdx L hL m i).1 * latticeStride L i = m % latticeSize L := by
  induction ν generalizing m with
  | zero => simp [latticeSize_def, Nat.mod_one]
  | succ ν ih =>
    let L' : Fin ν → ℕ := fun i ↦ L i.castSucc
    have hL' : ∀ i, 0 < L' i := fun i ↦ hL i.castSucc
    rw [Fin.sum_univ_castSucc]
    have hfront : (∑ i : Fin ν, (decomposeIdx L hL m i.castSucc).1 * latticeStride L i.castSucc) =
        m % latticeSize L' := by
      have hcongr : ∑ i : Fin ν, (decomposeIdx L hL m i.castSucc).1 * latticeStride L i.castSucc =
          ∑ i : Fin ν, (decomposeIdx L' hL' m i).1 * latticeStride L' i := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [decomposeIdx, latticeStride_castSucc]; rfl
      rw [hcongr, ih L' hL' m]
    have hlast_term : (decomposeIdx L hL m (Fin.last ν)).1 * latticeStride L (Fin.last ν) =
        (m / latticeSize L' % L (Fin.last ν)) * latticeSize L' := by
      change (m / latticeStride L (Fin.last ν) % L (Fin.last ν)) *
          latticeStride L (Fin.last ν) =
        m / latticeSize L' % L (Fin.last ν) * latticeSize L'
      rw [latticeStride_last]
    rw [hfront, hlast_term, latticeSize_succ, Nat.mul_comm _ (latticeSize L')]
    have hdiv_mod : (m % latticeSize L' + latticeSize L' * (m / latticeSize L')) %
        (latticeSize L' * L (Fin.last ν)) =
        m % latticeSize L' + latticeSize L' * (m / latticeSize L' % L (Fin.last ν)) := by
      rw [Nat.mod_add_div, Nat.mod_mul, Nat.add_comm]
    rw [← hdiv_mod, Nat.mod_add_div]

/-- Natural ordering equivalence between $\mathcal{L}_\nu$ and $\mathrm{Fin}\,L$
(``, ``):
$t = (t_1, \dots, t_\nu) \mapsto \sum_{i=1}^\nu t_i \prod_{j < i} L_j$. -/
def latticeIdx {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i) :
    (∀ i : Fin ν, Fin (L i)) ≃ Fin (latticeSize L) where
  toFun t := ⟨∑ i : Fin ν, (t i).1 * latticeStride L i, sum_stride_mul_lt L t⟩
  invFun m := decomposeIdx L hL m.1
  left_inv t := sum_stride_mul_inj L (by
    have h := sum_stride_decomposeIdx L hL (∑ i : Fin ν, (t i).1 * latticeStride L i)
    rwa [Nat.mod_eq_of_lt (sum_stride_mul_lt L t)] at h)
  right_inv m := Fin.ext (by
    have h := sum_stride_decomposeIdx L hL m.1
    rwa [Nat.mod_eq_of_lt m.isLt] at h)

lemma latticeIdx_apply {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i) (t : ∀ i : Fin ν, Fin (L i)) :
    (latticeIdx L hL t).1 = ∑ i : Fin ν, (t i).1 * latticeStride L i := by
  rw [latticeIdx]; rfl

lemma latticeIdx_symm_apply {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i)
    (m : Fin (latticeSize L)) (i : Fin ν) :
    ((latticeIdx L hL).symm m i).1 = (m.1 / latticeStride L i) % L i := by
  rw [latticeIdx]; rfl

/-- Helical shift step $t \mapsto \tau^{\mathrm{idx}(t)+1 \bmod L}$ on $\mathcal{L}_\nu$
implementing the cyclic helical boundary identifications (``). -/
def latticeStep {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i) (t : ∀ i : Fin ν, Fin (L i)) :
    ∀ i : Fin ν, Fin (L i) :=
  (latticeIdx L hL).symm ⟨((latticeIdx L hL t).1 + 1) % latticeSize L,
    Nat.mod_lt _ (latticeSize_pos hL)⟩

/-- Under `latticeIdx`, the helical step `latticeStep` acts as `+ 1` in `ZMod (latticeSize L)`. -/
theorem latticeIdx_latticeStep {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i)
    (t : ∀ i : Fin ν, Fin (L i)) :
    ((latticeIdx L hL (latticeStep L hL t)).1 : ZMod (latticeSize L)) =
      ((latticeIdx L hL t).1 : ZMod (latticeSize L)) + 1 := by
  have : NeZero (latticeSize L) := ⟨(latticeSize_pos hL).ne'⟩
  simp only [latticeStep, Equiv.apply_symm_apply]
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- When all coordinates equal $L_i - 1$, `latticeStep` wraps to the origin $(0, \dots, 0)$
(``). -/
theorem latticeStep_wrap_eq {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i)
    (t : ∀ i : Fin ν, Fin (L i)) (ht : ∀ i : Fin ν, (t i).1 + 1 = L i) (j : Fin ν) :
    (latticeStep L hL t j).1 = 0 := by
  have hsum : ∀ n ≤ ν, ∑ i : Fin ν with i.1 < n, (t i).1 * latticeStride L i + 1 =
      ∏ i : Fin ν with i.1 < n, L i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ihn =>
      let jn : Fin ν := ⟨n, hn⟩
      have hj_set : (univ.filter fun i : Fin ν ↦ i.1 < n + 1) =
          insert jn (univ.filter fun i : Fin ν ↦ i.1 < n) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, jn]
        exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
      have hnot : jn ∉ univ.filter fun i : Fin ν ↦ i.1 < n := by simp [jn]
      have hstr : latticeStride L jn = ∏ i : Fin ν with i.1 < n, L i := by
        rw [latticeStride_def]
        congr 2
      rw [hj_set, sum_insert hnot, prod_insert hnot, hstr, add_assoc, ihn (Nat.le_of_lt hn)]
      have hmul : (t jn).1 * (∏ i : Fin ν with i.1 < n, L i) +
          ∏ i : Fin ν with i.1 < n, L i =
          ((t jn).1 + 1) * (∏ i : Fin ν with i.1 < n, L i) := by ring
      rw [hmul, ht jn, mul_comm]
  have hfull : (latticeIdx L hL t).1 + 1 = latticeSize L := by
    have hfilt : (univ.filter fun i : Fin ν ↦ i.1 < ν) = univ := by
      ext i; simp
    have hν := hsum ν le_rfl
    rw [hfilt] at hν
    simpa [latticeIdx_apply, latticeSize_def] using hν
  simp [latticeStep, latticeIdx_symm_apply, hfull]

/-- Helical boundary carry (``): when coordinates $0, \dots, k$ reach $L_i - 1$
and coordinate $k+1$ has not yet reached $L_{k+1} - 1$, `latticeStep` resets coordinates
$\le k$ to $0$, increments coordinate $k+1$, and leaves coordinates $> k+1$ unchanged. -/
theorem latticeStep_carry_eq {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 0 < L i)
    {k : Fin ν} (hk : k.1 + 1 < ν) (t : ∀ i : Fin ν, Fin (L i))
    (hlow : ∀ j : Fin ν, j ≤ k → (t j).1 + 1 = L j)
    (hk1_lt : (t ⟨k.1 + 1, hk⟩).1 + 1 < L ⟨k.1 + 1, hk⟩) :
    (∀ j : Fin ν, j ≤ k → (latticeStep L hL t j).1 = 0) ∧
      (latticeStep L hL t ⟨k.1 + 1, hk⟩).1 = (t ⟨k.1 + 1, hk⟩).1 + 1 ∧
      (∀ j : Fin ν, k.1 + 1 < j.1 → (latticeStep L hL t j).1 = (t j).1) := by
  let t' : ∀ i : Fin ν, Fin (L i) := fun i ↦
    if h1 : i ≤ k then ⟨0, hL i⟩
    else if h2 : i = ⟨k.1 + 1, hk⟩ then ⟨(t ⟨k.1 + 1, hk⟩).1 + 1, h2 ▸ hk1_lt⟩
    else t i
  have hidx_eq : (latticeIdx L hL t').1 = (latticeIdx L hL t).1 + 1 := by
    have hcarry : ∀ n : ℕ, n ≤ k.1 + 1 →
        ∑ j : Fin ν with j.1 < n, (t j).1 * latticeStride L j + 1 =
          ∏ j : Fin ν with j.1 < n, L j := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ihn =>
        have hn_le : n ≤ k.1 := Nat.le_of_lt_succ hn
        let jn : Fin ν := ⟨n, lt_of_le_of_lt hn_le (lt_trans (Nat.lt_succ_self _) hk)⟩
        have hj_set : (univ.filter fun j : Fin ν ↦ j.1 < n + 1) =
            insert jn (univ.filter fun j : Fin ν ↦ j.1 < n) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, jn]
          exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
        have hnot : jn ∉ univ.filter fun j : Fin ν ↦ j.1 < n := by simp [jn]
        have hstr : latticeStride L jn = ∏ j : Fin ν with j.1 < n, L j := by
          rw [latticeStride_def]
          congr 2
        rw [hj_set, sum_insert hnot, prod_insert hnot, hstr, add_assoc, ihn (Nat.le_of_lt hn)]
        have hmul : (t jn).1 * (∏ j : Fin ν with j.1 < n, L j) +
            ∏ j : Fin ν with j.1 < n, L j =
            ((t jn).1 + 1) * (∏ j : Fin ν with j.1 < n, L j) := by ring
        rw [hmul, hlow jn (Fin.le_def.mpr hn_le), mul_comm]
    have hstr_k1 : latticeStride L ⟨k.1 + 1, hk⟩ = ∏ j : Fin ν with j.1 < k.1 + 1, L j := by
      rw [latticeStride_def]
      congr 2
    let S_low := univ.filter fun j : Fin ν ↦ j.1 < k.1 + 1
    let S_hi := univ.filter fun j : Fin ν ↦ k.1 + 1 < j.1
    have hpart : (univ : Finset (Fin ν)) = S_low ∪ insert ⟨k.1 + 1, hk⟩ S_hi := by
      ext j; simp only [mem_univ, mem_union, S_low, S_hi, mem_filter, true_and, mem_insert,
        Fin.ext_iff, true_iff]
      rcases lt_trichotomy j.1 (k.1 + 1) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr hgt)
    have hdisj : Disjoint S_low (insert ⟨k.1 + 1, hk⟩ S_hi) := by
      rw [disjoint_left]; intro j hj1 hj2
      simp only [S_low, S_hi, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff] at hj1 hj2
      rcases hj2 with heq | hgt <;> omega
    have hnot_hi : (⟨k.1 + 1, hk⟩ : Fin ν) ∉ S_hi := by simp [S_hi]
    have ht_split : (latticeIdx L hL t).1 =
        (∑ j ∈ S_low, (t j).1 * latticeStride L j) +
        (t ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ +
        ∑ j ∈ S_hi, (t j).1 * latticeStride L j := by
      rw [latticeIdx_apply]; conv_lhs => rw [hpart]
      rw [sum_union hdisj, sum_insert hnot_hi]; ring
    have ht'_low : ∑ j ∈ S_low, (t' j).1 * latticeStride L j = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ k := by
        simp only [S_low, mem_filter, mem_univ, true_and] at hj
        exact Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
      simp [t', hj_le]
    have ht'_mid : (t' ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ =
        ((t ⟨k.1 + 1, hk⟩).1 + 1) * latticeStride L ⟨k.1 + 1, hk⟩ := by
      have hnot_le : ¬ (⟨k.1 + 1, hk⟩ : Fin ν) ≤ k := by
        rw [Fin.le_def]; dsimp; omega
      simp [t', hnot_le]
    have ht'_hi : ∑ j ∈ S_hi, (t' j).1 * latticeStride L j =
        ∑ j ∈ S_hi, (t j).1 * latticeStride L j := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [S_hi, mem_filter, mem_univ, true_and] at hj
      have h1 : ¬ j ≤ k := by rw [Fin.le_def]; exact Nat.not_le_of_gt (Nat.lt_of_succ_lt hj)
      have h2 : j ≠ ⟨k.1 + 1, hk⟩ := by intro heq; rw [heq] at hj; exact Nat.lt_irrefl _ hj
      simp [t', h1, h2]
    have ht'_split : (latticeIdx L hL t').1 =
        (∑ j ∈ S_low, (t' j).1 * latticeStride L j) +
        (t' ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ +
        ∑ j ∈ S_hi, (t' j).1 * latticeStride L j := by
      rw [latticeIdx_apply]; conv_lhs => rw [hpart]
      rw [sum_union hdisj, sum_insert hnot_hi]; ring
    rw [ht'_split, ht'_low, ht'_mid, ht'_hi, zero_add, ht_split]
    have hc := hcarry (k.1 + 1) le_rfl
    rw [← hstr_k1] at hc
    calc ((t ⟨k.1 + 1, hk⟩).1 + 1) * latticeStride L ⟨k.1 + 1, hk⟩ +
          ∑ j ∈ S_hi, (t j).1 * latticeStride L j
        = latticeStride L ⟨k.1 + 1, hk⟩ +
          (t ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ +
          ∑ j ∈ S_hi, (t j).1 * latticeStride L j := by ring
      _ = (∑ j ∈ S_low, (t j).1 * latticeStride L j + 1) +
          (t ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ +
          ∑ j ∈ S_hi, (t j).1 * latticeStride L j := by rw [← hc]
      _ = (∑ j ∈ S_low, (t j).1 * latticeStride L j +
          (t ⟨k.1 + 1, hk⟩).1 * latticeStride L ⟨k.1 + 1, hk⟩ +
          ∑ j ∈ S_hi, (t j).1 * latticeStride L j) + 1 := by ring
  have hstep_eq : latticeStep L hL t = t' := by
    have hlt_t' : (latticeIdx L hL t').1 < latticeSize L := (latticeIdx L hL t').isLt
    have hidx_mod : (⟨((latticeIdx L hL t).1 + 1) % latticeSize L,
        Nat.mod_lt _ (latticeSize_pos hL)⟩ : Fin (latticeSize L)) = latticeIdx L hL t' := by
      refine Fin.ext ?_
      change ((latticeIdx L hL t).1 + 1) % latticeSize L = (latticeIdx L hL t').1
      rw [← hidx_eq, Nat.mod_eq_of_lt hlt_t']
    change (latticeIdx L hL).symm ⟨((latticeIdx L hL t).1 + 1) % latticeSize L,
        Nat.mod_lt _ (latticeSize_pos hL)⟩ = t'
    rw [hidx_mod]
    exact (latticeIdx L hL).left_inv t'
  rw [hstep_eq]
  refine ⟨fun j hj ↦ by simp [t', hj], ?_, fun j hj ↦ ?_⟩
  · have hnot_le : ¬ (⟨k.1 + 1, hk⟩ : Fin ν) ≤ k := by
      rw [Fin.le_def]; dsimp; omega
    simp [t', hnot_le]
  · have h1 : ¬ j ≤ k := by rw [Fin.le_def]; exact Nat.not_le_of_gt (Nat.lt_of_succ_lt hj)
    have h2 : j ≠ ⟨k.1 + 1, hk⟩ := by
      intro heq
      have heq_val : j.1 = k.1 + 1 := congrArg Fin.val heq
      omega
    simp [t', h1, h2]

end HelicalLattice

/-! ### 2. Hamiltonian support $\Omega$, $\Omega'$, and $\Phi(\Omega)$
(``--``) -/

section SupportGeometry

/-- Bounded ordered Hamiltonian support $\Omega = \{\omega^0 < \omega^1 < \dots < \omega^r\}
\subset \{0, \dots, i_{\max}\}$ with $\omega^0 = 0$ and $\omega^r = i_{\max}$
(``, ``). -/
@[ext]
structure Support (r : ℕ) where
  /-- Maximum lattice index $i_{\max} = \omega^r$ in the support. -/
  iMax : ℕ
  /-- Strictly increasing positions $\omega^0 < \omega^1 < \dots < \omega^r$ along the helical
  ordering. -/
  pos : Fin (r + 1) → ℕ
  /-- Strict monotonicity $\omega^i < \omega^j$ for $i < j$. -/
  strictMono_pos : StrictMono pos
  /-- Normalization $\omega^0 = 0$. -/
  pos_zero : pos 0 = 0
  /-- Attainment of maximum index $\omega^r = i_{\max}$. -/
  pos_last : pos (Fin.last r) = iMax

lemma Support.pos_le_iMax {r : ℕ} (ω : Support r) (j : Fin (r + 1)) :
    ω.pos j ≤ ω.iMax := by
  rw [← ω.pos_last]
  exact ω.strictMono_pos.monotone (Fin.le_last j)

lemma Support.pos_lt_iMax {r : ℕ} (ω : Support r) (k : Fin r) :
    ω.pos k.castSucc < ω.iMax := by
  rw [← ω.pos_last]
  exact ω.strictMono_pos (Fin.castSucc_lt_last k)

lemma Support.iMax_pos_of_one_le {r : ℕ} (hr : 1 ≤ r) (ω : Support r) :
    0 < ω.iMax := by
  rw [← ω.pos_zero, ← ω.pos_last]
  exact ω.strictMono_pos (Fin.lt_def.mpr (by simpa using Nat.succ_le_iff.mp hr))

/-- The shift-interior index set $\Phi(\Omega) = \{k \in \mathrm{Fin}\,r \mid \exists j, \omega^j =
\omega^k + 1\}$ (``). -/
def Support.phiSet {r : ℕ} (ω : Support r) : Finset (Fin r) :=
  Finset.univ.filter fun k : Fin r ↦ ω.pos k.succ = ω.pos k.castSucc + 1

lemma Support.mem_phiSet_iff {r : ℕ} (ω : Support r) (k : Fin r) :
    k ∈ ω.phiSet ↔ ω.pos k.succ = ω.pos k.castSucc + 1 := by
  simp [Support.phiSet]

/-- Since $\omega^0 < \omega^1 < \dots < \omega^r$ is strictly increasing in $\mathbb{N}$,
$\omega^k + 1 \in \Omega$ if and only if $\omega^{k+1} = \omega^k + 1$. -/
theorem Support.exists_pos_eq_add_one_iff {r : ℕ} (ω : Support r) (k : Fin r) :
    (∃ j : Fin (r + 1), ω.pos j = ω.pos k.castSucc + 1) ↔
      ω.pos k.succ = ω.pos k.castSucc + 1 := by
  constructor
  · rintro ⟨j, hj⟩
    have hlt_j : k.castSucc < j := by
      rw [← ω.strictMono_pos.lt_iff_lt, hj]; omega
    have hle_succ : k.succ ≤ j := Fin.le_def.mpr (by
      have := Fin.lt_def.mp hlt_j; simp [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega)
    have hle_pos : ω.pos k.succ ≤ ω.pos j := ω.strictMono_pos.monotone hle_succ
    have hgt_pos : ω.pos k.castSucc < ω.pos k.succ :=
      ω.strictMono_pos Fin.castSucc_lt_succ
    omega
  · intro h; exact ⟨k.succ, h⟩

/-- Subtype of shift-interior indices $\Phi(\Omega)$. -/
abbrev Support.phiSubtype {r : ℕ} (ω : Support r) := { k : Fin r // k ∈ ω.phiSet }

end SupportGeometry

/-! ### 3. Multi-spin Hamiltonian, parallel-transfer grouping, and partition function -/

section HamiltonianAndPartition

/-- Local energy exponent
$\sum_{\emptyset \ne S \subseteq \Omega} K_S \prod_{j \in S} \sigma_{\omega^j}$
on a window $w : \mathrm{Fin}\,(i_{\max} + 1) \to \mathrm{Bool}$. -/
def localEnergy {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ)
    (w : Fin (ω.iMax + 1) → Bool) : ℝ :=
  ∑ S : Finset (Fin (r + 1)) with S.Nonempty,
    K S * ∏ j ∈ S, isingSpin (w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩)

lemma localEnergy_def {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ)
    (w : Fin (ω.iMax + 1) → Bool) :
    localEnergy ω K w = ∑ S : Finset (Fin (r + 1)) with S.Nonempty,
      K S * ∏ j ∈ S, isingSpin (w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩) := by
  rw [localEnergy]

/-- Dimensionless interaction couplings $K_S = J_S / (k_B T)$ (``). -/
noncomputable def reducedCoupling {α : Type*} (kBT : ℝ) (J : α → ℝ) (S : α) : ℝ :=
  J S / kBT

lemma reducedCoupling_def {α : Type*} (kBT : ℝ) (J : α → ℝ) (S : α) :
    reducedCoupling kBT J S = J S / kBT := by
  rw [reducedCoupling]

/-- Helical lattice Hamiltonian $\mathcal{H}(\sigma)$ (``). -/
def helicalHamiltonian (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (J : Finset (Fin (r + 1)) → ℝ) (σ : ZMod L_tot → Bool) : ℝ :=
  -∑ i : ZMod L_tot, localEnergy ω J (fun k ↦ σ (i + (k.1 : ZMod L_tot)))

lemma helicalHamiltonian_def (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (J : Finset (Fin (r + 1)) → ℝ) (σ : ZMod L_tot → Bool) :
    helicalHamiltonian L_tot ω J σ =
      -∑ i : ZMod L_tot, localEnergy ω J (fun k ↦ σ (i + (k.1 : ZMod L_tot))) := by
  rw [helicalHamiltonian]

/-- Embedded subset of $\mathrm{ZMod}\,L$ determined by translating $S \subseteq \Omega$ by $i$. -/
def shiftedSupportSubset (L_tot : ℕ) {r : ℕ} (ω : Support r)
    (i : ZMod L_tot) (S : Finset (Fin (r + 1))) : Finset (ZMod L_tot) :=
  S.image fun j ↦ i + (ω.pos j : ZMod L_tot)

lemma shiftedSupportSubset_def (L_tot : ℕ) {r : ℕ} (ω : Support r)
    (i : ZMod L_tot) (S : Finset (Fin (r + 1))) :
    shiftedSupportSubset L_tot ω i S = S.image fun j ↦ i + (ω.pos j : ZMod L_tot) := by
  rw [shiftedSupportSubset]

/-- Parallel-transfer grouped couplings $J'_A = \sum_{(i, S) : \Omega_{\tau^i}(S) = A} J_S$
(``). -/
def parallelGroupedCoupling (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (J : Finset (Fin (r + 1)) → ℝ) (A : Finset (ZMod L_tot)) : ℝ :=
  ∑ i : ZMod L_tot, ∑ S : Finset (Fin (r + 1)) with S.Nonempty,
    if shiftedSupportSubset L_tot ω i S = A then J S else 0

lemma parallelGroupedCoupling_def (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (J : Finset (Fin (r + 1)) → ℝ) (A : Finset (ZMod L_tot)) :
    parallelGroupedCoupling L_tot ω J A =
      ∑ i : ZMod L_tot, ∑ S : Finset (Fin (r + 1)) with S.Nonempty,
        if shiftedSupportSubset L_tot ω i S = A then J S else 0 := by
  rw [parallelGroupedCoupling]

/-- Exact identity between $\mathcal{H}(\sigma)$ (``) and the
parallel-transfer grouped Hamiltonian (``--``), when
$\Omega$ embeds injectively in $\mathrm{ZMod}\,L$ ($i_{\max} < L$). -/
theorem helicalHamiltonian_eq_parallelGrouped (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (hL : ω.iMax < L_tot) (J : Finset (Fin (r + 1)) → ℝ) (σ : ZMod L_tot → Bool) :
    helicalHamiltonian L_tot ω J σ =
      -∑ A : Finset (ZMod L_tot) with A.Nonempty,
        parallelGroupedCoupling L_tot ω J A * isingSpinProd A σ := by
  have hinj : Function.Injective (fun j : Fin (r + 1) ↦ (ω.pos j : ZMod L_tot)) := by
    intro j₁ j₂ h
    have hval1 : (ω.pos j₁ : ZMod L_tot).val = ω.pos j₁ :=
      ZMod.val_natCast_of_lt ((ω.pos_le_iMax j₁).trans_lt hL)
    have hval2 : (ω.pos j₂ : ZMod L_tot).val = ω.pos j₂ :=
      ZMod.val_natCast_of_lt ((ω.pos_le_iMax j₂).trans_lt hL)
    have hpos : ω.pos j₁ = ω.pos j₂ := by
      have := congrArg ZMod.val h
      rwa [hval1, hval2] at this
    exact ω.strictMono_pos.injective hpos
  have hinj_shift : ∀ i : ZMod L_tot,
      Function.Injective (fun j : Fin (r + 1) ↦ i + (ω.pos j : ZMod L_tot)) :=
    fun i j₁ j₂ h ↦ hinj (add_left_cancel h)
  have hterm : ∀ (i : ZMod L_tot) (S : Finset (Fin (r + 1))), S.Nonempty →
      (∏ j ∈ S, isingSpin (σ (i + (ω.pos j : ZMod L_tot)))) =
        isingSpinProd (shiftedSupportSubset L_tot ω i S) σ := by
    intro i S _
    rw [isingSpinProd_def, shiftedSupportSubset_def,
      Finset.prod_image (fun a _ b _ hab ↦ hinj_shift i hab)]
  have hnonempty : ∀ (i : ZMod L_tot) (S : Finset (Fin (r + 1))), S.Nonempty →
      (shiftedSupportSubset L_tot ω i S).Nonempty := by
    intro i S hS
    rw [shiftedSupportSubset_def]
    exact hS.image _
  rw [helicalHamiltonian_def]
  congr 1
  simp only [localEnergy_def]
  calc ∑ i : ZMod L_tot, ∑ S ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
        J S * ∏ j ∈ S, isingSpin (σ (i + (ω.pos j : ZMod L_tot)))
      = ∑ i : ZMod L_tot, ∑ S ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
          J S * isingSpinProd (shiftedSupportSubset L_tot ω i S) σ := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun S hS ↦ ?_
        rw [hterm i S (mem_filter.mp hS).2]
    _ = ∑ i : ZMod L_tot, ∑ S ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
          ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
            (if shiftedSupportSubset L_tot ω i S = A then J S else 0) * isingSpinProd A σ := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun S hS ↦ ?_
        have hmem : shiftedSupportSubset L_tot ω i S ∈
            univ.filter (Finset.Nonempty (α := ZMod L_tot)) :=
          mem_filter.mpr ⟨mem_univ _, hnonempty i S (mem_filter.mp hS).2⟩
        rw [Finset.sum_eq_single (shiftedSupportSubset L_tot ω i S)]
        · simp
        · intro A _ hne; simp [Ne.symm hne]
        · intro habs; exact absurd hmem habs
    _ = ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
          (∑ i : ZMod L_tot, ∑ S ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
            if shiftedSupportSubset L_tot ω i S = A then J S else 0) * isingSpinProd A σ := by
        let f : ZMod L_tot → Finset (Fin (r + 1)) → Finset (ZMod L_tot) → ℝ :=
          fun x y A ↦ (if shiftedSupportSubset L_tot ω x y = A then J y else 0) * isingSpinProd A σ
        have hswapA : ∀ x : ZMod L_tot,
            ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
              ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)), f x y A =
            ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
              ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))), f x y A :=
          fun x ↦ Finset.sum_comm
        calc ∑ x : ZMod L_tot,
                ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
                  ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)), f x y A
            = ∑ x : ZMod L_tot,
                ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
                  ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))), f x y A :=
              sum_congr rfl fun x _ ↦ hswapA x
          _ = ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
                ∑ x : ZMod L_tot,
                  ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))), f x y A :=
              Finset.sum_comm
          _ = ∑ A ∈ univ.filter (Finset.Nonempty (α := ZMod L_tot)),
                (∑ x : ZMod L_tot, ∑ y ∈ univ.filter (Finset.Nonempty (α := Fin (r + 1))),
                  if shiftedSupportSubset L_tot ω x y = A then J y else 0) *
                    isingSpinProd A σ := by
              refine sum_congr rfl fun A _ ↦ ?_
              rw [Finset.sum_mul]
              refine sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
    _ = ∑ A : Finset (ZMod L_tot) with A.Nonempty,
          parallelGroupedCoupling L_tot ω J A * isingSpinProd A σ := by
        refine sum_congr rfl fun A _ ↦ ?_
        rw [parallelGroupedCoupling_def]

/-- Finite-volume helical partition function
$Z_L = \sum_\sigma \exp(-\mathcal{H}(\sigma)/(k_B T))$ (``). -/
noncomputable def helicalPartition (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (K : Finset (Fin (r + 1)) → ℝ) : ℝ :=
  ∑ σ : ZMod L_tot → Bool, Real.exp (∑ i : ZMod L_tot,
    localEnergy ω K (fun k ↦ σ (i + (k.1 : ZMod L_tot))))

lemma helicalPartition_def (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (K : Finset (Fin (r + 1)) → ℝ) :
    helicalPartition L_tot ω K = ∑ σ : ZMod L_tot → Bool, Real.exp (∑ i : ZMod L_tot,
      localEnergy ω K (fun k ↦ σ (i + (k.1 : ZMod L_tot)))) := by
  rw [helicalPartition]

theorem helicalPartition_eq_sum_exp_hamiltonian (L_tot : ℕ) [NeZero L_tot] {r : ℕ}
    (ω : Support r) {kBT : ℝ} (_hkT : kBT ≠ 0) (J : Finset (Fin (r + 1)) → ℝ) :
    helicalPartition L_tot ω (reducedCoupling kBT J) =
      ∑ σ : ZMod L_tot → Bool, Real.exp (-helicalHamiltonian L_tot ω J σ / kBT) := by
  rw [helicalPartition_def]
  refine sum_congr rfl fun σ _ ↦ ?_
  congr 1
  simp only [helicalHamiltonian_def, neg_neg, sum_div, localEnergy_def, reducedCoupling_def]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun S _ ↦ ?_
  ring

theorem helicalPartition_pos (L_tot : ℕ) [NeZero L_tot] {r : ℕ} (ω : Support r)
    (K : Finset (Fin (r + 1)) → ℝ) :
    0 < helicalPartition L_tot ω K := by
  rw [helicalPartition_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

end HamiltonianAndPartition

/-! ### 4. Binary spin indexing (``, ``) and elementary transfer matrix -/

section TransferMatrixSection

/-- Binary bit-weight encoding $p = \sum_{k=0}^{M-1} \frac{1 - \sigma_k}{2} 2^k \in
\{0, \dots, 2^M - 1\}$ (``, ``). -/
def spinTupleNat (M : ℕ) (s : Fin M → Bool) : ℕ :=
  ∑ k : Fin M, (if s k then 0 else 1) * 2 ^ k.1

lemma spinTupleNat_lt (M : ℕ) (s : Fin M → Bool) :
    spinTupleNat M s < 2 ^ M := by
  induction M with
  | zero => simp [spinTupleNat]
  | succ M ih =>
    rw [spinTupleNat, Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin M, (if s i.castSucc then 0 else 1) * 2 ^ i.castSucc.1 < 2 ^ M :=
      ih (fun i ↦ s i.castSucc)
    have hlast : (if s (Fin.last M) then 0 else 1) * 2 ^ (Fin.last M).1 ≤ 2 ^ M := by
      rw [Fin.val_last]
      split_ifs <;> omega
    rw [pow_succ]
    omega

private lemma spinTupleNat_inj (M : ℕ) {s t : Fin M → Bool}
    (h : spinTupleNat M s = spinTupleNat M t) : s = t := by
  induction M with
  | zero => ext i; exact Fin.elim0 i
  | succ M ih =>
    let s' : Fin M → Bool := fun i ↦ s i.castSucc
    let t' : Fin M → Bool := fun i ↦ t i.castSucc
    have hs_eq : ∑ i : Fin M, (if s i.castSucc then 0 else 1) * 2 ^ i.castSucc.1 =
        spinTupleNat M s' := rfl
    have ht_eq : ∑ i : Fin M, (if t i.castSucc then 0 else 1) * 2 ^ i.castSucc.1 =
        spinTupleNat M t' := rfl
    rw [spinTupleNat, spinTupleNat, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      hs_eq, ht_eq] at h
    simp only [Fin.val_last] at h
    have hs_lt := spinTupleNat_lt M s'
    have ht_lt := spinTupleNat_lt M t'
    have hpos : 0 < 2 ^ M := by positivity
    have hdiv := congrArg (· / 2 ^ M) h
    have hmod := congrArg (· % 2 ^ M) h
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hs_lt, Nat.div_eq_of_lt ht_lt, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt ht_lt] at hmod
    have hfront : s' = t' := ih hmod
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · cases hs : s (Fin.last M) <;> cases ht : t (Fin.last M) <;> simp [hs, ht] at hdiv ⊢
    · exact congrFun hfront j

private def natToSpinTuple (M n : ℕ) : Fin M → Bool :=
  fun k ↦ (n / 2 ^ k.1) % 2 = 0

private lemma spinTupleNat_natToSpinTuple (M n : ℕ) :
    spinTupleNat M (natToSpinTuple M n) = n % 2 ^ M := by
  induction M generalizing n with
  | zero => simp [spinTupleNat, Nat.mod_one]
  | succ M ih =>
    rw [spinTupleNat, Fin.sum_univ_castSucc]
    have hcongr : ∑ k : Fin M,
        (if natToSpinTuple (M + 1) n k.castSucc then 0 else 1) * 2 ^ k.castSucc.1 =
        spinTupleNat M (natToSpinTuple M n) := rfl
    rw [hcongr, ih n, Fin.val_last]
    have hbit : (if natToSpinTuple (M + 1) n (Fin.last M) then 0 else 1) = (n / 2 ^ M) % 2 := by
      simp only [natToSpinTuple, Fin.val_last]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ M) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit, pow_succ, Nat.mul_comm _ (2 ^ M)]
    have hdiv_mod : (n % 2 ^ M + 2 ^ M * (n / 2 ^ M)) % (2 ^ M * 2) =
        n % 2 ^ M + 2 ^ M * (n / 2 ^ M % 2) := by
      rw [Nat.mod_add_div, Nat.mod_mul, Nat.add_comm]
    rw [← hdiv_mod, Nat.mod_add_div]

/-- Explicit binary indexing equivalence
$(\mathrm{Fin}\,M \to \mathrm{Bool}) \simeq \mathrm{Fin}\,(2^M)$
matching `` and `` in `arXiv:2103.08425v1`. -/
def spinTupleToFinIdx (M : ℕ) : (Fin M → Bool) ≃ Fin (2 ^ M) where
  toFun s := ⟨spinTupleNat M s, spinTupleNat_lt M s⟩
  invFun n := natToSpinTuple M n.1
  left_inv s := spinTupleNat_inj M (by
    rw [spinTupleNat_natToSpinTuple, Nat.mod_eq_of_lt (spinTupleNat_lt M s)])
  right_inv n := Fin.ext (by
    change spinTupleNat M (natToSpinTuple M n.1) = n.1
    rw [spinTupleNat_natToSpinTuple, Nat.mod_eq_of_lt n.isLt])

lemma spinTupleToFinIdx_apply (M : ℕ) (s : Fin M → Bool) :
    (spinTupleToFinIdx M s).1 =
      ∑ k : Fin M, (if s k then 0 else 1) * 2 ^ k.1 := by
  rw [spinTupleToFinIdx]; rfl

lemma spin_half_one_sub_eq (b : Bool) :
    (1 - isingSpin b) / 2 = if b then (0 : ℝ) else 1 := by
  cases b <;> norm_num

/-- Combine two overlapping $M$-tuples $(p, q)$ into the $(M + 1)$-window
$(\sigma_{\tau^0}, \dots, \sigma_{\tau^M})$ when $p_{k+1} = q_k$ ($0 < M$). -/
def joinWindow {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool) : Fin (M + 1) → Bool :=
  Fin.cons (p ⟨0, hM⟩) q

lemma joinWindow_def {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool) :
    joinWindow hM p q = Fin.cons (p ⟨0, hM⟩) q := by
  rw [joinWindow]

lemma joinWindow_zero {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool) :
    joinWindow hM p q 0 = p ⟨0, hM⟩ := by
  rw [joinWindow_def, Fin.cons_zero]

lemma joinWindow_castSucc {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool)
    (h_ov : ∀ k : Fin (M - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩) (k : Fin M) :
    joinWindow hM p q k.castSucc = p k := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
  · have hk_eq : k = ⟨0, hM⟩ := Fin.ext hk0
    rw [hk_eq, joinWindow]
    rfl
  · let j : Fin (M - 1) := ⟨k.1 - 1, by omega⟩
    have hsucc : joinWindow hM p q k.castSucc = q ⟨k.1 - 1, by omega⟩ := by
      rw [joinWindow]
      have hcast : k.castSucc = (⟨k.1 - 1, by omega⟩ : Fin M).succ := by
        ext; simp; omega
      rw [hcast]
      exact Fin.cons_succ (α := fun _ ↦ Bool) (p ⟨0, hM⟩) q ⟨k.1 - 1, by omega⟩
    have hqp : q ⟨j.1, by omega⟩ = p ⟨j.1 + 1, by omega⟩ := (h_ov j).symm
    have hk_eq : (⟨j.1 + 1, by omega⟩ : Fin M) = k := by ext; simp [j]; omega
    rw [hsucc]
    change q ⟨j.1, by omega⟩ = p k
    rw [hqp, hk_eq]

lemma joinWindow_last {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool) :
    joinWindow hM p q (Fin.last M) = q ⟨M - 1, by omega⟩ := by
  have hlast : Fin.last M = (⟨M - 1, by omega⟩ : Fin M).succ := by
    ext; simp; omega
  rw [joinWindow, hlast, Fin.cons_succ]

lemma joinWindow_succ {M : ℕ} (hM : 0 < M) (p q : Fin M → Bool) (k : Fin M) :
    joinWindow hM p q k.succ = q k := by
  rw [joinWindow, Fin.cons_succ]

/-- Elementary transfer matrix $\Theta$ of size $2^{i_{\max}} \times 2^{i_{\max}}$
(``). For $i_{\max} \ge 1$, entry $(p, q)$ is $\exp(\text{localEnergy})$ when
$p$ and $q$ overlap consistently ($p_{k+1} = q_k$), and $0$ otherwise; for $i_{\max} = 0$, the
$1 \times 1$ matrix has entry $\sum_{\sigma} \exp(\text{localEnergy})$. -/
noncomputable def transferMatrix {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ) :
    Matrix (Fin ω.iMax → Bool) (Fin ω.iMax → Bool) ℝ :=
  Matrix.of fun p q ↦
    if hM : 0 < ω.iMax then
      if ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩ then
        Real.exp (localEnergy ω K (joinWindow hM p q))
      else 0
    else
      ∑ s : Bool, Real.exp (localEnergy ω K (fun _ ↦ s))

lemma transferMatrix_def {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ) :
    transferMatrix ω K = Matrix.of fun p q ↦
      if hM : 0 < ω.iMax then
        if ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩ then
          Real.exp (localEnergy ω K (joinWindow hM p q))
        else 0
      else
        ∑ s : Bool, Real.exp (localEnergy ω K (fun _ ↦ s)) := by
  rw [transferMatrix]

lemma transferMatrix_apply_of_pos {r : ℕ} (ω : Support r) (hM : 0 < ω.iMax)
    (K : Finset (Fin (r + 1)) → ℝ) (p q : Fin ω.iMax → Bool) :
    transferMatrix ω K p q =
      if ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩ then
        Real.exp (localEnergy ω K (joinWindow hM p q))
      else 0 := by
  simp [transferMatrix_def, hM]

lemma transferMatrix_apply_of_zero {r : ℕ} (ω : Support r) (hM : ω.iMax = 0)
    (K : Finset (Fin (r + 1)) → ℝ) (p q : Fin ω.iMax → Bool) :
    transferMatrix ω K p q = ∑ s : Bool, Real.exp (localEnergy ω K (fun _ ↦ s)) := by
  simp [transferMatrix_def, hM]

theorem transferMatrix_nonneg {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ)
    (p q : Fin ω.iMax → Bool) : 0 ≤ transferMatrix ω K p q := by
  rw [transferMatrix_def, Matrix.of_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma finRotate_val_of_ne_zero {L_tot : ℕ} (hL : L_tot ≠ 0) (t : Fin L_tot) :
    ((finRotate L_tot t).1 : ZMod L_tot) = (t.1 : ZMod L_tot) + 1 := by
  have : NeZero L_tot := ⟨hL⟩
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  rw [coe_finRotate]
  split_ifs with hlast
  · have ht_val : t.1 = L' := congrArg Fin.val hlast
    rw [ht_val, Nat.cast_zero]
    have hsum : ((L' : ZMod (L' + 1)) + 1) = ((L' + 1 : ℕ) : ZMod (L' + 1)) := by
      push_cast; rfl
    rw [hsum, ZMod.natCast_self]
  · push_cast; rfl

/-- Exact trace representation $Z_L = \mathrm{Tr}(\Theta^L)$ (``) for
all lattice sizes $L \ge 1$. -/
theorem helicalPartition_eq_trace_pow_transferMatrix (L_tot : ℕ) [NeZero L_tot]
    {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ) :
    helicalPartition L_tot ω K = (transferMatrix ω K ^ L_tot).trace := by
  have hL_ne : L_tot ≠ 0 := NeZero.ne L_tot
  rw [helicalPartition_def, Matrix.trace_pow_eq_sum_prod _ hL_ne]
  by_cases hM : 0 < ω.iMax
  · let toWalk : (ZMod L_tot → Bool) → (Fin L_tot → (Fin ω.iMax → Bool)) :=
      fun σ t k ↦ σ ((t.1 : ZMod L_tot) + (k.1 : ZMod L_tot))
    let fromWalk : (Fin L_tot → (Fin ω.iMax → Bool)) → (ZMod L_tot → Bool) :=
      fun w i ↦ w ⟨i.val, ZMod.val_lt i⟩ ⟨0, hM⟩
    have h_valid : ∀ w : Fin L_tot → (Fin ω.iMax → Bool),
        (∀ t : Fin L_tot, ∀ k : Fin (ω.iMax - 1),
          w t ⟨k.1 + 1, by omega⟩ = w (finRotate L_tot t) ⟨k.1, by omega⟩) →
        ∀ (t : Fin L_tot) (k : Fin ω.iMax),
          w t k = w ⟨((t.1 + k.1) % L_tot), Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne)⟩ ⟨0, hM⟩ := by
      intro w hw t k
      obtain ⟨m, hm⟩ := k
      induction m generalizing t with
      | zero => simp [Nat.mod_eq_of_lt t.isLt]
      | succ m ihm =>
        have h1 : w t ⟨m + 1, hm⟩ = w (finRotate L_tot t) ⟨m, by omega⟩ :=
          hw t ⟨m, by omega⟩
        rw [h1, ihm (finRotate L_tot t) (by omega)]
        refine congrArg (fun x ↦ w x ⟨0, hM⟩) (Fin.ext ?_)
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL_ne
        dsimp only
        rw [coe_finRotate]
        split_ifs with hlast
        · have ht_val : t.1 = L' := congrArg Fin.val hlast
          rw [ht_val, zero_add]
          have hsum : L' + (m + 1) = (L' + 1) + m := by omega
          rw [hsum, Nat.add_mod_left]
        · have ht_lt : t.1 + 1 < L' + 1 := by
            have hne : t.1 ≠ L' := fun h ↦ hlast (Fin.ext h)
            omega
          have hrot_val : (finRotate L'.succ t).1 = t.1 + 1 := by
            rw [coe_finRotate]
            simp [hlast]
          rw [Nat.add_assoc, Nat.add_comm 1 m]
    have h_nz_iff : ∀ w : Fin L_tot → (Fin ω.iMax → Bool),
        (∏ t : Fin L_tot, transferMatrix ω K (w t) (w (finRotate L_tot t))) ≠ 0 ↔
        ∀ t : Fin L_tot, ∀ k : Fin (ω.iMax - 1),
          w t ⟨k.1 + 1, by omega⟩ = w (finRotate L_tot t) ⟨k.1, by omega⟩ := by
      intro w
      rw [Finset.prod_ne_zero_iff]
      refine ⟨fun h t ↦ ?_, fun h t _ ↦ ?_⟩
      · have ht := h t (mem_univ t)
        rw [transferMatrix_apply_of_pos ω hM] at ht
        by_contra hnot
        rw [ite_eq_right (fun hc ↦ absurd hc hnot)] at ht
        exact ht rfl
      · rw [transferMatrix_apply_of_pos ω hM, ite_eq_left (h t)]
        exact Real.exp_ne_zero _
    have h_sum_eq : ∑ w : Fin L_tot → (Fin ω.iMax → Bool),
        (∏ t : Fin L_tot, transferMatrix ω K (w t) (w (finRotate L_tot t))) =
        ∑ w ∈ univ.filter (fun w : Fin L_tot → (Fin ω.iMax → Bool) ↦
          ∀ t : Fin L_tot, ∀ k : Fin (ω.iMax - 1),
            w t ⟨k.1 + 1, by omega⟩ = w (finRotate L_tot t) ⟨k.1, by omega⟩),
          ∏ t : Fin L_tot, transferMatrix ω K (w t) (w (finRotate L_tot t)) := by
      rw [Finset.sum_filter]
      refine sum_congr rfl fun w _ ↦ ?_
      split_ifs with h
      · rfl
      · by_contra hne
        exact h ((h_nz_iff w).mp hne)
    rw [h_sum_eq]
    refine Finset.sum_bij (fun σ _ ↦ toWalk σ) ?_ ?_ ?_ ?_
    · intro σ _
      rw [mem_filter]
      refine ⟨mem_univ _, fun t k ↦ ?_⟩
      simp only [toWalk]
      rw [finRotate_val_of_ne_zero hL_ne t]
      congr 1; push_cast; ring
    · intro σ₁ _ σ₂ _ heq
      ext i
      have h0 := congrFun (congrFun heq ⟨i.val, ZMod.val_lt i⟩) ⟨0, hM⟩
      simpa [toWalk, ZMod.natCast_zmod_val] using h0
    · intro w hw
      rw [mem_filter] at hw
      refine ⟨fromWalk w, mem_univ _, ?_⟩
      ext t k
      have hvalid := h_valid w hw.2 t k
      simp only [toWalk, fromWalk]
      have hval : ((t.1 : ZMod L_tot) + (k.1 : ZMod L_tot)).val = (t.1 + k.1) % L_tot := by
        rw [← Nat.cast_add, ZMod.val_natCast]
      rw [hvalid]
      exact congrArg (fun x ↦ w x ⟨0, hM⟩) (Fin.ext (by exact hval))
    · intro σ _
      have hexp_eq : Real.exp (∑ i : ZMod L_tot,
          localEnergy ω K (fun k ↦ σ (i + (k.1 : ZMod L_tot)))) =
          ∏ i : ZMod L_tot, Real.exp (localEnergy ω K (fun k ↦ σ (i + (k.1 : ZMod L_tot)))) :=
        Real.exp_sum _ _
      rw [hexp_eq]
      let e : Fin L_tot ≃ ZMod L_tot := (ZMod.finEquiv L_tot).toEquiv
      have he_apply : ∀ t : Fin L_tot, e t = (t.1 : ZMod L_tot) := by
        intro t
        have : NeZero L_tot := ⟨hL_ne⟩
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL_ne
        have h1 : ZMod.val (e t) = t.1 := by simp [e, ZMod.finEquiv]; rfl
        have h2 : ZMod.val ((t.1 : ℕ) : ZMod (L' + 1)) = t.1 := ZMod.val_natCast_of_lt t.isLt
        exact ZMod.val_injective (L' + 1) (h1.trans h2.symm)
      rw [← e.prod_comp]
      refine prod_congr rfl fun t _ ↦ ?_
      have hov : ∀ k : Fin (ω.iMax - 1),
          toWalk σ t ⟨k.1 + 1, by omega⟩ = toWalk σ (finRotate L_tot t) ⟨k.1, by omega⟩ := by
        intro k
        simp only [toWalk]
        rw [finRotate_val_of_ne_zero hL_ne t]
        congr 1; push_cast; ring
      rw [transferMatrix_apply_of_pos ω hM, ite_eq_left hov]
      congr 2
      ext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [joinWindow_last, he_apply]
        simp only [toWalk]
        rw [finRotate_val_of_ne_zero hL_ne t]
        have hadd : (ω.iMax : ZMod L_tot) = 1 + ((ω.iMax - 1 : ℕ) : ZMod L_tot) := by
          have : (ω.iMax : ℕ) = 1 + (ω.iMax - 1) := by omega
          have hcast := congrArg (fun n : ℕ ↦ (n : ZMod L_tot)) this
          simpa [Nat.cast_add, Nat.cast_one] using hcast
        change σ ((t.1 : ZMod L_tot) + (ω.iMax : ZMod L_tot)) =
          σ ((t.1 : ZMod L_tot) + 1 + ((ω.iMax - 1 : ℕ) : ZMod L_tot))
        congr 1; rw [hadd]; ring
      · rw [joinWindow_castSucc hM (toWalk σ t) (toWalk σ (finRotate L_tot t)) hov j, he_apply]
        rfl
  · have hM0 : ω.iMax = 0 := Nat.eq_zero_of_not_pos hM
    let st0 : Fin ω.iMax → Bool := fun i ↦ False.elim (by have := i.isLt; omega)
    have huniq_st : ∀ p : Fin ω.iMax → Bool, p = st0 := fun p ↦ by
      ext i; exact False.elim (by have := i.isLt; omega)
    have hsum_st : ∀ g : (Fin ω.iMax → Bool) → ℝ, ∑ p : Fin ω.iMax → Bool, g p = g st0 := by
      intro g
      rw [Finset.sum_eq_single st0]
      · intro p _ hp; exact absurd (huniq_st p) hp
      · intro hnot; exact absurd (mem_univ st0) hnot
    have hpow : ∀ n : ℕ, 1 ≤ n → (transferMatrix ω K ^ n) st0 st0 =
        (∑ s : Bool, Real.exp (localEnergy ω K (fun _ ↦ s))) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn_pos
        · simp [transferMatrix_apply_of_zero ω hM0]
        · have hmul : (transferMatrix ω K ^ (n + 1)) st0 st0 =
              (transferMatrix ω K ^ n * transferMatrix ω K) st0 st0 := by
            rw [pow_succ]
          rw [hmul, Matrix.mul_apply, hsum_st, ihn hn_pos,
            transferMatrix_apply_of_zero ω hM0, pow_succ]
    have htr : (transferMatrix ω K ^ L_tot).trace =
        (∑ s : Bool, Real.exp (localEnergy ω K (fun _ ↦ s))) ^ L_tot := by
      change ∑ p : Fin ω.iMax → Bool, (transferMatrix ω K ^ L_tot) p p = _
      rw [hsum_st]
      exact hpow L_tot (Nat.pos_of_ne_zero hL_ne)
    have h_const_local : ∀ (σ : ZMod L_tot → Bool) (i : ZMod L_tot),
        localEnergy ω K (fun k ↦ σ (i + (k.1 : ZMod L_tot))) =
          localEnergy ω K (fun _ ↦ σ i) := by
      intro σ i
      simp only [localEnergy_def]
      refine sum_congr rfl fun S _ ↦ ?_
      congr 1; refine prod_congr rfl fun j _ ↦ ?_
      have hj0 : ω.pos j = 0 := Nat.eq_zero_of_le_zero ((ω.pos_le_iMax j).trans_eq hM0)
      simp [hj0]
    simp_rw [h_const_local]
    have hexp_prod : ∀ σ : ZMod L_tot → Bool,
        Real.exp (∑ i : ZMod L_tot, localEnergy ω K (fun _ ↦ σ i)) =
          ∏ i : ZMod L_tot, Real.exp (localEnergy ω K (fun _ ↦ σ i)) :=
      fun σ ↦ Real.exp_sum _ _
    simp_rw [hexp_prod]
    rw [← Fintype.prod_sum
      (fun (_ : ZMod L_tot) (s : Bool) ↦ Real.exp (localEnergy ω K (fun _ ↦ s)))]
    simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
    have hwalk_uniq : ∀ w : Fin L_tot → (Fin ω.iMax → Bool), w = fun _ ↦ st0 := fun w ↦ by
      ext t i; exact False.elim (by have := i.isLt; omega)
    have hsum_walk : ∑ w : Fin L_tot → (Fin ω.iMax → Bool),
        ∏ t : Fin L_tot, transferMatrix ω K (w t) (w (finRotate L_tot t)) =
        ∏ t : Fin L_tot, transferMatrix ω K st0 st0 := by
      rw [Finset.sum_eq_single (fun _ ↦ st0)]
      · intro w _ hw; exact absurd (hwalk_uniq w) hw
      · intro hnot; exact absurd (mem_univ (fun _ ↦ st0)) hnot
    rw [hsum_walk, transferMatrix_apply_of_zero ω hM0, Finset.prod_const, Finset.card_fin]

/-- Raising the transfer matrix to the power $\max(i_{\max}, 1)$ produces strictly positive entries
everywhere (``), proving primitivity (`\cite{Perron}`). -/
theorem pow_transferMatrix_pos {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ)
    (p q : Fin ω.iMax → Bool) :
    0 < (transferMatrix ω K ^ max ω.iMax 1) p q := by
  by_cases hM : 0 < ω.iMax
  · have hmax : max ω.iMax 1 = ω.iMax := max_eq_left hM
    rw [hmax]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ω.iMax = m + 1 := ⟨ω.iMax - 1, by omega⟩
    have hpow_eq : (transferMatrix ω K ^ ω.iMax) p q =
        ∑ w : Fin m → (Fin ω.iMax → Bool),
          ∏ t : Fin (m + 1),
            transferMatrix ω K
              (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) p w t)
              (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w q t) := by
      have h1 : transferMatrix ω K ^ ω.iMax = transferMatrix ω K ^ (m + 1) := by
        congr 1
      rw [h1, Matrix.pow_succ_apply_eq_sum_prod]
    rw [hpow_eq]
    let w₀ : Fin m → (Fin ω.iMax → Bool) := fun t k ↦
      if h : (t.1 + 1 + k.1) < ω.iMax then p ⟨t.1 + 1 + k.1, h⟩
      else q ⟨t.1 + 1 + k.1 - ω.iMax, by omega⟩
    have hpos_term : 0 < ∏ t : Fin (m + 1),
        transferMatrix ω K
          (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) p w₀ t)
          (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ q t) := by
      refine Finset.prod_pos fun t _ ↦ ?_
      have hov : ∀ j : Fin (ω.iMax - 1),
          Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) p w₀ t ⟨j.1 + 1, by omega⟩ =
            Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ q t ⟨j.1, by omega⟩ := by
        intro j
        have hm_eq : m = ω.iMax - 1 := by omega
        have hj_lt : j.1 < m := by omega
        refine Fin.cases ?_ (fun t' ↦ ?_) t
        · simp only [Fin.cons_zero]
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · exfalso; omega
          · have h0 : (0 : Fin (m + 1)) = (⟨0, hmpos⟩ : Fin m).castSucc := by ext; rfl
            rw [h0, Fin.snoc_castSucc]
            have hlt : 1 + j.1 < ω.iMax := by omega
            have hw₀ : w₀ ⟨0, hmpos⟩ ⟨j.1, by omega⟩ = p ⟨1 + j.1, hlt⟩ := by
              change (if h : (0 + 1 + j.1) < ω.iMax then p ⟨0 + 1 + j.1, h⟩
                else q ⟨0 + 1 + j.1 - ω.iMax, by omega⟩) = p ⟨1 + j.1, hlt⟩
              split_ifs with hcond
              · congr 1
              · exfalso; omega
            rw [hw₀]
            congr 1; ext; dsimp; exact Nat.add_comm j.1 1
        · simp only [Fin.cons_succ]
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt t'.isLt) with hlast | hlt
          · have hsnoc : Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ q t'.succ = q := by
              have heq : t'.succ = Fin.last m := by ext; dsimp; omega
              rw [heq, Fin.snoc_last]
            rw [hsnoc]
            have hge : ¬ (t'.1 + 1 + (j.1 + 1) < ω.iMax) := by omega
            simp only [w₀, dite_eq_right (fun hc ↦ absurd hc hge)]
            congr 1; ext; dsimp; omega
          · have hsnoc : Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w₀ q t'.succ =
                w₀ ⟨t'.1 + 1, hlt⟩ := by
              have heq : t'.succ = (⟨t'.1 + 1, hlt⟩ : Fin m).castSucc := by
                ext; simp
              rw [heq, Fin.snoc_castSucc]
            rw [hsnoc]
            simp only [w₀]
            split_ifs with h1 h2 h3
            · congr 1; ext; dsimp; omega
            · exfalso; omega
            · exfalso; omega
            · congr 1; ext; dsimp; omega
      rw [transferMatrix_apply_of_pos ω hM, ite_eq_left hov]
      exact Real.exp_pos _
    refine lt_of_lt_of_le hpos_term ?_
    exact Finset.single_le_sum (f := fun w : Fin m → (Fin ω.iMax → Bool) ↦
      ∏ t : Fin (m + 1), transferMatrix ω K
        (Fin.cons (α := fun _ ↦ (Fin ω.iMax → Bool)) p w t)
        (Fin.snoc (α := fun _ ↦ (Fin ω.iMax → Bool)) w q t))
      (fun w _ ↦ Finset.prod_nonneg fun t _ ↦ transferMatrix_nonneg ω K _ _) (mem_univ w₀)
  · have hM0 : ω.iMax = 0 := Nat.eq_zero_of_not_pos hM
    have hmax : max ω.iMax 1 = 1 := by omega
    rw [hmax, pow_one, transferMatrix_apply_of_zero ω hM0]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The elementary transfer matrix $\Theta$ is primitive (`Matrix.IsPrimitive`). -/
theorem isPrimitive_transferMatrix {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ) :
    (transferMatrix ω K).IsPrimitive :=
  ⟨transferMatrix_nonneg ω K, max ω.iMax 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _),
    pow_transferMatrix_pos ω K⟩

/-- The elementary transfer matrix $\Theta$ is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_transferMatrix {r : ℕ} (ω : Support r) (K : Finset (Fin (r + 1)) → ℝ) :
    (transferMatrix ω K).IsIrreducible :=
  (isPrimitive_transferMatrix ω K).isIrreducible

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- For any primitive nonnegative matrix $A$ on a nonempty finite type,
$n^{-1} \ln \mathrm{Tr}(A^n) \to \ln \rho(A)$ as $n \to \infty$. -/
theorem isPrimitive_tendsto_inv_mul_log_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPrimitive) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((A ^ n).trace))
      atTop (𝓝 (Real.log A.perronRoot)) := by
  have hr_pos : 0 < A.perronRoot := perronRoot_pos_of_isIrreducible hA.isIrreducible
  have hlim_mat : Tendsto (fun k : ℕ ↦ ((A.perronRoot)⁻¹ • A) ^ k)
      atTop (𝓝 hA.isIrreducible.perronProjection) :=
    hA.tendsto_pow_perronRoot_inv_smul
  have hcont_tr : Continuous (fun M : Matrix ι ι ℝ ↦ M.trace) := by
    simp only [Matrix.trace, Matrix.diag]
    exact continuous_sum_aux _ _ fun i _ ↦ continuous_apply_apply i i
  have hlim_tr : Tendsto (fun k : ℕ ↦ (((A.perronRoot)⁻¹ • A) ^ k).trace)
      atTop (𝓝 hA.isIrreducible.perronProjection.trace) :=
    (hcont_tr.tendsto _).comp hlim_mat
  have htr_proj : hA.isIrreducible.perronProjection.trace = 1 := by
    obtain ⟨_, _, _, v, w, hv, hw, hAv, hAw, hwv⟩ :=
      hA.isIrreducible.exists_normalized_perron_eigenvectors
    rw [← hA.isIrreducible.vecMulVec_eq_perronProjection hv hw hAv hAw hwv]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]
    simpa [dotProduct, mul_comm] using hwv
  rw [htr_proj] at hlim_tr
  have hlim_log : Tendsto (fun k : ℕ ↦ Real.log ((((A.perronRoot)⁻¹ • A) ^ k).trace))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hlim_tr
  rw [Real.log_one] at hlim_log
  have hlim_div : Tendsto (fun k : ℕ ↦
      (k : ℝ)⁻¹ * Real.log ((((A.perronRoot)⁻¹ • A) ^ k).trace)) atTop (𝓝 (0 * 0)) :=
    tendsto_inv_atTop_nhds_zero_nat.mul hlim_log
  rw [mul_zero] at hlim_div
  have hlim_add : Tendsto (fun k : ℕ ↦
      (k : ℝ)⁻¹ * Real.log ((((A.perronRoot)⁻¹ • A) ^ k).trace) + Real.log A.perronRoot)
      atTop (𝓝 (0 + Real.log A.perronRoot)) :=
    hlim_div.add tendsto_const_nhds
  rw [zero_add] at hlim_add
  refine hlim_add.congr' ?_
  have hev_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (((A.perronRoot)⁻¹ • A) ^ k).trace :=
    hlim_tr (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev_pos, eventually_ge_atTop 1] with k htr_pos hk1
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hpow_tr : (((A.perronRoot)⁻¹ • A) ^ k).trace =
      (A.perronRoot)⁻¹ ^ k * (A ^ k).trace := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
  have htrA_pos : 0 < (A ^ k).trace := by
    have hmul : 0 < (A.perronRoot)⁻¹ ^ k * (A ^ k).trace := hpow_tr ▸ htr_pos
    exact (mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr hr_pos) k)).mp hmul
  rw [hpow_tr, Real.log_mul (pow_ne_zero k (inv_ne_zero hr_pos.ne')) htrA_pos.ne',
    Real.log_pow, Real.log_inv]
  have hcancel : (k : ℝ)⁻¹ * -(↑k * Real.log A.perronRoot) + Real.log A.perronRoot = 0 := by
    field_simp
    ring
  linarith

/-- Thermodynamic-limit free energy formula (``, ``):
$\lim_{L \to \infty} L^{-1} \ln Z_L = \ln \lambda_{\max}(\Theta)$. -/
theorem tendsto_inv_mul_log_helicalPartition {r : ℕ} (ω : Support r)
    (K : Finset (Fin (r + 1)) → ℝ) :
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ r ω K))
      atTop (𝓝 (Real.log (transferMatrix ω K).perronRoot)) := by
  refine (isPrimitive_tendsto_inv_mul_log_trace_pow
    (isPrimitive_transferMatrix ω K)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L_tot hL
  have h0 : L_tot ≠ 0 := by omega
  have hcond : (if h0' : L_tot = 0 then (1 : ℝ) else @helicalPartition L_tot ⟨h0'⟩ r ω K) =
      @helicalPartition L_tot ⟨h0⟩ r ω K := dite_eq_right (fun h ↦ absurd h h0)
  rw [hcond]
  congr 2
  exact (@helicalPartition_eq_trace_pow_transferMatrix L_tot ⟨h0⟩ r ω K).symm

end TransferMatrixSection

end Papers.arxiv_2103_08425

end
