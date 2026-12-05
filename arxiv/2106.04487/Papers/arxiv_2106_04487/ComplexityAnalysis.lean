module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.TreeAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 4.2 Operation Counts, Complexity Bounds, and Radial Compression Analysis

Formalizes the Section 4.2 arithmetic work counts (`denseWork`, `s2mWork`, `m2tWork`,
`fktOpCount`), the exact operation count bound Eq. (10) (`\label{eq:firstcomplexity}`), the
asymptotic low-rank mode dimension `\mathcal{P} = \binom{d+p}{p} = \mathcal{O}(d^p)`, the
geometric complexity bounds Eq. (11) (`\label{eq:secondcomplexity}`), and the radial-compression
degree analysis (`sum_harmonicDim_eq`, `compressedTermCount_le_fixed_dim`,
`sum_harmonicDim_not_le_const_mul_pow_pred`) of Ryan, Ament, Gomes, and Damle,
*The Fast Kernel Transform* (`arXiv:2106.04487v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04487.fktOpCount`, `Papers.arxiv_2106_04487.fktOpCount_le`: total
  Algorithm 1 arithmetic work and exact tree-parameter bound Eq. (10).
* `Papers.arxiv_2106_04487.fktTermCount_le_const_mul_pow`,
  `Papers.arxiv_2106_04487.fktTermCount_isBigO_pow`: explicit and asymptotic `\mathcal{O}(d^p)`
  bound on the multipole rank `\mathcal{P}`.
* `Papers.arxiv_2106_04487.fktOpCount_real_le_secondcomplexity`,
  `Papers.arxiv_2106_04487.fktOpCount_real_le_collapsed`: geometric complexity bounds Eq. (11).
* `Papers.arxiv_2106_04487.sum_harmonicDim_eq`,
  `Papers.arxiv_2106_04487.compressedTermCount_le_fixed_dim`,
  `Papers.arxiv_2106_04487.sum_harmonicDim_not_le_const_mul_pow_pred`: closed-form sum of
  hyperspherical harmonic dimensions, `\mathcal{O}(p^{d-1})` fixed-`d` bound under radial
  compression, and fixed-`p` lower bound showing `\Theta(d^p)` scaling as `d → ∞`.

## Source notes

* In Section 4.2 (line 463 of `neurips_2021.tex`), replacing the radial rank `\lfloor(p-k)/2\rfloor
  + 1` by a constant `R_max` is claimed to reduce the expansion size `\mathcal{P}` by a factor of
  `d` so that `d_a^p` becomes `d_a^{p-1}` in Eq. (11). In fact, `\sum_{k=0}^p |\mathcal{H}_k| =
  \binom{d+p-1}{d-1} + \binom{d+p-2}{d-1}` (for `p ≥ 2`, `d ≥ 2`), which reduces the degree in `p`
  at fixed `d` from `p^d` to `p^{d-1}` (a factor of `p`), whereas at fixed `p ≥ 1` it still grows
  as `\Theta(d^p)` as `d → ∞` (proved in `sum_harmonicDim_eq`, `compressedTermCount_le_fixed_dim`,
  and `sum_harmonicDim_not_le_const_mul_pow_pred`).
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2106_04487

section ComplexityAnalysis

/-- Dense near-field arithmetic work `\sum_{l ∈ leaves} |N_l| · |B_l|` (Section 4.2). -/
def denseWork {d N : ℕ} : SpatialTree d N → ℕ
  | .leaf idx _ _ _ nr => nr.card * idx.card
  | .branch _ _ _ _ l r => denseWork l + denseWork r

@[simp]
theorem denseWork_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) :
    denseWork (SpatialTree.leaf idx lo hi f nr) = nr.card * idx.card := by rfl

@[simp]
theorem denseWork_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    denseWork (SpatialTree.branch idx lo hi f l r) = denseWork l + denseWork r := by rfl

/-- Source-to-multipole (`s2m`) arithmetic work `\sum_{b ∈ nodes} |B_b| · P` (Section 4.2). -/
def s2mWork {d N : ℕ} : SpatialTree d N → ℕ → ℕ
  | .leaf idx _ _ _ _, P => idx.card * P
  | .branch idx _ _ _ l r, P => idx.card * P + s2mWork l P + s2mWork r P

@[simp]
theorem s2mWork_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) (P : ℕ) :
    s2mWork (SpatialTree.leaf idx lo hi f nr) P = idx.card * P := by rfl

@[simp]
theorem s2mWork_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) (P : ℕ) :
    s2mWork (SpatialTree.branch idx lo hi f l r) P =
      idx.card * P + s2mWork l P + s2mWork r P := by rfl

/-- Multipole-to-target (`m2t`) arithmetic work `\sum_{b ∈ nodes} |F_b| · P` (Section 4.2). -/
def m2tWork {d N : ℕ} : SpatialTree d N → ℕ → ℕ
  | .leaf _ _ _ f _, P => f.card * P
  | .branch _ _ _ f l r, P => f.card * P + m2tWork l P + m2tWork r P

@[simp]
theorem m2tWork_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) (P : ℕ) :
    m2tWork (SpatialTree.leaf idx lo hi f nr) P = f.card * P := by rfl

@[simp]
theorem m2tWork_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) (P : ℕ) :
    m2tWork (SpatialTree.branch idx lo hi f l r) P =
      f.card * P + m2tWork l P + m2tWork r P := by rfl

/-- Total FKT Algorithm 1 operation count (Section 4.2, Eq. (10) `\label{eq:firstcomplexity}`). -/
def fktOpCount {d N : ℕ} (t : SpatialTree d N) (P : ℕ) : ℕ :=
  denseWork t + s2mWork t P + m2tWork t P

/-- Unfolding equation for `fktOpCount`. -/
theorem fktOpCount_def {d N : ℕ} (t : SpatialTree d N) (P : ℕ) :
    fktOpCount t P = denseWork t + s2mWork t P + m2tWork t P := by rfl

/-- Number of tree nodes `b` whose far-field `F_b` contains point `i`. -/
def farNodeCount {d N : ℕ} : SpatialTree d N → Fin N → ℕ
  | .leaf _ _ _ f _, i => if i ∈ f then 1 else 0
  | .branch _ _ _ f l r, i => (if i ∈ f then 1 else 0) + farNodeCount l i + farNodeCount r i

@[simp]
theorem farNodeCount_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) (i : Fin N) :
    farNodeCount (SpatialTree.leaf idx lo hi f nr) i = if i ∈ f then 1 else 0 := by rfl

@[simp]
theorem farNodeCount_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) (i : Fin N) :
    farNodeCount (SpatialTree.branch idx lo hi f l r) i =
      (if i ∈ f then 1 else 0) + farNodeCount l i + farNodeCount r i := by rfl

private lemma denseWork_le_aux {d N : ℕ} (t : SpatialTree d N) (ancFar : Finset (Fin N))
    (h : SpatialTree.ValidPartitionAux t ancFar) {N_d : ℕ}
    (hnear : ∀ l ∈ t.leaves, l.near.card ≤ N_d) :
    denseWork t ≤ t.indices.card * N_d := by
  induction t generalizing ancFar with
  | leaf idx lo hi f nr =>
    have hmem : (⟨idx, nr⟩ : TreeLeaf N) ∈ (SpatialTree.leaf idx lo hi f nr).leaves := by simp
    simpa [mul_comm] using Nat.mul_le_mul_right idx.card (hnear ⟨idx, nr⟩ hmem)
  | branch idx lo hi f l r ihl ihr =>
    rcases (SpatialTree.validPartitionAux_branch_iff idx lo hi f l r ancFar).mp h with
      ⟨_, hlr_disj, hlr_union, hl, hr⟩
    have h1 := ihl (f ∪ ancFar) hl (fun x hx ↦ hnear x (by simp [hx]))
    have h2 := ihr (f ∪ ancFar) hr (fun x hx ↦ hnear x (by simp [hx]))
    have hcard : idx.card = l.indices.card + r.indices.card := by
      rw [← hlr_union, Finset.card_union_of_disjoint hlr_disj]
    simp only [denseWork_branch, SpatialTree.indices_branch, hcard, Nat.add_mul]
    exact Nat.add_le_add h1 h2

/-- Dense near-field work bound `denseWork t ≤ N * N_d`. -/
theorem denseWork_le {d N : ℕ} {t : SpatialTree d N} (ht : t.ValidPartition) {N_d : ℕ}
    (hnear : ∀ l ∈ t.leaves, l.near.card ≤ N_d) :
    denseWork t ≤ N * N_d := by
  have h := denseWork_le_aux t ∅ ht.aux hnear
  rw [ht.indices_eq, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma s2mWork_le_aux {d N : ℕ} (t : SpatialTree d N) (ancFar : Finset (Fin N))
    (h : SpatialTree.ValidPartitionAux t ancFar) (P : ℕ) :
    s2mWork t P ≤ t.indices.card * t.height * P := by
  induction t generalizing ancFar with
  | leaf idx lo hi f nr =>
    simp
  | branch idx lo hi f l r ihl ihr =>
    rcases (SpatialTree.validPartitionAux_branch_iff idx lo hi f l r ancFar).mp h with
      ⟨_, hlr_disj, hlr_union, hl, hr⟩
    have h1 := ihl (f ∪ ancFar) hl
    have h2 := ihr (f ∪ ancFar) hr
    have hcard : idx.card = l.indices.card + r.indices.card := by
      rw [← hlr_union, Finset.card_union_of_disjoint hlr_disj]
    have hl_le : l.indices.card * l.height * P ≤ l.indices.card * max l.height r.height * P :=
      Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ (le_max_left _ _))
    have hr_le : r.indices.card * r.height * P ≤ r.indices.card * max l.height r.height * P :=
      Nat.mul_le_mul_right P (Nat.mul_le_mul_left _ (le_max_right _ _))
    simp only [s2mWork_branch, SpatialTree.indices_branch, SpatialTree.height_branch]
    calc
      idx.card * P + s2mWork l P + s2mWork r P
        ≤ idx.card * P + l.indices.card * max l.height r.height * P +
            r.indices.card * max l.height r.height * P := by
          omega
      _ = idx.card * (1 + max l.height r.height) * P := by
          rw [hcard]; ring

/-- Source-to-multipole work bound `s2mWork t P ≤ N * t.height * P`. -/
theorem s2mWork_le {d N : ℕ} {t : SpatialTree d N} (ht : t.ValidPartition) (P : ℕ) :
    s2mWork t P ≤ N * t.height * P := by
  have h := s2mWork_le_aux t ∅ ht.aux P
  rw [ht.indices_eq, Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma sum_farNodeCount_eq_m2tWork {d N : ℕ} (t : SpatialTree d N) (P : ℕ) :
    m2tWork t P = (∑ i : Fin N, farNodeCount t i) * P := by
  induction t with
  | leaf idx lo hi f nr =>
    simp only [m2tWork_leaf, farNodeCount_leaf, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Nat.cast_id]
  | branch idx lo hi f l r ihl ihr =>
    simp only [m2tWork_branch, farNodeCount_branch, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, ihl, ihr]
    ring

/-- Multipole-to-target work bound `m2tWork t P ≤ N * F_d * P` when every point belongs to at
most `F_d` node far-fields. -/
theorem m2tWork_le {d N : ℕ} (t : SpatialTree d N) {F_d : ℕ}
    (hfar : ∀ i : Fin N, farNodeCount t i ≤ F_d) (P : ℕ) :
    m2tWork t P ≤ N * F_d * P := by
  rw [sum_farNodeCount_eq_m2tWork]
  refine Nat.mul_le_mul_right P ?_
  calc
    ∑ i : Fin N, farNodeCount t i ≤ ∑ _i : Fin N, F_d := Finset.sum_le_sum fun i _ ↦ hfar i
    _ = N * F_d := by simp

/-- **Exact Operation Count Bound (Section 4.2, Eq. (10) `\label{eq:firstcomplexity}`)**:
for a valid spatial tree partition with height `≤ D`, leaf near-field sizes `≤ N_d`, and per-point
far-field multiplicities `≤ F_d`, `fktOpCount t P ≤ N * (N_d + D * P + F_d * P)`. -/
theorem fktOpCount_le {d N : ℕ} {t : SpatialTree d N} (ht : t.ValidPartition)
    {D N_d F_d : ℕ} (hD : t.height ≤ D) (hnear : ∀ l ∈ t.leaves, l.near.card ≤ N_d)
    (hfar : ∀ i : Fin N, farNodeCount t i ≤ F_d) (P : ℕ) :
    fktOpCount t P ≤ N * (N_d + D * P + F_d * P) := by
  rw [fktOpCount_def]
  have h1 := denseWork_le ht hnear
  have h2 : s2mWork t P ≤ N * D * P :=
    le_trans (s2mWork_le ht P) (Nat.mul_le_mul_right P (Nat.mul_le_mul_left N hD))
  have h3 := m2tWork_le t hfar P
  calc
    denseWork t + s2mWork t P + m2tWork t P ≤ N * N_d + N * D * P + N * F_d * P := by omega
    _ = N * (N_d + D * P + F_d * P) := by ring

/-- Factorial-power upper bound `(d + p).choose p * p! ≤ (d + p) ^ p`. -/
theorem choose_add_mul_factorial_le_pow (d p : ℕ) :
    (d + p).choose p * p.factorial ≤ (d + p) ^ p := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow (d + p) p

/-- Factorial-power lower bound `d ^ p ≤ (d + p).choose p * p!`. -/
theorem pow_le_choose_add_mul_factorial (d p : ℕ) :
    d ^ p ≤ (d + p).choose p * p.factorial := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hstep : (d + (p + 1)).choose (p + 1) * (p + 1).factorial =
        (d + (p + 1)) * ((d + p).choose p * p.factorial) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (d + p + 1) (p + 1)
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (d + p) p
      have h3 : (d + p + 1).descFactorial (p + 1) = (d + p + 1) * (d + p).descFactorial p :=
        Nat.succ_descFactorial_succ (d + p) p
      rw [show d + (p + 1) = d + p + 1 by omega]
      calc
        (d + p + 1).choose (p + 1) * (p + 1).factorial
          = (p + 1).factorial * (d + p + 1).choose (p + 1) := mul_comm _ _
        _ = (d + p + 1).descFactorial (p + 1) := h1.symm
        _ = (d + p + 1) * (d + p).descFactorial p := h3
        _ = (d + p + 1) * (p.factorial * (d + p).choose p) := by rw [h2]
        _ = (d + p + 1) * ((d + p).choose p * p.factorial) := by ring
    rw [hstep, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- Explicit polynomial upper bound `fktTermCount d p ≤ ((p + 1)^p / p!) * d^p` for `d ≥ 3`. -/
theorem fktTermCount_le_const_mul_pow {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    (fktTermCount d p : ℝ) ≤ ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d : ℝ) ^ p := by
  rw [fktTermCount_eq_choose hd p]
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hle_nat : (d + p).choose p * p.factorial ≤ ((p + 1) * d) ^ p := by
    refine le_trans (choose_add_mul_factorial_le_pow d p) (Nat.pow_le_pow_left ?_ p)
    have h1 : p ≤ p * d := Nat.le_mul_of_pos_right p (by omega)
    nlinarith
  have hle_real : ((d + p).choose p : ℝ) * (p.factorial : ℝ) ≤ ((p + 1 : ℝ) * (d : ℝ)) ^ p := by
    exact_mod_cast hle_nat
  rw [mul_pow] at hle_real
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
  exact hle_real

/-- Asymptotic growth `\mathcal{P} = \mathcal{O}(d^p)` as `d → ∞` at fixed truncation order `p`
(Section 4.2, line 421). -/
theorem fktTermCount_isBigO_pow (p : ℕ) :
    (fun d : ℕ ↦ (fktTermCount d p : ℝ)) =O[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ p) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(p + 1 : ℝ) ^ p / (p.factorial : ℝ), Filter.eventually_atTop.mpr ⟨3, fun d hd ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact fktTermCount_le_const_mul_pow hd p

/-- **Second Complexity Bound (Section 4.2, Eq. (11) `\label{eq:secondcomplexity}`)**:
substituting `N_d ≤ m * c_n^{d_i}`, `D ≤ C_D * log(N / m)`, `F_d ≤ c_f^{d_i} * log(N / m)`, and
`P = fktTermCount d_a p` into Eq. (10) yields the geometric complexity bound in terms of intrinsic
dimension `d_i` and ambient dimension `d_a`. -/
theorem fktOpCount_real_le_secondcomplexity {d_a N : ℕ} (hd : 3 ≤ d_a) {t : SpatialTree d_a N}
    (ht : t.ValidPartition) {D N_d F_d d_i p : ℕ} {m c_n c_f C_D : ℝ}
    (hm : 0 < m) (hCD : 0 ≤ C_D) (hcf : 0 ≤ c_f) (hlog : 0 ≤ Real.log ((N : ℝ) / m))
    (hD : t.height ≤ D) (hnear : ∀ l ∈ t.leaves, l.near.card ≤ N_d)
    (hfar : ∀ i : Fin N, farNodeCount t i ≤ F_d)
    (hD_log : (D : ℝ) ≤ C_D * Real.log ((N : ℝ) / m))
    (hNd : (N_d : ℝ) ≤ m * c_n ^ d_i)
    (hFd : (F_d : ℝ) ≤ c_f ^ d_i * Real.log ((N : ℝ) / m)) :
    (fktOpCount t (fktTermCount d_a p) : ℝ) ≤
      (N : ℝ) * (m * c_n ^ d_i +
        (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / m) *
          (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p)) := by
  have h1 : (fktOpCount t (fktTermCount d_a p) : ℝ) ≤
      ((N : ℝ) / m) * m * (N_d : ℝ) +
        (N : ℝ) * (((D : ℝ) + (F_d : ℝ)) * (fktTermCount d_a p : ℝ)) := by
    have hnat := fktOpCount_le ht hD hnear hfar (fktTermCount d_a p)
    have hreal : (fktOpCount t (fktTermCount d_a p) : ℝ) ≤
        (N : ℝ) * ((N_d : ℝ) + (D : ℝ) * (fktTermCount d_a p : ℝ) +
          (F_d : ℝ) * (fktTermCount d_a p : ℝ)) := by
      exact_mod_cast hnat
    rw [div_mul_cancel₀ (N : ℝ) hm.ne']
    linarith
  have hP := fktTermCount_le_const_mul_pow hd p
  have hDF : (D : ℝ) + (F_d : ℝ) ≤ (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / m) := by linarith
  have hDF_nonneg : 0 ≤ (D : ℝ) + (F_d : ℝ) := by positivity
  have hC_nonneg : 0 ≤ (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / m) := by positivity
  have hP_nonneg : 0 ≤ ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p := by positivity
  have hmul : ((D : ℝ) + (F_d : ℝ)) * (fktTermCount d_a p : ℝ) ≤
      (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / m) *
        (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p) :=
    mul_le_mul hDF hP (Nat.cast_nonneg _) hC_nonneg
  have hN_nonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    (fktOpCount t (fktTermCount d_a p) : ℝ)
      ≤ ((N : ℝ) / m) * m * (N_d : ℝ) +
          (N : ℝ) * (((D : ℝ) + (F_d : ℝ)) * (fktTermCount d_a p : ℝ)) := h1
    _ = (N : ℝ) * ((N_d : ℝ) + ((D : ℝ) + (F_d : ℝ)) * (fktTermCount d_a p : ℝ)) := by
          rw [div_mul_cancel₀ (N : ℝ) hm.ne']
          ring
    _ ≤ (N : ℝ) * (m * c_n ^ d_i +
          (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / m) *
            (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p)) :=
          mul_le_mul_of_nonneg_left (add_le_add hNd hmul) hN_nonneg

/-- Collapsed Eq. (11) complexity bound when `m = d_a^p`, `0 ≤ c_n ≤ c_f`, `1 ≤ c_f`, and
`1 ≤ log(N / d_a^p)`: total FKT work is bounded by an explicit constant times
`N * log(N / d_a^p) * c_f^{d_i} * d_a^p`. -/
theorem fktOpCount_real_le_collapsed {d_a N : ℕ} (hd : 3 ≤ d_a) {t : SpatialTree d_a N}
    (ht : t.ValidPartition) {D N_d F_d d_i p : ℕ} {c_n c_f C_D : ℝ}
    (hCD : 0 ≤ C_D) (hcn : 0 ≤ c_n) (hcn_le : c_n ≤ c_f) (hcf1 : 1 ≤ c_f)
    (hlog1 : 1 ≤ Real.log ((N : ℝ) / (d_a : ℝ) ^ p))
    (hD : t.height ≤ D) (hnear : ∀ l ∈ t.leaves, l.near.card ≤ N_d)
    (hfar : ∀ i : Fin N, farNodeCount t i ≤ F_d)
    (hD_log : (D : ℝ) ≤ C_D * Real.log ((N : ℝ) / (d_a : ℝ) ^ p))
    (hNd : (N_d : ℝ) ≤ (d_a : ℝ) ^ p * c_n ^ d_i)
    (hFd : (F_d : ℝ) ≤ c_f ^ d_i * Real.log ((N : ℝ) / (d_a : ℝ) ^ p)) :
    (fktOpCount t (fktTermCount d_a p) : ℝ) ≤
      (1 + (C_D + 1) * ((p + 1 : ℝ) ^ p / (p.factorial : ℝ))) *
        ((N : ℝ) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p) := by
  have hm_pos : (0 : ℝ) < (d_a : ℝ) ^ p := pow_pos (by positivity) p
  have hcf0 : 0 ≤ c_f := le_trans zero_le_one hcf1
  have hbase := fktOpCount_real_le_secondcomplexity (p := p) hd ht hm_pos hCD hcf0
    (le_trans zero_le_one hlog1) hD hnear hfar hD_log hNd hFd
  have hcf_pow : (1 : ℝ) ≤ c_f ^ d_i := one_le_pow₀ hcf1
  have hcn_pow : c_n ^ d_i ≤ c_f ^ d_i := pow_le_pow_left₀ hcn hcn_le d_i
  have h1 : (d_a : ℝ) ^ p * c_n ^ d_i ≤
      Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p := by
    calc
      (d_a : ℝ) ^ p * c_n ^ d_i ≤ (d_a : ℝ) ^ p * c_f ^ d_i :=
        mul_le_mul_of_nonneg_left hcn_pow hm_pos.le
      _ = 1 * c_f ^ d_i * (d_a : ℝ) ^ p := by ring
      _ ≤ Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p := by
        gcongr
  have h2 : C_D + c_f ^ d_i ≤ (C_D + 1) * c_f ^ d_i := by nlinarith
  have hfac_nonneg : 0 ≤ ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) / (d_a : ℝ) ^ p) := le_trans zero_le_one hlog1
  have h3 : (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) *
        (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p) ≤
      (C_D + 1) * ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) *
        (Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p) := by
    calc
      (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) *
          (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p)
        ≤ ((C_D + 1) * c_f ^ d_i) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) *
            (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p) := by
          gcongr
      _ = (C_D + 1) * ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) *
            (Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p) := by
          ring
  refine le_trans hbase ?_
  calc
    (N : ℝ) * ((d_a : ℝ) ^ p * c_n ^ d_i +
        (C_D + c_f ^ d_i) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) *
          (((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) * (d_a : ℝ) ^ p))
      ≤ (N : ℝ) * (Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p +
          (C_D + 1) * ((p + 1 : ℝ) ^ p / (p.factorial : ℝ)) *
            (Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h3) (Nat.cast_nonneg N)
    _ = (1 + (C_D + 1) * ((p + 1 : ℝ) ^ p / (p.factorial : ℝ))) *
          ((N : ℝ) * Real.log ((N : ℝ) / (d_a : ℝ) ^ p) * c_f ^ d_i * (d_a : ℝ) ^ p) := by
        ring

/-- Compressed multipole term count `\sum_{k=0}^p |\mathcal{H}_k| \mathcal{R}_k` when radial
compression achieves rank `R k` at angular order `k` (Section 4.2 & Section A.4). -/
def compressedTermCount (d p : ℕ) (R : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (p + 1), harmonicDim d k * R k

/-- Unfolding equation for `compressedTermCount`. -/
theorem compressedTermCount_def (d p : ℕ) (R : ℕ → ℕ) :
    compressedTermCount d p R = ∑ k ∈ Finset.range (p + 1), harmonicDim d k * R k := by rfl

private lemma sum_choose_add_eq {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k + d - 1).choose k = (d + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + d - 1 = d + m by omega,
      show d + (m + 1) = (d + m) + 1 by omega, Nat.choose_succ_succ, add_comm]

/-- Exact closed form for the sum of hyperspherical harmonic dimensions up to degree `p`:
`\sum_{k=0}^p |\mathcal{H}_k| = \binom{d+p-1}{d-1} + \binom{d+p-2}{d-1}` for `p ≥ 2`, `d ≥ 2`. -/
theorem sum_harmonicDim_eq {d : ℕ} (hd : 2 ≤ d) (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), harmonicDim d k =
      if p < 2 then (d + p).choose p
      else (d + p - 1).choose (d - 1) + (d + p - 2).choose (d - 1) := by
  rcases p with _ | _ | q
  · simp
  · simp [Finset.sum_range_succ, harmonicDim_one (by omega : 1 ≤ d),
      Nat.choose_one_right, add_comm]
  · simp only [show ¬ (q + 2 < 2) by omega, ↓reduceIte]
    have hsplit : ∀ k ∈ Finset.range (q + 3),
        (harmonicDim d k : ℤ) = ((k + d - 1).choose k : ℤ) -
          if k < 2 then 0 else ((k + d - 3).choose (k - 2) : ℤ) := by
      intro k _
      rw [harmonicDim_def]
      split_ifs with hk
      · simp
      · have hle1 : (k + d - 3).choose (k - 2) ≤ (k + d - 2).choose (k - 1) := by
          rw [show k + d - 2 = (k + d - 3) + 1 by omega, show k - 1 = (k - 2) + 1 by omega,
            Nat.choose_succ_succ]
          exact Nat.le_add_right _ _
        have hle2 : (k + d - 2).choose (k - 1) ≤ (k + d - 1).choose k := by
          rw [show k + d - 1 = (k + d - 2) + 1 by omega, show k = (k - 1) + 1 by omega,
            Nat.choose_succ_succ]
          exact Nat.le_add_right _ _
        exact Nat.cast_sub (le_trans hle1 hle2)
    have hint : ((∑ k ∈ Finset.range (q + 3), harmonicDim d k : ℕ) : ℤ) =
        ((d + (q + 2)).choose (q + 2) : ℤ) - ((d + q).choose q : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
      have h1 : (∑ k ∈ Finset.range (q + 3), ((k + d - 1).choose k : ℤ)) =
          ((d + (q + 2)).choose (q + 2) : ℤ) := by
        exact_mod_cast sum_choose_add_eq (by omega) (q + 2)
      have h2 : (∑ k ∈ Finset.range (q + 3),
            if k < 2 then (0 : ℤ) else ((k + d - 3).choose (k - 2) : ℤ)) =
          ((d + q).choose q : ℤ) := by
        rw [Finset.sum_range_succ' _ (q + 2), Finset.sum_range_succ' _ (q + 1)]
        simp only [Nat.lt_succ_self, ↓reduceIte, add_zero, Nat.ofNat_pos]
        have hcong : ∑ k ∈ Finset.range (q + 1),
            (if k + 2 < 2 then (0 : ℤ) else ((k + 2 + d - 3).choose (k + 2 - 2) : ℤ)) =
            ∑ k ∈ Finset.range (q + 1), ((k + d - 1).choose k : ℤ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [show ¬ (k + 2 < 2) by omega, show k + 2 + d - 3 = k + d - 1 by omega]
        rw [hcong]
        exact_mod_cast sum_choose_add_eq (by omega) q
      rw [h1, h2]
    have hsym1 : (d + (q + 2)).choose (q + 2) = (d + q + 2).choose d := by
      rw [show d + (q + 2) = d + q + 2 by omega, ← Nat.choose_symm (by omega : d ≤ d + q + 2),
        show d + q + 2 - d = q + 2 by omega]
    have hsym2 : (d + q).choose q = (d + q).choose d := by
      rw [← Nat.choose_symm (by omega : d ≤ d + q), show d + q - d = q by omega]
    have hpas1 : (d + q + 2).choose d = (d + q + 1).choose (d - 1) + (d + q + 1).choose d := by
      have h := Nat.choose_succ_succ (d + q + 1) (d - 1)
      simp only [Nat.succ_eq_add_one] at h
      rwa [show d + q + 1 + 1 = d + q + 2 by omega, show d - 1 + 1 = d by omega] at h
    have hpas2 : (d + q + 1).choose d = (d + q).choose (d - 1) + (d + q).choose d := by
      have h := Nat.choose_succ_succ (d + q) (d - 1)
      simp only [Nat.succ_eq_add_one] at h
      rwa [show d - 1 + 1 = d by omega] at h
    have hfin : ((∑ k ∈ Finset.range (q + 3), harmonicDim d k : ℕ) : ℤ) =
        (((d + (q + 2) - 1).choose (d - 1) + (d + (q + 2) - 2).choose (d - 1) : ℕ) : ℤ) := by
      rw [hint, hsym1, hsym2, hpas1, hpas2, show d + (q + 2) - 1 = d + q + 1 by omega,
        show d + (q + 2) - 2 = d + q by omega]
      push_cast
      ring
    exact Int.ofNat.inj hfin

/-- **Radial compression complexity reduction at fixed dimension `d ≥ 2`**:
when the radial expansion rank satisfies `R k ≤ R_max` for all `k ≤ p`, the compressed term count
grows at most as `O(p^{d - 1})` (reducing `fktTermCount d p = Θ(p^d)` by a factor of `p`). -/
theorem compressedTermCount_le_fixed_dim {d p R_max : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) {R : ℕ → ℕ}
    (hR : ∀ k ≤ p, R k ≤ R_max) :
    (compressedTermCount d p R : ℝ) ≤
      (2 * (R_max : ℝ) / ((d - 1).factorial : ℝ)) * (d + p - 1 : ℝ) ^ (d - 1) := by
  have h1 : compressedTermCount d p R ≤ R_max * ∑ k ∈ Finset.range (p + 1), harmonicDim d k := by
    rw [compressedTermCount_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [mul_comm R_max]
    exact Nat.mul_le_mul_left _ (hR k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have h2 : ∑ k ∈ Finset.range (p + 1), harmonicDim d k ≤ 2 * (d + p - 1).choose (d - 1) := by
    rw [sum_harmonicDim_eq hd p, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hmono : (d + p - 2).choose (d - 1) ≤ (d + p - 1).choose (d - 1) :=
      Nat.choose_le_choose (d - 1) (by omega)
    omega
  have h3 : (d + p - 1).choose (d - 1) * (d - 1).factorial ≤ (d + p - 1) ^ (d - 1) := by
    have h := choose_add_mul_factorial_le_pow p (d - 1)
    rwa [show p + (d - 1) = d + p - 1 by omega] at h
  have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcomb : compressedTermCount d p R * (d - 1).factorial ≤
      2 * R_max * (d + p - 1) ^ (d - 1) := by
    calc
      compressedTermCount d p R * (d - 1).factorial
        ≤ (R_max * (2 * (d + p - 1).choose (d - 1))) * (d - 1).factorial :=
            Nat.mul_le_mul_right _ (le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = 2 * R_max * ((d + p - 1).choose (d - 1) * (d - 1).factorial) := by ring
      _ ≤ 2 * R_max * (d + p - 1) ^ (d - 1) := Nat.mul_le_mul_left _ h3
  have hreal : (compressedTermCount d p R : ℝ) * ((d - 1).factorial : ℝ) ≤
      2 * (R_max : ℝ) * (d + p - 1 : ℝ) ^ (d - 1) := by
    have hcast : ((d + p - 1 : ℕ) : ℝ) = (d + p - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← hcast]
    exact_mod_cast hcomb
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
  exact hreal

/-- **Sharpness / counterexample to the literal `d_a^p → d_a^{p-1}` claim (Section 4.2, line 463)**:
for every fixed truncation order `p ≥ 1`, even with minimal radial rank `R_k = 1`, the compressed
term count `\sum_{k=0}^p |\mathcal{H}_k|` cannot be bounded by `C · d^{p-1}` as `d → ∞` (it still
grows as `\Theta(d^p)`). -/
theorem sum_harmonicDim_not_le_const_mul_pow_pred {p : ℕ} (hp : 1 ≤ p) (C : ℝ) :
    ∃ d : ℕ, 3 ≤ d ∧ C * (d : ℝ) ^ (p - 1) < (∑ k ∈ Finset.range (p + 1), harmonicDim d k : ℝ) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨max 3 (Nat.ceil C + 1), le_max_left _ _, ?_⟩
    set d := max 3 (Nat.ceil C + 1)
    have hsum : ∑ k ∈ Finset.range (1 + 1), harmonicDim d k = d + 1 := by
      rw [sum_harmonicDim_eq (d := d) (by omega) 1]
      simp [Nat.choose_one_right, add_comm]
    have hsum_real : (∑ k ∈ Finset.range (1 + 1), harmonicDim d k : ℝ) = (d : ℝ) + 1 := by
      exact_mod_cast hsum
    have hC : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hd : (Nat.ceil C + 1 : ℕ) ≤ d := le_max_right _ _
    have hd_real : (Nat.ceil C : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [hsum_real]
    linarith
  · set M : ℝ := 2 ^ (p - 1) * max C 0 * (p.factorial : ℝ)
    refine ⟨max 3 (Nat.ceil M + 2), le_max_left _ _, ?_⟩
    set d := max 3 (Nat.ceil M + 2)
    have hd3_nat : 3 ≤ d := le_max_left _ _
    have hlb : (d - 1) ^ p ≤ (d + p - 1).choose (d - 1) * p.factorial := by
      have hsym : (d + p - 1).choose (d - 1) = (d + p - 1).choose p := by
        rw [← Nat.choose_symm (by omega : d - 1 ≤ d + p - 1),
          show d + p - 1 - (d - 1) = p by omega]
      rw [hsym]
      have h := pow_le_choose_add_mul_factorial (d - 1) p
      rwa [show d - 1 + p = d + p - 1 by omega] at h
    have hsum_ge : (d + p - 1).choose (d - 1) ≤ ∑ k ∈ Finset.range (p + 1), harmonicDim d k := by
      rw [sum_harmonicDim_eq (d := d) (by omega) p,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact Nat.le_add_right _ _
    have hpow_ge : ((d : ℝ) - 1) ^ p ≤
        (∑ k ∈ Finset.range (p + 1), harmonicDim d k : ℝ) * (p.factorial : ℝ) := by
      have h1 : (d - 1) ^ p ≤ (∑ k ∈ Finset.range (p + 1), harmonicDim d k) * p.factorial :=
        le_trans hlb (Nat.mul_le_mul_right _ hsum_ge)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← hcast]
      exact_mod_cast h1
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3_nat
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hM_ceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hd_ceil : (Nat.ceil M + 2 : ℕ) ≤ d := le_max_right _ _
    have hd_ceil_real : (Nat.ceil M : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd_ceil
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
    have hM_lt : 2 ^ (p - 1) * C * (p.factorial : ℝ) < (d : ℝ) - 1 := by
      have hle : 2 ^ (p - 1) * C * (p.factorial : ℝ) ≤ M := by
        dsimp only [M]
        gcongr
        exact le_max_left C 0
      linarith
    have hdiv_lt : C * (p.factorial : ℝ) < ((d : ℝ) - 1) / (2 : ℝ) ^ (p - 1) := by
      rw [lt_div_iff₀ h2pow_pos]
      linarith
    have hdp_pos : (0 : ℝ) < (d : ℝ) ^ (p - 1) := pow_pos hd_pos (p - 1)
    have hhalf_le : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
    have hpow_half : ((d : ℝ) / 2) ^ (p - 1) ≤ ((d : ℝ) - 1) ^ (p - 1) :=
      pow_le_pow_left₀ (by linarith) hhalf_le (p - 1)
    have hsplit_pow : ((d : ℝ) - 1) ^ p = ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hchain : (C * (d : ℝ) ^ (p - 1)) * (p.factorial : ℝ) < ((d : ℝ) - 1) ^ p := by
      calc
        (C * (d : ℝ) ^ (p - 1)) * (p.factorial : ℝ)
          = (C * (p.factorial : ℝ)) * (d : ℝ) ^ (p - 1) := by ring
        _ < (((d : ℝ) - 1) / (2 : ℝ) ^ (p - 1)) * (d : ℝ) ^ (p - 1) :=
            mul_lt_mul_of_pos_right hdiv_lt hdp_pos
        _ = ((d : ℝ) - 1) * ((d : ℝ) / 2) ^ (p - 1) := by rw [div_pow]; ring
        _ ≤ ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left hpow_half (by linarith)
        _ = ((d : ℝ) - 1) ^ p := hsplit_pow.symm
    have hlt_mul : (C * (d : ℝ) ^ (p - 1)) * (p.factorial : ℝ) <
        (∑ k ∈ Finset.range (p + 1), harmonicDim d k : ℝ) * (p.factorial : ℝ) :=
      lt_of_lt_of_le hchain hpow_ge
    exact lt_of_mul_lt_mul_right hlt_mul hfac_pos.le

end ComplexityAnalysis

end Papers.arxiv_2106_04487
