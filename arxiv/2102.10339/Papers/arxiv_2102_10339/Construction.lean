module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "The Hilbert cube
   contains a minimal subshift of full mean dimension", arXiv:2102.10339,
   https://arxiv.org/abs/2102.10339. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10339.Defs

import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Inductive Block Construction and Splicing Maps on the Hilbert Cube

This module formalizes the inductive interval-block construction of $(b_k, B_k, X_k)_{k \in
\mathbb{N}}$ and its limit intersection $X = \bigcap_k X_k \subseteq [0, 1]^\mathbb{Z}$ (Section
3.1), the induced compatible metric `subshiftDist` on $X$, and the zero-aligned configuration locus
together with the distance-increasing splicing maps $F_k : B_k \to X$ (Section 3.3) from Lei Jin
and Yixiao Qiao, *The Hilbert cube contains a minimal subshift of full mean dimension*.

To support both the main result ($D = 1$) and the $D$-dimensional alphabet remark on
$([0, 1]^D)^\mathbb{Z}$ simultaneously without duplicating the inductive construction, the block
lengths satisfy $b_k \equiv 1 \pmod{D}$ for an arbitrary positive integer modulus $D > 0$.

## Main declarations

- `Papers.«arxiv-2102.10339».subdivEquiv`, `Papers.«arxiv-2102.10339».BlockStage`,
  `Papers.«arxiv-2102.10339».chooseRepeatCount`, `Papers.«arxiv-2102.10339».blockStage`,
  `Papers.«arxiv-2102.10339».blockLen`, `Papers.«arxiv-2102.10339».repeatCount`,
  `Papers.«arxiv-2102.10339».stepInterval`: inductive block stages $(b_k, r_k, I_j^{(k)})$.
- `Papers.«arxiv-2102.10339».blockSet`, `Papers.«arxiv-2102.10339».stepShiftSet`,
  `Papers.«arxiv-2102.10339».limitShiftSet`, `Papers.«arxiv-2102.10339».zeroAlignedSet`,
  `Papers.«arxiv-2102.10339».subshiftHomeomorph`, `Papers.«arxiv-2102.10339».limitSubshift`:
  block sets $B_k$, step shifts $X_k$, limit subshift $X$, zero-aligned locus, and restricted shift
  homeomorphism $\sigma|_X$.
- `Papers.«arxiv-2102.10339».subshiftDist`,
  `Papers.«arxiv-2102.10339».isCompatibleMetric_subshiftDist`,
  `Papers.«arxiv-2102.10339».subshiftDist_iterate_subshiftHomeomorph`: induced compatible metric
  on `↥(limitShiftSet sched hD)` and iterate compatibility with `hilbertCubeDist`.
- `Papers.«arxiv-2102.10339».wideInterval_proportion_ge`,
  `Papers.«arxiv-2102.10339».blockSetIsometryEquiv`, `Papers.«arxiv-2102.10339».spliceMap`,
  `Papers.«arxiv-2102.10339».continuous_spliceMap`,
  `Papers.«arxiv-2102.10339».abs_sub_le_hilbertCubeDist_spliceMap`,
  `Papers.«arxiv-2102.10339».dist_le_sup_hilbertCubeDist_spliceMap`,
  `Papers.«arxiv-2102.10339».dist_le_sup_range_subshiftDist_iterate_spliceMap`: wide-interval
  density lower bound, $\ell^\infty$-isometry of $B_k$ with $\prod_j [a_j, b_j]$, and splicing map
  $F_k : B_k \to X$ with continuity and distance-increasing bounds.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.1 (`Construction of (X, σ)`, lines 130–150): `blockLen`, `repeatCount`, `stepInterval`,
  `blockSet`, `stepShiftSet`, `mem_stepShiftSet_iff_one_indexed`,
  `mem_stepShiftSet_iff_zero_indexed`, `limitShiftSet`, `subshiftHomeomorph`, `subshiftDist`,
  `isCompatibleMetric_subshiftDist`, `wideInterval_proportion_ge`.
- Section 3.3 (`Mean dimension of (X, σ)`, line 188): `zeroAlignedSet`,
  `exists_mem_iInter_zeroAlignedSet`, `spliceMap`, `continuous_spliceMap`,
  `abs_sub_le_hilbertCubeDist_spliceMap`, `dist_le_sup_hilbertCubeDist_spliceMap`,
  `dist_le_sup_range_subshiftDist_iterate_spliceMap`, `blockSetIsometryEquiv`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10339

open Filter Set Topology

noncomputable section

/-! ### Steps $0, 1, k, +\infty$: Inductive block construction -/

section InductiveConstruction

/-- Canonical enumeration of $2^{k b}$ subdivision choices `(Fin b → Fin (2 ^ k))`. -/
def subdivEquiv (b k : ℕ) : Fin ((2 ^ k) ^ b) ≃ (Fin b → Fin (2 ^ k)) :=
  ((Fintype.equivFin (Fin b → Fin (2 ^ k))).trans (finCongr (by simp))).symm

private lemma triangular_succ (t : ℕ) :
    (t + 1) * (t + 2) / 2 = t * (t + 1) / 2 + (t + 1) := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self t)
  have h1 : (t + 1) * (t + 2) = 2 * (m + (t + 1)) := by linarith
  rw [h1, hm, Nat.mul_div_cancel_left _ zero_lt_two, Nat.mul_div_cancel_left _ zero_lt_two]

private lemma mul_add_div_eq {b : ℕ} (hb : 0 < b) (q : ℕ) (r : Fin b) :
    (b * q + r.val) / b = q := by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]

private lemma mul_add_mod_eq {b : ℕ} (q : ℕ) (r : Fin b) : (b * q + r.val) % b = r.val := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

/-- Inductive stage presentation $(b_k, (I_j^{(k)})_{j < b_k})$ carrying the $D$-congruence,
minimum interval length, and wide-interval proportion invariants at step $k$. -/
structure BlockStage (sched : EtaSchedule) (D : ℕ) (k : ℕ) where
  /-- Length $b_k$ of the $k$-th block. -/
  b : ℕ
  /-- Positivity $0 < b_k$. -/
  hb_pos : 0 < b
  /-- Congruence $b_k \equiv 1 \pmod{D}$. -/
  hb_mod : b % D = 1 % D
  /-- Subintervals $I_j^{(k)} \subseteq [0, 1]$ for $j < b_k$. -/
  intervals : Fin b → ClosedSubinterval
  /-- Lower bound $1 / 2^{k(k+1)/2} \le |I_j^{(k)}|$ on all interval lengths at step $k$. -/
  min_len : ∀ j : Fin b, (1 : ℝ) / (2 : ℝ) ^ (k * (k + 1) / 2) ≤ (intervals j).len
  /-- Wide-interval density bound at step $k$ for all $s < k$. -/
  wide_prop : ∀ s : ℕ, s < k →
    sched.η₂ s k ≤
      ((Finset.univ.filter fun j : Fin b ↦
        (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (intervals j).len).card : ℝ) / (b : ℝ)

/-- Copy count $r_t$ selected at step $t \to t + 1$ so that $r_t + (2^{t+1})^{b_t} \equiv 1
\pmod{D}$ and the wide-interval density exceeds $\eta(s, t + 1)$ for all $s \le t$. -/
def chooseRepeatCount (sched : EtaSchedule) {D : ℕ} (t : ℕ) (st : BlockStage sched D t) : ℕ :=
  let nSub : ℕ := (2 ^ (t + 1)) ^ st.b
  let wideCard : ℕ → ℕ := fun s ↦
    (Finset.univ.filter fun j : Fin st.b ↦
      (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (st.intervals j).len).card
  let ratio : ℕ → ℝ := fun s ↦ sched.η₂ s (t + 1) / ((wideCard s : ℝ) / (st.b : ℝ))
  let maxRatio : ℝ := (Finset.Iic t).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩ ratio
  let R₀ : ℕ := ⌈maxRatio * (nSub : ℝ) / (1 - maxRatio)⌉₊ + 1
  R₀ + (D - (R₀ + nSub) % D) + 1

/-- Specification of `chooseRepeatCount` at step $t \to t + 1$. -/
lemma chooseRepeatCount_spec (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    (st : BlockStage sched D t) :
    let r := chooseRepeatCount sched t st
    let nSub := (2 ^ (t + 1)) ^ st.b
    0 < r ∧ (r + nSub) % D = 1 % D ∧
      ∀ s : ℕ, s ≤ t →
        sched.η₂ s (t + 1) ≤
          ((Finset.univ.filter fun j : Fin st.b ↦
              (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (st.intervals j).len).card : ℝ) *
            (r : ℝ) / ((st.b : ℝ) * ((r : ℝ) + (nSub : ℝ))) := by
  dsimp only
  set nSub : ℕ := (2 ^ (t + 1)) ^ st.b
  set wideCard : ℕ → ℕ := fun s ↦
    (Finset.univ.filter fun j : Fin st.b ↦
      (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (st.intervals j).len).card
  set alpha : ℕ → ℝ := fun s ↦ (wideCard s : ℝ) / (st.b : ℝ)
  set ratio : ℕ → ℝ := fun s ↦ sched.η₂ s (t + 1) / alpha s
  set maxRatio : ℝ := (Finset.Iic t).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩ ratio
  set R₀ : ℕ := ⌈maxRatio * (nSub : ℝ) / (1 - maxRatio)⌉₊ + 1
  set r : ℕ := R₀ + (D - (R₀ + nSub) % D) + 1
  have hrem_lt : (R₀ + nSub) % D < D := Nat.mod_lt _ hD
  have hmod : (r + nSub) % D = 1 % D := by
    have hdiv := Nat.div_add_mod (R₀ + nSub) D
    have hsub : (R₀ + nSub) % D + (D - (R₀ + nSub) % D) = D := Nat.add_sub_of_le hrem_lt.le
    have hsum : r + nSub = D * ((R₀ + nSub) / D + 1) + 1 := by
      rw [mul_add, mul_one]; dsimp [r]; linarith
    rw [hsum, Nat.mul_add_mod]
  have hb_pos_r : (0 : ℝ) < (st.b : ℝ) := Nat.cast_pos.mpr st.hb_pos
  have halpha_gt : ∀ s ≤ t, sched.η₂ s (t + 1) < alpha s := fun s hs ↦ by
    rcases lt_or_eq_of_le hs with hst | rfl
    · exact (sched.η₂_strictAnti hst).trans_le (st.wide_prop s hst)
    · have hall : wideCard s = st.b := by
        dsimp [wideCard]; rw [Finset.filter_true_of_mem fun j _ ↦ st.min_len j, Finset.card_fin]
      have ha1 : alpha s = 1 := by dsimp [alpha]; rw [hall, div_self hb_pos_r.ne']
      rw [ha1]; exact sched.η₂_lt_one (Nat.lt_succ_self s)
  have halpha_pos : ∀ s ≤ t, 0 < alpha s := fun s hs ↦
    (sched.η₂_pos (Nat.lt_succ_of_le hs)).trans (halpha_gt s hs)
  have hmax_lt_one : maxRatio < 1 := (Finset.sup'_lt_iff _).mpr fun s hs ↦
    (div_lt_one (halpha_pos s (Finset.mem_Iic.mp hs))).mpr (halpha_gt s (Finset.mem_Iic.mp hs))
  have hone_sub : 0 < 1 - maxRatio := sub_pos.mpr hmax_lt_one
  have hr_ge : maxRatio * (nSub : ℝ) / (1 - maxRatio) ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [r, R₀]; omega : ⌈_⌉₊ ≤ r))
  have hfrac_ge : maxRatio ≤ (r : ℝ) / ((r : ℝ) + (nSub : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hr_ge hone_sub.le
    rw [div_mul_cancel₀ _ hone_sub.ne'] at hmul; linarith
  refine ⟨Nat.succ_pos _, hmod, fun s hs ↦ ?_⟩
  have hrat_frac := (Finset.le_sup' ratio (Finset.mem_Iic.mpr hs)).trans hfrac_ge
  have hmul_a := mul_le_mul_of_nonneg_left hrat_frac (halpha_pos s hs).le
  rw [mul_div_cancel₀ _ (halpha_pos s hs).ne'] at hmul_a
  have hrhs_eq : alpha s * ((r : ℝ) / ((r : ℝ) + (nSub : ℝ))) =
      (wideCard s : ℝ) * (r : ℝ) / ((st.b : ℝ) * ((r : ℝ) + (nSub : ℝ))) := by
    dsimp [alpha]; rw [div_mul_div_comm]
  exact hrhs_eq ▸ hmul_a

/-- Inductive step transition $(b_t, B_t) \mapsto (b_{t+1}, B_{t+1})$. -/
def nextBlockStage (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    (st : BlockStage sched D t) : BlockStage sched D (t + 1) :=
  let nSub := (2 ^ (t + 1)) ^ st.b
  let r := chooseRepeatCount sched t st
  let hspec := chooseRepeatCount_spec sched hD t st
  let bNext := st.b * (r + nSub)
  let intervalsNext : Fin bNext → ClosedSubinterval := fun j ↦
    let q := j.val / st.b
    let rem : Fin st.b := ⟨j.val % st.b, Nat.mod_lt j.val st.hb_pos⟩
    if hq : q < r then st.intervals rem
    else (st.intervals rem).subdivide (t + 1)
      (subdivEquiv st.b (t + 1) ⟨q - r, by have := Nat.div_lt_of_lt_mul j.isLt; omega⟩ rem)
  { b := bNext
    hb_pos := Nat.mul_pos st.hb_pos (Nat.add_pos_left hspec.1 nSub)
    hb_mod := by dsimp [bNext]; rw [Nat.mul_mod, st.hb_mod, hspec.2.1, ← Nat.mul_mod, one_mul]
    intervals := intervalsNext
    min_len := by
      intro j; dsimp [intervalsNext]; split_ifs with hq
      · have hprev := st.min_len ⟨j.val % st.b, Nat.mod_lt j.val st.hb_pos⟩
        have hle_pow : (2 : ℝ) ^ (t * (t + 1) / 2) ≤ (2 : ℝ) ^ ((t + 1) * (t + 2) / 2) := by
          rw [triangular_succ]; exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
        exact (one_div_le_one_div_of_le (by positivity) hle_pow).trans hprev
      · rw [ClosedSubinterval.subdivide_len, triangular_succ, pow_add, ← div_div]
        exact div_le_div_of_nonneg_right
          (st.min_len ⟨j.val % st.b, Nat.mod_lt j.val st.hb_pos⟩) (by positivity)
    wide_prop := by
      intro s hs
      have hprop := hspec.2.2 s (Nat.lt_succ_iff.mp hs)
      set S_prev := Finset.univ.filter fun i : Fin st.b ↦
        (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (st.intervals i).len
      set S_next := Finset.univ.filter fun j : Fin bNext ↦
        (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (intervalsNext j).len
      let emb : Fin r × Fin st.b → Fin bNext := fun p ↦ ⟨st.b * p.1.val + p.2.val, by
        calc st.b * p.1.val + p.2.val
            < st.b * p.1.val + st.b := Nat.add_lt_add_left p.2.isLt _
          _ = st.b * (p.1.val + 1) := by ring
          _ ≤ st.b * (r + nSub) := Nat.mul_le_mul_left st.b (by omega)⟩
      have hemb_maps : ∀ p ∈ (Finset.univ : Finset (Fin r)) ×ˢ S_prev, emb p ∈ S_next := by
        intro p hp
        have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hrem_eq : (⟨(emb p).val % st.b, Nat.mod_lt _ st.hb_pos⟩ : Fin st.b) = p.2 := by
          ext; exact mul_add_mod_eq p.1.val p.2
        have hq_lt : (emb p).val / st.b < r := by
          change (st.b * p.1.val + p.2.val) / st.b < r
          rw [mul_add_div_eq st.hb_pos]; exact p.1.isLt
        have hint_eq : intervalsNext (emb p) = st.intervals p.2 := by
          dsimp [intervalsNext]; rw [dite_eq_left hq_lt, hrem_eq]
        rwa [hint_eq]
      have hemb_inj :
          Set.InjOn emb (((Finset.univ : Finset (Fin r)) ×ˢ S_prev : Finset _) : Set _) := by
        intro p₁ _ p₂ _ heq
        have hval : st.b * p₁.1.val + p₁.2.val = st.b * p₂.1.val + p₂.2.val := congrArg Fin.val heq
        ext
        · rw [← mul_add_div_eq st.hb_pos p₁.1.val p₁.2, hval,
            mul_add_div_eq st.hb_pos p₂.1.val p₂.2]
        · rw [← mul_add_mod_eq p₁.1.val p₁.2, hval, mul_add_mod_eq p₂.1.val p₂.2]
      have hcard_le : r * S_prev.card ≤ S_next.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn emb hemb_maps hemb_inj
      have hcard_r : (S_prev.card : ℝ) * (r : ℝ) ≤ (S_next.card : ℝ) := by
        have hcast : ((r * S_prev.card : ℕ) : ℝ) ≤ (S_next.card : ℝ) := by exact_mod_cast hcard_le
        push_cast at hcast; linarith
      have hbNext_eq : (bNext : ℝ) = (st.b : ℝ) * ((r : ℝ) + (nSub : ℝ)) := by
        dsimp [bNext]; push_cast; ring
      rw [hbNext_eq]
      exact hprop.trans (div_le_div_of_nonneg_right hcard_r (by positivity)) }

/-- Inductive stage sequence `k ↦ BlockStage sched D k`. -/
def blockStage (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) : (k : ℕ) → BlockStage sched D k
  | 0 => ⟨1, zero_lt_one, rfl, fun _ ↦ ClosedSubinterval.unit, fun _ ↦ by simp,
      fun _ hs ↦ (Nat.not_lt_zero _ hs).elim⟩
  | t + 1 => nextBlockStage sched hD t (blockStage sched hD t)

/-- Length $b_k$ of the $k$-th block $B_k$ in the inductive Hilbert-cube subshift construction. -/
def blockLen (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) : ℕ := (blockStage sched hD k).b
/-- Copy count $r_k$ of the block $B_k$ inside $B_{k+1}$. -/
def repeatCount (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) : ℕ :=
  chooseRepeatCount sched k (blockStage sched hD k)
/-- The $j$-th closed subinterval $I_j^{(k)} \subseteq [0, 1]$ ($j \in \mathrm{Fin}(b_k)$) at step
$k$. -/
def stepInterval (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ)
    (j : Fin (blockLen sched hD k)) : ClosedSubinterval := (blockStage sched hD k).intervals j
@[simp, grind =] theorem blockLen_zero (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    blockLen sched hD 0 = 1 := rfl
/-- Inductive formula $b_{t+1} = b_t \cdot (r_t + (2^{t+1})^{b_t})$. -/
theorem blockLen_succ (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    blockLen sched hD (t + 1) =
      blockLen sched hD t * (repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) := rfl

/-- Positivity $0 < b_k$ at every step $k$. -/
theorem blockLen_pos (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    0 < blockLen sched hD k := (blockStage sched hD k).hb_pos
/-- Congruence $b_k \equiv 1 \pmod{D}$ at every step $k$. -/
theorem blockLen_mod_eq (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    blockLen sched hD k % D = 1 % D := (blockStage sched hD k).hb_mod
/-- Positivity $0 < r_t$ of the copy count at every step $t$. -/
theorem repeatCount_pos (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    0 < repeatCount sched hD t := (chooseRepeatCount_spec sched hD t (blockStage sched hD t)).1
/-- Congruence $r_t + (2^{t+1})^{b_t} \equiv 1 \pmod{D}$ at every step $t$. -/
theorem repeatCount_add_pow_mod_eq (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    (repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) % D = 1 % D :=
  (chooseRepeatCount_spec sched hD t (blockStage sched hD t)).2.1

/-- Explicit Step $t \to t + 1$ proportion inequality from `main.tex` line 141 for all $s \le t$. -/
theorem repeatCount_proportion_ge (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {s t : ℕ}
    (hst : s ≤ t) :
    sched.η₂ s (t + 1) ≤
      ((Finset.univ.filter fun j : Fin (blockLen sched hD t) ↦
          (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (stepInterval sched hD t j).len).card : ℝ) *
        (repeatCount sched hD t : ℝ) /
        ((blockLen sched hD t : ℝ) *
          ((repeatCount sched hD t : ℝ) + (((2 ^ (t + 1)) ^ blockLen sched hD t : ℕ) : ℝ))) :=
  (chooseRepeatCount_spec sched hD t (blockStage sched hD t)).2.2 s hst

/-- Minimum interval length $(1/2)^{k(k+1)/2} \le |I_j^{(k)}|$ at step $k$. -/
theorem stepInterval_min_len (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ)
    (j : Fin (blockLen sched hD k)) :
    (1 : ℝ) / (2 : ℝ) ^ (k * (k + 1) / 2) ≤ (stepInterval sched hD k j).len :=
  (blockStage sched hD k).min_len j

/-- Wide-interval density bound: for all $s < k$, at least an $\eta(s, k)$ fraction of intervals in
$B_k$ have length $\ge 1 / 2^{s(s+1)/2}$. -/
theorem wideInterval_proportion_ge (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {s k : ℕ}
    (hsk : s < k) :
    sched.η₂ s k ≤
      ((Finset.univ.filter fun j : Fin (blockLen sched hD k) ↦
        (1 : ℝ) / (2 : ℝ) ^ (s * (s + 1) / 2) ≤ (stepInterval sched hD k j).len).card : ℝ) /
        (blockLen sched hD k : ℝ) :=
  (blockStage sched hD k).wide_prop s hsk

@[simp, grind =] theorem stepInterval_zero (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (j : Fin (blockLen sched hD 0)) : stepInterval sched hD 0 j = ClosedSubinterval.unit := rfl

/-- Evaluation of `stepInterval` at step $t + 1$ in the copied-block range $j / b_t < r_t$. -/
theorem stepInterval_succ_of_div_lt (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    (j : Fin (blockLen sched hD (t + 1)))
    (hq : j.val / blockLen sched hD t < repeatCount sched hD t) :
    stepInterval sched hD (t + 1) j =
      stepInterval sched hD t ⟨j.val % blockLen sched hD t,
        Nat.mod_lt j.val (blockLen_pos sched hD t)⟩ := by
  change (nextBlockStage sched hD t (blockStage sched hD t)).intervals j = _
  dsimp [nextBlockStage]; exact dite_eq_left hq

/-- Evaluation of `stepInterval` at step $t + 1$ in the subdivided range $r_t \le j / b_t$. -/
theorem stepInterval_succ_of_le_div (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    (j : Fin (blockLen sched hD (t + 1)))
    (hq : repeatCount sched hD t ≤ j.val / blockLen sched hD t) :
    stepInterval sched hD (t + 1) j =
      (stepInterval sched hD t ⟨j.val % blockLen sched hD t,
          Nat.mod_lt j.val (blockLen_pos sched hD t)⟩).subdivide (t + 1)
        (subdivEquiv (blockLen sched hD t) (t + 1)
          ⟨j.val / blockLen sched hD t - repeatCount sched hD t, by
            have := Nat.div_lt_of_lt_mul (j.isLt.trans_eq (blockLen_succ sched hD t)); omega⟩
          ⟨j.val % blockLen sched hD t, Nat.mod_lt j.val (blockLen_pos sched hD t)⟩) := by
  change (nextBlockStage sched hD t (blockStage sched hD t)).intervals j = _
  dsimp [nextBlockStage]; exact dite_eq_right (not_lt.mpr hq)

/-- Strict monotonicity $b_t < b_{t+1}$ of block lengths. -/
theorem blockLen_lt_succ (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    blockLen sched hD t < blockLen sched hD (t + 1) := by
  rw [blockLen_succ]
  have hr : 0 < repeatCount sched hD t := repeatCount_pos sched hD t
  have hsub : 0 < (2 ^ (t + 1)) ^ blockLen sched hD t := pow_pos (pow_pos zero_lt_two _) _
  exact lt_mul_of_one_lt_right (blockLen_pos sched hD t) (by omega)
/-- Monotonicity $b_{k_1} \le b_{k_2}$ for $k_1 \le k_2$. -/
theorem blockLen_mono (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) : Monotone (blockLen sched hD) :=
  (strictMono_nat_of_lt_succ (blockLen_lt_succ sched hD)).monotone

/-- Prefix stability: for $k \le t$ and $j < b_k$, the $j$-th interval of $B_t$ equals the $j$-th
interval of $B_k$. -/
theorem stepInterval_prefix_eq (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) {k t : ℕ}
    (hkt : k ≤ t) {j : ℕ} (hj : j < blockLen sched hD k) :
    stepInterval sched hD t ⟨j, lt_of_lt_of_le hj (blockLen_mono sched hD hkt)⟩ =
      stepInterval sched hD k ⟨j, hj⟩ := by
  induction t with
  | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkt; subst hk0; rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rfl
    · have hkt' : k ≤ t := Nat.lt_succ_iff.mp hlt
      have hjt : j < blockLen sched hD t := lt_of_lt_of_le hj (blockLen_mono sched hD hkt')
      have hdiv : j / blockLen sched hD t < repeatCount sched hD t := by
        rw [Nat.div_eq_of_lt hjt]; exact repeatCount_pos sched hD t
      have hstep := stepInterval_succ_of_div_lt sched hD t
        ⟨j, lt_of_lt_of_le hj (blockLen_mono sched hD hkt)⟩ hdiv
      have hrem : (⟨j % blockLen sched hD t, Nat.mod_lt j (blockLen_pos sched hD t)⟩ :
          Fin (blockLen sched hD t)) = ⟨j, hjt⟩ := by ext; exact Nat.mod_eq_of_lt hjt
      rw [hstep, hrem, ih hkt']

/-- Sub-block index bound $b_t \cdot m + i < b_{t+1}$ whenever
$m < r_t + (2^{t+1})^{b_t}$ and $i < b_t$. -/
theorem subblock_index_lt (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) {m : ℕ}
    (hm : m < repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t)
    (i : Fin (blockLen sched hD t)) :
    blockLen sched hD t * m + i.val < blockLen sched hD (t + 1) := by
  rw [blockLen_succ]
  calc blockLen sched hD t * m + i.val
      < blockLen sched hD t * m + blockLen sched hD t := Nat.add_lt_add_left i.isLt _
    _ = blockLen sched hD t * (m + 1) := by ring
    _ ≤ blockLen sched hD t * (repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)

/-- Every subinterval $I_{b_t m + i}^{(t+1)}$ of $B_{t+1}$ is contained in $I_i^{(t)}$. -/
theorem stepInterval_subblock_carrier_subset (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    {m : ℕ} (hm : m < repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t)
    (i : Fin (blockLen sched hD t)) :
    (stepInterval sched hD (t + 1)
      ⟨blockLen sched hD t * m + i.val, subblock_index_lt sched hD t hm i⟩).carrier ⊆
      (stepInterval sched hD t i).carrier := by
  set j : Fin (blockLen sched hD (t + 1)) :=
    ⟨blockLen sched hD t * m + i.val, subblock_index_lt sched hD t hm i⟩
  have hrem : (⟨j.val % blockLen sched hD t, Nat.mod_lt j.val (blockLen_pos sched hD t)⟩ :
      Fin (blockLen sched hD t)) = i := by ext; exact mul_add_mod_eq m i
  by_cases hq : j.val / blockLen sched hD t < repeatCount sched hD t
  · rw [stepInterval_succ_of_div_lt sched hD t j hq, hrem]
  · rw [stepInterval_succ_of_le_div sched hD t j (not_lt.mp hq), hrem]
    exact ClosedSubinterval.subdivide_carrier_subset _ _ _

/-! ### Block sets $B_k$, shift sets $X_k$, limit subshift $X$, and zero-aligned points -/

/-- The $k$-th interval block $B_k = \prod_{j < b_k} I_j^{(k)} \subseteq [0, 1]^{b_k}$. -/
def blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    Set (Fin (blockLen sched hD k) → unitInterval) :=
  {w | ∀ j : Fin (blockLen sched hD k), w j ∈ (stepInterval sched hD k j).carrier}
/-- Definitional formula for `blockSet`. -/
theorem blockSet_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    blockSet sched hD k =
      {w | ∀ j : Fin (blockLen sched hD k), w j ∈ (stepInterval sched hD k j).carrier} := rfl
@[simp, grind =] theorem mem_blockSet_iff {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {k : ℕ}
    {w : Fin (blockLen sched hD k) → unitInterval} :
    w ∈ blockSet sched hD k ↔
      ∀ j : Fin (blockLen sched hD k), w j ∈ (stepInterval sched hD k j).carrier := Iff.rfl

/-- `blockSet` is closed in `Fin (blockLen sched hD k) → unitInterval`. -/
theorem isClosed_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    IsClosed (blockSet sched hD k) := by
  rw [show blockSet sched hD k =
    ⋂ j, (fun w ↦ w j) ⁻¹' (stepInterval sched hD k j).carrier by ext; simp]
  exact isClosed_iInter fun j ↦ (stepInterval sched hD k j).isClosed.preimage (continuous_apply j)
/-- `blockSet` is nonempty at every step $k$. -/
theorem nonempty_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (blockSet sched hD k).Nonempty :=
  ⟨fun j ↦ (stepInterval sched hD k j).leftEndpoint,
    fun j ↦ (stepInterval sched hD k j).leftEndpoint_mem⟩

/-- Every $b_t$-sub-block of a word $w \in B_{t+1}$ belongs to $B_t$. -/
theorem subblock_mem_blockSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ)
    {w : Fin (blockLen sched hD (t + 1)) → unitInterval} (hw : w ∈ blockSet sched hD (t + 1))
    {m : ℕ} (hm : m < repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t) :
    (fun i : Fin (blockLen sched hD t) ↦
      w ⟨blockLen sched hD t * m + i.val, subblock_index_lt sched hD t hm i⟩) ∈
      blockSet sched hD t := fun i ↦
  stepInterval_subblock_carrier_subset sched hD t hm i
    (hw ⟨blockLen sched hD t * m + i.val, subblock_index_lt sched hD t hm i⟩)

/-- Sup-metric isometry between `↥(blockSet sched hD k)` and
$\prod_{j < b_k} [a_j^{(k)}, b_j^{(k)}]$. -/
def blockSetIsometryEquiv (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    ↥(blockSet sched hD k) ≃ᵢ
      ∀ j : Fin (blockLen sched hD k),
        Set.Icc (stepInterval sched hD k j).lo (stepInterval sched hD k j).hi where
  toFun w j := ⟨(w.1 j : ℝ), w.2 j⟩
  invFun u := ⟨fun j ↦ ⟨(u j).1, (stepInterval sched hD k j).zero_le_lo.trans (u j).2.1,
      (u j).2.2.trans (stepInterval sched hD k j).hi_le_one⟩, fun j ↦ (u j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun w w' := by
    change edist (fun j ↦ (⟨(w.1 j : ℝ), w.2 j⟩ : Set.Icc _ _))
      (fun j ↦ (⟨(w'.1 j : ℝ), w'.2 j⟩ : Set.Icc _ _)) = edist w.1 w'.1
    simp only [edist_pi_def]; rfl

/-- Zero-aligned configurations at step $k$: those $z \in [0, 1]^\mathbb{Z}$ whose $b_k$-blocks
$z|_{b_k m}^{b_k(m+1)-1}$ belong to $B_k$ for all $m \in \mathbb{Z}$. -/
def zeroAlignedSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) : Set (ℤ → unitInterval) :=
  {z | ∀ m : ℤ, (fun j : Fin (blockLen sched hD k) ↦ z ((blockLen sched hD k : ℤ) * m + (j : ℤ))) ∈
    blockSet sched hD k}
/-- Definitional formula for `zeroAlignedSet`. -/
theorem zeroAlignedSet_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    zeroAlignedSet sched hD k = {z | ∀ m : ℤ,
      (fun j : Fin (blockLen sched hD k) ↦ z ((blockLen sched hD k : ℤ) * m + (j : ℤ))) ∈
        blockSet sched hD k} := rfl
@[simp, grind =] theorem mem_zeroAlignedSet_iff {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {k : ℕ}
    {z : ℤ → unitInterval} : z ∈ zeroAlignedSet sched hD k ↔ ∀ m : ℤ,
      (fun j : Fin (blockLen sched hD k) ↦ z ((blockLen sched hD k : ℤ) * m + (j : ℤ))) ∈
        blockSet sched hD k := Iff.rfl

/-- `zeroAlignedSet` is closed in `ℤ → unitInterval`. -/
theorem isClosed_zeroAlignedSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    IsClosed (zeroAlignedSet sched hD k) := by
  rw [show zeroAlignedSet sched hD k = ⋂ (m : ℤ) (j : Fin (blockLen sched hD k)),
    (fun z ↦ z ((blockLen sched hD k : ℤ) * m + (j : ℤ))) ⁻¹'
      (stepInterval sched hD k j).carrier by ext; simp]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun j ↦
    (stepInterval sched hD k j).isClosed.preimage
      (continuous_apply ((blockLen sched hD k : ℤ) * m + (j : ℤ)))

/-- `zeroAlignedSet` is nonempty at every step $k$. -/
theorem nonempty_zeroAlignedSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    (zeroAlignedSet sched hD k).Nonempty := by
  have hb := blockLen_pos sched hD k
  refine ⟨fun n ↦ (stepInterval sched hD k
      ⟨(n % (blockLen sched hD k : ℤ)).toNat, emod_toNat_lt_of_pos hb n⟩).leftEndpoint,
    fun m j ↦ ?_⟩
  have hmod : ((blockLen sched hD k : ℤ) * m + (j : ℤ)) % (blockLen sched hD k : ℤ) = (j : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Nat.cast_nonneg j.val) (Nat.cast_lt.mpr j.isLt)]
  have hfin : (⟨(((blockLen sched hD k : ℤ) * m + (j : ℤ)) % (blockLen sched hD k : ℤ)).toNat,
      emod_toNat_lt_of_pos hb _⟩ : Fin (blockLen sched hD k)) = j := by ext; simp [hmod]
  dsimp only; rw [hfin]; exact (stepInterval sched hD k j).leftEndpoint_mem

/-- `zeroAlignedSet` is invariant under shifts by integer multiples of $b_k$. -/
theorem zpow_mul_mem_zeroAlignedSet {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {k : ℕ}
    {z : ℤ → unitInterval} (hz : z ∈ zeroAlignedSet sched hD k) (q : ℤ) :
    (hilbertCubeShift ^ ((blockLen sched hD k : ℤ) * q)) z ∈ zeroAlignedSet sched hD k := by
  rw [mem_zeroAlignedSet_iff] at hz ⊢
  intro m j; dsimp only; simp only [hilbertCubeShift_zpow_apply]
  have heq : (blockLen sched hD k : ℤ) * m + (j : ℤ) + (blockLen sched hD k : ℤ) * q =
      (blockLen sched hD k : ℤ) * (m + q) + (j : ℤ) := by ring
  rw [heq]; exact hz (m + q) j

private lemma exists_lt_blockLen_zpow_mem_zeroAlignedSet {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {k : ℕ} {x : ℤ → unitInterval} {M : ℤ}
    (hM : (hilbertCubeShift ^ M) x ∈ zeroAlignedSet sched hD k) :
    ∃ l : ℕ, l < blockLen sched hD k ∧
      (hilbertCubeShift ^ (l : ℤ)) x ∈ zeroAlignedSet sched hD k := by
  have hb := blockLen_pos sched hD k
  have hb_z : (0 : ℤ) < (blockLen sched hD k : ℤ) := Nat.cast_pos.mpr hb
  let l : ℕ := (M % (blockLen sched hD k : ℤ)).toNat
  let q : ℤ := M / (blockLen sched hD k : ℤ)
  have hM_eq : (l : ℤ) = M + (blockLen sched hD k : ℤ) * (-q) := by
    have hto := Int.toNat_of_nonneg (Int.emod_nonneg M hb_z.ne')
    have hdiv := Int.mul_ediv_add_emod M (blockLen sched hD k : ℤ)
    dsimp [l, q]; linarith
  refine ⟨l, emod_toNat_lt_of_pos hb M, ?_⟩
  have hshift := zpow_mul_mem_zeroAlignedSet hM (-q)
  rwa [← Homeomorph.mul_apply, ← zpow_add, add_comm, ← hM_eq] at hshift

/-- Stepwise inclusion `zeroAlignedSet sched hD (t + 1) ⊆ zeroAlignedSet sched hD t`. -/
theorem zeroAlignedSet_succ_subset (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    zeroAlignedSet sched hD (t + 1) ⊆ zeroAlignedSet sched hD t := by
  intro z hz; rw [mem_zeroAlignedSet_iff] at hz ⊢; intro m
  let mult : ℕ := repeatCount sched hD t + (2 ^ (t + 1)) ^ blockLen sched hD t
  have hmult_pos : 0 < mult := Nat.add_pos_left (repeatCount_pos sched hD t) _
  have hmult_z : (0 : ℤ) < (mult : ℤ) := Nat.cast_pos.mpr hmult_pos
  let q : ℤ := m / (mult : ℤ)
  let rem_nat : ℕ := (m % (mult : ℤ)).toNat
  have hm_eq : m = (mult : ℤ) * q + (rem_nat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m hmult_z.ne')]
    exact (Int.mul_ediv_add_emod m (mult : ℤ)).symm
  have hsub := subblock_mem_blockSet sched hD t (hz q) (emod_toNat_lt_of_pos hmult_pos m)
  intro i; dsimp only
  have hidx : (blockLen sched hD t : ℤ) * m + (i : ℤ) =
      (blockLen sched hD (t + 1) : ℤ) * q +
        ((blockLen sched hD t * rem_nat + i.val : ℕ) : ℤ) := by
    rw [hm_eq, blockLen_succ]; push_cast
    change (blockLen sched hD t : ℤ) * ((mult : ℤ) * q + (rem_nat : ℤ)) + (i : ℤ) =
      (blockLen sched hD t : ℤ) * (mult : ℤ) * q +
        ((blockLen sched hD t : ℤ) * (rem_nat : ℤ) + (i : ℤ))
    ring
  rw [hidx]; exact hsub i

/-- `zeroAlignedSet sched hD` is antitone in $k$. -/
theorem antitone_zeroAlignedSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Antitone (zeroAlignedSet sched hD) :=
  antitone_nat_of_succ_le (zeroAlignedSet_succ_subset sched hD)

/-- By Cantor's intersection theorem on compact `[0, 1]^ℤ`, there exists a configuration belonging
to `zeroAlignedSet sched hD k` simultaneously for all $k \in \mathbb{N}$. -/
theorem exists_mem_iInter_zeroAlignedSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    (⋂ k : ℕ, zeroAlignedSet sched hD k).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (zeroAlignedSet sched hD) (zeroAlignedSet_succ_subset sched hD)
    (nonempty_zeroAlignedSet sched hD) (isClosed_zeroAlignedSet sched hD 0).isCompact
    (isClosed_zeroAlignedSet sched hD)

/-- The $k$-th step shift space $X_k \subseteq [0, 1]^\mathbb{Z}$, defined verbatim via the
$1$-indexed block presentation of `main.tex` line 143. -/
def stepShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) : Set (ℤ → unitInterval) :=
  {x | ∃ l : ℕ, l < blockLen sched hD k ∧ ∀ m : ℤ,
    (fun j : Fin (blockLen sched hD k) ↦
      x ((l : ℤ) + (blockLen sched hD k : ℤ) * m + 1 + (j : ℤ))) ∈ blockSet sched hD k}
/-- Definitional ($1$-indexed) formula for `stepShiftSet`. -/
theorem stepShiftSet_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    stepShiftSet sched hD k =
      {x | ∃ l : ℕ, l < blockLen sched hD k ∧ ∀ m : ℤ,
        (fun j : Fin (blockLen sched hD k) ↦
          x ((l : ℤ) + (blockLen sched hD k : ℤ) * m + 1 + (j : ℤ))) ∈
          blockSet sched hD k} := rfl
/-- $1$-indexed membership characterization of `stepShiftSet` (`main.tex` line 143). -/
@[grind =] theorem mem_stepShiftSet_iff_one_indexed {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {k : ℕ} {x : ℤ → unitInterval} :
    x ∈ stepShiftSet sched hD k ↔
      ∃ l : ℕ, l < blockLen sched hD k ∧ ∀ m : ℤ,
        (fun j : Fin (blockLen sched hD k) ↦
          x ((l : ℤ) + (blockLen sched hD k : ℤ) * m + 1 + (j : ℤ))) ∈
          blockSet sched hD k := Iff.rfl

/-- Orbit characterization of `stepShiftSet`: $x \in X_k$ if and only if some shift translate
$\sigma^M(x)$ ($M \in \mathbb{Z}$) lies in `zeroAlignedSet sched hD k`. -/
theorem mem_stepShiftSet_iff_exists_zpow_zeroAligned {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {k : ℕ} {x : ℤ → unitInterval} :
    x ∈ stepShiftSet sched hD k ↔
      ∃ M : ℤ, (hilbertCubeShift ^ M) x ∈ zeroAlignedSet sched hD k := by
  rw [mem_stepShiftSet_iff_one_indexed]; constructor
  · rintro ⟨l, _, hl⟩
    refine ⟨(l : ℤ) + 1, mem_zeroAlignedSet_iff.mpr fun m j ↦ ?_⟩
    dsimp only; simp only [hilbertCubeShift_zpow_apply]
    have heq : (blockLen sched hD k : ℤ) * m + (j : ℤ) + ((l : ℤ) + 1) =
        (l : ℤ) + (blockLen sched hD k : ℤ) * m + 1 + (j : ℤ) := by ring
    rw [heq]; exact hl m j
  · rintro ⟨M, hM⟩
    have hM' : (hilbertCubeShift ^ (M - 1)) (hilbertCubeShift x) ∈ zeroAlignedSet sched hD k := by
      have heq : (hilbertCubeShift ^ (M - 1)) (hilbertCubeShift x) = (hilbertCubeShift ^ M) x := by
        ext n; simp [sub_add_cancel, add_assoc]
      rwa [heq]
    obtain ⟨l, hl_lt, hl⟩ := exists_lt_blockLen_zpow_mem_zeroAlignedSet hM'
    refine ⟨l, hl_lt, fun m j ↦ ?_⟩
    have hj := mem_zeroAlignedSet_iff.mp hl m j
    dsimp only at hj ⊢; simp only [hilbertCubeShift_zpow_apply, hilbertCubeShift_apply] at hj
    have heq : (l : ℤ) + (blockLen sched hD k : ℤ) * m + 1 + (j : ℤ) =
        (blockLen sched hD k : ℤ) * m + (j : ℤ) + (l : ℤ) + 1 := by ring
    rwa [heq]

/-- $0$-indexed membership characterization of `stepShiftSet` (`main.tex` line 188). -/
theorem mem_stepShiftSet_iff_zero_indexed {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {k : ℕ}
    {x : ℤ → unitInterval} :
    x ∈ stepShiftSet sched hD k ↔
      ∃ l : ℕ, l < blockLen sched hD k ∧ ∀ m : ℤ,
        (fun j : Fin (blockLen sched hD k) ↦
          x ((l : ℤ) + (blockLen sched hD k : ℤ) * m + (j : ℤ))) ∈
          blockSet sched hD k := by
  rw [mem_stepShiftSet_iff_exists_zpow_zeroAligned]; constructor
  · rintro ⟨M, hM⟩
    obtain ⟨l, hl_lt, hl⟩ := exists_lt_blockLen_zpow_mem_zeroAlignedSet hM
    refine ⟨l, hl_lt, fun m j ↦ ?_⟩
    have hj := mem_zeroAlignedSet_iff.mp hl m j
    dsimp only at hj ⊢; simp only [hilbertCubeShift_zpow_apply] at hj
    have heq : (l : ℤ) + (blockLen sched hD k : ℤ) * m + (j : ℤ) =
        (blockLen sched hD k : ℤ) * m + (j : ℤ) + (l : ℤ) := by ring
    rwa [heq]
  · rintro ⟨l, _, hl⟩
    refine ⟨(l : ℤ), mem_zeroAlignedSet_iff.mpr fun m j ↦ ?_⟩
    dsimp only; simp only [hilbertCubeShift_zpow_apply]
    have heq : (blockLen sched hD k : ℤ) * m + (j : ℤ) + (l : ℤ) =
        (l : ℤ) + (blockLen sched hD k : ℤ) * m + (j : ℤ) := by ring
    rw [heq]; exact hl m j

/-- Every zero-aligned configuration at step $k$ belongs to $X_k$. -/
theorem zeroAlignedSet_subset_stepShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    zeroAlignedSet sched hD k ⊆ stepShiftSet sched hD k := fun _ hz ↦
  mem_stepShiftSet_iff_exists_zpow_zeroAligned.mpr ⟨0, by simpa using hz⟩

/-- At step $0$, $X_0 = [0, 1]^\mathbb{Z}$. -/
@[simp] theorem stepShiftSet_zero (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    stepShiftSet sched hD 0 = Set.univ := by
  ext x; simp only [mem_stepShiftSet_iff_zero_indexed, blockLen_zero, mem_univ, iff_true]
  exact ⟨0, zero_lt_one, fun _ j ↦ by simp [stepInterval_zero]⟩

/-- Stepwise inclusion $X_{t+1} \subseteq X_t$. -/
theorem stepShiftSet_succ_subset (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (t : ℕ) :
    stepShiftSet sched hD (t + 1) ⊆ stepShiftSet sched hD t := fun _ hx ↦ by
  rcases mem_stepShiftSet_iff_exists_zpow_zeroAligned.mp hx with ⟨M, hM⟩
  exact mem_stepShiftSet_iff_exists_zpow_zeroAligned.mpr
    ⟨M, zeroAlignedSet_succ_subset sched hD t hM⟩

/-- Antitonicity of $(X_k)_{k \in \mathbb{N}}$. -/
theorem antitone_stepShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Antitone (stepShiftSet sched hD) :=
  antitone_nat_of_succ_le (stepShiftSet_succ_subset sched hD)

/-- Closedness of $X_k$ in `[0, 1]^ℤ`. -/
theorem isClosed_stepShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) :
    IsClosed (stepShiftSet sched hD k) := by
  have heq : stepShiftSet sched hD k =
      ⋃ l ∈ (Finset.range (blockLen sched hD k) : Set ℕ),
        (hilbertCubeShift ^ (l : ℤ)) ⁻¹' zeroAlignedSet sched hD k := by
    ext x
    simp only [mem_stepShiftSet_iff_zero_indexed, mem_iUnion, Finset.mem_coe, Finset.mem_range,
      mem_preimage, mem_zeroAlignedSet_iff, exists_prop]
    refine exists_congr fun l ↦ and_congr_right fun _ ↦ forall_congr' fun m ↦
      forall_congr' fun j ↦ ?_
    dsimp only; simp only [hilbertCubeShift_zpow_apply]
    have hidx : (l : ℤ) + (blockLen sched hD k : ℤ) * m + (j : ℤ) =
        (blockLen sched hD k : ℤ) * m + (j : ℤ) + (l : ℤ) := by ring
    rw [hidx]
  rw [heq]
  exact (Finset.finite_toSet _).isClosed_biUnion fun l _ ↦
    (isClosed_zeroAlignedSet sched hD k).preimage (hilbertCubeShift ^ (l : ℤ)).continuous

/-- Two-sided shift invariance of $X_k$ under all integer powers of `hilbertCubeShift`. -/
theorem mapsTo_zpow_stepShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (k : ℕ) (n : ℤ) :
    MapsTo ⇑(hilbertCubeShift ^ n) (stepShiftSet sched hD k) (stepShiftSet sched hD k) := by
  intro x hx
  rcases mem_stepShiftSet_iff_exists_zpow_zeroAligned.mp hx with ⟨M, hM⟩
  refine mem_stepShiftSet_iff_exists_zpow_zeroAligned.mpr ⟨M - n, ?_⟩
  have hmul : (hilbertCubeShift ^ (M - n)) ((hilbertCubeShift ^ n) x) =
      (hilbertCubeShift ^ M) x := by rw [← Homeomorph.mul_apply, ← zpow_add, sub_add_cancel]
  rwa [hmul]

/-- Step $+\infty$: the limit subshift carrier $X = \bigcap_{k \in \mathbb{N}} X_k \subseteq
[0, 1]^\mathbb{Z}$. -/
def limitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) : Set (ℤ → unitInterval) :=
  ⋂ k : ℕ, stepShiftSet sched hD k
/-- Definitional formula for `limitShiftSet`. -/
theorem limitShiftSet_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    limitShiftSet sched hD = ⋂ k : ℕ, stepShiftSet sched hD k := rfl
@[simp, grind =] theorem mem_limitShiftSet_iff {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {x : ℤ → unitInterval} :
    x ∈ limitShiftSet sched hD ↔ ∀ k : ℕ, x ∈ stepShiftSet sched hD k := mem_iInter
/-- Every point in $\bigcap_{k \in \mathbb{N}} \mathrm{zeroAlignedSet}_k$ belongs to $X$. -/
theorem iInter_zeroAlignedSet_subset_limitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    (⋂ k : ℕ, zeroAlignedSet sched hD k) ⊆ limitShiftSet sched hD :=
  iInter_mono (zeroAlignedSet_subset_stepShiftSet sched hD)
/-- Nonemptiness of the limit subshift $X$. -/
theorem nonempty_limitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    (limitShiftSet sched hD).Nonempty :=
  (exists_mem_iInter_zeroAlignedSet sched hD).mono
    (iInter_zeroAlignedSet_subset_limitShiftSet sched hD)
/-- Closedness of $X$ in `[0, 1]^ℤ`. -/
theorem isClosed_limitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    IsClosed (limitShiftSet sched hD) := isClosed_iInter (isClosed_stepShiftSet sched hD)
/-- Two-sided shift invariance of $X$ under all integer powers of `hilbertCubeShift`. -/
theorem mapsTo_zpow_limitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (n : ℤ) :
    MapsTo ⇑(hilbertCubeShift ^ n) (limitShiftSet sched hD) (limitShiftSet sched hD) := fun _ hx ↦
  mem_limitShiftSet_iff.mpr fun k ↦
    mapsTo_zpow_stepShiftSet sched hD k n (mem_limitShiftSet_iff.mp hx k)

/-- Bundled `SymbolicDynamics.FullShift.Subshift unitInterval ℤ` with carrier `limitShiftSet`. -/
def limitSubshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    SymbolicDynamics.FullShift.Subshift unitInterval ℤ where
  carrier := limitShiftSet sched hD
  isClosed := isClosed_limitShiftSet sched hD
  mapsTo m _ hx := hilbertCubeShift_zpow_eq_shift m _ ▸ mapsTo_zpow_limitShiftSet sched hD m hx
@[simp] theorem coe_limitSubshift (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    ((limitSubshift sched hD : SymbolicDynamics.FullShift.Subshift unitInterval ℤ) :
      Set (ℤ → unitInterval)) = limitShiftSet sched hD := rfl
/-- Compactness of `↥(limitShiftSet sched hD)`. -/
instance instCompactSpaceLimitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    CompactSpace ↥(limitShiftSet sched hD) :=
  isCompact_iff_compactSpace.mp (isClosed_limitShiftSet sched hD).isCompact
/-- Nonemptiness of `↥(limitShiftSet sched hD)`. -/
instance instNonemptyLimitShiftSet (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    Nonempty ↥(limitShiftSet sched hD) := (nonempty_limitShiftSet sched hD).to_subtype

/-- Restricted shift homeomorphism $\sigma|_X : X \simeq_t X$ on `↥(limitShiftSet sched hD)`. -/
def subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    ↥(limitShiftSet sched hD) ≃ₜ ↥(limitShiftSet sched hD) where
  toFun x := ⟨hilbertCubeShift x.1, by simpa using mapsTo_zpow_limitShiftSet sched hD 1 x.2⟩
  invFun x := ⟨hilbertCubeShift.symm x.1, by
    have heq : (hilbertCubeShift ^ (-1 : ℤ)) x.1 = hilbertCubeShift.symm x.1 := by ext n; simp
    exact heq ▸ mapsTo_zpow_limitShiftSet sched hD (-1) x.2⟩
  left_inv x := Subtype.ext (hilbertCubeShift.symm_apply_apply x.1)
  right_inv x := Subtype.ext (hilbertCubeShift.apply_symm_apply x.1)
  continuous_toFun := (hilbertCubeShift.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hilbertCubeShift.symm.continuous.comp continuous_subtype_val).subtype_mk _
@[simp, grind =] theorem coe_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x : ↥(limitShiftSet sched hD)) :
    ((subshiftHomeomorph sched hD x : ↥(limitShiftSet sched hD)) : ℤ → unitInterval) =
      hilbertCubeShift x.1 := rfl
@[simp, grind =] theorem coe_subshiftHomeomorph_symm (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x : ↥(limitShiftSet sched hD)) :
    (((subshiftHomeomorph sched hD).symm x : ↥(limitShiftSet sched hD)) : ℤ → unitInterval) =
      hilbertCubeShift.symm x.1 := rfl
@[simp, grind =] theorem coe_subshiftHomeomorph_zpow (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (m : ℤ) (x : ↥(limitShiftSet sched hD)) :
    ((((subshiftHomeomorph sched hD) ^ m) x : ↥(limitShiftSet sched hD)) : ℤ → unitInterval) =
      (hilbertCubeShift ^ m) x.1 :=
  (Function.Semiconj.homeomorph_zpow_right
    (u := (Subtype.val : ↥(limitShiftSet sched hD) → ℤ → unitInterval)) (fun _ ↦ rfl) m).eq x
@[simp] theorem coe_subshiftHomeomorph_iterate (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) (n : ℕ)
    (x : ↥(limitShiftSet sched hD)) :
    (((⇑(subshiftHomeomorph sched hD))^[n] x : ↥(limitShiftSet sched hD)) : ℤ → unitInterval) =
      (⇑hilbertCubeShift)^[n] x.1 :=
  (Function.Semiconj.iterate_right
    (f := (Subtype.val : ↥(limitShiftSet sched hD) → ℤ → unitInterval)) (fun _ ↦ rfl) n).eq x

/-- Induced compatible metric on `↥(limitShiftSet sched hD)` restricting `hilbertCubeDist`. -/
def subshiftDist (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x y : ↥(limitShiftSet sched hD)) : ℝ := hilbertCubeDist x.1 y.1
/-- Definitional formula for `subshiftDist`. -/
theorem subshiftDist_def (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    subshiftDist sched hD = fun x y ↦ hilbertCubeDist x.1 y.1 := rfl
@[simp, grind =] theorem subshiftDist_apply (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (x y : ↥(limitShiftSet sched hD)) :
    subshiftDist sched hD x y = hilbertCubeDist x.1 y.1 := rfl

/-- `subshiftDist sched hD` is a compatible metric (`TopologicalSpace.IsCompatibleMetric`) on the
compact subshift `↥(limitShiftSet sched hD)`. -/
theorem isCompatibleMetric_subshiftDist (sched : EtaSchedule) {D : ℕ} (hD : 0 < D) :
    TopologicalSpace.IsCompatibleMetric (subshiftDist sched hD) :=
  isCompatibleMetric_hilbertCubeDist.comap Topology.IsEmbedding.subtypeVal

/-- Evaluation of `subshiftDist` along forward iterates `(⇑(subshiftHomeomorph sched hD))^[i]` in
terms of integer powers `hilbertCubeShift ^ (i : ℤ)` and `hilbertCubeDist`. -/
theorem subshiftDist_iterate_subshiftHomeomorph (sched : EtaSchedule) {D : ℕ} (hD : 0 < D)
    (i : ℕ) (x y : ↥(limitShiftSet sched hD)) :
    subshiftDist sched hD ((⇑(subshiftHomeomorph sched hD))^[i] x)
      ((⇑(subshiftHomeomorph sched hD))^[i] y) =
      hilbertCubeDist ((hilbertCubeShift ^ (i : ℤ)) x.1) ((hilbertCubeShift ^ (i : ℤ)) y.1) := by
  rw [subshiftDist_apply, coe_subshiftHomeomorph_iterate, coe_subshiftHomeomorph_iterate,
    ← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_natCast_eq_iterate]

end InductiveConstruction

/-! ### Section 3.3: Splicing map $F_k : B_k \to X$ -/

section SpliceMap

/-- Underlying configuration of the splicing map $F_k(w) \in [0, 1]^\mathbb{Z}$, replacing
coordinates $0 \le n < b_k$ of a zero-aligned point $z$ by $w$. -/
def spliceConfig {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} (z : ℤ → unitInterval) (k : ℕ)
    (w : Fin (blockLen sched hD k) → unitInterval) (n : ℤ) : unitInterval :=
  if h : 0 ≤ n ∧ n < (blockLen sched hD k : ℤ) then w ⟨n.toNat, by omega⟩ else z n
/-- Definitional formula for `spliceConfig`. -/
theorem spliceConfig_def {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} (z : ℤ → unitInterval)
    (k : ℕ) (w : Fin (blockLen sched hD k) → unitInterval) (n : ℤ) :
    spliceConfig z k w n =
      if h : 0 ≤ n ∧ n < (blockLen sched hD k : ℤ) then w ⟨n.toNat, by omega⟩ else z n := rfl
@[simp, grind =] theorem spliceConfig_of_lt {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    (z : ℤ → unitInterval) (k : ℕ) (w : Fin (blockLen sched hD k) → unitInterval)
    (j : Fin (blockLen sched hD k)) : spliceConfig z k w (j.val : ℤ) = w j := by
  rw [spliceConfig_def, dite_eq_left ⟨Nat.cast_nonneg j.val, Nat.cast_lt.mpr j.isLt⟩]
  apply congrArg w; ext; simp

/-- If $z \in \bigcap_{t \in \mathbb{N}} \mathrm{zeroAlignedSet}_t$ and $w \in B_k$, then
`spliceConfig z k w` belongs to $\bigcap_{t \in \mathbb{N}} \mathrm{zeroAlignedSet}_t$. -/
theorem spliceConfig_mem_iInter_zeroAlignedSet {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    {w : Fin (blockLen sched hD k) → unitInterval} (hw : w ∈ blockSet sched hD k) :
    spliceConfig z k w ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t := by
  have h_ge : ∀ t : ℕ, k ≤ t → spliceConfig z k w ∈ zeroAlignedSet sched hD t := fun t hkt ↦ by
    have hzt := mem_zeroAlignedSet_iff.mp (mem_iInter.mp hz t)
    rw [mem_zeroAlignedSet_iff]; intro m j; dsimp only
    have hb_le : blockLen sched hD k ≤ blockLen sched hD t := blockLen_mono sched hD hkt
    have hbt_pos : (0 : ℤ) < (blockLen sched hD t : ℤ) :=
      Nat.cast_pos.mpr (blockLen_pos sched hD t)
    by_cases hm : m = 0
    · subst hm; simp only [mul_zero, zero_add]
      by_cases hj : j.val < blockLen sched hD k
      · rw [spliceConfig_of_lt z k w ⟨j.val, hj⟩]
        have hpref := stepInterval_prefix_eq sched hD hkt hj
        have hj_eq : (⟨j.val, lt_of_lt_of_le hj hb_le⟩ : Fin (blockLen sched hD t)) = j := rfl
        rw [hj_eq] at hpref; rw [hpref]; exact hw ⟨j.val, hj⟩
      · rw [spliceConfig_def, dite_eq_right (by omega)]; simpa using hzt 0 j
    · have hcond : ¬ (0 ≤ (blockLen sched hD t : ℤ) * m + (j : ℤ) ∧
          (blockLen sched hD t : ℤ) * m + (j : ℤ) < (blockLen sched hD k : ℤ)) := by
        rintro ⟨h1, h2⟩; rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have hmul : (blockLen sched hD t : ℤ) * m ≤ -(blockLen sched hD t : ℤ) := by
            nlinarith [show m ≤ -1 by omega]
          linarith [Nat.cast_lt (α := ℤ).mpr j.isLt]
        · exact hm rfl
        · have hmul : (blockLen sched hD t : ℤ) ≤ (blockLen sched hD t : ℤ) * m := by
            nlinarith [show 1 ≤ m by omega]
          linarith [Nat.cast_nonneg (α := ℤ) j.val, Nat.cast_le (α := ℤ).mpr hb_le]
      rw [spliceConfig_def, dite_eq_right hcond]; exact hzt m j
  exact mem_iInter.mpr fun t ↦ (le_total k t).elim (h_ge t)
    fun htk ↦ antitone_zeroAlignedSet sched hD htk (h_ge k le_rfl)

/-- Section 3.3 splicing map $F_k : B_k \to X$ (`main.tex` line 188). -/
def spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D} {z : ℤ → unitInterval}
    (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w : ↥(blockSet sched hD k)) : ↥(limitShiftSet sched hD) :=
  ⟨spliceConfig z k w.1, iInter_zeroAlignedSet_subset_limitShiftSet sched hD
    (spliceConfig_mem_iInter_zeroAlignedSet hz k w.2)⟩
@[simp, grind =] theorem coe_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w : ↥(blockSet sched hD k)) :
    ((spliceMap hz k w : ↥(limitShiftSet sched hD)) : ℤ → unitInterval) =
      spliceConfig z k w.1 := rfl
/-- Every value of `spliceMap hz k` lies in $\bigcap_{t \in \mathbb{N}} \mathrm{zeroAlignedSet}_t$.
-/
theorem spliceMap_val_mem_iInter_zeroAlignedSet {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w : ↥(blockSet sched hD k)) :
    (spliceMap hz k w).1 ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t :=
  spliceConfig_mem_iInter_zeroAlignedSet hz k w.2

/-- Continuity of the splicing map $F_k : B_k \to X$. -/
@[fun_prop] theorem continuous_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ) :
    Continuous (spliceMap hz k) := by
  refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
  by_cases h : 0 ≤ n ∧ n < (blockLen sched hD k : ℤ)
  · let idx : Fin (blockLen sched hD k) := ⟨n.toNat, by omega⟩
    have heq : (fun w : ↥(blockSet sched hD k) ↦ spliceConfig z k w.1 n) = fun w ↦ w.1 idx := by
      ext w; exact congrArg Subtype.val (dite_eq_left h)
    rw [heq]; exact (continuous_apply idx).comp continuous_subtype_val
  · have heq : (fun w : ↥(blockSet sched hD k) ↦ spliceConfig z k w.1 n) = fun _ ↦ z n := by
      ext w; exact congrArg Subtype.val (dite_eq_right h)
    rw [heq]; exact continuous_const

/-- Coordinatewise distance-increasing bound for $F_k$: for all $w, w' \in B_k$ and $j < b_k$,
$|w_j - w'_j| \le d(\sigma^j F_k(w), \sigma^j F_k(w'))$. -/
theorem abs_sub_le_hilbertCubeDist_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w w' : ↥(blockSet sched hD k)) (j : Fin (blockLen sched hD k)) :
    |(w.1 j : ℝ) - (w'.1 j : ℝ)| ≤
      hilbertCubeDist
        (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w)).1
        (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w')).1 := by
  have h0 (u : ↥(blockSet sched hD k)) :
      (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k u)).1 0 = u.1 j := by
    rw [coe_subshiftHomeomorph_zpow, hilbertCubeShift_zpow_apply, zero_add, coe_spliceMap,
      spliceConfig_of_lt]
  rw [← h0 w, ← h0 w']; exact abs_zero_sub_le_hilbertCubeDist _ _

/-- Coordinatewise distance-increasing bound for $F_k$ in terms of `subshiftDist` along forward
iterates of `subshiftHomeomorph`. -/
theorem abs_sub_le_subshiftDist_iterate_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w w' : ↥(blockSet sched hD k)) (j : Fin (blockLen sched hD k)) :
    |(w.1 j : ℝ) - (w'.1 j : ℝ)| ≤
      subshiftDist sched hD ((⇑(subshiftHomeomorph sched hD))^[j.val] (spliceMap hz k w))
        ((⇑(subshiftHomeomorph sched hD))^[j.val] (spliceMap hz k w')) := by
  rw [subshiftDist_iterate_subshiftHomeomorph, ← coe_subshiftHomeomorph_zpow,
    ← coe_subshiftHomeomorph_zpow]
  exact abs_sub_le_hilbertCubeDist_spliceMap hz k w w' j

/-- Sup-metric distance-increasing bound $d_{l^\infty}(w, w') \le d_{b_k}(F_k(w), F_k(w'))$ for all
$w, w' \in B_k$ (`main.tex` line 188). -/
theorem dist_le_sup_hilbertCubeDist_spliceMap {sched : EtaSchedule} {D : ℕ} {hD : 0 < D}
    {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w w' : ↥(blockSet sched hD k)) :
    dist w w' ≤ Finset.univ.sup' ⟨⟨0, blockLen_pos sched hD k⟩, Finset.mem_univ _⟩
      fun j : Fin (blockLen sched hD k) ↦ hilbertCubeDist
        (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w)).1
        (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w')).1 := by
  let j₀ : Fin (blockLen sched hD k) := ⟨0, blockLen_pos sched hD k⟩
  let f : Fin (blockLen sched hD k) → ℝ := fun j ↦
    hilbertCubeDist (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w)).1
      (((subshiftHomeomorph sched hD) ^ (j.val : ℤ)) (spliceMap hz k w')).1
  have hM : 0 ≤ Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ f :=
    (hilbertCubeDist_nonneg _ _).trans (Finset.le_sup' f (Finset.mem_univ j₀))
  exact (dist_pi_le_iff hM).mpr fun j ↦ (abs_sub_le_hilbertCubeDist_spliceMap hz k w w' j).trans
    (Finset.le_sup' f (Finset.mem_univ j))

/-- Sup-metric distance-increasing bound for $F_k : B_k \to X$ against the Bowen maximum of
`subshiftDist` over `Finset.range (blockLen sched hD k)`. -/
theorem dist_le_sup_range_subshiftDist_iterate_spliceMap {sched : EtaSchedule} {D : ℕ}
    {hD : 0 < D} {z : ℤ → unitInterval} (hz : z ∈ ⋂ t : ℕ, zeroAlignedSet sched hD t) (k : ℕ)
    (w w' : ↥(blockSet sched hD k)) :
    dist w w' ≤
      (Finset.range (blockLen sched hD k)).sup'
        (Finset.nonempty_range_iff.mpr (blockLen_pos sched hD k).ne') fun i : ℕ ↦
          subshiftDist sched hD ((⇑(subshiftHomeomorph sched hD))^[i] (spliceMap hz k w))
            ((⇑(subshiftHomeomorph sched hD))^[i] (spliceMap hz k w')) := by
  refine (dist_le_sup_hilbertCubeDist_spliceMap hz k w w').trans (Finset.sup'_le _ _ fun j _ ↦ ?_)
  rw [coe_subshiftHomeomorph_zpow, coe_subshiftHomeomorph_zpow,
    ← subshiftDist_iterate_subshiftHomeomorph]
  exact Finset.le_sup'
    (fun i : ℕ ↦ subshiftDist sched hD ((⇑(subshiftHomeomorph sched hD))^[i] (spliceMap hz k w))
      ((⇑(subshiftHomeomorph sched hD))^[i] (spliceMap hz k w')))
    (Finset.mem_range.mpr j.isLt)

end SpliceMap

end

end Papers.arxiv_2102_10339
