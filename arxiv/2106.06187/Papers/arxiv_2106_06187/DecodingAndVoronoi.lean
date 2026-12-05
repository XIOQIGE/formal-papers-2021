module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Uday, Abhinav Kumar, L. Natarajan,
   "Non-orthogonal Multiple Access for Multi-cell Indoor VLC", arXiv:2106.06187 (v1),
   https://arxiv.org/abs/2106.06187. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06187.Constellation
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.NormalApprox
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AWGN Received Signals, SIC/JML Decoders, Voronoi Regions, and Gaussian Q-Function Tails

This module formalizes the AWGN received signal equations (Section III.1), the successive
interference cancellation (SIC) and joint maximum likelihood (JML) detection rules
(Section III.2), the 1D Voronoi decision regions for uniformly spaced PAM constellations, and
Gaussian tail measure identities expressed via `InformationTheory.qFunc` for Uday, Kumar, and
Natarajan (`arXiv:2106.06187v1`).

## Main declarations

- `Papers.arxiv_2106_06187.rxSignalU1`, `rxSignalU2`, `rxSignalU3`: AWGN received signals at
  $U_1$, $U_2$, and $U_3$ (Section III.1, lines 244–255).
- `Papers.arxiv_2106_06187.nearestIndex`: minimum-distance constellation symbol selector.
- `Papers.arxiv_2106_06187.sicDecodeU1`, `sicDecodeU3`, `sicDecodeU2`, and `jmlDecodeU2`:
  SIC and JML detection rules (Section III.2, lines 259–278).
- `Papers.arxiv_2106_06187.pam_nearestIndex_zero_iff`, `pam_nearestIndex_interior_iff`, and
  `pam_nearestIndex_last_iff`: Voronoi decision intervals for uniformly spaced constellations.
- `Papers.arxiv_2106_06187.gaussianReal_real_Ioi_eq_qFunc`,
  `gaussianReal_real_Iio_neg_eq_qFunc`, and `gaussianReal_real_union_tails_eq_qFunc`:
  exact Gaussian tail probabilities in terms of `InformationTheory.qFunc`.

## Source correspondence

- `bare_jrnl_comsoc.tex` (Section III.1, lines 242–256;
  Section III.2, lines 257–279; Theorem 1 Q-function definition, line 333).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib
open scoped NNReal

namespace Papers.arxiv_2106_06187

/-! ### AWGN received signal models (Section III.1, lines 244–255) -/

/-- Received signal $y_1 = (\widetilde{P_{1,1}^{u_1}} + \widetilde{P_{1,2}^{u_2}}) h_{11} + n_1$
at cell-center user $U_1$ (Section III.1, line 244). -/
def rxSignalU1 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₁ : Fin (2 ^ η₁)) (u₂ : Fin (2 ^ η₂)) (n₁ : ℝ) : ℝ :=
  (alloc.p11.power u₁ + alloc.p12.power u₂) * ch.h11 + n₁

/-- Received signal
$y_2 = \sum_{w=1}^2 \widetilde{P_{1,w}^{u_w}} h_{21} +
\sum_{w=2}^3 \widetilde{P_{2,w}^{u_w}} h_{22} + n_2$
at cell-edge user $U_2$ jointly served by Tx1 and Tx2 (Section III.1, line 248). -/
def rxSignalU2 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₁ : Fin (2 ^ η₁)) (u₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃))
    (n₂ : ℝ) : ℝ :=
  (alloc.p11.power u₁ + alloc.p12.power u₂) * ch.h21 +
    (alloc.p22.power u₂ + alloc.p23.power u₃) * ch.h22 + n₂

/-- Received signal $y_3 = (\widetilde{P_{2,2}^{u_2}} + \widetilde{P_{2,3}^{u_3}}) h_{32} + n_3$
at cell-center user $U_3$ (Section III.1, line 253). -/
def rxSignalU3 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃)) (n₃ : ℝ) : ℝ :=
  (alloc.p22.power u₂ + alloc.p23.power u₃) * ch.h32 + n₃

/-- Decomposition of $y_2$ into $U_2$'s intended signal $\Delta_{U_2}^{u_2}$, interference
from $U_1$ and $U_3$, and AWGN $n_2$. -/
theorem rxSignalU2_decomp {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₁ : Fin (2 ^ η₁)) (u₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃))
    (n₂ : ℝ) :
    rxSignalU2 alloc ch u₁ u₂ u₃ n₂ =
      u2Signal alloc ch u₂ +
        (ch.h21 * alloc.p11.power u₁ + ch.h22 * alloc.p23.power u₃) + n₂ := by
  unfold rxSignalU2
  rw [u2Signal_def]
  ring

/-! ### Minimum-distance SIC and JML decoders (Section III.2, lines 259–278) -/

/-- Canonical nearest-neighbor constellation index minimizing $|y - f(v)|$ over
$v \in \mathrm{Fin}\,m$ (with deterministic smallest-index tie-breaking on boundary hyperplanes). -/
def nearestIndex {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (y : ℝ) : Fin m :=
  let s : Finset (Fin m) :=
    Finset.univ.filter fun v ↦ ∀ w : Fin m, |y - f v| ≤ |y - f w|
  have hs : s.Nonempty := by
    have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ (fun v ↦ |y - f v|) huniv
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, fun w ↦ hv₀ w (Finset.mem_univ w)⟩⟩
  s.min' hs

/-- `nearestIndex` achieves the minimum Euclidean distance over all constellation symbols. -/
theorem nearestIndex_dist_le {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (y : ℝ) (w : Fin m) :
    |y - f (nearestIndex hm f y)| ≤ |y - f w| := by
  unfold nearestIndex
  set s := Finset.univ.filter fun v : Fin m ↦ ∀ w : Fin m, |y - f v| ≤ |y - f w|
  have hs : s.Nonempty := by
    have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ (fun v ↦ |y - f v|) huniv
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, fun w ↦ hv₀ w (Finset.mem_univ w)⟩⟩
  exact (Finset.mem_filter.mp (s.min'_mem hs)).2 w

/-- If $u$ is strictly closer to $y$ than every other symbol $v \ne u$, then `nearestIndex`
returns $u$. -/
theorem nearestIndex_eq_of_strict_lt {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (y : ℝ) (u : Fin m)
    (hu : ∀ v : Fin m, v ≠ u → |y - f u| < |y - f v|) :
    nearestIndex hm f y = u := by
  by_contra hne
  exact not_le_of_gt (hu _ hne) (nearestIndex_dist_le hm f y u)

/-- If some symbol $v$ is strictly closer to $y$ than $u$, then `nearestIndex` is not $u$. -/
theorem nearestIndex_ne_of_exists_lt {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (y : ℝ) (u : Fin m)
    (hv : ∃ v : Fin m, |y - f v| < |y - f u|) :
    nearestIndex hm f y ≠ u := by
  rcases hv with ⟨v, hlt⟩
  intro heq
  have hle := nearestIndex_dist_le hm f y v
  rw [heq] at hle
  linarith

/-- Characterization of `nearestIndex hm f y = t`: `t` minimizes `|y - f ·|` and is strictly
closer to `y` than every smaller index `v < t`. -/
theorem nearestIndex_eq_iff {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (y : ℝ) (t : Fin m) :
    nearestIndex hm f y = t ↔
      (∀ w : Fin m, |y - f t| ≤ |y - f w|) ∧
      (∀ v : Fin m, v.1 < t.1 → |y - f t| < |y - f v|) := by
  constructor
  · intro hnt
    rw [← hnt]
    refine ⟨nearestIndex_dist_le hm f y, fun v hv ↦ ?_⟩
    by_contra hle
    have hle' : |y - f v| ≤ |y - f (nearestIndex hm f y)| := not_lt.mp hle
    have hmin : v ∈ Finset.univ.filter fun x ↦ ∀ w : Fin m, |y - f x| ≤ |y - f w| :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        fun u ↦ hle'.trans (nearestIndex_dist_le hm f y u)⟩
    have hfin_le : Finset.min' _ _ ≤ v := Finset.min'_le _ v hmin
    change nearestIndex hm f y ≤ v at hfin_le
    exact absurd (Fin.val_le_of_le hfin_le) (not_le.mpr hv)
  · rintro ⟨hmin, hstrict⟩
    unfold nearestIndex
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmin⟩)
    · refine Finset.le_min' _ _ _ fun v hv ↦ ?_
      by_contra hlt
      have hvu : v.1 < t.1 := not_le.mp hlt
      have hst := hstrict v hvu
      have hv_min := (Finset.mem_filter.mp hv).2 t
      linarith

/-- Definitional unfolding of `rxSignalU3`. -/
theorem rxSignalU3_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (u₂ : Fin (2 ^ η₂)) (u₃ : Fin (2 ^ η₃)) (n₃ : ℝ) :
    rxSignalU3 alloc ch u₂ u₃ n₃ = (alloc.p22.power u₂ + alloc.p23.power u₃) * ch.h32 + n₃ :=
  rfl

/-- First-stage SIC estimate $\widehat{P_{1,2}^{u_2}}$ of $U_2$'s symbol at $U_1$
(Section III.2, line 262). -/
def sicDecodeU2AtU1 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₁ : ℝ) : Fin (2 ^ η₂) :=
  nearestIndex (Nat.two_pow_pos η₂) (fun v₂ ↦ ch.h11 * alloc.p12.power v₂) y₁

/-- Second-stage SIC estimate $\widehat{P_{1,1}^{u_1}}$ of $U_1$'s own symbol after subtracting
$h_{11} \widehat{P_{1,2}^{u_2}}$ (Section III.2, line 260). -/
def sicDecodeU1 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₁ : ℝ) : Fin (2 ^ η₁) :=
  nearestIndex (Nat.two_pow_pos η₁) (fun v₁ ↦ ch.h11 * alloc.p11.power v₁)
    (y₁ - ch.h11 * alloc.p12.power (sicDecodeU2AtU1 alloc ch y₁))

/-- First-stage SIC estimate $\widehat{P_{2,2}^{u_2}}$ of $U_2$'s symbol at $U_3$
(Section III.2, line 266). -/
def sicDecodeU2AtU3 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₃ : ℝ) : Fin (2 ^ η₂) :=
  nearestIndex (Nat.two_pow_pos η₂) (fun v₂ ↦ ch.h32 * alloc.p22.power v₂) y₃

/-- Definitional unfolding of `sicDecodeU2AtU3`. -/
theorem sicDecodeU2AtU3_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₃ : ℝ) :
    sicDecodeU2AtU3 alloc ch y₃ =
      nearestIndex (Nat.two_pow_pos η₂) (fun v₂ ↦ ch.h32 * alloc.p22.power v₂) y₃ :=
  rfl

/-- Second-stage SIC estimate $\widehat{P_{2,3}^{u_3}}$ of $U_3$'s own symbol after subtracting
$h_{32} \widehat{P_{2,2}^{u_2}}$ (Section III.2, line 264). -/
def sicDecodeU3 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₃ : ℝ) : Fin (2 ^ η₃) :=
  nearestIndex (Nat.two_pow_pos η₃) (fun v₃ ↦ ch.h32 * alloc.p23.power v₃)
    (y₃ - ch.h32 * alloc.p22.power (sicDecodeU2AtU3 alloc ch y₃))

/-- Definitional unfolding of `sicDecodeU3`. -/
theorem sicDecodeU3_def {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₃ : ℝ) :
    sicDecodeU3 alloc ch y₃ =
      nearestIndex (Nat.two_pow_pos η₃) (fun v₃ ↦ ch.h32 * alloc.p23.power v₃)
        (y₃ - ch.h32 * alloc.p22.power (sicDecodeU2AtU3 alloc ch y₃)) :=
  rfl

/-- Direct ML (SIC-stage) estimate $\widehat{P_2^{u_2}}$ at cell-edge user $U_2$ treating
$U_1$ and $U_3$ as noise (Section III.2, line 270). -/
def sicDecodeU2 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₂ : ℝ) : Fin (2 ^ η₂) :=
  nearestIndex (Nat.two_pow_pos η₂)
    (fun v₂ ↦ ch.h21 * alloc.p12.power v₂ + ch.h22 * alloc.p22.power v₂) y₂

/-- Joint maximum likelihood (JML) decoder at $U_2$ minimizing Euclidean distance jointly over
all triples $(v_1, v_2, v_3) \in \mathcal{U}_1 \times \mathcal{U}_2 \times \mathcal{U}_3$
(Section III.2, line 274). -/
def jmlDecodeU2 {η₁ η₂ η₃ : ℕ} (alloc : MultiCellNomaAllocation η₁ η₂ η₃)
    (ch : TwoCellVlcChannel) (y₂ : ℝ) :
    Fin (2 ^ η₁) × Fin (2 ^ η₂) × Fin (2 ^ η₃) :=
  let e := Fintype.equivFin (Fin (2 ^ η₁) × Fin (2 ^ η₂) × Fin (2 ^ η₃))
  have hpos : 0 < Fintype.card (Fin (2 ^ η₁) × Fin (2 ^ η₂) × Fin (2 ^ η₃)) :=
    Fintype.card_pos_iff.mpr
      ⟨(⟨0, Nat.two_pow_pos η₁⟩, ⟨0, Nat.two_pow_pos η₂⟩, ⟨0, Nat.two_pow_pos η₃⟩)⟩
  e.symm (nearestIndex hpos
    (fun k ↦
      let w := e.symm k
      ch.h21 * (alloc.p12.power w.2.1 + alloc.p11.power w.1) +
        ch.h22 * (alloc.p22.power w.2.1 + alloc.p23.power w.2.2)) y₂)

/-! ### Voronoi intervals for uniformly spaced 1D constellations -/

/-- For an arithmetic progression $f(k) = f(0) + k \cdot d$ with step $d > 0$ and $m \ge 2$,
`nearestIndex` equals $0$ whenever $y < f(0) + d / 2$, and differs from $0$ whenever
$f(0) + d / 2 < y$. -/
theorem pam_nearestIndex_zero_iff {m : ℕ} (hm : 2 ≤ m) {f : Fin m → ℝ} {d : ℝ}
    (hd : 0 < d) (hf : ∀ v : Fin m, f v = f ⟨0, by omega⟩ + (v.1 : ℝ) * d) (y : ℝ) :
    (y < f ⟨0, by omega⟩ + d / 2 → nearestIndex (by omega) f y = ⟨0, by omega⟩) ∧
      (f ⟨0, by omega⟩ + d / 2 < y → nearestIndex (by omega) f y ≠ ⟨0, by omega⟩) := by
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · apply nearestIndex_eq_of_strict_lt
    intro v hv
    have hv1 : 1 ≤ v.1 := Nat.pos_of_ne_zero fun h0 ↦ hv (Fin.ext h0)
    have hfv : f ⟨0, by omega⟩ + d ≤ f v := by
      rw [hf v]
      have : (1 : ℝ) ≤ (v.1 : ℝ) := Nat.one_le_cast.mpr hv1
      nlinarith
    rw [abs_lt]
    constructor <;> cases abs_cases (y - f v) <;> linarith
  · refine nearestIndex_ne_of_exists_lt _ _ _ _ ⟨⟨1, by omega⟩, ?_⟩
    have hf1 : f ⟨1, by omega⟩ = f ⟨0, by omega⟩ + d := by
      rw [hf ⟨1, by omega⟩]
      simp
    rw [hf1]
    cases abs_cases (y - (f ⟨0, by omega⟩ + d)) <;> cases abs_cases (y - f ⟨0, by omega⟩) <;>
      linarith

/-- For an interior symbol $0 < u < m - 1$ of an arithmetic progression $f(k) = f(0) + k \cdot d$
($d > 0$), `nearestIndex` equals $u$ on $(f(u) - d/2, f(u) + d/2)$ and differs from $u$ outside
$[f(u) - d/2, f(u) + d/2]$. -/
theorem pam_nearestIndex_interior_iff {m : ℕ} (hm : 2 ≤ m) {f : Fin m → ℝ} {d : ℝ}
    (hd : 0 < d) (hf : ∀ v : Fin m, f v = f ⟨0, by omega⟩ + (v.1 : ℝ) * d)
    (u : Fin m) (hu0 : 0 < u.1) (hum : u.1 + 1 < m) (y : ℝ) :
    ((f u - d / 2 < y ∧ y < f u + d / 2) → nearestIndex (by omega) f y = u) ∧
      ((y < f u - d / 2 ∨ f u + d / 2 < y) → nearestIndex (by omega) f y ≠ u) := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun hor ↦ ?_⟩
  · apply nearestIndex_eq_of_strict_lt
    intro v hv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hv) with hlt | hgt
    · have hfv : f v ≤ f u - d := by
        rw [hf v, hf u]
        have : (v.1 : ℝ) + 1 ≤ (u.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      cases abs_cases (y - f u) <;> cases abs_cases (y - f v) <;> linarith
    · have hfv : f u + d ≤ f v := by
        rw [hf v, hf u]
        have : (u.1 : ℝ) + 1 ≤ (v.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
      cases abs_cases (y - f u) <;> cases abs_cases (y - f v) <;> linarith
  · rcases hor with hlo | hhi
    · refine nearestIndex_ne_of_exists_lt _ _ _ _ ⟨⟨u.1 - 1, by omega⟩, ?_⟩
      have hfp : f ⟨u.1 - 1, by omega⟩ = f u - d := by
        rw [hf ⟨u.1 - 1, by omega⟩, hf u, Nat.cast_sub (Nat.succ_le_of_lt hu0), Nat.cast_one]
        ring
      rw [hfp]
      cases abs_cases (y - (f u - d)) <;> cases abs_cases (y - f u) <;> linarith
    · refine nearestIndex_ne_of_exists_lt _ _ _ _ ⟨⟨u.1 + 1, hum⟩, ?_⟩
      have hfn : f ⟨u.1 + 1, hum⟩ = f u + d := by
        rw [hf ⟨u.1 + 1, hum⟩, hf u, Nat.cast_add, Nat.cast_one]
        ring
      rw [hfn]
      cases abs_cases (y - (f u + d)) <;> cases abs_cases (y - f u) <;> linarith

/-- For the top symbol $u = m - 1$ ($m \ge 2$) of an arithmetic progression
$f(k) = f(0) + k \cdot d$ ($d > 0$), `nearestIndex` equals $m - 1$ whenever
$f(m - 1) - d / 2 < y$, and differs from $m - 1$ whenever $y < f(m - 1) - d / 2$. -/
theorem pam_nearestIndex_last_iff {m : ℕ} (hm : 2 ≤ m) {f : Fin m → ℝ} {d : ℝ}
    (hd : 0 < d) (hf : ∀ v : Fin m, f v = f ⟨0, by omega⟩ + (v.1 : ℝ) * d) (y : ℝ) :
    (f ⟨m - 1, by omega⟩ - d / 2 < y → nearestIndex (by omega) f y = ⟨m - 1, by omega⟩) ∧
      (y < f ⟨m - 1, by omega⟩ - d / 2 → nearestIndex (by omega) f y ≠ ⟨m - 1, by omega⟩) := by
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · apply nearestIndex_eq_of_strict_lt
    intro v hv
    have hvlt : v.1 < m - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt v.2) (Fin.val_ne_of_ne hv)
    have hfv : f v ≤ f ⟨m - 1, by omega⟩ - d := by
      rw [hf v, hf ⟨m - 1, by omega⟩]
      have : (v.1 : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hvlt
      nlinarith
    cases abs_cases (y - f ⟨m - 1, by omega⟩) <;> cases abs_cases (y - f v) <;> linarith
  · refine nearestIndex_ne_of_exists_lt _ _ _ _ ⟨⟨m - 2, by omega⟩, ?_⟩
    have hfp : f ⟨m - 2, by omega⟩ = f ⟨m - 1, by omega⟩ - d := by
      rw [hf ⟨m - 2, by omega⟩, hf ⟨m - 1, by omega⟩]
      have hsub : ((m - 1 : ℕ) : ℝ) - ((m - 2 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        ring
      nlinarith
    rw [hfp]
    cases abs_cases (y - (f ⟨m - 1, by omega⟩ - d)) <;>
      cases abs_cases (y - f ⟨m - 1, by omega⟩) <;> linarith

/-! ### Gaussian tail bridge to `InformationTheory.qFunc` -/

/-- Integral identity $Q(t) = \int_t^\infty \frac{1}{\sqrt{2\pi}} e^{-y^2/2}\,dy$ confirming
that `InformationTheory.qFunc` matches the definition in Theorem 1 (line 333). -/
theorem qFunc_eq_integral_stdNormal (t : ℝ) :
    InformationTheory.qFunc t =
      ∫ y in Set.Ioi t, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-y ^ 2 / 2) := by
  rw [InformationTheory.qFunc_eq_integral_gaussianPDFReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, one_div]

/-- For $n \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, $\mathbb{P}(n > a) = Q(a / \sigma)$. -/
theorem gaussianReal_real_Ioi_eq_qFunc {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi a) =
      InformationTheory.qFunc (a / σ) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
    simp [ne_of_gt (sq_pos_of_pos hσ)]
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv a,
    InformationTheory.qFunc_eq_cdf_neg]
  simp only [zero_sub, neg_div]
  congr 3
  exact Real.sqrt_sq hσ.le

/-- For $n \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$,
$\mathbb{P}(n < -b) = Q(b / \sigma)$. -/
theorem gaussianReal_real_Iio_neg_eq_qFunc {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iio (-b)) =
      InformationTheory.qFunc (b / σ) := by
  set μ := ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by
    simpa [μ] using
      ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi b = Set.Iio (-b) := by
    ext x
    simp
  have hmeas : μ.real (Set.Iio (-b)) = μ.real (Set.Ioi b) := by
    rw [← hpre, measureReal_def,
      ← Measure.map_apply (measurable_neg : Measurable fun x : ℝ ↦ -x) measurableSet_Ioi,
      hmap, ← measureReal_def]
  rw [hmeas]
  exact gaussianReal_real_Ioi_eq_qFunc hσ b

/-- Gaussian real measure of $\{x \mid x < -b \vee a < x\}$ for $a + b > 0$ equals
$Q(a / \sigma) + Q(b / \sigma)$. -/
theorem gaussianReal_real_union_tails_eq_qFunc {σ : ℝ} (hσ : 0 < σ) {a b : ℝ} (hab : 0 < a + b) :
    (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {x : ℝ | x < -b ∨ a < x} =
      InformationTheory.qFunc (a / σ) + InformationTheory.qFunc (b / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hset : {x : ℝ | x < -b ∨ a < x} = Set.Iio (-b) ∪ Set.Ioi a := rfl
  have hdisj : Disjoint (Set.Iio (-b)) (Set.Ioi a) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
    linarith
  have hfin1 : (ProbabilityTheory.gaussianReal 0 v) (Set.Iio (-b)) ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : (ProbabilityTheory.gaussianReal 0 v) (Set.Ioi a) ≠ ⊤ :=
    measure_ne_top _ _
  change (ProbabilityTheory.gaussianReal 0 v).real {x : ℝ | x < -b ∨ a < x} = _
  rw [hset, measureReal_union hdisj measurableSet_Ioi hfin1 hfin2,
    gaussianReal_real_Iio_neg_eq_qFunc hσ b, gaussianReal_real_Ioi_eq_qFunc hσ a, add_comm]

/-- If $s = t \cup e$ where $e$ is finite and $v \ne 0$, then
$(gaussianReal\,0\,v).\mathrm{real}\,s = (gaussianReal\,0\,v).\mathrm{real}\,t$. -/
theorem gaussianReal_real_eq_of_union_finite {v : ℝ≥0} (hv : v ≠ 0) {s t e : Set ℝ}
    (hsub : s = t ∪ e) (hfin : e.Finite) :
    (ProbabilityTheory.gaussianReal 0 v).real s =
      (ProbabilityTheory.gaussianReal 0 v).real t := by
  have hnull : ProbabilityTheory.gaussianReal 0 v e = 0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv,
      withDensity_apply _ hfin.measurableSet,
      setLIntegral_measure_zero e _ (hfin.measure_zero volume)]
  have hunion :
      ProbabilityTheory.gaussianReal 0 v (t ∪ e) = ProbabilityTheory.gaussianReal 0 v t :=
    le_antisymm ((measure_union_le t e).trans (by simp [hnull]))
      (measure_mono Set.subset_union_left)
  rw [measureReal_def, hsub, hunion, ← measureReal_def]

end Papers.arxiv_2106_06187

end
