module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blurred Arithmetic Progressions and Van der Waerden Thresholds

This module defines the discrete grid boxes, $\varepsilon$-approximate arithmetic progressions
$\mathrm{AP}_k(\varepsilon)$, monochromatic progressions, and blurred Van der Waerden thresholds
$W_\varepsilon(k, r)$ of Rödl and Sales, *A blurred view of Van der Waerden type theorems*
(`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms. It develops their
`@[simp, grind =]` API, translation invariance, strict-ordering and interval-slice rigidity for
$\varepsilon \le 1/2$, benchmark witnesses on $\{1, 3, 6\}$, and classical Van der Waerden's
theorem.

## Main declarations

* `Papers.«arxiv-2102.04651».boxFinset`: standard $m$-dimensional integer grid
  $[N]^m = \{1, \dots, N\}^m$.
* `Papers.«arxiv-2102.04651».IsApproxArithProg`,
  `Papers.«arxiv-2102.04651».HasApproxArithProg`,
  `Papers.«arxiv-2102.04651».HasMonoApproxArithProg`: $\varepsilon$-approximate progressions
  $\mathrm{AP}_k(\varepsilon)$, subset containment, and monochromatic containment under an
  $r$-coloring.
* `Papers.«arxiv-2102.04651».isApproxArithProg_strictMono_of_le_half`,
  `Papers.«arxiv-2102.04651».eq_orderEmbOfFin_of_isApproxArithProg`,
  `Papers.«arxiv-2102.04651».IsApproxArithProg.inter_Icc_of_le_half`: strict monotonicity,
  canonical increasing enumeration, and interval-slice closure for $\varepsilon \le 1/2$.
* `Papers.«arxiv-2102.04651».isApproxArithProg_one_three_six_third`,
  `Papers.«arxiv-2102.04651».not_isApproxArithProg_one_three_six_tenth`: benchmark witnesses on
  $\{1, 3, 6\}$.
* `Papers.«arxiv-2102.04651».IsApproxArithProgRamsey`,
  `Papers.«arxiv-2102.04651».approxVanDerWaerden`: the blurred Van der Waerden arrow relation
  $N \to (\mathrm{AP}_k(\varepsilon))_r$ and threshold $W_\varepsilon(k, r)$.
* `Papers.«arxiv-2102.04651».vanDerWaerden_thm`: classical Van der Waerden theorem recalled in
  the Introduction.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 1
(`\label{sec:intro}`):
* `\label{th:Vanderwaerden}`: `Papers.«arxiv-2102.04651».vanDerWaerden_thm`.
* `\label{def:ap_k(epsilon)}` and lines 247–253:
  `Papers.«arxiv-2102.04651».IsApproxArithProg`,
  `Papers.«arxiv-2102.04651».HasApproxArithProg`,
  `Papers.«arxiv-2102.04651».HasMonoApproxArithProg`,
  `Papers.«arxiv-2102.04651».isApproxArithProg_one_three_six_third`,
  `Papers.«arxiv-2102.04651».not_isApproxArithProg_one_three_six_tenth`,
  `Papers.«arxiv-2102.04651».IsApproxArithProgRamsey`,
  `Papers.«arxiv-2102.04651».approxVanDerWaerden`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section BoxFinset

/-- The $m$-dimensional discrete box $[N]^m = \{1, \dots, N\}^m$. -/
def boxFinset (m N : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N

/-- Definitional equality for `boxFinset`. -/
theorem boxFinset_def (m N : ℕ) :
    boxFinset m N = Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 N := by rfl

/-- Membership characterization for `boxFinset`. -/
@[simp, grind =]
theorem mem_boxFinset {m N : ℕ} {x : Fin m → ℕ} :
    x ∈ boxFinset m N ↔ ∀ j : Fin m, 1 ≤ x j ∧ x j ≤ N := by
  simp only [boxFinset, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Cardinality of the discrete box `[N]^m` is `N ^ m`. -/
@[simp, grind =]
theorem card_boxFinset (m N : ℕ) : (boxFinset m N).card = N ^ m := by
  simp [boxFinset]

/-- The discrete box `[0]^m` is empty whenever `1 ≤ m`. -/
theorem boxFinset_zero_right {m : ℕ} (hm : 1 ≤ m) : boxFinset m 0 = ∅ := by
  ext x
  simp only [mem_boxFinset, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨⟨0, hm⟩, fun h ↦ by omega⟩

end BoxFinset

section ApproxArithProg

/-- A finite set `X : Finset ℕ` is an `ε`-approximate arithmetic progression of length `k`
(`AP_k(ε)`) if `X = {x₀, ..., x_{k-1}}` has `k` distinct elements and there exist `a : ℝ` and
`d > 0` such that `|(xᵢ : ℝ) - (a + i * d)| < ε * d` for all `i < k`. -/
def IsApproxArithProg (ε : ℝ) (k : ℕ) (X : Finset ℕ) : Prop :=
  ∃ x : Fin k ↪ ℕ, Finset.univ.map x = X ∧
    ∃ a d : ℝ, 0 < d ∧ ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d

/-- Definitional equality for `IsApproxArithProg`. -/
theorem isApproxArithProg_def (ε : ℝ) (k : ℕ) (X : Finset ℕ) :
    IsApproxArithProg ε k X =
      (∃ x : Fin k ↪ ℕ, Finset.univ.map x = X ∧
        ∃ a d : ℝ, 0 < d ∧ ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d) := by rfl

/-- Characterization of `IsApproxArithProg`. -/
@[simp, grind =]
theorem isApproxArithProg_iff {ε : ℝ} {k : ℕ} {X : Finset ℕ} :
    IsApproxArithProg ε k X ↔
      ∃ x : Fin k ↪ ℕ, Finset.univ.map x = X ∧
        ∃ a d : ℝ, 0 < d ∧ ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d :=
  by rfl

/-- An `AP_k(ε)` has cardinality `k`. -/
theorem IsApproxArithProg.card_eq {ε : ℝ} {k : ℕ} {X : Finset ℕ}
    (hX : IsApproxArithProg ε k X) : X.card = k := by
  obtain ⟨x, hx, _⟩ := hX
  rw [← hx, Finset.card_map, Finset.card_fin]

/-- Any `AP_k(ε)` with `1 ≤ k` requires `0 < ε`. -/
theorem IsApproxArithProg.pos_eps {ε : ℝ} {k : ℕ} {X : Finset ℕ}
    (hk : 1 ≤ k) (hX : IsApproxArithProg ε k X) : 0 < ε := by
  obtain ⟨x, _, a, d, hd, hdist⟩ := hX
  have h0 : (0 : ℝ) < ε * d := lt_of_le_of_lt (abs_nonneg _) (hdist ⟨0, hk⟩)
  exact pos_of_mul_pos_left h0 hd.le

/-- Monotonicity of `IsApproxArithProg` in the tolerance `ε`. -/
theorem IsApproxArithProg.mono_eps {ε₁ ε₂ : ℝ} {k : ℕ} {X : Finset ℕ}
    (hε : ε₁ ≤ ε₂) (hX : IsApproxArithProg ε₁ k X) : IsApproxArithProg ε₂ k X := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  exact ⟨x, hx, a, d, hd, fun i ↦ lt_of_lt_of_le (hdist i) (mul_le_mul_of_nonneg_right hε hd.le)⟩

/-- Shifting `X` upward by `c` preserves `IsApproxArithProg`. -/
theorem IsApproxArithProg.image_add_right {ε : ℝ} {k : ℕ} {X : Finset ℕ} (c : ℕ)
    (hX : IsApproxArithProg ε k X) : IsApproxArithProg ε k (X.image (· + c)) := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  let f : ℕ ↪ ℕ := ⟨(· + c), fun u v h ↦ by dsimp only at h; omega⟩
  refine ⟨x.trans f, ?_, a + (c : ℝ), d, hd, fun i ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, ← hx]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · change |((x i + c : ℕ) : ℝ) - (a + (c : ℝ) + (i.1 : ℝ) * d)| < ε * d
    push_cast
    have heq : (x i : ℝ) + (c : ℝ) - (a + (c : ℝ) + (i.1 : ℝ) * d) =
        (x i : ℝ) - (a + (i.1 : ℝ) * d) := by ring
    rw [heq]
    exact hdist i

/-- Shifting `X` downward by `c` preserves `IsApproxArithProg` when `c ≤ x` for all `x ∈ X`. -/
theorem IsApproxArithProg.image_sub_right {ε : ℝ} {k : ℕ} {X : Finset ℕ} {c : ℕ}
    (hc : ∀ x ∈ X, c ≤ x) (hX : IsApproxArithProg ε k X) :
    IsApproxArithProg ε k (X.image (· - c)) := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  let x' : Fin k ↪ ℕ :=
    ⟨fun i ↦ x i - c, fun i j h ↦ by
      dsimp only at h
      have hi : c ≤ x i := hc (x i) (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ i))
      have hj : c ≤ x j := hc (x j) (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ j))
      apply x.injective
      omega⟩
  refine ⟨x', ?_, a - (c : ℝ), d, hd, fun i ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, ← hx]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  · have hi : c ≤ x i := hc (x i) (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ i))
    have hsub : ((x i - c : ℕ) : ℝ) = (x i : ℝ) - (c : ℝ) := Nat.cast_sub hi
    change |((x i - c : ℕ) : ℝ) - (a - (c : ℝ) + (i.1 : ℝ) * d)| < ε * d
    rw [hsub]
    have heq : (x i : ℝ) - (c : ℝ) - (a - (c : ℝ) + (i.1 : ℝ) * d) =
        (x i : ℝ) - (a + (i.1 : ℝ) * d) := by ring
    rw [heq]
    exact hdist i

/-- An exact arithmetic progression `{a + u * Δ | u < k}` (`1 ≤ Δ`) is an `AP_k(ε)` for every
`ε > 0`. -/
theorem isApproxArithProg_of_arithProg {ε : ℝ} (hε : 0 < ε) {k a Δ : ℕ} (hΔ : 1 ≤ Δ) :
    IsApproxArithProg ε k ((Finset.range k).image (fun u ↦ a + u * Δ)) := by
  let x : Fin k ↪ ℕ :=
    ⟨fun i ↦ a + i.1 * Δ, fun i j h ↦ by dsimp only at h; exact Fin.ext (by nlinarith)⟩
  refine ⟨x, ?_, (a : ℝ), (Δ : ℝ), by positivity, fun i ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  · change |((a + i.1 * Δ : ℕ) : ℝ) - ((a : ℝ) + (i.1 : ℝ) * (Δ : ℝ))| < ε * (Δ : ℝ)
    push_cast
    rw [show (a : ℝ) + (i.1 : ℝ) * (Δ : ℝ) - ((a : ℝ) + (i.1 : ℝ) * (Δ : ℝ)) = 0 by ring, abs_zero]
    positivity

/-- The empty set fails `IsApproxArithProg ε k` for every `1 ≤ k`. -/
theorem not_isApproxArithProg_empty {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsApproxArithProg ε k (∅ : Finset ℕ) := by
  rintro ⟨x, hx, _⟩
  have hmem : x ⟨0, hk⟩ ∈ (∅ : Finset ℕ) := by
    rw [← hx]
    exact Finset.mem_map_of_mem x (Finset.mem_univ _)
  exact Finset.notMem_empty _ hmem

/-- Every singleton `{a}` is an `AP_1(ε)` for every `ε > 0`. -/
theorem isApproxArithProg_singleton {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    IsApproxArithProg ε 1 ({a} : Finset ℕ) := by
  let x : Fin 1 ↪ ℕ := ⟨fun _ ↦ a, fun i j _ ↦ Fin.ext (by omega)⟩
  refine ⟨x, ?_, (a : ℝ), 1, zero_lt_one, fun i ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  · change |(a : ℝ) - ((a : ℝ) + (i.1 : ℝ) * 1)| < ε * 1
    have hi : i.1 = 0 := by omega
    rw [hi]
    simp [hε]

/-- When `ε ≤ 1 / 2`, any `AP_k(ε)` witness `x : Fin k ↪ ℕ` is automatically strictly monotone,
and adjacent terms satisfy `(1 - 2 * ε) * d < x (i + 1) - x i < (1 + 2 * ε) * d`. -/
theorem isApproxArithProg_strictMono_of_le_half {ε : ℝ} (hε : ε ≤ 1 / 2)
    {k : ℕ} {x : Fin k ↪ ℕ} {a d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d) :
    StrictMono x ∧
      ∀ (i : ℕ) (hi : i + 1 < k),
        (1 - 2 * ε) * d < (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) ∧
          (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) < (1 + 2 * ε) * d := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      (1 - 2 * ε) * d < (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) ∧
        (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) < (1 + 2 * ε) * d := by
    intro i hi
    have h0 := abs_lt.mp (hdist ⟨i, by omega⟩)
    have h1 := abs_lt.mp (hdist ⟨i + 1, hi⟩)
    simp only [Nat.cast_add, Nat.cast_one] at h1
    constructor <;> linarith
  have hmono : StrictMono x := by
    intro i j hij
    have hi := abs_lt.mp (hdist i)
    have hj := abs_lt.mp (hdist j)
    have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
    have hgap_nonneg : 0 ≤ ((j.1 : ℝ) - (i.1 : ℝ) - 2 * ε) * d :=
      mul_nonneg (by linarith) hd.le
    have hltR : (x i : ℝ) < (x j : ℝ) := by linarith
    exact_mod_cast hltR
  exact ⟨hmono, hstep⟩

/-- For `ε ≤ 1 / 2`, any `AP_k(ε)` witness `x` coincides with the unique increasing enumeration
`X.orderEmbOfFin hcard`. -/
theorem eq_orderEmbOfFin_of_isApproxArithProg {ε : ℝ} (hε : ε ≤ 1 / 2)
    {k : ℕ} {X : Finset ℕ} {x : Fin k ↪ ℕ} (hx : Finset.univ.map x = X)
    {a d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d) :
    ∀ i : Fin k,
      x i = X.orderEmbOfFin (by rw [← hx, Finset.card_map, Finset.card_fin]) i := by
  have hmono := (isApproxArithProg_strictMono_of_le_half hε hd hdist).1
  have hmem : ∀ i : Fin k, x i ∈ X := fun i ↦
    hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ i)
  have hcard : X.card = k := by rw [← hx, Finset.card_map, Finset.card_fin]
  have hfn : (⇑x : Fin k → ℕ) = X.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique (s := X) hcard hmem hmono
  intro i
  exact congrFun hfn i

/-- Containment of an `ε`-approximate arithmetic progression of length `k` inside `S`. -/
def HasApproxArithProg (ε : ℝ) (k : ℕ) (S : Finset ℕ) : Prop :=
  ∃ X ⊆ S, IsApproxArithProg ε k X

/-- Definitional equality for `HasApproxArithProg`. -/
theorem hasApproxArithProg_def (ε : ℝ) (k : ℕ) (S : Finset ℕ) :
    HasApproxArithProg ε k S = ∃ X ⊆ S, IsApproxArithProg ε k X := by rfl

/-- Characterization of `HasApproxArithProg`. -/
@[simp, grind =]
theorem hasApproxArithProg_iff {ε : ℝ} {k : ℕ} {S : Finset ℕ} :
    HasApproxArithProg ε k S ↔ ∃ X ⊆ S, IsApproxArithProg ε k X := by rfl

/-- Containment of an `AP_k(ε)` is monotone under subset inclusion. -/
theorem HasApproxArithProg.mono_subset {ε : ℝ} {k : ℕ} {S T : Finset ℕ}
    (hST : S ⊆ T) (hS : HasApproxArithProg ε k S) : HasApproxArithProg ε k T := by
  obtain ⟨X, hXS, hX⟩ := hS
  exact ⟨X, hXS.trans hST, hX⟩

/-- Containment of an `AP_k(ε)` is monotone in `ε`. -/
theorem HasApproxArithProg.mono_eps {ε₁ ε₂ : ℝ} {k : ℕ} {S : Finset ℕ}
    (hε : ε₁ ≤ ε₂) (hS : HasApproxArithProg ε₁ k S) : HasApproxArithProg ε₂ k S := by
  obtain ⟨X, hXS, hX⟩ := hS
  exact ⟨X, hXS, hX.mono_eps hε⟩

/-- Truncating progression length preserves `HasApproxArithProg`. -/
theorem HasApproxArithProg.mono_length {ε : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Finset ℕ}
    (hS : HasApproxArithProg ε k₂ S) : HasApproxArithProg ε k₁ S := by
  obtain ⟨X, hXS, x, hx, a, d, hd, hdist⟩ := hS
  let f : Fin k₁ ↪ Fin k₂ := ⟨Fin.castLE hk, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  refine ⟨Finset.univ.map (f.trans x), ?_, f.trans x, rfl, a, d, hd, fun i ↦ hdist (f i)⟩
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
  exact hXS (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ (f i)))

/-- Shifting an `AP_k(ε)` witness `x` to a contiguous index slice `{x(h), ..., x(h + b - 1)}`
produces an `AP_b(ε)`. -/
theorem isApproxArithProg_map_slice {ε : ℝ} {k h b : ℕ} (hb : h + b ≤ k) {x : Fin k ↪ ℕ}
    {a d : ℝ} (hd : 0 < d)
    (hdist : ∀ i : Fin k, |(x i : ℝ) - (a + (i.1 : ℝ) * d)| < ε * d) :
    IsApproxArithProg ε b
      (Finset.univ.map
        ⟨fun u : Fin b ↦ x ⟨h + u.1, by omega⟩, fun u v huv ↦ by
          have h' := x.injective huv
          exact Fin.ext (by have := Fin.mk.inj h'; omega)⟩) := by
  let emb : Fin b ↪ ℕ :=
    ⟨fun u : Fin b ↦ x ⟨h + u.1, by omega⟩, fun u v huv ↦ by
      have h' := x.injective huv
      exact Fin.ext (by have := Fin.mk.inj h'; omega)⟩
  refine ⟨emb, rfl, a + (h : ℝ) * d, d, hd, fun u ↦ ?_⟩
  have heq : a + (h : ℝ) * d + (u.1 : ℝ) * d = a + (((h + u.1 : ℕ) : ℝ)) * d := by
    push_cast; ring
  rw [heq]
  exact hdist ⟨h + u.1, by omega⟩

/-- When `ε ≤ 1 / 2`, intersecting an `AP_k(ε)` with a discrete interval `Finset.Icc A B`
yields an `AP_m(ε)` of length `m = (X ∩ Finset.Icc A B).card`. -/
theorem IsApproxArithProg.inter_Icc_of_le_half {ε : ℝ} (hε : ε ≤ 1 / 2) {k : ℕ}
    {X : Finset ℕ} (hX : IsApproxArithProg ε k X) (A B : ℕ) :
    IsApproxArithProg ε (X ∩ Finset.Icc A B).card (X ∩ Finset.Icc A B) := by
  classical
  set Y := X ∩ Finset.Icc A B
  by_cases hY : Y.card = 0
  · rw [hY]
    have hYe : Y = ∅ := Finset.card_eq_zero.mp hY
    rw [hYe]
    exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, by ext z; simp, 0, 1, zero_lt_one,
      fun i ↦ Fin.elim0 i⟩
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hY)
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  have hmono : StrictMono x := (isApproxArithProg_strictMono_of_le_half hε hd hdist).1
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ x i ∈ Finset.Icc A B
  have hmapI : I.image x = Y := by
    ext z
    simp only [I, Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, ← hx, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hz⟩; exact ⟨i, hz, rfl⟩
  have hcardI : I.card = Y.card := by
    rw [← hmapI, Finset.card_image_of_injective I x.injective]
  have hI_ne : I.Nonempty := by
    rw [← Finset.card_pos, hcardI]; exact Nat.pos_of_ne_zero hY
  let lo : Fin k := I.min' hI_ne
  let hi : Fin k := I.max' hI_ne
  have hmem_range : ∀ i : Fin k, i ∈ I ↔ lo.1 ≤ i.1 ∧ i.1 ≤ hi.1 := by
    intro i
    constructor
    · intro hmi
      exact ⟨Fin.le_def.mp (Finset.min'_le I i hmi), Fin.le_def.mp (Finset.le_max' I i hmi)⟩
    · rintro ⟨hlo, hhi⟩
      have hlo_mem : A ≤ x lo ∧ x lo ≤ B :=
        Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem I hI_ne)).2
      have hhi_mem : A ≤ x hi ∧ x hi ≤ B :=
        Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2
      have h1 : x lo ≤ x i := hmono.monotone (Fin.le_def.mpr hlo)
      have h2 : x i ≤ x hi := hmono.monotone (Fin.le_def.mpr hhi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hlo_le_hi : lo.1 ≤ hi.1 := Fin.le_def.mp (Finset.min'_le I hi (Finset.max'_mem I hI_ne))
  have hhi_lt : hi.1 < k := hi.2
  let embI : Fin (hi.1 + 1 - lo.1) ↪ Fin k :=
    ⟨fun u ↦ ⟨lo.1 + u.1, by omega⟩, fun u v h ↦ Fin.ext (by
      have hv : (⟨lo.1 + u.1, by omega⟩ : Fin k).1 = (⟨lo.1 + v.1, by omega⟩ : Fin k).1 :=
        congrArg Fin.val h
      dsimp only at hv
      omega)⟩
  have hI_eq_map : I = Finset.univ.map embI := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, hmem_range]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨i.1 - lo.1, by omega⟩, Fin.ext ?_⟩
      change lo.1 + (i.1 - lo.1) = i.1
      omega
    · rintro ⟨u, rfl⟩
      exact ⟨by change lo.1 ≤ lo.1 + u.1; omega, by change lo.1 + u.1 ≤ hi.1; omega⟩
  have hcard_eq : Y.card = hi.1 + 1 - lo.1 := by
    rw [← hcardI, hI_eq_map, Finset.card_map, Finset.card_fin]
  have hY_eq_slice : Y = Finset.univ.map
      ⟨fun u : Fin (hi.1 + 1 - lo.1) ↦ x ⟨lo.1 + u.1, by omega⟩,
        fun u v huv ↦ Fin.ext (by
          have hv := congrArg Fin.val (x.injective huv)
          dsimp only at hv
          omega)⟩ := by
    rw [← hmapI, hI_eq_map]
    ext z
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨embI u, ⟨u, rfl⟩, rfl⟩
  rw [hcard_eq, hY_eq_slice]
  exact isApproxArithProg_map_slice (by omega) hd hdist

/-- The empty set contains no `AP_k(ε)` when `1 ≤ k`. -/
theorem not_hasApproxArithProg_empty {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasApproxArithProg ε k (∅ : Finset ℕ) := by
  rintro ⟨X, hXS, hX⟩
  rw [Finset.subset_empty.mp hXS] at hX
  exact not_isApproxArithProg_empty hk hX

/-- Monochromatic `ε`-approximate arithmetic progression of length `k` inside `S` under an
`r`-coloring `c : ℕ → Fin r`. -/
def HasMonoApproxArithProg (ε : ℝ) (k r : ℕ) (S : Finset ℕ) (c : ℕ → Fin r) : Prop :=
  ∃ i : Fin r, ∃ X ⊆ S, IsApproxArithProg ε k X ∧ ∀ x ∈ X, c x = i

/-- Definitional equality for `HasMonoApproxArithProg`. -/
theorem hasMonoApproxArithProg_def (ε : ℝ) (k r : ℕ) (S : Finset ℕ) (c : ℕ → Fin r) :
    HasMonoApproxArithProg ε k r S c =
      ∃ i : Fin r, ∃ X ⊆ S, IsApproxArithProg ε k X ∧ ∀ x ∈ X, c x = i := by rfl

/-- Characterization of `HasMonoApproxArithProg`. -/
@[simp, grind =]
theorem hasMonoApproxArithProg_iff {ε : ℝ} {k r : ℕ} {S : Finset ℕ} {c : ℕ → Fin r} :
    HasMonoApproxArithProg ε k r S c ↔
      ∃ i : Fin r, ∃ X ⊆ S, IsApproxArithProg ε k X ∧ ∀ x ∈ X, c x = i := by rfl

/-- Upward persistence of `HasMonoApproxArithProg` under subset inclusion. -/
theorem HasMonoApproxArithProg.mono_subset {ε : ℝ} {k r : ℕ} {S T : Finset ℕ} {c : ℕ → Fin r}
    (hST : S ⊆ T) (hS : HasMonoApproxArithProg ε k r S c) :
    HasMonoApproxArithProg ε k r T c := by
  obtain ⟨i, X, hXS, hX, hc⟩ := hS
  exact ⟨i, X, hXS.trans hST, hX, hc⟩

/-- Monotonicity of `HasMonoApproxArithProg` in `ε`. -/
theorem HasMonoApproxArithProg.mono_eps {ε₁ ε₂ : ℝ} {k r : ℕ} {S : Finset ℕ} {c : ℕ → Fin r}
    (hε : ε₁ ≤ ε₂) (hS : HasMonoApproxArithProg ε₁ k r S c) :
    HasMonoApproxArithProg ε₂ k r S c := by
  obtain ⟨i, X, hXS, hX, hc⟩ := hS
  exact ⟨i, X, hXS, hX.mono_eps hε, hc⟩

/-- Shifting a colored set upward by `t` pulls back monochromatic `AP_k(ε)`s. -/
theorem HasMonoApproxArithProg.of_image_add_right {ε : ℝ} {k r : ℕ} {S : Finset ℕ}
    {c : ℕ → Fin r} (t : ℕ) (hS : HasMonoApproxArithProg ε k r (S.image (· + t)) c) :
    HasMonoApproxArithProg ε k r S (fun x ↦ c (x + t)) := by
  obtain ⟨i, Y, hYS, hY, hc⟩ := hS
  have ht : ∀ y ∈ Y, t ≤ y := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (hYS hy)
    omega
  refine ⟨i, Y.image (· - t), ?_, hY.image_sub_right ht, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨s, hs, hsy⟩ := Finset.mem_image.mp (hYS hy)
    have hEq : y - t = s := by omega
    rwa [hEq]
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    change c (y - t + t) = i
    rw [Nat.sub_add_cancel (ht y hy)]
    exact hc y hy

/-- Benchmark positive witness: `{1, 3, 6}` is an `AP_3(1/3)`. -/
theorem isApproxArithProg_one_three_six_third :
    IsApproxArithProg (1 / 3) 3 ({1, 3, 6} : Finset ℕ) := by
  let f : Fin 3 → ℕ := fun i ↦ if i = 0 then 1 else if i = 1 then 3 else 6
  have hf_inj : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let x : Fin 3 ↪ ℕ := ⟨f, hf_inj⟩
  refine ⟨x, ?_, 4 / 5, 12 / 5, by norm_num, fun i ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    change (∃ i : Fin 3, f i = z) ↔ z = 1 ∨ z = 3 ∨ z = 6
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
      · exact ⟨2, by simp [f]⟩
  · change |(f i : ℝ) - (4 / 5 + (i.1 : ℝ) * (12 / 5))| < 1 / 3 * (12 / 5)
    fin_cases i <;> simp only [f] <;> norm_num

/-- Benchmark negative witness: `{1, 3, 6}` is not an `AP_3(1/10)` (nor an exact `AP_3`). -/
theorem not_isApproxArithProg_one_three_six_tenth :
    ¬ IsApproxArithProg (1 / 10) 3 ({1, 3, 6} : Finset ℕ) := by
  rintro ⟨x, hx, a, d, hd, hdist⟩
  obtain ⟨_, hstep⟩ :=
    isApproxArithProg_strictMono_of_le_half (by norm_num) hd hdist
  have hmem : ∀ i : Fin 3, x i ∈ ({1, 3, 6} : Finset ℕ) := fun i ↦
    hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ i)
  have h1lo := (hstep 0 (by decide)).1
  have h1hi := (hstep 0 (by decide)).2
  have h2lo := (hstep 1 (by decide)).1
  have h2hi := (hstep 1 (by decide)).2
  have h0m := hmem ⟨0, by decide⟩
  have h1m := hmem ⟨1, by decide⟩
  have h2m := hmem ⟨2, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m h2m
  rcases h0m with h0 | h0 | h0 <;> rcases h1m with h1' | h1' | h1' <;>
    rcases h2m with h2' | h2' | h2' <;>
    (simp only [h0, h1', h2'] at h1lo h1hi h2lo h2hi; norm_num at h1lo h1hi h2lo h2hi; linarith)

end ApproxArithProg

section ApproxVanDerWaerden

/-- **Van der Waerden's theorem**: for all positive integers `r` and `k`, there exists `N ≥ 1`
such that any `r`-coloring of `{1, ..., N}` contains a monochromatic `AP_k`. -/
theorem vanDerWaerden_thm {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ c : {x : ℕ // x ∈ Finset.Icc 1 N} → Fin r,
        ∃ (i : Fin r) (a d : ℕ), 1 ≤ a ∧ 1 ≤ d ∧
          ∀ u < k, ∃ h : a + u * d ∈ Finset.Icc 1 N, c ⟨a + u * d, h⟩ = i := by
  refine ⟨Nat.vanDerWaerden r k, Nat.le_trans hk (Nat.le_vanDerWaerden hr k), fun c ↦ ?_⟩
  have hram :=
    Nat.isArithProgRamsey_iff_iccOne.mp (Nat.isArithProgRamsey_vanDerWaerden r k)
      (fun x ↦ c ⟨x.1, Finset.mem_Icc.mpr x.2⟩)
  obtain ⟨i, a, d, ha, hd, hu⟩ := hram
  refine ⟨i, a, d, ha, hd, fun u hlt ↦ ?_⟩
  obtain ⟨hmem, hc⟩ := hu u hlt
  exact ⟨Finset.mem_Icc.mpr hmem, hc⟩

/-- The blurred Van der Waerden arrow relation `N → (AP_k(ε))_r`: every `r`-coloring of `[N]`
contains a monochromatic `AP_k(ε)`. -/
def IsApproxArithProgRamsey (ε : ℝ) (r k N : ℕ) : Prop :=
  ∀ c : ℕ → Fin r, HasMonoApproxArithProg ε k r (Finset.Icc 1 N) c

/-- Definitional equality for `IsApproxArithProgRamsey`. -/
theorem isApproxArithProgRamsey_def (ε : ℝ) (r k N : ℕ) :
    IsApproxArithProgRamsey ε r k N =
      ∀ c : ℕ → Fin r, HasMonoApproxArithProg ε k r (Finset.Icc 1 N) c := by rfl

/-- Characterization of `IsApproxArithProgRamsey`. -/
@[simp, grind =]
theorem isApproxArithProgRamsey_iff {ε : ℝ} {r k N : ℕ} :
    IsApproxArithProgRamsey ε r k N ↔
      ∀ c : ℕ → Fin r, HasMonoApproxArithProg ε k r (Finset.Icc 1 N) c := by rfl

/-- Equivalence between colorings `ℕ → Fin r` and colorings on the restricted domain `{1, ..., N}`
when `1 ≤ r`. -/
theorem isApproxArithProgRamsey_iff_subtype {ε : ℝ} {r k N : ℕ} (hr : 1 ≤ r) :
    IsApproxArithProgRamsey ε r k N ↔
      ∀ c : {x : ℕ // x ∈ Finset.Icc 1 N} → Fin r,
        ∃ i : Fin r, ∃ X : Finset ℕ, ∃ hXN : X ⊆ Finset.Icc 1 N,
          IsApproxArithProg ε k X ∧ ∀ (x : ℕ) (hx : x ∈ X), c ⟨x, hXN hx⟩ = i := by
  classical
  constructor
  · intro h c
    let c' : ℕ → Fin r := fun n ↦
      if hn : n ∈ Finset.Icc 1 N then c ⟨n, hn⟩ else ⟨0, hr⟩
    obtain ⟨i, X, hXN, hX, hcol⟩ := h c'
    refine ⟨i, X, hXN, hX, fun x hx ↦ ?_⟩
    have hxI := hXN hx
    have hEq := hcol x hx
    change (if hn : x ∈ Finset.Icc 1 N then c ⟨x, hn⟩ else ⟨0, hr⟩) = i at hEq
    rwa [dite_eq_left_of_eq_true (eq_true hxI)] at hEq
  · intro h c
    obtain ⟨i, X, hXN, hX, hcol⟩ := h (fun x ↦ c x.1)
    exact ⟨i, X, hXN, hX, fun x hx ↦ hcol x hx⟩

/-- Upward monotonicity of `IsApproxArithProgRamsey` in `N`. -/
theorem IsApproxArithProgRamsey.mono_N {ε : ℝ} {r k M N : ℕ} (hMN : M ≤ N)
    (hM : IsApproxArithProgRamsey ε r k M) : IsApproxArithProgRamsey ε r k N := fun c ↦
  (hM c).mono_subset (Finset.Icc_subset_Icc_right hMN)

/-- Monotonicity of `IsApproxArithProgRamsey` in `ε`. -/
theorem IsApproxArithProgRamsey.mono_eps {ε₁ ε₂ : ℝ} {r k N : ℕ} (hε : ε₁ ≤ ε₂)
    (h : IsApproxArithProgRamsey ε₁ r k N) : IsApproxArithProgRamsey ε₂ r k N := fun c ↦
  (h c).mono_eps hε

/-- Classical exact Van der Waerden implies blurred Van der Waerden for every `ε > 0`. -/
theorem exists_isApproxArithProgRamsey {ε : ℝ} (hε : 0 < ε) (r k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, 1 ≤ N ∧ IsApproxArithProgRamsey ε r k N := by
  refine ⟨Nat.vanDerWaerden r k, ?_, fun c ↦ ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0
      by_contra hlt
      have heq0 : Nat.vanDerWaerden 0 k = 0 := by omega
      have hram := Nat.isArithProgRamsey_vanDerWaerden 0 k
      rw [heq0] at hram
      obtain ⟨i, _⟩ := hram Fin.elim0
      exact Fin.elim0 i
    · exact Nat.le_trans hk (Nat.le_vanDerWaerden (Nat.pos_of_ne_zero hr0) k)
  · have hram :=
      Nat.isArithProgRamsey_iff_iccOne.mp (Nat.isArithProgRamsey_vanDerWaerden r k)
        (fun x ↦ c x.1)
    obtain ⟨i, a, d, _, hd, hu⟩ := hram
    let X : Finset ℕ := (Finset.range k).image (fun u ↦ a + u * d)
    refine ⟨i, X, ?_, isApproxArithProg_of_arithProg hε hd, ?_⟩
    · intro z hz
      obtain ⟨u, hu_lt, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hmem, _⟩ := hu u (Finset.mem_range.mp hu_lt)
      exact Finset.mem_Icc.mpr hmem
    · intro z hz
      obtain ⟨u, hu_lt, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_, hc⟩ := hu u (Finset.mem_range.mp hu_lt)
      exact hc

/-- The blurred Van der Waerden number `W_ε(k, r) = min {N : N → (AP_k(ε))_r}`. -/
noncomputable def approxVanDerWaerden (ε : ℝ) (k r : ℕ) : ℕ :=
  sInf {N : ℕ | IsApproxArithProgRamsey ε r k N}

/-- Definitional equality for `approxVanDerWaerden`. -/
theorem approxVanDerWaerden_def (ε : ℝ) (k r : ℕ) :
    approxVanDerWaerden ε k r = sInf {N : ℕ | IsApproxArithProgRamsey ε r k N} := by rfl

/-- Attainment of `approxVanDerWaerden`. -/
theorem isApproxArithProgRamsey_approxVanDerWaerden {ε : ℝ} (hε : 0 < ε) (r k : ℕ)
    (hk : 1 ≤ k) :
    IsApproxArithProgRamsey ε r k (approxVanDerWaerden ε k r) :=
  let ⟨N, _, hN⟩ := exists_isApproxArithProgRamsey hε r k hk
  Nat.sInf_mem (s := {N : ℕ | IsApproxArithProgRamsey ε r k N}) ⟨N, hN⟩

/-- Upper bound criterion for `approxVanDerWaerden`. -/
theorem approxVanDerWaerden_le {ε : ℝ} {r k N : ℕ}
    (h : IsApproxArithProgRamsey ε r k N) : approxVanDerWaerden ε k r ≤ N :=
  Nat.sInf_le h

/-- Threshold equivalence for `approxVanDerWaerden`. -/
@[simp, grind =]
theorem approxVanDerWaerden_le_iff {ε : ℝ} (hε : 0 < ε) (r k N : ℕ) (hk : 1 ≤ k) :
    approxVanDerWaerden ε k r ≤ N ↔ IsApproxArithProgRamsey ε r k N :=
  ⟨fun h ↦ (isApproxArithProgRamsey_approxVanDerWaerden hε r k hk).mono_N h,
    approxVanDerWaerden_le⟩

/-- Strict lower-bound characterization for `approxVanDerWaerden`. -/
theorem lt_approxVanDerWaerden_iff {ε : ℝ} (hε : 0 < ε) (r k N : ℕ) (hk : 1 ≤ k) :
    N < approxVanDerWaerden ε k r ↔ ¬ IsApproxArithProgRamsey ε r k N := by
  rw [← not_le, approxVanDerWaerden_le_iff hε r k N hk]

/-- Lower bound `k ≤ W_ε(k, r)` whenever `1 ≤ r`, `1 ≤ k`, `0 < ε`. -/
theorem le_approxVanDerWaerden {ε : ℝ} (hε : 0 < ε) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    k ≤ approxVanDerWaerden ε k r := by
  by_contra hlt
  have hram := isApproxArithProgRamsey_approxVanDerWaerden hε r k hk
  obtain ⟨_, X, hXI, hX, _⟩ := hram (fun _ ↦ ⟨0, hr⟩)
  have hcard : X.card ≤ (Finset.Icc 1 (approxVanDerWaerden ε k r)).card :=
    Finset.card_le_card hXI
  rw [hX.card_eq, Nat.card_Icc] at hcard
  omega

/-- Monotonicity of `W_ε(k, r)` (`ε₁ ≤ ε₂ → W_{ε₂}(k, r) ≤ W_{ε₁}(k, r)`). -/
theorem approxVanDerWaerden_antitone_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (r k : ℕ) (hk : 1 ≤ k) :
    approxVanDerWaerden ε₂ k r ≤ approxVanDerWaerden ε₁ k r :=
  approxVanDerWaerden_le ((isApproxArithProgRamsey_approxVanDerWaerden hε₁ r k hk).mono_eps hε)

end ApproxVanDerWaerden

end Papers.arxiv_2102_04651
