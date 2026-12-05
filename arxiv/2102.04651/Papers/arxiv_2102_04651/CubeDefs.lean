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

public import PaperLib.Combinatorics.HypergraphRegularity.CubeSzemeredi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_04651.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate Cubes, Extremal Cube-Free Numbers, and Density Benchmarks

This module defines the Euclidean $L^2$ lattice embedding, $\varepsilon$-approximate cubes
$C_\varepsilon(m, k)$, and extremal cube-free numbers $f(N, m, k)$ and $f_\varepsilon(N, m, k)$ of
Rödl and Sales, *A blurred view of Van der Waerden type theorems* (`arXiv:2102.04651`,
`arXiv:2102.04651v2`), under standard Lean axioms. It establishes coordinate-projection and shift
invariance, benchmark witnesses on perturbed $2 \times 2$ squares, and the classical Szemerédi and
Furstenberg–Katznelson theorems recalled in the Introduction.

## Main declarations

* `Papers.«arxiv-2102.04651».natVecToEuclidean`,
  `Papers.«arxiv-2102.04651».IsApproxCube`,
  `Papers.«arxiv-2102.04651».HasApproxCube`: Euclidean $L^2$ lattice embedding and
  $\varepsilon$-approximate cubes $C_\varepsilon(m, k)$.
* `Papers.«arxiv-2102.04651».isApproxCube_perturbedSquare_fifth`,
  `Papers.«arxiv-2102.04651».not_hasHomotheticCube_perturbedSquare`: benchmark $2$-dimensional
  perturbed-square witnesses.
* `Papers.«arxiv-2102.04651».cubeFreeNumber`,
  `Papers.«arxiv-2102.04651».approxCubeFreeNumber`: extremal cube-free numbers $f(N, m, k)$ and
  $f_\varepsilon(N, m, k)$.
* `Papers.«arxiv-2102.04651».szemeredi_thm`,
  `Papers.«arxiv-2102.04651».furstenberg_katznelson_thm`: classical Szemerédi and
  Furstenberg–Katznelson theorems recalled in the Introduction.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 1
(`\label{sec:intro}`):
* `\label{th:szemeredi}`: `Papers.«arxiv-2102.04651».szemeredi_thm`.
* `\label{th:furstenberg}`: `Papers.«arxiv-2102.04651».furstenberg_katznelson_thm`.
* `\label{def:cube}` and lines 280–296:
  `Papers.«arxiv-2102.04651».IsApproxCube`,
  `Papers.«arxiv-2102.04651».HasApproxCube`,
  `Papers.«arxiv-2102.04651».cubeFreeNumber`,
  `Papers.«arxiv-2102.04651».approxCubeFreeNumber`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section ApproxCube

/-- Canonical embedding of an $m$-dimensional lattice point into Euclidean space
`EuclideanSpace ℝ (Fin m)`. -/
def natVecToEuclidean {m : ℕ} (u : Fin m → ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (u j : ℝ)

/-- Definitional equality for `natVecToEuclidean`. -/
theorem natVecToEuclidean_def {m : ℕ} (u : Fin m → ℕ) :
    natVecToEuclidean u = WithLp.toLp 2 fun j ↦ (u j : ℝ) := by rfl

/-- Coordinate evaluation of `natVecToEuclidean`. -/
@[simp, grind =]
theorem natVecToEuclidean_apply {m : ℕ} (u : Fin m → ℕ) (j : Fin m) :
    natVecToEuclidean u j = (u j : ℝ) := by rfl

/-- `natVecToEuclidean` is injective. -/
theorem natVecToEuclidean_injective (m : ℕ) : Function.Injective (@natVecToEuclidean m) := by
  intro u v h
  ext j
  have hj : (u j : ℝ) = (v j : ℝ) := by
    simpa only [natVecToEuclidean_apply] using congrFun (congrArg WithLp.ofLp h) j
  exact Nat.cast_injective hj

/-- Coordinate deviation of an $m$-dimensional lattice point from `a + d * v` is bounded by the
Euclidean $L^2$ norm. -/
theorem abs_apply_sub_le_norm_sub_natVecToEuclidean {m : ℕ} (x v : Fin m → ℕ)
    (a : EuclideanSpace ℝ (Fin m)) (d : ℝ) (j : Fin m) :
    |(x j : ℝ) - (a j + d * (v j : ℝ))| ≤
      ‖natVecToEuclidean x - (a + d • natVecToEuclidean v)‖ := by
  have hcoord :
      (x j : ℝ) - (a j + d * (v j : ℝ)) =
        (natVecToEuclidean x - (a + d • natVecToEuclidean v)) j := by
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      natVecToEuclidean_apply]
  rw [hcoord, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ j

/-- A finite set `X ⊆ ℕ^m` is an `ε`-approximate cube `C_ε(m, k)` if `X` is indexed injectively
by `{0, ..., k - 1}^m` and there exist `a : EuclideanSpace ℝ (Fin m)` and `d > 0` such that
`‖x_v - (a + d • v)‖ < ε * d` for all `v : Fin m → Fin k`. -/
def IsApproxCube (ε : ℝ) (m k : ℕ) (X : Finset (Fin m → ℕ)) : Prop :=
  ∃ x : (Fin m → Fin k) ↪ (Fin m → ℕ),
    Finset.univ.map x = X ∧
      ∃ (a : EuclideanSpace ℝ (Fin m)) (d : ℝ), 0 < d ∧
        ∀ v : Fin m → Fin k,
          ‖natVecToEuclidean (x v) - (a + d • natVecToEuclidean fun j ↦ (v j).1)‖ < ε * d

/-- Definitional equality for `IsApproxCube`. -/
theorem isApproxCube_def (ε : ℝ) (m k : ℕ) (X : Finset (Fin m → ℕ)) :
    IsApproxCube ε m k X =
      (∃ x : (Fin m → Fin k) ↪ (Fin m → ℕ),
        Finset.univ.map x = X ∧
          ∃ (a : EuclideanSpace ℝ (Fin m)) (d : ℝ), 0 < d ∧
            ∀ v : Fin m → Fin k,
              ‖natVecToEuclidean (x v) -
                (a + d • natVecToEuclidean fun j ↦ (v j).1)‖ < ε * d) :=
  by rfl

/-- Characterization of `IsApproxCube`. -/
@[simp, grind =]
theorem isApproxCube_iff {ε : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)} :
    IsApproxCube ε m k X ↔
      ∃ x : (Fin m → Fin k) ↪ (Fin m → ℕ),
        Finset.univ.map x = X ∧
          ∃ (a : EuclideanSpace ℝ (Fin m)) (d : ℝ), 0 < d ∧
            ∀ v : Fin m → Fin k,
              ‖natVecToEuclidean (x v) -
                (a + d • natVecToEuclidean fun j ↦ (v j).1)‖ < ε * d :=
  by rfl

/-- Any `C_ε(m, k)` has cardinality `k ^ m`. -/
theorem IsApproxCube.card_eq {ε : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)}
    (hX : IsApproxCube ε m k X) : X.card = k ^ m := by
  obtain ⟨x, hx, _⟩ := hX
  rw [← hx, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Any `C_ε(m, k)` with `1 ≤ k` requires `0 < ε`. -/
theorem IsApproxCube.pos_eps {ε : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)}
    (hk : 1 ≤ k) (hX : IsApproxCube ε m k X) : 0 < ε := by
  obtain ⟨x, _, a, d, hd, hdist⟩ := hX
  have h0 := hdist fun _ ↦ ⟨0, hk⟩
  have hpos : (0 : ℝ) < ε * d := lt_of_le_of_lt (norm_nonneg _) h0
  exact pos_of_mul_pos_left hpos hd.le

/-- Monotonicity of `IsApproxCube` in `ε`. -/
theorem IsApproxCube.mono_eps {ε₁ ε₂ : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)}
    (hε : ε₁ ≤ ε₂) (hX : IsApproxCube ε₁ m k X) : IsApproxCube ε₂ m k X := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  exact ⟨x, hx, a, d, hd, fun v ↦ lt_of_lt_of_le (hdist v) (mul_le_mul_of_nonneg_right hε hd.le)⟩

/-- Upward vector shift preserves `IsApproxCube`. -/
theorem IsApproxCube.image_add_right {ε : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)}
    (c : Fin m → ℕ) (hX : IsApproxCube ε m k X) :
    IsApproxCube ε m k (X.image (fun y j ↦ y j + c j)) := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  let f : (Fin m → ℕ) ↪ (Fin m → ℕ) :=
    ⟨fun y j ↦ y j + c j, fun u v h ↦ funext fun j ↦ by
      have hj := congrFun h j
      dsimp only at hj
      omega⟩
  refine ⟨x.trans f, ?_, a + natVecToEuclidean c, d, hd, fun v ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, ← hx]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨x w, ⟨w, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩
  · have hdiff :
        natVecToEuclidean (x.trans f v) -
            (a + natVecToEuclidean c + d • natVecToEuclidean fun j ↦ (v j).1) =
          natVecToEuclidean (x v) - (a + d • natVecToEuclidean fun j ↦ (v j).1) := by
      ext j
      change ((x v j + c j : ℕ) : ℝ) - (a j + (c j : ℝ) + d * ((v j).1 : ℝ)) =
        (x v j : ℝ) - (a j + d * ((v j).1 : ℝ))
      push_cast
      ring
    rw [hdiff]
    exact hdist v

/-- Shifting `X` by an integer vector `u : Fin m → ℤ` (within the nonnegative orthant via
`Int.toNat`) preserves `IsApproxCube`. -/
theorem IsApproxCube.image_translate_int {ε : ℝ} {m k : ℕ} {X : Finset (Fin m → ℕ)}
    (u : Fin m → ℤ) (hu : ∀ y ∈ X, ∀ j : Fin m, 0 ≤ (y j : ℤ) + u j)
    (hX : IsApproxCube ε m k X) :
    IsApproxCube ε m k (X.image (fun y j ↦ Int.toNat ((y j : ℤ) + u j))) := by
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  have hx_mem : ∀ v : Fin m → Fin k, x v ∈ X := fun v ↦
    hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ v)
  let x' : (Fin m → Fin k) ↪ (Fin m → ℕ) :=
    ⟨fun v j ↦ Int.toNat ((x v j : ℤ) + u j), fun v₁ v₂ h ↦ by
      apply x.injective
      ext j
      have hj := congrFun h j
      dsimp only at hj
      have h1 := hu (x v₁) (hx_mem v₁) j
      have h2 := hu (x v₂) (hx_mem v₂) j
      omega⟩
  let uE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ (u j : ℝ)
  refine ⟨x', ?_, a + uE, d, hd, fun v ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, ← hx]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨x v, ⟨v, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
  · have hdiff :
        natVecToEuclidean (x' v) - (a + uE + d • natVecToEuclidean fun j ↦ (v j).1) =
          natVecToEuclidean (x v) - (a + d • natVecToEuclidean fun j ↦ (v j).1) := by
      ext j
      have hv_nn : 0 ≤ (x v j : ℤ) + u j := hu (x v) (hx_mem v) j
      have hcast :
          ((Int.toNat ((x v j : ℤ) + u j) : ℕ) : ℝ) = (x v j : ℝ) + (u j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hv_nn
      change ((Int.toNat ((x v j : ℤ) + u j) : ℕ) : ℝ) -
            (a j + (u j : ℝ) + d * ((v j).1 : ℝ)) =
          (x v j : ℝ) - (a j + d * ((v j).1 : ℝ))
      rw [hcast]
      ring
    rw [hdiff]
    exact hdist v

/-- Projecting an `ε`-approximate cube (`ε ≤ 1 / 2`) along coordinate `j₀` yields an `AP_k(ε)` in
that coordinate. -/
theorem IsApproxCube.proj_line_isApproxArithProg {ε : ℝ} (hε : ε ≤ 1 / 2) {m k : ℕ}
    {X : Finset (Fin m → ℕ)} (hX : IsApproxCube ε m k X) (j₀ : Fin m)
    {A : Finset ℕ} (hA : ∀ y ∈ X, y j₀ ∈ A) :
    HasApproxArithProg ε k A := by
  classical
  rw [hasApproxArithProg_iff]
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨∅, Finset.empty_subset A, isApproxArithProg_iff.mpr
      ⟨⟨Fin.elim0, fun i _ _ ↦ Fin.elim0 i⟩, by ext z; simp, 0, 1, zero_lt_one,
        fun i ↦ Fin.elim0 i⟩⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  obtain ⟨x, hx, a, d, hd, hdist⟩ := hX
  let v : Fin k → (Fin m → Fin k) := fun t j ↦ if j = j₀ then t else ⟨0, hk⟩
  have hbound : ∀ t : Fin k, |(x (v t) j₀ : ℝ) - (a j₀ + (t.1 : ℝ) * d)| < ε * d := by
    intro t
    have h1 := abs_apply_sub_le_norm_sub_natVecToEuclidean (x (v t)) (fun j ↦ (v t j).1) a d j₀
    have hvj : (v t j₀).1 = t.1 := by simp [v]
    rw [hvj, mul_comm d (t.1 : ℝ)] at h1
    exact lt_of_le_of_lt h1 (hdist (v t))
  have hmono : StrictMono (fun t : Fin k ↦ x (v t) j₀) := by
    intro t₁ t₂ ht
    have h0 := abs_lt.mp (hbound t₁)
    have h1 := abs_lt.mp (hbound t₂)
    have hlt_real : (t₁.1 : ℝ) + 1 ≤ (t₂.1 : ℝ) := by exact_mod_cast ht
    have hgap_nonneg : 0 ≤ ((t₂.1 : ℝ) - (t₁.1 : ℝ) - 2 * ε) * d :=
      mul_nonneg (by linarith) hd.le
    have hltR : (x (v t₁) j₀ : ℝ) < (x (v t₂) j₀ : ℝ) := by linarith
    exact_mod_cast hltR
  let emb : Fin k ↪ ℕ := ⟨fun t ↦ x (v t) j₀, hmono.injective⟩
  refine ⟨Finset.univ.map emb, ?_, isApproxArithProg_iff.mpr ⟨emb, rfl, a j₀, d, hd, ?_⟩⟩
  · intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hz
    exact hA (x (v t)) (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ (v t)))
  · intro i
    exact hbound i

/-- Containment of an `ε`-approximate cube `C_ε(m, k)` inside `S ⊆ ℕ^m`. -/
def HasApproxCube (ε : ℝ) (m k : ℕ) (S : Finset (Fin m → ℕ)) : Prop :=
  ∃ X ⊆ S, IsApproxCube ε m k X

/-- Definitional equality for `HasApproxCube`. -/
theorem hasApproxCube_def (ε : ℝ) (m k : ℕ) (S : Finset (Fin m → ℕ)) :
    HasApproxCube ε m k S = ∃ X ⊆ S, IsApproxCube ε m k X := by rfl

/-- Characterization of `HasApproxCube`. -/
@[simp, grind =]
theorem hasApproxCube_iff {ε : ℝ} {m k : ℕ} {S : Finset (Fin m → ℕ)} :
    HasApproxCube ε m k S ↔ ∃ X ⊆ S, IsApproxCube ε m k X := by rfl

/-- Upward persistence of `HasApproxCube` under subset inclusion. -/
theorem HasApproxCube.mono_subset {ε : ℝ} {m k : ℕ} {S T : Finset (Fin m → ℕ)}
    (hST : S ⊆ T) (hS : HasApproxCube ε m k S) : HasApproxCube ε m k T := by
  obtain ⟨X, hXS, hX⟩ := hS
  exact ⟨X, hXS.trans hST, hX⟩

/-- Monotonicity of `HasApproxCube` in `ε`. -/
theorem HasApproxCube.mono_eps {ε₁ ε₂ : ℝ} {m k : ℕ} {S : Finset (Fin m → ℕ)}
    (hε : ε₁ ≤ ε₂) (hS : HasApproxCube ε₁ m k S) : HasApproxCube ε₂ m k S := by
  obtain ⟨X, hXS, hX⟩ := hS
  exact ⟨X, hXS, hX.mono_eps hε⟩

/-- Truncating side length preserves `HasApproxCube`. -/
theorem HasApproxCube.mono_side {ε : ℝ} {m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {S : Finset (Fin m → ℕ)} (hS : HasApproxCube ε m k₂ S) : HasApproxCube ε m k₁ S := by
  obtain ⟨X, hXS, x, hx, a, d, hd, hdist⟩ := hS
  let f : (Fin m → Fin k₁) ↪ (Fin m → Fin k₂) :=
    ⟨fun v j ↦ Fin.castLE hk (v j), fun v₁ v₂ h ↦ funext fun j ↦
      Fin.ext (Fin.mk.inj (congrFun h j))⟩
  refine ⟨Finset.univ.map (f.trans x), ?_, f.trans x, rfl, a, d, hd, fun v ↦ ?_⟩
  · intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hz
    exact hXS (hx ▸ Finset.mem_map_of_mem x (Finset.mem_univ (f v)))
  · exact hdist (f v)

/-- Every exact homothetic cube `C(m, k)` inside `S` yields a `C_ε(m, k)` for any `ε > 0`. -/
theorem HasApproxCube.of_hasHomotheticCube {ε : ℝ} (hε : 0 < ε) {m k : ℕ}
    {S : Finset (Fin m → ℕ)} (hS : S.HasHomotheticCube m k) : HasApproxCube ε m k S := by
  obtain ⟨a, Δ, hΔ, hv⟩ := hS
  let x : (Fin m → Fin k) ↪ (Fin m → ℕ) :=
    ⟨fun v j ↦ a j + Δ * (v j).1, fun v₁ v₂ h ↦ funext fun j ↦ by
      have hj := congrFun h j
      dsimp only at hj
      have hmul : (v₁ j).1 = (v₂ j).1 := by nlinarith
      exact Fin.ext hmul⟩
  refine ⟨Finset.univ.map x, ?_, x, rfl, natVecToEuclidean a, (Δ : ℝ), by positivity, fun v ↦ ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact hv w
  · have hzero :
        natVecToEuclidean (x v) -
            (natVecToEuclidean a + (Δ : ℝ) • natVecToEuclidean fun j ↦ (v j).1) = 0 := by
      ext j
      change ((a j + Δ * (v j).1 : ℕ) : ℝ) - ((a j : ℝ) + (Δ : ℝ) * ((v j).1 : ℝ)) = 0
      push_cast
      ring
    rw [hzero, norm_zero]
    positivity

/-- The empty finset contains no `C_ε(m, k)` whenever `1 ≤ k`. -/
theorem not_hasApproxCube_empty {ε : ℝ} {m k : ℕ} (hk : 1 ≤ k) :
    ¬ HasApproxCube ε m k (∅ : Finset (Fin m → ℕ)) := by
  rintro ⟨X, hXS, x, hx, _⟩
  rw [Finset.subset_empty.mp hXS] at hx
  have hmem : x (fun _ ↦ ⟨0, hk⟩) ∈ (∅ : Finset (Fin m → ℕ)) := by
    rw [← hx]
    exact Finset.mem_map_of_mem x (Finset.mem_univ _)
  exact Finset.notMem_empty _ hmem

/-- For `ε > 0`, the box `[k]^m` contains a `C_ε(m, k)`. -/
theorem hasApproxCube_boxFinset {ε : ℝ} (hε : 0 < ε) (m k : ℕ) :
    HasApproxCube ε m k (boxFinset m k) := by
  rw [boxFinset_def]
  exact HasApproxCube.of_hasHomotheticCube hε (Finset.hasHomotheticCube_full_box m k)

/-- Benchmark 2D positive witness: `{(1,1), (5,1), (1,5), (6,6)}` is an approximate $2 \times 2$
cube at $\varepsilon = 1/5$ even though it is not an exact homothetic cube. -/
theorem isApproxCube_perturbedSquare_fifth :
    IsApproxCube (1 / 5) 2 2
      ({(fun _ : Fin 2 ↦ (1 : ℕ)),
        (fun j : Fin 2 ↦ if j = 0 then 5 else 1),
        (fun j : Fin 2 ↦ if j = 0 then 1 else 5),
        (fun _ : Fin 2 ↦ (6 : ℕ))} : Finset (Fin 2 → ℕ)) := by
  let p11 : Fin 2 → ℕ := fun _ ↦ 1
  let p51 : Fin 2 → ℕ := fun j ↦ if j = 0 then 5 else 1
  let p15 : Fin 2 → ℕ := fun j ↦ if j = 0 then 1 else 5
  let p66 : Fin 2 → ℕ := fun _ ↦ 6
  let f : (Fin 2 → Fin 2) → (Fin 2 → ℕ) := fun v ↦
    if v 0 = 0 then (if v 1 = 0 then p11 else p15)
    else (if v 1 = 0 then p51 else p66)
  have hf_inj : Function.Injective f := by
    intro v w h
    have hc0 := congrFun h 0
    have hc1 := congrFun h 1
    dsimp only [f, p11, p51, p15, p66] at hc0 hc1
    ext j
    fin_cases j <;> by_cases hv0 : v 0 = 0 <;> by_cases hv1 : v 1 = 0 <;>
      by_cases hw0 : w 0 = 0 <;> by_cases hw1 : w 1 = 0 <;> simp_all <;> omega
  refine ⟨⟨f, hf_inj⟩, ?_, WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)), 9 / 2, by norm_num, fun v ↦ ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    change (∃ w : Fin 2 → Fin 2, f w = z) ↔ z = p11 ∨ z = p51 ∨ z = p15 ∨ z = p66
    constructor
    · rintro ⟨w, rfl⟩
      by_cases hw0 : w 0 = 0 <;> by_cases hw1 : w 1 = 0 <;> simp [f, hw0, hw1]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨fun _ ↦ 0, by simp [f]⟩
      · exact ⟨fun j ↦ if j = 0 then 1 else 0, by simp [f]⟩
      · exact ⟨fun j ↦ if j = 0 then 0 else 1, by simp [f]⟩
      · exact ⟨fun _ ↦ 1, by simp [f]⟩
  · have hlt :
        ‖natVecToEuclidean (f v) -
            (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) +
              (9 / 2 : ℝ) • natVecToEuclidean fun j ↦ (v j).1)‖ ^ 2 <
          ((1 / 5 : ℝ) * (9 / 2 : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        natVecToEuclidean_apply, Real.norm_eq_abs, sq_abs]
      by_cases hv0 : v 0 = 0 <;> by_cases hv1 : v 1 = 0
      · simp [f, hv0, hv1, p11]
      · have hv1' : v 1 = 1 := by omega
        simp [f, hv0, p15, hv1']; norm_num
      · have hv0' : v 0 = 1 := by omega
        simp [f, hv1, p51, hv0']; norm_num
      · have hv0' : v 0 = 1 := by omega
        have hv1' : v 1 = 1 := by omega
        simp [f, p66, hv0', hv1']; norm_num
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hsqrt

/-- Benchmark 2D negative witness: the perturbed square `{(1,1), (5,1), (1,5), (6,6)}` is not an
exact homothetic cube `C(2, 2)`. -/
theorem not_hasHomotheticCube_perturbedSquare :
    ¬ ({(fun _ : Fin 2 ↦ (1 : ℕ)),
        (fun j : Fin 2 ↦ if j = 0 then 5 else 1),
        (fun j : Fin 2 ↦ if j = 0 then 1 else 5),
        (fun _ : Fin 2 ↦ (6 : ℕ))} : Finset (Fin 2 → ℕ)).HasHomotheticCube 2 2 := by
  rintro ⟨a, Δ, hΔ, hv⟩
  have hcheck : ∀ f : Fin 2 → ℕ,
      f ∈ ({(fun _ : Fin 2 ↦ (1 : ℕ)),
        (fun j : Fin 2 ↦ if j = 0 then 5 else 1),
        (fun j : Fin 2 ↦ if j = 0 then 1 else 5),
        (fun _ : Fin 2 ↦ (6 : ℕ))} : Finset (Fin 2 → ℕ)) →
      (f 0 = 1 ∧ f 1 = 1) ∨ (f 0 = 5 ∧ f 1 = 1) ∨
        (f 0 = 1 ∧ f 1 = 5) ∨ (f 0 = 6 ∧ f 1 = 6) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  have c00 := hcheck _ (hv fun _ ↦ 0)
  have c10 := hcheck _ (hv fun j ↦ if j = 0 then 1 else 0)
  have c01 := hcheck _ (hv fun j ↦ if j = 1 then 1 else 0)
  have c11 := hcheck _ (hv fun _ ↦ 1)
  change (a 0 + Δ * 0 = 1 ∧ a 1 + Δ * 0 = 1) ∨ (a 0 + Δ * 0 = 5 ∧ a 1 + Δ * 0 = 1) ∨
      (a 0 + Δ * 0 = 1 ∧ a 1 + Δ * 0 = 5) ∨ (a 0 + Δ * 0 = 6 ∧ a 1 + Δ * 0 = 6) at c00
  change (a 0 + Δ * 1 = 1 ∧ a 1 + Δ * 0 = 1) ∨ (a 0 + Δ * 1 = 5 ∧ a 1 + Δ * 0 = 1) ∨
      (a 0 + Δ * 1 = 1 ∧ a 1 + Δ * 0 = 5) ∨ (a 0 + Δ * 1 = 6 ∧ a 1 + Δ * 0 = 6) at c10
  change (a 0 + Δ * 0 = 1 ∧ a 1 + Δ * 1 = 1) ∨ (a 0 + Δ * 0 = 5 ∧ a 1 + Δ * 1 = 1) ∨
      (a 0 + Δ * 0 = 1 ∧ a 1 + Δ * 1 = 5) ∨ (a 0 + Δ * 0 = 6 ∧ a 1 + Δ * 1 = 6) at c01
  change (a 0 + Δ * 1 = 1 ∧ a 1 + Δ * 1 = 1) ∨ (a 0 + Δ * 1 = 5 ∧ a 1 + Δ * 1 = 1) ∨
      (a 0 + Δ * 1 = 1 ∧ a 1 + Δ * 1 = 5) ∨ (a 0 + Δ * 1 = 6 ∧ a 1 + Δ * 1 = 6) at c11
  omega

end ApproxCube

section IntroductionDensityClassical

/-- **Szemerédi's theorem**: for any `α > 0` and integer `k ≥ 1`, there exists `N₀ ≥ 1` such that
every `S ⊆ {1, ..., N}` with `|S| ≥ α N` for `N ≥ N₀` contains an `AP_k`. -/
theorem szemeredi_thm {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → α * (N : ℝ) ≤ (S.card : ℝ) →
        ∃ a d : ℕ, 1 ≤ d ∧ ∀ u < k, a + u * d ∈ S :=
  Nat.szemeredi_arithProg_of_cube hk hα

/-- **Furstenberg–Katznelson cube theorem**: for any `α > 0` and integers `k ≥ 1`, `m ≥ 1`, there
exists `N₀ ≥ 1` such that every `S ⊆ [N]^m` with `|S| ≥ α N^m` for `N ≥ N₀` contains a
homothetic cube `C(m, k)`. -/
theorem furstenberg_katznelson_thm {α : ℝ} (hα : 0 < α) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : Finset (Fin m → ℕ), S ⊆ boxFinset m N → α * (N : ℝ) ^ m ≤ (S.card : ℝ) →
        S.HasHomotheticCube m k := by
  simpa only [boxFinset_def] using Finset.furstenberg_katznelson_cube hm hk hα

end IntroductionDensityClassical

section CubeFreeNumbers

/-- The extremal cube-free number `f(N, m, k)`: maximum size of a subset `A ⊆ [N]^m` containing
no homothetic cube `C(m, k)`. -/
noncomputable def cubeFreeNumber (N m k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
    ¬ A.HasHomotheticCube m k}

/-- Definitional equality for `cubeFreeNumber`. -/
theorem cubeFreeNumber_def (N m k : ℕ) :
    cubeFreeNumber N m k =
      sSup {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
        ¬ A.HasHomotheticCube m k} := by rfl

private theorem bddAbove_cubeFreeSet (N m k : ℕ) :
    BddAbove {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
      ¬ A.HasHomotheticCube m k} := by
  refine ⟨N ^ m, fun n ⟨A, hA, hcard, _⟩ ↦ ?_⟩
  rw [← hcard, ← card_boxFinset m N]
  exact Finset.card_le_card hA

/-- Upper bound `f(N, m, k) ≤ N ^ m` when `1 ≤ k`. -/
theorem cubeFreeNumber_le {N m k : ℕ} (hk : 1 ≤ k) : cubeFreeNumber N m k ≤ N ^ m := by
  exact csSup_le
    ⟨0, ⟨∅, Finset.empty_subset _, Finset.card_empty, Finset.hasHomotheticCube_empty hk⟩⟩
    fun _ ⟨_, hA, hcard, _⟩ ↦ by
      rw [← hcard, ← card_boxFinset m N]
      exact Finset.card_le_card hA

/-- Any `C(m, k)`-free subset `A ⊆ [N]^m` satisfies `A.card ≤ f(N, m, k)`. -/
theorem le_cubeFreeNumber {N m k : ℕ} {A : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hfree : ¬ A.HasHomotheticCube m k) :
    A.card ≤ cubeFreeNumber N m k := by
  exact le_csSup (bddAbove_cubeFreeSet N m k) ⟨A, hA, rfl, hfree⟩

/-- Every subset `A ⊆ [N]^m` with `f(N, m, k) < A.card` contains a `C(m, k)`. -/
theorem hasHomotheticCube_of_cubeFreeNumber_lt {N m k : ℕ} {A : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hlt : cubeFreeNumber N m k < A.card) :
    A.HasHomotheticCube m k := by
  by_contra hfree
  exact absurd (le_cubeFreeNumber hA hfree) (not_le_of_gt hlt)

/-- Attainment of `f(N, m, k)` for `1 ≤ k`. -/
theorem exists_subset_cubeFreeNumber (N m k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = cubeFreeNumber N m k ∧
      ¬ A.HasHomotheticCube m k := by
  have hmem :
      cubeFreeNumber N m k ∈ {n : ℕ | ∃ A : Finset (Fin m → ℕ),
        A ⊆ boxFinset m N ∧ A.card = n ∧ ¬ A.HasHomotheticCube m k} :=
    Nat.sSup_mem
      ⟨0, ⟨∅, Finset.empty_subset _, Finset.card_empty, Finset.hasHomotheticCube_empty hk⟩⟩
      (bddAbove_cubeFreeSet N m k)
  exact hmem

/-- The extremal `ε`-approximate cube-free number `f_ε(N, m, k)`: maximum size of a subset
`A ⊆ [N]^m` containing no `C_ε(m, k)`. -/
noncomputable def approxCubeFreeNumber (ε : ℝ) (N m k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
    ¬ HasApproxCube ε m k A}

/-- Definitional equality for `approxCubeFreeNumber`. -/
theorem approxCubeFreeNumber_def (ε : ℝ) (N m k : ℕ) :
    approxCubeFreeNumber ε N m k =
      sSup {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
        ¬ HasApproxCube ε m k A} := by rfl

private theorem bddAbove_approxCubeFreeSet (ε : ℝ) (N m k : ℕ) :
    BddAbove {n : ℕ | ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧ A.card = n ∧
      ¬ HasApproxCube ε m k A} := by
  refine ⟨N ^ m, fun n ⟨A, hA, hcard, _⟩ ↦ ?_⟩
  rw [← hcard, ← card_boxFinset m N]
  exact Finset.card_le_card hA

/-- Upper bound `f_ε(N, m, k) ≤ N ^ m` when `1 ≤ k`. -/
theorem approxCubeFreeNumber_le (ε : ℝ) (N m k : ℕ) (hk : 1 ≤ k) :
    approxCubeFreeNumber ε N m k ≤ N ^ m := by
  exact csSup_le
    ⟨0, ⟨∅, Finset.empty_subset _, Finset.card_empty, not_hasApproxCube_empty hk⟩⟩
    fun _ ⟨_, hA, hcard, _⟩ ↦ by
      rw [← hcard, ← card_boxFinset m N]
      exact Finset.card_le_card hA

/-- Any `C_ε(m, k)`-free subset `A ⊆ [N]^m` satisfies `A.card ≤ f_ε(N, m, k)`. -/
theorem le_approxCubeFreeNumber {ε : ℝ} {N m k : ℕ} {A : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hfree : ¬ HasApproxCube ε m k A) :
    A.card ≤ approxCubeFreeNumber ε N m k := by
  exact le_csSup (bddAbove_approxCubeFreeSet ε N m k) ⟨A, hA, rfl, hfree⟩

/-- Every subset `A ⊆ [N]^m` with `f_ε(N, m, k) < A.card` contains a `C_ε(m, k)`. -/
theorem hasApproxCube_of_approxCubeFreeNumber_lt {ε : ℝ} {N m k : ℕ} {A : Finset (Fin m → ℕ)}
    (hA : A ⊆ boxFinset m N) (hlt : approxCubeFreeNumber ε N m k < A.card) :
    HasApproxCube ε m k A := by
  by_contra hfree
  exact absurd (le_approxCubeFreeNumber hA hfree) (not_le_of_gt hlt)

/-- Attainment of `f_ε(N, m, k)` for `1 ≤ k`. -/
theorem exists_subset_approxCubeFreeNumber (ε : ℝ) (N m k : ℕ) (hk : 1 ≤ k) :
    ∃ A : Finset (Fin m → ℕ), A ⊆ boxFinset m N ∧
      A.card = approxCubeFreeNumber ε N m k ∧ ¬ HasApproxCube ε m k A := by
  have hmem :
      approxCubeFreeNumber ε N m k ∈ {n : ℕ | ∃ A : Finset (Fin m → ℕ),
        A ⊆ boxFinset m N ∧ A.card = n ∧ ¬ HasApproxCube ε m k A} :=
    Nat.sSup_mem
      ⟨0, ⟨∅, Finset.empty_subset _, Finset.card_empty, not_hasApproxCube_empty hk⟩⟩
      (bddAbove_approxCubeFreeSet ε N m k)
  exact hmem

/-- Comparison `f_ε(N, m, k) ≤ f(N, m, k)` for any `ε > 0` and `1 ≤ k`. -/
theorem approxCubeFreeNumber_le_cubeFreeNumber {ε : ℝ} (hε : 0 < ε) (N m k : ℕ) (hk : 1 ≤ k) :
    approxCubeFreeNumber ε N m k ≤ cubeFreeNumber N m k := by
  obtain ⟨A, hA, hcard, hfree⟩ := exists_subset_approxCubeFreeNumber ε N m k hk
  rw [← hcard]
  exact le_cubeFreeNumber hA fun hhom ↦ hfree (HasApproxCube.of_hasHomotheticCube hε hhom)

/-- Antitonicity `f_{ε₂}(N, m, k) ≤ f_{ε₁}(N, m, k)` when `ε₁ ≤ ε₂` and `1 ≤ k`. -/
theorem approxCubeFreeNumber_antitone_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (N m k : ℕ) (hk : 1 ≤ k) :
    approxCubeFreeNumber ε₂ N m k ≤ approxCubeFreeNumber ε₁ N m k := by
  obtain ⟨A, hA, hcard, hfree⟩ := exists_subset_approxCubeFreeNumber ε₂ N m k hk
  rw [← hcard]
  exact le_approxCubeFreeNumber hA fun h1 ↦ hfree (h1.mono_eps hε)

end CubeFreeNumbers

end Papers.arxiv_2102_04651
