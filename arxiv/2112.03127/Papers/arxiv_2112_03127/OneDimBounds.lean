module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers
public import Papers.arxiv_2112_03127.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# One-Dimensional Schur Bounds, Diagonal Invariance, and Dimension Monotonicity

This module formalizes the classical Schur and multicolor Ramsey foundations, quantitative
one-dimensional `k`-variable Schur bounds, diagonal invariance, and coordinate-duplication
dimension monotonicity from Sections 1 and 2 of Vishal Balaji, Andrew Lott, and Alex Rice,
*Schur's Theorem in Integer Lattices* (`SchurLatticeREVISED2.tex`):

1. **Classical Schur and multicolor Ramsey theorems**: `exists_schur_ramsey_interval` proves
   Schur's theorem on `[N]`, and `exists_pos_isEdgeRamsey_completeGraph`,
   `isLeast_pos_multicolorCliqueRamsey`, and `two_le_multicolorCliqueRamsey` link Ramsey's
   theorem to `SimpleGraph.multicolorCliqueRamsey`.
2. **Quantitative `k`-variable Schur theorem and `k = 1` boundary analysis**:
   `not_one_dim_schur_at_k_eq_one` and `not_isLatticeSchurRamsey_at_k_eq_one` refute the
   unrestricted `k = 1` case of Theorem 1.4, while
   `exists_mono_schur_icc_of_ramsey_sub_one_le` and
   `isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le` establish `S(r,k) ≤ R_r(k) - 1` for
   every `2 ≤ k`.
3. **Generalized Schur numbers and diagonal invariance**: `IsGeneralizedSchurRamsey` and
   `generalizedSchurNumber` (`S(r,k)`) agree with `Nat.schurNumber r` at `k = 3`, with
   `modifiedSchurNumber 1 1 r k`, and with `modifiedSchurNumber d 0 r k` for all `1 ≤ d`.
4. **Coordinate-duplication dimension monotonicity**: `IsLatticeSchurRamsey.succ_dim` and
   `modifiedSchurNumber_succ_le_of_exists` prove `S_{d+1,j}(r,k) ≤ S_{d,j}(r,k)` for `1 ≤ d`,
   with sharpness at `d = 0` witnessed by `modifiedSchurNumber_zero_zero_one_three_lt_succ`.

## Main declarations

- `exists_schur_ramsey_interval`, `exists_pos_isEdgeRamsey_completeGraph`,
  `isLeast_pos_multicolorCliqueRamsey`, `two_le_multicolorCliqueRamsey`: Section 1 classical
  Schur and multicolor Ramsey results.
- `not_one_dim_schur_at_k_eq_one`, `not_isLatticeSchurRamsey_at_k_eq_one`,
  `exists_mono_schur_icc_of_ramsey_sub_one_le`,
  `isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le`: Section 1 quantitative `k`-variable Schur
  theorem and `k = 1` boundary disproof.
- `IsGeneralizedSchurRamsey`, `generalizedSchurNumber`, `generalizedSchurNumber_le_ramsey_sub_one`,
  `generalizedSchurNumber_three`, `modifiedSchurNumber_one_one_three`,
  `maxModifiedSchurNumber_one_three`, `modifiedSchurNumber_one_one`, `maxModifiedSchurNumber_one`,
  `isLatticeSchurRamsey_zero_iff`, `modifiedSchurNumber_zero_eq_generalizedSchurNumber`,
  `modifiedSchurNumber_zero_three`: generalized Schur numbers, classical consistency, and
  diagonal invariance at `j = 0`.
- `IsLatticeSchurRamsey.succ_dim`, `modifiedSchurNumber_succ_le_of_exists`,
  `modifiedSchurNumber_zero_zero_one_three_lt_succ`: Section 2 coordinate-duplication dimension
  monotonicity and sharpness of `1 ≤ d`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 1, Theorem 1.1 (line 82) and Schur number `S(r)` (line 85):
  `exists_schur_ramsey_interval`, `modifiedSchurNumber_one_one_three`.
- Section 1, Theorem 1.2 (line 89) and Definition 1.3 (`R_r(k)`, line 94):
  `exists_pos_isEdgeRamsey_completeGraph`, `isLeast_pos_multicolorCliqueRamsey`,
  `two_le_multicolorCliqueRamsey`.
- Section 1, Theorem 1.4 (lines 99–104): `not_one_dim_schur_at_k_eq_one`
  (disproof at `k = 1`), `exists_mono_schur_icc_of_ramsey_sub_one_le`,
  `isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le`.
- Section 1, generalized Schur numbers `S(r,k)` (line 107) and diagonal remark (line 109):
  `IsGeneralizedSchurRamsey`, `generalizedSchurNumber`, `generalizedSchurNumber_le_ramsey_sub_one`,
  `generalizedSchurNumber_three`, `isLatticeSchurRamsey_zero_iff`,
  `modifiedSchurNumber_zero_eq_generalizedSchurNumber`, `modifiedSchurNumber_zero_three`.
- Section 2, Definition 2.1 specialization (`k = 3, d = j = 1`, line 123):
  `modifiedSchurNumber_one_one`, `maxModifiedSchurNumber_one`.
- Section 2, Proposition 2.2 (lines 127–131): `IsLatticeSchurRamsey.succ_dim`,
  `modifiedSchurNumber_succ_le_of_exists`.

## Formalization Notes

1. **Theorem 1.4 (`SchurLatticeREVISED2.tex:99–104`) at `k = 1`**:
   The literal statement quantifies over all `N, r, k ∈ {1, 2, ...}` with `N ≥ R_r(k) - 1`. At
   `N = 1, r = 1, k = 1`, one has `R_1(1) = 1` so `N = 1 ≥ R_1(1) - 1 = 0`, yet the equation
   `∑_{i=1}^{k-1} x_i = x_k` becomes `0 = x_1`, which has no solution `x_1 ∈ [1]` (in the proof on
   line 104, the endpoint difference `i_k - i_1 = i_1 - i_1 = 0` fails to lie in `[N]`). Disproved
   in `not_one_dim_schur_at_k_eq_one` and repaired with the sharp guard `2 ≤ k` in
   `exists_mono_schur_icc_of_ramsey_sub_one_le` and
   `isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le`.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Classical Schur, Multicolor Ramsey, Quantitative 1D Schur, and Diagonal Invariance -/

section ClassicalAndOneDim

/-- **Schur's theorem on `[N]`**: for every `r : ℕ`, there exists `N ≥ 1` such that every
`r`-coloring of `Finset.Icc 1 N` admits a monochromatic solution `x + y = z` in `{1, ..., N}`. -/
theorem exists_schur_ramsey_interval (r : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ Δ : Finset.Icc 1 N → Fin r,
      ∃ x y z : ℕ, ∃ (hx : x ∈ Finset.Icc 1 N) (hy : y ∈ Finset.Icc 1 N)
        (hz : z ∈ Finset.Icc 1 N),
        x + y = z ∧ Δ ⟨x, hx⟩ = Δ ⟨y, hy⟩ ∧ Δ ⟨y, hy⟩ = Δ ⟨z, hz⟩ := by
  classical
  obtain ⟨N, hN⟩ := Nat.exists_isSchurRamsey r
  rw [Nat.isSchurRamsey_iff] at hN
  refine ⟨N, hN.1, fun Δ ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr
  · exact Fin.elim0 (Δ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN.1⟩⟩)
  · let c : ℕ → Fin r := fun n ↦
      if hn : n ∈ Finset.Icc 1 N then Δ ⟨n, hn⟩ else ⟨0, Nat.pos_of_ne_zero hr⟩
    obtain ⟨x, y, z, hx, hy, hz, hsum, hxy, hyz⟩ := hN.2 c
    have hcx : c x = Δ ⟨x, hx⟩ := dite_eq_left hx
    have hcy : c y = Δ ⟨y, hy⟩ := dite_eq_left hy
    have hcz : c z = Δ ⟨z, hz⟩ := dite_eq_left hz
    exact ⟨x, y, z, hx, hy, hz, hsum, hcx.symm.trans (hxy.trans hcy),
      hcy.symm.trans (hyz.trans hcz)⟩

/-- **Multicolor Ramsey's theorem for complete graphs**: for all `r, k : ℕ`, there exists a
positive vertex count `N ≥ 1` such that `⊤ : SimpleGraph (Fin N)` is edge-Ramsey for `r` copies of
`⊤ : SimpleGraph (Fin k)`. -/
theorem exists_pos_isEdgeRamsey_completeGraph (r k : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k))) :=
  ⟨max 1 (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)), le_max_left _ _,
    SimpleGraph.multicolorCliqueRamsey_le_iff.mp (le_max_right _ _)⟩

/-- For `1 ≤ r` and `1 ≤ k`, `SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)` is the
minimum `N ≥ 1` for which `⊤ : SimpleGraph (Fin N)` is edge-Ramsey for `r` copies of `K_k`. -/
theorem isLeast_pos_multicolorCliqueRamsey {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsLeast
      {N : ℕ | 1 ≤ N ∧
        (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k)))}
      (SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)) := by
  have h1 : 1 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) :=
    calc 1 = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 1) :=
          (SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one
            (fun _ ↦ le_rfl) ⟨⟨0, hr⟩, rfl⟩).symm
      _ ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) :=
          SimpleGraph.multicolorCliqueRamsey_mono (fun _ ↦ hk)
  exact ⟨⟨h1, SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey _⟩,
    fun _ hN ↦ SimpleGraph.multicolorCliqueRamsey_le_iff.mpr hN.2⟩

/-- Whenever `2 ≤ k`, `2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)` for every
`r : ℕ` (both `r = 0` and `1 ≤ r`). -/
theorem two_le_multicolorCliqueRamsey {r k : ℕ} (hk : 2 ≤ k) :
    2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [SimpleGraph.multicolorCliqueRamsey_isEmpty]
  · by_contra! hlt
    have hle : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ≤ 1 := by omega
    rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff] at hle
    obtain ⟨_, ⟨f⟩⟩ := hle (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hr⟩)
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega

/-- **Boundary disproof at `k = 1`**: at `N = 1, r = 1, k = 1`, all positive-integer hypotheses
`1 ≤ N`, `1 ≤ r`, `1 ≤ k`, and `multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N` hold
(`R_1(1) = 1`), yet neither `Finset.Icc 1 N` nor `latticeBox 1 N` admits any `k`-variable Schur
solution `∑_{i < k - 1} x_i = x_{k - 1}` because the empty left-hand sum vanishes while elements of
`[1]` satisfy `1 ≤ x_0`. -/
theorem not_one_dim_schur_at_k_eq_one :
    let N := 1
    let r := 1
    let k := 1
    1 ≤ N ∧ 1 ≤ r ∧ 1 ≤ k ∧
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N ∧
      (∃ Δ : Finset.Icc 1 N → Fin r,
        ¬ ∃ x : Fin k → ℕ, ∃ hx : (∀ i, x i ∈ Finset.Icc 1 N),
          (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩ ∧
          ∃ c : Fin r, ∀ i, Δ ⟨x i, hx i⟩ = c) ∧
      (∃ Δ : latticeBox 1 N → Fin r, ¬ HasMonoNondegenSchur 1 k Δ) := by
  have hR : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 1) = 1 :=
    SimpleGraph.multicolorCliqueRamsey_unique _
  refine ⟨le_rfl, le_rfl, le_rfl, by omega, ⟨fun _ ↦ 0, ?_⟩, ⟨fun _ ↦ 0, ?_⟩⟩
  · rintro ⟨x, hx, hsum, -⟩
    have hx0 := Finset.mem_Icc.mp (hx 0)
    rw [Subsingleton.elim (⟨1 - 1, _⟩ : Fin 1) 0] at hsum
    have h0 : 0 = x 0 := hsum; omega
  · rw [hasMonoNondegenSchur_iff]
    rintro ⟨x, hx, hnd, -⟩
    have hx0 := mem_latticeBox_iff.mp (hx 0) 0
    have h0 : x 0 0 = 0 := congrFun (isSchurSolution_one_iff.mp (isNondegenSchur_iff.mp hnd).1) 0
    omega

/-- In positive dimension `1 ≤ d` with `1 ≤ r`, no box size `N` satisfies
`IsLatticeSchurRamsey d j r 1 N`. -/
theorem not_isLatticeSchurRamsey_at_k_eq_one {d j r N : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ¬ IsLatticeSchurRamsey d j r 1 N := by
  rw [isLatticeSchurRamsey_iff]
  rintro ⟨_, h⟩
  obtain ⟨x, hx, hnd, -, -⟩ := hasMonoNondegenSchur_iff.mp (h (fun _ ↦ ⟨0, hr⟩))
  have hx0 := mem_latticeBox_iff.mp (hx 0) ⟨0, hd⟩
  have h0 : x 0 ⟨0, hd⟩ = 0 :=
    congrFun (isSchurSolution_one_iff.mp (isNondegenSchur_iff.mp hnd).1) ⟨0, hd⟩
  omega

private lemma sum_sub_consecutive_nat {m : ℕ} (u : ℕ → ℕ) (hmono : ∀ j < m, u j ≤ u (j + 1)) :
    (∑ i : Fin m, (u (i.val + 1) - u i.val)) = u m - u 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj))
    simp only [Fin.val_castSucc, Fin.val_last]
    have h0m : u 0 ≤ u m := by
      clear hih ih
      induction m with
      | zero => exact le_rfl
      | succ t iht => exact (iht (fun j hj ↦ hmono j (by omega))).trans (hmono t (by omega))
    have hstep : u m ≤ u (m + 1) := hmono m (Nat.lt_succ_self m)
    omega

/-- **Quantitative `k`-variable Schur theorem on `{1, ..., N}`**: for `2 ≤ k` and
`SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N`, every `r`-coloring of
`Finset.Icc 1 N` admits a monochromatic solution to `x_0 + ⋯ + x_{k-2} = x_{k-1}`, obtained from a
monochromatic `K_k` in the `|i - j|` edge-coloring of `K_{N+1}`. -/
theorem exists_mono_schur_icc_of_ramsey_sub_one_le {N r k : ℕ} (hk : 2 ≤ k)
    (hN : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N)
    (Δ : Finset.Icc 1 N → Fin r) :
    ∃ x : Fin k → ℕ, ∃ hx : (∀ i : Fin k, x i ∈ Finset.Icc 1 N),
      (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩ ∧
      ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c := by
  have hM2 : 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) :=
    two_le_multicolorCliqueRamsey hk
  have hR : (⊤ : SimpleGraph (Fin (N + 1))).IsEdgeRamsey
      (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k))) :=
    SimpleGraph.multicolorCliqueRamsey_le_iff.mp (by omega)
  let diff : Fin (N + 1) → Fin (N + 1) → ℕ := fun a b ↦ max a.val b.val - min a.val b.val
  have hdiff_mem : ∀ a b : Fin (N + 1), a ≠ b → diff a b ∈ Finset.Icc 1 N := fun a b hab ↦ by
    have hvne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    have ha := a.isLt; have hb := b.isLt
    exact Finset.mem_Icc.mpr ⟨by dsimp [diff]; omega, by dsimp [diff]; omega⟩
  let C : SimpleGraph.TopEdgeLabeling (Fin (N + 1)) (Fin r) :=
    SimpleGraph.EdgeLabeling.mk (fun a b hab ↦ Δ ⟨diff a b, hdiff_mem a b hab⟩) (fun a b _ ↦ by
      congr 1; apply Subtype.ext; dsimp [diff]; rw [Nat.max_comm, Nat.min_comm])
  obtain ⟨col, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR C
  let S : Finset (Fin (N + 1)) := Finset.univ.map f.toEmbedding
  have hScard : S.card = k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let g : Fin k ↪o Fin (N + 1) := S.orderEmbOfFin hScard
  have hg_col : ∀ (a b : Fin k) (hab : a ≠ b),
      Δ ⟨diff (g a) (g b), hdiff_mem (g a) (g b) (g.injective.ne hab)⟩ = col := by
    intro a b hab
    obtain ⟨ia, _, hia⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hScard a)
    obtain ⟨ib, _, hib⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hScard b)
    have hiab : ia ≠ ib := fun h ↦ g.injective.ne hab (hia.symm.trans ((congrArg f h).trans hib))
    have hadj := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f ia) (f ib)).mp
      (f.toHom.map_adj hiab)
    have hmk : Δ ⟨diff (f ia) (f ib), hdiff_mem (f ia) (f ib) hadj.1⟩ = col := by
      simpa only [C, SimpleGraph.EdgeLabeling.get_mk] using hadj.2
    have hsub : (⟨diff (g a) (g b), hdiff_mem (g a) (g b) (g.injective.ne hab)⟩ : Finset.Icc 1 N) =
        ⟨diff (f ia) (f ib), hdiff_mem (f ia) (f ib) hadj.1⟩ := by
      apply Subtype.ext; dsimp only
      change f ia = g a at hia; change f ib = g b at hib; rw [hia, hib]
    exact (congrArg Δ hsub).trans hmk
  let iZero : Fin k := ⟨0, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let x : Fin k → ℕ := fun i ↦
    if hi : i.val + 1 < k then (g ⟨i.val + 1, hi⟩).val - (g i).val
    else (g iLast).val - (g iZero).val
  have hx_step : ∀ (i : Fin k) (hi : i.val + 1 < k),
      x i = diff (g i) (g ⟨i.val + 1, hi⟩) ∧ i ≠ ⟨i.val + 1, hi⟩ := fun i hi ↦ by
    have hlt : i < ⟨i.val + 1, hi⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
    have hglt : (g i).val < (g ⟨i.val + 1, hi⟩).val := g.strictMono hlt
    refine ⟨?_, ne_of_lt hlt⟩
    dsimp [x, diff]; rw [dite_eq_left hi]; omega
  have hx_last : x iLast = diff (g iZero) (g iLast) ∧ iZero ≠ iLast := by
    have hlt : iZero < iLast := Fin.mk_lt_mk.mpr (by omega)
    have hglt : (g iZero).val < (g iLast).val := g.strictMono hlt
    have hnot : ¬ (iLast.val + 1 < k) := by change ¬ (k - 1 + 1 < k); omega
    refine ⟨?_, ne_of_lt hlt⟩
    dsimp [x, diff]; rw [dite_eq_right hnot]; omega
  have hx_mem : ∀ i : Fin k, x i ∈ Finset.Icc 1 N := fun i ↦ by
    by_cases hi : i.val + 1 < k
    · obtain ⟨heq, hne⟩ := hx_step i hi
      rw [heq]; exact hdiff_mem _ _ (g.injective.ne hne)
    · have hilt := i.isLt
      have hilast : i = iLast := Fin.ext (by change i.val = k - 1; omega)
      rw [(congrArg x hilast).trans hx_last.1]
      exact hdiff_mem _ _ (g.injective.ne hx_last.2)
  refine ⟨x, hx_mem, ?_, col, fun i ↦ ?_⟩
  · let u : ℕ → ℕ := fun t ↦ if ht : t < k then (g ⟨t, ht⟩).val else 0
    have hsum_eq : (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) =
        ∑ i : Fin (k - 1), (u (i.val + 1) - u i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.val + 1 < k := by omega
      have hi0 : i.val < k := by omega
      dsimp [x, u]; rw [dite_eq_left hi1, dite_eq_left hi1, dite_eq_left hi0]
    rw [hsum_eq, sum_sub_consecutive_nat u]
    · have hk1 : k - 1 < k := by omega
      have hk0 : 0 < k := by omega
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      dsimp [u, x]; rw [dite_eq_left hk1, dite_eq_left hk0, dite_eq_right hnot]
    · intro j hj
      have hj1 : j + 1 < k := by omega
      have hj0 : j < k := by omega
      dsimp [u]; rw [dite_eq_left hj0, dite_eq_left hj1]
      exact le_of_lt (g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))
  · by_cases hi : i.val + 1 < k
    · obtain ⟨heq, hne⟩ := hx_step i hi
      have hsub : (⟨x i, hx_mem i⟩ : Finset.Icc 1 N) =
          ⟨diff (g i) (g ⟨i.val + 1, hi⟩), hdiff_mem _ _ (g.injective.ne hne)⟩ := Subtype.ext heq
      rw [hsub]; exact hg_col i ⟨i.val + 1, hi⟩ hne
    · have hilt := i.isLt
      have hilast : i = iLast := Fin.ext (by change i.val = k - 1; omega)
      have hsub : (⟨x i, hx_mem i⟩ : Finset.Icc 1 N) =
          ⟨diff (g iZero) (g iLast), hdiff_mem _ _ (g.injective.ne hx_last.2)⟩ :=
        Subtype.ext ((congrArg x hilast).trans hx_last.1)
      rw [hsub]; exact hg_col iZero iLast hx_last.2

/-- `IsGeneralizedSchurRamsey r k N` states that `0 < N` and every `r`-coloring of
`Finset.Icc 1 N` admits a monochromatic solution to `x_0 + ⋯ + x_{k-2} = x_{k-1}`. -/
def IsGeneralizedSchurRamsey (r k N : ℕ) : Prop :=
  0 < N ∧ ∀ Δ : Finset.Icc 1 N → Fin r,
    ∃ x : Fin k → ℕ, ∃ hx : (∀ i : Fin k, x i ∈ Finset.Icc 1 N),
      (∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩) ∧
      ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c

/-- Definitional unfolding of `IsGeneralizedSchurRamsey`. -/
lemma isGeneralizedSchurRamsey_def (r k N : ℕ) :
    IsGeneralizedSchurRamsey r k N =
      (0 < N ∧ ∀ Δ : Finset.Icc 1 N → Fin r,
        ∃ x : Fin k → ℕ, ∃ hx : (∀ i : Fin k, x i ∈ Finset.Icc 1 N),
          (∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩) ∧
          ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c) := by rfl

@[simp, grind =]
lemma isGeneralizedSchurRamsey_iff {r k N : ℕ} :
    IsGeneralizedSchurRamsey r k N ↔
      0 < N ∧ ∀ Δ : Finset.Icc 1 N → Fin r,
        ∃ x : Fin k → ℕ, ∃ hx : (∀ i : Fin k, x i ∈ Finset.Icc 1 N),
          (∃ hk : 1 ≤ k, (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) = x ⟨k - 1, by omega⟩) ∧
          ∃ c : Fin r, ∀ i : Fin k, Δ ⟨x i, hx i⟩ = c := by rfl

/-- Monotonicity of `IsGeneralizedSchurRamsey` in the interval length `N`. -/
theorem IsGeneralizedSchurRamsey.mono_N {r k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h : IsGeneralizedSchurRamsey r k N₁) : IsGeneralizedSchurRamsey r k N₂ := by
  refine ⟨lt_of_lt_of_le h.1 hN, fun Δ ↦ ?_⟩
  obtain ⟨x, hx, hsol, c, hc⟩ := h.2 (fun n ↦ Δ ⟨n.1, Finset.Icc_subset_Icc_right hN n.2⟩)
  exact ⟨x, fun i ↦ Finset.Icc_subset_Icc_right hN (hx i), hsol, c, hc⟩

private def diagBoxPt (d : ℕ) {N : ℕ} (n : Finset.Icc 1 N) : latticeBox d N :=
  ⟨fun _ ↦ (n.1 : ℤ), mem_latticeBox_iff.mpr fun _ ↦
    ⟨by exact_mod_cast (Finset.mem_Icc.mp n.2).1, by exact_mod_cast (Finset.mem_Icc.mp n.2).2⟩⟩

private lemma isGeneralizedSchurRamsey_of_isLatticeSchurRamsey {d j r k N : ℕ} (hd : 1 ≤ d)
    (h : IsLatticeSchurRamsey d j r k N) : IsGeneralizedSchurRamsey r k N := by
  rw [isLatticeSchurRamsey_iff] at h
  refine ⟨h.1, fun Δ ↦ ?_⟩
  let m₀ : Fin d := ⟨0, hd⟩
  obtain ⟨x, hx, hnd, c, hc⟩ := hasMonoNondegenSchur_iff.mp (h.2 (fun p ↦
    Δ ⟨(p.1 m₀).toNat, by
      have hb := mem_latticeBox_iff.mp p.2 m₀
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  obtain ⟨hsol, _⟩ := isNondegenSchur_iff.mp hnd
  obtain ⟨hk, hsum⟩ := isSchurSolution_iff.mp hsol
  let y : Fin k → ℕ := fun i ↦ (x i m₀).toNat
  have hy : ∀ i : Fin k, y i ∈ Finset.Icc 1 N := fun i ↦ by
    have hb := mem_latticeBox_iff.mp (hx i) m₀
    exact Finset.mem_Icc.mpr ⟨by dsimp [y]; omega, by dsimp [y]; omega⟩
  have hy_cast : ∀ i : Fin k, (y i : ℤ) = x i m₀ := fun i ↦ by
    have hb := mem_latticeBox_iff.mp (hx i) m₀
    dsimp [y]; omega
  have hsum_nat : (∑ i : Fin (k - 1), y ⟨i.val, by omega⟩) = y ⟨k - 1, by omega⟩ := by
    apply Nat.cast_inj (R := ℤ).mp
    rw [Nat.cast_sum]
    simpa only [hy_cast, Finset.sum_apply] using congrFun hsum m₀
  exact ⟨y, hy, ⟨hk, hsum_nat⟩, c, hc⟩

/-- Equivalence between `IsLatticeSchurRamsey 1 1 r k N` and `IsGeneralizedSchurRamsey r k N`. -/
theorem isLatticeSchurRamsey_one_one_iff {r k N : ℕ} :
    IsLatticeSchurRamsey 1 1 r k N ↔ IsGeneralizedSchurRamsey r k N := by
  rw [isLatticeSchurRamsey_iff]
  refine ⟨fun h ↦ isGeneralizedSchurRamsey_of_isLatticeSchurRamsey le_rfl
    (isLatticeSchurRamsey_iff.mpr h), fun h ↦ ⟨h.1, fun Δ ↦ ?_⟩⟩
  rw [hasMonoNondegenSchur_iff]
  obtain ⟨y, hy, ⟨hk, hsum⟩, c, hc⟩ := h.2 (fun n ↦ Δ (diagBoxPt 1 n))
  let x : Fin k → Fin 1 → ℤ := fun i _ ↦ (y i : ℤ)
  have hx : ∀ i : Fin k, x i ∈ latticeBox 1 N := fun i ↦ (diagBoxPt 1 ⟨y i, hy i⟩).2
  have hsol : IsSchurSolution x :=
    isSchurSolution_iff.mpr ⟨hk, by ext _; simp only [x, Finset.sum_apply]; exact_mod_cast hsum⟩
  have hli : LinearIndependent ℤ (fun i : Fin 1 ↦ x (Fin.castLE hk i)) := by
    rw [linearIndependent_unique_iff]; intro h0
    have hy0 := (Finset.mem_Icc.mp (hy ⟨0, hk⟩)).1
    have hz : (y ⟨0, hk⟩ : ℤ) = 0 := congrFun h0 0; omega
  exact ⟨x, hx, isNondegenSchur_iff.mpr ⟨hsol, ⟨hk, hli⟩⟩, c, hc⟩

/-- **Quantitative one-dimensional lattice Schur theorem**: for `2 ≤ k` and
`SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N`, `IsLatticeSchurRamsey 1 1 r k N`
holds. -/
theorem isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le {N r k : ℕ} (hk : 2 ≤ k)
    (hN : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 ≤ N) :
    IsLatticeSchurRamsey 1 1 r k N := by
  rw [isLatticeSchurRamsey_one_one_iff]
  have hM2 : 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) :=
    two_le_multicolorCliqueRamsey hk
  refine ⟨by omega, fun Δ ↦ ?_⟩
  obtain ⟨x, hx, hsum, c, hc⟩ := exists_mono_schur_icc_of_ramsey_sub_one_le hk hN Δ
  exact ⟨x, hx, ⟨by omega, hsum⟩, c, hc⟩

/-- The generalized one-dimensional Schur number `S(r, k)`: the least positive integer `N` such
that every `r`-coloring of `{1, ..., N}` admits a monochromatic `k`-variable Schur solution. -/
noncomputable def generalizedSchurNumber (r k : ℕ) : ℕ :=
  sInf {N : ℕ | IsGeneralizedSchurRamsey r k N}

/-- Definitional unfolding of `generalizedSchurNumber`. -/
lemma generalizedSchurNumber_def (r k : ℕ) :
    generalizedSchurNumber r k = sInf {N : ℕ | IsGeneralizedSchurRamsey r k N} := by rfl

/-- For `2 ≤ k`, `IsGeneralizedSchurRamsey r k N` holds at
`N = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1`, so the Ramsey set
`{N | IsGeneralizedSchurRamsey r k N}` is nonempty. -/
theorem exists_isGeneralizedSchurRamsey {r k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, IsGeneralizedSchurRamsey r k N :=
  ⟨SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1,
    isLatticeSchurRamsey_one_one_iff.mp
      (isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le hk le_rfl)⟩

/-- Attainment of `generalizedSchurNumber` for `2 ≤ k`. -/
theorem isGeneralizedSchurRamsey_generalizedSchurNumber {r k : ℕ} (hk : 2 ≤ k) :
    IsGeneralizedSchurRamsey r k (generalizedSchurNumber r k) :=
  Nat.sInf_mem (show {N : ℕ | IsGeneralizedSchurRamsey r k N}.Nonempty from
    exists_isGeneralizedSchurRamsey hk)

/-- Least-witness characterization of `generalizedSchurNumber` for `2 ≤ k`. -/
theorem isLeast_generalizedSchurNumber {r k : ℕ} (hk : 2 ≤ k) :
    IsLeast {N : ℕ | IsGeneralizedSchurRamsey r k N} (generalizedSchurNumber r k) :=
  ⟨isGeneralizedSchurRamsey_generalizedSchurNumber hk, fun _ hN ↦ Nat.sInf_le hN⟩

/-- Threshold characterization of `generalizedSchurNumber` for `2 ≤ k`. -/
theorem generalizedSchurNumber_le_iff {r k N : ℕ} (hk : 2 ≤ k) :
    generalizedSchurNumber r k ≤ N ↔ IsGeneralizedSchurRamsey r k N :=
  ⟨fun hle ↦ (isGeneralizedSchurRamsey_generalizedSchurNumber hk).mono_N hle,
    fun hN ↦ Nat.sInf_le hN⟩

/-- Strict lower-bound characterization of `generalizedSchurNumber` for `2 ≤ k`. -/
theorem lt_generalizedSchurNumber_iff {r k N : ℕ} (hk : 2 ≤ k) :
    N < generalizedSchurNumber r k ↔ ¬ IsGeneralizedSchurRamsey r k N := by
  rw [← not_le, generalizedSchurNumber_le_iff hk]

/-- Quantitative upper bound `S(r, k) ≤ R_r(k) - 1` for every `r : ℕ` and `2 ≤ k`. -/
theorem generalizedSchurNumber_le_ramsey_sub_one {r k : ℕ} (hk : 2 ≤ k) :
    generalizedSchurNumber r k ≤
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1 :=
  (generalizedSchurNumber_le_iff hk).mpr
    (isLatticeSchurRamsey_one_one_iff.mp
      (isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le hk le_rfl))

/-- Consistency between `IsGeneralizedSchurRamsey r 3 N` and `Nat.IsSchurRamsey N r`. -/
theorem isGeneralizedSchurRamsey_three_iff {r N : ℕ} :
    IsGeneralizedSchurRamsey r 3 N ↔ Nat.IsSchurRamsey N r := by
  classical
  rw [isGeneralizedSchurRamsey_iff, Nat.isSchurRamsey_iff]
  refine and_congr_right fun hN ↦ ⟨?_, ?_⟩
  · intro h c
    obtain ⟨x, hx, ⟨_, hsum⟩, col, hc⟩ := h (fun n ↦ c n.1)
    have hsum3 : x 0 + x 1 = x 2 := by simpa [Fin.sum_univ_two] using hsum
    exact ⟨x 0, x 1, x 2, hx 0, hx 1, hx 2, hsum3,
      (hc 0).trans (hc 1).symm, (hc 1).trans (hc 2).symm⟩
  · intro h Δ
    rcases eq_or_ne r 0 with rfl | hr
    · exact Fin.elim0 (Δ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩)
    · let c : ℕ → Fin r := fun n ↦
        if hn : n ∈ Finset.Icc 1 N then Δ ⟨n, hn⟩ else ⟨0, Nat.pos_of_ne_zero hr⟩
      obtain ⟨a, b, s, ha, hb, hs, hsum, hab, hbs⟩ := h c
      have hca : c a = Δ ⟨a, ha⟩ := dite_eq_left ha
      have hcb : c b = Δ ⟨b, hb⟩ := dite_eq_left hb
      have hcs : c s = Δ ⟨s, hs⟩ := dite_eq_left hs
      let x : Fin 3 → ℕ := ![a, b, s]
      have hx : ∀ i : Fin 3, x i ∈ Finset.Icc 1 N := by
        intro i; fin_cases i <;> dsimp [x]; exacts [ha, hb, hs]
      refine ⟨x, hx, ⟨by decide, by simpa [x, Fin.sum_univ_two] using hsum⟩, c s, fun i ↦ ?_⟩
      fin_cases i
      · exact hca.symm.trans (hab.trans hbs)
      · exact hcb.symm.trans hbs
      · exact hcs.symm

/-- Equivalence between `IsLatticeSchurRamsey 1 1 r 3 N` on `[N]^1` and `Nat.IsSchurRamsey N r`. -/
theorem isLatticeSchurRamsey_one_one_three_iff {r N : ℕ} :
    IsLatticeSchurRamsey 1 1 r 3 N ↔ Nat.IsSchurRamsey N r :=
  isLatticeSchurRamsey_one_one_iff.trans isGeneralizedSchurRamsey_three_iff

/-- Consistency `S(r, 3) = S(r)` for every `r : ℕ`. -/
theorem generalizedSchurNumber_three (r : ℕ) :
    generalizedSchurNumber r 3 = Nat.schurNumber r := by
  rw [generalizedSchurNumber_def, Nat.schurNumber_def]
  congr 1; ext N; exact isGeneralizedSchurRamsey_three_iff

/-- Consistency of `modifiedSchurNumber` with `Nat.schurNumber` at `d = 1, j = 1, k = 3`:
`S_{1,1}(r, 3) = S(r)` for every `r : ℕ`. -/
theorem modifiedSchurNumber_one_one_three (r : ℕ) :
    modifiedSchurNumber 1 1 r 3 = Nat.schurNumber r := by
  rw [modifiedSchurNumber_def, Nat.schurNumber_def]
  congr 1; ext N; exact isLatticeSchurRamsey_one_one_three_iff

/-- Consistency of `maxModifiedSchurNumber` with `Nat.schurNumber` at `d = 1, k = 3`:
`S^*_1(r, 3) = S(r)` for every `r : ℕ`. -/
theorem maxModifiedSchurNumber_one_three (r : ℕ) :
    maxModifiedSchurNumber 1 r 3 = Nat.schurNumber r := by
  rw [maxModifiedSchurNumber_def]
  exact modifiedSchurNumber_one_one_three r

/-- Existence of a valid box size for `IsLatticeSchurRamsey 1 1 r k` whenever `2 ≤ k`. -/
theorem exists_isLatticeSchurRamsey_one_one {r k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, IsLatticeSchurRamsey 1 1 r k N :=
  ⟨SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) - 1,
    isLatticeSchurRamsey_one_one_of_ramsey_sub_one_le hk le_rfl⟩

/-- Consistency `S_{1,1}(r, k) = S(r, k)` for every `r : ℕ` and `2 ≤ k`. -/
theorem modifiedSchurNumber_one_one {r k : ℕ} (hk : 2 ≤ k) :
    modifiedSchurNumber 1 1 r k = generalizedSchurNumber r k := by
  have hex := exists_isLatticeSchurRamsey_one_one (r := r) hk
  exact le_antisymm
    ((modifiedSchurNumber_le_iff_of_exists hex).mpr
      (isLatticeSchurRamsey_one_one_iff.mpr (isGeneralizedSchurRamsey_generalizedSchurNumber hk)))
    ((generalizedSchurNumber_le_iff hk).mpr
      (isLatticeSchurRamsey_one_one_iff.mp
        (isLatticeSchurRamsey_modifiedSchurNumber_of_exists hex)))

/-- Consistency `S^*_1(r, k) = S(r, k)` for every `r : ℕ` and `2 ≤ k`. -/
theorem maxModifiedSchurNumber_one {r k : ℕ} (hk : 2 ≤ k) :
    maxModifiedSchurNumber 1 r k = generalizedSchurNumber r k := by
  rw [maxModifiedSchurNumber_def]
  exact modifiedSchurNumber_one_one hk

/-- **Diagonal invariance at `j = 0`**: in every positive dimension `1 ≤ d`, unrestricted
monochromatic Schur forcing `IsLatticeSchurRamsey d 0 r k N` on `[N]^d` is equivalent to
one-dimensional `IsGeneralizedSchurRamsey r k N` on `{1, ..., N}` via diagonal embedding
`n ↦ (n, ..., n)` and first-coordinate projection `(n_1, ..., n_d) ↦ n_1`. -/
theorem isLatticeSchurRamsey_zero_iff {d r k N : ℕ} (hd : 1 ≤ d) :
    IsLatticeSchurRamsey d 0 r k N ↔ IsGeneralizedSchurRamsey r k N := by
  rw [isLatticeSchurRamsey_iff]
  refine ⟨fun h ↦ isGeneralizedSchurRamsey_of_isLatticeSchurRamsey hd
    (isLatticeSchurRamsey_iff.mpr h), fun h ↦ ⟨h.1, fun Δ ↦ ?_⟩⟩
  rw [hasMonoNondegenSchur_iff]
  obtain ⟨y, hy, ⟨hk, hsum⟩, c, hc⟩ := h.2 (fun n ↦ Δ (diagBoxPt d n))
  let x : Fin k → Fin d → ℤ := fun i _ ↦ (y i : ℤ)
  have hx : ∀ i : Fin k, x i ∈ latticeBox d N := fun i ↦ (diagBoxPt d ⟨y i, hy i⟩).2
  have hsol : IsSchurSolution x :=
    isSchurSolution_iff.mpr ⟨hk, by ext _; simp only [x, Finset.sum_apply]; exact_mod_cast hsum⟩
  exact ⟨x, hx, isNondegenSchur_iff.mpr ⟨hsol, ⟨Nat.zero_le k, linearIndependent_empty_type⟩⟩,
    c, hc⟩

/-- Existence of a valid box size for `IsLatticeSchurRamsey d 0 r k` whenever `1 ≤ d` and
`2 ≤ k`. -/
theorem exists_isLatticeSchurRamsey_zero {d r k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    ∃ N : ℕ, IsLatticeSchurRamsey d 0 r k N :=
  let ⟨N, hN⟩ := exists_isGeneralizedSchurRamsey (r := r) hk
  ⟨N, (isLatticeSchurRamsey_zero_iff hd).mpr hN⟩

/-- **Diagonal invariance of `S_{d,0}(r, k)`**: for `1 ≤ d` and `2 ≤ k`,
`modifiedSchurNumber d 0 r k = generalizedSchurNumber r k`. -/
theorem modifiedSchurNumber_zero_eq_generalizedSchurNumber {d r k : ℕ} (hd : 1 ≤ d)
    (hk : 2 ≤ k) :
    modifiedSchurNumber d 0 r k = generalizedSchurNumber r k := by
  have hex := exists_isLatticeSchurRamsey_zero (r := r) hd hk
  exact le_antisymm
    ((modifiedSchurNumber_le_iff_of_exists hex).mpr
      ((isLatticeSchurRamsey_zero_iff hd).mpr (isGeneralizedSchurRamsey_generalizedSchurNumber hk)))
    ((generalizedSchurNumber_le_iff hk).mpr
      ((isLatticeSchurRamsey_zero_iff hd).mp
        (isLatticeSchurRamsey_modifiedSchurNumber_of_exists hex)))

/-- **Diagonal invariance of classical Schur triples**: for every `1 ≤ d` and `r : ℕ`,
`modifiedSchurNumber d 0 r 3 = Nat.schurNumber r`. -/
theorem modifiedSchurNumber_zero_three {d r : ℕ} (hd : 1 ≤ d) :
    modifiedSchurNumber d 0 r 3 = Nat.schurNumber r :=
  (modifiedSchurNumber_zero_eq_generalizedSchurNumber hd (by decide)).trans
    (generalizedSchurNumber_three r)

end ClassicalAndOneDim

/-! ### 2. Coordinate-Duplication Lift and Dimension Monotonicity -/

section DimensionMonotonicity

private def dupLastLinearMap (d : ℕ) (hd : 1 ≤ d) : (Fin d → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) where
  toFun v m := if hm : m.val < d then v ⟨m.val, hm⟩ else v ⟨d - 1, by omega⟩
  map_add' u v := by ext m; dsimp; split_ifs <;> rfl
  map_smul' c v := by ext m; dsimp; split_ifs <;> rfl

private lemma dupLastLinearMap_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (dupLastLinearMap d hd) := fun _ _ huv ↦
  funext fun m ↦ by simpa [dupLastLinearMap, m.isLt] using congrFun huv m.castSucc

private lemma dupLastLinearMap_mem_latticeBox {d N : ℕ} (hd : 1 ≤ d) {v : Fin d → ℤ}
    (hv : v ∈ latticeBox d N) : dupLastLinearMap d hd v ∈ latticeBox (d + 1) N := by
  rw [mem_latticeBox_iff] at hv ⊢
  intro m; dsimp [dupLastLinearMap]; split_ifs with hm
  · exact hv ⟨m.val, hm⟩
  · exact hv ⟨d - 1, by omega⟩

/-- **Coordinate-duplication dimension step**: for `1 ≤ d`, pulling back an `r`-coloring of
`[N]^{d+1}` along `(n_1, ..., n_d) ↦ (n_1, ..., n_d, n_d)` lifts `IsLatticeSchurRamsey d j r k N`
to `IsLatticeSchurRamsey (d + 1) j r k N`. -/
theorem IsLatticeSchurRamsey.succ_dim {d j r k N : ℕ} (hd : 1 ≤ d)
    (h : IsLatticeSchurRamsey d j r k N) : IsLatticeSchurRamsey (d + 1) j r k N := by
  rw [isLatticeSchurRamsey_iff] at h ⊢
  refine ⟨h.1, fun Δ ↦ ?_⟩
  rw [hasMonoNondegenSchur_iff]
  let L := dupLastLinearMap d hd
  obtain ⟨x, hx, hnd, col, hcol⟩ := hasMonoNondegenSchur_iff.mp
    (h.2 (fun p ↦ Δ ⟨L p.1, dupLastLinearMap_mem_latticeBox hd p.2⟩))
  obtain ⟨hsol, ⟨hj, hli⟩⟩ := isNondegenSchur_iff.mp hnd
  obtain ⟨hk, hsum⟩ := isSchurSolution_iff.mp hsol
  refine ⟨fun i ↦ L (x i), fun i ↦ dupLastLinearMap_mem_latticeBox hd (hx i),
    isNondegenSchur_iff.mpr ⟨isSchurSolution_iff.mpr ⟨hk, by rw [← map_sum L, hsum]⟩,
      ⟨hj, (L.linearIndependent_iff_of_injOn (dupLastLinearMap_injective hd).injOn).mpr hli⟩⟩,
    col, hcol⟩

/-- **Dimension monotonicity of modified Schur numbers**: for `1 ≤ d`, if
`∃ N, IsLatticeSchurRamsey d j r k N`, then `∃ N, IsLatticeSchurRamsey (d + 1) j r k N` and
`modifiedSchurNumber (d + 1) j r k ≤ modifiedSchurNumber d j r k`. -/
theorem modifiedSchurNumber_succ_le_of_exists {d j r k : ℕ} (hd : 1 ≤ d)
    (h : ∃ N, IsLatticeSchurRamsey d j r k N) :
    (∃ N, IsLatticeSchurRamsey (d + 1) j r k N) ∧
      modifiedSchurNumber (d + 1) j r k ≤ modifiedSchurNumber d j r k := by
  have hmem := (isLatticeSchurRamsey_modifiedSchurNumber_of_exists h).succ_dim hd
  refine ⟨⟨modifiedSchurNumber d j r k, hmem⟩, ?_⟩
  rw [modifiedSchurNumber_def]
  exact Nat.sInf_le hmem

/-- Sharpness of the positive-dimension hypothesis `1 ≤ d` in
`modifiedSchurNumber_succ_le_of_exists`: at `d = 0, j = 0, r = 1, k = 3`,
`modifiedSchurNumber 0 0 1 3 = 1` whereas `modifiedSchurNumber 1 0 1 3 = 2`. -/
theorem modifiedSchurNumber_zero_zero_one_three_lt_succ :
    modifiedSchurNumber 0 0 1 3 = 1 ∧
      modifiedSchurNumber (0 + 1) 0 1 3 = 2 ∧
      modifiedSchurNumber 0 0 1 3 < modifiedSchurNumber (0 + 1) 0 1 3 := by
  have h0_mem : IsLatticeSchurRamsey 0 0 1 3 1 := by
    rw [isLatticeSchurRamsey_iff]
    refine ⟨by decide, fun _ ↦ hasMonoNondegenSchur_iff.mpr ?_⟩
    exact ⟨fun _ ↦ Fin.elim0, fun _ ↦ mem_latticeBox_iff.mpr fun m ↦ Fin.elim0 m,
      isNondegenSchur_iff.mpr ⟨isSchurSolution_three_iff.mpr (funext fun m ↦ Fin.elim0 m),
        ⟨by decide, linearIndependent_empty_type⟩⟩,
      0, fun _ ↦ Subsingleton.elim _ _⟩
  have h0_eq : modifiedSchurNumber 0 0 1 3 = 1 := by
    refine le_antisymm ?_ (modifiedSchurNumber_pos_of_exists ⟨1, h0_mem⟩)
    rw [modifiedSchurNumber_def]
    exact Nat.sInf_le h0_mem
  have h1_eq : modifiedSchurNumber (0 + 1) 0 1 3 = 2 := by
    rw [Nat.zero_add, modifiedSchurNumber_zero_three le_rfl, Nat.schurNumber_one]
  exact ⟨h0_eq, h1_eq, by omega⟩

end DimensionMonotonicity

end Papers.arxiv_2112_03127
