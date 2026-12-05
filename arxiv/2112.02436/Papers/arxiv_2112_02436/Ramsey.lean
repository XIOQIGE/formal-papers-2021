module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2112_02436.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hypergraph Monotone-Path Ramsey Numbers and the Moshkovitz–Shapira Identity

This module formalizes the Fox–Pach–Sudakov–Suk $3$-uniform hypergraph monotone-path Ramsey
parameter $N_3(r, n)$ and Moshkovitz–Shapira's exact identity $N_3(d + 1, n) = P_d(n) + 1$
connecting $3$-uniform monotone-path Ramsey numbers to the count $P_d(n)$ of $n \times \dots \times
n$ $d$-dimensional partitions with entries in $\{0, 1, \dots, n\}$
(`main.tex`, lines 85 and 144–145):

1. **Complete $3$-uniform hypergraph edges and monotone paths (`Hyperedge3`,
   `tripleEquivHyperedge3`, `monotonePathEdge`, `HasMonochromaticMonotonePath`)**:
   On any linearly ordered vertex type `V`, `Hyperedge3 V` consists of $3$-element finite subsets
   `{e : Finset V // #e = 3}`, canonically equivalent via `tripleEquivHyperedge3` to strictly
   increasing triples `{t : Fin 3 → V // StrictMono t}`. A monotone path of length `n` is given by
   an order embedding `v : Fin (n + 2) ↪o V` whose `n` consecutive $3$-edges
   `monotonePathEdge v i = {v i, v (i + 1), v (i + 2)}` are monochromatic under an `r`-coloring
   `c : Hyperedge3 V → Fin r`.
2. **Monotone-path Ramsey predicate and threshold $N_3(r, n)$ (`IsMonotonePathRamsey3`,
   `isMonotonePathRamsey3_iff_Icc`, `monotonePathRamsey3`, `isMonotonePathRamsey3_iff_le`)**:
   `IsMonotonePathRamsey3 N r n` asserts that every `r`-coloring of `Hyperedge3 (Fin N)` (or
   equivalently `Hyperedge3 (Finset.Icc 1 N)`, matching $\{1, \dots, N\}$) admits a monochromatic
   monotone path of length `n`. For `1 ≤ r`, `monotonePathRamsey3 r n` (`sInf`) is attained and
   characterizes `IsMonotonePathRamsey3 N r n ↔ monotonePathRamsey3 r n ≤ N`.
3. **Moshkovitz–Shapira exact identity $N_3(d + 1, n) = P_d(n) + 1$ and specializations
   (`isMonotonePathRamsey3_highDimPartitionCount_add_one`,
   `not_isMonotonePathRamsey3_highDimPartitionCount`, `monotonePathRamsey3_succ_eq`,
   `monotonePathRamsey3_two_eq`)**:
   Upper bound via maximum colorwise monotone-path length profiles generating distinct down-sets in
   `LowerSet (Fin (d + 1) → Fin n)`, lower bound via cardinality-sorted down-sets and separating
   box points, the Erdős–Szekeres cups-and-caps specialization $N_3(2, n) = \binom{2n}{n} + 1$,
   concrete evaluations $N_3(2, 1) = 3$, $N_3(2, 2) = 7$, $N_3(3, 2) = 21$, and nontrivial
   separation witnesses.

## Main declarations

- `Papers.arxiv_2112_02436.Hyperedge3`, `Papers.arxiv_2112_02436.Hyperedge3.map`,
  `Papers.arxiv_2112_02436.mkHyperedge3`, `Papers.arxiv_2112_02436.tripleEquivHyperedge3`
- `Papers.arxiv_2112_02436.monotonePathEdge`, `Papers.arxiv_2112_02436.coe_monotonePathEdge`,
  `Papers.arxiv_2112_02436.mem_monotonePathEdge_iff`,
  `Papers.arxiv_2112_02436.monotonePathEdge_trans`
- `Papers.arxiv_2112_02436.HasMonochromaticMonotonePath`,
  `Papers.arxiv_2112_02436.hasMonochromaticMonotonePath_iff`,
  `Papers.arxiv_2112_02436.HasMonochromaticMonotonePath.of_orderEmbedding`,
  `Papers.arxiv_2112_02436.OrderIso.hasMonochromaticMonotonePath_iff`,
  `Papers.arxiv_2112_02436.HasMonochromaticMonotonePath.anti_right`
- `Papers.arxiv_2112_02436.IsMonotonePathRamsey3`, `Papers.arxiv_2112_02436.iccOneOrderIsoFin`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_iff_Icc`,
  `Papers.arxiv_2112_02436.IsMonotonePathRamsey3.mono_left`,
  `Papers.arxiv_2112_02436.IsMonotonePathRamsey3.anti_right`,
  `Papers.arxiv_2112_02436.IsMonotonePathRamsey3.anti_colors`
- `Papers.arxiv_2112_02436.monotonePathRamsey3`,
  `Papers.arxiv_2112_02436.nonempty_isMonotonePathRamsey3`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_monotonePathRamsey3`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_iff_le`,
  `Papers.arxiv_2112_02436.lt_monotonePathRamsey3_iff`
- `Papers.arxiv_2112_02436.isMonotonePathRamsey3_highDimPartitionCount_add_one`,
  `Papers.arxiv_2112_02436.not_isMonotonePathRamsey3_highDimPartitionCount`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_succ_eq`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_succ_eq_boxAntichainCount_add_one`
- `Papers.arxiv_2112_02436.monotonePathRamsey3_one_eq`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_two_eq`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_zero_right`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_one_right`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_two_one`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_two_two`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_three_two`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_mono_left`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_mono_right`
- `Papers.arxiv_2112_02436.nontrivial_hyperedge3_fin_four`,
  `Papers.arxiv_2112_02436.exists_hasMonochromaticMonotonePath_and_not_fin_four`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_seven_two_two_and_not_six`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_twenty_one_three_two_and_not_twenty`

## Source correspondence

Source file: `main.tex`:

- `main.tex:85, 144–145` (Fox–Pach–Sudakov–Suk $3$-uniform hypergraph monotone-path Ramsey
  parameter $N_3(d + 1, n)$ on $\{1, \dots, N\}$ and Moshkovitz–Shapira identity
  $N_3(d + 1, n) = P_d(n) + 1$): `Papers.arxiv_2112_02436.Hyperedge3`,
  `Papers.arxiv_2112_02436.tripleEquivHyperedge3`, `Papers.arxiv_2112_02436.monotonePathEdge`,
  `Papers.arxiv_2112_02436.HasMonochromaticMonotonePath`,
  `Papers.arxiv_2112_02436.IsMonotonePathRamsey3`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_iff_Icc`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_iff_le`,
  `Papers.arxiv_2112_02436.isMonotonePathRamsey3_highDimPartitionCount_add_one`,
  `Papers.arxiv_2112_02436.not_isMonotonePathRamsey3_highDimPartitionCount`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_succ_eq`,
  `Papers.arxiv_2112_02436.monotonePathRamsey3_two_eq`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2112_02436

/-! ### 1. Complete $3$-uniform hypergraph edges and monotone paths -/

section Hyperedge3AndPaths

/-- An edge of the complete $3$-uniform hypergraph on a vertex type `V`, represented as a
$3$-element finite subset `{e : Finset V // #e = 3}`. -/
abbrev Hyperedge3 (V : Type*) : Type _ :=
  {e : Finset V // #e = 3}

/-- Pushforward of a $3$-uniform hyperedge along an injective map `f : V ↪ W`. -/
def Hyperedge3.map {V W : Type*} (f : V ↪ W) (e : Hyperedge3 V) : Hyperedge3 W :=
  ⟨e.1.map f, (Finset.card_map f).trans e.2⟩

/-- Definitional unfolding of `Papers.arxiv_2112_02436.Hyperedge3.map`. -/
theorem Hyperedge3.map_def {V W : Type*} (f : V ↪ W) (e : Hyperedge3 V) :
    Hyperedge3.map f e = ⟨e.1.map f, (Finset.card_map f).trans e.2⟩ := rfl

/-- Underlying `Finset` of `Hyperedge3.map f e`. -/
@[simp, grind =]
theorem Hyperedge3.coe_map {V W : Type*} (f : V ↪ W) (e : Hyperedge3 V) :
    (Hyperedge3.map f e : Finset W) = (e : Finset V).map f := rfl

/-- Mapping a $3$-edge along the identity embedding is the identity. -/
@[simp]
theorem Hyperedge3.map_refl {V : Type*} (e : Hyperedge3 V) :
    Hyperedge3.map (Function.Embedding.refl V) e = e := by
  ext x
  simp

/-- Mapping a $3$-edge along composed embeddings agrees with `Function.Embedding.trans`. -/
@[simp]
theorem Hyperedge3.map_trans {U V W : Type*} (f : U ↪ V) (g : V ↪ W) (e : Hyperedge3 U) :
    Hyperedge3.map g (Hyperedge3.map f e) = Hyperedge3.map (f.trans g) e := by
  ext x
  simp [Finset.map_map]

/-- The $3$-uniform hyperedge `{x, y, z}` formed by three strictly increasing vertices
`x < y < z` in a linear order `V`. -/
def mkHyperedge3 {V : Type*} [LinearOrder V] {x y z : V} (hxy : x < y) (hyz : y < z) :
    Hyperedge3 V :=
  ⟨{x, y, z}, by
    have hxz : x < z := hxy.trans hyz
    have hx : x ∉ ({y, z} : Finset V) := by simp [hxy.ne, hxz.ne]
    have hy : y ∉ ({z} : Finset V) := by simp [hyz.ne]
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, Finset.card_singleton]⟩

/-- Definitional unfolding of `Papers.arxiv_2112_02436.mkHyperedge3`. -/
theorem mkHyperedge3_def {V : Type*} [LinearOrder V] {x y z : V} (hxy : x < y) (hyz : y < z) :
    (mkHyperedge3 hxy hyz).1 = {x, y, z} := rfl

/-- Underlying `Finset` of `mkHyperedge3 hxy hyz`. -/
@[simp, grind =]
theorem coe_mkHyperedge3 {V : Type*} [LinearOrder V] {x y z : V} (hxy : x < y) (hyz : y < z) :
    (mkHyperedge3 hxy hyz : Finset V) = {x, y, z} := rfl

/-- Membership characterization for `mkHyperedge3 hxy hyz`. -/
theorem mem_mkHyperedge3_iff {V : Type*} [LinearOrder V] {x y z w : V}
    (hxy : x < y) (hyz : y < z) :
    w ∈ (mkHyperedge3 hxy hyz : Finset V) ↔ w = x ∨ w = y ∨ w = z := by
  simp

private lemma strictMono_vec3 {V : Type*} [Preorder V] {x y z : V}
    (hxy : x < y) (hyz : y < z) : StrictMono ![x, y, z] := by
  intro a b hab
  have hab_val : (a : ℕ) < (b : ℕ) := hab
  match a, b with
  | ⟨0, _⟩, ⟨1, _⟩ => exact hxy
  | ⟨0, _⟩, ⟨2, _⟩ => exact hxy.trans hyz
  | ⟨1, _⟩, ⟨2, _⟩ => exact hyz
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    dsimp only at hab_val
    omega

private lemma orderEmbOfFin_eq_vec3 {V : Type*} [LinearOrder V] {x y z : V}
    (hxy : x < y) (hyz : y < z) (e : Hyperedge3 V) (he : (e : Finset V) = {x, y, z}) :
    ⇑(e.1.orderEmbOfFin e.2) = ![x, y, z] := by
  refine (Finset.orderEmbOfFin_unique e.2 (fun i ↦ ?_) (strictMono_vec3 hxy hyz)).symm
  rw [he]
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp
  | ⟨2, _⟩ => simp

/-- Canonical bijection between strictly increasing triples `{t : Fin 3 → V // StrictMono t}` and
$3$-uniform hyperedges `Hyperedge3 V` on a linear order `V`, sending `t` to `{t 0, t 1, t 2}` and
an edge `e` to `e.orderEmbOfFin`. -/
def tripleEquivHyperedge3 (V : Type*) [LinearOrder V] :
    {t : Fin 3 → V // StrictMono t} ≃ Hyperedge3 V where
  toFun t :=
    mkHyperedge3 (t.2 (by decide : (0 : Fin 3) < 1)) (t.2 (by decide : (1 : Fin 3) < 2))
  invFun e := ⟨⇑(e.1.orderEmbOfFin e.2), (e.1.orderEmbOfFin e.2).strictMono⟩
  left_inv t := by
    apply Subtype.ext
    have h01 : t.1 0 < t.1 1 := t.2 (by decide : (0 : Fin 3) < 1)
    have h12 : t.1 1 < t.1 2 := t.2 (by decide : (1 : Fin 3) < 2)
    have hvec : ![t.1 0, t.1 1, t.1 2] = t.1 := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    exact (orderEmbOfFin_eq_vec3 h01 h12 (mkHyperedge3 h01 h12) rfl).trans hvec
  right_inv e := by
    apply Subtype.ext
    let g := e.1.orderEmbOfFin e.2
    have h01 : g 0 < g 1 := g.strictMono (by decide : (0 : Fin 3) < 1)
    have h12 : g 1 < g 2 := g.strictMono (by decide : (1 : Fin 3) < 2)
    change (mkHyperedge3 h01 h12 : Finset V) = e.1
    have hsub : (mkHyperedge3 h01 h12 : Finset V) ⊆ e.1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.orderEmbOfFin_mem e.1 e.2 0
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.orderEmbOfFin_mem e.1 e.2 1
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.orderEmbOfFin_mem e.1 e.2 2
    exact Finset.eq_of_subset_of_card_le hsub (by rw [e.2, (mkHyperedge3 h01 h12).2])

/-- Definitional unfolding of the forward map of `Papers.arxiv_2112_02436.tripleEquivHyperedge3`. -/
theorem tripleEquivHyperedge3_def (V : Type*) [LinearOrder V]
    (t : {t : Fin 3 → V // StrictMono t}) :
    tripleEquivHyperedge3 V t =
      mkHyperedge3 (t.2 (by decide : (0 : Fin 3) < 1)) (t.2 (by decide : (1 : Fin 3) < 2)) := rfl

/-- Underlying `Finset` of `tripleEquivHyperedge3 V t`. -/
@[simp, grind =]
theorem coe_tripleEquivHyperedge3_apply {V : Type*} [LinearOrder V]
    (t : {t : Fin 3 → V // StrictMono t}) :
    (tripleEquivHyperedge3 V t : Finset V) = {t.1 0, t.1 1, t.1 2} := rfl

/-- Underlying strictly monotone function of `(tripleEquivHyperedge3 V).symm e`. -/
@[simp, grind =]
theorem coe_tripleEquivHyperedge3_symm_apply {V : Type*} [LinearOrder V] (e : Hyperedge3 V) :
    ((tripleEquivHyperedge3 V).symm e : Fin 3 → V) = ⇑(e.1.orderEmbOfFin e.2) := rfl

/-- Membership characterization for `tripleEquivHyperedge3 V t`. -/
theorem mem_tripleEquivHyperedge3_iff {V : Type*} [LinearOrder V]
    (t : {t : Fin 3 → V // StrictMono t}) (x : V) :
    x ∈ (tripleEquivHyperedge3 V t : Finset V) ↔ x = t.1 0 ∨ x = t.1 1 ∨ x = t.1 2 := by
  simp

/-- The $i$-th consecutive $3$-uniform hyperedge `{v i, v (i + 1), v (i + 2)}` along a strictly
increasing sequence of `n + 2` vertices `v : Fin (n + 2) ↪o V`. -/
def monotonePathEdge {V : Type*} [LinearOrder V] {n : ℕ} (v : Fin (n + 2) ↪o V) (i : Fin n) :
    Hyperedge3 V :=
  mkHyperedge3
    (v.strictMono (show (⟨i, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 1, by omega⟩ from
      Nat.lt_succ_self (i : ℕ)))
    (v.strictMono (show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 2, by omega⟩ from
      Nat.lt_succ_self ((i : ℕ) + 1)))

/-- Definitional unfolding of `Papers.arxiv_2112_02436.monotonePathEdge`. -/
theorem monotonePathEdge_def {V : Type*} [LinearOrder V] {n : ℕ}
    (v : Fin (n + 2) ↪o V) (i : Fin n) :
    monotonePathEdge v i =
      mkHyperedge3
        (v.strictMono (show (⟨i, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 1, by omega⟩ from
          Nat.lt_succ_self (i : ℕ)))
        (v.strictMono (show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 2, by omega⟩ from
          Nat.lt_succ_self ((i : ℕ) + 1))) := rfl

/-- Underlying `Finset` of `monotonePathEdge v i`. -/
@[simp, grind =]
theorem coe_monotonePathEdge {V : Type*} [LinearOrder V] {n : ℕ}
    (v : Fin (n + 2) ↪o V) (i : Fin n) :
    (monotonePathEdge v i : Finset V) =
      {v ⟨i, by omega⟩, v ⟨(i : ℕ) + 1, by omega⟩, v ⟨(i : ℕ) + 2, by omega⟩} := rfl

/-- Membership characterization for `monotonePathEdge v i`. -/
theorem mem_monotonePathEdge_iff {V : Type*} [LinearOrder V] {n : ℕ}
    (v : Fin (n + 2) ↪o V) (i : Fin n) (x : V) :
    x ∈ (monotonePathEdge v i : Finset V) ↔
      x = v ⟨i, by omega⟩ ∨ x = v ⟨(i : ℕ) + 1, by omega⟩ ∨ x = v ⟨(i : ℕ) + 2, by omega⟩ := by
  simp

/-- Composing a monotone path `v : Fin (n + 2) ↪o V` with an order embedding `f : V ↪o W` maps
each consecutive $3$-edge by `Hyperedge3.map f.toEmbedding`. -/
@[simp]
theorem monotonePathEdge_trans {V W : Type*} [LinearOrder V] [LinearOrder W] {n : ℕ}
    (v : Fin (n + 2) ↪o V) (f : V ↪o W) (i : Fin n) :
    monotonePathEdge (v.trans f) i = Hyperedge3.map f.toEmbedding (monotonePathEdge v i) := by
  apply Subtype.ext
  simp

/-- Restricting a monotone path of length `n` to its initial `m + 2` vertices (`m ≤ n`) preserves
consecutive $3$-edges. -/
theorem monotonePathEdge_castLE {V : Type*} [LinearOrder V] {m n : ℕ} (hmn : m ≤ n)
    (v : Fin (n + 2) ↪o V) (i : Fin m) :
    monotonePathEdge ((Fin.castLEOrderEmb (Nat.add_le_add_right hmn 2)).trans v) i =
      monotonePathEdge v ⟨i, lt_of_lt_of_le i.isLt hmn⟩ := by
  apply Subtype.ext
  simp

/-- Existence of a monochromatic monotone path of length `n` in an `r`-coloring
`c : Hyperedge3 V → Fin r` of the complete $3$-uniform hypergraph on a linear order `V`: there
exist a color `k : Fin r` and strictly increasing vertices `v : Fin (n + 2) ↪o V` whose `n`
consecutive $3$-edges `{v i, v (i + 1), v (i + 2)}` all have color `k`. -/
def HasMonochromaticMonotonePath {V : Type*} [LinearOrder V] {r : ℕ}
    (c : Hyperedge3 V → Fin r) (n : ℕ) : Prop :=
  ∃ (k : Fin r) (v : Fin (n + 2) ↪o V), ∀ i : Fin n, c (monotonePathEdge v i) = k

/-- Definitional unfolding of `Papers.arxiv_2112_02436.HasMonochromaticMonotonePath`. -/
theorem hasMonochromaticMonotonePath_def {V : Type*} [LinearOrder V] {r : ℕ}
    (c : Hyperedge3 V → Fin r) (n : ℕ) :
    HasMonochromaticMonotonePath c n =
      (∃ (k : Fin r) (v : Fin (n + 2) ↪o V), ∀ i : Fin n, c (monotonePathEdge v i) = k) := rfl

/-- Characterization of `HasMonochromaticMonotonePath c n`. -/
@[simp, grind =]
theorem hasMonochromaticMonotonePath_iff {V : Type*} [LinearOrder V] {r : ℕ}
    {c : Hyperedge3 V → Fin r} {n : ℕ} :
    HasMonochromaticMonotonePath c n ↔
      ∃ (k : Fin r) (v : Fin (n + 2) ↪o V), ∀ i : Fin n, c (monotonePathEdge v i) = k := Iff.rfl

/-- Pushforward of `HasMonochromaticMonotonePath` along an order embedding `f : V ↪o W`. -/
theorem HasMonochromaticMonotonePath.of_orderEmbedding {V W : Type*} [LinearOrder V]
    [LinearOrder W] (f : V ↪o W) {r : ℕ} {c : Hyperedge3 W → Fin r} {n : ℕ}
    (h : HasMonochromaticMonotonePath (fun e ↦ c (Hyperedge3.map f.toEmbedding e)) n) :
    HasMonochromaticMonotonePath c n := by
  rcases h with ⟨k, v, hv⟩
  refine ⟨k, v.trans f, fun i ↦ ?_⟩
  rw [monotonePathEdge_trans]
  exact hv i

/-- Order-isomorphism invariance of `HasMonochromaticMonotonePath`. -/
theorem OrderIso.hasMonochromaticMonotonePath_iff {V W : Type*} [LinearOrder V] [LinearOrder W]
    (e : V ≃o W) {r : ℕ} (c : Hyperedge3 W → Fin r) (n : ℕ) :
    HasMonochromaticMonotonePath (fun s ↦ c (Hyperedge3.map e.toEmbedding s)) n ↔
      HasMonochromaticMonotonePath c n := by
  refine ⟨HasMonochromaticMonotonePath.of_orderEmbedding e.toOrderEmbedding, fun h ↦ ?_⟩
  have hc : c = fun t ↦ (fun s ↦ c (Hyperedge3.map e.toEmbedding s))
      (Hyperedge3.map e.symm.toEmbedding t) := by
    funext t
    congr 1
    apply Subtype.ext
    ext x
    simp
  rw [hc] at h
  exact HasMonochromaticMonotonePath.of_orderEmbedding e.symm.toOrderEmbedding h

/-- Downward closure of `HasMonochromaticMonotonePath` in the path length: a monochromatic monotone
path of length `n` restricts to one of any length `m ≤ n`. -/
theorem HasMonochromaticMonotonePath.anti_right {V : Type*} [LinearOrder V] {r m n : ℕ}
    {c : Hyperedge3 V → Fin r} (hmn : m ≤ n) (h : HasMonochromaticMonotonePath c n) :
    HasMonochromaticMonotonePath c m := by
  rcases h with ⟨k, v, hv⟩
  refine ⟨k, (Fin.castLEOrderEmb (Nat.add_le_add_right hmn 2)).trans v, fun i ↦ ?_⟩
  rw [monotonePathEdge_castLE hmn v i]
  exact hv ⟨i, lt_of_lt_of_le i.isLt hmn⟩

end Hyperedge3AndPaths

/-! ### 2. Monotone-path Ramsey predicate and `{1, …, N}` translation -/

section RamseyPredicate

/-- The $3$-uniform monotone-path Ramsey property on `N` vertices for `r` colors and path length
`n`: every `r`-coloring of `Hyperedge3 (Fin N)` contains a monochromatic monotone path of length
`n`. -/
def IsMonotonePathRamsey3 (N r n : ℕ) : Prop :=
  ∀ c : Hyperedge3 (Fin N) → Fin r, HasMonochromaticMonotonePath c n

/-- Definitional unfolding of `Papers.arxiv_2112_02436.IsMonotonePathRamsey3`. -/
theorem isMonotonePathRamsey3_def (N r n : ℕ) :
    IsMonotonePathRamsey3 N r n =
      (∀ c : Hyperedge3 (Fin N) → Fin r, HasMonochromaticMonotonePath c n) := rfl

/-- Characterization of `IsMonotonePathRamsey3 N r n`. -/
@[simp, grind =]
theorem isMonotonePathRamsey3_iff {N r n : ℕ} :
    IsMonotonePathRamsey3 N r n ↔
      ∀ c : Hyperedge3 (Fin N) → Fin r, HasMonochromaticMonotonePath c n := Iff.rfl

/-- Canonical order isomorphism `{1, …, N} ≃o Fin N` shifting indices by `1`. -/
def iccOneOrderIsoFin (N : ℕ) : Finset.Icc 1 N ≃o Fin N where
  toFun x := ⟨(x : ℕ) - 1, by have := Finset.mem_Icc.mp x.2; omega⟩
  invFun i := ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
  left_inv x := Subtype.ext (by have := (Finset.mem_Icc.mp x.2).1; dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)
  map_rel_iff' := by
    intro x y
    have hx := (Finset.mem_Icc.mp x.2).1
    have hy := (Finset.mem_Icc.mp y.2).1
    change (x : ℕ) - 1 ≤ (y : ℕ) - 1 ↔ (x : ℕ) ≤ (y : ℕ)
    omega

/-- Forward map of `Papers.arxiv_2112_02436.iccOneOrderIsoFin`. -/
theorem iccOneOrderIsoFin_def (N : ℕ) :
    (iccOneOrderIsoFin N : Finset.Icc 1 N → Fin N) =
      fun x ↦ ⟨(x : ℕ) - 1, by have := Finset.mem_Icc.mp x.2; omega⟩ := rfl

/-- `ℕ`-value of `iccOneOrderIsoFin N x`. -/
@[simp, grind =]
theorem val_iccOneOrderIsoFin_apply (N : ℕ) (x : Finset.Icc 1 N) :
    (iccOneOrderIsoFin N x : ℕ) = (x : ℕ) - 1 := rfl

/-- `ℕ`-value of `(iccOneOrderIsoFin N).symm i`. -/
@[simp, grind =]
theorem val_iccOneOrderIsoFin_symm_apply (N : ℕ) (i : Fin N) :
    (((iccOneOrderIsoFin N).symm i : Finset.Icc 1 N) : ℕ) = (i : ℕ) + 1 := rfl

/-- Equivalence of `IsMonotonePathRamsey3 N r n` with the Ramsey property on the $1$-indexed
interval `{1, …, N}` (`Finset.Icc 1 N`). -/
theorem isMonotonePathRamsey3_iff_Icc {N r n : ℕ} :
    IsMonotonePathRamsey3 N r n ↔
      ∀ c : Hyperedge3 (Finset.Icc 1 N) → Fin r, HasMonochromaticMonotonePath c n := by
  rw [isMonotonePathRamsey3_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · exact (OrderIso.hasMonochromaticMonotonePath_iff (iccOneOrderIsoFin N).symm c n).mp
      (h fun s ↦ c (Hyperedge3.map (iccOneOrderIsoFin N).symm.toEmbedding s))
  · exact (OrderIso.hasMonochromaticMonotonePath_iff (iccOneOrderIsoFin N) c n).mp
      (h fun s ↦ c (Hyperedge3.map (iccOneOrderIsoFin N).toEmbedding s))

/-- Upward monotonicity of `IsMonotonePathRamsey3` in the host vertex count `N`. -/
theorem IsMonotonePathRamsey3.mono_left {N N' r n : ℕ} (hNN' : N ≤ N')
    (h : IsMonotonePathRamsey3 N r n) : IsMonotonePathRamsey3 N' r n := by
  intro c
  exact HasMonochromaticMonotonePath.of_orderEmbedding (Fin.castLEOrderEmb hNN')
    (h fun e ↦ c (Hyperedge3.map (Fin.castLEOrderEmb hNN').toEmbedding e))

/-- Downward monotonicity of `IsMonotonePathRamsey3` in the target path length `n`. -/
theorem IsMonotonePathRamsey3.anti_right {N r m n : ℕ} (hmn : m ≤ n)
    (h : IsMonotonePathRamsey3 N r n) : IsMonotonePathRamsey3 N r m :=
  fun c ↦ (h c).anti_right hmn

/-- Downward monotonicity of `IsMonotonePathRamsey3` in the palette size `r` when `1 ≤ r`. -/
theorem IsMonotonePathRamsey3.anti_colors {N r r' n : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r')
    (h : IsMonotonePathRamsey3 N r' n) : IsMonotonePathRamsey3 N r n := by
  intro c
  obtain ⟨k, v, hv⟩ := h (fun e ↦ Fin.castLE hrr' (c e))
  by_cases hk : (k : ℕ) < r
  · refine ⟨⟨k, hk⟩, v, fun i ↦ ?_⟩
    have hval : (c (monotonePathEdge v i) : ℕ) = (k : ℕ) := congrArg Fin.val (hv i)
    exact Fin.ext hval
  · refine ⟨⟨0, hr⟩, v, fun i ↦ ?_⟩
    have hlt : (c (monotonePathEdge v i) : ℕ) < r := (c (monotonePathEdge v i)).isLt
    have heq : (c (monotonePathEdge v i) : ℕ) = (k : ℕ) := congrArg Fin.val (hv i)
    omega

/-- The Fox–Pach–Sudakov–Suk $3$-uniform hypergraph monotone-path Ramsey number $N_3(r, n)$,
defined as the least `N : ℕ` such that `IsMonotonePathRamsey3 N r n` holds. -/
noncomputable def monotonePathRamsey3 (r n : ℕ) : ℕ :=
  sInf {N : ℕ | IsMonotonePathRamsey3 N r n}

/-- Definitional unfolding of `Papers.arxiv_2112_02436.monotonePathRamsey3`. -/
theorem monotonePathRamsey3_def (r n : ℕ) :
    monotonePathRamsey3 r n = sInf {N : ℕ | IsMonotonePathRamsey3 N r n} := rfl

end RamseyPredicate

/-! ### 3. Moshkovitz–Shapira exact identity $N_3(d + 1, n) = P_d(n) + 1$ -/

section MoshkovitzShapira

private def HasMonoPathEndingAt {N r : ℕ} (c : Hyperedge3 (Fin N) → Fin r)
    (x y : Fin N) (k : Fin r) (m : ℕ) : Prop :=
  ∃ u : Fin (m + 2) ↪o Fin N,
    u ⟨m, by omega⟩ = x ∧ u ⟨m + 1, by omega⟩ = y ∧
      ∀ i : Fin m, c (monotonePathEdge u i) = k

private lemma hasMonoPathEndingAt_zero {N r : ℕ} (c : Hyperedge3 (Fin N) → Fin r)
    {x y : Fin N} (hxy : x < y) (k : Fin r) :
    HasMonoPathEndingAt c x y k 0 := by
  have hmono : StrictMono ![x, y] := by
    intro a b hab
    have hab_val : (a : ℕ) < (b : ℕ) := hab
    match a, b with
    | ⟨0, _⟩, ⟨1, _⟩ => exact hxy
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp only at hab_val
      omega
  exact ⟨OrderEmbedding.ofStrictMono ![x, y] hmono, rfl, rfl, fun i ↦ Fin.elim0 i⟩

private lemma lt_of_hasMonoPathEndingAt {N r n m : ℕ} {c : Hyperedge3 (Fin N) → Fin r}
    (hno : ¬ HasMonochromaticMonotonePath c n) {x y : Fin N} {k : Fin r}
    (hm : HasMonoPathEndingAt c x y k m) : m < n := by
  by_contra hge
  obtain ⟨u, _, _, hu⟩ := hm
  exact hno (HasMonochromaticMonotonePath.anti_right (Nat.not_lt.mp hge) ⟨k, u, hu⟩)

private lemma hasMonoPathEndingAt_succ {N r m : ℕ} {c : Hyperedge3 (Fin N) → Fin r}
    {x y z : Fin N} (hxy : x < y) (hyz : y < z)
    (hm : HasMonoPathEndingAt c x y (c (mkHyperedge3 hxy hyz)) m) :
    HasMonoPathEndingAt c y z (c (mkHyperedge3 hxy hyz)) (m + 1) := by
  obtain ⟨u, hux, huy, huc⟩ := hm
  let f : Fin (m + 3) → Fin N := fun j ↦
    if hj : (j : ℕ) < m + 2 then u ⟨j, hj⟩ else z
  have hf : StrictMono f := by
    intro a b hab
    dsimp only [f]
    split_ifs with ha hb hb
    · exact u.strictMono (show (⟨a, ha⟩ : Fin (m + 2)) < ⟨b, hb⟩ from hab)
    · have ha_le : (⟨a, ha⟩ : Fin (m + 2)) ≤ ⟨m + 1, by omega⟩ :=
        show (a : ℕ) ≤ m + 1 by omega
      exact ((u.monotone ha_le).trans_eq huy).trans_lt hyz
    · omega
    · omega
  let u' : Fin ((m + 1) + 2) ↪o Fin N := OrderEmbedding.ofStrictMono f hf
  refine ⟨u', ?_, ?_, fun i ↦ ?_⟩
  · change f ⟨m + 1, by omega⟩ = y
    dsimp only [f]
    rw [dite_eq_left (by omega : m + 1 < m + 2)]
    exact huy
  · change f ⟨m + 2, by omega⟩ = z
    dsimp only [f]
    rw [dite_eq_right (by omega : ¬ m + 2 < m + 2)]
  · by_cases hi : (i : ℕ) < m
    · have heq : monotonePathEdge u' i = monotonePathEdge u ⟨i, hi⟩ := by
        apply Subtype.ext
        change ({f ⟨i, by omega⟩, f ⟨(i : ℕ) + 1, by omega⟩,
            f ⟨(i : ℕ) + 2, by omega⟩} : Finset (Fin N)) = _
        dsimp only [f]
        rw [dite_eq_left (by omega : (i : ℕ) < m + 2),
          dite_eq_left (by omega : (i : ℕ) + 1 < m + 2),
          dite_eq_left (by omega : (i : ℕ) + 2 < m + 2)]
        rfl
      rw [heq]
      exact huc ⟨i, hi⟩
    · have him : (i : ℕ) = m := by have := i.isLt; omega
      have heq : monotonePathEdge u' i = mkHyperedge3 hxy hyz := by
        apply Subtype.ext
        change ({f ⟨i, by omega⟩, f ⟨(i : ℕ) + 1, by omega⟩,
            f ⟨(i : ℕ) + 2, by omega⟩} : Finset (Fin N)) = {x, y, z}
        dsimp only [f]
        have h0 : (if hj : (i : ℕ) < m + 2 then u ⟨i, hj⟩ else z) = x := by
          rw [dite_eq_left (by omega : (i : ℕ) < m + 2)]
          exact (congrArg u (Fin.ext him)).trans hux
        have h1 : (if hj : (i : ℕ) + 1 < m + 2 then u ⟨(i : ℕ) + 1, hj⟩ else z) = y := by
          rw [dite_eq_left (by omega : (i : ℕ) + 1 < m + 2)]
          exact (congrArg u (Fin.ext (by dsimp only; omega))).trans huy
        have h2 : (if hj : (i : ℕ) + 2 < m + 2 then u ⟨(i : ℕ) + 2, hj⟩ else z) = z := by
          rw [dite_eq_right (by omega : ¬ (i : ℕ) + 2 < m + 2)]
        rw [h0, h1, h2]
      rw [heq]

private noncomputable def maxPathLen {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) {x y : Fin N} (hxy : x < y) (k : Fin (d + 1)) :
    Fin n := by
  classical
  have h0 : HasMonoPathEndingAt c x y k 0 := hasMonoPathEndingAt_zero c hxy k
  have hn : 0 < n := lt_of_hasMonoPathEndingAt hno h0
  exact (Finset.univ.filter fun m : Fin n ↦ HasMonoPathEndingAt c x y k (m : ℕ)).max'
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩

private lemma hasMonoPathEndingAt_maxPathLen {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) {x y : Fin N} (hxy : x < y) (k : Fin (d + 1)) :
    HasMonoPathEndingAt c x y k (maxPathLen hno hxy k : ℕ) := by
  classical
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun m : Fin n ↦ HasMonoPathEndingAt c x y k (m : ℕ))
    ⟨⟨0, lt_of_hasMonoPathEndingAt hno (hasMonoPathEndingAt_zero c hxy k)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hasMonoPathEndingAt_zero c hxy k⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma le_maxPathLen {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) {x y : Fin N} (hxy : x < y) (k : Fin (d + 1))
    {m : ℕ} (hm_lt : m < n) (hm : HasMonoPathEndingAt c x y k m) :
    (⟨m, hm_lt⟩ : Fin n) ≤ maxPathLen hno hxy k := by
  classical
  exact Finset.le_max'
    (Finset.univ.filter fun t : Fin n ↦ HasMonoPathEndingAt c x y k (t : ℕ))
    ⟨m, hm_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)

private lemma maxPathLen_lt_step {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) {x y z : Fin N} (hxy : x < y) (hyz : y < z) :
    maxPathLen hno hxy (c (mkHyperedge3 hxy hyz)) <
      maxPathLen hno hyz (c (mkHyperedge3 hxy hyz)) := by
  let k := c (mkHyperedge3 hxy hyz)
  have hstep : HasMonoPathEndingAt c y z k ((maxPathLen hno hxy k : ℕ) + 1) :=
    hasMonoPathEndingAt_succ hxy hyz (hasMonoPathEndingAt_maxPathLen hno hxy k)
  have hlt : (maxPathLen hno hxy k : ℕ) + 1 < n := lt_of_hasMonoPathEndingAt hno hstep
  have hle : (⟨(maxPathLen hno hxy k : ℕ) + 1, hlt⟩ : Fin n) ≤ maxPathLen hno hyz k :=
    le_maxPathLen hno hyz k hlt hstep
  exact Nat.lt_of_succ_le hle

private noncomputable def vertexDownSet {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) (y : Fin N) :
    LowerSet (Fin (d + 1) → Fin n) :=
  lowerClosure {p : Fin (d + 1) → Fin n | ∃ (x : Fin N) (hxy : x < y), p = maxPathLen hno hxy}

private lemma vertexDownSet_injective {N d n : ℕ} {c : Hyperedge3 (Fin N) → Fin (d + 1)}
    (hno : ¬ HasMonochromaticMonotonePath c n) :
    Function.Injective (vertexDownSet hno) := by
  have hne_of_lt : ∀ {y z : Fin N}, y < z → vertexDownSet hno y ≠ vertexDownSet hno z := by
    intro y z hyz heq
    have hmem_z : maxPathLen hno hyz ∈ vertexDownSet hno z :=
      subset_lowerClosure ⟨y, hyz, rfl⟩
    rw [← heq] at hmem_z
    obtain ⟨p, ⟨x, hxy, rfl⟩, hle⟩ := mem_lowerClosure.mp hmem_z
    have hk := hle (c (mkHyperedge3 hxy hyz))
    exact not_lt_of_ge hk (maxPathLen_lt_step hno hxy hyz)
  intro y₁ y₂ heq
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact absurd heq (hne_of_lt hlt)
  · rfl
  · exact absurd heq.symm (hne_of_lt hgt)

/-- **Moshkovitz–Shapira upper bound**: every $(d + 1)$-coloring of the complete $3$-uniform
hypergraph on $P_d(n) + 1$ vertices contains a monochromatic monotone path of length `n`. -/
theorem isMonotonePathRamsey3_highDimPartitionCount_add_one (d n : ℕ) :
    IsMonotonePathRamsey3 (highDimPartitionCount d n + 1) (d + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [highDimPartitionCount_zero_right]
    intro c
    exact ⟨0, (OrderIso.refl (Fin 2)).toOrderEmbedding, fun i ↦ Fin.elim0 i⟩
  · intro c
    by_contra hno
    have hle : highDimPartitionCount d n + 1 ≤
        Fintype.card (LowerSet (Fin (d + 1) → Fin n)) := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (vertexDownSet hno) (vertexDownSet_injective hno)
    rw [← boxAntichainCount_eq_card_lowerSet,
      boxAntichainCount_succ_eq_highDimPartitionCount] at hle
    omega

/-- Nonemptiness of the Ramsey threshold set `{N : ℕ | IsMonotonePathRamsey3 N r n}` whenever
`1 ≤ r`. -/
theorem nonempty_isMonotonePathRamsey3 {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    {N : ℕ | IsMonotonePathRamsey3 N r n}.Nonempty := by
  refine ⟨highDimPartitionCount (r - 1) n + 1, ?_⟩
  change IsMonotonePathRamsey3 (highDimPartitionCount (r - 1) n + 1) r n
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [← hr_eq]
  exact isMonotonePathRamsey3_highDimPartitionCount_add_one (r - 1) n

/-- Whenever `1 ≤ r`, `monotonePathRamsey3 r n` itself satisfies `IsMonotonePathRamsey3`. -/
theorem isMonotonePathRamsey3_monotonePathRamsey3 {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    IsMonotonePathRamsey3 (monotonePathRamsey3 r n) r n :=
  Nat.sInf_mem (nonempty_isMonotonePathRamsey3 hr n)

/-- Exact threshold characterization of `monotonePathRamsey3 r n` for `1 ≤ r`: `N` has the
monotone-path Ramsey property if and only if `monotonePathRamsey3 r n ≤ N`. -/
theorem isMonotonePathRamsey3_iff_le {N r n : ℕ} (hr : 1 ≤ r) :
    IsMonotonePathRamsey3 N r n ↔ monotonePathRamsey3 r n ≤ N :=
  ⟨fun h ↦ Nat.sInf_le h,
    fun hle ↦ (isMonotonePathRamsey3_monotonePathRamsey3 hr n).mono_left hle⟩

/-- Strict sub-threshold characterization for `monotonePathRamsey3 r n` when `1 ≤ r`. -/
theorem lt_monotonePathRamsey3_iff {N r n : ℕ} (hr : 1 ≤ r) :
    N < monotonePathRamsey3 r n ↔ ¬ IsMonotonePathRamsey3 N r n := by
  rw [isMonotonePathRamsey3_iff_le hr, not_le]

private lemma exists_mem_notMem_of_lt_sorted {α : Type*} [Preorder α] [Finite α] {M : ℕ}
    (B : Fin M ≃ LowerSet α) (hcard : Monotone fun i : Fin M ↦ Nat.card (B i))
    {y z : Fin M} (hyz : y < z) :
    ∃ p : α, p ∈ B z ∧ p ∉ B y := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  by_contra hsub
  push Not at hsub
  have hfsub :
      (Finset.univ.filter fun p : α ↦ p ∈ B z) ⊆
        (Finset.univ.filter fun p : α ↦ p ∈ B y) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hsub p hp.2⟩
  have hcard_le :
      #(Finset.univ.filter fun p : α ↦ p ∈ B y) ≤
        #(Finset.univ.filter fun p : α ↦ p ∈ B z) := by
    have hle : Nat.card (B y) ≤ Nat.card (B z) := hcard hyz.le
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype] at hle
  have hfeq :
      (Finset.univ.filter fun p : α ↦ p ∈ B z) =
        (Finset.univ.filter fun p : α ↦ p ∈ B y) :=
    Finset.eq_of_subset_of_card_le hfsub hcard_le
  have hBeq : B z = B y := SetLike.ext fun p ↦ by
    have hp : (p ∈ Finset.univ.filter fun q : α ↦ q ∈ B z) ↔
        (p ∈ Finset.univ.filter fun q : α ↦ q ∈ B y) :=
      iff_of_eq (congrArg (p ∈ ·) hfeq)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp
  exact hyz.ne' (B.injective hBeq)

private lemma strictMono_of_lt_succ {n : ℕ} {α : Type*} [Preorder α] (a : Fin (n + 1) → α)
    (hstep : ∀ i : Fin n, a ⟨i, by omega⟩ < a ⟨(i : ℕ) + 1, by omega⟩) :
    StrictMono a := by
  intro x y hxy
  suffices ∀ d : ℕ, ∀ u v : Fin (n + 1), (u : ℕ) + (d + 1) = (v : ℕ) → a u < a v from
    this ((y : ℕ) - (x : ℕ) - 1) x y (by have : (x : ℕ) < (y : ℕ) := hxy; omega)
  intro d
  induction d with
  | zero =>
    intro u v huv
    have hu : (u : ℕ) < n := by have := v.isLt; omega
    have hv_eq : v = ⟨(u : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hv_eq]
    exact hstep ⟨u, hu⟩
  | succ d ih =>
    intro u v huv
    let w : Fin (n + 1) := ⟨(u : ℕ) + (d + 1), by have := v.isLt; omega⟩
    have hlt₁ : a u < a w := ih u w rfl
    have hw : (w : ℕ) < n := by have := v.isLt; dsimp only [w]; omega
    have hv_eq : v = ⟨(w : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp only [w]; omega)
    rw [hv_eq]
    exact hlt₁.trans (hstep ⟨w, hw⟩)

/-- **Moshkovitz–Shapira lower bound**: there exists a $(d + 1)$-coloring of the complete
$3$-uniform hypergraph on $P_d(n)$ vertices with no monochromatic monotone path of length `n`. -/
theorem not_isMonotonePathRamsey3_highDimPartitionCount (d n : ℕ) :
    ¬ IsMonotonePathRamsey3 (highDimPartitionCount d n) (d + 1) n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [highDimPartitionCount_zero_right]
    intro h
    obtain ⟨_, v, _⟩ := h (fun _ ↦ 0)
    have hcard := Fintype.card_le_of_injective v v.injective
    simp only [Fintype.card_fin] at hcard
    omega
  · let M := highDimPartitionCount d n
    have hM : Fintype.card (LowerSet (Fin (d + 1) → Fin n)) = M := by
      rw [← boxAntichainCount_eq_card_lowerSet, boxAntichainCount_succ_eq_highDimPartitionCount]
    let B₀ : Fin M ≃ LowerSet (Fin (d + 1) → Fin n) := (Fintype.equivFinOfCardEq hM).symm
    let w : Fin M → ℕ := fun i ↦ Nat.card (B₀ i)
    let B : Fin M ≃ LowerSet (Fin (d + 1) → Fin n) := (Tuple.sort w).trans B₀
    have hB_mono : Monotone fun i : Fin M ↦ Nat.card (B i) :=
      Tuple.monotone_sort w
    let sepPoint : Fin M → Fin M → Fin (d + 1) → Fin n := fun y z ↦
      if hyz : y < z then Classical.choose (exists_mem_notMem_of_lt_sorted B hB_mono hyz)
      else fun _ ↦ ⟨0, hn⟩
    have hsep_mem : ∀ {y z : Fin M}, y < z → sepPoint y z ∈ B z := by
      intro y z hyz
      dsimp only [sepPoint]
      rw [dite_eq_left hyz]
      exact (Classical.choose_spec (exists_mem_notMem_of_lt_sorted B hB_mono hyz)).1
    have hsep_notMem : ∀ {y z : Fin M}, y < z → sepPoint y z ∉ B y := by
      intro y z hyz
      dsimp only [sepPoint]
      rw [dite_eq_left hyz]
      exact (Classical.choose_spec (exists_mem_notMem_of_lt_sorted B hB_mono hyz)).2
    have hex_coord : ∀ {x y z : Fin M}, x < y → y < z →
        ∃ k : Fin (d + 1), sepPoint x y k < sepPoint y z k := by
      intro x y z hxy hyz
      have hnot_le : ¬ sepPoint y z ≤ sepPoint x y := fun hle ↦
        hsep_notMem hyz ((B y).lower hle (hsep_mem hxy))
      change ¬ ∀ k : Fin (d + 1), sepPoint y z k ≤ sepPoint x y k at hnot_le
      push Not at hnot_le
      exact hnot_le
    let c : Hyperedge3 (Fin M) → Fin (d + 1) := fun e ↦
      let g := e.1.orderEmbOfFin e.2
      Classical.choose (hex_coord
        (g.strictMono (by decide : (0 : Fin 3) < 1))
        (g.strictMono (by decide : (1 : Fin 3) < 2)))
    intro hramsey
    obtain ⟨k, v, hv⟩ := hramsey c
    let a : Fin (n + 1) → Fin n := fun j ↦
      sepPoint (v ⟨j, by omega⟩) (v ⟨(j : ℕ) + 1, by omega⟩) k
    have ha : StrictMono a := strictMono_of_lt_succ a fun i ↦ by
      let x := v ⟨i, by omega⟩
      let y := v ⟨(i : ℕ) + 1, by omega⟩
      let z := v ⟨(i : ℕ) + 2, by omega⟩
      have hxy : x < y := v.strictMono
        (show (⟨i, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 1, by omega⟩ from Nat.lt_succ_self _)
      have hyz : y < z := v.strictMono
        (show (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 2)) < ⟨(i : ℕ) + 2, by omega⟩ from
          Nat.lt_succ_self _)
      let e := monotonePathEdge v i
      let g := e.1.orderEmbOfFin e.2
      have hspec : sepPoint (g 0) (g 1) (c e) < sepPoint (g 1) (g 2) (c e) :=
        Classical.choose_spec (hex_coord
          (g.strictMono (by decide : (0 : Fin 3) < 1))
          (g.strictMono (by decide : (1 : Fin 3) < 2)))
      have hg : ⇑g = ![x, y, z] := orderEmbOfFin_eq_vec3 hxy hyz e rfl
      have hg0 : g 0 = x := congrFun hg 0
      have hg1 : g 1 = y := congrFun hg 1
      have hg2 : g 2 = z := congrFun hg 2
      have hce : c e = k := hv i
      rw [hg0, hg1, hg2, hce] at hspec
      exact hspec
    have hcard := Fintype.card_le_of_injective a ha.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- **Moshkovitz–Shapira theorem**: for every dimension `d : ℕ` and path length `n : ℕ`, the
$(d + 1)$-color $3$-uniform monotone-path Ramsey number equals $P_d(n) + 1$. -/
theorem monotonePathRamsey3_succ_eq (d n : ℕ) :
    monotonePathRamsey3 (d + 1) n = highDimPartitionCount d n + 1 := by
  have hd : 1 ≤ d + 1 := by omega
  apply le_antisymm
  · exact (isMonotonePathRamsey3_iff_le hd).mp
      (isMonotonePathRamsey3_highDimPartitionCount_add_one d n)
  · have hlt := (lt_monotonePathRamsey3_iff hd).mpr
      (not_isMonotonePathRamsey3_highDimPartitionCount d n)
    omega

/-- Equivalent formulation of $N_3(d + 1, n)$ in terms of box antichains:
$N_3(d + 1, n) = \mathcal{A}_{d + 1, n} + 1$. -/
theorem monotonePathRamsey3_succ_eq_boxAntichainCount_add_one (d n : ℕ) :
    monotonePathRamsey3 (d + 1) n = boxAntichainCount (d + 1) n + 1 := by
  rw [monotonePathRamsey3_succ_eq, boxAntichainCount_succ_eq_highDimPartitionCount]

end MoshkovitzShapira

/-! ### 4. Specializations, monotonicity, concrete evaluations, and separation witnesses -/

section SpecializationsAndWitnesses

/-- One-color $3$-uniform monotone-path Ramsey formula $N_3(1, n) = n + 2$. -/
theorem monotonePathRamsey3_one_eq (n : ℕ) :
    monotonePathRamsey3 1 n = n + 2 := by
  rw [monotonePathRamsey3_succ_eq 0 n, highDimPartitionCount_zero_dim]

/-- **Erdős–Szekeres cups-and-caps theorem**: the $2$-color $3$-uniform monotone-path Ramsey
number satisfies $N_3(2, n) = \binom{2n}{n} + 1$. -/
theorem monotonePathRamsey3_two_eq (n : ℕ) :
    monotonePathRamsey3 2 n = (2 * n).choose n + 1 := by
  rw [monotonePathRamsey3_succ_eq 1 n, highDimPartitionCount_one_dim]

/-- For `1 ≤ r` and path length `0`, $N_3(r, 0) = 2$. -/
theorem monotonePathRamsey3_zero_right {r : ℕ} (hr : 1 ≤ r) :
    monotonePathRamsey3 r 0 = 2 := by
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [← hr_eq, monotonePathRamsey3_succ_eq, highDimPartitionCount_zero_right]

/-- For `1 ≤ r` and path length `1` (a single $3$-edge), $N_3(r, 1) = 3$. -/
theorem monotonePathRamsey3_one_right {r : ℕ} (hr : 1 ≤ r) :
    monotonePathRamsey3 r 1 = 3 := by
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [← hr_eq, monotonePathRamsey3_succ_eq, highDimPartitionCount_one_right]

/-- Concrete evaluation $N_3(2, 1) = 3$. -/
theorem monotonePathRamsey3_two_one : monotonePathRamsey3 2 1 = 3 :=
  monotonePathRamsey3_one_right (by decide : 1 ≤ 2)

/-- Concrete evaluation $N_3(2, 2) = \binom{4}{2} + 1 = 7$. -/
theorem monotonePathRamsey3_two_two : monotonePathRamsey3 2 2 = 7 := by
  rw [monotonePathRamsey3_two_eq]
  decide

/-- Concrete evaluation $N_3(3, 2) = P_2(2) + 1 = 21$. -/
theorem monotonePathRamsey3_three_two : monotonePathRamsey3 3 2 = 21 := by
  rw [monotonePathRamsey3_succ_eq 2 2, highDimPartitionCount_two_two]

/-- Monotonicity of `monotonePathRamsey3` in the number of colors `r` for `1 ≤ r ≤ r'`. -/
theorem monotonePathRamsey3_mono_left {r r' : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r') (n : ℕ) :
    monotonePathRamsey3 r n ≤ monotonePathRamsey3 r' n := by
  rw [← isMonotonePathRamsey3_iff_le hr]
  exact (isMonotonePathRamsey3_monotonePathRamsey3 (hr.trans hrr') n).anti_colors hr hrr'

/-- Monotonicity of `monotonePathRamsey3` in the path length `n` for `1 ≤ r`. -/
theorem monotonePathRamsey3_mono_right {r : ℕ} (hr : 1 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    monotonePathRamsey3 r m ≤ monotonePathRamsey3 r n := by
  rw [← isMonotonePathRamsey3_iff_le hr]
  exact (isMonotonePathRamsey3_monotonePathRamsey3 hr n).anti_right hmn

/-- `Hyperedge3 (Fin 4)` is a `Nontrivial` carrier containing distinct $3$-edges `{0, 1, 2}` and
`{1, 2, 3}`. -/
theorem nontrivial_hyperedge3_fin_four : Nontrivial (Hyperedge3 (Fin 4)) := by
  let e₀ : Hyperedge3 (Fin 4) :=
    mkHyperedge3 (by decide : (0 : Fin 4) < (1 : Fin 4)) (by decide : (1 : Fin 4) < (2 : Fin 4))
  let e₁ : Hyperedge3 (Fin 4) :=
    mkHyperedge3 (by decide : (1 : Fin 4) < (2 : Fin 4)) (by decide : (2 : Fin 4) < (3 : Fin 4))
  refine ⟨⟨e₀, e₁, fun h ↦ ?_⟩⟩
  have hmem : (0 : Fin 4) ∈ (e₀ : Finset (Fin 4)) := by simp [e₀]
  rw [h] at hmem
  simp [e₁] at hmem

/-- Positive and negative witnesses for `HasMonochromaticMonotonePath` at length `2` on the
nontrivial host `Fin 4`: the constant $2$-coloring has a monochromatic monotone path of length `2`,
whereas coloring edges according to membership of `0` avoids monochromatic monotone paths of length
`2`. -/
theorem exists_hasMonochromaticMonotonePath_and_not_fin_four :
    (∃ c : Hyperedge3 (Fin 4) → Fin 2, HasMonochromaticMonotonePath c 2) ∧
      (∃ c : Hyperedge3 (Fin 4) → Fin 2, ¬ HasMonochromaticMonotonePath c 2) := by
  refine ⟨⟨fun _ ↦ 0, 0, (OrderIso.refl (Fin 4)).toOrderEmbedding, fun _ ↦ rfl⟩, ?_⟩
  let c : Hyperedge3 (Fin 4) → Fin 2 :=
    fun e ↦ if (0 : Fin 4) ∈ (e : Finset (Fin 4)) then 0 else 1
  refine ⟨c, ?_⟩
  rintro ⟨k, v, hv⟩
  have h01 : (v 0 : ℕ) < (v 1 : ℕ) := v.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (v 1 : ℕ) < (v 2 : ℕ) := v.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : (v 2 : ℕ) < (v 3 : ℕ) := v.strictMono (by decide : (2 : Fin 4) < 3)
  have hv3 := (v 3).isLt
  have hv0 : v 0 = 0 := Fin.ext (by omega)
  have hv1 : v 1 = 1 := Fin.ext (by omega)
  have hv2 : v 2 = 2 := Fin.ext (by omega)
  have hv3_eq : v 3 = 3 := Fin.ext (by omega)
  have hc0 : c (monotonePathEdge v 0) = 0 := by
    dsimp only [c]
    exact ite_eq_left (by simp [hv0])
  have hc1 : c (monotonePathEdge v 1) = 1 := by
    dsimp only [c]
    exact ite_eq_right (by simp [hv1, hv2, hv3_eq])
  have hk0 : k = 0 := (hv 0).symm.trans hc0
  have hk1 : k = 1 := (hv 1).symm.trans hc1
  exact absurd (hk0.symm.trans hk1) (by decide)

/-- Sharp Ramsey threshold witness for $N_3(2, 2) = 7$: every $2$-coloring on `7` vertices yields a
monochromatic monotone path of length `2`, while `6` vertices do not suffice. -/
theorem isMonotonePathRamsey3_seven_two_two_and_not_six :
    IsMonotonePathRamsey3 7 2 2 ∧ ¬ IsMonotonePathRamsey3 6 2 2 := by
  rw [isMonotonePathRamsey3_iff_le (by decide : 1 ≤ 2),
    isMonotonePathRamsey3_iff_le (by decide : 1 ≤ 2), monotonePathRamsey3_two_two]
  omega

/-- Sharp Ramsey threshold witness for $N_3(3, 2) = 21$: every $3$-coloring on `21` vertices yields
a monochromatic monotone path of length `2`, while `20` vertices do not suffice. -/
theorem isMonotonePathRamsey3_twenty_one_three_two_and_not_twenty :
    IsMonotonePathRamsey3 21 3 2 ∧ ¬ IsMonotonePathRamsey3 20 3 2 := by
  rw [isMonotonePathRamsey3_iff_le (by decide : 1 ≤ 3),
    isMonotonePathRamsey3_iff_le (by decide : 1 ≤ 3), monotonePathRamsey3_three_two]
  omega

end SpecializationsAndWitnesses

end Papers.arxiv_2112_02436
