module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Florentin Olariu, Cristian
   Frasinaru, "Improving Lower Bounds for Equitable Chromatic Number", arXiv:2106.03409,
   https://arxiv.org/abs/2106.03409. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.SimpleGraph.EquitableChromaticNumber
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor

/-!
# Definitions and ILP/LP Formulations for Equitable Chromatic Number (`arXiv:2106.03409v1`)

Model structures, objective definitions, and graph families for Emanuel Florentin Olariu and
Cristian Frăsinaru, *"Improving Lower Bounds for Equitable Chromatic Number"*
(`arXiv:2106.03409v1`), on canonical `SimpleGraph` carriers:

* **Section 2**: `nextWeight`, `AsgnEquitableSol` (`(1)`–`(5)`), literal `RepGCPSol` (`(6)`–`(7)`),
  repaired `RepGCPRepairedSol` (Jabrayilov–Mutzel 2018), `IsEquitableIndepSet`,
  `SetCoverEquitableSol` (`(8)`–`(10)`).
* **Section 3.1**: `PartialOrderBaseSol` (`(11)`–`(15)`, `(17)`), `PartialOrderGCPSol` (`(16)`),
  `PartialOrderGCPSol.gcpObj`.
* **Section 3.2**: `M1PSol` (`(18)`–`(25)`), `M1PReducedSol` (`(23')`–`(24'')`).
* **Section 3.3**: `M1Sol` (`(26)`–`(33)`), `M1Sol.obj`, `M1RelaxedSol`, `M1RelaxedSol.obj`.
* **Section 3.4**: `M2Sol` (`(34)`–`(39)`), `M2Sol.obj`, `M2RelaxedSol`, `M2RelaxedSol.obj`,
  `M2PSol` (`(40)`–`(44)`).
* **Section 4.2**: `queenGraphFin` (`queen k_k`).
-/

public section

namespace Papers.arxiv_2106_03409

open scoped Finset
open SimpleGraph

/-! ### Section 2: Background ILP Formulations -/

/-- Boundary-extended weight `w_{j+1}` with `w_n = 0` at the top index `n - 1`. -/
@[expose] def nextWeight {n : ℕ} (w : Fin n → ℤ) (j : Fin n) : ℤ :=
  if h : j.1 + 1 < n then w ⟨j.1 + 1, h⟩ else 0

theorem nextWeight_def {n : ℕ} (w : Fin n → ℤ) (j : Fin n) :
    nextWeight w j = if h : j.1 + 1 < n then w ⟨j.1 + 1, h⟩ else 0 := rfl

/-- Feasible integer solution to the classical assignment model (`(1)`–`(5)`, `\eqref{asgn1}`–
`\eqref{asgn5}`) for `p`-equitable coloring of `G` with `n = Fintype.card V` slots. -/
structure AsgnEquitableSol {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) where
  /-- Assignment indicators `x_{v, i} ∈ {0, 1}` assigning vertex `v` to color slot `i`. -/
  x : V → Fin (Fintype.card V) → ℤ
  /-- Color activation indicators `w_i ∈ {0, 1}` indicating whether color `i` is used. -/
  w : Fin (Fintype.card V) → ℤ
  x_bin : ∀ v i, x v i = 0 ∨ x v i = 1
  w_bin : ∀ i, w i = 0 ∨ w i = 1
  sum_w : ∑ i : Fin (Fintype.card V), w i = (p : ℤ)
  asgn1 : ∀ v : V, ∑ i : Fin (Fintype.card V), x v i = 1
  asgn2 : ∀ {u v : V}, G.Adj u v → ∀ i : Fin (Fintype.card V), x u i + x v i ≤ w i
  asgn3 : ∀ i : Fin (Fintype.card V),
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ i ≤ j),
      ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ * (w j - nextWeight w j) ≤ ∑ v : V, x v i
  asgn4 : ∀ i : Fin (Fintype.card V),
    ∑ v : V, x v i ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ i ≤ j),
      ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ * (w j - nextWeight w j)
  asgn5 : ∀ v : V, (∀ u : V, ¬ G.Adj v u) → ∀ i : Fin (Fintype.card V), x v i ≤ w i

/-- Feasible integer solution to the literal representatives model printed in Section 2
(`(6)`–`(7)`, `\eqref{rep1}`–`\eqref{rep2}`). See `README.md` (`## Formalization Notes`):
`\eqref{rep2}` forces `x v v = 1` for all `v`; see `RepGCPRepairedSol` for the corrected
Jabrayilov–Mutzel (2018) model. -/
structure RepGCPSol {V : Type*} [Fintype V] (G : SimpleGraph V) where
  /-- Binary representative indicators `x_{u, v} ∈ {0, 1}` (`u` represents `v`). -/
  x : V → V → ℤ
  x_bin : ∀ u v, x u v = 0 ∨ x u v = 1
  x_zero_of_adj : ∀ {u v : V}, G.Adj u v → x u v = 0
  rep1 : ∀ v : V, 1 ≤ ∑ u : V, x u v
  rep2 : ∀ {u v w : V}, u ≠ v → w ≠ v → ¬ G.Adj u v → ¬ G.Adj v w → x u v + x v w ≤ x v v

/-- Feasible integer solution to the repaired representatives GCP model (Jabrayilov–Mutzel 2018,
fixing `\eqref{rep2}`): each vertex `v` is represented by some non-neighbor `u`, representing `v`
activates `u` (`x u v ≤ x u u`), and adjacent `v, w` cannot share a representative
(`x u v + x u w ≤ x u u`). -/
structure RepGCPRepairedSol {V : Type*} [Fintype V] (G : SimpleGraph V) where
  /-- Binary representative indicators `x_{u, v} ∈ {0, 1}` (`u` represents `v`). -/
  x : V → V → ℤ
  x_bin : ∀ u v, x u v = 0 ∨ x u v = 1
  x_zero_of_adj : ∀ {u v : V}, G.Adj u v → x u v = 0
  rep1 : ∀ v : V, 1 ≤ ∑ u : V, x u v
  rep_dom : ∀ {u v : V}, ¬ G.Adj u v → x u v ≤ x u u
  rep2_adj : ∀ {u v w : V}, G.Adj v w → ¬ G.Adj u v → ¬ G.Adj u w → x u v + x u w ≤ x u u

/-- An independent finset `S` whose cardinality lies in `[⌊|V| / p⌋, ⌈|V| / p⌉]` (`(9)`–`(10)`). -/
@[expose] def IsEquitableIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (S : Finset V) : Prop :=
  G.IsIndepSet (S : Set V) ∧
    ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (#S : ℤ) ∧
    (#S : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉

theorem isEquitableIndepSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (S : Finset V) :
    IsEquitableIndepSet G p S = (G.IsIndepSet (S : Set V) ∧
      ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (#S : ℤ) ∧
      (#S : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉) := rfl

@[simp, grind =] theorem isEquitableIndepSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : ℕ} {S : Finset V} :
    IsEquitableIndepSet G p S ↔ G.IsIndepSet (S : Set V) ∧
      ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (#S : ℤ) ∧
      (#S : ℤ) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ := Iff.rfl

/-- Feasible integer solution to the set-covering formulation (`(8)`–`(10)`,
`\eqref{set1}`–`\eqref{set3}`) over equitable independent sets. -/
structure SetCoverEquitableSol {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    (p : ℕ) where
  /-- Binary selection indicators `x_S ∈ {0, 1}` over equitable independent sets `S`. -/
  x : Finset V → ℤ
  x_bin : ∀ S : Finset V, x S = 0 ∨ x S = 1
  x_zero_of_not_mem : ∀ S : Finset V, ¬ IsEquitableIndepSet G p S → x S = 0
  set1 : ∀ v : V, 1 ≤ ∑ S : Finset V, (if v ∈ S then x S else 0)

/-! ### Sections 3.1–3.3: Partial-Ordering Models -/

/-- Feasible solution to the base partial-ordering integer constraints (`(11)`–`(15)`, `(17)`)
for proper `Fin k`-colorings (`1 ≤ k`), using 0-based color indices `i : Fin k`. -/
@[ext]
structure PartialOrderBaseSol {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) where
  /-- `y i v = 1` iff vertex `v` receives a color strictly greater than `i`. -/
  y : Fin k → V → ℤ
  /-- `z v i = 1` iff vertex `v` receives a color strictly less than `i`. -/
  z : V → Fin k → ℤ
  y_bin : ∀ (i : Fin k) (v : V), y i v = 0 ∨ y i v = 1
  z_bin : ∀ (v : V) (i : Fin k), z v i = 0 ∨ z v i = 1
  /-- Constraint `(11)` (`\eqref{order1}`): no vertex has color strictly less than color `0`. -/
  order1 : ∀ v : V, z v ⟨0, hk⟩ = 0
  /-- Constraint `(12)` (`\eqref{order2}`): no vertex has color strictly greater than `k - 1`. -/
  order2 : ∀ v : V, y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ v = 0
  /-- Constraint `(13)` (`\eqref{order3}`): `y · v` is non-increasing along the color order. -/
  order3 : ∀ (v : V) (i : ℕ) (hi : i + 1 < k),
    0 ≤ y ⟨i, Nat.lt_of_succ_lt hi⟩ v - y ⟨i + 1, hi⟩ v
  /-- Constraint `(14)` (`\eqref{order4}`): `y i v + z v (i + 1) = 1`. -/
  order4 : ∀ (v : V) (i : ℕ) (hi : i + 1 < k),
    y ⟨i, Nat.lt_of_succ_lt hi⟩ v + z v ⟨i + 1, hi⟩ = 1
  /-- Constraint `(15)` (`\eqref{order5}`): adjacent vertices receive distinct colors. -/
  order5 : ∀ {u v : V}, G.Adj u v → ∀ i : Fin k, 1 ≤ y i u + z u i + y i v + z v i

/-- Feasible solution to the partial-ordering GCP model (`(11)`–`(17)`) with distinguished
maximum-color vertex `q : V`. -/
structure PartialOrderGCPSol {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (q : V) extends
    PartialOrderBaseSol G k hk where
  /-- Constraint `(16)` (`\eqref{order6}`): `q` receives a color at least as large as `v`. -/
  order6 : ∀ (v : V) (i : ℕ) (hi : i + 1 < k),
    0 ≤ y ⟨i, Nat.lt_of_succ_lt hi⟩ q - y ⟨i, Nat.lt_of_succ_lt hi⟩ v

/-- Objective of the partial-ordering GCP model (Section 3.1): `1 + ∑ i, y i q`. -/
@[expose] def PartialOrderGCPSol.gcpObj {V : Type*} {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
    {q : V} (sol : PartialOrderGCPSol G k hk q) : ℤ :=
  1 + ∑ i : Fin k, sol.y i q

theorem PartialOrderGCPSol.gcpObj_def {V : Type*} {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
    {q : V} (sol : PartialOrderGCPSol G k hk q) :
    sol.gcpObj = 1 + ∑ i : Fin k, sol.y i q := rfl

/-- Feasible solution to model `(M1P)` (`(18)`–`(25)`) for equitable `p`-coloring (`1 ≤ p`). -/
structure M1PSol {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) extends
    PartialOrderBaseSol G p hp where
  /-- Binary indicator `v i = 1` when color class `i` has size `⌈n / p⌉`. -/
  v : Fin p → ℤ
  /-- Binary indicator `w i = 1` when color class `i` has size `⌊n / p⌋`. -/
  w : Fin p → ℤ
  v_bin : ∀ i : Fin p, v i = 0 ∨ v i = 1
  w_bin : ∀ i : Fin p, w i = 0 ∨ w i = 1
  /-- Constraint `(23)` (`\eqref{eq_order6}`): cardinality of color class `i` (`1 ≤ i < p`). -/
  eq_order6 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hip : i < p),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hip⟩ x) -
      ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ * v ⟨i, hip⟩ -
      ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ * w ⟨i, hip⟩ = 0
  /-- Constraint `(24)` (`\eqref{eq_order7}`): cardinality of color class `0`. -/
  eq_order7 : (∑ x : V, y ⟨0, hp⟩ x) + ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉ * v ⟨0, hp⟩ +
    ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ * w ⟨0, hp⟩ = (Fintype.card V : ℤ)
  /-- Constraint `(25)` (`\eqref{eq_order8}`): `v i + w i = 1`. -/
  eq_order8 : ∀ i : Fin p, v i + w i = 1

/-- Forget the auxiliary cardinality indicators `v, w` of `M1PSol`. -/
abbrev M1PSol.toBaseSol {V : Type*} [Fintype V] {G : SimpleGraph V} {p : ℕ} {hp : 1 ≤ p}
    (sol : M1PSol G p hp) : PartialOrderBaseSol G p hp :=
  sol.toPartialOrderBaseSol

/-- Feasible solution to the reduced model `(M1P')` (`(23')`–`(24'')`) obtained by eliminating
`v_i` and `w_i` from `(M1P)`. -/
structure M1PReducedSol {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) (hp : 1 ≤ p) extends
    PartialOrderBaseSol G p hp where
  eq_23_le : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hip : i < p),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hip⟩ x) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉
  eq_23_ge : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hip : i < p),
    ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hip⟩ x)
  eq_24_le : (Fintype.card V : ℤ) - (∑ x : V, y ⟨0, hp⟩ x) ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉
  eq_24_ge : ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ (Fintype.card V : ℤ) - (∑ x : V, y ⟨0, hp⟩ x)

/-- Feasible integer solution to model `(M1)` (`(26)`–`(33)`) with upper bound `k` on the
number of colors (`1 ≤ k`) and big-`M` parameter `M : ℤ`. -/
structure M1Sol {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (M : ℤ) extends
    PartialOrderBaseSol G k hk where
  /-- Big-`M` binary slack `v i = 1` when color class `i` is empty (`1 ≤ i < k`). -/
  v : Fin k → ℤ
  v_bin : ∀ i : Fin k, v i = 0 ∨ v i = 1
  /-- Constraint `(31)` (`\eqref{eqN_order6}`): `u i ≤ u 0` for `1 ≤ i < k`. -/
  eqN_order6 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) +
      (∑ x : V, y ⟨0, hk⟩ x) ≤ (Fintype.card V : ℤ)
  /-- Constraint `(32)` (`\eqref{eqN_order7}`): `u 0 - 1 - M * v i ≤ u i` for `1 ≤ i < k`. -/
  eqN_order7 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (Fintype.card V : ℤ) - 1 ≤ (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) +
      (∑ x : V, y ⟨0, hk⟩ x) + M * v ⟨i, hik⟩
  /-- Constraint `(33)` (`\eqref{eqN_order8}`): `u i + M * v i ≤ M` for `1 ≤ i < k`. -/
  eqN_order8 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) + M * v ⟨i, hik⟩ ≤ M

/-- Project `M1Sol` to `PartialOrderBaseSol`. -/
abbrev M1Sol.toBaseSol {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ}
    (sol : M1Sol G k hk M) : PartialOrderBaseSol G k hk :=
  sol.toPartialOrderBaseSol

/-- Objective of model `(M1)` (Section 3.3): cardinality `n - ∑ x, y 0 x` of color class `0`. -/
@[expose] def M1Sol.obj {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ}
    (sol : M1Sol G k hk M) : ℤ :=
  (Fintype.card V : ℤ) - ∑ x : V, sol.y ⟨0, hk⟩ x

theorem M1Sol.obj_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k} {M : ℤ}
    (sol : M1Sol G k hk M) :
    sol.obj = (Fintype.card V : ℤ) - ∑ x : V, sol.y ⟨0, hk⟩ x := rfl

/-- Continuous rational LP relaxation of model `(M1)`. -/
structure M1RelaxedSol {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (M : ℚ) where
  /-- Relaxed order variables `y_{i, v} ∈ [0, 1]`. -/
  y : Fin k → V → ℚ
  /-- Relaxed order variables `z_{v, i} ∈ [0, 1]`. -/
  z : V → Fin k → ℚ
  /-- Relaxed big-`M` slack variables `v_i ∈ [0, 1]`. -/
  v : Fin k → ℚ
  y_nonneg : ∀ (i : Fin k) (x : V), 0 ≤ y i x
  y_le_one : ∀ (i : Fin k) (x : V), y i x ≤ 1
  z_nonneg : ∀ (x : V) (i : Fin k), 0 ≤ z x i
  z_le_one : ∀ (x : V) (i : Fin k), z x i ≤ 1
  v_nonneg : ∀ i : Fin k, 0 ≤ v i
  v_le_one : ∀ i : Fin k, v i ≤ 1
  eqN_order1 : ∀ x : V, z x ⟨0, hk⟩ = 0
  eqN_order2 : ∀ x : V, y ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ x = 0
  eqN_order3 : ∀ (x : V) (i : ℕ) (hi : i + 1 < k),
    0 ≤ y ⟨i, Nat.lt_of_succ_lt hi⟩ x - y ⟨i + 1, hi⟩ x
  eqN_order4 : ∀ (x : V) (i : ℕ) (hi : i + 1 < k),
    y ⟨i, Nat.lt_of_succ_lt hi⟩ x + z x ⟨i + 1, hi⟩ = 1
  eqN_order5 : ∀ {x₁ x₂ : V}, G.Adj x₁ x₂ → ∀ i : Fin k, 1 ≤ y i x₁ + z x₁ i + y i x₂ + z x₂ i
  eqN_order6 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) +
      (∑ x : V, y ⟨0, hk⟩ x) ≤ (Fintype.card V : ℚ)
  eqN_order7 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (Fintype.card V : ℚ) - 1 ≤ (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) +
      (∑ x : V, y ⟨0, hk⟩ x) + M * v ⟨i, hik⟩
  eqN_order8 : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
    (∑ x : V, y ⟨i - 1, by omega⟩ x) - (∑ x : V, y ⟨i, hik⟩ x) + M * v ⟨i, hik⟩ ≤ M

/-- LP relaxation objective `n - ∑ x, y 0 x` of `M1RelaxedSol`. -/
@[expose] def M1RelaxedSol.obj {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
    {M : ℚ} (sol : M1RelaxedSol G k hk M) : ℚ :=
  (Fintype.card V : ℚ) - ∑ x : V, sol.y ⟨0, hk⟩ x

theorem M1RelaxedSol.obj_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {hk : 1 ≤ k}
    {M : ℚ} (sol : M1RelaxedSol G k hk M) :
    sol.obj = (Fintype.card V : ℚ) - ∑ x : V, sol.y ⟨0, hk⟩ x := rfl

/-! ### Section 3.4: Revisited Assignment Models `(M2)` and `(M2P)` -/

/-- Feasible integer solution to model `(M2)` (`(34)`–`(39)`, `\eqref{asgnRev1}`–
`\eqref{asgnRev6}`) for upper-bounding the maximum cardinality of an equitable color class. -/
structure M2Sol {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (M : ℤ) where
  /-- Binary vertex-to-color assignment indicators `x_{u, i} ∈ {0, 1}`. -/
  x : V → Fin k → ℤ
  /-- Binary big-`M` slack indicators `v_i ∈ {0, 1}` for empty color classes. -/
  v : Fin k → ℤ
  /-- Binary color-activation indicators `w_i ∈ {0, 1}`. -/
  w : Fin k → ℤ
  x_bin : ∀ u : V, ∀ i : Fin k, x u i = 0 ∨ x u i = 1
  v_bin : ∀ i : Fin k, v i = 0 ∨ v i = 1
  w_bin : ∀ i : Fin k, w i = 0 ∨ w i = 1
  asgnRev1 : ∀ u : V, ∑ i : Fin k, x u i = 1
  asgnRev2 : ∀ {u₁ u₂ : V}, G.Adj u₁ u₂ → ∀ i : Fin k, x u₁ i + x u₂ i - w i ≤ 0
  asgnRev3 : ∀ i : Fin k, (h : i.1 + 1 < k) → w ⟨i.1 + 1, h⟩ - w i ≤ 0
  asgnRev4 : ∀ i : Fin k, (hk : 1 ≤ k) → ∑ u : V, x u i - ∑ u : V, x u ⟨0, hk⟩ ≤ 0
  asgnRev5 : ∀ i : Fin k, (hk : 1 ≤ k) → 1 ≤ i.1 →
    -1 ≤ ∑ u : V, x u i - ∑ u : V, x u ⟨0, hk⟩ + M * v i
  asgnRev6 : ∀ i : Fin k, 1 ≤ i.1 → ∑ u : V, x u i + M * v i ≤ M

/-- Objective value `∑_{u ∈ V} x_{u, 0}` of a feasible solution to `(M2)`. -/
@[expose] def M2Sol.obj {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {M : ℤ}
    (sol : M2Sol G k M) (hk : 1 ≤ k) : ℤ :=
  ∑ u : V, sol.x u ⟨0, hk⟩

theorem M2Sol.obj_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {M : ℤ}
    (sol : M2Sol G k M) (hk : 1 ≤ k) :
    sol.obj hk = ∑ u : V, sol.x u ⟨0, hk⟩ := rfl

/-- Feasible fractional solution to the continuous LP relaxation of model `(M2)`. -/
structure M2RelaxedSol {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (M : ℚ) where
  /-- Relaxed vertex-to-color assignment variables `x_{u, i} ∈ [0, 1]`. -/
  x : V → Fin k → ℚ
  /-- Relaxed big-`M` slack variables `v_i ∈ [0, 1]`. -/
  v : Fin k → ℚ
  /-- Relaxed color-activation variables `w_i ∈ [0, 1]`. -/
  w : Fin k → ℚ
  x_bounds : ∀ u i, 0 ≤ x u i ∧ x u i ≤ 1
  v_bounds : ∀ i, 0 ≤ v i ∧ v i ≤ 1
  w_bounds : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  asgnRev1 : ∀ u : V, ∑ i : Fin k, x u i = 1
  asgnRev2 : ∀ {u₁ u₂ : V}, G.Adj u₁ u₂ → ∀ i : Fin k, x u₁ i + x u₂ i - w i ≤ 0
  asgnRev3 : ∀ i : Fin k, (h : i.1 + 1 < k) → w ⟨i.1 + 1, h⟩ - w i ≤ 0
  asgnRev4 : ∀ i : Fin k, (hk : 1 ≤ k) → ∑ u : V, x u i - ∑ u : V, x u ⟨0, hk⟩ ≤ 0
  asgnRev5 : ∀ i : Fin k, (hk : 1 ≤ k) → 1 ≤ i.1 →
    -1 ≤ ∑ u : V, x u i - ∑ u : V, x u ⟨0, hk⟩ + M * v i
  asgnRev6 : ∀ i : Fin k, 1 ≤ i.1 → ∑ u : V, x u i + M * v i ≤ M

/-- Rational objective value `∑_{u ∈ V} x_{u, 0}` of a continuous relaxation solution. -/
@[expose] def M2RelaxedSol.obj {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {M : ℚ}
    (sol : M2RelaxedSol G k M) (hk : 1 ≤ k) : ℚ :=
  ∑ u : V, sol.x u ⟨0, hk⟩

theorem M2RelaxedSol.obj_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {M : ℚ}
    (sol : M2RelaxedSol G k M) (hk : 1 ≤ k) :
    sol.obj hk = ∑ u : V, sol.x u ⟨0, hk⟩ := rfl

/-- Feasible integer solution to model `(M2P)` (`(40)`–`(44)`, `\eqref{asgnRevP1}`–
`\eqref{asgnRevP5}`) for deciding whether `G` admits an equitable `p`-coloring. -/
structure M2PSol {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) where
  /-- Binary vertex-to-color assignment indicators `x_{u, i} ∈ {0, 1}`. -/
  x : V → Fin p → ℤ
  /-- Binary color-activation indicators `w_i ∈ {0, 1}`. -/
  w : Fin p → ℤ
  x_bin : ∀ u : V, ∀ i : Fin p, x u i = 0 ∨ x u i = 1
  w_bin : ∀ i : Fin p, w i = 0 ∨ w i = 1
  asgnRevP1 : ∀ u : V, ∑ i : Fin p, x u i = 1
  asgnRevP2 : ∀ {u₁ u₂ : V}, G.Adj u₁ u₂ → ∀ i : Fin p, x u₁ i + x u₂ i - w i ≤ 0
  asgnRevP3 : ∀ i : Fin p, (h : i.1 + 1 < p) → w ⟨i.1 + 1, h⟩ - w i ≤ 0
  asgnRevP4 : ∀ i : Fin p, ∑ u : V, x u i ≤ ⌈(Fintype.card V : ℚ) / (p : ℚ)⌉
  asgnRevP5 : ∀ i : Fin p, ⌊(Fintype.card V : ℚ) / (p : ℚ)⌋ ≤ ∑ u : V, x u i

/-! ### Section 4.2: Queen's Graph Family -/

/-- The `k × k` queen's graph on `Fin k × Fin k` (`Section 4.2`, `queen k_k`), recalling the
canonical `Combinatorics.Chessboard.queenGraphFin` carrier. -/
abbrev queenGraphFin (k : ℕ) : SimpleGraph (Fin k × Fin k) :=
  Combinatorics.Chessboard.queenGraphFin k

end Papers.arxiv_2106_03409
