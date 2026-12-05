module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00276.AbelianCayleySporadic
public import Papers.arxiv_2112_00276.FarConnected
public import Papers.arxiv_2112_00276.IcosahedronClebschSchlafli
public import Papers.arxiv_2112_00276.PGL2SevenSporadicGraph
public import Papers.arxiv_2112_00276.PSL2ThirteenSporadic

import Mathlib.Basic.Countable.Small
import Mathlib.Data.Set.Countable

/-!
# Small Parameters `(k, t)` Classification, Product Realizations, and Uniqueness

This module formalizes the small-parameter table (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`), non-trivial
product realizations, connected isomorphism uniqueness characterizations, smallest open parameter
verification, and joint non-vacuity checks from Conder, Schillewaert, and Verret, *Parameters for
certain locally-regular graphs* (`arXiv:2112.00276v1`), proved under standard Lean axioms.

## Main declarations

- Product and uniqueness predicates (`ExistsNontrivialBoxProdKTRegular`,
  `ExistsNontrivialLexProdKTRegular`, `ExistsNontrivialTensorProdKTRegular`,
  `HasUniqueConnectedKTRegular`) and `Type* → Type 0` uniqueness transfer.
- Bold uniqueness characterizations (`hasUniqueConnectedKTRegular_pred`,
  `existsNontrivialLexProd_and_unique_of_dvd_of_le`, `hasUniqueConnectedKTRegular_five_two`).
- Full grid classification (`table1_cell_classification`, `table1_existsKTRegular_iff`), smallest
  open case (`existsKTRegular_iff_of_le_ten`, `existsKTRegular_eleven_iff_of_ne_six`), and joint
  non-vacuity (`intended_domain_joint_nonvacuity`).

## Source correspondence

`main.tex` (Sections 5--6, lines 414--478):
- Table 1 (lines 417--454): `not_existsKTRegular_of_lt_or_odd`,
  `Table1DiagonalForbidden`, `table1DiagonalForbidden_props`, `ExistsNontrivialBoxProdKTRegular`,
  `ExistsNontrivialLexProdKTRegular`, `ExistsNontrivialTensorProdKTRegular`, `Table1BoxProdPairs`,
  `table1BoxProdPairs_props`, `Table1BoldLexPairs`, `table1BoldLexPairs_props`,
  `Table1UnboldedLexPairs`, `table1UnboldedLexPairs_props`,
  `existsNontrivialTensorProdKTRegular_nine_four`,
  `existsNontrivialTensorProdKTRegular_sixteen_nine`, `Table1SporadicPairs`,
  `table1SporadicPairs_props`, `HasUniqueConnectedKTRegular`, `Table1OpenPairs`,
  `table1OpenPairs_admissible_and_below_diagonal_bound`, `table1_cell_classification`,
  `table1_existsKTRegular_iff`.
- Section 6 (lines 458--478): `existsKTRegular_iff_of_le_ten`,
  `existsKTRegular_eleven_iff_of_ne_six`, `hasUniqueConnectedKTRegular_pred`,
  `existsNontrivialLexProd_and_unique_of_dvd_of_le`, `hasUniqueConnectedKTRegular_five_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00276
open SimpleGraph
open scoped MatrixGroups

/-! ### 1. Non-Trivial Product Realizations and Connected Isomorphism Uniqueness -/

private def stepBall {V : Type*} (G : SimpleGraph V) (v₀ : V) : ℕ → Set V
  | 0 => {v₀}
  | n + 1 => stepBall G v₀ n ∪ ⋃ u ∈ stepBall G v₀ n, G.neighborSet u
private lemma stepBall_finite {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ v : V, (G.neighborSet v).Finite) (v₀ : V) : ∀ n : ℕ, (stepBall G v₀ n).Finite
  | 0 => Set.finite_singleton v₀
  | n + 1 =>
    (stepBall_finite hfin v₀ n).union ((stepBall_finite hfin v₀ n).biUnion fun u _ ↦ hfin u)
private lemma walk_mem_stepBall {V : Type*} {G : SimpleGraph V} {v₀ a b : V} (p : G.Walk a b) :
    ∀ {n : ℕ}, a ∈ stepBall G v₀ n → b ∈ stepBall G v₀ (n + p.length) := by
  induction p with
  | nil => intro _ ha; simpa using ha
  | @cons _ u _ hadj q ih =>
    intro n ha; rw [Walk.length_cons, show n + (q.length + 1) = n + 1 + q.length by omega]
    exact ih (Or.inr (Set.mem_biUnion ha hadj))

/-- Every connected `(k, t)`-regular graph on `V : Type*` is isomorphic to one in `Type 0`. -/
theorem exists_iso_type_zero_of_connected_isKTRegular {V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hconn : G.Connected) (hG : IsKTRegular G k t) :
    ∃ (W : Type) (H : SimpleGraph W), H.Connected ∧ IsKTRegular H k t ∧ Nonempty (G ≃g H) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, stepBall G v₀ n := by
    ext v; refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩; obtain ⟨p⟩ := hconn.preconnected v₀ v
    exact Set.mem_iUnion.mpr ⟨0 + p.length, walk_mem_stepBall p rfl⟩
  have _ : Countable V := Set.countable_univ_iff.mp
    (huniv ▸ Set.countable_iUnion fun n ↦ (stepBall_finite hG.finite_neighborSet v₀ n).countable)
  let _ : Small.{0} V := Countable.toSmall V; let eV : V ≃ Shrink.{0} V := equivShrink.{0} V
  let H : SimpleGraph (Shrink.{0} V) := G.comap eV.symm
  let e : G ≃g H := { toEquiv := eV, map_rel_iff' := by simp [H] }
  have _ : Nonempty (Shrink.{0} V) := Nonempty.map eV ⟨v₀⟩
  exact ⟨Shrink.{0} V, H, ⟨hconn.preconnected.map e.toHom e.surjective⟩,
    (Iso.isKTRegular_iff e).mp hG, ⟨e⟩⟩

/-- Connected `(k, t)`-regular graph realized as a non-trivial Cartesian product `G □ H`. -/
def ExistsNontrivialBoxProdKTRegular (k t : ℕ) : Prop :=
  ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ : ℕ),
    G.Connected ∧ H.Connected ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k = k₁ + k₂ ∧
      IsKTRegular G k₁ t ∧ IsKTRegular H k₂ t ∧ (G □ H).Connected ∧ IsKTRegular (G □ H) k t
/-- Definitional unfolding of `ExistsNontrivialBoxProdKTRegular`. -/
theorem existsNontrivialBoxProdKTRegular_def (k t : ℕ) : ExistsNontrivialBoxProdKTRegular k t =
    ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ : ℕ),
      G.Connected ∧ H.Connected ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k = k₁ + k₂ ∧ IsKTRegular G k₁ t ∧
        IsKTRegular H k₂ t ∧ (G □ H).Connected ∧ IsKTRegular (G □ H) k t := by rfl
@[simp, grind =] theorem existsNontrivialBoxProdKTRegular_iff {k t : ℕ} :
    ExistsNontrivialBoxProdKTRegular k t ↔
      ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ : ℕ),
        G.Connected ∧ H.Connected ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k = k₁ + k₂ ∧ IsKTRegular G k₁ t ∧
          IsKTRegular H k₂ t ∧ (G □ H).Connected ∧ IsKTRegular (G □ H) k t := by rfl

/-- Every non-trivial Cartesian product realization witnesses `ExistsKTRegular k t`. -/
theorem ExistsNontrivialBoxProdKTRegular.existsKTRegular {k t : ℕ}
    (h : ExistsNontrivialBoxProdKTRegular k t) : ExistsKTRegular k t := by
  obtain ⟨V, W, G, H, _, _, _, _, _, _, _, _, _, hc, hr⟩ :=
    existsNontrivialBoxProdKTRegular_iff.mp h
  exact existsKTRegular_iff.mpr ⟨V × W, hc.nonempty, G □ H, hr⟩

/-- Connected `(k₁, t)`- and `(k₂, t)`-regular graphs (`1 ≤ k₁, k₂`) realize `(k₁ + k₂, t)`. -/
theorem ExistsNontrivialBoxProdKTRegular.of_connected {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k₁ k₂ t : ℕ} (hG_conn : G.Connected) (hH_conn : H.Connected)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hG : IsKTRegular G k₁ t) (hH : IsKTRegular H k₂ t) :
    ExistsNontrivialBoxProdKTRegular (k₁ + k₂) t := by
  obtain ⟨V₀, G₀, hG₀_conn, hG₀, _⟩ := exists_iso_type_zero_of_connected_isKTRegular hG_conn hG
  obtain ⟨W₀, H₀, hH₀_conn, hH₀, _⟩ := exists_iso_type_zero_of_connected_isKTRegular hH_conn hH
  exact existsNontrivialBoxProdKTRegular_iff.mpr ⟨V₀, W₀, G₀, H₀, k₁, k₂, hG₀_conn, hH₀_conn, hk₁,
    hk₂, rfl, hG₀, hH₀, hG₀_conn.boxProd hH₀_conn, hG₀.boxProd hH₀⟩

/-- Positive-valency `(k₁, t)` and `(k₂, t)` existence witnesses combine via `□`. -/
theorem ExistsNontrivialBoxProdKTRegular.of_existsKTRegular {k₁ k₂ t : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h₁ : ExistsKTRegular k₁ t) (h₂ : ExistsKTRegular k₂ t) :
    ExistsNontrivialBoxProdKTRegular (k₁ + k₂) t := by
  obtain ⟨_, _, hc₁, hG⟩ := existsKTRegular_iff_connected.mp h₁
  obtain ⟨_, _, hc₂, hH⟩ := existsKTRegular_iff_connected.mp h₂
  exact .of_connected hc₁ hc₂ hk₁ hk₂ hG hH

/-- Connected `(k, t)`-regular graph realized as `G.lexProd (⊥ : SimpleGraph (Fin m))` (`2 ≤ m`). -/
def ExistsNontrivialLexProdKTRegular (k t : ℕ) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (k₀ t₀ m : ℕ),
    G.Connected ∧ 1 ≤ k₀ ∧ 2 ≤ m ∧ k = k₀ * m ∧ t = t₀ * m ∧ IsKTRegular G k₀ t₀ ∧
      (G.lexProd (⊥ : SimpleGraph (Fin m))).Connected ∧
      IsKTRegular (G.lexProd (⊥ : SimpleGraph (Fin m))) k t
/-- Definitional unfolding of `ExistsNontrivialLexProdKTRegular`. -/
theorem existsNontrivialLexProdKTRegular_def (k t : ℕ) : ExistsNontrivialLexProdKTRegular k t =
    ∃ (V : Type) (G : SimpleGraph V) (k₀ t₀ m : ℕ),
      G.Connected ∧ 1 ≤ k₀ ∧ 2 ≤ m ∧ k = k₀ * m ∧ t = t₀ * m ∧ IsKTRegular G k₀ t₀ ∧
        (G.lexProd (⊥ : SimpleGraph (Fin m))).Connected ∧
        IsKTRegular (G.lexProd (⊥ : SimpleGraph (Fin m))) k t := by rfl
@[simp, grind =] theorem existsNontrivialLexProdKTRegular_iff {k t : ℕ} :
    ExistsNontrivialLexProdKTRegular k t ↔
      ∃ (V : Type) (G : SimpleGraph V) (k₀ t₀ m : ℕ),
        G.Connected ∧ 1 ≤ k₀ ∧ 2 ≤ m ∧ k = k₀ * m ∧ t = t₀ * m ∧ IsKTRegular G k₀ t₀ ∧
          (G.lexProd (⊥ : SimpleGraph (Fin m))).Connected ∧
          IsKTRegular (G.lexProd (⊥ : SimpleGraph (Fin m))) k t := by rfl

/-- Every non-trivial lexicographic product realization witnesses `ExistsKTRegular k t`. -/
theorem ExistsNontrivialLexProdKTRegular.existsKTRegular {k t : ℕ}
    (h : ExistsNontrivialLexProdKTRegular k t) : ExistsKTRegular k t := by
  obtain ⟨V, G, _, _, m, _, _, _, _, _, _, hc, hr⟩ := existsNontrivialLexProdKTRegular_iff.mp h
  exact existsKTRegular_iff.mpr ⟨V × Fin m, hc.nonempty, G.lexProd (⊥ : SimpleGraph (Fin m)), hr⟩

/-- Connected `(k₀, t₀)`-regular `G` (`1 ≤ k₀`) and `2 ≤ m` yield `G.lexProd ⊥`. -/
theorem ExistsNontrivialLexProdKTRegular.of_connected {V : Type*} {G : SimpleGraph V} {k₀ t₀ m : ℕ}
    (hG_conn : G.Connected) (hk₀ : 1 ≤ k₀) (hm : 2 ≤ m) (hG : IsKTRegular G k₀ t₀) :
    ExistsNontrivialLexProdKTRegular (k₀ * m) (t₀ * m) := by
  obtain ⟨V₀, G₀, hG₀_conn, hG₀, _⟩ := exists_iso_type_zero_of_connected_isKTRegular hG_conn hG
  obtain ⟨v₀⟩ := hG₀_conn.nonempty
  have hpos : 0 < (G₀.neighborSet v₀).ncard := by rw [hG₀.ncard_neighborSet v₀]; omega
  obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (hG₀.finite_neighborSet v₀)).mp hpos
  have _ : Nontrivial V₀ := ⟨⟨v₀, w₀, hw₀.ne⟩⟩
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  exact existsNontrivialLexProdKTRegular_iff.mpr ⟨V₀, G₀, k₀, t₀, m, hG₀_conn, hk₀, hm, rfl, rfl,
    hG₀, hG₀_conn.lexProd_of_nontrivial _, hG₀.lexProd_bot_fin m⟩

/-- Connected `(k, t)`-regular graph realized as `G.tensorProd H` with `2 ≤ k₁, k₂`. -/
def ExistsNontrivialTensorProdKTRegular (k t : ℕ) : Prop :=
  ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ s₁ s₂ : ℕ),
    G.Connected ∧ H.Connected ∧ 2 ≤ k₁ ∧ 2 ≤ k₂ ∧ k = k₁ * k₂ ∧ t = s₁ * s₂ ∧
      IsKTRegular G k₁ s₁ ∧ IsKTRegular H k₂ s₂ ∧
      (G.tensorProd H).Connected ∧ IsKTRegular (G.tensorProd H) k t
/-- Definitional unfolding of `ExistsNontrivialTensorProdKTRegular`. -/
theorem existsNontrivialTensorProdKTRegular_def (k t : ℕ) :
    ExistsNontrivialTensorProdKTRegular k t =
      ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ s₁ s₂ : ℕ),
        G.Connected ∧ H.Connected ∧ 2 ≤ k₁ ∧ 2 ≤ k₂ ∧ k = k₁ * k₂ ∧ t = s₁ * s₂ ∧
          IsKTRegular G k₁ s₁ ∧ IsKTRegular H k₂ s₂ ∧
          (G.tensorProd H).Connected ∧ IsKTRegular (G.tensorProd H) k t := by rfl
@[simp, grind =] theorem existsNontrivialTensorProdKTRegular_iff {k t : ℕ} :
    ExistsNontrivialTensorProdKTRegular k t ↔
      ∃ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (k₁ k₂ s₁ s₂ : ℕ),
        G.Connected ∧ H.Connected ∧ 2 ≤ k₁ ∧ 2 ≤ k₂ ∧ k = k₁ * k₂ ∧ t = s₁ * s₂ ∧
          IsKTRegular G k₁ s₁ ∧ IsKTRegular H k₂ s₂ ∧
          (G.tensorProd H).Connected ∧ IsKTRegular (G.tensorProd H) k t := by rfl

/-- Every non-trivial tensor product realization witnesses `ExistsKTRegular k t`. -/
theorem ExistsNontrivialTensorProdKTRegular.existsKTRegular {k t : ℕ}
    (h : ExistsNontrivialTensorProdKTRegular k t) : ExistsKTRegular k t := by
  obtain ⟨V, W, G, H, _, _, _, _, _, _, _, _, _, _, _, _, hc, hr⟩ :=
    existsNontrivialTensorProdKTRegular_iff.mp h
  exact existsKTRegular_iff.mpr ⟨V × W, hc.nonempty, G.tensorProd H, hr⟩

/-- Existence and isomorphism uniqueness of a connected `(k, t)`-regular simple graph. -/
def HasUniqueConnectedKTRegular (k t : ℕ) : Prop :=
  ExistsKTRegular k t ∧ ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
    G₁.Connected → IsKTRegular G₁ k t → G₂.Connected → IsKTRegular G₂ k t → Nonempty (G₁ ≃g G₂)
/-- Definitional unfolding of `HasUniqueConnectedKTRegular`. -/
theorem hasUniqueConnectedKTRegular_def (k t : ℕ) : HasUniqueConnectedKTRegular k t =
    (ExistsKTRegular k t ∧ ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.Connected → IsKTRegular G₁ k t → G₂.Connected → IsKTRegular G₂ k t →
        Nonempty (G₁ ≃g G₂)) := by rfl
@[simp, grind =] theorem hasUniqueConnectedKTRegular_iff {k t : ℕ} :
    HasUniqueConnectedKTRegular k t ↔
      ExistsKTRegular k t ∧ ∀ (V₁ V₂ : Type) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.Connected → IsKTRegular G₁ k t → G₂.Connected → IsKTRegular G₂ k t →
          Nonempty (G₁ ≃g G₂) := by rfl

/-- Existence projection from `HasUniqueConnectedKTRegular k t`. -/
theorem HasUniqueConnectedKTRegular.existsKTRegular {k t : ℕ}
    (h : HasUniqueConnectedKTRegular k t) : ExistsKTRegular k t :=
  (hasUniqueConnectedKTRegular_iff.mp h).1

/-- Universe-polymorphic uniqueness transfer for connected `(k, t)`-regular graphs. -/
theorem HasUniqueConnectedKTRegular.nonempty_iso {k t : ℕ} (huniq : HasUniqueConnectedKTRegular k t)
    {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (hconn₁ : G₁.Connected)
    (hG₁ : IsKTRegular G₁ k t) (hconn₂ : G₂.Connected) (hG₂ : IsKTRegular G₂ k t) :
    Nonempty (G₁ ≃g G₂) := by
  obtain ⟨W₁, H₁, hc₁, hr₁, ⟨e₁⟩⟩ := exists_iso_type_zero_of_connected_isKTRegular hconn₁ hG₁
  obtain ⟨W₂, H₂, hc₂, hr₂, ⟨e₂⟩⟩ := exists_iso_type_zero_of_connected_isKTRegular hconn₂ hG₂
  obtain ⟨f⟩ := (hasUniqueConnectedKTRegular_iff.mp huniq).2 W₁ W₂ H₁ H₂ hc₁ hr₁ hc₂ hr₂
  exact ⟨e₁.trans (f.trans e₂.symm)⟩

/-! ### 2. Uniqueness Characterizations for Complete, Complete Multipartite, and `(5, 2)` Graphs -/

private lemma connected_completeGraph_fin_succ (n : ℕ) :
    (completeGraph (Fin (n + 1))).Connected := ⟨fun _ _ ↦ reachable_top⟩

/-- For `1 ≤ k`, `G` is connected `(k, k - 1)`-regular iff `G ≃g completeGraph (Fin (k + 1))`. -/
theorem connected_and_isKTRegular_pred_iff_nonempty_iso_completeGraph {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    G.Connected ∧ IsKTRegular G k (k - 1) ↔ Nonempty (G ≃g completeGraph (Fin (k + 1))) := by
  refine ⟨fun ⟨hc, hG⟩ ↦ nonempty_iso_completeGraph_of_connected_isKTRegular_pred hk hc hG,
    fun ⟨e⟩ ↦ ?_⟩
  have hK := connected_completeGraph_fin_succ k
  have _ : Nonempty V := Nonempty.map e.symm hK.nonempty
  exact ⟨⟨hK.preconnected.map e.symm.toHom e.symm.surjective⟩,
    (Iso.isKTRegular_iff e).mpr (isKTRegular_completeGraph_fin hk)⟩

/-- For `1 ≤ k`, `completeGraph (Fin (k + 1))` is the unique connected `(k, k - 1)`-regular. -/
theorem hasUniqueConnectedKTRegular_pred {k : ℕ} (hk : 1 ≤ k) :
    HasUniqueConnectedKTRegular k (k - 1) := by
  refine hasUniqueConnectedKTRegular_iff.mpr ⟨existsKTRegular_pred hk, fun _ _ _ _ c₁ h₁ c₂ h₂ ↦ ?_⟩
  obtain ⟨e₁⟩ := nonempty_iso_completeGraph_of_connected_isKTRegular_pred hk c₁ h₁
  obtain ⟨e₂⟩ := nonempty_iso_completeGraph_of_connected_isKTRegular_pred hk c₂ h₂
  exact ⟨e₁.trans e₂.symm⟩

/-- If `2 ≤ d`, `d ∣ k`, and `2 * d ≤ k`, `(k, k - d)` has a non-trivial `lexProd` realization. -/
theorem existsNontrivialLexProdKTRegular_sub_of_dvd {k d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ k)
    (hk : 2 * d ≤ k) : ExistsNontrivialLexProdKTRegular k (k - d) := by
  have hmul : k / d * d = k := Nat.div_mul_cancel hdvd
  have hq : 2 ≤ k / d := (Nat.le_div_iff_mul_le (by omega)).mpr hk
  have hlex := ExistsNontrivialLexProdKTRegular.of_connected
    (connected_completeGraph_fin_succ (k / d)) (by omega) hd
    (isKTRegular_completeGraph_fin (k := k / d) (by omega))
  rwa [hmul, Nat.sub_mul, one_mul, hmul] at hlex

/-- For `1 ≤ d`, `d ∣ k`, and `d ^ 2 - d + 1 ≤ k`, `G` is connected `(k, k - d)`-regular iff
`G` is isomorphic to `(completeGraph (Fin ((k + d) / d))).lexProd (⊥ : SimpleGraph (Fin d))`. -/
theorem connected_and_isKTRegular_sub_iff_nonempty_iso_completeMultipartite {V : Type*}
    {G : SimpleGraph V} {k d : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ k) (hk : d ^ 2 - d + 1 ≤ k) :
    G.Connected ∧ IsKTRegular G k (k - d) ↔
      Nonempty (G ≃g (completeGraph (Fin ((k + d) / d))).lexProd (⊥ : SimpleGraph (Fin d))) := by
  refine ⟨fun ⟨hc, hG⟩ ↦ (dvd_and_iso_completeMultipartite_of_isKTRegular_sub hd hc hG hk).2,
    fun ⟨e⟩ ↦ ?_⟩
  have hk_pos : 1 ≤ k := by have _ : d ≤ d ^ 2 := by nlinarith
                            omega
  have hmul : k / d * d = k := Nat.div_mul_cancel hdvd
  have hq_pos : 1 ≤ k / d :=
    (Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hk_pos hdvd)
  have hdiv : (k + d) / d = k / d + 1 := Nat.add_div_right k hd
  let M := (completeGraph (Fin ((k + d) / d))).lexProd (⊥ : SimpleGraph (Fin d))
  have _ : Nontrivial (Fin ((k + d) / d)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hM_conn : M.Connected :=
    (hdiv ▸ connected_completeGraph_fin_succ (k / d)).lexProd_of_nontrivial _
  have hM_reg : IsKTRegular M k (k - d) := by
    have hlex := (hdiv ▸ isKTRegular_completeGraph_fin hq_pos).lexProd_bot_fin d
    rwa [hmul, Nat.sub_mul, one_mul, hmul] at hlex
  have _ : Nonempty V := Nonempty.map e.symm hM_conn.nonempty
  exact ⟨⟨hM_conn.preconnected.map e.symm.toHom e.symm.surjective⟩,
    (Iso.isKTRegular_iff e).mpr hM_reg⟩

/-- If `2 ≤ d`, `d ∣ k`, and `d ^ 2 - d + 1 ≤ k`, `(k, k - d)` has a non-trivial `lexProd`
realization and a unique connected `(k, k - d)`-regular graph. -/
theorem existsNontrivialLexProd_and_unique_of_dvd_of_le {k d : ℕ} (hd : 2 ≤ d) (hdvd : d ∣ k)
    (hk : d ^ 2 - d + 1 ≤ k) :
    ExistsNontrivialLexProdKTRegular k (k - d) ∧ HasUniqueConnectedKTRegular k (k - d) := by
  have h2d : 2 * d ≤ k := by
    obtain ⟨q, rfl⟩ := hdvd; have _ : 2 * d ≤ d ^ 2 := by nlinarith
    rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq <;> [omega; omega; nlinarith]
  have hlex := existsNontrivialLexProdKTRegular_sub_of_dvd hd hdvd h2d
  refine ⟨hlex, hasUniqueConnectedKTRegular_iff.mpr ⟨hlex.existsKTRegular,
    fun _ _ _ _ c₁ h₁ c₂ h₂ ↦ ?_⟩⟩
  obtain ⟨e₁⟩ := (connected_and_isKTRegular_sub_iff_nonempty_iso_completeMultipartite
    (by omega) hdvd hk).mp ⟨c₁, h₁⟩
  obtain ⟨e₂⟩ := (connected_and_isKTRegular_sub_iff_nonempty_iso_completeMultipartite
    (by omega) hdvd hk).mp ⟨c₂, h₂⟩
  exact ⟨e₁.trans e₂.symm⟩

/-- The `12`-vertex icosahedral graph is the unique connected `(5, 2)`-regular simple graph. -/
theorem hasUniqueConnectedKTRegular_five_two : HasUniqueConnectedKTRegular 5 2 := by
  refine hasUniqueConnectedKTRegular_iff.mpr
    ⟨existsKTRegular_five_two, fun _ _ _ _ c₁ h₁ c₂ h₂ ↦ ?_⟩
  obtain ⟨e₁⟩ := connected_and_isKTRegular_five_two_iff_nonempty_iso_icosahedronGraph.mp ⟨c₁, h₁⟩
  obtain ⟨e₂⟩ := connected_and_isKTRegular_five_two_iff_nonempty_iso_icosahedronGraph.mp ⟨c₂, h₂⟩
  exact ⟨e₁.trans e₂.symm⟩

/-! ### 3. Explicit Verification of All Small-Parameter Categories (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`) -/

/-- Basic non-existence when `1 ≤ k` and `k < t + 1 ∨ Odd (k * t)`. -/
theorem not_existsKTRegular_of_lt_or_odd {k t : ℕ} (hk : 1 ≤ k) (h : k < t + 1 ∨ Odd (k * t)) :
    ¬ ExistsKTRegular k t := fun hex ↦ by
  obtain ⟨hlt, heven, _⟩ := t_add_one_le_and_even_of_existsKTRegular hk hex
  exact h.elim (fun _ ↦ by omega) (fun hodd ↦ (Nat.not_even_iff_odd.mpr hodd) heven)

/-- Eight admissible pairs `(k, t)` (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`) ruled out by `¬ (k - t) ∣ k`. -/
def Table1DiagonalForbidden : Set (ℕ × ℕ) :=
  {(7, 4), (8, 5), (10, 7), (11, 8), (13, 10), (14, 10), (14, 11), (16, 13)}
/-- Definitional unfolding of `Table1DiagonalForbidden`. -/
theorem table1DiagonalForbidden_def : Table1DiagonalForbidden =
    {(7, 4), (8, 5), (10, 7), (11, 8), (13, 10), (14, 10), (14, 11), (16, 13)} := by rfl
@[simp, grind =] theorem mem_table1DiagonalForbidden_iff {p : ℕ × ℕ} :
    p ∈ Table1DiagonalForbidden ↔ p = (7, 4) ∨ p = (8, 5) ∨ p = (10, 7) ∨ p = (11, 8) ∨
      p = (13, 10) ∨ p = (14, 10) ∨ p = (14, 11) ∨ p = (16, 13) := by rfl
private lemma not_existsKTRegular_of_sub_not_dvd {k t : ℕ} (ht : t < k)
    (hk : (k - t) ^ 2 - (k - t) + 1 ≤ k) (hndvd : ¬ (k - t) ∣ k) : ¬ ExistsKTRegular k t := by
  rw [show t = k - (k - t) by omega]; exact not_existsKTRegular_of_not_dvd (by omega) hk hndvd

/-- Every pair in `Table1DiagonalForbidden` is Handshaking-admissible yet non-realizable. -/
theorem table1DiagonalForbidden_props :
    ∀ p ∈ Table1DiagonalForbidden,
      1 ≤ p.1 ∧ p.2 + 1 ≤ p.1 ∧ Even (p.1 * p.2) ∧ ¬ ExistsKTRegular p.1 p.2 := by
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨by decide, by decide, by decide,
      not_existsKTRegular_of_sub_not_dvd (by decide) (by decide) (by decide)⟩

/-- Eleven pairs `(k, t)` (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`, `2 ≤ k - t`) with both a non-trivial
`lexProd` realization and connected isomorphism uniqueness. -/
def Table1BoldLexPairs : Set (ℕ × ℕ) :=
  {(4, 2), (6, 4), (8, 6), (9, 6), (10, 8), (12, 9), (12, 10), (14, 12), (15, 12), (16, 12),
    (16, 14)}
/-- Definitional unfolding of `Table1BoldLexPairs`. -/
theorem table1BoldLexPairs_def : Table1BoldLexPairs =
    {(4, 2), (6, 4), (8, 6), (9, 6), (10, 8), (12, 9), (12, 10), (14, 12), (15, 12), (16, 12),
      (16, 14)} := by rfl
@[simp, grind =] theorem mem_table1BoldLexPairs_iff {p : ℕ × ℕ} :
    p ∈ Table1BoldLexPairs ↔ p = (4, 2) ∨ p = (6, 4) ∨ p = (8, 6) ∨ p = (9, 6) ∨ p = (10, 8) ∨
      p = (12, 9) ∨ p = (12, 10) ∨ p = (14, 12) ∨ p = (15, 12) ∨ p = (16, 12) ∨
      p = (16, 14) := by rfl
private lemma existsNontrivialLexProd_and_unique_of_sub {k t : ℕ} (hd : 2 ≤ k - t)
    (hdvd : (k - t) ∣ k) (hk : (k - t) ^ 2 - (k - t) + 1 ≤ k) :
    ExistsNontrivialLexProdKTRegular k t ∧ HasUniqueConnectedKTRegular k t := by
  rw [show t = k - (k - t) by omega]
  exact existsNontrivialLexProd_and_unique_of_dvd_of_le hd hdvd hk

/-- All eleven pairs in `Table1BoldLexPairs` have non-trivial `lexProd` realizations and unique
connected `(k, t)`-regular graphs. -/
theorem table1BoldLexPairs_props :
    ∀ p ∈ Table1BoldLexPairs,
      ExistsNontrivialLexProdKTRegular p.1 p.2 ∧ HasUniqueConnectedKTRegular p.1 p.2 := by
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact existsNontrivialLexProd_and_unique_of_sub (by decide) (by decide) (by decide)

/-- Eight pairs `(k, t)` (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`) below the diagonal uniqueness bound
realized as non-trivial lexicographic products `K_r[K̄_m]`. -/
def Table1UnboldedLexPairs : Set (ℕ × ℕ) :=
  {(6, 3), (8, 4), (10, 5), (12, 6), (12, 8), (14, 7), (15, 10), (16, 8)}
/-- Definitional unfolding of `Table1UnboldedLexPairs`. -/
theorem table1UnboldedLexPairs_def : Table1UnboldedLexPairs =
    {(6, 3), (8, 4), (10, 5), (12, 6), (12, 8), (14, 7), (15, 10), (16, 8)} := by rfl
@[simp, grind =] theorem mem_table1UnboldedLexPairs_iff {p : ℕ × ℕ} :
    p ∈ Table1UnboldedLexPairs ↔ p = (6, 3) ∨ p = (8, 4) ∨ p = (10, 5) ∨ p = (12, 6) ∨
      p = (12, 8) ∨ p = (14, 7) ∨ p = (15, 10) ∨ p = (16, 8) := by rfl
private lemma existsNontrivialLexProdKTRegular_of_sub {k t : ℕ} (hd : 2 ≤ k - t)
    (hdvd : (k - t) ∣ k) (hk : 2 * (k - t) ≤ k) : ExistsNontrivialLexProdKTRegular k t := by
  rw [show t = k - (k - t) by omega]; exact existsNontrivialLexProdKTRegular_sub_of_dvd hd hdvd hk

/-- All eight pairs in `Table1UnboldedLexPairs` admit non-trivial `lexProd` realizations. -/
theorem table1UnboldedLexPairs_props :
    ∀ p ∈ Table1UnboldedLexPairs, ExistsNontrivialLexProdKTRegular p.1 p.2 := by
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact existsNontrivialLexProdKTRegular_of_sub (by decide) (by decide) (by decide)

private lemma exists_ne_both_fin_add_three {r : ℕ} (a b : Fin (r + 3)) :
    ∃ c : Fin (r + 3), a ≠ c ∧ c ≠ b := by
  let c₀ : Fin (r + 3) := ⟨0, by omega⟩; let c₁ : Fin (r + 3) := ⟨1, by omega⟩
  let c₂ : Fin (r + 3) := ⟨2, by omega⟩
  by_cases h0 : a ≠ c₀ ∧ c₀ ≠ b; · exact ⟨c₀, h0⟩
  by_cases h1 : a ≠ c₁ ∧ c₁ ≠ b; · exact ⟨c₁, h1⟩
  refine ⟨c₂, ?_, ?_⟩ <;>
    (intro heq; simp only [not_and_or, not_ne_iff, Fin.ext_iff, c₀, c₁, c₂] at h0 h1 heq; omega)

/-- Tensor products of complete graphs of order at least `3` are connected. -/
theorem connected_completeGraph_tensorProd_completeGraph (m n : ℕ) :
    ((completeGraph (Fin (m + 3))).tensorProd (completeGraph (Fin (n + 3)))).Connected := by
  refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
  obtain ⟨i₃, hi₁, hi₂⟩ := exists_ne_both_fin_add_three i₁ i₂
  obtain ⟨j₃, hj₁, hj₂⟩ := exists_ne_both_fin_add_three j₁ j₂
  have h₁ : ((completeGraph (Fin (m + 3))).tensorProd (completeGraph (Fin (n + 3)))).Adj
      (i₁, j₁) (i₃, j₃) := ⟨hi₁, hj₁⟩
  have h₂ : ((completeGraph (Fin (m + 3))).tensorProd (completeGraph (Fin (n + 3)))).Adj
      (i₃, j₃) (i₂, j₂) := ⟨hi₂, hj₂⟩
  exact h₁.reachable.trans h₂.reachable

/-- `K_{m+3} × K_{n+3}` realizes `((m + 2) * (n + 2), (m + 1) * (n + 1))` as a tensor product. -/
theorem existsNontrivialTensorProdKTRegular_completeGraph (m n : ℕ) :
    ExistsNontrivialTensorProdKTRegular ((m + 2) * (n + 2)) ((m + 1) * (n + 1)) := by
  have hG := isKTRegular_completeGraph_fin (k := m + 2) (by omega)
  have hH := isKTRegular_completeGraph_fin (k := n + 2) (by omega)
  exact existsNontrivialTensorProdKTRegular_iff.mpr
    ⟨Fin (m + 3), Fin (n + 3), completeGraph (Fin (m + 3)), completeGraph (Fin (n + 3)),
      m + 2, n + 2, m + 1, n + 1, connected_completeGraph_fin_succ (m + 2),
      connected_completeGraph_fin_succ (n + 2), by omega, by omega, rfl, rfl, hG, hH,
      connected_completeGraph_tensorProd_completeGraph m n, hG.tensorProd hH⟩

/-- Non-trivial tensor product realization of `(9, 4)` via `K_4 × K_4`. -/
theorem existsNontrivialTensorProdKTRegular_nine_four :
    ExistsNontrivialTensorProdKTRegular 9 4 := existsNontrivialTensorProdKTRegular_completeGraph 1 1
/-- Non-trivial tensor product realization of `(16, 9)` via `K_5 × K_5`. -/
theorem existsNontrivialTensorProdKTRegular_sixteen_nine :
    ExistsNontrivialTensorProdKTRegular 16 9 :=
  existsNontrivialTensorProdKTRegular_completeGraph 2 2

/-- The `51` pairs `(k, t)` (`1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`) realized via Cartesian products `G □ H`. -/
def Table1BoxProdPairs : Set (ℕ × ℕ) :=
  {p | p.1 ≤ 16 ∧
    ((p.2 = 0 ∧ 2 ≤ p.1) ∨ (p.2 = 1 ∧ 4 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 2 ∧ 6 ≤ p.1) ∨
      (p.2 = 3 ∧ 8 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 4 ∧ 10 ≤ p.1) ∨
      p = (12, 5) ∨ p = (16, 5) ∨ p = (14, 6) ∨ p = (15, 6) ∨ p = (16, 6) ∨ p = (16, 7))}
/-- Definitional unfolding of `Table1BoxProdPairs`. -/
theorem table1BoxProdPairs_def : Table1BoxProdPairs =
    {p | p.1 ≤ 16 ∧
      ((p.2 = 0 ∧ 2 ≤ p.1) ∨ (p.2 = 1 ∧ 4 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 2 ∧ 6 ≤ p.1) ∨
        (p.2 = 3 ∧ 8 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 4 ∧ 10 ≤ p.1) ∨ p = (12, 5) ∨ p = (16, 5) ∨
        p = (14, 6) ∨ p = (15, 6) ∨ p = (16, 6) ∨ p = (16, 7))} := by rfl
@[simp, grind =] theorem mem_table1BoxProdPairs_iff {p : ℕ × ℕ} :
    p ∈ Table1BoxProdPairs ↔ p.1 ≤ 16 ∧
      ((p.2 = 0 ∧ 2 ≤ p.1) ∨ (p.2 = 1 ∧ 4 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 2 ∧ 6 ≤ p.1) ∨
        (p.2 = 3 ∧ 8 ≤ p.1 ∧ Even p.1) ∨ (p.2 = 4 ∧ 10 ≤ p.1) ∨ p = (12, 5) ∨ p = (16, 5) ∨
        p = (14, 6) ∨ p = (15, 6) ∨ p = (16, 6) ∨ p = (16, 7)) := by rfl
private lemma boxOf {k₁ k₂ t : ℕ} (h₁ : ExistsKTRegular k₁ t) (h₂ : ExistsKTRegular k₂ t)
    (hk₁ : 1 ≤ k₁ := by omega) (hk₂ : 1 ≤ k₂ := by omega) :
    ExistsNontrivialBoxProdKTRegular (k₁ + k₂) t := .of_existsKTRegular hk₁ hk₂ h₁ h₂

/-- Every pair in `Table1BoxProdPairs` admits a non-trivial Cartesian product realization. -/
theorem table1BoxProdPairs_props :
    ∀ p ∈ Table1BoxProdPairs, ExistsNontrivialBoxProdKTRegular p.1 p.2 := by
  have h54 := existsKTRegular_succ 4; have h64 := existsKTRegular_six_four
  have h84 := (table1UnboldedLexPairs_props (8, 4) (by simp)).existsKTRegular
  have h94 := existsNontrivialTensorProdKTRegular_nine_four.existsKTRegular
  have h105 := (table1UnboldedLexPairs_props (10, 5) (by simp)).existsKTRegular
  have h86 := (table1BoldLexPairs_props (8, 6) (by simp)).1.existsKTRegular
  rintro p ⟨hk_hi, ⟨ht, hk⟩ | ⟨ht, hk, m, hm⟩ | ⟨ht, hk⟩ | ⟨ht, hk, m, hm⟩ | ⟨ht, hk⟩ |
      rfl | rfl | rfl | rfl | rfl | rfl⟩
  · rw [ht, show p.1 = 1 + (p.1 - 1) by omega]
    exact boxOf (existsKTRegular_succ 0) (existsKTRegular_of_even_of_sq_add_le Even.zero (by omega))
  · rw [ht, show p.1 = 2 + (2 * m - 2) by omega]
    exact boxOf (existsKTRegular_succ 1)
      (existsKTRegular_of_odd_of_even_of_sub_one_sq_le odd_one ⟨m - 1, by omega⟩ (by omega))
  · rw [ht]; have h3 := existsKTRegular_succ 2
    rcases (by omega : p.1 = 6 ∨ p.1 = 7 ∨ p.1 = 8 ∨ 9 ≤ p.1) with h6 | h7 | h8 | hk9
    · exact h6 ▸ boxOf h3 h3
    · exact h7 ▸ boxOf h3 (table1BoldLexPairs_props (4, 2) (by simp)).1.existsKTRegular
    · exact h8 ▸ boxOf h3 existsKTRegular_five_two
    · rw [show p.1 = 3 + (p.1 - 3) by omega]
      exact boxOf h3 (existsKTRegular_of_even_of_sq_add_le even_two (by omega))
  · rw [ht, show p.1 = 4 + (2 * m - 4) by omega]
    exact boxOf (existsKTRegular_succ 3)
      (existsKTRegular_of_odd_of_even_of_sub_one_sq_le ⟨1, rfl⟩ ⟨m - 2, by omega⟩ (by omega))
  · rcases p with ⟨k, t⟩; dsimp only at hk_hi ht hk; subst ht
    rcases (by omega : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [boxOf h54 h54, boxOf h54 h64, boxOf h64 h64, boxOf h54 h84, boxOf h64 h84,
      boxOf h64 h94, boxOf h84 h84]
  exacts [boxOf (existsKTRegular_succ 5) (existsKTRegular_succ 5),
    boxOf (existsKTRegular_succ 5) h105, boxOf (existsKTRegular_succ 6) (existsKTRegular_succ 6),
    boxOf (existsKTRegular_succ 6) h86, boxOf h86 h86,
    boxOf (existsKTRegular_succ 7) (existsKTRegular_succ 7)]

/-- The seven sporadic parameter pairs `(k, t)` in `1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`. -/
def Table1SporadicPairs : Set (ℕ × ℕ) :=
  {(5, 2), (10, 6), (13, 6), (14, 5), (14, 8), (15, 8), (16, 10)}
/-- Definitional unfolding of `Table1SporadicPairs`. -/
theorem table1SporadicPairs_def : Table1SporadicPairs =
    {(5, 2), (10, 6), (13, 6), (14, 5), (14, 8), (15, 8), (16, 10)} := by rfl
@[simp, grind =] theorem mem_table1SporadicPairs_iff {p : ℕ × ℕ} :
    p ∈ Table1SporadicPairs ↔ p = (5, 2) ∨ p = (10, 6) ∨ p = (13, 6) ∨ p = (14, 5) ∨
      p = (14, 8) ∨ p = (15, 8) ∨ p = (16, 10) := by rfl
/-- All seven pairs in `Table1SporadicPairs` admit `(k, t)`-regular simple graphs. -/
theorem table1SporadicPairs_props : ∀ p ∈ Table1SporadicPairs, ExistsKTRegular p.1 p.2 := by
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [existsKTRegular_five_two, existsKTRegular_ten_six, existsKTRegular_thirteen_six,
    existsKTRegular_fourteen_five, existsKTRegular_fourteen_eight, existsKTRegular_fifteen_eight,
    existsKTRegular_sixteen_ten]

/-! ### 4. Master Small-Parameter Dichotomy and Smallest Open Parameter Verification -/

/-- The five unresolved parameter pairs `(k, t)` in `1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`. -/
def Table1OpenPairs : Set (ℕ × ℕ) := {(11, 6), (12, 7), (13, 8), (14, 9), (16, 11)}
/-- Definitional unfolding of `Table1OpenPairs`. -/
theorem table1OpenPairs_def :
    Table1OpenPairs = {(11, 6), (12, 7), (13, 8), (14, 9), (16, 11)} := by rfl
@[simp, grind =] theorem mem_table1OpenPairs_iff {p : ℕ × ℕ} :
    p ∈ Table1OpenPairs ↔
      p = (11, 6) ∨ p = (12, 7) ∨ p = (13, 8) ∨ p = (14, 9) ∨ p = (16, 11) := by rfl
/-- Every `p ∈ Table1OpenPairs` is Handshaking-admissible with `p.1 - p.2 = 5` and `p.1 < 21`. -/
theorem table1OpenPairs_admissible_and_below_diagonal_bound :
    ∀ p ∈ Table1OpenPairs, 1 ≤ p.1 ∧ p.2 + 1 ≤ p.1 ∧ Even (p.1 * p.2) ∧
      p.1 - p.2 = 5 ∧ p.1 < (p.1 - p.2) ^ 2 - (p.1 - p.2) + 1 := by
  rintro p (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Classification of every cell `(k, t)` in `1 ≤ k ≤ 16`, `0 ≤ t ≤ 14` into non-existence,
unresolved pairs, complete graphs, non-trivial products, or sporadic constructions. -/
theorem table1_cell_classification {k t : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k ≤ 16) (ht_hi : t ≤ 14) :
    (k < t + 1 ∨ Odd (k * t)) ∨
      (k, t) ∈ Table1DiagonalForbidden ∨ (k, t) ∈ Table1OpenPairs ∨ t = k - 1 ∨
      (k, t) ∈ Table1BoldLexPairs ∨ (k, t) ∈ Table1UnboldedLexPairs ∨
      ((k, t) = (9, 4) ∨ (k, t) = (16, 9)) ∨ (k, t) ∈ Table1BoxProdPairs ∨
      (k, t) ∈ Table1SporadicPairs := by
  by_cases hlt : k < t + 1; · exact Or.inl (Or.inl hlt)
  by_cases hodd : Odd (k * t); · exact Or.inl (Or.inr hodd)
  have hle : t + 1 ≤ k := by omega
  have hev_odd : Odd t → Even k := fun ht ↦
    (Nat.even_mul.mp (Nat.not_odd_iff_even.mp hodd)).resolve_right (Nat.not_even_iff_odd.mpr ht)
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨
      (t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13) ∨
      (t = 6 ∨ t = 8 ∨ t = 10 ∨ t = 12 ∨ t = 14)) with
      rfl | rfl | rfl | rfl | rfl | ht_odd | ht_ev
  · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2 <;> simp_all
  · obtain ⟨m, rfl⟩ := hev_odd (by decide)
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2 <;>
      [simp; simp [hk_hi, show 4 ≤ m + m by omega]]
  · rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | rfl | hk6 <;> simp_all
  · obtain ⟨m, rfl⟩ := hev_odd (by decide)
    rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4 <;>
      [simp; simp; simp [hk_hi, show 8 ≤ m + m by omega]]
  · rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ 10 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk10 <;> simp_all
  · have ht_o : Odd t := by rcases ht_odd with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨m, rfl⟩ := hev_odd ht_o
    rcases ht_odd with rfl | rfl | rfl | rfl | rfl <;>
      (rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp)
  · rcases ht_ev with rfl | rfl | rfl | rfl | rfl <;>
      (rcases (by omega : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨
        k = 14 ∨ k = 15 ∨ k = 16) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | simp)

/-- Across all `235` resolved pairs `(k, t)` in `1 ≤ k ≤ 16`, `0 ≤ t ≤ 14`, `ExistsKTRegular k t`
holds iff `t + 1 ≤ k`, `Even (k * t)`, and `(k, t) ∉ Table1DiagonalForbidden`. -/
theorem table1_existsKTRegular_iff {k t : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k ≤ 16) (ht_hi : t ≤ 14)
    (hopen : (k, t) ∉ Table1OpenPairs) :
    ExistsKTRegular k t ↔ t + 1 ≤ k ∧ Even (k * t) ∧ (k, t) ∉ Table1DiagonalForbidden := by
  refine ⟨fun hex ↦ ?_, fun ⟨hle, heven, hndiag⟩ ↦ ?_⟩
  · obtain ⟨hlt, hev, _⟩ := t_add_one_le_and_even_of_existsKTRegular hk_lo hex
    exact ⟨hlt, hev, fun hmem ↦ (table1DiagonalForbidden_props (k, t) hmem).2.2.2 hex⟩
  · rcases table1_cell_classification hk_lo hk_hi ht_hi with
        hbad | hdiag | hop | rfl | hbold | hunbold | (htp94 | htp169) | hbox | hspor
    · exact False.elim (hbad.elim (fun _ ↦ by omega)
        (fun hodd ↦ (Nat.not_even_iff_odd.mpr hodd) heven))
    · exact absurd hdiag hndiag
    · exact absurd hop hopen
    · exact existsKTRegular_pred hk_lo
    · exact (table1BoldLexPairs_props (k, t) hbold).1.existsKTRegular
    · exact (table1UnboldedLexPairs_props (k, t) hunbold).existsKTRegular
    · exact (Prod.mk.inj htp94).1 ▸ (Prod.mk.inj htp94).2 ▸
        existsNontrivialTensorProdKTRegular_nine_four.existsKTRegular
    · exact (Prod.mk.inj htp169).1 ▸ (Prod.mk.inj htp169).2 ▸
        existsNontrivialTensorProdKTRegular_sixteen_nine.existsKTRegular
    · exact (table1BoxProdPairs_props (k, t) hbox).existsKTRegular
    · exact table1SporadicPairs_props (k, t) hspor

/-- Complete characterization of `ExistsKTRegular k t` for `1 ≤ k ≤ 10` and arbitrary `t : ℕ`. -/
theorem existsKTRegular_iff_of_le_ten {k t : ℕ} (hk_lo : 1 ≤ k) (hk_hi : k ≤ 10) :
    ExistsKTRegular k t ↔
      t + 1 ≤ k ∧ Even (k * t) ∧ (k, t) ≠ (7, 4) ∧ (k, t) ≠ (8, 5) ∧ (k, t) ≠ (10, 7) := by
  refine ⟨fun hex ↦ ?_, fun ⟨hle, heven, h74, h85, h107⟩ ↦ ?_⟩
  · obtain ⟨hlt, hev, _⟩ := t_add_one_le_and_even_of_existsKTRegular hk_lo hex
    refine ⟨hlt, hev, ?_, ?_, ?_⟩ <;>
      exact fun heq ↦ (table1DiagonalForbidden_props (k, t) (by simp [heq])).2.2.2 hex
  · have hopen : (k, t) ∉ Table1OpenPairs := by simp [Prod.mk.injEq]; omega
    have hndiag : (k, t) ∉ Table1DiagonalForbidden := by
      simp only [mem_table1DiagonalForbidden_iff, ne_eq, Prod.mk.injEq] at *; omega
    exact (table1_existsKTRegular_iff hk_lo (by omega) (by omega) hopen).mpr ⟨hle, heven, hndiag⟩

/-- Complete characterization of `ExistsKTRegular 11 t` for `t ≠ 6` (`(11, 6)` smallest open). -/
theorem existsKTRegular_eleven_iff_of_ne_six {t : ℕ} (ht : t ≠ 6) :
    ExistsKTRegular 11 t ↔ t + 1 ≤ 11 ∧ Even (11 * t) ∧ t ≠ 8 := by
  refine ⟨fun hex ↦ ?_, fun ⟨hle, heven, ht8⟩ ↦ ?_⟩
  · obtain ⟨hlt, hev, _⟩ := t_add_one_le_and_even_of_existsKTRegular (by omega) hex
    exact ⟨hlt, hev, fun h8 ↦ (table1DiagonalForbidden_props (11, 8) (by simp)).2.2.2 (h8 ▸ hex)⟩
  · exact (table1_existsKTRegular_iff (by omega) (by omega) (by omega)
      (by simp [Prod.mk.injEq]; omega)).mpr ⟨hle, heven, by simp [Prod.mk.injEq]; omega⟩

/-! ### 5. Intended-Domain Joint Non-Vacuity Verification -/

/-- Simultaneous non-degenerate witness verification across `K_4[K̄_3]`, `conderSharpnessGraph 3`,
and all seven finite connected sporadic `(k, t)`-regular graphs. -/
theorem intended_domain_joint_nonvacuity :
    (Fintype.card (Fin 4 × Fin 3) = 12 ∧ 1 ≤ 3 ∧
      ((completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 3))).Connected ∧
      IsKTRegular ((completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 3))) 9 (9 - 3) ∧
      3 ^ 2 - 3 + 1 ≤ 9 ∧ ∀ x : Fin 4 × Fin 3, IsFarConnected
        (localGraph ((completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 3))) x)ᶜ) ∧
    (Fintype.card (Fin 3 ⊕ Fin 3 × Fin 3) = 3 ^ 2 + 3 ∧
      (conderSharpnessGraph 3).IsRegularOfDegree 3 ∧ (conderSharpnessGraph 3).Connected ∧
      ¬ IsFarConnected (conderSharpnessGraph 3)) ∧
    (Nat.card (Fin 12) = 12 ∧ icosahedronGraph.Connected ∧ IsKTRegular icosahedronGraph 5 2) ∧
    (Nat.card (Fin 4 → ZMod 2) = 16 ∧ clebschGraphᶜ.Connected ∧ IsKTRegular clebschGraphᶜ 10 6) ∧
    (Nat.card (PSL(2, ZMod 13) ⧸ psl2_13Subgroup39) = 28 ∧ psl2_13SporadicGraph.Connected ∧
      IsKTRegular psl2_13SporadicGraph 13 6) ∧
    (Nat.card (Equiv.Perm (Fin 5) ⧸ sym5FourSubgroup) = 30 ∧ sym5SporadicGraph.Connected ∧
      IsKTRegular sym5SporadicGraph 14 5) ∧
    (Nat.card (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) = 24 ∧ pgl2_7SporadicGraph.Connected ∧
      IsKTRegular pgl2_7SporadicGraph 14 8) ∧
    (Nat.card c2ProdC12 = 24 ∧ c2c12SporadicGraph.Connected ∧ IsKTRegular c2c12SporadicGraph 15 8) ∧
    (Nat.card CubicSurfaceLine = 27 ∧ schlafliGraph.Connected ∧
      IsKTRegular schlafliGraph 16 10) := by
  let M := (completeGraph (Fin 4)).lexProd (⊥ : SimpleGraph (Fin 3))
  have ⟨hM_conn, hM_reg⟩ : M.Connected ∧ IsKTRegular M 9 (9 - 3) :=
    (connected_and_isKTRegular_sub_iff_nonempty_iso_completeMultipartite
      (k := 9) (d := 3) (by omega) (by omega) (by omega)).mpr ⟨Iso.refl⟩
  have hM_far : ∀ x : Fin 4 × Fin 3, IsFarConnected (localGraph M x)ᶜ := fun x ↦ by
    refine isFarConnected_of_lt_enatCard (hM_reg.isValencyRegular_compl_localGraph x) ?_
    classical let _ : Fintype (M.neighborSet x) := (hM_reg.finite_neighborSet x).fintype
    rw [ENat.card_eq_coe_fintype_card, Set.fintypeCard_eq_ncard, hM_reg.ncard_neighborSet x,
      Nat.cast_lt]; omega
  obtain ⟨hc_card, hc_reg, hc_conn, _, hc_nfar⟩ := conderSharpnessGraph_spec (d := 3) (by omega)
  exact ⟨⟨by decide, by decide, hM_conn, hM_reg, by omega, hM_far⟩,
    ⟨hc_card, hc_reg, hc_conn, hc_nfar⟩,
    ⟨by simp, connected_icosahedronGraph, isKTRegular_icosahedronGraph⟩,
    ⟨by rw [Nat.card_eq_fintype_card]; decide, connected_compl_clebschGraph,
      isKTRegular_compl_clebschGraph⟩,
    ⟨card_quotient_psl2_13Subgroup39, connected_psl2_13SporadicGraph,
      isKTRegular_psl2_13SporadicGraph⟩,
    ⟨card_quotient_sym5FourSubgroup, connected_sym5SporadicGraph, isKTRegular_sym5SporadicGraph⟩,
    ⟨card_quotient_pgl2_7Subgroup14, connected_pgl2_7UnionGraph 0 1 (by decide),
      isKTRegular_pgl2_7UnionGraph 0 1 (by decide)⟩,
    ⟨Nat.card_eq_fintype_card.trans card_c2ProdC12, connected_c2c12SporadicGraph,
      isKTRegular_c2c12SporadicGraph⟩,
    ⟨Nat.card_eq_fintype_card.trans card_cubicSurfaceLine, connected_schlafliGraph,
      isKTRegular_schlafliGraph⟩⟩

end Papers.arxiv_2112_00276
end
