module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.UpperBound
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Codegree Upper Bound and Multipartite Tensor Reduction for Weak Saturation

Formalization of Section 5 of Bulavka–Tancer–Tyomkyn (`arXiv:2109.03703`, lines 1018–1136), under
standard Lean axioms: Lemma `l:co-degree`, pattern covering for `K^d_r`, Lemma `l:tensorpartite`,
Equation `eq:multitensor`, and concrete witnesses on `K_{2, 2}` and `K^3_{1, 2, 2}`.

## Main declarations

- `Papers.arxiv_2109_03703.wsatNumber_complete_le_minPosCodegree`
- `Papers.arxiv_2109_03703.wsatNumber_complete_sub_minPosCodegree_isBigO`
- `Papers.arxiv_2109_03703.not_wsatNumber_complete_le_minPosCodegree_of_edges_empty`
- `Papers.arxiv_2109_03703.partiteComplete_pattern_covered`
- `Papers.arxiv_2109_03703.unionTensorEdges`, `unionTensorEdges_def`, `edges_unionTensorEdges`
- `Papers.arxiv_2109_03703.exists_tensorProd_equipartite_weaklySaturated`
- `Papers.arxiv_2109_03703.wsatNumber_equipartiteComplete_le_factorial_mul`
- `Papers.arxiv_2109_03703.exists_codegree_tensor_witness`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Section 5):
  - Lemma `l:co-degree` (lines 1029–1045): `wsatNumber_complete_le_minPosCodegree`,
    `wsatNumber_complete_sub_minPosCodegree_isBigO`.
  - Pattern covering (lines 1053–1055): `partiteComplete_pattern_covered`.
  - Lemma `l:tensorpartite` (lines 1050–1094): `unionTensorEdges`,
    `exists_tensorProd_equipartite_weaklySaturated`.
  - Equation `eq:multitensor` (lines 1126–1134): `wsatNumber_equipartiteComplete_le_factorial_mul`.
-/

public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Codegree Upper Bound (Lemma `l:co-degree`) -/

private lemma pow_succ_add_pow_le (n k : ℕ) : n ^ (k + 1) + n ^ k ≤ (n + 1) ^ (k + 1) :=
  calc n ^ (k + 1) + n ^ k = (n + 1) * n ^ k := by rw [pow_succ']; ring
    _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
    _ = (n + 1) ^ (k + 1) := (pow_succ' (n + 1) k).symm

private lemma wsatNumber_complete_add_two_le_minPosCodegree.{u} (k : ℕ) :
    ∀ {W : Type u} [Finite W] [DecidableEq W] (H : UniformHypergraph (k + 2) W),
      H.edges.Nonempty → ∃ C : ℕ, ∀ n : ℕ, (complete (k + 2) (Fin n)).wsatNumber H ≤
        (H.minPosCodegree - 1) * n.choose (k + 1) + C * n ^ k := by
  induction k with
  | zero =>
    intro W _ _ H hH
    let : Fintype W := Fintype.ofFinite W
    exact ⟨(Fintype.card W).choose 2, fun n ↦ by
      simpa [Nat.choose_one_right] using wsatNumber_complete_two_le_of_minPosCodegree H hH n⟩
  | succ k ih =>
    intro W _ _ H hH
    obtain ⟨v₀, hL_ne, hL_cod⟩ := exists_minPosCodegree_linkHypergraphSubtype_eq (by omega) hH
    obtain ⟨C₁, hC₁⟩ := ih (H.linkHypergraphSubtype v₀) hL_ne
    refine ⟨C₁, fun n ↦ ?_⟩
    induction n with
    | zero =>
      have hle := wsatNumber_le_card_edges (complete (k + 3) (Fin 0)) H
      rw [card_edges_complete, Fintype.card_fin, Nat.choose_zero_succ] at hle
      rw [Nat.le_zero.mp hle]; exact Nat.zero_le _
    | succ n ihn =>
      calc (complete (k + 3) (Fin (n + 1))).wsatNumber H
          ≤ (complete (k + 3) (Fin n)).wsatNumber H +
              (complete (k + 2) (Fin n)).wsatNumber (H.linkHypergraphSubtype v₀) :=
            wsatNumber_complete_succ_le n H v₀
        _ ≤ ((H.minPosCodegree - 1) * n.choose (k + 2) + C₁ * n ^ (k + 1)) +
              ((H.minPosCodegree - 1) * n.choose (k + 1) + C₁ * n ^ k) :=
            Nat.add_le_add ihn (hL_cod ▸ hC₁ n)
        _ = (H.minPosCodegree - 1) * (n + 1).choose (k + 2) + C₁ * (n ^ (k + 1) + n ^ k) := by
            rw [Nat.choose_succ_succ]; ring
        _ ≤ (H.minPosCodegree - 1) * (n + 1).choose (k + 2) + C₁ * (n + 1) ^ (k + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left C₁ (pow_succ_add_pow_le n k)) _

/-- **Lemma `l:co-degree` (`arXiv:2109.03703`, Section 5)**: for every nonempty `q`-uniform
hypergraph `H` with `q ≥ 2`, there exists `C : ℕ` (depending only on `H`) such that for all
`n : ℕ`, `wsat(K_n^q, H) ≤ (δ*(H) - 1) * n.choose (q - 1) + C * n ^ (q - 2)`. -/
theorem wsatNumber_complete_le_minPosCodegree {q : ℕ} (hq : 2 ≤ q)
    {W : Type*} [Finite W] [DecidableEq W] (H : UniformHypergraph q W) (hH : H.edges.Nonempty) :
    ∃ C : ℕ, ∀ n : ℕ, (complete q (Fin n)).wsatNumber H ≤
      (H.minPosCodegree - 1) * n.choose (q - 1) + C * n ^ (q - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  simpa using wsatNumber_complete_add_two_le_minPosCodegree k H hH

/-- Asymptotic `IsBigO` formulation of Lemma `l:co-degree`: the excess of `wsat(K_n^q, H)` above
`(δ*(H) - 1) * n.choose (q - 1)` is `O_H(n ^ (q - 2))` as `n → ∞`. -/
theorem wsatNumber_complete_sub_minPosCodegree_isBigO {q : ℕ} (hq : 2 ≤ q)
    {W : Type*} [Finite W] [DecidableEq W] (H : UniformHypergraph q W) (hH : H.edges.Nonempty) :
    (fun n : ℕ ↦ max (0 : ℝ) (((complete q (Fin n)).wsatNumber H : ℝ) -
        ((H.minPosCodegree - 1 : ℕ) : ℝ) * (n.choose (q - 1) : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (q - 2)) := by
  obtain ⟨C, hC⟩ := wsatNumber_complete_le_minPosCodegree hq H hH
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_of_nonneg (by positivity)]
  have hR : ((complete q (Fin n)).wsatNumber H : ℝ) ≤
      ((H.minPosCodegree - 1 : ℕ) : ℝ) * (n.choose (q - 1) : ℝ) + (C : ℝ) * (n : ℝ) ^ (q - 2) := by
    exact_mod_cast hC n
  exact max_le (by positivity) (by linarith)

/-- Sharpness of the `H.edges.Nonempty` hypothesis in `wsatNumber_complete_le_minPosCodegree`:
if `H` has no edges and `q ≥ 2`, then `wsat(K_n^q, H) = n.choose q`, which cannot be bounded
by `(δ*(H) - 1) * n.choose (q - 1) + C * n ^ (q - 2)` for any constant `C : ℕ`. -/
theorem not_wsatNumber_complete_le_minPosCodegree_of_edges_empty {q : ℕ} (hq : 2 ≤ q)
    {W : Type*} [DecidableEq W] (H : UniformHypergraph q W) (hH : ¬ H.edges.Nonempty) :
    ¬ ∃ C : ℕ, ∀ n : ℕ, (complete q (Fin n)).wsatNumber H ≤
      (H.minPosCodegree - 1) * n.choose (q - 1) + C * n ^ (q - 2) := by
  have hHe : H.edges = ∅ := not_nonempty_iff_eq_empty.mp hH
  have hcod : H.minPosCodegree = 0 := minPosCodegree_eq_zero_iff.mpr hHe
  rintro ⟨C, hC⟩
  let M : ℕ := 2 ^ q * q.factorial * C
  let n : ℕ := 2 * q + M + 1
  have hle : n.choose q ≤ C * n ^ (q - 2) := by
    have hn := hC n
    rwa [wsatNumber_of_edges_empty _ hHe, card_edges_complete, Fintype.card_fin,
      hcod, Nat.zero_sub, zero_mul, zero_add] at hn
  have hprod : n ^ q ≤ 2 ^ q * n.descFactorial q := by
    calc n ^ q = ∏ _i ∈ range q, n := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range q, 2 * (n - i) :=
          prod_le_prod fun i hi ↦ by have := mem_range.mp hi; omega
      _ = (∏ _i ∈ range q, 2) * ∏ i ∈ range q, (n - i) := prod_mul_distrib
      _ = 2 ^ q * n.descFactorial q := by
          rw [prod_const, card_range, Nat.descFactorial_eq_prod_range]
  have hpow : n ^ 2 * n ^ (q - 2) ≤ M * n ^ (q - 2) := by
    calc n ^ 2 * n ^ (q - 2) = n ^ (2 + (q - 2)) := (pow_add n 2 (q - 2)).symm
      _ = n ^ q := by rw [Nat.add_sub_cancel' hq]
      _ ≤ 2 ^ q * n.descFactorial q := hprod
      _ = 2 ^ q * (q.factorial * n.choose q) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2 ^ q * (q.factorial * (C * n ^ (q - 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
      _ = M * n ^ (q - 2) := by dsimp [M]; ring
  have hsq : n ^ 2 ≤ M := Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos (by omega : 0 < n))
  have hlin : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  omega

/-! ### 2. Pattern Covering for Complete `d`-Partite `d`-Graphs -/

private def mkPartEdge {d : ℕ} {s : Fin d → ℕ} (v : ∀ i, Fin (s i)) : Finset (PartiteVertex s) :=
  univ.image fun i ↦ ⟨i, v i⟩
private lemma mem_partiteComplete_edges {d : ℕ} {s : Fin d → ℕ} {e : Finset (PartiteVertex s)} :
    e ∈ (partiteComplete d s).edges ↔ ∃ v : ∀ i, Fin (s i), mkPartEdge v = e := by
  rw [partiteComplete_eq_completeMultipartite, mem_completeMultipartite_edges_iff]; rfl

/-- Whenever `1 ≤ r i ≤ s i` for every `i : Fin d`, every hyperedge `e'` of `partiteComplete d s`
is covered by an embedded copy of `partiteComplete d r` inside `partiteComplete d s`. -/
theorem partiteComplete_pattern_covered {d : ℕ} {r s : Fin d → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    {e' : Finset (PartiteVertex s)} (he' : e' ∈ (partiteComplete d s).edges) :
    ∃ g : PartiteVertex r → PartiteVertex s, (partiteComplete d r).IsEmbed (partiteComplete d s) g ∧
      ∃ e₀ ∈ (partiteComplete d r).edges, e₀.image g = e' := by
  rcases mem_partiteComplete_edges.mp he' with ⟨a, rfl⟩
  let g : PartiteVertex r → PartiteVertex s := fun ⟨i, j⟩ ↦
    ⟨i, Equiv.swap ⟨0, lt_of_lt_of_le (hr i) (hrs i)⟩ (a i) (Fin.castLE (hrs i) j)⟩
  have hginj : Function.Injective g := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq ↦ by
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hEq
    exact congrArg (Sigma.mk i₁)
      (Fin.castLE_injective (hrs i₁) ((Equiv.swap _ _).injective (eq_of_heq h2)))
  have hghom : (partiteComplete d r).IsHom (partiteComplete d s) g := isHom_iff.mpr fun e he ↦ by
    rcases mem_edges_partiteComplete_iff_injOn.mp he with ⟨hc, hinj⟩
    refine mem_edges_partiteComplete_iff_injOn.mpr
      ⟨(card_image_of_injective e hginj).trans hc, fun _ hu _ hv huv ↦ ?_⟩
    rcases mem_image.mp hu with ⟨_, hx, rfl⟩; rcases mem_image.mp hv with ⟨_, hy, rfl⟩
    rw [hinj hx hy huv]
  refine ⟨g, isEmbed_iff.mpr ⟨hginj, hghom⟩, mkPartEdge fun i ↦ ⟨0, hr i⟩,
    mem_partiteComplete_edges.mpr ⟨_, rfl⟩, ?_⟩
  ext v; simp only [mkPartEdge, g, image_image, mem_image, mem_univ, true_and, Function.comp_apply]
  exact exists_congr fun i ↦ by
    change (⟨i, Equiv.swap ⟨0, _⟩ (a i) ⟨0, _⟩⟩ : PartiteVertex s) = v ↔ _
    rw [Equiv.swap_apply_left]

/-! ### 3. Tensor-to-Equipartite Weak Saturation (Lemma `l:tensorpartite`) -/

/-- The `d`-uniform hypergraph formed by taking the union of the tensor product
`(complete d (Fin n)).tensorProd (complete d (Fin d))` with a hyperedge subset `E` of
`equipartiteComplete d d n`. -/
@[expose] def unionTensorEdges (d n : ℕ) (E : Finset (Finset (Fin n × Fin d)))
    (hE : E ⊆ (equipartiteComplete d d n).edges) : UniformHypergraph d (Fin n × Fin d) where
  edges := ((complete d (Fin n)).tensorProd (complete d (Fin d))).edges ∪ E
  edge_card e he := (mem_union.mp he).elim
    (((complete d (Fin n)).tensorProd (complete d (Fin d))).edge_card e)
    (fun h ↦ (equipartiteComplete d d n).edge_card e (hE h))

/-- Definitional unfolding of `unionTensorEdges`. -/
lemma unionTensorEdges_def (d n : ℕ) (E : Finset (Finset (Fin n × Fin d)))
    (hE : E ⊆ (equipartiteComplete d d n).edges) :
    unionTensorEdges d n E hE = ⟨((complete d (Fin n)).tensorProd (complete d (Fin d))).edges ∪ E,
      fun e he ↦ (mem_union.mp he).elim
        (((complete d (Fin n)).tensorProd (complete d (Fin d))).edge_card e)
        (fun h ↦ (equipartiteComplete d d n).edge_card e (hE h))⟩ := rfl

/-- The edge set of `unionTensorEdges d n E hE`. -/
@[simp] lemma edges_unionTensorEdges (d n : ℕ) (E : Finset (Finset (Fin n × Fin d)))
    (hE : E ⊆ (equipartiteComplete d d n).edges) :
    (unionTensorEdges d n E hE).edges =
      ((complete d (Fin n)).tensorProd (complete d (Fin d))).edges ∪ E := rfl

private lemma isWeaklySaturatedIn_unionTensorEdges_sdiff {d n : ℕ} {W : Type*}
    (H : UniformHypergraph d W) :
    (equipartiteComplete d d n).IsWeaklySaturatedIn
      (unionTensorEdges d n ((equipartiteComplete d d n).edges \
        ((complete d (Fin n)).tensorProd (complete d (Fin d))).edges) sdiff_subset) H := by
  rw [(UniformHypergraph.ext (union_sdiff_of_subset
    (tensorProd_complete_edges_subset_equipartiteComplete d n)) :
    unionTensorEdges d n _ sdiff_subset = equipartiteComplete d d n)]
  exact isWeaklySaturatedIn_self _ H
private def unionGraph {q : ℕ} {V : Type*} [DecidableEq V] (F G : UniformHypergraph q V) :
    UniformHypergraph q V :=
  ⟨F.edges ∪ G.edges, fun e he ↦ (mem_union.mp he).elim (F.edge_card e) (G.edge_card e)⟩
private lemma isWeaklySaturatedIn_union_of_subset {q : ℕ} {V W : Type*} [DecidableEq V]
    {F G K F' : UniformHypergraph q V} {H : UniformHypergraph q W} (h : F.IsWeaklySaturatedIn G H)
    (hGK : G.edges ⊆ K.edges) (hF' : F.edges ∪ K.edges = F'.edges) :
    F'.IsWeaklySaturatedIn K H := by
  convert h.union (isWeaklySaturatedIn_self K H) using 1 <;>
    exact UniformHypergraph.ext (by first | exact hF'.symm | exact (union_eq_right.mpr hGK).symm)
private lemma isWeaklySaturatedIn_biUnion {q : ℕ} {V W ι : Type*} [DecidableEq V]
    {H : UniformHypergraph q W} (s : Finset ι) (F G : ι → UniformHypergraph q V)
    (h : ∀ i ∈ s, (F i).IsWeaklySaturatedIn (G i) H) :
    IsWeaklySaturatedIn
      ⟨s.biUnion fun i ↦ (F i).edges, fun e he ↦ by
        rcases mem_biUnion.mp he with ⟨i, _, hi⟩; exact (F i).edge_card e hi⟩
      ⟨s.biUnion fun i ↦ (G i).edges, fun e he ↦ by
        rcases mem_biUnion.mp he with ⟨i, _, hi⟩; exact (G i).edge_card e hi⟩ H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isWeaklySaturatedIn_self
      (⟨∅, fun _ h ↦ absurd h (notMem_empty _)⟩ : UniformHypergraph q V) H
  | insert a s _ ih =>
    convert (h a (mem_insert_self a s)).union (ih fun i hi ↦ h i (mem_insert_of_mem hi)) using 1 <;>
      (apply UniformHypergraph.ext; simp [biUnion_insert])
private lemma mem_edges_equipartiteComplete_iff_fun {d n : ℕ} {e : Finset (Fin n × Fin d)} :
    e ∈ (equipartiteComplete d d n).edges ↔
      ∃ v : Fin d → Fin n, univ.image (fun i : Fin d ↦ (v i, i)) = e := by
  rw [mem_edges_equipartiteComplete_iff_injOn]
  refine ⟨fun ⟨hc, hinj⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸
    ⟨by rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), card_univ, Fintype.card_fin],
      fun _ hu _ hw h ↦ by
        rcases mem_image.mp hu with ⟨_, _, rfl⟩; rcases mem_image.mp hw with ⟨_, _, rfl⟩
        exact congrArg (fun k ↦ (v k, k)) h⟩⟩
  have hsurj : e.image Prod.snd = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hinj, hc, Fintype.card_fin])
  have hex : ∀ i : Fin d, ∃ x : Fin n, (x, i) ∈ e := fun i ↦ by
    rcases mem_image.mp (hsurj ▸ mem_univ i) with ⟨⟨x, _⟩, hx, rfl⟩; exact ⟨x, hx⟩
  exact ⟨fun i ↦ (hex i).choose,
    Subset.antisymm (image_subset_iff.mpr fun i _ ↦ (hex i).choose_spec)
      fun ⟨_, i⟩ hxi ↦ mem_image.mpr ⟨i, mem_univ i, hinj (hex i).choose_spec hxi rfl⟩⟩
private def castVertEmb (d m : ℕ) : (Fin m × Fin d) ↪ (Fin (m + 1) × Fin d) :=
  ⟨fun p ↦ (Fin.castSucc p.1, p.2), fun _ _ h ↦
    Prod.ext (Fin.castSucc_injective m (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
private def insertPartEmb {q m : ℕ} (i : Fin (q + 1)) :
    (Fin (m + 1) × Fin q) ↪ (Fin (m + 1) × Fin (q + 1)) :=
  ⟨fun p ↦ (p.1, i.succAbove p.2), fun _ _ h ↦
    Prod.ext (Prod.mk.inj h).1 (Fin.succAbove_right_injective (Prod.mk.inj h).2)⟩
private def coneEdge {q m : ℕ} (i : Fin (q + 1)) (e : Finset (Fin (m + 1) × Fin q)) :
    Finset (Fin (m + 1) × Fin (q + 1)) := insert (Fin.last m, i) (e.map (insertPartEmb i))
private def castEdges {q m : ℕ} (S : Finset (Finset (Fin m × Fin q))) :
    Finset (Finset (Fin (m + 1) × Fin q)) :=
  S.map (Finset.mapEmbedding (castVertEmb q m)).toEmbedding
private def biCone {q m : ℕ} (S : Finset (Finset (Fin (m + 1) × Fin q))) :
    Finset (Finset (Fin (m + 1) × Fin (q + 1))) :=
  (univ : Finset (Fin (q + 1))).biUnion fun i ↦ S.image (coneEdge i)
private def lastCount {d m : ℕ} (e : Finset (Fin (m + 1) × Fin d)) : ℕ :=
  #(e.filter fun v ↦ v.1 = Fin.last m)
private def lastLayer (q m c : ℕ) : UniformHypergraph q (Fin (m + 1) × Fin q) where
  edges := (equipartiteComplete q q (m + 1)).edges.filter fun e ↦ lastCount e ≤ c
  edge_card e he := (equipartiteComplete q q (m + 1)).edge_card e (mem_filter.mp he).1
private lemma notMem_map_insertPartEmb {q m : ℕ} (i : Fin (q + 1)) (x : Fin (m + 1))
    (e : Finset (Fin (m + 1) × Fin q)) : (x, i) ∉ e.map (insertPartEmb i) := fun h ↦ by
  rcases mem_map.mp h with ⟨p, _, hp⟩; exact Fin.succAbove_ne i p.2 (Prod.mk.inj hp).2
private lemma lastCount_insert_insertPartEmb {q m : ℕ} (i : Fin (q + 1)) (x : Fin (m + 1))
    (e : Finset (Fin (m + 1) × Fin q)) :
    lastCount (insert (x, i) (e.map (insertPartEmb i))) =
      lastCount e + if x = Fin.last m then 1 else 0 := by
  unfold lastCount; rw [filter_insert]; split_ifs
  · rw [card_insert_of_notMem (fun h ↦ notMem_map_insertPartEmb i x e (mem_filter.mp h).1),
      map_eq_image, filter_image, card_image_of_injective _ (insertPartEmb i).injective]; rfl
  · rw [map_eq_image, filter_image, card_image_of_injective _ (insertPartEmb i).injective,
      add_zero]; rfl
private lemma mem_edges_equipartite_insert_insertPartEmb {q m : ℕ} (i : Fin (q + 1))
    (x : Fin (m + 1)) {e : Finset (Fin (m + 1) × Fin q)}
    (he : e ∈ (equipartiteComplete q q (m + 1)).edges) :
    insert (x, i) (e.map (insertPartEmb i)) ∈
      (equipartiteComplete (q + 1) (q + 1) (m + 1)).edges := by
  rcases mem_edges_equipartiteComplete_iff_injOn.mp he with ⟨hc, hinj⟩
  refine mem_edges_equipartiteComplete_iff_injOn.mpr
    ⟨by rw [card_insert_of_notMem (notMem_map_insertPartEmb i x e), card_map, hc], fun u hu v hv h ↦
      by rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
         · rfl
         · rcases mem_map.mp hv with ⟨p, _, rfl⟩; exact absurd h.symm (Fin.succAbove_ne i p.2)
         · rcases mem_map.mp hu with ⟨p, _, rfl⟩; exact absurd h (Fin.succAbove_ne i p.2)
         · rcases mem_map.mp hu with ⟨_, hp, rfl⟩; rcases mem_map.mp hv with ⟨_, hp', rfl⟩
           exact congrArg (insertPartEmb i) (hinj hp hp' (Fin.succAbove_right_injective h))⟩
private lemma exists_coneEdge_eq {q m : ℕ} (i : Fin (q + 1))
    {e : Finset (Fin (m + 1) × Fin (q + 1))}
    (he : e ∈ (equipartiteComplete (q + 1) (q + 1) (m + 1)).edges) (hi : (Fin.last m, i) ∈ e) :
    ∃ e' ∈ (equipartiteComplete q q (m + 1)).edges, coneEdge i e' = e := by
  rcases mem_edges_equipartiteComplete_iff_fun.mp he with ⟨v, rfl⟩
  have hvi : v i = Fin.last m := by
    rcases mem_image.mp hi with ⟨_, _, hp⟩; rcases Prod.mk.inj hp with ⟨h1, rfl⟩; exact h1
  refine ⟨univ.image fun j : Fin q ↦ (v (i.succAbove j), j),
    mem_edges_equipartiteComplete_iff_fun.mpr ⟨_, rfl⟩, ?_⟩
  ext ⟨a, p⟩
  simp only [coneEdge, mem_insert, mem_map, mem_image, mem_univ, true_and, insertPartEmb]
  refine ⟨fun h ↦ h.elim (fun h ↦ ⟨i, hvi ▸ h.symm⟩) (fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨i.succAbove j, h⟩),
    fun ⟨p', hp'⟩ ↦ ?_⟩
  cases p' using i.succAboveCases with
  | x => exact Or.inl (by rw [← hvi]; exact hp'.symm)
  | p j => exact Or.inr ⟨_, ⟨j, rfl⟩, hp'⟩
private lemma castEdges_subset_lastLayer {q m : ℕ} {S : Finset (Finset (Fin m × Fin q))}
    (hS : S ⊆ (equipartiteComplete q q m).edges) : castEdges S ⊆ (lastLayer q m 0).edges :=
  fun _ he ↦ by
    rcases mem_map.mp he with ⟨_, he₀, rfl⟩
    rcases mem_edges_equipartiteComplete_iff_fun.mp (hS he₀) with ⟨v, rfl⟩
    refine mem_filter.mpr ⟨mem_edges_equipartiteComplete_iff_fun.mpr ⟨fun i ↦ (v i).castSucc, by
        change _ = (univ.image _).map (castVertEmb q m); rw [map_eq_image, image_image]; rfl⟩,
      Nat.le_zero.mpr (by rw [lastCount, card_eq_zero, filter_eq_empty_iff]; intro _ hw
                          rcases mem_map.mp hw with ⟨p, _, rfl⟩; exact Fin.castSucc_ne_last p.1)⟩
private lemma biCone_subset_lastLayer {q m c : ℕ} {S : Finset (Finset (Fin (m + 1) × Fin q))}
    (hS : S ⊆ (lastLayer q m c).edges) : biCone S ⊆ (lastLayer (q + 1) m (c + 1)).edges :=
  fun _ he ↦ by
    rcases mem_biUnion.mp he with ⟨i, _, hi⟩; rcases mem_image.mp hi with ⟨_, he₀, rfl⟩
    rcases mem_filter.mp (hS he₀) with ⟨he₀F, hc⟩
    exact mem_filter.mpr ⟨mem_edges_equipartite_insert_insertPartEmb i (Fin.last m) he₀F,
      by simpa [coneEdge, lastCount_insert_insertPartEmb] using hc⟩
private lemma card_biCone_le {q m : ℕ} (S : Finset (Finset (Fin (m + 1) × Fin q))) :
    #(biCone S) ≤ (q + 1) * #S :=
  (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)).trans (by simp)
private lemma castEdges_union {q m : ℕ} (S₁ S₂ : Finset (Finset (Fin m × Fin q))) :
    castEdges (S₁ ∪ S₂) = castEdges S₁ ∪ castEdges S₂ := by
  ext e; simp [castEdges, or_and_right, exists_or]
private lemma biCone_union {q m : ℕ} (S₁ S₂ : Finset (Finset (Fin (m + 1) × Fin q))) :
    biCone (S₁ ∪ S₂) = biCone S₁ ∪ biCone S₂ := by
  ext e; simp [biCone, or_and_right, exists_or]
private lemma mapEmb_castVert_lastLayer {q m : ℕ} {W : Type*}
    {G : UniformHypergraph q (Fin m × Fin q)} {H : UniformHypergraph q W}
    (h : (equipartiteComplete q q m).IsWeaklySaturatedIn G H) :
    (lastLayer q m 0).IsWeaklySaturatedIn ⟨castEdges G.edges, fun e he ↦ by
      rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩; simpa using G.edge_card e₀ he₀⟩ H := by
  convert h.mapEmb (castVertEmb q m) using 1
  · refine UniformHypergraph.ext (Subset.antisymm (fun _ he ↦ ?_)
      (castEdges_subset_lastLayer Subset.rfl))
    rcases mem_filter.mp he with ⟨heF, hle⟩
    rcases mem_edges_equipartiteComplete_iff_fun.mp heF with ⟨v, rfl⟩
    have hne : ∀ i : Fin q, v i ≠ Fin.last m := fun i hl ↦ by
      have : 0 < lastCount (univ.image fun j ↦ (v j, j)) :=
        card_pos.mpr ⟨(v i, i), mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hl⟩⟩
      omega
    refine mem_map.mpr ⟨univ.image fun i ↦ ((v i).castPred (hne i), i),
      mem_edges_equipartiteComplete_iff_fun.mpr ⟨_, rfl⟩, ?_⟩
    change (univ.image _).map (castVertEmb q m) = _; rw [map_eq_image, image_image]
    exact image_congr fun i _ ↦ Prod.ext (Fin.castSucc_castPred (v i) (hne i)) rfl
  · rfl
private lemma map_castVert_mem_tensorProd {d m : ℕ} {e : Finset (Fin m × Fin d)}
    (he : e ∈ ((complete d (Fin m)).tensorProd (complete d (Fin d))).edges) :
    e.map (castVertEmb d m) ∈
      ((complete d (Fin (m + 1))).tensorProd (complete d (Fin d))).edges := by
  rcases mem_edges_tensorProd_iff.mp he with ⟨hc, hf, hs⟩
  rw [mem_edges_tensorProd_iff, mem_edges_complete, mem_edges_complete, card_map,
    (show (e.map (castVertEmb d m)).image Prod.fst = (e.image Prod.fst).map Fin.castSuccEmb by
      rw [map_eq_image, map_eq_image, image_image, image_image]; rfl),
    (show (e.map (castVertEmb d m)).image Prod.snd = e.image Prod.snd by
      rw [map_eq_image, image_image]; rfl), card_map]
  exact ⟨hc, mem_edges_complete.mp hf, mem_edges_complete.mp hs⟩
private lemma coneEdge_map_castVert_mem_tensorProd {q m : ℕ} (i : Fin (q + 1))
    {e : Finset (Fin m × Fin q)}
    (he : e ∈ ((complete q (Fin m)).tensorProd (complete q (Fin q))).edges) :
    coneEdge i (e.map (castVertEmb q m)) ∈
      ((complete (q + 1) (Fin (m + 1))).tensorProd (complete (q + 1) (Fin (q + 1)))).edges := by
  rcases mem_edges_tensorProd_iff.mp he with ⟨hc, hf, hs⟩
  rw [mem_edges_tensorProd_iff, mem_edges_complete, mem_edges_complete,
    (show (coneEdge i (e.map (castVertEmb q m))).image Prod.fst =
        insert (Fin.last m) ((e.image Prod.fst).map Fin.castSuccEmb) by
      simp only [coneEdge, image_insert, map_eq_image, image_image]; rfl),
    (show (coneEdge i (e.map (castVertEmb q m))).image Prod.snd =
        insert i ((e.image Prod.snd).map i.succAboveEmb) by
      simp only [coneEdge, image_insert, map_eq_image, image_image]; rfl),
    card_insert_of_notMem (fun h ↦ by rcases mem_map.mp h with ⟨x, _, hx⟩
                                      exact Fin.castSucc_ne_last x hx),
    card_insert_of_notMem (fun h ↦ by rcases mem_map.mp h with ⟨j, _, hj⟩
                                      exact Fin.succAbove_ne i j hj),
    card_map, card_map, mem_edges_complete.mp hf, mem_edges_complete.mp hs, coneEdge,
    card_insert_of_notMem (notMem_map_insertPartEmb i _ _), card_map, card_map, hc]
  exact ⟨rfl, rfl, rfl⟩
private lemma weakSaturatingList_cone_lift {q m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (i : Fin (q + 1)) (B : Finset (Finset (Fin (m + 1) × Fin q)))
    {M₀ : UniformHypergraph q (Fin (m + 1) × Fin q)} {seq : List (Finset (Fin (m + 1) × Fin q))}
    {G : UniformHypergraph (q + 1) (Fin (m + 1) × Fin (q + 1))}
    (hM_sub : M₀.edges ⊆ B) (hseq_sub : ∀ e ∈ seq, e ∈ B)
    (hM : ∀ e ∈ M₀.edges, coneEdge i e ∈ G.edges)
    (hbase : ∀ e ∈ B, ∀ x : Fin m, insert (Fin.castSucc x, i) (e.map (insertPartEmb i)) ∈ G.edges)
    (hseq : WeakSaturatingList (partiteComplete q (fun _ : Fin q ↦ r)) M₀ seq) :
    WeakSaturatingList (partiteComplete (q + 1) (fun _ : Fin (q + 1) ↦ r)) G
      (seq.map (coneEdge i)) := by
  induction seq generalizing M₀ G with
  | nil => exact weakSaturatingList_nil _ _
  | cons e' tail ih =>
    rcases weakSaturatingList_cons_iff.mp hseq with ⟨he', ⟨f', hf', e₀', he₀', hfe'⟩, htail⟩
    rcases isEmbed_iff.mp hf' with ⟨hf'_inj, hf'_hom⟩
    have heHat : #(coneEdge i e') = q + 1 := by
      rw [coneEdge, card_insert_of_notMem (notMem_map_insertPartEmb i _ e'), card_map, he']
    let f : PartiteVertex (fun _ : Fin (q + 1) ↦ r) → Fin (m + 1) × Fin (q + 1) := fun ⟨p, a⟩ ↦
      p.lastCases (if a.1 = 0 then (Fin.last m, i) else
        (Fin.castSucc ⟨a.1 - 1, by have : a.1 < r := a.2; omega⟩, i))
        (fun j ↦ insertPartEmb i (f' ⟨j, a⟩))
    have hfinj : Function.Injective f := fun ⟨p₁, a₁⟩ ⟨p₂, a₂⟩ hEq ↦ by
      cases p₁ using Fin.lastCases <;> cases p₂ using Fin.lastCases <;>
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hEq
      · split_ifs at hEq
        · exact congrArg (Sigma.mk _) (Fin.ext (by omega))
        · exact absurd (Prod.mk.inj hEq).1.symm (Fin.castSucc_ne_last _)
        · exact absurd (Prod.mk.inj hEq).1 (Fin.castSucc_ne_last _)
        · have h1 := congrArg Fin.val (Fin.castSucc_injective m (Prod.mk.inj hEq).1)
          exact congrArg (Sigma.mk _) (Fin.ext (by dsimp at h1; omega))
      · split_ifs at hEq <;> exact absurd (Prod.mk.inj hEq).2.symm (Fin.succAbove_ne i _)
      · split_ifs at hEq <;> exact absurd (Prod.mk.inj hEq).2 (Fin.succAbove_ne i _)
      · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (hf'_inj ((insertPartEmb i).injective hEq))
        exact congrArg (Sigma.mk _) (eq_of_heq h2)
    have hsplit : ∀ v : Fin (q + 1) → Fin r, (mkPartEdge v).image f =
        insert (f ⟨Fin.last q, v (Fin.last q)⟩)
          (((mkPartEdge fun j : Fin q ↦ v j.castSucc).image f').map (insertPartEmb i)) := fun v ↦ by
      ext y; simp only [mkPartEdge, image_image, mem_insert, mem_image, mem_map, mem_univ, true_and,
        Function.comp_apply]
      refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨Fin.last q, h.symm⟩)
        (fun ⟨_, ⟨j, rfl⟩, h⟩ ↦ ⟨j.castSucc, by simpa [f] using h⟩)⟩
      cases p using Fin.lastCases with
      | last => exact Or.inl hp.symm
      | cast j => exact Or.inr ⟨f' ⟨j, v j.castSucc⟩, ⟨j, rfl⟩, by simpa [f] using hp⟩
    have hf_hom : (partiteComplete (q + 1) (fun _ : Fin (q + 1) ↦ r)).IsHom
        ⟨insert (coneEdge i e') G.edges, fun f'' hf'' ↦
          (mem_insert.mp hf'').elim (· ▸ heHat) (G.edge_card f'')⟩ f := isHom_iff.mpr fun _ he₁ ↦ by
      rcases mem_partiteComplete_edges.mp he₁ with ⟨v, rfl⟩
      have he₁' : (mkPartEdge fun j : Fin q ↦ v j.castSucc).image f' ∈ insert e' M₀.edges :=
        hf'_hom.image_mem (mem_partiteComplete_edges.mpr ⟨_, rfl⟩)
      rw [hsplit v]
      change insert (f ⟨Fin.last q, v (Fin.last q)⟩) _ ∈ insert (coneEdge i e') G.edges
      simp only [f, Fin.lastCases_last]; split_ifs
      · exact (mem_insert.mp he₁').elim (· ▸ mem_insert_self _ _)
          (fun h ↦ mem_insert_of_mem (hM _ h))
      · exact mem_insert_of_mem (hbase _ ((mem_insert.mp he₁').elim (· ▸ hseq_sub e' (by simp))
          (hM_sub ·)) ⟨(v (Fin.last q)).1 - 1, by have := (v (Fin.last q)).2; omega⟩)
    rcases mem_partiteComplete_edges.mp he₀' with ⟨v₀, rfl⟩
    let vHat : Fin (q + 1) → Fin r := fun p ↦ p.lastCases ⟨0, hr⟩ v₀
    rw [List.map_cons, weakSaturatingList_cons_iff]
    refine ⟨heHat, ⟨f, isEmbed_iff.mpr ⟨hfinj, hf_hom⟩, mkPartEdge vHat,
      mem_partiteComplete_edges.mpr ⟨vHat, rfl⟩, by rw [hsplit vHat]; simp only [vHat, f,
        Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte, hfe', coneEdge]⟩,
      ih (insert_subset (hseq_sub e' (by simp)) hM_sub) (fun e he ↦ hseq_sub e (by simp [he]))
        (fun e he ↦ (mem_insert.mp he).elim (fun h ↦ by subst h; exact mem_insert_self _ _)
          (fun h ↦ mem_insert_of_mem (hM e h)))
        (fun e he x ↦ mem_insert_of_mem (hbase e he x)) htail⟩
private lemma isWeaklySaturatedIn_lastLayer_succ {q m r c : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {M₀ : UniformHypergraph q (Fin (m + 1) × Fin q)}
    (hws : (lastLayer q m c).IsWeaklySaturatedIn M₀ (partiteComplete q (fun _ : Fin q ↦ r))) :
    (lastLayer (q + 1) m (c + 1)).IsWeaklySaturatedIn
      ⟨(lastLayer (q + 1) m c).edges ∪ biCone M₀.edges, fun e he ↦
        (mem_union.mp he).elim ((lastLayer (q + 1) m c).edge_card e) fun h ↦
          (lastLayer (q + 1) m (c + 1)).edge_card e (biCone_subset_lastLayer hws.edges_subset h)⟩
      (partiteComplete (q + 1) (fun _ : Fin (q + 1) ↦ r)) := by
  let mkU (i : Fin (q + 1)) (S : Finset (Finset (Fin (m + 1) × Fin q)))
      (hS : S ⊆ (lastLayer q m c).edges) : UniformHypergraph (q + 1) (Fin (m + 1) × Fin (q + 1)) :=
    ⟨(lastLayer (q + 1) m c).edges ∪ S.image (coneEdge i), fun e he ↦
      (mem_union.mp he).elim ((lastLayer (q + 1) m c).edge_card e) fun h ↦
        (lastLayer (q + 1) m (c + 1)).edge_card e
          (biCone_subset_lastLayer hS (mem_biUnion.mpr ⟨i, mem_univ i, h⟩))⟩
  have hbiU : ∀ S : Finset (Finset (Fin (m + 1) × Fin q)),
      ((univ : Finset (Fin (q + 1))).biUnion fun i ↦
        (lastLayer (q + 1) m c).edges ∪ S.image (coneEdge i)) =
        (lastLayer (q + 1) m c).edges ∪ biCone S := fun S ↦ by
    ext e; simp only [biCone, mem_biUnion, mem_union, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi.elim Or.inl (fun h ↦ Or.inr ⟨i, h⟩),
      fun h ↦ h.elim (fun hL ↦ ⟨0, Or.inl hL⟩) (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩)⟩
  convert isWeaklySaturatedIn_biUnion (univ : Finset (Fin (q + 1)))
      (fun i ↦ mkU i (lastLayer q m c).edges Subset.rfl) (fun i ↦ mkU i M₀.edges hws.edges_subset)
      fun i _ ↦ by
        rcases hws with ⟨hMF, seq, _, htoFin, hseq⟩
        refine isWeaklySaturatedIn_of_weakSaturatingList
          (union_subset_union_right (image_subset_image hMF))
          (fun _ he ↦ by rcases List.mem_map.mp he with ⟨_, he₀, rfl⟩
                         exact mem_union_right _ (mem_image_of_mem _
                           (mem_sdiff.mp (htoFin ▸ List.mem_toFinset.mpr he₀)).1))
          (fun _ he ↦ by
            rcases mem_sdiff.mp he with ⟨heF, heNot⟩
            rcases mem_image.mp ((mem_union.mp heF).resolve_left fun hL ↦
                heNot (mem_union_left _ hL)) with ⟨e₀, he₀F, rfl⟩
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e₀, List.mem_toFinset.mp (htoFin ▸
              mem_sdiff.mpr ⟨he₀F, fun hM ↦ heNot (mem_union_right _ (mem_image_of_mem _ hM))⟩),
              rfl⟩))
          (weakSaturatingList_cone_lift hr hrm i (lastLayer q m c).edges hMF
            (fun _ he ↦ (mem_sdiff.mp (htoFin ▸ List.mem_toFinset.mpr he)).1)
            (fun _ he ↦ mem_union_right _ (mem_image_of_mem _ he))
            (fun _ he x ↦ by
              rcases mem_filter.mp he with ⟨heE, hle⟩
              exact mem_union_left _ (mem_filter.mpr
                ⟨mem_edges_equipartite_insert_insertPartEmb i (Fin.castSucc x) heE,
                  by simpa [lastCount_insert_insertPartEmb, Fin.castSucc_ne_last] using hle⟩)) hseq)
      using 1
  · apply UniformHypergraph.ext; dsimp only [mkU]; rw [hbiU]
    refine Subset.antisymm (fun e he ↦ ?_) (union_subset
      (fun _ he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, by have := (mem_filter.mp he).2; omega⟩)
      (biCone_subset_lastLayer Subset.rfl))
    rcases mem_filter.mp he with ⟨heF, hle⟩
    by_cases hz : lastCount e = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨heF, by omega⟩)
    · obtain ⟨⟨_, i⟩, hxi⟩ := card_pos.mp (by omega : 0 < lastCount e)
      rcases mem_filter.mp hxi with ⟨hxi_e, rfl⟩
      obtain ⟨e₀, he₀F, rfl⟩ := exists_coneEdge_eq i heF hxi_e
      have hlc := lastCount_insert_insertPartEmb i (Fin.last m) e₀; simp only [↓reduceIte] at hlc
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_image_of_mem _
        (mem_filter.mpr ⟨he₀F, by rw [coneEdge] at hle; omega⟩)⟩)
  · exact UniformHypergraph.ext (hbiU M₀.edges).symm
private lemma exists_equipartite_weaklySaturated_le {k m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∃ G : UniformHypergraph (k + 1) (Fin m × Fin (k + 1)),
      (equipartiteComplete (k + 1) (k + 1) m).IsWeaklySaturatedIn G
        (partiteComplete (k + 1) (fun _ : Fin (k + 1) ↦ r)) ∧ #G.edges ≤ (k + 1) * r * m ^ k := by
  have hadd : ∀ j : ℕ, m ^ (j + 1) ≤ (m - r) ^ (j + 1) + (j + 1) * r * m ^ j := fun j ↦ by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      have h1 := Nat.mul_le_mul_left m ih
      have h2 := Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.sub_le m r) (j + 1))
      have h3 : m * (m - r) ^ (j + 1) = (m - r) ^ (j + 2) + r * (m - r) ^ (j + 1) := by
        rw [pow_succ' (m - r) (j + 1)]; nth_rw 1 [← Nat.sub_add_cancel hrm]; ring
      have h4 : m * ((m - r) ^ (j + 1) + (j + 1) * r * m ^ j) =
          m * (m - r) ^ (j + 1) + (j + 1) * r * m ^ (j + 1) := by rw [pow_succ' m j]; ring
      rw [pow_succ' m (j + 1)]; linarith
  obtain ⟨G, hG, hcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber
    (equipartiteComplete (k + 1) (k + 1) m) (partiteComplete (k + 1) (fun _ : Fin (k + 1) ↦ r))
  refine ⟨G, hG, ?_⟩
  rw [hcard, wsatNumber_eq_of_iso (equipartiteCompleteIsoPartiteComplete (k + 1) (k + 1) m)
    (Iso.refl _)]
  have h1 := (wsatNumber_partiteComplete_le_wsatDirected (k + 1) (fun _ ↦ m) (fun _ ↦ r)).trans
    (wsatDirected_le_upper le_rfl (fun _ ↦ m) (fun _ ↦ r) (fun _ ↦ hr) (fun _ ↦ hrm))
  have helem : elemSymSum (k + 1) (fun _ : Fin (k + 1) ↦ m) = m ^ (k + 1) := by
    rw [← card_edges_partiteComplete_eq_elemSymSum,
      ← (equipartiteCompleteIsoPartiteComplete (k + 1) (k + 1) m).card_edges_eq,
      card_edges_equipartiteComplete, Nat.choose_self, one_mul]
  have hpow : (m - r) ^ (k + 1) ≤ powersetCardLeSum (k + 1) (fun _ : Fin (k + 1) ↦ m - r) := by
    rw [powersetCardLeSum_def]
    have hmem : (univ : Finset (Fin (k + 1))) ∈
        (univ : Finset (Fin (k + 1))).powerset.filter fun I ↦ #I ≤ k + 1 :=
      mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by rw [card_univ, Fintype.card_fin]⟩
    simpa [prod_const] using single_le_sum (f := fun I : Finset (Fin (k + 1)) ↦ ∏ _i ∈ I, (m - r))
      (fun _ _ ↦ Nat.zero_le _) hmem
  exact h1.trans (by rw [helem]; have := hadd k; have := Nat.sub_le_sub_left hpow (m ^ (k + 1))
                     omega)
private lemma card_filter_lastCount_ge_three {k m : ℕ} (hm : 1 ≤ m) :
    #((equipartiteComplete (k + 3) (k + 3) (m + 1)).edges.filter fun e ↦ 3 ≤ lastCount e) ≤
      2 ^ (k + 3) * m ^ k := by
  classical
  let bigSets := (univ : Finset (Fin (k + 3))).powerset.filter fun S ↦ 3 ≤ #S
  let mkE (S : Finset (Fin (k + 3))) (g : {j : Fin (k + 3) // j ∉ S} → Fin m) :
      Finset (Fin (m + 1) × Fin (k + 3)) :=
    univ.image fun i ↦ if hi : i ∈ S then (Fin.last m, i) else (Fin.castSucc (g ⟨i, hi⟩), i)
  have hsub : ((equipartiteComplete (k + 3) (k + 3) (m + 1)).edges.filter fun e ↦
      3 ≤ lastCount e) ⊆ bigSets.biUnion fun S ↦ univ.image (mkE S) := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heF, h3⟩
    rcases mem_edges_equipartiteComplete_iff_fun.mp heF with ⟨v, rfl⟩
    let S : Finset (Fin (k + 3)) := univ.filter fun i ↦ v i = Fin.last m
    have hlc : lastCount (univ.image fun i : Fin (k + 3) ↦ (v i, i)) = #S := by
      rw [lastCount, filter_image, card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
    have hne : ∀ i : {j : Fin (k + 3) // j ∉ S}, v i.1 ≠ Fin.last m := fun i hl ↦
      i.2 (mem_filter.mpr ⟨mem_univ _, hl⟩)
    refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hlc ▸ h3⟩,
      mem_image.mpr ⟨fun i ↦ (v i.1).castPred (hne i), mem_univ _, image_congr fun i _ ↦ ?_⟩⟩
    split_ifs with hi
    · exact Prod.ext (mem_filter.mp hi).2.symm rfl
    · exact Prod.ext (Fin.castSucc_castPred (v i) (hne ⟨i, hi⟩)) rfl
  calc _ ≤ ∑ S ∈ bigSets, #(univ.image (mkE S)) := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _S ∈ bigSets, m ^ k := sum_le_sum fun S hS ↦ card_image_le.trans (by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_coe, Fintype.card_fin]
        exact Nat.pow_le_pow_right hm (by have := (mem_filter.mp hS).2; omega))
    _ ≤ 2 ^ (k + 3) * m ^ k := by
        rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (by
          simpa [bigSets, card_powerset] using
            card_le_card (filter_subset (fun S : Finset (Fin (k + 3)) ↦ 3 ≤ #S) univ.powerset))
private lemma exists_tensorProd_equipartite_two {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Finset (Fin n × Fin 2)),
      ∃ hE : E ⊆ (equipartiteComplete 2 2 n).edges \
        ((complete 2 (Fin n)).tensorProd (complete 2 (Fin 2))).edges,
      #E ≤ C * n ^ 0 ∧ (equipartiteComplete 2 2 n).IsWeaklySaturatedIn
        (unionTensorEdges 2 n E (hE.trans sdiff_subset))
        (partiteComplete 2 (fun _ : Fin 2 ↦ r)) := by
  refine ⟨(2 * r) ^ 2, fun n ↦ ?_⟩
  let T := (complete 2 (Fin n)).tensorProd (complete 2 (Fin 2))
  let F := equipartiteComplete 2 2 n
  by_cases hn : n < 2 * r
  · refine ⟨F.edges \ T.edges, Subset.rfl, (card_le_card sdiff_subset).trans (by
      rw [card_edges_equipartiteComplete, Nat.choose_self, one_mul, pow_zero, mul_one]
      exact Nat.pow_le_pow_left hn.le 2), isWeaklySaturatedIn_unionTensorEdges_sdiff _⟩
  · have hge : 2 * r ≤ n := Nat.le_of_not_lt hn
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [(UniformHypergraph.ext (union_empty _) : unionTensorEdges 2 n ∅ (empty_subset _) = T)]
    refine isWeaklySaturatedIn_of_weakSaturatingList
      (tensorProd_complete_edges_subset_equipartiteComplete 2 n) (L := (F.edges \ T.edges).toList)
      (fun _ he ↦ (mem_sdiff.mp (Finset.mem_toList.mp he)).1)
      (fun _ he ↦ List.mem_toFinset.mpr (Finset.mem_toList.mpr he))
      (weakSaturatingList_of_forall_canAdd fun e heL ↦ ?_)
    rcases mem_sdiff.mp (Finset.mem_toList.mp heL) with ⟨heF, heT⟩
    have he_card : #e = 2 := F.edge_card e heF
    rcases mem_edges_equipartiteComplete_iff_fun.mp heF with ⟨w, rfl⟩
    have he_pair : (univ.image fun i : Fin 2 ↦ (w i, i)) = {(w 0, 0), (w 1, 1)} := by
      ext ⟨_, i⟩; fin_cases i <;> simp [eq_comm]
    have hxy : w 0 = w 1 := by
      by_contra hne; apply heT
      rw [mem_edges_tensorProd_iff, mem_edges_complete, mem_edges_complete, he_pair]
      exact ⟨card_pair (by simp), by simpa [image_insert, image_singleton] using card_pair hne,
        by simp [image_insert, image_singleton]⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ (w 0)
    let idx : Fin 2 → Fin r → Fin n := fun i j ↦
      if i = 0 then ⟨j.1, by omega⟩ else if j.1 = 0 then ⟨0, by omega⟩ else ⟨r - 1 + j.1, by omega⟩
    let f : PartiteVertex (fun _ : Fin 2 ↦ r) → Fin n × Fin 2 := fun ⟨i, j⟩ ↦ (σ (idx i j), i)
    have hfinj : Function.Injective f := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq ↦ by
      have hi : i₁ = i₂ := (Prod.mk.inj hEq).2; subst hi
      have h := σ.injective (Prod.mk.inj hEq).1; refine congrArg (Sigma.mk i₁) ?_
      fin_cases i₁ <;> dsimp [idx] at h
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    have hfhom : (partiteComplete 2 (fun _ : Fin 2 ↦ r)).IsHom
        ⟨insert (univ.image fun i : Fin 2 ↦ (w i, i)) T.edges,
          fun f' hf' ↦ (mem_insert.mp hf').elim (· ▸ he_card) (T.edge_card f')⟩ f :=
      isHom_iff.mpr fun _ he₁ ↦ by
        rcases mem_partiteComplete_edges.mp he₁ with ⟨v, rfl⟩
        rw [(show mkPartEdge v = {⟨0, v 0⟩, ⟨1, v 1⟩} by
          ext ⟨i, _⟩; fin_cases i <;> simp [mkPartEdge, eq_comm]), image_insert, image_singleton]
        by_cases h0 : (v 0).1 = 0 ∧ (v 1).1 = 0
        · simp only [f, show idx 0 (v 0) = ⟨0, by omega⟩ from Fin.ext (by simp [idx, h0.1]),
            show idx 1 (v 1) = ⟨0, by omega⟩ from Fin.ext (by simp [idx, h0.2]),
            σ, Equiv.swap_apply_left, he_pair, hxy]; exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_edges_tensorProd_iff.mpr ⟨card_pair (by simp [f]), ?_,
            mem_edges_complete.mpr (by simp [f, image_insert, image_singleton])⟩)
          rw [mem_edges_complete]; simpa [f, image_insert, image_singleton] using
            card_pair (fun hEq ↦ h0 (by
              have h := σ.injective hEq; dsimp [idx] at h; split_ifs at h <;>
                (have := congrArg Fin.val h; dsimp at this; omega)))
    let v0 : Fin 2 → Fin r := fun _ ↦ ⟨0, hr⟩
    exact ⟨he_card, f, isEmbed_iff.mpr ⟨hfinj, hfhom⟩, mkPartEdge v0,
      mem_partiteComplete_edges.mpr ⟨v0, rfl⟩, by
        rw [mkPartEdge, image_image]
        exact image_congr fun i _ ↦ by fin_cases i <;> simp [v0, f, idx, σ, hxy]⟩

private lemma exists_tensorProd_equipartite_balanced (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Finset (Fin n × Fin (k + 2))),
      ∃ hE : E ⊆ (equipartiteComplete (k + 2) (k + 2) n).edges \
        ((complete (k + 2) (Fin n)).tensorProd (complete (k + 2) (Fin (k + 2)))).edges,
      #E ≤ C * n ^ k ∧ (equipartiteComplete (k + 2) (k + 2) n).IsWeaklySaturatedIn
        (unionTensorEdges (k + 2) n E (hE.trans sdiff_subset))
        (partiteComplete (k + 2) (fun _ : Fin (k + 2) ↦ r)) := by
  induction k with
  | zero => exact exists_tensorProd_equipartite_two hr
  | succ k ih =>
    obtain ⟨Cprev, hCprev⟩ := ih
    let d : ℕ := k + 3; let A : ℕ := d * Cprev + d * (k + 2) * ((k + 1) * r) + 2 ^ d
    let C : ℕ := max (r ^ 2) A
    have hsmall : ∀ n ≤ r, ∃ E : Finset (Finset (Fin n × Fin d)),
        ∃ hE : E ⊆ (equipartiteComplete d d n).edges \
          ((complete d (Fin n)).tensorProd (complete d (Fin d))).edges,
        #E ≤ C * n ^ (k + 1) ∧ (equipartiteComplete d d n).IsWeaklySaturatedIn
          (unionTensorEdges d n E (hE.trans sdiff_subset))
          (partiteComplete d (fun _ : Fin d ↦ r)) :=
      fun n hn ↦ ⟨(equipartiteComplete d d n).edges \ _, Subset.rfl,
        (card_le_card sdiff_subset).trans (by
          rw [card_edges_equipartiteComplete, Nat.choose_self, one_mul,
            (show n ^ d = n ^ 2 * n ^ (k + 1) by rw [← pow_add]; congr 1; dsimp [d]; omega)]
          exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hn 2).trans (le_max_left _ _))),
        isWeaklySaturatedIn_unionTensorEdges_sdiff _⟩
    refine ⟨C, fun n ↦ ?_⟩
    induction n with
    | zero => exact hsmall 0 (by omega)
    | succ m ihm =>
      by_cases hm : m < r
      · exact hsmall (m + 1) (by omega)
      · have hrm : r ≤ m := Nat.le_of_not_lt hm
        let F := equipartiteComplete d d (m + 1)
        let T := (complete d (Fin (m + 1))).tensorProd (complete d (Fin d))
        let H := partiteComplete d (fun _ : Fin d ↦ r)
        obtain ⟨Em, hEm, hEm_card, hEm_ws⟩ := ihm
        obtain ⟨E1_base, hE1_base, hE1_card, hE1_ws⟩ := hCprev m
        obtain ⟨G2_base, hG2_ws, hG2_card⟩ :=
          exists_equipartite_weaklySaturated_le (k := k) hr hrm
        let Eprev := castEdges Em; let E1all := biCone (castEdges E1_base)
        let E2all := biCone (biCone (castEdges G2_base.edges))
        let E0 := F.edges.filter fun e ↦ 3 ≤ lastCount e
        let Eall := Eprev ∪ E1all ∪ E2all ∪ E0
        have hEall_sub : Eall ⊆ F.edges :=
          union_subset (union_subset (union_subset
            ((castEdges_subset_lastLayer (hEm.trans sdiff_subset)).trans (filter_subset _ _))
            ((biCone_subset_lastLayer (castEdges_subset_lastLayer
              (hE1_base.trans sdiff_subset))).trans (filter_subset _ _)))
            ((biCone_subset_lastLayer (biCone_subset_lastLayer
              (castEdges_subset_lastLayer hG2_ws.edges_subset))).trans (filter_subset _ _)))
            (filter_subset _ _)
        refine ⟨Eall \ T.edges, sdiff_subset_sdiff hEall_sub Subset.rfl, ?_, ?_⟩
        · have hc_prev : #Eprev ≤ C * m ^ (k + 1) := by simpa [Eprev, castEdges] using hEm_card
          have hc_1 : #E1all ≤ d * Cprev * m ^ k := (card_biCone_le _).trans (by
            rw [castEdges, card_map, Nat.mul_assoc]; exact Nat.mul_le_mul_left d hE1_card)
          have hc_2 : #E2all ≤ d * (k + 2) * ((k + 1) * r) * m ^ k :=
            (card_biCone_le _).trans ((Nat.mul_le_mul_left d (card_biCone_le _)).trans (by
              rw [castEdges, card_map, ← Nat.mul_assoc, Nat.mul_assoc (d * (k + 2))]
              exact Nat.mul_le_mul_left _ hG2_card))
          have hc_0 : #E0 ≤ 2 ^ d * m ^ k := card_filter_lastCount_ge_three (by omega)
          have hEall_le : #Eall ≤ #Eprev + #E1all + #E2all + #E0 := by
            dsimp only [Eall]; have := card_union_le (Eprev ∪ E1all ∪ E2all) E0
            have := card_union_le (Eprev ∪ E1all) E2all; have := card_union_le Eprev E1all; omega
          have hstep : #(Eall \ T.edges) ≤ C * m ^ (k + 1) + A * m ^ k := by
            have := card_le_card (sdiff_subset (s := Eall) (t := T.edges))
            dsimp [A]; linarith [hEall_le, hc_prev, hc_1, hc_2, hc_0]
          exact hstep.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _)
            |>.trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C (pow_succ_add_pow_le m k)))
        · let Gstart := unionTensorEdges d (m + 1) (Eall \ T.edges) (sdiff_subset.trans hEall_sub)
          have hGs : Gstart.edges = T.edges ∪ Eall := union_sdiff_self_eq_union
          have hTsub : T.edges ⊆ Gstart.edges := hGs ▸ subset_union_left
          let M0 := unionGraph (lastLayer d m 0) Gstart
          let M1 := unionGraph (lastLayer d m 1) M0
          have h0 : M0.IsWeaklySaturatedIn Gstart H :=
            isWeaklySaturatedIn_union_of_subset (mapEmb_castVert_lastLayer hEm_ws) (by
              dsimp only; rw [edges_unionTensorEdges, castEdges_union]
              refine union_subset (fun _ he ↦ by rcases mem_map.mp he with ⟨_, he₀, rfl⟩
                                                 exact hTsub (map_castVert_mem_tensorProd he₀))
                (fun _ h ↦ hGs ▸ by simp [Eall, Eprev, h])) rfl
          have h1 : M1.IsWeaklySaturatedIn M0 H :=
            isWeaklySaturatedIn_union_of_subset
              (isWeaklySaturatedIn_lastLayer_succ hr hrm (mapEmb_castVert_lastLayer hE1_ws)) (by
                dsimp only; rw [edges_unionTensorEdges, castEdges_union, biCone_union]
                refine union_subset subset_union_left (union_subset (fun _ he ↦ by
                  rcases mem_biUnion.mp he with ⟨i, _, hi⟩
                  rcases mem_image.mp hi with ⟨_, he₁, rfl⟩
                  rcases mem_map.mp he₁ with ⟨_, he₀, rfl⟩
                  exact mem_union_right _ (hTsub (coneEdge_map_castVert_mem_tensorProd i he₀)))
                  (fun _ h ↦ mem_union_right _ (hGs ▸ by simp [Eall, E1all, h])))) rfl
          have h2 : F.IsWeaklySaturatedIn M1 H :=
            isWeaklySaturatedIn_union_of_subset
              (isWeaklySaturatedIn_lastLayer_succ hr hrm
                (isWeaklySaturatedIn_lastLayer_succ hr hrm (mapEmb_castVert_lastLayer hG2_ws))) (by
                dsimp only; rw [biCone_union]
                exact union_subset subset_union_left (union_subset
                  ((biCone_subset_lastLayer Subset.rfl).trans subset_union_left)
                  (fun _ h ↦ mem_union_right _ (mem_union_right _
                    (hGs ▸ by simp [Eall, E2all, h])))))
              (Subset.antisymm (union_subset (filter_subset _ _) (union_subset (filter_subset _ _)
                (union_subset (filter_subset _ _) (hGs ▸ union_subset
                  (tensorProd_complete_edges_subset_equipartiteComplete d (m + 1)) hEall_sub))))
                fun e heF ↦ by
                  by_cases hle2 : lastCount e ≤ 2
                  · exact mem_union_left _ (mem_filter.mpr ⟨heF, hle2⟩)
                  · exact mem_union_right _ (mem_union_right _ (mem_union_right _
                      (hGs ▸ by simp [Eall, E0, heF, show 3 ≤ lastCount e by omega]))))
          exact h2.trans (h1.trans h0)

/-- **Lemma `l:tensorpartite` (`arXiv:2109.03703`, Section 5)**: for `d ≥ 2` and positive part sizes
`r : Fin d → ℕ`, there exists `C : ℕ` (depending only on `d` and `r`) such that for every `n : ℕ`,
there is a set `E` of at most `C * n ^ (d - 2)` hyperedges in
`equipartiteComplete d d n \ (K_n^d × K_d^d)` whose union with `K_n^d × K_d^d` is weakly
`partiteComplete d r`-saturated in `equipartiteComplete d d n`. -/
theorem exists_tensorProd_equipartite_weaklySaturated {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (hr : ∀ i, 1 ≤ r i) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Finset (Fin n × Fin d)),
      ∃ hE : E ⊆ (equipartiteComplete d d n).edges \
        ((complete d (Fin n)).tensorProd (complete d (Fin d))).edges,
      #E ≤ C * n ^ (d - 2) ∧ (equipartiteComplete d d n).IsWeaklySaturatedIn
        (unionTensorEdges d n E (hE.trans sdiff_subset)) (partiteComplete d r) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let rmax : ℕ := univ.sup r
  have hrmax_ge : ∀ i : Fin (k + 2), r i ≤ rmax := fun i ↦ Finset.le_sup (mem_univ i)
  obtain ⟨C, hC⟩ := exists_tensorProd_equipartite_balanced k ((hr 0).trans (hrmax_ge 0))
  exact ⟨C, fun n ↦ by
    obtain ⟨E, hE, hcard, hws⟩ := hC n
    exact ⟨E, hE, by simpa using hcard, hws.of_pattern_covered fun _ he' ↦
      partiteComplete_pattern_covered hr hrmax_ge he'⟩⟩

/-! ### 4. Multipartite Tensoring Bound (Equation `eq:multitensor`) -/

/-- **Equation `eq:multitensor` (`arXiv:2109.03703`, Section 5)**: for `d ≥ 2` and positive part
sizes `r : Fin d → ℕ`, there exists `C : ℕ` (depending only on `d` and `r`) such that for every
`n : ℕ`, `wsat(K^d(n; d), K^d_r) ≤ d! * wsat(K_n^d, K^d_r) + C * n ^ (d - 2)`. -/
theorem wsatNumber_equipartiteComplete_le_factorial_mul {d : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (hr : ∀ i, 1 ≤ r i) :
    ∃ C : ℕ, ∀ n : ℕ, (equipartiteComplete d d n).wsatNumber (partiteComplete d r) ≤
      d.factorial * (complete d (Fin n)).wsatNumber (partiteComplete d r) + C * n ^ (d - 2) := by
  obtain ⟨C, hC⟩ := exists_tensorProd_equipartite_weaklySaturated hd r hr
  have hcol : ∃ c : PartiteVertex r → Fin d, (partiteComplete d r).IsHom (complete d (Fin d)) c :=
    ⟨Sigma.fst, isHom_iff.mpr fun e he ↦ by
      rcases mem_edges_partiteComplete_iff_injOn.mp he with ⟨hc, hinj⟩
      rw [mem_edges_complete, card_image_of_injOn hinj, hc]⟩
  refine ⟨C, fun n ↦ ?_⟩
  obtain ⟨E, hE, hEcard, hEws⟩ := hC n
  obtain ⟨G, hGws, hGcard⟩ := exists_isWeaklySaturatedIn_card_eq_wsatNumber
    ((complete d (Fin n)).tensorProd (complete d (Fin d))) (partiteComplete d r)
  have hws := hEws.trans (hGws.union (isWeaklySaturatedIn_self
    ⟨E, fun e he ↦ (equipartiteComplete d d n).edge_card e (mem_sdiff.mp (hE he)).1⟩
    (partiteComplete d r)))
  exact (wsatNumber_le_of_isWeaklySaturatedIn hws).trans ((card_union_le G.edges E).trans
    (Nat.add_le_add (hGcard ▸ wsatNumber_tensorProd_complete_le _ _ hcol) hEcard))

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness exercising Lemma `l:co-degree` and Equation `eq:multitensor`
(via Lemma `l:tensorpartite`) on `K_{2, 2}` (`δ* = 2`) and `K^3_{1, 2, 2}` (`δ* = 1`). -/
theorem exists_codegree_tensor_witness :
    let H₂ := partiteComplete 2 (![2, 2] : Fin 2 → ℕ)
    let H₃ := partiteComplete 3 (![1, 2, 2] : Fin 3 → ℕ)
    H₂.minPosCodegree = 2 ∧ H₃.minPosCodegree = 1 ∧
      (∃ C : ℕ, ∀ n : ℕ, (complete 2 (Fin n)).wsatNumber H₂ ≤ n + C) ∧
      (∃ C : ℕ, ∀ n : ℕ, (equipartiteComplete 3 3 n).wsatNumber H₃ ≤
        6 * (complete 3 (Fin n)).wsatNumber H₃ + C * n) := by
  intro H₂ H₃
  have hr₂ : ∀ i : Fin 2, 1 ≤ (![2, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hr₃ : ∀ i : Fin 3, 1 ≤ (![1, 2, 2] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hcod₂ : H₂.minPosCodegree = 2 :=
    minPosCodegree_partiteComplete_of_min_zero _ hr₂ (fun i ↦ by fin_cases i <;> decide)
  have hcod₃ : H₃.minPosCodegree = 1 :=
    minPosCodegree_partiteComplete_of_min_zero _ hr₃ (fun i ↦ by fin_cases i <;> decide)
  obtain ⟨C₂, hC₂⟩ := wsatNumber_complete_le_minPosCodegree (by omega : 2 ≤ 2) H₂
    ⟨mkPartEdge fun i ↦ ⟨0, hr₂ i⟩, mem_partiteComplete_edges.mpr ⟨_, rfl⟩⟩
  obtain ⟨C₃, hC₃⟩ := wsatNumber_equipartiteComplete_le_factorial_mul (by omega : 2 ≤ 3)
    (![1, 2, 2] : Fin 3 → ℕ) hr₃
  exact ⟨hcod₂, hcod₃, ⟨C₂, fun n ↦ by simpa [hcod₂, Nat.choose_one_right] using hC₂ n⟩,
    ⟨C₃, fun n ↦ by simpa [Nat.factorial] using hC₃ n⟩⟩

end Papers.arxiv_2109_03703
