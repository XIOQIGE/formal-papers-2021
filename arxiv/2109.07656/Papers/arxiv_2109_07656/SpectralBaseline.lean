module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.FamilyPartitions
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron

import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baseline Graph, Quadratic-Form Identity, and Spectral Lower Bounds

This module constructs the disjoint-union baseline graph and establishes the signless Laplacian
spectral lower bounds on the edge-deleted extremal families $\mathcal{A}_1(n, k, \delta)$ and
$\mathcal{A}_2(n, k, \delta)$ from Zhang, Feng, Liu, and Zhang ("The $Q$-index and connectivity of
graphs", `arXiv:2109.07656v1`).

We define $K_{n - \delta + k - 2} \cup \overline{K_{\delta - k + 2}}$ on `ExtVert n k δ`, compute
its signless Laplacian spectral radius, prove the exact quadratic-form difference formula between
$A(n, k, \delta) - E'$ and the baseline graph, and deduce lower bounds on $q(G)$ across
$\mathcal{A}_1(n, k, \delta)$ and $\mathcal{A}_2(n, k, \delta)$. All results hold under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Disjoint-union baseline graph and quadratic-form difference -/

section BaselineAndQuadraticForm

/-- The disjoint-union baseline graph $K_{n - \delta + k - 2} \cup \overline{K_{\delta - k + 2}}$
on `ExtVert n k δ`, having a complete graph on `vertYZ n k δ` and isolated vertices on
`vertX n k δ`. -/
def baseGraphYZ (n k δ : ℕ) : SimpleGraph (ExtVert n k δ) where
  Adj u v := u ≠ v ∧ u ∈ vertYZ n k δ ∧ v ∈ vertYZ n k δ
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional unfolding of adjacency in `baseGraphYZ`. -/
theorem baseGraphYZ_def (n k δ : ℕ) :
    (baseGraphYZ n k δ).Adj =
      fun u v ↦ u ≠ v ∧ u ∈ vertYZ n k δ ∧ v ∈ vertYZ n k δ := (rfl)

@[simp]
theorem baseGraphYZ_adj {n k δ : ℕ} {u v : ExtVert n k δ} :
    (baseGraphYZ n k δ).Adj u v ↔ u ≠ v ∧ u ∈ vertYZ n k δ ∧ v ∈ vertYZ n k δ := by
  rw [baseGraphYZ_def]

/-- Decidability of adjacency in `baseGraphYZ n k δ`. -/
instance instDecidableRelBaseGraphYZAdj (n k δ : ℕ) : DecidableRel (baseGraphYZ n k δ).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ u ∈ vertYZ n k δ ∧ v ∈ vertYZ n k δ) baseGraphYZ_adj.symm

/-- Every edge of `baseGraphYZ n k δ` is an edge of `extGraphA n k δ`. -/
theorem baseGraphYZ_le_extGraphA (n k δ : ℕ) : baseGraphYZ n k δ ≤ extGraphA n k δ := by
  intro u v huv
  rw [baseGraphYZ_adj] at huv
  rcases huv with ⟨hne, hu, hv⟩
  rw [extGraphA_adj_iff]
  refine ⟨hne, ?_⟩
  rcases mem_vertYZ_iff.mp hu with huY | huZ
  · exact Or.inl huY
  · rcases mem_vertYZ_iff.mp hv with hvY | hvZ
    · exact Or.inr (Or.inl hvY)
    · exact Or.inr (Or.inr (Or.inr ⟨huZ, hvZ⟩))

/-- The edge set of `baseGraphYZ n k δ` is `yzEdges n k δ`. -/
@[simp]
theorem edgeFinset_baseGraphYZ (n k δ : ℕ) :
    (baseGraphYZ n k δ).edgeFinset = yzEdges n k δ := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_yzEdges_iff]
  constructor
  · rintro ⟨hne, hu, hv⟩
    refine ⟨baseGraphYZ_le_extGraphA n k δ ⟨hne, hu, hv⟩, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  · rintro ⟨hadj, hall⟩
    exact ⟨(extGraphA n k δ).ne_of_adj hadj,
      hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v)⟩

private def extVertRearrangeEquiv (n k δ : ℕ) :
    ExtVert n k δ ≃ (Fin (k - 1) ⊕ Fin (n - δ - 1)) ⊕ Fin (δ - k + 2) where
  toFun
    | .inl y => .inl (.inl y)
    | .inr (.inl x) => .inr x
    | .inr (.inr z) => .inl (.inr z)
  invFun
    | .inl (.inl y) => .inl y
    | .inl (.inr z) => .inr (.inr z)
    | .inr x => .inr (.inl x)
  left_inv := by rintro (y | x | z) <;> rfl
  right_inv := by rintro ((y | z) | x) <;> rfl

private def baseGraphYZIsoSumTopBot (n k δ : ℕ) :
    baseGraphYZ n k δ ≃g
      (⊤ : SimpleGraph (Fin (k - 1) ⊕ Fin (n - δ - 1))) ⊕g
        (⊥ : SimpleGraph (Fin (δ - k + 2))) where
  toEquiv := extVertRearrangeEquiv n k δ
  map_rel_iff' := by
    intro u v
    rcases u with u | u | u <;> rcases v with v | v | v <;>
      simp [extVertRearrangeEquiv]

/-- For `2 ≤ k` and `δ + 1 ≤ n`, the signless Laplacian spectral radius of `baseGraphYZ n k δ`
equals `2 * (n - δ + k - 3)`. -/
theorem signlessLapSpectralRadius_baseGraphYZ {n k δ : ℕ} (hk : 2 ≤ k) (hδn : δ + 1 ≤ n) :
    (baseGraphYZ n k δ).signlessLapSpectralRadius = 2 * ((n : ℝ) - δ + k - 3) := by
  have : Nonempty (Fin (k - 1) ⊕ Fin (n - δ - 1)) := ⟨.inl ⟨0, by omega⟩⟩
  let _ := TauCeti.instDecidableRelSumAdj
    (⊤ : SimpleGraph (Fin (k - 1) ⊕ Fin (n - δ - 1)))
    (⊥ : SimpleGraph (Fin (δ - k + 2)))
  rw [(baseGraphYZIsoSumTopBot n k δ).signlessLapSpectralRadius_eq,
    SimpleGraph.signlessLapSpectralRadius_sum_top_bot]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hn1 : ((n - δ - 1 : ℕ) : ℝ) = (n : ℝ) - δ - 1 := by
    have h1 : n - δ - 1 = n - (δ + 1) := by omega
    rw [h1, Nat.cast_sub hδn, Nat.cast_add, Nat.cast_one]
    ring
  rw [hk1, hn1]
  ring

/-- Quadratic term `(x u + x v) ^ 2` associated to an unordered pair `e = s(u, v)` on
`ExtVert n k δ`. -/
def edgeQuadSum {n k δ : ℕ} (x : ExtVert n k δ → ℝ) (e : Sym2 (ExtVert n k δ)) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (x u + x v) ^ 2, fun u v ↦ by ring⟩ e

/-- Definitional unfolding of `edgeQuadSum`. -/
theorem edgeQuadSum_def {n k δ : ℕ} (x : ExtVert n k δ → ℝ) (e : Sym2 (ExtVert n k δ)) :
    edgeQuadSum x e = Sym2.lift ⟨fun u v ↦ (x u + x v) ^ 2, fun u v ↦ by ring⟩ e := (rfl)

@[simp]
theorem edgeQuadSum_mk {n k δ : ℕ} (x : ExtVert n k δ → ℝ) (u v : ExtVert n k δ) :
    edgeQuadSum x s(u, v) = (x u + x v) ^ 2 := (rfl)

private lemma dotProduct_deleteEdges_eq_sub_sum {n k δ : ℕ}
    (H : SimpleGraph (ExtVert n k δ)) [DecidableRel H.Adj]
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ⊆ H.edgeFinset)
    (x : ExtVert n k δ → ℝ)
    [DecidableRel (H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj] :
    x ⬝ᵥ ((H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapMatrix ℝ *ᵥ x) =
      x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) - ∑ e ∈ E', edgeQuadSum x e := by
  rw [(H.deleteEdges (E' : Set _)).dotProduct_signlessLapMatrix_mulVec,
    H.dotProduct_signlessLapMatrix_mulVec]
  suffices h :
      (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ, if H.Adj i j then (x i + x j) ^ 2 else 0) -
        (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
          if (H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj i j
            then (x i + x j) ^ 2 else 0) =
        2 * ∑ e ∈ E', edgeQuadSum x e by
    linarith
  have hpoint : ∀ i j : ExtVert n k δ,
      (if H.Adj i j then (x i + x j) ^ 2 else 0) -
        (if (H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj i j
          then (x i + x j) ^ 2 else 0) =
        if s(i, j) ∈ E' then (x i + x j) ^ 2 else 0 := by
    intro i j
    by_cases hmem : s(i, j) ∈ E'
    · have hadj : H.Adj i j := mem_edgeFinset.mp (hE' hmem)
      have hndel : ¬ (H.deleteEdges (E' : Set _)).Adj i j := by
        rw [deleteEdges_adj]; exact fun h ↦ h.2 hmem
      simp only [hadj, hndel, hmem, ↓reduceIte, sub_zero]
    · have hiff : (H.deleteEdges (E' : Set _)).Adj i j ↔ H.Adj i j := by
        rw [deleteEdges_adj]; exact ⟨And.left, fun h ↦ ⟨h, hmem⟩⟩
      simp only [hiff, hmem, ↓reduceIte, sub_self]
  have hsub_sum :
      (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ, if H.Adj i j then (x i + x j) ^ 2 else 0) -
        (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
          if (H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj i j
            then (x i + x j) ^ 2 else 0) =
        ∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
          if s(i, j) ∈ E' then (x i + x j) ^ 2 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpoint i j
  rw [hsub_sum]
  clear ‹DecidableRel (H.deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj› hpoint hsub_sum
  induction E' using Finset.induction_on with
  | empty => simp
  | @insert e s he_notMem ih =>
    have hs_sub : s ⊆ H.edgeFinset := (Finset.subset_insert e s).trans hE'
    have he_mem : e ∈ H.edgeFinset := hE' (Finset.mem_insert_self e s)
    induction e using Sym2.ind with | _ u v =>
    have huv_ne : u ≠ v := H.ne_of_adj (mem_edgeFinset.mp he_mem)
    have hsplit : ∀ i j : ExtVert n k δ,
        (if s(i, j) ∈ insert s(u, v) s then (x i + x j) ^ 2 else 0) =
          (if s(i, j) ∈ s then (x i + x j) ^ 2 else 0) +
            (if i = u ∧ j = v then (x i + x j) ^ 2 else 0) +
            (if i = v ∧ j = u then (x i + x j) ^ 2 else 0) := by
      intro i j
      by_cases h1 : i = u ∧ j = v
      · obtain ⟨hi, hj⟩ := h1
        subst hi hj
        have h2 : ¬ (i = j ∧ j = i) := fun h ↦ huv_ne h.1
        simp only [Finset.mem_insert_self, he_notMem, and_self, h2, ↓reduceIte, zero_add, add_zero]
      · by_cases h2 : i = v ∧ j = u
        · obtain ⟨hi, hj⟩ := h2
          subst hi hj
          have hmem_ins : s(i, j) ∈ insert s(j, i) s := by
            rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          have hnot_s : s(i, j) ∉ s := by rwa [Sym2.eq_swap]
          simp only [hmem_ins, hnot_s, h1, and_self, ↓reduceIte, zero_add]
        · have hne_e : s(i, j) ≠ s(u, v) := by rw [ne_eq, Sym2.eq_iff]; tauto
          simp only [Finset.mem_insert, hne_e, false_or, h1, h2, ↓reduceIte, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
        if i = u ∧ j = v then (x i + x j) ^ 2 else 0) = (x u + x v) ^ 2 := by
      simp_rw [ite_and]; simp
    have hs2 : (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
        if i = v ∧ j = u then (x i + x j) ^ 2 else 0) = (x v + x u) ^ 2 := by
      simp_rw [ite_and]; simp
    rw [ih hs_sub, hs1, hs2, Finset.sum_insert he_notMem, edgeQuadSum_mk]
    ring

private lemma dotProduct_extGraphA_sub_baseGraphYZ (n k δ : ℕ) (x : ExtVert n k δ → ℝ) :
    x ⬝ᵥ ((extGraphA n k δ).signlessLapMatrix ℝ *ᵥ x) -
      x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) =
      (1 / 2 : ℝ) * (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) +
        ∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
  rw [(extGraphA n k δ).dotProduct_signlessLapMatrix_mulVec,
    (baseGraphYZ n k δ).dotProduct_signlessLapMatrix_mulVec, ← sub_div]
  let f : ExtVert n k δ → ExtVert n k δ → ℝ := fun i j ↦
    (if (extGraphA n k δ).Adj i j then (x i + x j) ^ 2 else 0) -
      (if (baseGraphYZ n k δ).Adj i j then (x i + x j) ^ 2 else 0)
  have hsplit_univ : ∀ g : ExtVert n k δ → ℝ,
      (∑ v : ExtVert n k δ, g v) = (∑ v ∈ vertX n k δ, g v) + ∑ v ∈ vertYZ n k δ, g v := by
    intro g
    rw [← Finset.sum_union (disjoint_vertX_vertYZ n k δ), vertX_union_vertYZ]
  have hsum_eq :
      (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ, f i j) =
        (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) +
          2 * ∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
    rw [hsplit_univ]
    have hX : (∑ i ∈ vertX n k δ, ∑ j : ExtVert n k δ, f i j) =
        (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) +
          ∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsplit_univ]
      have hniYZ : i ∉ vertYZ n k δ :=
        Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) hi
      have hXX : (∑ j ∈ vertX n k δ, f i j) =
          ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2 := by
        have hcongr : ∀ j ∈ vertX n k δ,
            f i j = if j = i then 0 else (x i + x j) ^ 2 := by
          intro j hj
          dsimp [f]
          have hB : ¬ (baseGraphYZ n k δ).Adj i j := by simp [hniYZ]
          by_cases hji : j = i
          · subst hji; simp
          · have hA : (extGraphA n k δ).Adj i j :=
              extGraphA_adj_iff.mpr ⟨Ne.symm hji, Or.inr (Or.inr (Or.inl ⟨hi, hj⟩))⟩
            simp only [hA, hB, hji, ↓reduceIte, sub_zero]
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_erase_add _ _ hi]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Finset.ne_of_mem_erase hj]
      have hXYZ : (∑ j ∈ vertYZ n k δ, f i j) =
          ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
        rw [vertYZ_def, Finset.sum_union (disjoint_vertY_vertZ n k δ)]
        have hXY : (∑ j ∈ vertY n k δ, f i j) = ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp [f]
          have hB : ¬ (baseGraphYZ n k δ).Adj i j := by simp [hniYZ]
          have hij_ne : i ≠ j :=
            fun h ↦ Finset.disjoint_right.mp (disjoint_vertY_vertX n k δ) hi (h ▸ hj)
          have hA : (extGraphA n k δ).Adj i j :=
            extGraphA_adj_iff.mpr ⟨hij_ne, Or.inr (Or.inl hj)⟩
          simp only [hA, hB, ↓reduceIte, sub_zero]
        have hXZ : (∑ j ∈ vertZ n k δ, f i j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          dsimp [f]
          have hB : ¬ (baseGraphYZ n k δ).Adj i j := by simp [hniYZ]
          have hA : ¬ (extGraphA n k δ).Adj i j := by
            obtain ⟨ux, rfl⟩ := mem_vertX_iff.mp hi
            obtain ⟨uz, rfl⟩ := mem_vertZ_iff.mp hj
            exact not_extGraphA_adj_inr_inl_inr_inr ux uz
          simp only [hA, hB, ↓reduceIte, sub_self]
        rw [hXY, hXZ, add_zero]
      rw [hXX, hXYZ]
    have hYZ : (∑ i ∈ vertYZ n k δ, ∑ j : ExtVert n k δ, f i j) =
        ∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2 := by
      have hrow : ∀ i ∈ vertYZ n k δ,
          (∑ j : ExtVert n k δ, f i j) = ∑ j ∈ vertX n k δ, f i j := by
        intro i hi
        rw [hsplit_univ]
        have hYZYZ : (∑ j ∈ vertYZ n k δ, f i j) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          dsimp [f]
          by_cases hij : i = j
          · subst hij; simp
          · have hB : (baseGraphYZ n k δ).Adj i j := ⟨hij, hi, hj⟩
            have hA : (extGraphA n k δ).Adj i j := baseGraphYZ_le_extGraphA n k δ hB
            simp only [hA, hB, ↓reduceIte, sub_self]
        rw [hYZYZ, add_zero]
      rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnjYZ : j ∉ vertYZ n k δ :=
        Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) hj
      rw [vertYZ_def, Finset.sum_union (disjoint_vertY_vertZ n k δ)]
      have hYX : (∑ i ∈ vertY n k δ, f i j) = ∑ i ∈ vertY n k δ, (x j + x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp [f]
        have hB : ¬ (baseGraphYZ n k δ).Adj i j := by simp [hnjYZ]
        have hij_ne : i ≠ j :=
          fun h ↦ Finset.disjoint_left.mp (disjoint_vertY_vertX n k δ) hi (h ▸ hj)
        have hA : (extGraphA n k δ).Adj i j := extGraphA_adj_iff.mpr ⟨hij_ne, Or.inl hi⟩
        simp only [hA, hB, ↓reduceIte, sub_zero]
        ring
      have hZX : (∑ i ∈ vertZ n k δ, f i j) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        dsimp [f]
        have hB : ¬ (baseGraphYZ n k δ).Adj i j := by simp [hnjYZ]
        have hA : ¬ (extGraphA n k δ).Adj i j := by
          obtain ⟨uz, rfl⟩ := mem_vertZ_iff.mp hi
          obtain ⟨ux, rfl⟩ := mem_vertX_iff.mp hj
          exact not_extGraphA_adj_inr_inr_inr_inl uz ux
        simp only [hA, hB, ↓reduceIte, sub_self]
      rw [hYX, hZX, add_zero]
    rw [hX, hYZ]
    ring
  have hsub_sum :
      (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
          if (extGraphA n k δ).Adj i j then (x i + x j) ^ 2 else 0) -
        (∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ,
          if (baseGraphYZ n k δ).Adj i j then (x i + x j) ^ 2 else 0) =
        ∑ i : ExtVert n k δ, ∑ j : ExtVert n k δ, f i j := by
    simp_rw [← Finset.sum_sub_distrib, f]
  rw [hsub_sum, hsum_eq]
  ring

/-- Exact quadratic-form difference between `(extGraphA n k δ).deleteEdges (E' : Set _)` and the
disjoint-union baseline `baseGraphYZ n k δ` for any `E' ⊆ yzEdges n k δ`. -/
theorem dotProduct_signlessLapMatrix_deleteEdges_sub_baseGraphYZ {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ⊆ yzEdges n k δ)
    (x : ExtVert n k δ → ℝ) :
    x ⬝ᵥ (((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapMatrix ℝ
        *ᵥ x) -
      x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) =
      (1 / 2 : ℝ) * (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) +
        (∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2) -
        ∑ e ∈ E', edgeQuadSum x e := by
  have hdel := dotProduct_deleteEdges_eq_sub_sum (extGraphA n k δ)
    (hE'.trans (yzEdges_subset_edgeFinset n k δ)) x
  have hbase := dotProduct_extGraphA_sub_baseGraphYZ n k δ x
  linarith

end BaselineAndQuadraticForm

/-! ### Spectral lower bounds on $\mathcal{A}_1(n, k, \delta)$ and $\mathcal{A}_2(n, k, \delta)$ -/

section FamilyLowerBounds

private def indicatorYZ (n k δ : ℕ) : ExtVert n k δ → ℝ :=
  fun i ↦ if i ∈ vertYZ n k δ then 1 else 0

private lemma indicatorYZ_ne_zero {n k δ : ℕ} (hk : 2 ≤ k) :
    indicatorYZ n k δ ≠ 0 := by
  intro h0
  have hy : (Sum.inl ⟨0, by omega⟩ : ExtVert n k δ) ∈ vertYZ n k δ := by simp
  have hval := congrFun h0 (.inl ⟨0, by omega⟩)
  simp [indicatorYZ, hy] at hval

private lemma indicatorYZ_dotProduct_self (n k δ : ℕ) :
    indicatorYZ n k δ ⬝ᵥ indicatorYZ n k δ = ((vertYZ n k δ).card : ℝ) := by
  change (∑ i : ExtVert n k δ, indicatorYZ n k δ i * indicatorYZ n k δ i) = _
  rw [← vertX_union_vertYZ n k δ, Finset.sum_union (disjoint_vertX_vertYZ n k δ)]
  have hX : (∑ i ∈ vertX n k δ, indicatorYZ n k δ i * indicatorYZ n k δ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : i ∉ vertYZ n k δ :=
      Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) hi
    simp [indicatorYZ, hni]
  have hYZ : (∑ i ∈ vertYZ n k δ, indicatorYZ n k δ i * indicatorYZ n k δ i) =
      ((vertYZ n k δ).card : ℝ) := by
    have hcongr : ∀ i ∈ vertYZ n k δ, indicatorYZ n k δ i * indicatorYZ n k δ i = 1 := by
      intro i hi; simp [indicatorYZ, hi]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

private lemma indicatorYZ_dotProduct_baseGraphYZ {n k δ : ℕ} (hk : 2 ≤ k) (hδn : δ + 1 ≤ n) :
    indicatorYZ n k δ ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ indicatorYZ n k δ) =
      2 * ((n : ℝ) - δ + k - 3) * (indicatorYZ n k δ ⬝ᵥ indicatorYZ n k δ) := by
  have heig : (baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ indicatorYZ n k δ =
      (2 * ((n : ℝ) - δ + k - 3)) • indicatorYZ n k δ := by
    ext v
    rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ vertYZ n k δ
    · have hnb : (baseGraphYZ n k δ).neighborFinset v = (vertYZ n k δ).erase v := by
        ext u; simp [mem_neighborFinset, hv, eq_comm]
      have hdeg : (baseGraphYZ n k δ).degree v = n - δ + k - 3 := by
        rw [← card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hv,
          card_vertYZ (by omega) hδn]
        omega
      have hdegR : ((baseGraphYZ n k δ).degree v : ℝ) = (n : ℝ) - δ + k - 3 := by
        rw [hdeg]
        have h1 : n - δ + k - 3 = (n + k) - (δ + 3) := by omega
        rw [h1, Nat.cast_sub (by omega)]
        push_cast; ring
      have hsum : (∑ u ∈ (baseGraphYZ n k δ).neighborFinset v, indicatorYZ n k δ u) =
          (n : ℝ) - δ + k - 3 := by
        rw [hnb]
        have hcongr : ∀ u ∈ (vertYZ n k δ).erase v, indicatorYZ n k δ u = 1 := by
          intro u hu; simp [indicatorYZ, Finset.mem_of_mem_erase hu]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← hnb, card_neighborFinset_eq_degree, hdegR]
      rw [hdegR, hsum]
      simp only [indicatorYZ, hv, ↓reduceIte, mul_one]
      ring
    · have hnb : (baseGraphYZ n k δ).neighborFinset v = ∅ := by
        ext u; simp [mem_neighborFinset, hv]
      have hdeg : (baseGraphYZ n k δ).degree v = 0 := by
        rw [← card_neighborFinset_eq_degree, hnb, Finset.card_empty]
      simp [indicatorYZ, hv, hnb, hdeg]
  rw [heig, dotProduct_smul, smul_eq_mul]

private lemma indicatorYZ_dotProduct_deleteEdges_sub_baseGraphYZ {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ⊆ yzEdges n k δ) :
    indicatorYZ n k δ ⬝ᵥ
        (((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapMatrix ℝ
          *ᵥ indicatorYZ n k δ) -
      indicatorYZ n k δ ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ indicatorYZ n k δ) =
      ((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) - 4 * (E'.card : ℝ) := by
  rw [dotProduct_signlessLapMatrix_deleteEdges_sub_baseGraphYZ hE' (indicatorYZ n k δ)]
  have hs1 : (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i,
      (indicatorYZ n k δ i + indicatorYZ n k δ j) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hni : i ∉ vertYZ n k δ :=
      Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) hi
    have hnj : j ∉ vertYZ n k δ :=
      Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) (Finset.mem_of_mem_erase hj)
    simp [indicatorYZ, hni, hnj]
  have hs2 : (∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ,
      (indicatorYZ n k δ i + indicatorYZ n k δ j) ^ 2) =
      ((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have hcongr : ∀ i ∈ vertX n k δ,
        (∑ j ∈ vertY n k δ, (indicatorYZ n k δ i + indicatorYZ n k δ j) ^ 2) =
          ((k - 1 : ℕ) : ℝ) := by
      intro i hi
      have hni : i ∉ vertYZ n k δ :=
        Finset.disjoint_left.mp (disjoint_vertX_vertYZ n k δ) hi
      have hinner : ∀ j ∈ vertY n k δ,
          (indicatorYZ n k δ i + indicatorYZ n k δ j) ^ 2 = 1 := by
        intro j hj
        have hjYZ : j ∈ vertYZ n k δ := mem_vertYZ_iff.mpr (Or.inl hj)
        simp [indicatorYZ, hni, hjYZ]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one, card_vertY]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_vertX]
  have hs3 : (∑ e ∈ E', edgeQuadSum (indicatorYZ n k δ) e) = 4 * (E'.card : ℝ) := by
    have hcongr : ∀ e ∈ E', edgeQuadSum (indicatorYZ n k δ) e = 4 := by
      intro e he
      have he_yz := (mem_yzEdges_iff.mp (hE' he)).2
      induction e using Sym2.ind with | _ u v =>
      have hu : u ∈ vertYZ n k δ := he_yz u (Sym2.mem_mk_left u v)
      have hv : v ∈ vertYZ n k δ := he_yz v (Sym2.mem_mk_right u v)
      simp only [edgeQuadSum_mk, indicatorYZ, hu, hv, ↓reduceIte]
      norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hs1, hs2, hs3]
  ring

/-- Every graph `G` in $\mathcal{A}_1(n, k, \delta)$ with `3 ≤ k ≤ δ` and
`thresholdOrder k δ ≤ n` has signless Laplacian spectral radius at least `2 * (n - δ + k - 3)`. -/
theorem lemma31 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hG : InFamilyA1 n k δ G) :
    2 * ((n : ℝ) - δ + k - 3) ≤ G.signlessLapSpectralRadius := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA1_iff n k δ G).mp hG
  rw [e.signlessLapSpectralRadius_eq]
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hbase := indicatorYZ_dotProduct_baseGraphYZ (n := n) (k := k) (δ := δ)
    (by omega) (by omega)
  have hdiff := indicatorYZ_dotProduct_deleteEdges_sub_baseGraphYZ hsub
  have h4 : 4 * (E'.card : ℝ) ≤ ((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have hnat : 4 * E'.card ≤ (δ - k + 2) * (k - 1) :=
      (Nat.mul_le_mul_left 4 hcard).trans (four_mul_delThreshold_le k δ)
    exact_mod_cast hnat
  refine SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec
    (indicatorYZ_ne_zero (by omega)) ?_
  linarith

/-- Every graph `G` in $\mathcal{A}_2(n, k, \delta)$ with `3 ≤ k ≤ δ` and
`thresholdOrder k δ ≤ n` has signless Laplacian spectral radius strictly greater than
`2 * (n - δ + k - 3) - 1`. -/
theorem lemma32 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hG : InFamilyA2 n k δ G) :
    2 * ((n : ℝ) - δ + k - 3) - 1 < G.signlessLapSpectralRadius := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA2_iff n k δ G).mp hG
  rw [e.signlessLapSpectralRadius_eq]
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  let z := indicatorYZ n k δ
  have hbase := indicatorYZ_dotProduct_baseGraphYZ (n := n) (k := k) (δ := δ)
    (by omega) (by omega)
  have hdiff := indicatorYZ_dotProduct_deleteEdges_sub_baseGraphYZ hsub
  have h4 : 4 * (E'.card : ℝ) ≤ ((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) + 4 := by
    rw [hcard]
    have hnat : 4 * delThreshold k δ ≤ (δ - k + 2) * (k - 1) := four_mul_delThreshold_le k δ
    have hcast : (4 : ℝ) * ((delThreshold k δ : ℝ) + 1) ≤
        (((δ - k + 2) * (k - 1) : ℕ) : ℝ) + 4 := by
      have : (4 : ℝ) * (delThreshold k δ : ℝ) ≤ (((δ - k + 2) * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  have hZ := two_mul_floor_add_one_lt_Z hk hkδ hn
  have hzz_card : (vertYZ n k δ).card = n - δ + k - 2 := card_vertYZ (by omega) (by omega)
  have hgt4_nat : 4 < (vertYZ n k δ).card := by
    rw [hzz_card]
    omega
  have hzz_gt4 : (4 : ℝ) < z ⬝ᵥ z := by
    dsimp [z]
    rw [indicatorYZ_dotProduct_self]
    exact_mod_cast hgt4_nat
  have hzz_pos : (0 : ℝ) < z ⬝ᵥ z := by linarith
  let r : ℝ := 2 * ((n : ℝ) - δ + k - 3) - 4 / (z ⬝ᵥ z)
  have hr_le : r ≤
      ((extGraphA n k δ).deleteEdges (E' : Set _)).signlessLapSpectralRadius := by
    refine SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec
      (indicatorYZ_ne_zero (by omega)) ?_
    have hr_mul : r * (z ⬝ᵥ z) = 2 * ((n : ℝ) - δ + k - 3) * (z ⬝ᵥ z) - 4 := by
      dsimp [r]
      rw [sub_mul, div_mul_cancel₀ 4 hzz_pos.ne']
    change r * (z ⬝ᵥ z) ≤ _
    linarith
  have hdiv_lt : 4 / (z ⬝ᵥ z) < 1 := (div_lt_one hzz_pos).mpr hzz_gt4
  have hlt_r : 2 * ((n : ℝ) - δ + k - 3) - 1 < r := by dsimp [r]; linarith
  exact hlt_r.trans_le hr_le

/-- For `3 ≤ k ≤ δ`, `thresholdOrder k δ ≤ n`, and `G` in $\mathcal{A}_2(n, k, \delta)$,
the signless Laplacian spectral radius satisfies `n + 1 < G.signlessLapSpectralRadius`. -/
theorem add_one_lt_signlessLapSpectralRadius_of_inFamilyA2
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hG : InFamilyA2 n k δ G) :
    (n : ℝ) + 1 < G.signlessLapSpectralRadius := by
  have hq := lemma32 hk hkδ hn hG
  have h25 : (2 : ℝ) * δ + 5 ≤ (n : ℝ) + k := by
    exact_mod_cast two_mul_add_five_le_add_of_thresholdOrder_le hk hkδ hn
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end FamilyLowerBounds

end Papers.arxiv_2109_07656
