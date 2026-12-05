module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import Papers.arxiv_2104_12270.ChainGenus
public import PaperLib.Combinatorics.Grid.PrismGrid
public import PaperLib.Combinatorics.Grid.AllOddCube
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.UpperEmbeddable
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Interpolation

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Genus, Genus Range, and Planar/Toroidal Classification of Grid Graphs

Formalizes Sections `sec:GenusRange` and `sec:planarandtoroidal` of Millichap and Salinas
(*Embedding Grid Graphs on Surfaces*, `arXiv:2104.12270`):

- `thm_UEmaintheorem` (`thm:UEmaintheorem`): every positive-parameter $k$-dimensional grid graph is
  upper-embeddable.
- `thm_MaxGenusGrids` (`thm:MaxGenusGrids`): exact closed formula for the maximum orientable genus
  of `gridGraph α`.
- `cor_hypercuberange`, `cor_hypercuberange_hypercube` (`cor:hypercuberange`): exact genus range
  of the unit $k$-cube grid `gridGraph (fun _ : Fin k ↦ 1)` and `SimpleGraph.hypercubeGraph k`.
- `graphGenus_gridGraph_eq_zero_iff`, `prop_PlanarGrid` (`prop:PlanarGrid`): classification of
  planar grid graphs.
- `thm_gridtorus` (`thm:gridtorus`): classification of grid graphs that 2-cell embed orientably on
  the torus.
- `minimalGenusGridParams_bound`, `thm_minimalGenusGrids_finite_iff`, `gridParamIsoSetoid`,
  `minimalGenusGridIsoClasses`, `thm_minimalGenusGrids_isoClasses_finite_iff`: finiteness of
  minimal-genus grid graphs $\mathscr{C}_g$ if and only if $g \ne 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section Helpers

private lemma graphGenus_le_of_axisEmb {m k : ℕ} {β : Fin m → ℕ} {α : Fin k → ℕ}
    (e : Fin m ↪ Fin k) (hle : ∀ i : Fin m, β i ≤ α (e i)) :
    (Combinatorics.Grid.gridGraph β).graphGenus ≤ (Combinatorics.Grid.gridGraph α).graphGenus :=
  (SimpleGraph.Embedding.isMinor ((Combinatorics.Grid.gridGraphEmbOfLe hle).trans
    (Combinatorics.Grid.gridGraphDropAxisEmb α e))).graphGenus_le

private lemma card_vertex_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hcard := hT.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTG he
  have hle := Finset.card_le_card hsub
  omega

private lemma exists_surfaceEmbedding_iff_genus_range {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α) (g : ℕ) :
    (∃ Φ : (Combinatorics.Grid.gridGraph α).SurfaceEmbedding,
        Φ.IsOrientable ∧ Φ.genus = g) ↔
      (Combinatorics.Grid.gridGraph α).graphGenus ≤ g ∧
        g ≤ (Combinatorics.Grid.gridGraph α).maxGraphGenus := by
  constructor
  · rintro ⟨Φ, ho, rfl⟩
    have hrot : SimpleGraph.IsGraphRotation (Combinatorics.Grid.gridGraph α)
        (Φ.toRotationMap ho).rot := fun _ _ ↦ (Φ.toRotationMap ho).sameCycle_rot_iff
    have hgen := SimpleGraph.SurfaceEmbedding.genus_eq_rotationGenus_toRotationMap Φ ho
    exact ⟨hgen ▸ SimpleGraph.graphGenus_le_rotationGenus hrot,
      hgen ▸ SimpleGraph.rotationGenus_le_maxGraphGenus hrot⟩
  · rintro ⟨hmin, hmax⟩
    have _ : Nontrivial (∀ i : Fin k, Fin (α i + 1)) := nontrivial_gridGraph_vertex hk hα
    obtain ⟨Φ, ho, hΦ⟩ := SimpleGraph.exists_surfaceEmbedding_genus_eq_of_le_of_le
      (Combinatorics.Grid.connected_gridGraph α) hmin hmax
    exact ⟨Φ.reindexFace Equiv.ulift, (Φ.reindexFace_isOrientable_iff _).mpr ho,
      (Φ.reindexFace_genus _).trans hΦ⟩

private lemma exists_third_fin3 (i₀ i₁ : Fin 3) (h : i₁ ≠ i₀) :
    ∃ i₂ : Fin 3, i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
  fin_cases i₀ <;> fin_cases i₁ <;> first | exact absurd rfl h | decide

end Helpers

section MaximumGenusAndRange

/-- Every positive-parameter $k$-dimensional grid graph is upper-embeddable (`thm:UEmaintheorem`).
-/
theorem thm_UEmaintheorem {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).IsUpperEmbeddable := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hαeq : α = ![α 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hαeq]
    exact (SimpleGraph.IsUpperEmbeddable.pathGraph_add_one (α 0)).iso
      (Combinatorics.Grid.gridGraphOneIsoPathGraph (α 0)).symm
  | succ m hm _ =>
    have hinit : IsPositiveGridParam (Fin.init α) :=
      (isPositiveGridParam_iff _).mpr fun i ↦ hα.one_le i.castSucc
    have _ : Nontrivial (∀ i : Fin m, Fin (Fin.init α i + 1)) :=
      nontrivial_gridGraph_vertex hm hinit
    have hlast : 1 < α (Fin.last m) + 1 := Nat.lt_succ_of_le (hα.one_le (Fin.last m))
    have _ : Nontrivial (Fin (α (Fin.last m) + 1)) :=
      ⟨⟨0, ⟨1, hlast⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
    have hbox := SimpleGraph.IsUpperEmbeddable.boxProd
      (Combinatorics.Grid.connected_gridGraph (Fin.init α))
      (SimpleGraph.connected_pathGraph_add_one (α (Fin.last m)))
    have hiso := hbox.iso
      (Combinatorics.Grid.gridGraphSnocIso (Fin.init α) (α (Fin.last m))).symm
    rwa [Fin.snoc_init_self α] at hiso

/-- Exact formula for the maximum orientable genus of `gridGraph α` (`thm:MaxGenusGrids`). -/
theorem thm_MaxGenusGrids {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α) :
    ((Combinatorics.Grid.gridGraph α).maxGraphGenus : ℤ) =
      Int.floor ((1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
        ((∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) + 1 / 2) := by
  have hue := (SimpleGraph.isUpperEmbeddable_iff (Combinatorics.Grid.gridGraph α)).mp
    (thm_UEmaintheorem hk α hα)
  have hle := card_vertex_le_card_edgeFinset_add_one (Combinatorics.Grid.connected_gridGraph α)
  set b : ℕ := (Combinatorics.Grid.gridGraph α).edgeFinset.card + 1 -
    Fintype.card (∀ i : Fin k, Fin (α i + 1))
  have hbq : (b : ℚ) = ((Combinatorics.Grid.gridGraph α).edgeFinset.card : ℚ) + 1 -
      (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) := by
    dsimp only [b]; rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  have hV : (Fintype.card (∀ i : Fin k, Fin (α i + 1)) : ℚ) =
      ∏ i : Fin k, ((α i : ℚ) + 1) := by
    rw [Combinatorics.Grid.card_gridGraph_vertex]; push_cast; rfl
  have hE := Combinatorics.Grid.card_edgeFinset_gridGraph_rat α
  have hformula : (1 / 2 : ℚ) * (∏ i : Fin k, ((α i : ℚ) + 1)) *
      ((∑ i : Fin k, (α i : ℚ) / (α i + 1)) - 1) + 1 / 2 = (b : ℚ) / 2 := by
    rw [hbq, hV, hE]; ring
  rw [hformula, hue]; symm; rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : (2 : ℚ) * ((b / 2 : ℕ) : ℚ) ≤ (b : ℚ) := by exact_mod_cast Nat.mul_div_le b 2
  have h2 : (b : ℚ) < (2 : ℚ) * (((b / 2 : ℕ) : ℚ) + 1) := by
    exact_mod_cast (by omega : b < 2 * (b / 2 + 1))
  constructor <;> linarith

private lemma card_vertex_ones (k : ℕ) :
    Fintype.card (∀ i : Fin k, Fin ((fun _ : Fin k ↦ 1) i + 1)) = 2 ^ k := by
  rw [Combinatorics.Grid.card_gridGraph_vertex]; simp

private lemma card_edgeFinset_ones (k : ℕ) :
    (Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).edgeFinset.card = k * 2 ^ (k - 1) := by
  rw [Combinatorics.Grid.card_edgeFinset_gridGraph]
  cases k with
  | zero => simp
  | succ m =>
    have hterm : ∀ i : Fin (m + 1),
        (1 : ℕ) * (∏ _j ∈ Finset.univ.erase i, ((1 : ℕ) + 1)) = 2 ^ m := fun i ↦ by
      rw [one_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp

private lemma maxGraphGenus_ones {k : ℕ} (hk : 2 ≤ k) :
    (Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).maxGraphGenus = (k - 2) * 2 ^ (k - 2) := by
  have hue := (SimpleGraph.isUpperEmbeddable_iff
      (Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1))).mp
    (thm_UEmaintheorem (by omega) _ ((isPositiveGridParam_iff _).mpr fun _ ↦ le_rfl))
  rw [hue, card_edgeFinset_ones, card_vertex_ones]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  have hmul : (m + 2) * 2 ^ (m + 1) = 2 * (m * 2 ^ m) + 2 ^ (m + 2) := by
    rw [pow_succ, pow_succ]; ring
  have he : (m + 2) * 2 ^ (m + 1) + 1 - 2 ^ (m + 2) = 2 * (m * 2 ^ m) + 1 := by omega
  rw [he]; omega

private lemma graphGenus_ones {k : ℕ} (hk : 2 ≤ k) :
    ((Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).graphGenus : ℚ) =
      1 + ((k : ℚ) - 4) * (2 : ℚ) ^ ((k : ℤ) - 3) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hle := graphGenus_le_of_axisEmb (β := fun _ : Fin 2 ↦ 1) (α := ![1, 1])
      (Equiv.refl (Fin 2)).toEmbedding fun i ↦ by fin_cases i <;> exact le_rfl
    rw [Combinatorics.Grid.graphGenus_gridGraph_two_eq_zero] at hle
    have h0 : (Combinatorics.Grid.gridGraph (fun _ : Fin 2 ↦ 1)).graphGenus = 0 :=
      Nat.eq_zero_of_le_zero hle
    rw [h0]; norm_num
  · have h3 : 3 ≤ k := hk3
    have hformula := Combinatorics.Grid.graphGenus_gridGraph_of_three_odd
      (fun _ : Fin k ↦ 1) h3 (fun _ ↦ le_rfl)
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], rfl, rfl, rfl⟩
    rw [hformula, card_edgeFinset_ones, card_vertex_ones]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
    have hpow : ((m + 3 : ℕ) : ℤ) - 3 = (m : ℤ) := by omega
    have hsub : m + 3 - 1 = m + 2 := by omega
    rw [hpow, zpow_natCast, hsub]; push_cast; ring

/-- Exact orientable genus range of the unit $k$-cube grid `gridGraph (fun _ : Fin k ↦ 1)` for
`2 ≤ k` (`cor:hypercuberange`). -/
theorem cor_hypercuberange {k : ℕ} (hk : 2 ≤ k) :
    ((Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).graphGenus : ℚ) =
        1 + ((k : ℚ) - 4) * (2 : ℚ) ^ ((k : ℤ) - 3) ∧
      (Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).maxGraphGenus = (k - 2) * 2 ^ (k - 2) ∧
      ∀ g : ℕ,
        (1 + ((k : ℚ) - 4) * (2 : ℚ) ^ ((k : ℤ) - 3) ≤ (g : ℚ) ∧ g ≤ (k - 2) * 2 ^ (k - 2)) ↔
          ∃ Φ : (Combinatorics.Grid.gridGraph (fun _ : Fin k ↦ 1)).SurfaceEmbedding,
            Φ.IsOrientable ∧ Φ.genus = g := by
  refine ⟨graphGenus_ones hk, maxGraphGenus_ones hk, fun g ↦ ?_⟩
  rw [exists_surfaceEmbedding_iff_genus_range (by omega) _
      ((isPositiveGridParam_iff _).mpr fun _ ↦ le_rfl) g,
    ← graphGenus_ones hk, ← maxGraphGenus_ones hk, Nat.cast_le]

/-- Exact orientable genus range of the $k$-dimensional hypercube `SimpleGraph.hypercubeGraph k`
for `2 ≤ k` (`cor:hypercuberange`). -/
theorem cor_hypercuberange_hypercube {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.hypercubeGraph k).graphGenus : ℚ) =
        1 + ((k : ℚ) - 4) * (2 : ℚ) ^ ((k : ℤ) - 3) ∧
      (SimpleGraph.hypercubeGraph k).maxGraphGenus = (k - 2) * 2 ^ (k - 2) ∧
      ∀ g : ℕ,
        (1 + ((k : ℚ) - 4) * (2 : ℚ) ^ ((k : ℤ) - 3) ≤ (g : ℚ) ∧ g ≤ (k - 2) * 2 ^ (k - 2)) ↔
          ∃ Φ : (SimpleGraph.hypercubeGraph k).SurfaceEmbedding,
            Φ.IsOrientable ∧ Φ.genus = g := by
  let e := Combinatorics.Grid.gridGraphOnesIsoHypercube k
  have ⟨hg, hM, hrange⟩ := cor_hypercuberange hk
  refine ⟨e.graphGenus_eq.symm ▸ hg, (SimpleGraph.Iso.maxGraphGenus_eq e).symm.trans hM,
    fun g ↦ (hrange g).trans ?_⟩
  constructor
  · rintro ⟨Φ, ho, hΦ⟩
    exact ⟨SimpleGraph.Iso.mapSurfaceEmbedding e Φ,
      (SimpleGraph.Iso.mapSurfaceEmbedding_isOrientable_iff e Φ).mpr ho,
      (SimpleGraph.Iso.mapSurfaceEmbedding_genus e Φ).trans hΦ⟩
  · rintro ⟨Ψ, ho, hΨ⟩
    exact ⟨SimpleGraph.Iso.mapSurfaceEmbedding e.symm Ψ,
      (SimpleGraph.Iso.mapSurfaceEmbedding_isOrientable_iff e.symm Ψ).mpr ho,
      (SimpleGraph.Iso.mapSurfaceEmbedding_genus e.symm Ψ).trans hΨ⟩

end MaximumGenusAndRange

section PlanarAndToroidal

private lemma card_gridGraph_two (a b : ℕ) :
    Fintype.card (∀ i : Fin 2, Fin (![a, b] i + 1)) = (a + 1) * (b + 1) ∧
      (Combinatorics.Grid.gridGraph ![a, b]).edgeFinset.card = a * (b + 1) + b * (a + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Combinatorics.Grid.card_gridGraph_vertex, Fin.prod_univ_two]; rfl
  · rw [Combinatorics.Grid.card_edgeFinset_gridGraph, Fin.sum_univ_two,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide]
    simp

private lemma maxGraphGenus_gridGraph_two (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Combinatorics.Grid.gridGraph ![a, b]).maxGraphGenus = (a * b) / 2 := by
  have hue := (SimpleGraph.isUpperEmbeddable_iff (Combinatorics.Grid.gridGraph ![a, b])).mp
    (thm_UEmaintheorem (by decide : 1 ≤ 2) ![a, b]
      ((isPositiveGridParam_vec2 a b).mpr ⟨ha, hb⟩))
  obtain ⟨hV, hE⟩ := card_gridGraph_two a b
  rw [hue, hV, hE]
  have hmul : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  have he : a * (b + 1) + b * (a + 1) + 1 = 2 * (a * b) + a + b + 1 := by ring
  omega

private lemma card_gridGraph_three (a b c : ℕ) :
    Fintype.card (∀ i : Fin 3, Fin (![a, b, c] i + 1)) = (a + 1) * (b + 1) * (c + 1) ∧
      (Combinatorics.Grid.gridGraph ![a, b, c]).edgeFinset.card =
        a * ((b + 1) * (c + 1)) + b * ((a + 1) * (c + 1)) + c * ((a + 1) * (b + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [Combinatorics.Grid.card_gridGraph_vertex, Fin.prod_univ_three]; simp
  · rw [Combinatorics.Grid.card_edgeFinset_gridGraph, Fin.sum_univ_three]
    simp only [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp

private lemma graphGenus_gridGraph_prism_zero_max {k : ℕ} (hk : k = 3) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α)
    (hcard : (Finset.univ.filter fun i : Fin k ↦ 1 < α i).card ≤ 1) :
    (Combinatorics.Grid.gridGraph α).graphGenus = 0 ∧
      1 ≤ (Combinatorics.Grid.gridGraph α).maxGraphGenus := by
  subst hk
  have hex : ∃ i₀ : Fin 3, ∀ j : Fin 3, j ≠ i₀ → α j = 1 := by
    by_cases hne : (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      refine ⟨i₀, fun j hj ↦ le_antisymm ?_ (hα.one_le j)⟩
      by_contra! hgt
      have hsub : {i₀, j} ⊆ Finset.univ.filter fun i : Fin 3 ↦ 1 < α i := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hi₀
        · rw [Finset.mem_singleton.mp hx1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hj.symm] at this; omega
    · refine ⟨0, fun j _ ↦ le_antisymm ?_ (hα.one_le j)⟩
      by_contra! hgt
      exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
  obtain ⟨i₀, hi₀⟩ := hex
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 i₀
  have h10 : e 1 ≠ i₀ := fun h ↦
    absurd (e.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm)) (by decide)
  have h20 : e 2 ≠ i₀ := fun h ↦
    absurd (e.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm)) (by decide)
  have hcomp : α ∘ e = ![(α ∘ e) 0, 1, 1] := by
    funext j; fin_cases j <;> [rfl; exact hi₀ (e 1) h10; exact hi₀ (e 2) h20]
  let iso := Combinatorics.Grid.gridGraphCongr e α
  have hgen0 : (Combinatorics.Grid.gridGraph α).graphGenus = 0 := by
    rw [← iso.graphGenus_eq, hcomp, Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero]
  have hue := (SimpleGraph.isUpperEmbeddable_iff
      (Combinatorics.Grid.gridGraph ![(α ∘ e) 0, 1, 1])).mp
    (thm_UEmaintheorem (by decide : 1 ≤ 3) _
      ((isPositiveGridParam_vec3 _ 1 1).mpr ⟨hα.one_le (e 0), le_rfl, le_rfl⟩))
  obtain ⟨hV, hE⟩ := card_gridGraph_three ((α ∘ e) 0) 1 1
  have hmax_le : 1 ≤ (Combinatorics.Grid.gridGraph ![(α ∘ e) 0, 1, 1]).maxGraphGenus := by
    rw [hue, hV, hE]; have ha : 1 ≤ (α ∘ e) 0 := hα.one_le (e 0); omega
  rw [← SimpleGraph.Iso.maxGraphGenus_eq iso, hcomp]
  exact ⟨hgen0, hmax_le⟩

private lemma graphGenus_three_three_one_eq_one :
    (Combinatorics.Grid.gridGraph ![3, 3, 1]).graphGenus = 1 := by
  have hq := Combinatorics.Grid.graphGenus_gridGraph_three_odd ![3, 3, 1] (by decide)
  obtain ⟨hV, hE⟩ := card_gridGraph_three 3 3 1
  rw [hV, hE] at hq; norm_num at hq; exact_mod_cast hq

private lemma two_le_graphGenus_two_one_one_one :
    2 ≤ (Combinatorics.Grid.gridGraph ![2, 1, 1, 1]).graphGenus := by
  have hV : Fintype.card (∀ i : Fin 4, Fin (![2, 1, 1, 1] i + 1)) = 24 := by
    rw [Combinatorics.Grid.card_gridGraph_vertex, Fin.prod_univ_four]; decide
  have hE : (Combinatorics.Grid.gridGraph ![2, 1, 1, 1]).edgeFinset.card = 52 := by
    rw [Combinatorics.Grid.card_edgeFinset_gridGraph, Fin.sum_univ_four]
    simp only [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
      show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
    decide
  have hg : 4 ≤ (Combinatorics.Grid.gridGraph ![2, 1, 1, 1]).girth := by
    rw [Combinatorics.Grid.girth_gridGraph _ ⟨0, 1, by decide, by decide, by decide⟩]
  have heul := SimpleGraph.card_edgeFinset_add_four_le_of_four_le_girth
    (Combinatorics.Grid.gridGraph ![2, 1, 1, 1]) hg
  rw [hV, hE] at heul; omega

private lemma exists_perm_fin3_two_gt_one {α : Fin 3 → ℕ} (hα : IsPositiveGridParam α)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).card) :
    ∃ e : Fin 3 ↪ Fin 3, 2 ≤ α (e 0) ∧ 2 ≤ α (e 1) ∧ 1 ≤ α (e 2) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).card)
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi₀]; omega :
    0 < ((Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).erase i₀).card)
  have hi₀1 : i₁ ≠ i₀ := Finset.ne_of_mem_erase hi₁
  obtain ⟨i₂, hi₂0, hi₂1⟩ := exists_third_fin3 i₀ i₁ hi₀1
  refine ⟨⟨![i₀, i₁, i₂], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
    (Finset.mem_filter.mp hi₀).2,
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₁)).2, hα.one_le i₂⟩

/-- Combinatorial genus-zero characterization of grid graphs (`prop:PlanarGrid`). -/
theorem graphGenus_gridGraph_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ)
    (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).graphGenus = 0 ↔
      k ≤ 2 ∨ (k = 3 ∧ (Finset.univ.filter fun i : Fin k ↦ 1 < α i).card ≤ 1) := by
  constructor
  · intro hgen
    by_cases hk2 : k ≤ 2
    · exact Or.inl hk2
    · by_cases hk3 : k = 3
      · subst hk3
        refine Or.inr ⟨rfl, ?_⟩
        by_contra! hgt
        obtain ⟨e, h0, h1, h2⟩ := exists_perm_fin3_two_gt_one hα hgt
        have hle := graphGenus_le_of_axisEmb (β := ![2, 2, 1]) e fun j ↦ by
          fin_cases j <;> [exact h0; exact h1; exact h2]
        have hlb := mul_div_two_le_graphGenus_da_b_one 2 2
        omega
      · exfalso
        have hk4 : 4 ≤ k := by omega
        let e : Fin 4 ↪ Fin k := ⟨Fin.castLE hk4, Fin.castLE_injective hk4⟩
        have hle := graphGenus_le_of_axisEmb (β := fun _ : Fin 4 ↦ 1) e fun j ↦ hα.one_le (e j)
        have hq := graphGenus_ones (k := 4) (by decide)
        norm_num at hq
        have h4 : (Combinatorics.Grid.gridGraph (fun _ : Fin 4 ↦ 1)).graphGenus = 1 := by
          exact_mod_cast hq
        omega
  · rintro (hk2 | ⟨hk3, hcard⟩)
    · interval_cases k
      · have hαeq : α = ![α 0] := funext fun i ↦ by fin_cases i; rfl
        rw [hαeq, Combinatorics.Grid.graphGenus_gridGraph_one_eq_zero]
      · have hαeq : α = ![α 0, α 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hαeq, Combinatorics.Grid.graphGenus_gridGraph_two_eq_zero]
    · exact (graphGenus_gridGraph_prism_zero_max hk3 α hα hcard).1

/-- Classification of topologically planar grid graphs (`prop:PlanarGrid`). -/
theorem prop_PlanarGrid {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ) (hα : IsPositiveGridParam α) :
    (Combinatorics.Grid.gridGraph α).IsTopologicallyPlanar ↔
      k ≤ 2 ∨ (k = 3 ∧ (Finset.univ.filter fun i : Fin k ↦ 1 < α i).card ≤ 1) :=
  (SimpleGraph.isTopologicallyPlanar_iff_graphGenus_eq_zero _).trans
    (graphGenus_gridGraph_eq_zero_iff hk α hα)

private lemma exists_ordered_perm_fin3 {α : Fin 3 → ℕ} (hα : IsPositiveGridParam α)
    (hcard : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).card)
    (hnot : ¬ ∀ i : Fin 3, 2 ≤ α i) :
    ∃ σ : Equiv.Perm (Fin 3),
      (α ∘ σ) 2 = 1 ∧ 2 ≤ (α ∘ σ) 1 ∧ (α ∘ σ) 1 ≤ (α ∘ σ) 0 := by
  push Not at hnot
  obtain ⟨i₂, hi₂⟩ := hnot
  have hi₂_eq : α i₂ = 1 := by have := hα.one_le i₂; omega
  have hall : ∀ j : Fin 3, j ≠ i₂ → 2 ≤ α j := fun j hj ↦ by
    by_contra! hlt
    have hsub : (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i) ⊆ Finset.univ \ {i₂, j} := by
      intro x hx
      have hx_gt : 1 < α x := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      rintro (rfl | rfl) <;> omega
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hj.symm] at hcard_le
    omega
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, a ≠ i₂ := by
    fin_cases i₂ <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
  obtain ⟨b, hbi, hba⟩ := exists_third_fin3 i₂ a ha
  rcases le_total (α b) (α a) with hab | hba'
  · let f : Fin 3 → Fin 3 := ![a, b, i₂]
    have hinj : Function.Injective f := fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [f]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
      by simp [f, hi₂_eq], hall b hbi, hab⟩
  · let f : Fin 3 → Fin 3 := ![b, a, i₂]
    have hinj : Function.Injective f := fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [f]
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
      by simp [f, hi₂_eq], hall a ha, hba'⟩

/-- Classification of grid graphs that 2-cell embed orientably on the torus (`thm:gridtorus`). -/
theorem thm_gridtorus {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ) (hα : IsPositiveGridParam α) :
    (∃ Φ : (Combinatorics.Grid.gridGraph α).SurfaceEmbedding,
        Φ.IsOrientable ∧ Φ.genus = 1) ↔
      (k = 2 ∧ 3 ≤ ∑ i : Fin k, α i) ∨
      (k = 3 ∧ (Finset.univ.filter fun i : Fin k ↦ 1 < α i).card ≤ 1) ∨
      (k = 3 ∧ ∃ σ : Fin 3 ≃ Fin k,
        α ∘ σ ∈ ({![2, 2, 1], ![3, 2, 1], ![3, 3, 1]} : Set (Fin 3 → ℕ))) ∨
      (k = 4 ∧ α = fun _ ↦ 1) := by
  rw [exists_surfaceEmbedding_iff_genus_range hk α hα 1]
  constructor
  · rintro ⟨hmin, hmax⟩
    rcases lt_trichotomy k 3 with hk2 | rfl | hk4
    · interval_cases k
      · have hbetti := SimpleGraph.two_mul_maxGraphGenus_le_betti
          (Combinatorics.Grid.connected_gridGraph α)
        have hV : Fintype.card (∀ i : Fin 1, Fin (α i + 1)) = α 0 + 1 := by
          rw [Combinatorics.Grid.card_gridGraph_vertex]; simp
        have hE : (Combinatorics.Grid.gridGraph α).edgeFinset.card = α 0 := by
          rw [Combinatorics.Grid.card_edgeFinset_gridGraph]; simp
        rw [hV, hE] at hbetti; omega
      · refine Or.inl ⟨rfl, ?_⟩
        have hαeq : α = ![α 0, α 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hαeq] at hmax
        rw [maxGraphGenus_gridGraph_two (α 0) (α 1) (hα.one_le 0) (hα.one_le 1)] at hmax
        have h0 := hα.one_le 0; have h1 := hα.one_le 1
        rw [Fin.sum_univ_two]
        by_contra! hsum
        have hmul : α 0 * α 1 = 1 := by rw [show α 0 = 1 by omega, show α 1 = 1 by omega]
        omega
    · by_cases hcard : (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).card ≤ 1
      · exact Or.inr (Or.inl ⟨rfl, hcard⟩)
      · push Not at hcard
        have hnot2 : ¬ ∀ i : Fin 3, 2 ≤ α i := fun h2 ↦ by
          have hle := graphGenus_le_of_axisEmb (β := ![2, 2, 2]) (α := α)
            (Equiv.refl (Fin 3)).toEmbedding fun j ↦ by fin_cases j <;> exact h2 _
          have hlb := le_graphGenus_gridGraph_da_two_two 2 (by decide)
          omega
        obtain ⟨σ, h2_eq, h1_ge, h10⟩ := exists_ordered_perm_fin3 hα hcard hnot2
        have h0_le : (α ∘ σ) 0 ≤ 3 := by
          by_contra! h4
          have hle := graphGenus_le_of_axisEmb (β := ![4, 2, 1]) σ.toEmbedding fun j ↦ by
            fin_cases j <;> [exact h4; exact h1_ge; exact h2_eq.ge]
          have hlb := mul_div_two_le_graphGenus_da_b_one 4 2
          omega
        refine Or.inr (Or.inr (Or.inl ⟨rfl, σ, ?_⟩))
        have hv0 : (α ∘ σ) 0 = 2 ∨ (α ∘ σ) 0 = 3 := by omega
        have hv1 : (α ∘ σ) 1 = 2 ∨ (α ∘ σ) 1 = 3 := by omega
        rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
        · left; funext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2_eq
        · omega
        · right; left; funext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2_eq
        · right; right; funext j; fin_cases j <;> first | exact h0 | exact h1 | exact h2_eq
    · have hk4' : 4 ≤ k := hk4
      rcases eq_or_lt_of_le hk4' with rfl | hk5
      · by_cases hones : α = fun _ ↦ 1
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hones⟩))
        · exfalso
          have hex : ∃ i₀ : Fin 4, 2 ≤ α i₀ := by
            by_contra! hlt
            exact hones (funext fun i ↦ le_antisymm (by have := hlt i; omega) (hα.one_le i))
          obtain ⟨i₀, hi₀⟩ := hex
          let σ := Equiv.swap (0 : Fin 4) i₀
          have hle := graphGenus_le_of_axisEmb (β := ![2, 1, 1, 1]) σ.toEmbedding fun j ↦ by
            fin_cases j <;> [simpa [σ] using hi₀; exact hα.one_le (σ 1);
              exact hα.one_le (σ 2); exact hα.one_le (σ 3)]
          have hlb := two_le_graphGenus_two_one_one_one
          omega
      · exfalso
        have hk5' : 5 ≤ k := hk5
        let e : Fin 5 ↪ Fin k := ⟨Fin.castLE hk5', Fin.castLE_injective hk5'⟩
        have hle := graphGenus_le_of_axisEmb (β := fun _ : Fin 5 ↦ 1) e fun j ↦ hα.one_le (e j)
        have hq := graphGenus_ones (k := 5) (by decide)
        norm_num at hq
        have h5 : (Combinatorics.Grid.gridGraph (fun _ : Fin 5 ↦ 1)).graphGenus = 5 := by
          exact_mod_cast hq
        omega
  · rintro (⟨rfl, hsum⟩ | ⟨hk3, hcard⟩ | ⟨rfl, σ, hmem⟩ | ⟨rfl, rfl⟩)
    · have hαeq : α = ![α 0, α 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hαeq, Combinatorics.Grid.graphGenus_gridGraph_two_eq_zero,
        maxGraphGenus_gridGraph_two (α 0) (α 1) (hα.one_le 0) (hα.one_le 1)]
      rw [Fin.sum_univ_two] at hsum
      have h0 := hα.one_le 0; have h1 := hα.one_le 1
      have h2 : 2 ≤ α 0 * α 1 := by by_cases h01 : α 0 = 1 <;> nlinarith
      omega
    · have h := graphGenus_gridGraph_prism_zero_max hk3 α hα hcard
      omega
    · let β := α ∘ σ
      let iso := Combinatorics.Grid.gridGraphCongr σ α
      have hle_top : (Combinatorics.Grid.gridGraph β).graphGenus ≤
          (Combinatorics.Grid.gridGraph ![3, 3, 1]).graphGenus := by
        refine graphGenus_le_of_axisEmb (Equiv.refl (Fin 3)).toEmbedding fun j ↦ ?_
        dsimp only [β]; rcases hmem with h | h | h <;> rw [h] <;> fin_cases j <;> decide
      have hle_bot : (Combinatorics.Grid.gridGraph ![2, 2, 1]).graphGenus ≤
          (Combinatorics.Grid.gridGraph β).graphGenus := by
        refine graphGenus_le_of_axisEmb (Equiv.refl (Fin 3)).toEmbedding fun j ↦ ?_
        dsimp only [β]; rcases hmem with h | h | h <;> rw [h] <;> fin_cases j <;> decide
      have h1 : 1 ≤ (Combinatorics.Grid.gridGraph ![2, 2, 1]).graphGenus := by
        simpa using mul_div_two_le_graphGenus_da_b_one 2 2
      have h331 := graphGenus_three_three_one_eq_one
      have hgen_eq : (Combinatorics.Grid.gridGraph α).graphGenus = 1 := by
        rw [← iso.graphGenus_eq]; change (Combinatorics.Grid.gridGraph β).graphGenus = 1; omega
      have hle_max := SimpleGraph.graphGenus_le_maxGraphGenus (Combinatorics.Grid.gridGraph α)
      omega
    · have hq := graphGenus_ones (k := 4) (by decide)
      have hM := maxGraphGenus_ones (k := 4) (by decide)
      norm_num at hq hM
      have h4 : (Combinatorics.Grid.gridGraph (fun _ : Fin 4 ↦ 1)).graphGenus = 1 := by
        exact_mod_cast hq
      omega

end PlanarAndToroidal

section MinimalGenusFiniteness

private lemma card_gridGraph_single_nonunit {k : ℕ} (hk : 4 ≤ k) (a : ℕ) :
    let β : Fin k → ℕ := fun j ↦ if j.val = 0 then a else 1
    Fintype.card (∀ j : Fin k, Fin (β j + 1)) = (a + 1) * 2 ^ (k - 1) ∧
      (Combinatorics.Grid.gridGraph β).edgeFinset.card =
        a * 2 ^ (k - 1) + (k - 1) * ((a + 1) * 2 ^ (k - 2)) := by
  intro β
  let j₀ : Fin k := ⟨0, by omega⟩
  have hβ0 : β j₀ = a := rfl
  have hβ_ne : ∀ j : Fin k, j ≠ j₀ → β j = 1 := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
  have hz : ∀ j ∈ Finset.univ.erase j₀, β j + 1 = 2 := fun j hj ↦ by
    rw [hβ_ne j (Finset.ne_of_mem_erase hj)]
  have hprod0 : ∏ j ∈ Finset.univ.erase j₀, (β j + 1) = 2 ^ (k - 1) := by
    rw [Finset.prod_congr rfl hz, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [Combinatorics.Grid.card_gridGraph_vertex,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ β j + 1) (Finset.mem_univ j₀), hprod0, hβ0]
  · rw [Combinatorics.Grid.card_edgeFinset_gridGraph,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hprod0, hβ0]
    have hrest : ∀ j ∈ Finset.univ.erase j₀,
        β j * ∏ l ∈ Finset.univ.erase j, (β l + 1) = (a + 1) * 2 ^ (k - 2) := fun j hj ↦ by
      have hj0 : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hj₀_mem : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj0.symm, Finset.mem_univ _⟩
      have hl : ∀ l ∈ (Finset.univ.erase j).erase j₀, β l + 1 = 2 := fun l hl ↦ by
        rw [hβ_ne l (Finset.ne_of_mem_erase hl)]
      have hcard : ((Finset.univ.erase j).erase j₀).card = k - 2 := by
        rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; omega
      rw [hβ_ne j hj0, one_mul,
        ← Finset.mul_prod_erase (Finset.univ.erase j) (fun l ↦ β l + 1) hj₀_mem,
        Finset.prod_congr rfl hl, Finset.prod_const, hcard, hβ0]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]

/-- Explicit dimension and side-length upper bounds for positive-parameter grid graphs of minimal
genus `g ≥ 1`. -/
theorem minimalGenusGridParams_bound {g : ℕ} (hg : 1 ≤ g) {k : ℕ} {α : Fin k → ℕ}
    (hk : 1 ≤ k) (hα : IsPositiveGridParam α)
    (hgen : (Combinatorics.Grid.gridGraph α).graphGenus = g) :
    k ≤ g + 3 ∧ ∀ i : Fin k, α i ≤ 2 * g + 1 := by
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    have h0 := (graphGenus_gridGraph_eq_zero_iff hk α hα).mpr (Or.inl (by omega))
    omega
  have hk_ub : k ≤ g + 3 := by
    by_cases hk4 : k < 4
    · omega
    · push Not at hk4
      have hle := graphGenus_le_of_axisEmb (β := fun _ : Fin k ↦ 1)
        (Equiv.refl (Fin k)).toEmbedding fun j ↦ hα.one_le j
      have hq := graphGenus_ones (k := k) (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk4
      have hpow : ((m + 4 : ℕ) : ℤ) - 3 = ((m + 1 : ℕ) : ℤ) := by omega
      rw [hpow, zpow_natCast] at hq
      have hnat : 1 + m * 2 ^ (m + 1) ≤
          (Combinatorics.Grid.gridGraph (fun _ : Fin (m + 4) ↦ 1)).graphGenus := by
        have hq' : ((Combinatorics.Grid.gridGraph (fun _ : Fin (m + 4) ↦ 1)).graphGenus : ℚ) =
            ((1 + m * 2 ^ (m + 1) : ℕ) : ℚ) := by rw [hq]; push_cast; ring
        exact_mod_cast hq'.ge
      have hm_le := Nat.le_mul_of_pos_right m (Nat.one_le_pow (m + 1) 2 (by decide))
      omega
  refine ⟨hk_ub, fun i₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hk3 with rfl | hk4
  · by_cases h1 : α i₀ = 1
    · omega
    · have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).card := by
        by_contra! hle
        have h0 := (graphGenus_gridGraph_eq_zero_iff (by decide) α hα).mpr (Or.inr ⟨rfl, by omega⟩)
        omega
      have hmem : i₀ ∈ Finset.univ.filter fun i : Fin 3 ↦ 1 < α i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hα.one_le i₀; omega⟩
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hmem]; omega :
        0 < ((Finset.univ.filter fun i : Fin 3 ↦ 1 < α i).erase i₀).card)
      have h10 : i₁ ≠ i₀ := Finset.ne_of_mem_erase hi₁
      have hi₁_ge : 2 ≤ α i₁ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₁)).2
      obtain ⟨i₂, hi₂0, hi₂1⟩ := exists_third_fin3 i₀ i₁ h10
      let e : Fin 3 ↪ Fin 3 :=
        ⟨![i₀, i₁, i₂], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
      have hle := graphGenus_le_of_axisEmb (β := ![α i₀, 2, 1]) e fun j ↦ by
        fin_cases j <;> [exact le_rfl; exact hi₁_ge; exact hα.one_le i₂]
      have hlb := mul_div_two_le_graphGenus_da_b_one (α i₀) 2
      simp only [Nat.div_self (by decide : 0 < 2), mul_one] at hlb
      omega
  · have hk4' : 4 ≤ k := hk4
    let j₀ : Fin k := ⟨0, by omega⟩
    let j₁ : Fin k := ⟨1, by omega⟩
    let β : Fin k → ℕ := fun j ↦ if j.val = 0 then α i₀ else 1
    let e : Fin k ≃ Fin k := Equiv.swap j₀ i₀
    have hle := graphGenus_le_of_axisEmb (β := β) (α := α) e.toEmbedding fun j ↦ by
      by_cases hj : j = j₀
      · rw [hj]; simp [β, j₀, e]
      · have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp only [β, hjv, ↓reduceIte]; exact hα.one_le (e j)
    have hgirth : 4 ≤ (Combinatorics.Grid.gridGraph β).girth := by
      rw [Combinatorics.Grid.girth_gridGraph β ⟨j₀, j₁, by simp [j₀, j₁, Fin.ext_iff],
        by simp [β, j₀, hα.one_le i₀], by simp [β, j₁]⟩]
    have heul := SimpleGraph.card_edgeFinset_add_four_le_of_four_le_girth
      (Combinatorics.Grid.gridGraph β) hgirth
    obtain ⟨hV, hE⟩ := card_gridGraph_single_nonunit hk4' (α i₀)
    dsimp only at hV hE; dsimp only [β] at heul hle
    rw [hV, hE] at heul
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk4'
    have hs1 : m + 4 - 1 = m + 3 := by omega
    have hs2 : m + 4 - 2 = m + 2 := by omega
    rw [hs1, hs2] at heul
    set P : ℕ := 2 ^ m
    have hP : 1 ≤ P := Nat.one_le_pow m 2 (by decide)
    have hpow2 : 2 ^ (m + 2) = 4 * P := by dsimp [P]; ring
    have hpow3 : 2 ^ (m + 3) = 8 * P := by dsimp [P]; ring
    rw [hpow2, hpow3] at heul
    have hle_g :
        (Combinatorics.Grid.gridGraph (fun j : Fin (m + 4) ↦
          if j.val = 0 then α i₀ else 1)).graphGenus ≤ g :=
      hle.trans_eq hgen
    have hred : ((m + 5) * α i₀ + (m + 3)) * P + 1 ≤ (4 * α i₀ + 4) * P + g := by
      have h1 : 4 * (((m + 5) * α i₀ + (m + 3)) * P + 1) =
          α i₀ * (8 * P) + (m + 3) * ((α i₀ + 1) * (4 * P)) + 4 := by ring
      have h2 : 2 * ((α i₀ + 1) * (8 * P)) = 4 * ((4 * α i₀ + 4) * P) := by ring
      have h4 : 4 * (((m + 5) * α i₀ + (m + 3)) * P + 1) ≤ 4 * ((4 * α i₀ + 4) * P + g) := by
        linarith
      omega
    have ha_le : α i₀ ≤ g := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · have hP1 : P = 1 := by simp [P]
        rw [hP1] at hred; omega
      · have hm1 : 1 ≤ m := hm_pos
        have hdom : (4 * α i₀ + 4 + α i₀) * P + 1 ≤ ((m + 5) * α i₀ + (m + 3)) * P + 1 := by
          have hcoeff : 5 * α i₀ + 4 ≤ (m + 5) * α i₀ + (m + 3) := by nlinarith
          nlinarith
        have haP : α i₀ * P < g := by nlinarith
        have ha_le_prod := Nat.le_mul_of_pos_right (α i₀) hP
        omega
    omega

private def zeroGenusWitness (n : ℕ) :
    Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α} :=
  ⟨1, ⟨![n + 1], le_rfl, (isPositiveGridParam_iff _).mpr fun i ↦ by fin_cases i; simp⟩⟩

private lemma zeroGenusWitness_graphGenus (n : ℕ) :
    (Combinatorics.Grid.gridGraph (zeroGenusWitness n).2.1).graphGenus = 0 :=
  Combinatorics.Grid.graphGenus_gridGraph_one_eq_zero (n + 1)

private lemma card_zeroGenusWitness (n : ℕ) :
    Fintype.card (∀ i : Fin (zeroGenusWitness n).1, Fin ((zeroGenusWitness n).2.1 i + 1)) =
      n + 2 := by
  rw [Combinatorics.Grid.card_gridGraph_vertex]
  change ∏ i : Fin 1, (![n + 1] i + 1) = n + 2
  rw [Fin.prod_univ_one]
  rfl

/-- Finiteness of minimal-genus grid parameter tuples `minimalGenusGridParams g` iff `g ≠ 0`. -/
theorem thm_minimalGenusGrids_finite_iff (g : ℕ) :
    (minimalGenusGridParams g).Finite ↔ g ≠ 0 := by
  constructor
  · intro hfin hg0
    subst hg0
    have _ : Finite (minimalGenusGridParams 0) := hfin.to_subtype
    let f : ℕ → minimalGenusGridParams 0 := fun n ↦
      ⟨zeroGenusWitness n, (mem_minimalGenusGridParams_iff 0 _).mpr (zeroGenusWitness_graphGenus n)⟩
    have f_inj : Function.Injective f := fun m n h ↦ by
      have hv := congrArg (fun x : minimalGenusGridParams 0 ↦ x.1.2.1 ⟨0, x.1.2.2.1⟩) h
      dsimp [f, zeroGenusWitness] at hv
      omega
    have _ : Finite ℕ := Finite.of_injective f f_inj
    exact not_finite ℕ
  · intro hg0
    have hg : 1 ≤ g := Nat.pos_of_ne_zero hg0
    let Bound := Fin (g + 4) × (Fin (g + 4) → Fin (2 * g + 2))
    let enc : minimalGenusGridParams g → Bound := fun ⟨p, hp⟩ ↦
      have hmem := (mem_minimalGenusGridParams_iff g p).mp hp
      have hb := minimalGenusGridParams_bound hg p.2.2.1 p.2.2.2 hmem
      (⟨p.1, by omega⟩, fun j ↦
        if hj : j.val < p.1 then ⟨p.2.1 ⟨j.val, hj⟩, by have := hb.2 ⟨j.val, hj⟩; omega⟩ else 0)
    have henc : Function.Injective enc := by
      rintro ⟨⟨k₁, α₁, hk₁, hα₁⟩, hp₁⟩ ⟨⟨k₂, α₂, hk₂, hα₂⟩, hp₂⟩ heq
      have hk : k₁ = k₂ := congrArg (fun b : Bound ↦ b.1.val) heq
      subst hk
      have hα : α₁ = α₂ := funext fun i ↦ by
        have hlt : i.val < g + 4 := by
          have hb₁ := minimalGenusGridParams_bound hg hk₁ hα₁
            ((mem_minimalGenusGridParams_iff g ⟨k₁, α₁, hk₁, hα₁⟩).mp hp₁)
          omega
        have h2 := congrArg (fun b : Bound ↦ (b.2 ⟨i.val, hlt⟩).val) heq
        dsimp only [enc] at h2
        simpa [i.isLt] using h2
      subst hα; rfl
    have _ : Finite (minimalGenusGridParams g) := Finite.of_injective enc henc
    exact Set.toFinite _

/-- Graph-isomorphism setoid on positive-parameter grid graph parameter tuples. -/
def gridParamIsoSetoid :
    Setoid (Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) where
  r p q := Nonempty (Combinatorics.Grid.gridGraph p.2.1 ≃g Combinatorics.Grid.gridGraph q.2.1)
  iseqv :=
    { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Definitional unfolding of `gridParamIsoSetoid`. -/
theorem gridParamIsoSetoid_def :
    gridParamIsoSetoid =
      { r := fun p q ↦
          Nonempty (Combinatorics.Grid.gridGraph p.2.1 ≃g Combinatorics.Grid.gridGraph q.2.1)
        iseqv :=
          { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
            symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
            trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ } } := by
  rfl

/-- Equivalence characterization for `gridParamIsoSetoid`. -/
@[simp, grind =]
theorem gridParamIsoSetoid_rel
    (p q : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :
    gridParamIsoSetoid.r p q ↔
      Nonempty (Combinatorics.Grid.gridGraph p.2.1 ≃g Combinatorics.Grid.gridGraph q.2.1) :=
  Iff.rfl

/-- Isomorphism classes of positive-parameter grid graphs with minimal genus `g`. -/
def minimalGenusGridIsoClasses (g : ℕ) : Set (Quotient gridParamIsoSetoid) :=
  Quotient.mk gridParamIsoSetoid '' minimalGenusGridParams g

/-- Definitional unfolding of `minimalGenusGridIsoClasses`. -/
theorem minimalGenusGridIsoClasses_def (g : ℕ) :
    minimalGenusGridIsoClasses g =
      Quotient.mk gridParamIsoSetoid '' minimalGenusGridParams g := by
  rfl

/-- Membership characterization in `minimalGenusGridIsoClasses g`. -/
@[simp, grind =]
theorem mem_minimalGenusGridIsoClasses_mk_iff (g : ℕ)
    (p : Σ k : ℕ, {α : Fin k → ℕ // 1 ≤ k ∧ IsPositiveGridParam α}) :
    Quotient.mk gridParamIsoSetoid p ∈ minimalGenusGridIsoClasses g ↔
      (Combinatorics.Grid.gridGraph p.2.1).graphGenus = g := by
  rw [minimalGenusGridIsoClasses_def]
  constructor
  · rintro ⟨q, hq, heq⟩
    obtain ⟨e⟩ := Quotient.exact heq
    rw [← e.graphGenus_eq]
    exact (mem_minimalGenusGridParams_iff g q).mp hq
  · intro hp
    exact ⟨p, (mem_minimalGenusGridParams_iff g p).mpr hp, rfl⟩

/-- Finiteness of isomorphism classes of minimal-genus grid graphs iff `g ≠ 0`. -/
theorem thm_minimalGenusGrids_isoClasses_finite_iff (g : ℕ) :
    (minimalGenusGridIsoClasses g).Finite ↔ g ≠ 0 := by
  constructor
  · intro hfin hg0
    subst hg0
    have _ : Finite (minimalGenusGridIsoClasses 0) := hfin.to_subtype
    let f : ℕ → minimalGenusGridIsoClasses 0 := fun n ↦
      ⟨Quotient.mk gridParamIsoSetoid (zeroGenusWitness n),
        (mem_minimalGenusGridIsoClasses_mk_iff 0 _).mpr (zeroGenusWitness_graphGenus n)⟩
    have f_inj : Function.Injective f := fun m n h ↦ by
      obtain ⟨e⟩ := Quotient.exact (congrArg Subtype.val h)
      have hcard := Fintype.card_congr e.toEquiv
      rw [card_zeroGenusWitness, card_zeroGenusWitness] at hcard
      omega
    have _ : Finite ℕ := Finite.of_injective f f_inj
    exact not_finite ℕ
  · intro hg0
    rw [minimalGenusGridIsoClasses_def]
    exact ((thm_minimalGenusGrids_finite_iff g).mpr hg0).image _

end MinimalGenusFiniteness

end Papers.arxiv_2104_12270
