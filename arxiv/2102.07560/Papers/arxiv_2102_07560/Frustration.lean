module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.UnitGainLaplacian

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Frustration Number and Frustration Index Bounds for Gain Laplacians

Formalizes Section 3 (`\label{sec:frustration-bounds}`, `lines 189–217`) of M. Rajesh Kannan,
Navish Kumar, and Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues of gain Laplacian
matrices* (`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

Develops the vertex frustration number `ν(Φ)` (`frustrationNumber`) and edge frustration index
`ε(Φ)` (`frustrationIndex`) of a complex unit gain graph `Φ = (G, φ)`, together with the
combinatorial inequality `ν(Φ) ≤ ε(Φ)` and the spectral lower bounds `λ₁(Φ) ≤ ν(Φ)` and
`λ₁(Φ) ≤ ε(Φ)` by the smallest eigenvalue of the gain Laplacian matrix `L(Φ)`. It also records
the tight concrete witness `(K₃, -1)` attaining `ν = ε = 1` and `0 < λ₁ ≤ 1`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Vertex frustration number**:
  `frustrationNumber`, `frustrationNumber_def`,
  `exists_card_eq_frustrationNumber_isBalanced`, `frustrationNumber_le_of_isBalanced`,
  `frustrationNumber_eq_zero_iff`, `frustrationNumber_eq_zero_of_isBalanced`,
  `frustrationNumber_le_card_sub_two`.
- **Edge frustration index**:
  `frustrationIndex`, `frustrationIndex_def`,
  `exists_card_eq_frustrationIndex_isBalanced`, `frustrationIndex_le_of_isBalanced`,
  `frustrationIndex_eq_zero_iff`, `frustrationIndex_eq_zero_of_isBalanced`.
- **Algebraic frustration bounds**:
  `frustrationNumber_le_frustrationIndex`, `minLapEigenvalue_le_frustrationNumber`,
  `minLapEigenvalue_le_frustrationIndex`.
- **Concrete `K₃` witness**:
  `completeGraph_fin_three_negOne_frustrationNumber`,
  `completeGraph_fin_three_negOne_frustrationIndex`,
  `completeGraph_fin_three_negOne_minLapEigenvalue_le_one`,
  `completeGraph_fin_three_negOne_frustration_witness`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:frustration-bounds}`) of
`Extremal-eig-lap-03-05.tex` (`arXiv:2102.07560`):
- Definition of `ν(Φ)` and `ε(Φ)` and `ν(Φ) ≤ ε(Φ)`:
  `frustrationNumber`, `frustrationIndex`, `frustrationNumber_le_frustrationIndex`.
- Upper bound `|S| ≤ |Φ| - 2` when `|Φ| ≥ 2`:
  `frustrationNumber_le_card_sub_two`.
- Theorem 3.1 (`\label{frus-bound-main}`, `lines 203–216`):
  `minLapEigenvalue_le_frustrationNumber`, `minLapEigenvalue_le_frustrationIndex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Frustration Number -/

section FrustrationNumber

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex frustration number `ν(Φ)` of a complex unit gain graph `Φ = (G, φ)`, defined as
the minimum number of vertices in a finite vertex set whose deletion leaves a balanced induced unit
gain graph. -/
noncomputable def frustrationNumber (φ : G.UnitGain) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, S.card = k ∧ (φ.induce ((S : Set V)ᶜ)).IsBalanced }

/-- Definitional unfolding of `frustrationNumber`. -/
theorem frustrationNumber_def (φ : G.UnitGain) :
    frustrationNumber φ =
      sInf { k : ℕ | ∃ S : Finset V, S.card = k ∧ (φ.induce ((S : Set V)ᶜ)).IsBalanced } := by
  rfl

private lemma isBalanced_of_card_le_two {W : Type*} {H : SimpleGraph W}
    (ψ : H.UnitGain) (hcard : ENat.card W ≤ 2) : ψ.IsBalanced :=
  IsBalanced.of_acyclic (SimpleGraph.IsAcyclic.of_card_le_two hcard) ψ

/-- There exists a vertex subset `S` of cardinality `frustrationNumber φ` whose complement induces
a balanced unit gain graph. -/
theorem exists_card_eq_frustrationNumber_isBalanced [Finite V] (φ : G.UnitGain) :
    ∃ S : Finset V, S.card = frustrationNumber φ ∧ (φ.induce ((S : Set V)ᶜ)).IsBalanced := by
  have hne : { k : ℕ | ∃ S : Finset V, S.card = k ∧
      (φ.induce ((S : Set V)ᶜ)).IsBalanced }.Nonempty := by
    let U : Finset V := (Set.finite_univ (α := V)).toFinset
    refine ⟨U.card, U, rfl, ?_⟩
    refine IsBalanced.of_acyclic (fun ⟨v, hv⟩ _ _ ↦ ?_) _
    simp [U] at hv
  exact Nat.sInf_mem hne

/-- If deleting `S : Finset V` leaves a balanced induced unit gain graph, then
`frustrationNumber φ ≤ S.card`. -/
theorem frustrationNumber_le_of_isBalanced (φ : G.UnitGain) {S : Finset V}
    (hS : (φ.induce ((S : Set V)ᶜ)).IsBalanced) :
    frustrationNumber φ ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- A balanced complex unit gain graph has frustration number `0`. -/
theorem frustrationNumber_eq_zero_of_isBalanced (φ : G.UnitGain) (hbal : φ.IsBalanced) :
    frustrationNumber φ = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hS : (φ.induce (((∅ : Finset V) : Set V)ᶜ)).IsBalanced := hbal.induce _
  simpa using frustrationNumber_le_of_isBalanced φ hS

/-- A finite complex unit gain graph has frustration number `0` if and only if it is balanced. -/
theorem frustrationNumber_eq_zero_iff [Finite V] (φ : G.UnitGain) :
    frustrationNumber φ = 0 ↔ φ.IsBalanced := by
  refine ⟨fun h0 ↦ ?_, fun hbal ↦ frustrationNumber_eq_zero_of_isBalanced φ hbal⟩
  obtain ⟨S, hS_card, hS_bal⟩ := exists_card_eq_frustrationNumber_isBalanced φ
  rw [h0, Finset.card_eq_zero] at hS_card
  subst hS_card
  obtain ⟨ζ, hζ⟩ :=
    (φ.induce (((∅ : Finset V) : Set V)ᶜ)).isBalanced_iff_exists_potential.mp hS_bal
  rw [φ.isBalanced_iff_exists_potential]
  refine ⟨fun v ↦ ζ ⟨v, by simp⟩, fun u v huv ↦ ?_⟩
  have huv' : (G.induce (((∅ : Finset V) : Set V)ᶜ)).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := huv
  simpa [UnitGain.induce_apply] using hζ ⟨u, by simp⟩ ⟨v, by simp⟩ huv'

private lemma enatCard_finset_compl_set {W : Type*} [Fintype W] (S : Finset W) :
    ENat.card ((S : Set W)ᶜ : Set W) = ((Fintype.card W - S.card : ℕ) : ENat) := by
  classical
  have e : ↥((S : Set W)ᶜ) ≃ ↥(Sᶜ : Finset W) :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_coe, Finset.card_compl]

/-- For any finite complex unit gain graph on `n ≥ 2` vertices, deleting `n - 2` vertices leaves an
acyclic (hence balanced) two-vertex graph, so `ν(Φ) ≤ n - 2`. -/
theorem frustrationNumber_le_card_sub_two [Fintype V] (φ : G.UnitGain)
    (hcard : 2 ≤ Fintype.card V) :
    frustrationNumber φ ≤ Fintype.card V - 2 := by
  classical
  have hle : Fintype.card V - 2 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq hle
  have h_compl_card : ENat.card ((S : Set V)ᶜ : Set V) ≤ 2 := by
    rw [enatCard_finset_compl_set, hS_card]
    exact_mod_cast (by omega : Fintype.card V - (Fintype.card V - 2) ≤ 2)
  have hS_bal : (φ.induce ((S : Set V)ᶜ)).IsBalanced :=
    isBalanced_of_card_le_two _ h_compl_card
  exact (frustrationNumber_le_of_isBalanced φ hS_bal).trans_eq hS_card

end FrustrationNumber

/-! ### 2. Frustration Index and Comparison `ν(Φ) ≤ ε(Φ)` -/

section FrustrationIndex

variable {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The edge frustration index `ε(Φ)` of a complex unit gain graph `Φ = (G, φ)` with finite edge
set, defined as the minimum number of edges of `G` whose deletion yields a balanced unit gain graph.
-/
noncomputable def frustrationIndex (φ : G.UnitGain) : ℕ :=
  sInf { k : ℕ | ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = k ∧
    (φ.deleteEdges (F : Set (Sym2 V))).IsBalanced }

/-- Definitional unfolding of `frustrationIndex`. -/
theorem frustrationIndex_def (φ : G.UnitGain) :
    frustrationIndex φ =
      sInf { k : ℕ | ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = k ∧
        (φ.deleteEdges (F : Set (Sym2 V))).IsBalanced } := by
  rfl

/-- There exists an edge subset `F ⊆ G.edgeFinset` of cardinality `frustrationIndex φ` whose
deletion yields a balanced unit gain graph. -/
theorem exists_card_eq_frustrationIndex_isBalanced (φ : G.UnitGain) :
    ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = frustrationIndex φ ∧
      (φ.deleteEdges (F : Set (Sym2 V))).IsBalanced := by
  have hne : { k : ℕ | ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ F.card = k ∧
      (φ.deleteEdges (F : Set (Sym2 V))).IsBalanced }.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, Finset.Subset.rfl, rfl, ?_⟩
    refine IsBalanced.of_acyclic (fun _ c hc ↦ ?_) _
    have hbot : G.deleteEdges (G.edgeFinset : Set (Sym2 V)) = ⊥ :=
      SimpleGraph.deleteEdges_eq_bot.mpr (by rw [G.coe_edgeFinset])
    exact hc.ne_bot hbot
  exact Nat.sInf_mem hne

/-- If deleting `F ⊆ G.edgeFinset` yields a balanced unit gain graph, then
`frustrationIndex φ ≤ F.card`. -/
theorem frustrationIndex_le_of_isBalanced (φ : G.UnitGain) {F : Finset (Sym2 V)}
    (hF_sub : F ⊆ G.edgeFinset) (hF : (φ.deleteEdges (F : Set (Sym2 V))).IsBalanced) :
    frustrationIndex φ ≤ F.card :=
  Nat.sInf_le ⟨F, hF_sub, rfl, hF⟩

/-- A complex unit gain graph with finite edge set has frustration index `0` if and only if it is
balanced. -/
theorem frustrationIndex_eq_zero_iff (φ : G.UnitGain) :
    frustrationIndex φ = 0 ↔ φ.IsBalanced := by
  refine ⟨fun h0 ↦ ?_, fun hbal ↦ ?_⟩
  · obtain ⟨F, _, hF_card, hF_bal⟩ := exists_card_eq_frustrationIndex_isBalanced φ
    rw [h0, Finset.card_eq_zero] at hF_card
    subst hF_card
    let f : G →g G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) :=
      { toFun := id
        map_rel' := fun h ↦ SimpleGraph.deleteEdges_adj.mpr ⟨h, by simp⟩ }
    have hcomap_bal :
        ((φ.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).pullback f).IsBalanced :=
      hF_bal.pullback f
    have hcomap_eq :
        (φ.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).pullback f = φ := by
      ext u v h; rfl
    rwa [hcomap_eq] at hcomap_bal
  · refine Nat.eq_zero_of_le_zero ?_
    have hF : (φ.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsBalanced :=
      hbal.restrict (SimpleGraph.deleteEdges_le _)
    simpa using frustrationIndex_le_of_isBalanced φ (Finset.empty_subset _) hF

/-- A balanced complex unit gain graph with finite edge set has frustration index `0`. -/
theorem frustrationIndex_eq_zero_of_isBalanced (φ : G.UnitGain) (hbal : φ.IsBalanced) :
    frustrationIndex φ = 0 :=
  (frustrationIndex_eq_zero_iff φ).mpr hbal

/-- For every complex unit gain graph `Φ = (G, φ)` with finite edge set, the frustration number is
at most the frustration index: `ν(Φ) ≤ ε(Φ)`. -/
theorem frustrationNumber_le_frustrationIndex (φ : G.UnitGain) :
    frustrationNumber φ ≤ frustrationIndex φ := by
  classical
  obtain ⟨F, _, hF_card, hF_bal⟩ := exists_card_eq_frustrationIndex_isBalanced φ
  let S : Finset V := F.image (fun e ↦ e.out.1)
  have hS_le : S.card ≤ F.card := Finset.card_image_le
  let f : G.induce ((S : Set V)ᶜ) →g G.deleteEdges (F : Set (Sym2 V)) :=
    { toFun := Subtype.val
      map_rel' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨huv, fun hmem ↦ ?_⟩
        have hmem_F : s(u, v) ∈ F := hmem
        have hout_mem : s(u, v).out.1 ∈ S := Finset.mem_image_of_mem _ hmem_F
        rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, v)) with h | h
        · exact hu (h ▸ hout_mem)
        · exact hv (h ▸ hout_mem) }
  have hcomap_bal : ((φ.deleteEdges (F : Set (Sym2 V))).pullback f).IsBalanced :=
    hF_bal.pullback f
  have hcomap_eq : (φ.deleteEdges (F : Set (Sym2 V))).pullback f = φ.induce ((S : Set V)ᶜ) := by
    ext u v h; rfl
  rw [hcomap_eq] at hcomap_bal
  exact (frustrationNumber_le_of_isBalanced φ hcomap_bal).trans (hS_le.trans_eq hF_card)

end FrustrationIndex

/-! ### 3. Algebraic Frustration Bounds `λ₁(Φ) ≤ ν(Φ) ≤ ε(Φ)` -/

section AlgebraicFrustration

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The smallest eigenvalue of the gain Laplacian matrix bounds the frustration number from below:
`λ₁(Φ) ≤ ν(Φ)`. -/
theorem minLapEigenvalue_le_frustrationNumber (φ : G.UnitGain) :
    φ.minLapEigenvalue ≤ (frustrationNumber φ : ℝ) := by
  by_cases hcard : Fintype.card V ≤ 1
  · have hbal : φ.IsBalanced := isBalanced_of_card_le_two φ
      (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : Fintype.card V ≤ 2))
    rw [IsBalanced.minLapEigenvalue_eq_zero φ hbal]
    exact Nat.cast_nonneg _
  · have h2 : 2 ≤ Fintype.card V := by omega
    have hk_le : frustrationNumber φ ≤ Fintype.card V - 2 :=
      frustrationNumber_le_card_sub_two φ h2
    obtain ⟨S, hS_card, hS_bal⟩ := exists_card_eq_frustrationNumber_isBalanced φ
    have hSc_card : (Sᶜ : Finset V).card = Fintype.card V - S.card := Finset.card_compl S
    have hSc_pos_nat : 0 < (Sᶜ : Finset V).card := by omega
    have hSc_pos : (0 : ℝ) < ((Sᶜ : Finset V).card : ℝ) := Nat.cast_pos.mpr hSc_pos_nat
    obtain ⟨ζ, hζ⟩ := (φ.induce ((S : Set V)ᶜ)).isBalanced_iff_exists_potential.mp hS_bal
    let x : V → ℂ := fun v ↦ if hv : v ∉ S then (ζ ⟨v, hv⟩ : ℂ) else 0
    have hnorm_sq : (∑ v : V, ‖x v‖ ^ 2) = ((Sᶜ : Finset V).card : ℝ) := by
      have hterm : ∀ v : V, ‖x v‖ ^ 2 = if v ∈ Sᶜ then (1 : ℝ) else 0 := fun v ↦ by
        by_cases hv : v ∈ S
        · have hnv : ¬ v ∉ S := not_not.mpr hv
          have hnc : v ∉ Sᶜ := by simp [hv]
          simp [x, hnv, hnc]
        · have hc : v ∈ Sᶜ := by simp [hv]
          simp [x, hv, hc, Circle.norm_coe]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hterm_le : ∀ u v : V,
        (if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) ≤
          (if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) + (if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
      intro u v
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceDIte]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp [x, hu, hv]
        · simp only [x, ↓reduceDIte, hv, hu, and_self, not_false_eq_true,
            ↓reduceIte, not_true_eq_false, add_zero, zero_sub, norm_neg, norm_mul,
            Circle.norm_coe, mul_one, one_pow, le_refl]
        · simp only [x, hu, ↓reduceDIte, hv, not_true_eq_false, not_false_eq_true,
            and_self, ↓reduceIte, zero_add, mul_zero, sub_zero, Circle.norm_coe, one_pow, le_refl]
        · have h' : (G.induce ((S : Set V)ᶜ)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := h
          have hphi : φ.ofAdj h = ζ ⟨u, hu⟩ * (ζ ⟨v, hv⟩)⁻¹ := by
            simpa [UnitGain.induce_apply] using hζ ⟨u, hu⟩ ⟨v, hv⟩ h'
          have hprod : ((φ.ofAdj h : Circle) : ℂ) * (ζ ⟨v, hv⟩ : ℂ) = (ζ ⟨u, hu⟩ : ℂ) := by
            rw [hphi, ← Circle.coe_mul, inv_mul_cancel_right]
          simp only [x, hu, ↓reduceDIte, hv, hprod, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, false_and, ↓reduceIte, and_false, add_zero, le_refl]
      · simp only [h, ↓reduceDIte]
        split_ifs <;> norm_num
    have hsum_le :
        (∑ u : V, ∑ v : V,
          if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) ≤
          2 * ((S.card : ℝ) * ((Sᶜ : Finset V).card : ℝ)) := by
      calc
        (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0)
            ≤ ∑ u : V, ∑ v : V,
                ((if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
                  (if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm_le u v
        _ = (∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
              (∑ u : V, ∑ v : V, if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := by
          simp_rw [Finset.sum_add_distrib]
        _ = (S.card : ℝ) * ((Sᶜ : Finset V).card : ℝ) +
              ((Sᶜ : Finset V).card : ℝ) * (S.card : ℝ) := by
          congr 1
          · have h1 : ∀ u v : V,
                (if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
                  (if u ∈ S then 1 else 0) * (if v ∈ Sᶜ then 1 else 0) := fun u v ↦ by
              by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
            simp_rw [h1, ← Finset.sum_mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
          · have h2 : ∀ u v : V,
                (if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
                  (if u ∈ Sᶜ then 1 else 0) * (if v ∈ S then 1 else 0) := fun u v ↦ by
              by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
            simp_rw [h2, ← Finset.sum_mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
        _ = 2 * ((S.card : ℝ) * ((Sᶜ : Finset V).card : ℝ)) := by ring
    have hray := φ.minLapEigenvalue_mul_le_rayleigh x
    rw [hnorm_sq] at hray
    have hmul_le : φ.minLapEigenvalue * ((Sᶜ : Finset V).card : ℝ) ≤
        (S.card : ℝ) * ((Sᶜ : Finset V).card : ℝ) := by
      linarith [hray, hsum_le]
    have hle_S : φ.minLapEigenvalue ≤ (S.card : ℝ) :=
      le_of_mul_le_mul_right hmul_le hSc_pos
    simpa [hS_card] using hle_S

/-- The smallest eigenvalue of the gain Laplacian matrix bounds the frustration index from below:
`λ₁(Φ) ≤ ε(Φ)`. -/
theorem minLapEigenvalue_le_frustrationIndex (φ : G.UnitGain) :
    φ.minLapEigenvalue ≤ (frustrationIndex φ : ℝ) :=
  (minLapEigenvalue_le_frustrationNumber φ).trans
    (Nat.cast_le.mpr (frustrationNumber_le_frustrationIndex φ))

end AlgebraicFrustration

/-! ### 4. Concrete `K₃` Witness -/

section Witnesses

/-- On `K₃ = ⊤` (`Fin 3`), the all-`(-1)` unit gain has frustration number `ν(K₃, -) = 1`. -/
theorem completeGraph_fin_three_negOne_frustrationNumber :
    frustrationNumber (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) = 1 := by
  let φ : (⊤ : SimpleGraph (Fin 3)).UnitGain := -1
  have hle : frustrationNumber φ ≤ 1 := by
    have hcard : ENat.card ((({0} : Finset (Fin 3)) : Set (Fin 3))ᶜ : Set (Fin 3)) ≤ 2 := by
      rw [enatCard_finset_compl_set, Finset.card_singleton, Fintype.card_fin]
      norm_num
    have hbal : (φ.induce ((({0} : Finset (Fin 3)) : Set (Fin 3))ᶜ)).IsBalanced :=
      isBalanced_of_card_le_two _ hcard
    simpa using frustrationNumber_le_of_isBalanced φ hbal
  have hne : frustrationNumber φ ≠ 0 := fun h0 ↦
    SimpleGraph.not_isBalanced_neg_one_top_fin_three ((frustrationNumber_eq_zero_iff φ).mp h0)
  exact le_antisymm hle (Nat.pos_of_ne_zero hne)

/-- On `K₃ = ⊤` (`Fin 3`), the all-`(-1)` unit gain has frustration index `ε(K₃, -) = 1`. -/
theorem completeGraph_fin_three_negOne_frustrationIndex :
    frustrationIndex (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) = 1 := by
  let φ : (⊤ : SimpleGraph (Fin 3)).UnitGain := -1
  let F : Finset (Sym2 (Fin 3)) := {s(0, 1)}
  have hF_sub : F ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    decide
  have hF_bal : (φ.deleteEdges (F : Set (Sym2 (Fin 3)))).IsBalanced := by
    refine IsBalanced.of_acyclic (fun _ c hc ↦ ?_) _
    let H := (⊤ : SimpleGraph (Fin 3)).deleteEdges (F : Set (Sym2 (Fin 3)))
    have hsub : c.edges.toFinset ⊆ H.edgeFinset := fun e he ↦
      H.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
    have hlen_le : c.length ≤ H.edgeFinset.card := by
      rw [← SimpleGraph.Walk.length_edges c, ← List.toFinset_card_of_nodup hc.edges_nodup]
      exact Finset.card_le_card hsub
    have hH_card : H.edgeFinset.card = 2 := by
      have hed : H.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset \ F :=
        SimpleGraph.edgeFinset_deleteEdges F
      rw [hed, Finset.card_sdiff_of_subset hF_sub,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have h3 : 3 ≤ c.length := hc.three_le_length
    omega
  have hle : frustrationIndex φ ≤ 1 := by
    simpa [F] using frustrationIndex_le_of_isBalanced φ hF_sub hF_bal
  have hge : 1 ≤ frustrationIndex φ := by
    rw [← completeGraph_fin_three_negOne_frustrationNumber]
    exact frustrationNumber_le_frustrationIndex φ
  exact le_antisymm hle hge

/-- On `K₃ = ⊤` (`Fin 3`), the all-`(-1)` unit gain satisfies `λ₁(K₃, -) ≤ 1`. -/
theorem completeGraph_fin_three_negOne_minLapEigenvalue_le_one :
    (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue ≤ 1 := by
  simpa [completeGraph_fin_three_negOne_frustrationNumber] using
    minLapEigenvalue_le_frustrationNumber (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain)

/-- Concrete `K₃` witness showing `ν(K₃, -) = 1`, `ε(K₃, -) = 1`, and `0 < λ₁(K₃, -) ≤ 1`. -/
theorem completeGraph_fin_three_negOne_frustration_witness :
    frustrationNumber (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) = 1 ∧
      frustrationIndex (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) = 1 ∧
      0 < (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue ∧
      (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue ≤ 1 :=
  ⟨completeGraph_fin_three_negOne_frustrationNumber,
    completeGraph_fin_three_negOne_frustrationIndex,
    UnitGain.completeGraph_fin_three_neg_one_minLapEigenvalue_pos,
    completeGraph_fin_three_negOne_minLapEigenvalue_le_one⟩

end Witnesses

end Papers.arxiv_2102_07560
