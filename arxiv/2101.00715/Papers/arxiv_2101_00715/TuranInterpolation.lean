module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "Norm
   hypergraphs", arXiv:2101.00715, https://arxiv.org/abs/2101.00715. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Upper Bound and Prime-Family Extremal Interpolation

This module formalizes Erdős's general upper bound for complete multipartite uniform hypergraphs
and the Bertrand-postulate prime-family interpolation machinery used in Cosmin Pohoata and Dmitriy
Zakharov, *Norm hypergraphs* (`arXiv:2101.00715`), proved in Lean under standard Lean axioms:

1. **Erdős's general upper bound**:
   `not_embeds_completeMultipartite_empty`, `singleTuranNumber_completeMultipartite_isBigO`, and
   the monotone-part specialization `singleTuranNumber_completeMultipartite_isBigO_of_monotone`.
2. **Prime-family asymptotic interpolation**:
   `exists_free_hypergraph_family_rpow_isBigO_of_prime_family`, converting any prime-indexed family
   of `F`-free `d`-uniform hypergraphs on `≤ D * p ^ m` vertices with `≥ c * (p ^ m) ^ (d - 1 / m)`
   edges into an explicit vertex-indexed sequence `H : (N : ℕ) → UniformHypergraph d (Fin N)` of
   `F`-free hypergraphs with `#(H N).edges = Ω(N ^ (d - 1 / m))`, and the Turán-number consequence
   `rpow_isBigO_singleTuranNumber_of_prime_family`.

## Main declarations

- `Papers.arxiv_2101_00715.not_embeds_completeMultipartite_empty`
- `Papers.arxiv_2101_00715.singleTuranNumber_completeMultipartite_isBigO`
- `Papers.arxiv_2101_00715.singleTuranNumber_completeMultipartite_isBigO_of_monotone`
- `Papers.arxiv_2101_00715.exists_free_hypergraph_family_rpow_isBigO_of_prime_family`
- `Papers.arxiv_2101_00715.rpow_isBigO_singleTuranNumber_of_prime_family`

## Source correspondence

- `main.tex`:
  - Section 1, Equation `(1)` (lines 82–86): `singleTuranNumber_completeMultipartite_isBigO` and
    `singleTuranNumber_completeMultipartite_isBigO_of_monotone`.
  - Abstract (lines 71–73), Section 1 Theorem 2 (lines 101–104), and Section 2 Equation `(2)`
    (lines 112–116): prime-to-all-`N` vertex-count interpolation via Bertrand's postulate in
    `exists_free_hypergraph_family_rpow_isBigO_of_prime_family` and
    `rpow_isBigO_singleTuranNumber_of_prime_family`.
-/

public section

open Finset Filter
open scoped Asymptotics

namespace Papers.arxiv_2101_00715

/-- When every part size `s i` is positive, the complete `d`-partite `d`-uniform hypergraph
`completeMultipartite s` does not embed into the edgeless hypergraph on `Fin n`. -/
lemma not_embeds_completeMultipartite_empty {d : ℕ} (s : Fin d → ℕ)
    (hs : ∀ i, 0 < s i) (n : ℕ) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite s).Embeds
        (TauCeti.UniformHypergraph.empty d (Fin n)) := by
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff]
  rintro ⟨f, -, hf⟩
  have hmem := hf (fun i ↦ ⟨0, hs i⟩)
  rw [TauCeti.UniformHypergraph.edges_empty] at hmem
  exact Finset.notMem_empty _ hmem

/-- For every uniformity `d ≥ 2` and positive part sizes `s : Fin d → ℕ`, the Turán number of the
complete `d`-partite `d`-uniform hypergraph `completeMultipartite s` satisfies
`singleTuranNumber (completeMultipartite s) n = O(n ^ (d - 1 / ∏_{i < d - 1} s_i))` as `n → ∞`. -/
theorem singleTuranNumber_completeMultipartite_isBigO {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 0 < s i) :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)))) := by
  let P : ℝ := ∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)
  let C : ℝ :=
    (((s ⟨d - 1, by omega⟩ - 1 : ℕ) : ℝ) +
        ((∑ i : Fin (d - 1), s ⟨i.1, by omega⟩ : ℕ) : ℝ) ^ 2) ^ (1 / P)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  obtain ⟨H, hH_free, hH_card⟩ :=
    TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber
      (not_embeds_completeMultipartite_empty s hs n)
  have hbound :=
    H.card_edges_le_explicit_of_not_embeds_completeMultipartite hd s hs hH_free
  rw [Fintype.card_fin, hH_card] at hbound
  have h_lhs_nn : (0 : ℝ) ≤
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ) :=
    Nat.cast_nonneg _
  have h_rhs_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) - 1 / P) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg h_lhs_nn, Real.norm_of_nonneg h_rhs_nn]
  exact hbound

private lemma prod_init_le_prod_map_of_monotone {d : ℕ} (hd : 2 ≤ d)
    {s : Fin d → ℕ} (hmono : Monotone s) (e : Fin (d - 1) ↪ Fin d) :
    (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) ≤ ∏ i : Fin (d - 1), s (e i) := by
  let S : Finset (Fin d) := Finset.univ.map e
  have hS_card : #S = d - 1 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let ordEmb : Fin (d - 1) ↪o Fin d := S.orderEmbOfFin hS_card
  have hstrict : StrictMono (fun i : Fin (d - 1) ↦ (ordEmb i).1) :=
    fun i j hij ↦ ordEmb.strictMono hij
  have h_idx_le : ∀ i : Fin (d - 1), (⟨i.1, by omega⟩ : Fin d) ≤ ordEmb i := by
    intro ⟨k, hk⟩
    have hrec : ∀ m : ℕ, (hm : m < d - 1) → m ≤ (ordEmb ⟨m, hm⟩).1 := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hlt : (ordEmb ⟨m, by omega⟩).1 < (ordEmb ⟨m + 1, hm⟩).1 :=
          hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        omega
    exact Fin.le_def.mpr (hrec k hk)
  have hprod_le : (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) ≤ ∏ i : Fin (d - 1), s (ordEmb i) :=
    Finset.prod_le_prod fun i _ ↦ hmono (h_idx_le i)
  have hmap_ord : Finset.univ.map ordEmb.toEmbedding = S := by
    ext x
    simp [ordEmb]
  have hprod_eq : (∏ i : Fin (d - 1), s (ordEmb i)) = ∏ i : Fin (d - 1), s (e i) := by
    calc ∏ i : Fin (d - 1), s (ordEmb i)
        = ∏ x ∈ Finset.univ.map ordEmb.toEmbedding, s x :=
          (Finset.prod_map Finset.univ ordEmb.toEmbedding s).symm
      _ = ∏ x ∈ S, s x := by rw [hmap_ord]
      _ = ∏ i : Fin (d - 1), s (e i) := Finset.prod_map Finset.univ e s
  exact hprod_le.trans_eq hprod_eq

/-- Sorted-part form of Erdős's upper bound: when `s : Fin d → ℕ` is positive and monotone
(`s_1 ≤ s_2 ≤ … ≤ s_d`), `singleTuranNumber (completeMultipartite s) n` is
`O(n ^ (d - 1 / ∏_{i < d - 1} s_i))` and `∏_{i < d - 1} s_i` minimizes the `(d - 1)`-fold part
product over all `(d - 1)`-element subsets of parts. -/
theorem singleTuranNumber_completeMultipartite_isBigO_of_monotone {d : ℕ} (hd : 2 ≤ d)
    (s : Fin d → ℕ) (hs : ∀ i, 0 < s i) (hmono : Monotone s) :
    (fun n : ℕ ↦
      (TauCeti.UniformHypergraph.singleTuranNumber
        (TauCeti.UniformHypergraph.completeMultipartite s) n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ ((d : ℝ) - 1 / (∏ i : Fin (d - 1), (s ⟨i.1, by omega⟩ : ℝ)))) ∧
    ∀ e : Fin (d - 1) ↪ Fin d,
      (∏ i : Fin (d - 1), s ⟨i.1, by omega⟩) ≤ ∏ i : Fin (d - 1), s (e i) :=
  ⟨singleTuranNumber_completeMultipartite_isBigO hd s hs,
    prod_init_le_prod_map_of_monotone hd hmono⟩

private def padHypergraph {d n : ℕ} {V : Type*}
    (emb : V ↪ Fin n) (H : TauCeti.UniformHypergraph d V) :
    TauCeti.UniformHypergraph d (Fin n) where
  edges := H.edges.image fun e ↦ e.map emb
  edge_card := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [Finset.card_map]
    exact H.edge_card e he

private lemma card_edges_padHypergraph {d n : ℕ} {V : Type*}
    (emb : V ↪ Fin n) (H : TauCeti.UniformHypergraph d V) :
    #(padHypergraph emb H).edges = #H.edges :=
  Finset.card_image_of_injective _ (Finset.map_injective emb)

private lemma activeCore_embeds_of_embeds_padHypergraph {d n : ℕ}
    {U V : Type*} [DecidableEq U] [DecidableEq V]
    (F : TauCeti.UniformHypergraph d U) (emb : V ↪ Fin n)
    (H : TauCeti.UniformHypergraph d V)
    (hemb : F.activeCore.Embeds (padHypergraph emb H)) :
    F.activeCore.Embeds H := by
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨φ, hφ⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  have hrange : ∀ u : ↥F.activeVertices, ∃ v : V, emb v = φ u := by
    intro u
    obtain ⟨e₀, he₀, hu_mem⟩ := TauCeti.UniformHypergraph.mem_activeVertices_iff.mp u.2
    let e₁ : Finset ↥F.activeVertices := e₀.subtype (· ∈ F.activeVertices)
    have he₁ : e₁ ∈ F.activeCore.edges := by
      rw [TauCeti.UniformHypergraph.edges_activeCore]
      exact Finset.mem_image_of_mem _ he₀
    have hu₁ : u ∈ e₁ := Finset.mem_subtype.mpr hu_mem
    have himg := (TauCeti.UniformHypergraph.isHom_iff.mp hφ_hom) e₁ he₁
    rcases Finset.mem_image.mp himg with ⟨e₂, _, he₂_eq⟩
    have hφu : φ u ∈ e₂.map emb := he₂_eq ▸ Finset.mem_image_of_mem φ hu₁
    rcases Finset.mem_map.mp hφu with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  choose ψ hψ using hrange
  have hψ_inj : Function.Injective ψ := fun u₁ u₂ h12 ↦
    hφ_inj (by rw [← hψ u₁, ← hψ u₂, h12])
  refine TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨ψ, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨hψ_inj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e₁ he₁ ↦ ?_⟩⟩
  have himg := (TauCeti.UniformHypergraph.isHom_iff.mp hφ_hom) e₁ he₁
  rcases Finset.mem_image.mp himg with ⟨e₂, he₂H, he₂_eq⟩
  have hmap_eq : (e₁.image ψ).map emb = e₁.image φ := by
    ext z
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (hψ u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ψ u, ⟨u, hu, rfl⟩, hψ u⟩
  have heq : e₁.image ψ = e₂ :=
    Finset.map_injective emb (hmap_eq.trans he₂_eq.symm)
  exact heq ▸ he₂H

private lemma card_edges_le_card_pow {d : ℕ} {V : Type*} [Fintype V]
    (H : TauCeti.UniformHypergraph d V) :
    #H.edges ≤ (Fintype.card V) ^ d := by
  have hch : (Fintype.card V).choose d ≤ (Fintype.card V) ^ d := by
    calc (Fintype.card V).choose d
        ≤ (Fintype.card V).choose d * d.factorial :=
          Nat.le_mul_of_pos_right _ (Nat.factorial_pos d)
      _ = (Fintype.card V).descFactorial d := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (Fintype.card V) ^ d := Nat.descFactorial_le_pow _ _
  exact H.card_edges_le.trans hch

private lemma exists_padded_free_hypergraph_of_prime_family {d : ℕ} (hd : 2 ≤ d)
    {U : Type*} [Finite U] (F : TauCeti.UniformHypergraph d U)
    {m : ℕ} (hm : 1 ≤ m) {D : ℕ} (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) {P₀ : ℕ}
    (hfam : ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (H : TauCeti.UniformHypergraph d V),
        Fintype.card V ≤ D * p ^ m ∧ ¬ F.Embeds H ∧
          c * ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) ≤ (#H.edges : ℝ)) :
    ∃ (N₀ : ℕ) (C_out : ℝ), 0 < C_out ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ H' : TauCeti.UniformHypergraph d (Fin n),
          ¬ F.Embeds H' ∧
            (n : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ)) ≤ C_out * (#H'.edges : ℝ) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let α : ℝ := (d : ℝ) - 1 / (m : ℝ)
  have h1m_le : 1 / (m : ℝ) ≤ 1 := by
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact div_le_one_of_le₀ hm_real (by positivity)
  have hα_ge_one : 1 ≤ α := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [α]
    linarith
  have hα_nn : 0 ≤ α := by linarith
  let kU : ℕ := Nat.ceil ((Fintype.card U : ℝ) ^ d / c)
  let P₁ : ℕ := max (max P₀ 2) (kU + 1)
  have hP₁_ge2 : 2 ≤ P₁ := le_trans (le_max_right P₀ 2) (le_max_left _ _)
  have hP₁_geP₀ : P₀ ≤ P₁ := le_trans (le_max_left P₀ 2) (le_max_left _ _)
  have hP₁_cardU : (Fintype.card U : ℝ) ^ d < c * (P₁ : ℝ) := by
    have hlt_ceil : (Fintype.card U : ℝ) ^ d / c < (P₁ : ℝ) := by
      have hle_ceil : (Fintype.card U : ℝ) ^ d / c ≤ (kU : ℝ) := Nat.le_ceil _
      have hceil_lt : (kU : ℝ) < (P₁ : ℝ) :=
        Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self kU) (le_max_right _ _))
      exact hle_ceil.trans_lt hceil_lt
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hlt_ceil
  let N₀ : ℕ := D * (2 * P₁) ^ m
  let C_out : ℝ := (((D * 2 ^ m : ℕ) : ℝ) ^ α) / c
  have hD2_pos : 0 < (D * 2 ^ m : ℕ) := Nat.mul_pos hD (by positivity)
  have hC_pos : 0 < C_out := by
    dsimp only [C_out]
    have hnum_pos : 0 < ((D * 2 ^ m : ℕ) : ℝ) ^ α :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hD2_pos) α
    exact div_pos hnum_pos hc
  refine ⟨N₀, C_out, hC_pos, fun n hn ↦ ?_⟩
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦ D * k ^ m ≤ n
  have h2P₁_le_pow : 2 * P₁ ≤ (2 * P₁) ^ m :=
    Nat.le_self_pow (by omega) (2 * P₁)
  have h2P₁_le_N₀ : 2 * P₁ ≤ N₀ :=
    h2P₁_le_pow.trans (Nat.le_mul_of_pos_left _ hD)
  have h2P₁_mem : 2 * P₁ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  let K : ℕ := S.max' ⟨2 * P₁, h2P₁_mem⟩
  have hK_mem : K ∈ S := Finset.max'_mem S ⟨2 * P₁, h2P₁_mem⟩
  have h2P₁_le_K : 2 * P₁ ≤ K := Finset.le_max' S (2 * P₁) h2P₁_mem
  have hDK_le_n : D * K ^ m ≤ n := (Finset.mem_filter.mp hK_mem).2
  have hn_lt_DK1 : n < D * (K + 1) ^ m := by
    by_contra hge
    push Not at hge
    have hK1_le_pow : K + 1 ≤ (K + 1) ^ m := Nat.le_self_pow (by omega) (K + 1)
    have hK1_le_n : K + 1 ≤ n :=
      (hK1_le_pow.trans (Nat.le_mul_of_pos_left _ hD)).trans hge
    have hK1_mem : K + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have hcontra : K + 1 ≤ K := Finset.le_max' S (K + 1) hK1_mem
    omega
  let M : ℕ := K / 2
  have hP₁_le_M : P₁ ≤ M := by omega
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hP₀_le_p : P₀ ≤ p := by omega
  have hp_le_K : p ≤ K := by omega
  have hK1_le_2p : K + 1 ≤ 2 * p := by omega
  obtain ⟨V, _, _, H, hV_le, hH_free, hH_edges⟩ := hfam p hp hP₀_le_p
  have hV_le_n : Fintype.card V ≤ n := by
    calc Fintype.card V ≤ D * p ^ m := hV_le
      _ ≤ D * K ^ m := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hp_le_K m)
      _ ≤ n := hDK_le_n
  have hU_le_V : Fintype.card U ≤ Fintype.card V := by
    have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    have hpm_ge_one : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_pow₀ hp_ge_one
    have hp_le_pm : (p : ℝ) ≤ (p : ℝ) ^ m := le_self_pow₀ hp_ge_one (by omega)
    have hpm_le_rpow : (p : ℝ) ^ m ≤ ((p : ℝ) ^ m) ^ α := by
      calc (p : ℝ) ^ m = ((p : ℝ) ^ m) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((p : ℝ) ^ m) ^ α := Real.rpow_le_rpow_of_exponent_le hpm_ge_one hα_ge_one
    have hP₁_le_p_real : (P₁ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show P₁ ≤ p by omega)
    have hU_lt_edges : (Fintype.card U : ℝ) ^ d < (#H.edges : ℝ) := by
      calc (Fintype.card U : ℝ) ^ d < c * (P₁ : ℝ) := hP₁_cardU
        _ ≤ c * (p : ℝ) := mul_le_mul_of_nonneg_left hP₁_le_p_real hc.le
        _ ≤ c * (p : ℝ) ^ m := mul_le_mul_of_nonneg_left hp_le_pm hc.le
        _ ≤ c * ((p : ℝ) ^ m) ^ α := mul_le_mul_of_nonneg_left hpm_le_rpow hc.le
        _ ≤ (#H.edges : ℝ) := hH_edges
    have hedges_le_V : (#H.edges : ℝ) ≤ (Fintype.card V : ℝ) ^ d := by
      exact_mod_cast card_edges_le_card_pow H
    have hpow_lt : (Fintype.card U) ^ d < (Fintype.card V) ^ d := by
      exact_mod_cast hU_lt_edges.trans_le hedges_le_V
    by_contra hgt
    push Not at hgt
    exact (Nat.pow_le_pow_left hgt.le d).not_gt hpow_lt
  let emb : V ↪ Fin n :=
    (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hV_le_n)
  let H' : TauCeti.UniformHypergraph d (Fin n) := padHypergraph emb H
  have hH'_free : ¬ F.Embeds H' := by
    intro hemb
    have hcore_H' : F.activeCore.Embeds H' :=
      (TauCeti.UniformHypergraph.embeds_iff_activeCore_embeds_of_card_le
        (by rw [Fintype.card_fin]; exact hU_le_V.trans hV_le_n)).mp hemb
    have hcore_H : F.activeCore.Embeds H :=
      activeCore_embeds_of_embeds_padHypergraph F emb H hcore_H'
    exact hH_free
      ((TauCeti.UniformHypergraph.embeds_iff_activeCore_embeds_of_card_le hU_le_V).mpr hcore_H)
  have hn_le_p : n ≤ (D * 2 ^ m) * p ^ m := by
    calc n ≤ D * (K + 1) ^ m := hn_lt_DK1.le
      _ ≤ D * (2 * p) ^ m := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hK1_le_2p m)
      _ = (D * 2 ^ m) * p ^ m := by rw [mul_pow]; ring
  have hn_real_le : (n : ℝ) ≤ ((D * 2 ^ m : ℕ) : ℝ) * ((p : ℝ) ^ m) := by
    exact_mod_cast hn_le_p
  have hrpow_n : (n : ℝ) ^ α ≤ (((D * 2 ^ m : ℕ) : ℝ) ^ α) * (((p : ℝ) ^ m) ^ α) := by
    calc (n : ℝ) ^ α
        ≤ (((D * 2 ^ m : ℕ) : ℝ) * ((p : ℝ) ^ m)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real_le hα_nn
      _ = (((D * 2 ^ m : ℕ) : ℝ) ^ α) * (((p : ℝ) ^ m) ^ α) :=
          Real.mul_rpow (Nat.cast_nonneg _) (by positivity)
  refine ⟨H', hH'_free, ?_⟩
  rw [card_edges_padHypergraph emb H]
  calc (n : ℝ) ^ α
      ≤ (((D * 2 ^ m : ℕ) : ℝ) ^ α) * (((p : ℝ) ^ m) ^ α) := hrpow_n
    _ = C_out * (c * (((p : ℝ) ^ m) ^ α)) := by
          dsimp only [C_out]
          field_simp [hc.ne']
    _ ≤ C_out * (#H.edges : ℝ) :=
          mul_le_mul_of_nonneg_left hH_edges hC_pos.le

/-- Prime-family vertex-count interpolation via Bertrand's postulate: if the edgeless hypergraph is
`F`-free and for every prime `p ≥ P₀` there exists an `F`-free `d`-uniform hypergraph (`d ≥ 2`) on
at most `D * p ^ m` vertices (`m ≥ 1`, `D ≥ 1`) with at least `c * (p ^ m) ^ (d - 1 / m)` edges
(`c > 0`), then there exists a family `H : (N : ℕ) → UniformHypergraph d (Fin N)` of `F`-free
`d`-uniform hypergraphs on `N` vertices satisfying `N ^ (d - 1 / m) = O(#(H N).edges)`. -/
theorem exists_free_hypergraph_family_rpow_isBigO_of_prime_family {d : ℕ} (hd : 2 ≤ d)
    {U : Type*} [Finite U] (F : TauCeti.UniformHypergraph d U)
    (hempty : ∀ n : ℕ, ¬ F.Embeds (TauCeti.UniformHypergraph.empty d (Fin n)))
    {m : ℕ} (hm : 1 ≤ m) {D : ℕ} (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) {P₀ : ℕ}
    (hfam : ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (H : TauCeti.UniformHypergraph d V),
        Fintype.card V ≤ D * p ^ m ∧ ¬ F.Embeds H ∧
          c * ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) ≤ (#H.edges : ℝ)) :
    ∃ H : (N : ℕ) → TauCeti.UniformHypergraph d (Fin N),
      (∀ N : ℕ, ¬ F.Embeds (H N)) ∧
      (fun N : ℕ ↦ (N : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ))) =O[Filter.atTop]
        (fun N : ℕ ↦ (#(H N).edges : ℝ)) := by
  classical
  obtain ⟨N₀, C_out, _, hex⟩ :=
    exists_padded_free_hypergraph_of_prime_family hd F hm hD hc hfam
  let H : (N : ℕ) → TauCeti.UniformHypergraph d (Fin N) := fun N ↦
    if hN : N₀ ≤ N then (hex N hN).choose else TauCeti.UniformHypergraph.empty d (Fin N)
  refine ⟨H, fun N ↦ ?_, Asymptotics.IsBigO.of_bound C_out ?_⟩
  · by_cases hN : N₀ ≤ N
    · simp only [H, hN, ↓reduceDIte]
      exact (hex N hN).choose_spec.1
    · simp only [H, hN, ↓reduceDIte]
      exact hempty N
  · filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    simp only [H, hN, ↓reduceDIte]
    have h_lhs_nn : 0 ≤ (N : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _
    have h_rhs_nn : 0 ≤ ((#(hex N hN).choose.edges : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg h_lhs_nn, Real.norm_of_nonneg h_rhs_nn]
    exact (hex N hN).choose_spec.2

/-- Prime-family asymptotic interpolation via Bertrand's postulate: if for every prime `p ≥ P₀`
there exists an `F`-free `d`-uniform hypergraph (`d ≥ 2`) on at most `D * p ^ m` vertices (`m ≥ 1`,
`D ≥ 1`) with at least `c * (p ^ m) ^ (d - 1 / m)` edges (`c > 0`), then
`n ^ (d - 1 / m) = O(singleTuranNumber F n)` as `n → ∞`. -/
theorem rpow_isBigO_singleTuranNumber_of_prime_family {d : ℕ} (hd : 2 ≤ d)
    {U : Type*} [Fintype U] (F : TauCeti.UniformHypergraph d U)
    {m : ℕ} (hm : 1 ≤ m) {D : ℕ} (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) {P₀ : ℕ}
    (hfam : ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (H : TauCeti.UniformHypergraph d V),
        Fintype.card V ≤ D * p ^ m ∧ ¬ F.Embeds H ∧
          c * ((p : ℝ) ^ m) ^ ((d : ℝ) - 1 / (m : ℝ)) ≤ (#H.edges : ℝ)) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (TauCeti.UniformHypergraph.singleTuranNumber F n : ℝ)) := by
  obtain ⟨N₀, C_out, hC_pos, hex⟩ :=
    exists_padded_free_hypergraph_of_prime_family hd F hm hD hc hfam
  refine Asymptotics.IsBigO.of_bound C_out ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  obtain ⟨H', hH'_free, hH'_bound⟩ := hex n hn
  have hle_turan : (#H'.edges : ℝ) ≤ (TauCeti.UniformHypergraph.singleTuranNumber F n : ℝ) := by
    exact_mod_cast TauCeti.UniformHypergraph.card_edges_le_singleTuranNumber hH'_free
  have h_lhs_nn : 0 ≤ (n : ℝ) ^ ((d : ℝ) - 1 / (m : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h_rhs_nn : 0 ≤ (TauCeti.UniformHypergraph.singleTuranNumber F n : ℝ) :=
    Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h_lhs_nn, Real.norm_of_nonneg h_rhs_nn]
  exact hH'_bound.trans (mul_le_mul_of_nonneg_left hle_turan hC_pos.le)

end Papers.arxiv_2101_00715

end
