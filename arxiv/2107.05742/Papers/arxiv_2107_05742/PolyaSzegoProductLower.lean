module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05742.Defs
public import Papers.arxiv_2107_05742.PolyaSzego

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product Nordhaus–Gaddum Lower Bounds for the Steiner $k$-Gutman Index

Formalization of the lower bound and equality characterization in Theorem 3.2 (``)
of `arXiv:2107.05742` (`main.tex`), under standard Lean axioms
inside `Papers.arxiv_2107_05742`:

1. `steinerGutmanIndex_mul_compl_ge_of_add_le` and `steinerGutmanIndex_mul_compl_ge_of_le_add`:
   Cauchy–Schwarz product lower bounds separated by $\Delta + \delta \le n - 1$ and
   $\Delta + \delta \ge n - 1$.
2. `steinerGutmanIndex_mul_compl_eq_minDegree_bound_iff` and
   `steinerGutmanIndex_mul_compl_eq_maxDegree_bound_iff`: repaired equality characterizations.
3. `pathGraph_four_mul_compl_counterexample`: counterexample on $P_4$ at $k = 4$ showing equality
   in both lower-bound branches can hold without regularity.

## Main declarations

- `connected_pathGraph_four_compl`, `pathGraph_four_degrees`, `pathGraph_four_steinerGutman`
- `steinerGutmanIndex_mul_compl_ge_of_add_le`, `steinerGutmanIndex_mul_compl_ge_of_le_add`
- `pathGraph_four_mul_compl_counterexample`
- `steinerGutmanIndex_mul_compl_eq_minDegree_bound_iff`,
  `steinerGutmanIndex_mul_compl_eq_maxDegree_bound_iff`

## Source correspondence

Corresponds to `main.tex`, Section 3 Theorem 3.2 (``,
`lines 739–746, 753–786`).

## Formalization Notes

5. Printed `Theorem 3.2` asserts in the lower-bound equality condition that equality holds only when
   $G$ is regular. When $k = n$ and $\Delta + \delta = n - 1$ with every vertex having degree
   $\delta$ or $\Delta$, both lower bounds are attained without regularity, as shown by
   `SimpleGraph.pathGraph 4` at $k = 4$ (`pathGraph_four_mul_compl_counterexample`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section ProductLowerBounds

variable {V : Type*}

private lemma prod_degree_mul_compl_ge_pow_real [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k d₀ : ℕ}
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v))
    {S : Finset V} (hS : S ∈ (Finset.univ : Finset V).powersetCard k) :
    Real.sqrt (((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) ^ k) ≤
      sqrtProdDeg G S * sqrtProdDeg Gᶜ S := by
  classical
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [sqrtProdDeg_mul_compl]
  refine Real.sqrt_le_sqrt ?_
  rw [← hScard, ← Finset.prod_const]
  exact prod_le_prod_nonneg_real S (fun _ _ ↦ by positivity) fun v _ ↦ by exact_mod_cast hd₀ v

private lemma mul_compl_cs_nat [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {k d₀ : ℕ}
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2 ≤
      (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) *
        (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, Gᶜ.degree v) := by
  let P := (Finset.univ : Finset V).powersetCard k
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  have hP_card : (#P : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ]
  have hsum_ge :
      ((Fintype.card V).choose k : ℝ) *
          Real.sqrt (((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) ^ k) ≤
        ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := by
    calc ((Fintype.card V).choose k : ℝ) *
            Real.sqrt (((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) ^ k)
        = ∑ _S ∈ P, Real.sqrt (((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, hP_card]
      _ ≤ ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S :=
          Finset.sum_le_sum fun S hS ↦ prod_degree_mul_compl_ge_pow_real hd₀ hS
  have hsq_ge := pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hlhs_eq :
      (d₀ : ℝ) ^ k * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ) ^ k * ((Fintype.card V).choose k : ℝ) ^ 2 =
        (((Fintype.card V).choose k : ℝ) *
          Real.sqrt (((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) ^ k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    ring
  have hrhs_eq :
      (∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2) =
        (∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ)) * (∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ)) := by
    simp_rw [sqrtProdDeg_sq]
  rw [← hrhs_eq, hlhs_eq]
  exact hsq_ge.trans (Finset.sum_mul_sq_le_sq_mul_sq P (sqrtProdDeg G) (sqrtProdDeg Gᶜ))

private lemma steinerGutmanIndex_mul_compl_ge_base [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k d₀ : ℕ}
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - d₀ - 1) ^ k * (Fintype.card V).choose k ^ 2 ≤
      steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := by
  classical
  let P := (Finset.univ : Finset V).powersetCard k
  rw [Nat.sub_right_comm (Fintype.card V) d₀ 1]
  calc (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2
      = (k - 1) ^ 2 * (d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2) :=
        by ring
    _ ≤ (k - 1) ^ 2 * ((∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v)) :=
        Nat.mul_le_mul_left _ (mul_compl_cs_nat hd₀)
    _ = ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
          ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) := by ring
    _ ≤ steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k :=
        Nat.mul_le_mul (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k)
          (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hGc k)

/-- Product Nordhaus–Gaddum lower bound on `steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k` when
`G.maxDegree + G.minDegree ≤ Fintype.card V - 1`. -/
theorem steinerGutmanIndex_mul_compl_ge_of_add_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : G.maxDegree + G.minDegree ≤ Fintype.card V - 1) :
    (k - 1) ^ 2 * G.minDegree ^ k * (Fintype.card V - G.minDegree - 1) ^ k *
        (Fintype.card V).choose k ^ 2 ≤
      steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := by
  have ⟨hn4, _, _, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  exact steinerGutmanIndex_mul_compl_ge_base hG hGc fun v ↦
    degree_mul_compl_ge_minDegree (by omega) (G.minDegree_le_degree v) (G.degree_le_maxDegree v)
      (by omega) hadd

/-- Product Nordhaus–Gaddum lower bound on `steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k` when
`Fintype.card V - 1 ≤ G.maxDegree + G.minDegree`. -/
theorem steinerGutmanIndex_mul_compl_ge_of_le_add [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : Fintype.card V - 1 ≤ G.maxDegree + G.minDegree) :
    (k - 1) ^ 2 * G.maxDegree ^ k * (Fintype.card V - G.maxDegree - 1) ^ k *
        (Fintype.card V).choose k ^ 2 ≤
      steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := by
  have ⟨hn4, _, _, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  exact steinerGutmanIndex_mul_compl_ge_base hG hGc fun v ↦
    degree_mul_compl_ge_maxDegree (by omega) (G.minDegree_le_degree v) (G.degree_le_maxDegree v)
      (by omega) hadd

/-- The complement of `SimpleGraph.pathGraph 4` is connected. -/
theorem connected_pathGraph_four_compl : (pathGraph 4)ᶜ.Connected := by
  have h13 : (pathGraph 4)ᶜ.Adj 1 3 := by decide
  have h30 : (pathGraph 4)ᶜ.Adj 3 0 := by decide
  have h02 : (pathGraph 4)ᶜ.Adj 0 2 := by decide
  have hreach : ∀ v : Fin 4, (pathGraph 4)ᶜ.Reachable 1 v := fun v ↦ by
    fin_cases v
    · exact h13.reachable.trans h30.reachable
    · exact Reachable.refl 1
    · exact (h13.reachable.trans h30.reachable).trans h02.reachable
    · exact h13.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Vertex degrees, minimum degree, and maximum degree of `SimpleGraph.pathGraph 4`. -/
theorem pathGraph_four_degrees :
    (pathGraph 4).degree 0 = 1 ∧ (pathGraph 4).degree 1 = 2 ∧
      (pathGraph 4).degree 2 = 2 ∧ (pathGraph 4).degree 3 = 1 ∧
      (pathGraph 4).minDegree = 1 ∧ (pathGraph 4).maxDegree = 2 := by
  have hd0 : (pathGraph 4).degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, show (pathGraph 4).neighborFinset 0 = {1} from by
      ext w; fin_cases w <;> simp [pathGraph_adj], Finset.card_singleton]
  have hd1 : (pathGraph 4).degree 1 = 2 := by
    rw [← card_neighborFinset_eq_degree, show (pathGraph 4).neighborFinset 1 = {0, 2} from by
      ext w; fin_cases w <;> simp [pathGraph_adj], Finset.card_pair (by decide)]
  have hd2 : (pathGraph 4).degree 2 = 2 := by
    rw [← card_neighborFinset_eq_degree, show (pathGraph 4).neighborFinset 2 = {1, 3} from by
      ext w; fin_cases w <;> simp [pathGraph_adj], Finset.card_pair (by decide)]
  have hd3 : (pathGraph 4).degree 3 = 1 := by
    rw [← card_neighborFinset_eq_degree, show (pathGraph 4).neighborFinset 3 = {2} from by
      ext w; fin_cases w <;> simp [pathGraph_adj], Finset.card_singleton]
  have hmin : (pathGraph 4).minDegree = 1 := le_antisymm
    ((pathGraph 4).minDegree_le_degree 0 |>.trans_eq hd0)
    ((pathGraph 4).le_minDegree_of_forall_le_degree 1
      fun v ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3])
  have hmax : (pathGraph 4).maxDegree = 2 := le_antisymm
    ((pathGraph 4).maxDegree_le_of_forall_degree_le 2
      fun v ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3])
    (hd1 ▸ (pathGraph 4).degree_le_maxDegree 1)
  exact ⟨hd0, hd1, hd2, hd3, hmin, hmax⟩

/-- Exact evaluations of `steinerGutmanIndex (pathGraph 4) 4 = 12` and
`steinerGutmanIndex (pathGraph 4)ᶜ 4 = 12`. -/
theorem pathGraph_four_steinerGutman :
    steinerGutmanIndex (pathGraph 4) 4 = 12 ∧ steinerGutmanIndex (pathGraph 4)ᶜ 4 = 12 := by
  obtain ⟨hd0, hd1, hd2, hd3, _, _⟩ := pathGraph_four_degrees
  have h1 : steinerGutmanIndex (pathGraph 4) 4 = 12 := by
    have hc := steinerGutmanIndex_card_of_connected (connected_pathGraph_add_one 3)
    rw [Fintype.card_fin] at hc
    rw [hc, Fin.prod_univ_four, hd0, hd1, hd2, hd3]
    norm_num
  have h2 : steinerGutmanIndex (pathGraph 4)ᶜ 4 = 12 := by
    have hc := steinerGutmanIndex_card_of_connected connected_pathGraph_four_compl
    rw [Fintype.card_fin] at hc
    rw [hc, Fin.prod_univ_four]
    simp_rw [(pathGraph 4).degree_compl, Fintype.card_fin, hd0, hd1, hd2, hd3]
    norm_num
  exact ⟨h1, h2⟩

/-- Counterexample on `SimpleGraph.pathGraph 4` at `k = 4` showing that equality in both branches
of the product Nordhaus–Gaddum lower bound can hold without `IsRegular`. -/
theorem pathGraph_four_mul_compl_counterexample :
    (pathGraph 4).Connected ∧ (pathGraph 4)ᶜ.Connected ∧
      (pathGraph 4).maxDegree + (pathGraph 4).minDegree = Fintype.card (Fin 4) - 1 ∧
      steinerGutmanIndex (pathGraph 4) 4 * steinerGutmanIndex (pathGraph 4)ᶜ 4 = 144 ∧
      (4 - 1) ^ 2 * (pathGraph 4).minDegree ^ 4 *
          (Fintype.card (Fin 4) - (pathGraph 4).minDegree - 1) ^ 4 *
          (Fintype.card (Fin 4)).choose 4 ^ 2 = 144 ∧
      (4 - 1) ^ 2 * (pathGraph 4).maxDegree ^ 4 *
          (Fintype.card (Fin 4) - (pathGraph 4).maxDegree - 1) ^ 4 *
          (Fintype.card (Fin 4)).choose 4 ^ 2 = 144 ∧
      ¬ (pathGraph 4).IsRegular := by
  obtain ⟨_, _, _, _, hmin, hmax⟩ := pathGraph_four_degrees
  obtain ⟨hs1, hs2⟩ := pathGraph_four_steinerGutman
  refine ⟨connected_pathGraph_add_one 3, connected_pathGraph_four_compl,
    by rw [hmin, hmax, Fintype.card_fin], by rw [hs1, hs2],
    by rw [hmin, Fintype.card_fin]; decide, by rw [hmax, Fintype.card_fin]; decide,
    fun ⟨d, hd⟩ ↦ by have := hd 0; have := hd 1; omega⟩

private lemma steinerGutmanIndex_mul_compl_eq_base_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k d₀ : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hd₀_pos : 0 < d₀) (hd₀_le : d₀ ≤ Fintype.card V - 2)
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k =
        (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - d₀ - 1) ^ k * (Fintype.card V).choose k ^ 2 ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      (G.IsRegular ∨ k = Fintype.card V) ∧
      (∀ v : V,
        G.degree v * (Fintype.card V - 1 - G.degree v) = d₀ * (Fintype.card V - 1 - d₀)) := by
  classical
  have ⟨hn4, _, _, _, hdeg_pos, hcdeg_pos⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hkn
  have h1_le : (k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v ≤ steinerGutmanIndex G k :=
    card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k
  have h2_le : (k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v ≤ steinerGutmanIndex Gᶜ k :=
    card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hGc k
  have hS1_pos : 0 < (k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v :=
    mul_pos (by omega) (Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun v _ ↦ hdeg_pos v) hPne)
  have hS2_pos : 0 < (k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v := mul_pos (by omega)
    (Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun v _ ↦ G.degree_compl v ▸ hcdeg_pos v) hPne)
  have hsub_eq : Fintype.card V - d₀ - 1 = Fintype.card V - 1 - d₀ := Nat.sub_right_comm _ _ _
  let c : ℝ := (d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)
  have hP_card : (#P : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ]
  have hterm : ∀ S ∈ P, Real.sqrt (c ^ k) ≤ sqrtProdDeg G S * sqrtProdDeg Gᶜ S :=
    fun S hS ↦ prod_degree_mul_compl_ge_pow_real hd₀ hS
  have hsum_ge :
      ((Fintype.card V).choose k : ℝ) * Real.sqrt (c ^ k) ≤
        ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := by
    calc ((Fintype.card V).choose k : ℝ) * Real.sqrt (c ^ k)
        = ∑ _S ∈ P, Real.sqrt (c ^ k) := by rw [Finset.sum_const, nsmul_eq_mul, hP_card]
      _ ≤ ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := Finset.sum_le_sum hterm
  have hsq_ge := pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hcs_real := Finset.sum_mul_sq_le_sq_mul_sq P (sqrtProdDeg G) (sqrtProdDeg Gᶜ)
  have hlhs_eq :
      ((d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2 : ℕ) : ℝ) =
        (((Fintype.card V).choose k : ℝ) * Real.sqrt (c ^ k)) ^ 2 := by
    push_cast
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    ring
  have hAB_eq :
      (((∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) : ℕ) : ℝ) =
        (∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2) := by
    push_cast
    simp_rw [sqrtProdDeg_sq]
  have hcs_nat : d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2 ≤
      (∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) := mul_compl_cs_nat hd₀
  constructor
  · intro heq
    rw [hsub_eq] at heq
    have h12 :
        (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2 ≤
          ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
            ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) := by
      calc (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2
          = (k - 1) ^ 2 *
              (d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2) := by ring
        _ ≤ (k - 1) ^ 2 * ((∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v)) :=
            Nat.mul_le_mul_left _ hcs_nat
        _ = _ := by ring
    have h23 := Nat.mul_le_mul h1_le h2_le
    have hmul_eq : steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k =
        ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
          ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) := by omega
    have hSG_eq : steinerGutmanIndex G k = (k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v := by nlinarith
    have hSGc_eq : steinerGutmanIndex Gᶜ k = (k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v := by
      nlinarith
    have hAB_nat : (∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) =
        d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2 := by
      exact Nat.mul_left_cancel (pow_pos (by omega : 0 < k - 1) 2) (by
        calc (k - 1) ^ 2 * ((∑ S ∈ P, ∏ v ∈ S, G.degree v) * (∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v))
            = ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
                ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) := by ring
          _ = steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := hmul_eq.symm
          _ = (k - 1) ^ 2 * d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k *
                (Fintype.card V).choose k ^ 2 := heq
          _ = (k - 1) ^ 2 *
                (d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k * (Fintype.card V).choose k ^ 2) := by
              ring)
    have hAB_real : (∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2) =
        (((Fintype.card V).choose k : ℝ) * Real.sqrt (c ^ k)) ^ 2 := by
      rw [← hAB_eq, hAB_nat, hlhs_eq]
    have hcs_eq :
        (∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S) ^ 2 =
          (∑ S ∈ P, sqrtProdDeg G S ^ 2) * (∑ S ∈ P, sqrtProdDeg Gᶜ S ^ 2) := by
      linarith [hsq_ge, hcs_real, hAB_real]
    have hsum_eq : ∑ _S ∈ P, Real.sqrt (c ^ k) = ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := by
      have hpos1 : 0 ≤ ((Fintype.card V).choose k : ℝ) * Real.sqrt (c ^ k) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have hpos2 : 0 ≤ ∑ S ∈ P, sqrtProdDeg G S * sqrtProdDeg Gᶜ S := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)
          (by rw [sqrtProdDeg_def]; exact Real.sqrt_nonneg _)
      have h0 := (sq_eq_sq₀ hpos1 hpos2).mp (by linarith [hAB_real, hcs_eq])
      rw [Finset.sum_const, nsmul_eq_mul, hP_card]
      exact h0
    have hall_ab := (sum_eq_sum_iff_of_le_real P hterm).mp hsum_eq
    have hall_prod : ∀ S ∈ P,
        ∏ v ∈ S, G.degree v * (Fintype.card V - 1 - G.degree v) =
          ∏ _v ∈ S, (d₀ * (Fintype.card V - 1 - d₀)) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hsq := congrArg (· ^ 2) (hall_ab S hS)
      have hmul : (sqrtProdDeg G S * sqrtProdDeg Gᶜ S) ^ 2 =
          ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 - G.degree v : ℕ) : ℝ)) := by
        rw [sqrtProdDeg_mul_compl, Real.sq_sqrt (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      rw [Real.sq_sqrt (by positivity), hmul, ← hScard] at hsq
      have hc_prod : ∏ _v ∈ S, c = c ^ #S := Finset.prod_const c
      rw [← hc_prod] at hsq
      dsimp only [c] at hsq
      exact_mod_cast hsq.symm
    refine ⟨fun S hS ↦ ⟨(steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mp
        hSG_eq S hS,
      (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hGc hk2 hkn).mp hSGc_eq S hS⟩,
      ?_, forall_degree_mul_compl_eq_of_forall_prod_eq G (by omega) hkn hd₀_pos (by omega) hd₀
        hall_prod⟩
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · left
      have hprop := (sum_mul_sq_eq_sq_mul_sq_iff P (sqrtProdDeg G) (sqrtProdDeg Gᶜ)).mp hcs_eq
      refine isRegular_of_cross_prod_eq_of_lt_card hG hGc hk2 hlt fun S₁ hS₁ S₂ hS₂ ↦ ?_
      have h12 := congrArg (· ^ 2) (hprop S₁ hS₁ S₂ hS₂)
      simp only [mul_pow, sqrtProdDeg_sq] at h12
      have h12' : ((∏ v ∈ S₁, G.degree v) * (∏ v ∈ S₂, Gᶜ.degree v) : ℕ) =
          (∏ v ∈ S₂, G.degree v) * (∏ v ∈ S₁, Gᶜ.degree v) := by exact_mod_cast h12
      simpa only [prod_compl_eq_prod_sub] using h12'
    · exact Or.inr rfl
  · rintro ⟨hdist, hreg_or_k, hall_deg⟩
    have hSG_eq := (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mpr
      fun S hS ↦ (hdist S hS).1
    have hSGc_eq := (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hGc hk2 hkn).mpr
      fun S hS ↦ (hdist S hS).2
    rw [hSG_eq, hSGc_eq, hsub_eq]
    rcases hreg_or_k with ⟨d, hd⟩ | rfl
    · have hsum1 : ∑ S ∈ P, ∏ v ∈ S, G.degree v = d ^ k * (Fintype.card V).choose k := by
        calc ∑ S ∈ P, ∏ v ∈ S, G.degree v
            = ∑ _S ∈ P, d ^ k := Finset.sum_congr rfl fun S hS ↦ by
              rw [Finset.prod_congr rfl fun v _ ↦ hd v, Finset.prod_const,
                (Finset.mem_powersetCard.mp hS).2]
          _ = d ^ k * (Fintype.card V).choose k := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_powersetCard,
                Finset.card_univ]
      have hsum2 : ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v =
          (Fintype.card V - 1 - d) ^ k * (Fintype.card V).choose k := by
        calc ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v
            = ∑ _S ∈ P, (Fintype.card V - 1 - d) ^ k := Finset.sum_congr rfl fun S hS ↦ by
              rw [Finset.prod_congr rfl fun v _ ↦ by rw [G.degree_compl v, hd v],
                Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
          _ = _ := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_powersetCard,
                Finset.card_univ]
      obtain ⟨u₀⟩ := hG.nonempty
      have hpow :
          d ^ k * (Fintype.card V - 1 - d) ^ k = d₀ ^ k * (Fintype.card V - 1 - d₀) ^ k := by
        have hdd₀ := hall_deg u₀
        rw [hd u₀] at hdd₀
        rw [← mul_pow, hdd₀, mul_pow]
      change ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
          ((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) = _
      rw [hsum1, hsum2]
      calc ((k - 1) * (d ^ k * (Fintype.card V).choose k)) *
              ((k - 1) * ((Fintype.card V - 1 - d) ^ k * (Fintype.card V).choose k))
          = (k - 1) ^ 2 * (d ^ k * (Fintype.card V - 1 - d) ^ k) *
              (Fintype.card V).choose k ^ 2 := by ring
        _ = _ := by rw [hpow]; ring
    · have hPuniv : P = {Finset.univ} := by
        dsimp [P]
        rw [← Finset.card_univ]
        exact Finset.powersetCard_self Finset.univ
      change ((Fintype.card V - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v) *
          ((Fintype.card V - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v) = _
      rw [hPuniv, Finset.sum_singleton, Finset.sum_singleton, Nat.choose_self, one_pow, mul_one]
      have hprod_mul : (∏ v : V, G.degree v) * (∏ v : V, Gᶜ.degree v) =
          d₀ ^ Fintype.card V * (Fintype.card V - 1 - d₀) ^ Fintype.card V := by
        rw [prod_compl_eq_prod_sub, ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun v _ ↦ hall_deg v]
        simp [mul_pow]
      calc ((Fintype.card V - 1) * ∏ v : V, G.degree v) *
              ((Fintype.card V - 1) * ∏ v : V, Gᶜ.degree v)
          = (Fintype.card V - 1) ^ 2 * ((∏ v : V, G.degree v) * (∏ v : V, Gᶜ.degree v)) := by ring
        _ = _ := by rw [hprod_mul]; ring

/-- Sharp equality characterization for the `G.minDegree` branch of the product Nordhaus–Gaddum
lower bound. -/
theorem steinerGutmanIndex_mul_compl_eq_minDegree_bound_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : G.maxDegree + G.minDegree ≤ Fintype.card V - 1) :
    steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k =
        (k - 1) ^ 2 * G.minDegree ^ k * (Fintype.card V - G.minDegree - 1) ^ k *
          (Fintype.card V).choose k ^ 2 ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      (G.IsRegular ∨
        (k = Fintype.card V ∧ G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree)) := by
  have ⟨hn4, hmin_pos, _, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  rw [steinerGutmanIndex_mul_compl_eq_base_iff hG hGc hk2 hkn hmin_pos (by omega)
    fun v ↦ degree_mul_compl_ge_minDegree (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hreg | hk_eq, hall⟩
    · exact Or.inl hreg
    · by_cases hreg : G.IsRegular
      · exact Or.inl hreg
      · exact Or.inr ⟨hk_eq, forall_degree_mul_compl_eq_minDegree_imp hadd hreg hall⟩
  · rintro (hreg | ⟨rfl, hsum, hall⟩)
    · exact ⟨Or.inl hreg, fun v ↦ by rw [hreg.isRegularOfDegree_minDegree v]⟩
    · refine ⟨Or.inr rfl, fun v ↦ (degree_mul_compl_eq_minDegree_iff (by omega)
        (G.minDegree_le_degree v) (G.degree_le_maxDegree v) (by omega) hadd).mpr ?_⟩
      rcases hall v with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hsum, h⟩

/-- Sharp equality characterization for the `G.maxDegree` branch of the product Nordhaus–Gaddum
lower bound. -/
theorem steinerGutmanIndex_mul_compl_eq_maxDegree_bound_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : Fintype.card V - 1 ≤ G.maxDegree + G.minDegree) :
    steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k =
        (k - 1) ^ 2 * G.maxDegree ^ k * (Fintype.card V - G.maxDegree - 1) ^ k *
          (Fintype.card V).choose k ^ 2 ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      (G.IsRegular ∨
        (k = Fintype.card V ∧ G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree)) := by
  have ⟨hn4, _, hmm, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  rw [steinerGutmanIndex_mul_compl_eq_base_iff hG hGc hk2 hkn (by omega) hΔ
    fun v ↦ degree_mul_compl_ge_maxDegree (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hreg | hk_eq, hall⟩
    · exact Or.inl hreg
    · by_cases hreg : G.IsRegular
      · exact Or.inl hreg
      · exact Or.inr ⟨hk_eq, forall_degree_mul_compl_eq_maxDegree_imp hadd hreg hall⟩
  · rintro (hreg | ⟨rfl, hsum, hall⟩)
    · refine ⟨Or.inl hreg, fun v ↦ ?_⟩
      rw [show G.degree v = G.maxDegree by
        rw [← (isRegular_iff_minDegree_eq_maxDegree G).mp hreg]
        exact hreg.isRegularOfDegree_minDegree v]
    · refine ⟨Or.inr rfl, fun v ↦ (degree_mul_compl_eq_maxDegree_iff (by omega)
        (G.minDegree_le_degree v) (G.degree_le_maxDegree v) (by omega) hadd).mpr ?_⟩
      rcases hall v with h | h
      · exact Or.inr ⟨hsum, h⟩
      · exact Or.inl h

end ProductLowerBounds

end Papers.arxiv_2107_05742

end
