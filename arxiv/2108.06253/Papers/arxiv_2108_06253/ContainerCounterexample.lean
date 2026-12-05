module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Single-Element Last-Part Signatures in Multipartite Containers

This module constructs an explicit combinatorial counterexample on genuine `MultiHypergraph`
carriers for the multipartite container theorem of Campos, Coulson, Serra, and Wötzel
(`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».not_thm_container_last_sig_le_b`:
  when `r = 1`, `r₀ = 3`, and `b = 1`, there exists a nonempty simple `3`-uniform hypergraph
  satisfying all hypotheses of the multipartite container theorem (including the `y = 0` codegree
  condition) that admits no container family whose signatures have size at most `b = 1` in the
  last part.

## Source correspondence

* `main.tex:191-203` — `\label{thm:container}` (Theorem 2.1).
* `main.tex:1224` — step `(C3)` in Subsection 5.4, where up to `r₀` round signatures of size at
  most `b` are unioned into the last-part signature `S_r`, giving `#(S_r) ≤ r₀ * b`.

## Formalization notes

In `arXiv:2108.06253` (`main.tex:197`, `\label{thm:container}`), the signature family is written
as `\mathcal{S} \subset \prod_{i=1}^r \binom{V_i}{\le b}`, bounding `#(S_r) ≤ b` on the last part
`V_r`. In the proof (`main.tex:1224`, step `(C3)`), each round touching `V_r` contributes at most
`b` vertices to `S_r` across up to `r₀` rounds, guaranteeing `#(S_r) ≤ r₀ * b` (equal to `b` when
`r₀ = 1` in Theorem 2.2). For `r = 1`, `r₀ = 3`, and `b = 1`, `not_thm_container_last_sig_le_b`
proves by double counting over dense `3`-uniform hypergraphs and maximal `3`-edge-disjoint subset
packings that `#(S_1) ≤ 1` fails existentially even under the unweakened `y = 0` codegree bound.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Elementary binomial and power bounds -/

private lemma bernoulli_succ_pow (a n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
        ≤ (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) := by
          have : 0 ≤ (n + 1) * a ^ n := Nat.zero_le _
          linarith [show (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) =
            a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n by ring]
      _ ≤ (a + 1) ^ (n + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + 1) ^ (n + 2) := by ring

private lemma two_mul_pow_le_succ_pow (r : ℕ) :
    2 * (r + 1) ^ (r + 1) ≤ (r + 2) ^ (r + 1) := by
  have h := bernoulli_succ_pow (r + 1) r
  have heq : (r + 1) ^ (r + 1) + (r + 1) * (r + 1) ^ r = 2 * (r + 1) ^ (r + 1) := by ring
  rwa [heq] at h

private lemma pow_two_mul_pred_pow_le (M t : ℕ) (hM : 2 ≤ M) :
    2 ^ t * (M - 1) ^ ((M - 1) * t) ≤ M ^ ((M - 1) * t) := by
  obtain ⟨r, rfl⟩ : ∃ r, M = r + 2 := ⟨M - 2, by omega⟩
  have hstep := Nat.pow_le_pow_left (two_mul_pow_le_succ_pow r) t
  simpa [mul_pow, pow_mul, Nat.add_sub_cancel] using hstep

private lemma sub_mul_le_sub_mul {a b r : ℕ} (hab : a ≤ b) :
    (a - r) * b ≤ (b - r) * a := by
  by_cases har : r ≤ a
  · have hbr : r ≤ b := har.trans hab
    have h1 : (a - r) * b + r * b = a * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel har]
    have h2 : (b - r) * a + r * a = a * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hbr, mul_comm]
    have h3 : r * a ≤ r * b := Nat.mul_le_mul_left r hab
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul]
    exact Nat.zero_le _

private lemma descFactorial_mul_pow_le {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    a.descFactorial r * b ^ r ≤ b.descFactorial r * a ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (a - r) * a.descFactorial r * (b ^ r * b)
        = (a.descFactorial r * b ^ r) * ((a - r) * b) := by ring
      _ ≤ (b.descFactorial r * a ^ r) * ((b - r) * a) :=
          Nat.mul_le_mul ih (sub_mul_le_sub_mul hab)
      _ = (b - r) * b.descFactorial r * (a ^ r * a) := by ring

private lemma choose_mul_pow_le {a b : ℕ} (hab : a ≤ b) (r : ℕ) :
    a.choose r * b ^ r ≤ b.choose r * a ^ r := by
  have h := descFactorial_mul_pow_le hab r
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos r)

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r :=
  calc n.choose r
      ≤ r.factorial * n.choose r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

private lemma six_mul_choose_three (n : ℕ) :
    6 * n.choose 3 = (n - 2) * ((n - 1) * n) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  rw [hf3] at hdesc
  simpa [Nat.descFactorial_succ] using hdesc.symm

private lemma cube_le_eight_mul_choose_three {N : ℕ} (hN : 12 ≤ N) :
    N ^ 3 ≤ 8 * N.choose 3 := by
  have h6 := six_mul_choose_three N
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 12 := ⟨N - 12, by omega⟩
  have hsub1 : d + 12 - 1 = d + 11 := by omega
  have hsub2 : d + 12 - 2 = d + 10 := by omega
  rw [hsub1, hsub2] at h6
  have hid : 8 * ((d + 10) * ((d + 11) * (d + 12))) =
      6 * (d + 12) ^ 3 + 2 * (d + 12) * (d ^ 2 + 12 * d + 8) := by ring
  have hmul : 6 * (d + 12) ^ 3 ≤ 8 * (6 * (d + 12).choose 3) := by
    rw [h6, hid]
    omega
  omega

private lemma card_powersetCard_filter_subset_le {α : Type*} [DecidableEq α]
    (U L : Finset α) (s : ℕ) (hLU : L ⊆ U) :
    #((U.powersetCard s).filter (fun W ↦ L ⊆ W)) ≤ (#U - #L).choose (s - #L) := by
  rw [← card_sdiff_of_subset hLU, ← card_powersetCard]
  refine card_le_card_of_injOn (fun W ↦ W \ L) (fun W hW ↦ ?_) (fun W₁ hW₁ W₂ hW₂ heq ↦ ?_)
  · rw [mem_coe, mem_filter, mem_powersetCard] at hW
    rw [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hW.1.1 Subset.rfl, by rw [card_sdiff_of_subset hW.2, hW.1.2]⟩
  · dsimp only at heq
    rw [mem_coe, mem_filter] at hW₁ hW₂
    calc W₁ = W₁ \ L ∪ L := (sdiff_union_of_subset hW₁.2).symm
      _ = W₂ \ L ∪ L := by rw [heq]
      _ = W₂ := sdiff_union_of_subset hW₂.2

/-! ### Step 1: Simple `3`-uniform hypergraphs and dense `(deg cond)` -/

private def mk3Graph (N : ℕ) (E : Finset (Finset (Fin N))) :
    MultiHypergraph (Fin N) (Finset (Fin N)) where
  verts := univ
  edges := E
  inc e := if e ∈ E then e else ∅
  inc_subset_verts _ _ := subset_univ _
  inc_eq_empty_of_notMem _ h := ite_eq_right_iff.mpr fun hmem ↦ False.elim (h hmem)

private lemma mk3Graph_edges_mem_card {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3) {e : Finset (Fin N)} (he : e ∈ E) :
    (mk3Graph N E).inc e = e ∧ #e = 3 :=
  ⟨ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot he), (mem_powersetCard.mp (hE he)).2⟩

private lemma mk3Graph_isUniform {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3) :
    (mk3Graph N E).IsUniform 3 := by
  rw [MultiHypergraph.isUniform_iff]
  intro e he
  obtain ⟨hinc, hcard⟩ := mk3Graph_edges_mem_card hE he
  rw [hinc, hcard]

private lemma mk3Graph_isPartiteBounded {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3) :
    IsPartiteBounded (mk3Graph N E) (fun _ : Fin 1 ↦ univ) (topProfile 1 3) := by
  rw [isPartiteBounded_iff, isPartite_def]
  refine ⟨⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij, by ext x; simp [mk3Graph]⟩,
    fun e he i ↦ ?_⟩
  obtain ⟨hinc, hcard⟩ := mk3Graph_edges_mem_card hE he
  rw [Subsingleton.elim i 0, topProfile_apply_of_eq rfl, hinc, inter_univ, hcard]

private lemma mk3Graph_codegree_le {N : ℕ} {E : Finset (Finset (Fin N))}
    (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3) (L : Finset (Fin N)) :
    codegree (mk3Graph N E) L ≤ N ^ (3 - #L) := by
  rw [codegree_def]
  have hsub : (mk3Graph N E).edges.filter (fun e ↦ L ⊆ (mk3Graph N E).inc e) ⊆
      ((univ : Finset (Fin N)).powersetCard 3).filter (fun e ↦ L ⊆ e) := by
    intro e he
    rw [mem_filter] at he ⊢
    have heE : e ∈ E := he.1
    exact ⟨hE heE, by simpa [mk3Graph, heE] using he.2⟩
  calc #((mk3Graph N E).edges.filter (fun e ↦ L ⊆ (mk3Graph N E).inc e))
      ≤ #(((univ : Finset (Fin N)).powersetCard 3).filter (fun e ↦ L ⊆ e)) := card_le_card hsub
    _ ≤ (#(univ : Finset (Fin N)) - #L).choose (3 - #L) :=
        card_powersetCard_filter_subset_le univ L 3 (subset_univ L)
    _ = (N - #L).choose (3 - #L) := by simp
    _ ≤ N.choose (3 - #L) := Nat.choose_le_choose (3 - #L) (Nat.sub_le N #L)
    _ ≤ N ^ (3 - #L) := choose_le_pow N (3 - #L)

private lemma mk3Graph_deg_cond {N : ℕ} (hN : 12 ≤ N) {E : Finset (Finset (Fin N))}
    (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3) (hdense : N.choose 3 ≤ 2 * #E) :
    E.Nonempty ∧
      ∀ y : Fin 1 → ℕ, (∀ i : Fin 1, y i ≤ topProfile 1 3 i) →
        (maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y : ℝ) ≤
          (16 : ℝ) *
            (∏ i : Fin 1, partWeight (fun _ : Fin 1 ↦ (univ : Finset (Fin N))) N i ^ y i)⁻¹ *
            (1 : ℝ) ^ (((∑ i : Fin 1, y i) : ℤ) - 1) * (#(mk3Graph N E).edges : ℝ) *
            (if ∃ hr : 0 < 1, 0 < y ⟨0, Nat.sub_lt hr Nat.one_pos⟩ then (N : ℝ) / (N : ℝ)
             else 1) := by
  have hN3_le : N ^ 3 ≤ 16 * #E := by
    have hcube := cube_le_eight_mul_choose_three hN
    omega
  have hE_pos : 0 < #E := by
    have : 0 < N ^ 3 := by positivity
    omega
  refine ⟨card_pos.mp hE_pos, fun y hy ↦ ?_⟩
  have hy0 : y 0 ≤ 3 := by
    simpa [topProfile_apply_of_eq (r := 1) (r₀ := 3) (i := 0) rfl] using hy 0
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hif : (if ∃ hr : 0 < 1, 0 < y ⟨0, Nat.sub_lt hr Nat.one_pos⟩ then (N : ℝ) / (N : ℝ)
      else 1) = 1 := by
    split_ifs <;> simp [hN_ne]
  have huniv1 : (univ : Finset (Fin 1)) = {0} := rfl
  have hprod : (∏ i : Fin 1, partWeight (fun _ : Fin 1 ↦ (univ : Finset (Fin N))) N i ^ y i) =
      (N : ℝ) ^ y 0 := by
    rw [huniv1, prod_singleton, partWeight_of_eq _ N rfl]
  rw [hprod, one_zpow, mul_one, hif, mul_one]
  have hnat : maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y * N ^ y 0 ≤ 16 * #E := by
    by_cases hyz : y 0 = 0
    · have hy_eq : y = 0 := funext fun i ↦ by rw [Subsingleton.elim i 0, hyz]; rfl
      rw [hyz, hy_eq, pow_zero, mul_one, maxCodegree_zero]
      change #E ≤ 16 * #E
      omega
    · have hmax : maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y ≤ N ^ (3 - y 0) := by
        rw [maxCodegree_le_iff]
        intro L _ hLy
        have hLcard : #L = y 0 := by simpa using hLy 0
        rw [← hLcard]
        exact mk3Graph_codegree_le hE L
      calc maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y * N ^ y 0
          ≤ N ^ (3 - y 0) * N ^ y 0 := Nat.mul_le_mul_right _ hmax
        _ = N ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hy0]
        _ ≤ 16 * #E := hN3_le
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ y 0 := by positivity
  have hreal : (maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y : ℝ) * (N : ℝ) ^ y 0 ≤
      (16 : ℝ) * (#(mk3Graph N E).edges : ℝ) := by
    change _ ≤ (16 : ℝ) * (#E : ℝ)
    exact_mod_cast hnat
  calc (maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y : ℝ)
      = ((maxCodegree (mk3Graph N E) (fun _ : Fin 1 ↦ univ) y : ℝ) * (N : ℝ) ^ y 0) *
          ((N : ℝ) ^ y 0)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one]
    _ ≤ ((16 : ℝ) * (#(mk3Graph N E).edges : ℝ)) * ((N : ℝ) ^ y 0)⁻¹ :=
        mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hpow_pos.le)
    _ = (16 : ℝ) * ((N : ℝ) ^ y 0)⁻¹ * (#(mk3Graph N E).edges : ℝ) := by ring

private lemma card_powerset_le_two_mul_dense {α : Type*} (Ω : Finset α) :
    2 ^ #Ω ≤ 2 * #(Ω.powerset.filter (fun E ↦ #Ω ≤ 2 * #E)) := by
  classical
  set dense := Ω.powerset.filter (fun E ↦ #Ω ≤ 2 * #E)
  have hcov : Ω.powerset ⊆ dense ∪ dense.image (fun F ↦ Ω \ F) := by
    intro E hE
    rw [mem_union]
    have hsub : E ⊆ Ω := mem_powerset.mp hE
    have hsum : #(Ω \ E) + #E = #Ω := card_sdiff_add_card_eq_card hsub
    by_cases hle : #Ω ≤ 2 * #E
    · exact Or.inl (mem_filter.mpr ⟨hE, hle⟩)
    · right
      rw [mem_image]
      exact ⟨Ω \ E, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by omega⟩,
        Finset.sdiff_sdiff_eq_self hsub⟩
  calc 2 ^ #Ω
      = #Ω.powerset := (card_powerset Ω).symm
    _ ≤ #(dense ∪ dense.image (fun F ↦ Ω \ F)) := card_le_card hcov
    _ ≤ #dense + #(dense.image (fun F ↦ Ω \ F)) := card_union_le _ _
    _ ≤ #dense + #dense := Nat.add_le_add_left card_image_le _
    _ = 2 * #dense := by ring

/-! ### Step 2: Reduction from `(𝒮, f, g)` to a forbidden-set profile -/

private lemma exists_profile_of_container {N k : ℕ} (hN : N = k * 2 ^ 25)
    {E : Finset (Finset (Fin N))} (hE : E ⊆ (univ : Finset (Fin N)).powersetCard 3)
    {𝒮 : Finset (Fin 1 → Finset (Fin N))}
    {f : (Fin 1 → Finset (Fin N)) → (Fin 1 → Finset (Fin N))}
    {g : Finset (Fin N) → (Fin 1 → Finset (Fin N))}
    (hS_card : ∀ S ∈ 𝒮, #(S 0) ≤ 1)
    (hg_mem : ∀ I ∈ indepSetsLastBounded (mk3Graph N E) (fun _ : Fin 1 ↦ univ) N, g I ∈ 𝒮)
    (hcov : ∀ I ∈ indepSetsLastBounded (mk3Graph N E) (fun _ : Fin 1 ↦ univ) N,
      I ∩ univ ⊆ f (g I) 0)
    (hshrink : ∀ S ∈ 𝒮,
      (#(f S 0) : ℝ) ≤
        (#(univ : Finset (Fin N)) : ℝ) -
          ((2 : ℝ)⁻¹ ^ ((3 + 1 - 1) * (2 * 3 + 1)) * (16 : ℝ)⁻¹) * (N : ℝ))
    (hsig_sub : ∀ I ∈ indepSetsLastBounded (mk3Graph N E) (fun _ : Fin 1 ↦ univ) N,
      g I 0 ⊆ I ∩ univ) :
    ∃ (B₀ : Finset (Fin N)) (B₁ : Fin N → Finset (Fin N)),
      k ≤ #B₀ ∧ (∀ u : Fin N, k ≤ #(B₁ u)) ∧
      ∀ W : Finset (Fin N), (W ∩ B₀).Nonempty → (∀ u ∈ W, (W ∩ B₁ u).Nonempty) →
        (E ∩ W.powersetCard 3).Nonempty := by
  classical
  have hk_le_N : k ≤ N := by omega
  have hcomp_card : ∀ S ∈ 𝒮, k ≤ #(univ \ f S 0) := by
    intro S hS
    have hshr := hshrink S hS
    have hdelta : ((2 : ℝ)⁻¹ ^ ((3 + 1 - 1) * (2 * 3 + 1)) * (16 : ℝ)⁻¹) * (N : ℝ) = (k : ℝ) := by
      rw [hN, Nat.cast_mul]
      norm_num
      ring
    rw [card_univ, Fintype.card_fin, hdelta] at hshr
    have hf_le : #(f S 0) ≤ N - k := by
      have : (#(f S 0) : ℝ) ≤ ((N - k : ℕ) : ℝ) := by
        rwa [Nat.cast_sub hk_le_N]
      exact_mod_cast this
    have hsdiff : #(univ \ f S 0) = N - #(f S 0) := by
      simpa using card_sdiff_of_subset (subset_univ (f S 0))
    omega
  let sEmpty : Fin 1 → Finset (Fin N) := fun _ ↦ ∅
  let sSing : Fin N → Fin 1 → Finset (Fin N) := fun u _ ↦ {u}
  let B₀ : Finset (Fin N) := if sEmpty ∈ 𝒮 then univ \ f sEmpty 0 else univ
  let B₁ : Fin N → Finset (Fin N) := fun u ↦ if sSing u ∈ 𝒮 then univ \ f (sSing u) 0 else univ
  have hB₀ : k ≤ #B₀ := by
    dsimp only [B₀]
    split_ifs with hmem
    · exact hcomp_card sEmpty hmem
    · simpa using hk_le_N
  have hB₁ : ∀ u : Fin N, k ≤ #(B₁ u) := by
    intro u
    dsimp only [B₁]
    split_ifs with hmem
    · exact hcomp_card (sSing u) hmem
    · simpa using hk_le_N
  refine ⟨B₀, B₁, hB₀, hB₁, fun W hW₀ hW₁ ↦ ?_⟩
  by_contra hno_edge
  rw [not_nonempty_iff_eq_empty] at hno_edge
  have hW_indep : W ∈ indepSetsLastBounded (mk3Graph N E) (fun _ : Fin 1 ↦ univ) N := by
    rw [mem_indepSetsLastBounded_iff, isIndepSet_iff]
    refine ⟨⟨subset_univ W, fun e he hsub ↦ ?_⟩, fun _ ↦ by simp⟩
    obtain ⟨hinc, hcard⟩ := mk3Graph_edges_mem_card hE he
    rw [hinc] at hsub
    have he_mem : e ∈ E ∩ W.powersetCard 3 :=
      mem_inter.mpr ⟨he, mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
    exact notMem_empty e (hno_edge ▸ he_mem)
  have hgW_mem : g W ∈ 𝒮 := hg_mem W hW_indep
  have hW_sub : W ⊆ f (g W) 0 := by simpa using hcov W hW_indep
  have hgW_sub : g W 0 ⊆ W := by simpa using hsig_sub W hW_indep
  have hgW_card : #(g W 0) ≤ 1 := hS_card (g W) hgW_mem
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgW_card with hc0 | hc1
  · have hg0 : g W 0 = ∅ := card_eq_zero.mp hc0
    have hg_eq : g W = sEmpty := funext fun i ↦ by rw [Subsingleton.elim i 0, hg0]
    obtain ⟨v, hv⟩ := hW₀
    rw [mem_inter] at hv
    have hB₀_eq : B₀ = univ \ f (g W) 0 := by simp [B₀, ← hg_eq, hgW_mem]
    rw [hB₀_eq, mem_sdiff] at hv
    exact hv.2.2 (hW_sub hv.1)
  · obtain ⟨u, hu⟩ := card_eq_one.mp hc1
    have huW : u ∈ W := hgW_sub (hu ▸ mem_singleton_self u)
    have hg_eq : g W = sSing u := funext fun i ↦ by rw [Subsingleton.elim i 0, hu]
    obtain ⟨v, hv⟩ := hW₁ u huW
    rw [mem_inter] at hv
    have hB₁_eq : B₁ u = univ \ f (g W) 0 := by simp [B₁, ← hg_eq, hgW_mem]
    rw [hB₁_eq, mem_sdiff] at hv
    exact hv.2.2 (hW_sub hv.1)

/-! ### Step 3: Good `m₀`-subsets and maximal `3`-edge-disjoint packing -/

private def goodSets {N : ℕ} (m₀ : ℕ) (B₀ : Finset (Fin N)) (B₁ : Fin N → Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  ((univ : Finset (Fin N)).powersetCard m₀).filter fun W ↦
    (W ∩ B₀).Nonempty ∧ ∀ u ∈ W, (W ∩ B₁ u).Nonempty

private lemma exists_counterexample_params :
    ∃ M m₀ B k N : ℕ,
      2 ≤ M ∧ 3 ≤ m₀ ∧ m₀ = (M - 1) * 34 + 1 ∧ 4 * m₀ ≤ 2 ^ 34 ∧
      1 ≤ B ∧ B = m₀.choose 3 ∧ k = 64 * B ^ 2 * 2 ^ B ∧
      k ≤ N ∧ m₀ ≤ N ∧ 12 ≤ N ∧ (N - k) * M ≤ (N - 1) * (M - 1) ∧ N = k * 2 ^ 25 := by
  obtain ⟨M, m₀, hM_eq, hm₀_eq⟩ :
      ∃ M m₀ : ℕ, M = 2 ^ 26 ∧ m₀ = (M - 1) * 34 + 1 := ⟨_, _, rfl, rfl⟩
  have hM2 : 2 ≤ M := by omega
  have hm5 : 5 ≤ m₀ := by omega
  have h4m : 4 * m₀ ≤ 2 ^ 34 := by omega
  obtain ⟨B, k, N, hB, hk, hN⟩ :
      ∃ B k N : ℕ, B = m₀.choose 3 ∧ k = 64 * B ^ 2 * 2 ^ B ∧ N = k * 2 ^ 25 :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hmB : m₀ ≤ B := by
    have h6 := six_mul_choose_three m₀
    rw [← hB] at h6
    obtain ⟨d, hd⟩ : ∃ d, m₀ = d + 5 := ⟨m₀ - 5, by omega⟩
    rw [hd] at h6 ⊢
    have hid : (d + 5 - 2) * ((d + 5 - 1) * (d + 5)) =
        6 * (d + 5) + (d ^ 2 + 7 * d + 6) * (d + 5) := by
      have : d + 5 - 1 = d + 4 := by omega
      have : d + 5 - 2 = d + 3 := by omega
      rw [‹d + 5 - 1 = d + 4›, ‹d + 5 - 2 = d + 3›]; ring
    rw [hid] at h6; omega
  have h1B : 1 ≤ B := le_trans (by omega) hmB
  have h2B : 2 ≤ 2 ^ B := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) h1B)
  have hBk : B ≤ k := by rw [hk]; nlinarith
  have h128k : 128 ≤ k := by have : 1 ≤ B ^ 2 := (by nlinarith); rw [hk]; nlinarith
  have hkN : k ≤ N := by omega
  have hratio : (N - k) * M ≤ (N - 1) * (M - 1) := by rw [hM_eq, hN]; omega
  exact ⟨M, m₀, B, k, N, hM2, by omega, hm₀_eq, h4m, h1B, hB, hk, hkN,
    hmB.trans (hBk.trans hkN), by omega, hratio, hN⟩

private lemma four_mul_bad_sing_le {M m₀ k N : ℕ}
    (hM2 : 2 ≤ M) (hm₀ : m₀ = (M - 1) * 34 + 1) (h4m : 4 * m₀ ≤ 2 ^ 34)
    (hk1 : 1 ≤ k) (hN2 : 2 ≤ N) (hratio : (N - k) * M ≤ (N - 1) * (M - 1)) :
    4 * (N * (N - k).choose (m₀ - 1)) ≤ N.choose m₀ := by
  have hm1 : 1 ≤ m₀ := by omega
  have hnk : N - k ≤ N - 1 := Nat.sub_le_sub_left hk1 N
  have hchoose := choose_mul_pow_le hnk (m₀ - 1)
  have hid : N.choose m₀ * m₀ = N * (N - 1).choose (m₀ - 1) := by
    simpa [Nat.choose_one_right] using Nat.choose_mul (n := N) (k := m₀) (s := 1) hm1
  have hpow_ratio : (N - k) ^ (m₀ - 1) * M ^ (m₀ - 1) ≤
      (N - 1) ^ (m₀ - 1) * (M - 1) ^ (m₀ - 1) := by
    calc (N - k) ^ (m₀ - 1) * M ^ (m₀ - 1)
        = ((N - k) * M) ^ (m₀ - 1) := (mul_pow _ _ _).symm
      _ ≤ ((N - 1) * (M - 1)) ^ (m₀ - 1) := Nat.pow_le_pow_left hratio (m₀ - 1)
      _ = (N - 1) ^ (m₀ - 1) * (M - 1) ^ (m₀ - 1) := mul_pow _ _ _
  have hexp : 4 * m₀ * (M - 1) ^ (m₀ - 1) ≤ M ^ (m₀ - 1) := by
    have hstep := pow_two_mul_pred_pow_le M 34 hM2
    have hsub : m₀ - 1 = (M - 1) * 34 := by omega
    rw [hsub]
    exact (Nat.mul_le_mul_right _ h4m).trans hstep
  have hpos : 0 < m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1) := by
    have hn1 : 0 < N - 1 := by omega
    positivity
  have hmul : (4 * (N * (N - k).choose (m₀ - 1))) *
      (m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1)) ≤
      N.choose m₀ * (m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1)) := by
    calc (4 * (N * (N - k).choose (m₀ - 1))) *
          (m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1))
        = 4 * m₀ * N * ((N - k).choose (m₀ - 1) * (N - 1) ^ (m₀ - 1)) * M ^ (m₀ - 1) := by
          ring
      _ ≤ 4 * m₀ * N * ((N - 1).choose (m₀ - 1) * (N - k) ^ (m₀ - 1)) * M ^ (m₀ - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose)
      _ = (N * (N - 1).choose (m₀ - 1)) * (4 * m₀) *
            ((N - k) ^ (m₀ - 1) * M ^ (m₀ - 1)) := by ring
      _ = (N.choose m₀ * m₀) * (4 * m₀) *
            ((N - k) ^ (m₀ - 1) * M ^ (m₀ - 1)) := by rw [← hid]
      _ ≤ (N.choose m₀ * m₀) * (4 * m₀) *
            ((N - 1) ^ (m₀ - 1) * (M - 1) ^ (m₀ - 1)) :=
          Nat.mul_le_mul_left _ hpow_ratio
      _ = N.choose m₀ * m₀ * (N - 1) ^ (m₀ - 1) * (4 * m₀ * (M - 1) ^ (m₀ - 1)) := by ring
      _ ≤ N.choose m₀ * m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1) :=
          Nat.mul_le_mul_left _ hexp
      _ = N.choose m₀ * (m₀ * (N - 1) ^ (m₀ - 1) * M ^ (m₀ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma four_mul_bad_empty_le {M m₀ k N : ℕ}
    (hM2 : 2 ≤ M) (hm₀ : m₀ = (M - 1) * 34 + 1) (h4m : 4 * m₀ ≤ 2 ^ 34)
    (hk1 : 1 ≤ k) (hN2 : 2 ≤ N) (hratio : (N - k) * M ≤ (N - 1) * (M - 1)) :
    4 * (N - k).choose m₀ ≤ N.choose m₀ := by
  have hm1 : 1 ≤ m₀ := by omega
  have hid : (N - k).choose m₀ * m₀ = (N - k) * (N - k - 1).choose (m₀ - 1) := by
    simpa [Nat.choose_one_right] using Nat.choose_mul (n := N - k) (k := m₀) (s := 1) hm1
  have hle : (N - k).choose m₀ ≤ N * (N - k).choose (m₀ - 1) :=
    calc (N - k).choose m₀
        ≤ (N - k).choose m₀ * m₀ := Nat.le_mul_of_pos_right _ hm1
      _ = (N - k) * (N - k - 1).choose (m₀ - 1) := hid
      _ ≤ N * (N - k).choose (m₀ - 1) :=
          Nat.mul_le_mul (Nat.sub_le N k) (Nat.choose_le_choose (m₀ - 1) (Nat.sub_le _ _))
  exact (Nat.mul_le_mul_left 4 hle).trans (four_mul_bad_sing_le hM2 hm₀ h4m hk1 hN2 hratio)

private lemma choose_m₀_le_two_mul_card_goodSets {M m₀ k N : ℕ}
    (hM2 : 2 ≤ M) (hm₀ : m₀ = (M - 1) * 34 + 1) (h4m : 4 * m₀ ≤ 2 ^ 34)
    (hk1 : 1 ≤ k) (hN2 : 2 ≤ N) (hratio : (N - k) * M ≤ (N - 1) * (M - 1))
    {B₀ : Finset (Fin N)} {B₁ : Fin N → Finset (Fin N)}
    (hB₀ : k ≤ #B₀) (hB₁ : ∀ u : Fin N, k ≤ #(B₁ u)) :
    N.choose m₀ ≤ 2 * #(goodSets m₀ B₀ B₁) := by
  classical
  set allSub := (univ : Finset (Fin N)).powersetCard m₀
  let bad0 := allSub.filter (fun W ↦ W ∩ B₀ = ∅)
  let bad1 := univ.biUnion (fun u : Fin N ↦ allSub.filter (fun W ↦ u ∈ W ∧ W ∩ B₁ u = ∅))
  have hcov_all : allSub ⊆ goodSets m₀ B₀ B₁ ∪ (bad0 ∪ bad1) := by
    intro W hW
    rw [mem_union, mem_union]
    by_cases hgood : (W ∩ B₀).Nonempty ∧ ∀ u ∈ W, (W ∩ B₁ u).Nonempty
    · exact Or.inl (mem_filter.mpr ⟨hW, hgood⟩)
    · right
      by_cases h0 : (W ∩ B₀).Nonempty
      · right
        have hnot : ¬ ∀ u ∈ W, (W ∩ B₁ u).Nonempty := fun hall ↦ hgood ⟨h0, hall⟩
        push Not at hnot
        obtain ⟨u, huW, hu_empty⟩ := hnot
        exact mem_biUnion.mpr ⟨u, mem_univ u, mem_filter.mpr ⟨hW, huW, hu_empty⟩⟩
      · rw [not_nonempty_iff_eq_empty] at h0
        exact Or.inl (mem_filter.mpr ⟨hW, h0⟩)
  have hbad0 : #bad0 ≤ (N - k).choose m₀ := by
    have hsub0 : bad0 ⊆ (univ \ B₀).powersetCard m₀ := by
      intro W hW
      rw [mem_filter, mem_powersetCard] at hW
      rw [mem_powersetCard]
      exact ⟨subset_sdiff.mpr ⟨subset_univ W, disjoint_iff_inter_eq_empty.mpr hW.2⟩, hW.1.2⟩
    have hc : #(univ \ B₀) ≤ N - k := by
      have hs : #(univ \ B₀) = N - #B₀ := by
        simpa using card_sdiff_of_subset (subset_univ B₀)
      omega
    exact (card_le_card hsub0).trans ((card_powersetCard _ _).trans_le
      (Nat.choose_le_choose m₀ hc))
  have hbad1_each : ∀ u : Fin N,
      #(allSub.filter (fun W ↦ u ∈ W ∧ W ∩ B₁ u = ∅)) ≤ (N - k).choose (m₀ - 1) := by
    intro u
    have hinj : #(allSub.filter (fun W ↦ u ∈ W ∧ W ∩ B₁ u = ∅)) ≤
        #((univ \ B₁ u).powersetCard (m₀ - 1)) := by
      refine card_le_card_of_injOn (fun W ↦ W.erase u) (fun W hW ↦ ?_)
        (fun W₁ hW₁ W₂ hW₂ heq ↦ ?_)
      · rw [mem_coe, mem_filter, mem_powersetCard] at hW
        rw [mem_coe, mem_powersetCard]
        refine ⟨fun x hx ↦ ?_, by rw [card_erase_of_mem hW.2.1, hW.1.2]⟩
        rw [mem_erase] at hx
        rw [mem_sdiff]
        exact ⟨mem_univ x, fun hxB ↦ notMem_empty x (hW.2.2 ▸ mem_inter.mpr ⟨hx.2, hxB⟩)⟩
      · dsimp only at heq
        rw [mem_coe, mem_filter] at hW₁ hW₂
        calc W₁ = insert u (W₁.erase u) := (insert_erase hW₁.2.1).symm
          _ = insert u (W₂.erase u) := by rw [heq]
          _ = W₂ := insert_erase hW₂.2.1
    have hc : #(univ \ B₁ u) ≤ N - k := by
      have hs : #(univ \ B₁ u) = N - #(B₁ u) := by
        simpa using card_sdiff_of_subset (subset_univ (B₁ u))
      have hku : k ≤ #(B₁ u) := hB₁ u
      omega
    exact hinj.trans ((card_powersetCard _ _).trans_le
      (Nat.choose_le_choose (m₀ - 1) hc))
  have hbad1 : #bad1 ≤ N * (N - k).choose (m₀ - 1) := by
    calc #bad1
        ≤ ∑ u : Fin N, #(allSub.filter (fun W ↦ u ∈ W ∧ W ∩ B₁ u = ∅)) := card_biUnion_le
      _ ≤ ∑ _u : Fin N, (N - k).choose (m₀ - 1) := sum_le_sum fun u _ ↦ hbad1_each u
      _ = N * (N - k).choose (m₀ - 1) := by simp
  have hall_le : N.choose m₀ ≤ #(goodSets m₀ B₀ B₁) + (#bad0 + #bad1) := by
    have hcard_all : #allSub = N.choose m₀ := by simp [allSub]
    calc N.choose m₀
        = #allSub := hcard_all.symm
      _ ≤ #(goodSets m₀ B₀ B₁ ∪ (bad0 ∪ bad1)) := card_le_card hcov_all
      _ ≤ #(goodSets m₀ B₀ B₁) + #(bad0 ∪ bad1) := card_union_le _ _
      _ ≤ #(goodSets m₀ B₀ B₁) + (#bad0 + #bad1) := Nat.add_le_add_left (card_union_le _ _) _
  have h4a := four_mul_bad_empty_le hM2 hm₀ h4m hk1 hN2 hratio
  have h4b := four_mul_bad_sing_le hM2 hm₀ h4m hk1 hN2 hratio
  have h4_bad : 4 * (#bad0 + #bad1) ≤ 2 * N.choose m₀ := by
    calc 4 * (#bad0 + #bad1)
        = 4 * #bad0 + 4 * #bad1 := by ring
      _ ≤ 4 * (N - k).choose m₀ + 4 * (N * (N - k).choose (m₀ - 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 4 hbad0) (Nat.mul_le_mul_left 4 hbad1)
      _ ≤ N.choose m₀ + N.choose m₀ := Nat.add_le_add h4a h4b
      _ = 2 * N.choose m₀ := by ring
  omega

private lemma exists_disjoint_packing_goodSets {M m₀ B k N : ℕ}
    (hM2 : 2 ≤ M) (hm3 : 3 ≤ m₀) (hm₀ : m₀ = (M - 1) * 34 + 1) (h4m : 4 * m₀ ≤ 2 ^ 34)
    (hB : B = m₀.choose 3) (hk1 : 1 ≤ k) (hB_pos : 1 ≤ B)
    (hmN : m₀ ≤ N) (hN2 : 2 ≤ N) (hratio : (N - k) * M ≤ (N - 1) * (M - 1))
    {B₀ : Finset (Fin N)} {B₁ : Fin N → Finset (Fin N)}
    (hB₀ : k ≤ #B₀) (hB₁ : ∀ u : Fin N, k ≤ #(B₁ u)) :
    ∃ pack : Finset (Finset (Fin N)),
      pack ⊆ goodSets m₀ B₀ B₁ ∧
      (pack : Set (Finset (Fin N))).Pairwise
        (fun W₁ W₂ ↦ Disjoint (W₁.powersetCard 3) (W₂.powersetCard 3)) ∧
      N.choose 3 ≤ 2 * B ^ 2 * #pack := by
  classical
  set good := goodSets m₀ B₀ B₁
  let isDisj : Finset (Finset (Fin N)) → Prop := fun pack ↦
    (pack : Set (Finset (Fin N))).Pairwise
      (fun W₁ W₂ ↦ Disjoint (W₁.powersetCard 3) (W₂.powersetCard 3))
  let packings := good.powerset.filter isDisj
  have hempty_mem : ∅ ∈ packings :=
    mem_filter.mpr ⟨empty_mem_powerset good, by simp [isDisj]⟩
  obtain ⟨pack, hpack_mem, hpack_max⟩ := exists_max_image packings card ⟨∅, hempty_mem⟩
  rw [mem_filter, mem_powerset] at hpack_mem
  obtain ⟨hpack_sub, hpack_disj⟩ := hpack_mem
  set triples := pack.biUnion (fun W' ↦ W'.powersetCard 3)
  set allSub := (univ : Finset (Fin N)).powersetCard m₀
  have hgood_sub : good ⊆ allSub := filter_subset _ _
  have hhit : ∀ W ∈ good, (W.powersetCard 3 ∩ triples).Nonempty := by
    intro W hW
    by_cases hWpack : W ∈ pack
    · have hWcard : #W = m₀ := (mem_powersetCard.mp (hgood_sub hW)).2
      have hpos : 0 < #(W.powersetCard 3) := by
        rw [card_powersetCard, hWcard, ← hB]
        exact hB_pos
      obtain ⟨T, hT⟩ := card_pos.mp hpos
      exact ⟨T, mem_inter.mpr ⟨hT, mem_biUnion.mpr ⟨W, hWpack, hT⟩⟩⟩
    · by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      have hdisj_all : ∀ W' ∈ pack, Disjoint (W.powersetCard 3) (W'.powersetCard 3) := by
        intro W' hW'
        have hsubT : W'.powersetCard 3 ⊆ triples := subset_biUnion_of_mem _ hW'
        exact Disjoint.mono_right hsubT (disjoint_iff_inter_eq_empty.mpr hno)
      have hins_disj : isDisj (insert W pack) := by
        dsimp only [isDisj]
        rw [coe_insert]
        exact hpack_disj.insert fun W' hW' _ ↦
          ⟨hdisj_all W' hW', (hdisj_all W' hW').symm⟩
      have hins_mem : insert W pack ∈ packings :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hW hpack_sub), hins_disj⟩
      have hle := hpack_max (insert W pack) hins_mem
      rw [card_insert_of_notMem hWpack] at hle
      omega
  have hcov : good ⊆ triples.biUnion (fun T ↦ allSub.filter (fun W ↦ T ⊆ W)) := by
    intro W hW
    obtain ⟨T, hT⟩ := hhit W hW
    rw [mem_inter, mem_powersetCard] at hT
    exact mem_biUnion.mpr ⟨T, hT.2, mem_filter.mpr ⟨hgood_sub hW, hT.1.1⟩⟩
  have hT_ext : ∀ T ∈ triples, #(allSub.filter (fun W ↦ T ⊆ W)) ≤ (N - 3).choose (m₀ - 3) := by
    intro T hT
    rw [mem_biUnion] at hT
    obtain ⟨W', _, hTW'⟩ := hT
    have hTcard : #T = 3 := (mem_powersetCard.mp hTW').2
    simpa [allSub, hTcard] using
      card_powersetCard_filter_subset_le (univ : Finset (Fin N)) T m₀ (subset_univ T)
  have htriples_card : #triples ≤ #pack * B := by
    calc #triples
        ≤ ∑ W' ∈ pack, #(W'.powersetCard 3) := card_biUnion_le
      _ = ∑ _W' ∈ pack, B := by
          refine sum_congr rfl fun W' hW' ↦ ?_
          have hW'card : #W' = m₀ := (mem_powersetCard.mp (hgood_sub (hpack_sub hW'))).2
          rw [card_powersetCard, hW'card, hB]
      _ = #pack * B := by simp
  have hgood_le : #good ≤ #pack * B * (N - 3).choose (m₀ - 3) := by
    calc #good
        ≤ #(triples.biUnion (fun T ↦ allSub.filter (fun W ↦ T ⊆ W))) := card_le_card hcov
      _ ≤ ∑ T ∈ triples, #(allSub.filter (fun W ↦ T ⊆ W)) := card_biUnion_le
      _ ≤ ∑ _T ∈ triples, (N - 3).choose (m₀ - 3) := sum_le_sum fun T hT ↦ hT_ext T hT
      _ = #triples * (N - 3).choose (m₀ - 3) := by simp
      _ ≤ (#pack * B) * (N - 3).choose (m₀ - 3) := Nat.mul_le_mul_right _ htriples_card
  have hid : N.choose m₀ * B = N.choose 3 * (N - 3).choose (m₀ - 3) := by
    rw [hB]
    exact Nat.choose_mul (n := N) (k := m₀) (s := 3) hm3
  have hgood_lb := choose_m₀_le_two_mul_card_goodSets hM2 hm₀ h4m hk1 hN2 hratio hB₀ hB₁
  have hmul : N.choose 3 * (N - 3).choose (m₀ - 3) ≤
      (2 * B ^ 2 * #pack) * (N - 3).choose (m₀ - 3) := by
    calc N.choose 3 * (N - 3).choose (m₀ - 3)
        = N.choose m₀ * B := hid.symm
      _ ≤ (2 * #good) * B := Nat.mul_le_mul_right _ hgood_lb
      _ ≤ (2 * (#pack * B * (N - 3).choose (m₀ - 3))) * B :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hgood_le)
      _ = (2 * B ^ 2 * #pack) * (N - 3).choose (m₀ - 3) := by ring
  have hchoose_pos : 0 < (N - 3).choose (m₀ - 3) :=
    Nat.choose_pos (Nat.sub_le_sub_right hmN 3)
  exact ⟨pack, hpack_sub, hpack_disj, Nat.le_of_mul_le_mul_right hmul hchoose_pos⟩

/-! ### Step 4: Counting `3`-graphs hitting pairwise disjoint blocks -/

private lemma card_powerset_hitting_disjoint_le {ι α : Type*} [DecidableEq α]
    (pack : Finset ι) (D : ι → Finset α) (U : Finset α) (B : ℕ)
    (hdisj : (pack : Set ι).Pairwise (fun x y ↦ Disjoint (D x) (D y)))
    (hD : ∀ x ∈ pack, D x ⊆ U ∧ #(D x) = B) :
    B * #pack ≤ #U ∧
      #(U.powerset.filter (fun E ↦ ∀ x ∈ pack, (E ∩ D x).Nonempty)) ≤
        (2 ^ B - 1) ^ #pack * 2 ^ (#U - B * #pack) := by
  classical
  induction pack using Finset.induction_on generalizing U with
  | empty =>
    simp
  | @insert x₀ pack hx₀ ih =>
    have hx₀U : D x₀ ⊆ U := (hD x₀ (mem_insert_self x₀ pack)).1
    have hx₀B : #(D x₀) = B := (hD x₀ (mem_insert_self x₀ pack)).2
    have hdisj' : (pack : Set ι).Pairwise (fun x y ↦ Disjoint (D x) (D y)) :=
      hdisj.mono (coe_subset.mpr (subset_insert x₀ pack))
    have hdisj_x₀ : ∀ x ∈ pack, Disjoint (D x₀) (D x) := fun x hx ↦
      hdisj (mem_insert_self x₀ pack) (mem_insert_of_mem hx) (fun heq ↦ hx₀ (heq ▸ hx))
    have hD' : ∀ x ∈ pack, D x ⊆ U \ D x₀ ∧ #(D x) = B := fun x hx ↦
      ⟨subset_sdiff.mpr ⟨(hD x (mem_insert_of_mem hx)).1, (hdisj_x₀ x hx).symm⟩,
        (hD x (mem_insert_of_mem hx)).2⟩
    obtain ⟨hBU', hcard'⟩ := ih (U \ D x₀) hdisj' hD'
    have hcard_sdiff : #(U \ D x₀) = #U - B := by
      rw [card_sdiff_of_subset hx₀U, hx₀B]
    rw [hcard_sdiff] at hBU' hcard'
    have hBU_le : B ≤ #U := hx₀B ▸ card_le_card hx₀U
    have hB_ins : B * #(insert x₀ pack) ≤ #U := by
      rw [card_insert_of_notMem hx₀, mul_add, mul_one]
      omega
    refine ⟨hB_ins, ?_⟩
    let F₁ := (D x₀).powerset.erase ∅
    let F₂ := (U \ D x₀).powerset.filter (fun E' ↦ ∀ x ∈ pack, (E' ∩ D x).Nonempty)
    have hF₁_card : #F₁ = 2 ^ B - 1 := by
      rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, hx₀B]
    have hinj : #(U.powerset.filter (fun E ↦ ∀ x ∈ insert x₀ pack, (E ∩ D x).Nonempty)) ≤
        #(F₁ ×ˢ F₂) := by
      refine card_le_card_of_injOn (fun E ↦ (E ∩ D x₀, E \ D x₀))
        (fun E hE ↦ ?_) (fun E₁ _ E₂ _ heq ↦ ?_)
      · rw [mem_coe, mem_filter, mem_powerset] at hE
        rw [mem_coe, mem_product]
        refine ⟨mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (hE.2 x₀ (mem_insert_self x₀ pack)),
          mem_powerset.mpr inter_subset_right⟩,
          mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hE.1 Subset.rfl), fun x hx ↦ ?_⟩⟩
        obtain ⟨v, hv⟩ := hE.2 x (mem_insert_of_mem hx)
        rw [mem_inter] at hv
        exact ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv.1,
          disjoint_left.mp (hdisj_x₀ x hx).symm hv.2⟩, hv.2⟩⟩
      · dsimp only at heq
        have h1 := Prod.mk.inj heq
        have hsplit : ∀ E : Finset α, E ∩ D x₀ ∪ E \ D x₀ = E := fun E ↦ by
          ext a; simp only [mem_union, mem_inter, mem_sdiff]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun haE ↦ if haD : a ∈ D x₀ then Or.inl ⟨haE, haD⟩ else Or.inr ⟨haE, haD⟩⟩
        calc E₁ = E₁ ∩ D x₀ ∪ E₁ \ D x₀ := (hsplit E₁).symm
          _ = E₂ ∩ D x₀ ∪ E₂ \ D x₀ := by rw [h1.1, h1.2]
          _ = E₂ := hsplit E₂
    have hsub_eq : #U - B - B * #pack = #U - B * #(insert x₀ pack) := by
      rw [card_insert_of_notMem hx₀, Nat.sub_sub, mul_add, mul_one, add_comm]
    rw [hsub_eq] at hcard'
    calc #(U.powerset.filter (fun E ↦ ∀ x ∈ insert x₀ pack, (E ∩ D x).Nonempty))
        ≤ #(F₁ ×ˢ F₂) := hinj
      _ = #F₁ * #F₂ := card_product F₁ F₂
      _ ≤ (2 ^ B - 1) * ((2 ^ B - 1) ^ #pack * 2 ^ (#U - B * #(insert x₀ pack))) := by
          rw [hF₁_card]
          exact Nat.mul_le_mul_left _ hcard'
      _ = (2 ^ B - 1) ^ #(insert x₀ pack) * 2 ^ (#U - B * #(insert x₀ pack)) := by
          rw [card_insert_of_notMem hx₀, pow_succ]
          ring

/-! ### Main counterexample theorem -/

/-- For `r = 1`, `r₀ = 3`, and `b = 1`, there exist `N ≥ 1` and a nonempty simple `3`-uniform
hypergraph `H` on `Fin N` satisfying all hypotheses of the multipartite container theorem
(including the codegree condition at `y = 0`), for which no signature family `𝒮` with `#(S 0) ≤ 1`
for all `S ∈ 𝒮` and functions `(f, g)` satisfy the container covering, shrinkage, and signature
containment conclusions. -/
theorem not_thm_container_last_sig_le_b :
    ∃ (N : ℕ) (H : MultiHypergraph (Fin N) (Finset (Fin N))),
      let parts : Fin 1 → Finset (Fin N) := fun _ ↦ univ
      let R : ℝ := 16
      let m : ℕ := N
      let b : ℕ := 1
      let q : ℕ := N
      let δ : ℝ := (2 : ℝ)⁻¹ ^ ((3 + 1 - 1) * (2 * 3 + 1)) * R⁻¹
      0 < R ∧ 1 ≤ b ∧ 1 ≤ q ∧ b ≤ m ∧ q ≤ m ∧
        H.verts = univ ∧
        H.edges.Nonempty ∧
        (∀ e ∈ H.edges, H.inc e = e ∧ #e = 3) ∧
        H.IsUniform 3 ∧
        IsPartiteBounded H parts (topProfile 1 3) ∧
        (∀ y : Fin 1 → ℕ, (∀ i : Fin 1, y i ≤ topProfile 1 3 i) →
          (maxCodegree H parts y : ℝ) ≤
            R * (∏ i : Fin 1, partWeight parts m i ^ y i)⁻¹ *
              (b : ℝ) ^ (((∑ i : Fin 1, y i) : ℤ) - 1) * (#H.edges : ℝ) *
              (if ∃ hr : 0 < 1, 0 < y ⟨0, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / (q : ℝ)
               else 1)) ∧
        ¬ ∃ (𝒮 : Finset (Fin 1 → Finset (Fin N)))
            (f : (Fin 1 → Finset (Fin N)) → (Fin 1 → Finset (Fin N)))
            (g : Finset (Fin N) → (Fin 1 → Finset (Fin N))),
            (∀ S ∈ 𝒮, #(S 0) ≤ b) ∧
            (∀ I ∈ indepSetsLastBounded H parts m, g I ∈ 𝒮) ∧
            (∀ I ∈ indepSetsLastBounded H parts m, I ∩ parts 0 ⊆ f (g I) 0) ∧
            (∀ S ∈ 𝒮, (#(f S 0) : ℝ) ≤ (#(parts 0) : ℝ) - δ * (q : ℝ)) ∧
            (∀ I ∈ indepSetsLastBounded H parts m, g I 0 ⊆ I ∩ parts 0) := by
  classical
  obtain ⟨M, m₀, B, k, N, hM2, hm3, hm₀, h4m, hB1, hB, hk, hkN, hmN, hN12, hratio, hN⟩ :=
    exists_counterexample_params
  have hk1 : 1 ≤ k := by omega
  have hN2 : 2 ≤ N := by omega
  set Ω : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard 3
  set K := #Ω
  have hK_eq : K = N.choose 3 := by simp [K, Ω]
  set denseGraphs := Ω.powerset.filter (fun E ↦ K ≤ 2 * #E)
  let Profile := Finset (Fin N) × (Fin N → Finset (Fin N))
  let validProfiles : Finset Profile :=
    univ.filter (fun p ↦ k ≤ #p.1 ∧ ∀ u : Fin N, k ≤ #(p.2 u))
  let coveredBy : Profile → Finset (Finset (Finset (Fin N))) := fun p ↦
    Ω.powerset.filter (fun E ↦ ∀ W ∈ goodSets m₀ p.1 p.2, (E ∩ W.powersetCard 3).Nonempty)
  have h2B : 2 ≤ 2 ^ B :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
  let S := N + N * N + 2
  have hcov_bound : ∀ p ∈ validProfiles, 2 ^ S * #(coveredBy p) ≤ 2 ^ K := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨_, hp1, hp2⟩ := hp
    obtain ⟨pack, hpack_sub, hpack_disj, hpack_card⟩ :=
      exists_disjoint_packing_goodSets hM2 hm3 hm₀ h4m hB hk1 hB1 hmN hN2 hratio hp1 hp2
    have hD_in : ∀ W ∈ pack, W.powersetCard 3 ⊆ Ω ∧ #(W.powersetCard 3) = B := by
      intro W hW
      have hW_mem : W ∈ (univ : Finset (Fin N)).powersetCard m₀ :=
        (mem_filter.mp (hpack_sub hW)).1
      have hW_card : #W = m₀ := (mem_powersetCard.mp hW_mem).2
      refine ⟨fun T hT ↦ mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hT).2⟩, ?_⟩
      rw [card_powersetCard, hW_card, hB]
    obtain ⟨hBpack_le_K, hhit_le⟩ :=
      card_powerset_hitting_disjoint_le pack (fun W ↦ W.powersetCard 3) Ω B hpack_disj hD_in
    have hcov_le : #(coveredBy p) ≤ (2 ^ B - 1) ^ #pack * 2 ^ (K - B * #pack) := by
      have hhit_le' : #(Ω.powerset.filter (fun E ↦ ∀ W ∈ pack, (E ∩ W.powersetCard 3).Nonempty)) ≤
          (2 ^ B - 1) ^ #pack * 2 ^ (K - B * #pack) := by convert hhit_le
      refine le_trans (card_le_card fun E hE ↦ ?_) hhit_le'
      rw [mem_filter] at hE ⊢
      exact ⟨hE.1, fun W hW ↦ hE.2 W (hpack_sub hW)⟩
    have hS_le_pack : (2 ^ B - 1) * S ≤ #pack := by
      have hN3_le_16 : N ^ 3 ≤ 16 * B ^ 2 * #pack := by
        have hcube := cube_le_eight_mul_choose_three hN12
        rw [← hK_eq] at hcube hpack_card
        nlinarith
      have hS_le_4 : S ≤ 4 * N ^ 2 := by
        dsimp only [S]
        nlinarith
      have hmul : 16 * B ^ 2 * ((2 ^ B - 1) * S) ≤ 16 * B ^ 2 * #pack := by
        calc 16 * B ^ 2 * ((2 ^ B - 1) * S)
            ≤ 16 * B ^ 2 * (2 ^ B * (4 * N ^ 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hS_le_4)
          _ = (64 * B ^ 2 * 2 ^ B) * N ^ 2 := by ring
          _ = k * N ^ 2 := by rw [← hk]
          _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hkN
          _ = N ^ 3 := by ring
          _ ≤ 16 * B ^ 2 * #pack := hN3_le_16
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hpow_shrink : 2 ^ S * (2 ^ B - 1) ^ #pack ≤ 2 ^ (B * #pack) := by
      set rem := #pack - (2 ^ B - 1) * S
      have hpack_split : #pack = (2 ^ B - 1) * S + rem := (Nat.add_sub_of_le hS_le_pack).symm
      have hstep := pow_two_mul_pred_pow_le (2 ^ B) S h2B
      calc 2 ^ S * (2 ^ B - 1) ^ #pack
          = (2 ^ S * (2 ^ B - 1) ^ ((2 ^ B - 1) * S)) * (2 ^ B - 1) ^ rem := by
            rw [hpack_split, pow_add (2 ^ B - 1), mul_assoc]
        _ ≤ (2 ^ B) ^ ((2 ^ B - 1) * S) * (2 ^ B) ^ rem :=
            Nat.mul_le_mul hstep (Nat.pow_le_pow_left (Nat.sub_le _ _) rem)
        _ = (2 ^ B) ^ #pack := by rw [← pow_add (2 ^ B), ← hpack_split]
        _ = 2 ^ (B * #pack) := (pow_mul 2 B #pack).symm
    calc 2 ^ S * #(coveredBy p)
        ≤ 2 ^ S * ((2 ^ B - 1) ^ #pack * 2 ^ (K - B * #pack)) := Nat.mul_le_mul_left _ hcov_le
      _ = (2 ^ S * (2 ^ B - 1) ^ #pack) * 2 ^ (K - B * #pack) := by ring
      _ ≤ 2 ^ (B * #pack) * 2 ^ (K - B * #pack) := Nat.mul_le_mul_right _ hpow_shrink
      _ = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hBpack_le_K]
  have hcard_prof : #validProfiles ≤ 2 ^ (N + N * N) := by
    calc #validProfiles
        ≤ #(univ : Finset Profile) := card_le_card (subset_univ _)
      _ = Fintype.card Profile := card_univ
      _ = 2 ^ N * (2 ^ N) ^ N := by
          simp [Profile, Fintype.card_prod, Fintype.card_finset]
      _ = 2 ^ (N + N * N) := by rw [← pow_mul, ← pow_add]
  have hunion_lt : #(validProfiles.biUnion coveredBy) < #denseGraphs := by
    have hsum_mul : 2 ^ S * #(validProfiles.biUnion coveredBy) ≤
        2 ^ (N + N * N) * 2 ^ K := by
      calc 2 ^ S * #(validProfiles.biUnion coveredBy)
          ≤ 2 ^ S * ∑ p ∈ validProfiles, #(coveredBy p) :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ p ∈ validProfiles, 2 ^ S * #(coveredBy p) := mul_sum _ _ _
        _ ≤ ∑ _p ∈ validProfiles, 2 ^ K := sum_le_sum fun p hp ↦ hcov_bound p hp
        _ = #validProfiles * 2 ^ K := by simp
        _ ≤ 2 ^ (N + N * N) * 2 ^ K := Nat.mul_le_mul_right _ hcard_prof
    have h2S : 2 ^ S = 2 ^ (N + N * N) * 4 := by
      dsimp only [S]
      rw [pow_add]
      norm_num
    rw [h2S, mul_assoc] at hsum_mul
    have h4_le_2K : 4 * #(validProfiles.biUnion coveredBy) ≤ 2 ^ K :=
      Nat.le_of_mul_le_mul_left hsum_mul (by positivity)
    have h2K_dense : 2 ^ K ≤ 2 * #denseGraphs := card_powerset_le_two_mul_dense Ω
    have hK_pos : 1 ≤ K := by
      rw [hK_eq]
      exact Nat.choose_pos (by omega)
    have h2_le_2K : 2 ≤ 2 ^ K :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK_pos
    omega
  have hnot_sub : ¬ (denseGraphs ⊆ validProfiles.biUnion coveredBy) :=
    fun hsub ↦ (card_le_card hsub).not_gt hunion_lt
  obtain ⟨E, hE_dense, hE_uncov⟩ := not_subset.mp hnot_sub
  rw [mem_filter, mem_powerset] at hE_dense
  obtain ⟨hE_sub, hE_card⟩ := hE_dense
  rw [hK_eq] at hE_card
  obtain ⟨hE_ne, hdeg⟩ := mk3Graph_deg_cond hN12 hE_sub hE_card
  refine ⟨N, mk3Graph N E, ?_⟩
  dsimp only
  refine ⟨by norm_num, le_rfl, by omega, by omega, le_rfl, rfl, hE_ne,
    fun e he ↦ mk3Graph_edges_mem_card hE_sub he, mk3Graph_isUniform hE_sub,
    mk3Graph_isPartiteBounded hE_sub, fun y hy ↦ by simpa using hdeg y hy, ?_⟩
  rintro ⟨𝒮, f, g, hS_card, hg_mem, hcov, hshrink, hsig_sub⟩
  obtain ⟨B₀, B₁, hB₀, hB₁, hhit⟩ :=
    exists_profile_of_container hN hE_sub hS_card hg_mem hcov hshrink hsig_sub
  refine hE_uncov (mem_biUnion.mpr ⟨(B₀, B₁), mem_filter.mpr ⟨mem_univ _, hB₀, hB₁⟩, ?_⟩)
  rw [mem_filter]
  exact ⟨mem_powerset.mpr hE_sub, fun W hW ↦
    hhit W (mem_filter.mp hW).2.1 (mem_filter.mp hW).2.2⟩

end Papers.arxiv_2108_06253
