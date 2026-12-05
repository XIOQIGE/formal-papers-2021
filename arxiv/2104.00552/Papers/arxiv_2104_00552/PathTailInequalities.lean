module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Anaelle Hertz, Hadrien Mélot,
   "Using Graph Theory to Derive Inequalities for the Bell Numbers", arXiv:2104.00552,
   https://arxiv.org/abs/2104.00552. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2104_00552.Tadpole

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_00552.Basic

/-!
# Path and Tail-Triangle Bell Inequalities for `arXiv:2104.00552`

This module formalizes the first half of Section 3 of Hertz–Hertz–Mélot (*Using Graph Theory to
Derive Inequalities for the Bell Numbers*, `arXiv:2104.00552`): the path-versus-isolated-vertex
inequality $\mathcal{A}(P_n \oplus_g (p + 1) K_1) < \mathcal{A}(P_{n + 1} \oplus_g p K_1)$,
Corollary `cor:9`, its $p = 0$ and $p = 1$ specializations together with Alzer's Dobiński series
identity for $B_{n - 1} B_{n + 1} - B_n^2$, Theorem `thm:10` comparing
$\mathcal{A}(H_{3, n - 3} \oplus_g p K_1)$ with $\mathcal{A}(P_{n + 1} \oplus_g p K_1)$, and its
binomial Bell-number corollary and $p = 0$ example.

## Main declarations

* `Papers.arxiv_2104_00552.avgColorCount_pathGraph_sum_bot_succ_right_lt`:
  $\mathcal{A}(P_n \oplus_g (p + 1) K_1) < \mathcal{A}(P_{n + 1} \oplus_g p K_1)$ for $n \ge 1$.
* `Papers.arxiv_2104_00552.cor_nine`: binomial Bell-number inequality from `cor:9`.
* `Papers.arxiv_2104_00552.bell_sq_lt_bell_mul_bell`,
  `Papers.arxiv_2104_00552.alzer_bell_log_convexity_identity`,
  `Papers.arxiv_2104_00552.cor_nine_p_one`,
  `Papers.arxiv_2104_00552.bell_mul_bell_add_lt`: strict log-convexity of $B_n$, Alzer's
  identity ($n \ge 2$), the exact $p = 1$ specialization of `cor:9`, and the $p = 1$ example.
* `Papers.arxiv_2104_00552.thm_ten`, `Papers.arxiv_2104_00552.cor_ten`,
  `Papers.arxiv_2104_00552.cor_ten_p_zero`: Theorem `thm:10`, its binomial Bell corollary, and
  the $p = 0$ inequality $B_n (B_n - B_{n - 1}) < B_{n + 1} (B_{n - 1} - B_{n - 2})$.

## Source correspondence

* Section 3 (unlabelled theorem, `L301`): `avgColorCount_pathGraph_sum_bot_succ_right_lt`.
* `cor:9`: `cor_nine`.
* Section 3 (`Examples`, `L323`–`L342`): `bell_sq_lt_bell_mul_bell`,
  `alzer_bell_log_convexity_identity`, `cor_nine_p_one`, `bell_mul_bell_add_lt`.
* `thm:10`: `thm_ten`.
* Section 3 (corollary after `thm:10` and `p = 0` example, `L417`–`L428`): `cor_ten`,
  `cor_ten_p_zero`.

## Formalization Notes

* Section 3 (`Examples`, `L337`–`L341`) states that `cor:9` at $p = 1$ specializes to
  $(B_n + B_{n+1} + B_{n+2})(B_n + B_{n+1}) < (B_{n-1} + B_n + B_{n+1})(B_{n+1} + B_{n+2})$,
  omitting the binomial factor $\binom{2}{1} = 2$ on the middle terms `B_{n+1}` and `B_n`
  (`cor_nine_p_one`); both inequalities remain valid and `bell_mul_bell_add_lt` follows from
  strict log-convexity (see `Errata`).
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2104_00552

section PathVsIsolated

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

private def isoPathAttachLast {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 1)))) ⊔
        SimpleGraph.edge (.inl ⟨n - 1, by omega⟩) (.inr (Fin.last p))) ≃g
      SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p)) where
  toFun := fun
    | .inl a => .inl a.castSucc
    | .inr j => if h : j = Fin.last p then .inl (Fin.last n)
        else .inr ⟨j.val, by
          have hj := j.isLt
          have hv : j.val ≠ p := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last p).symm))
          omega⟩
  invFun := fun
    | .inl a => if h : a = Fin.last n then .inr (Fin.last p)
        else .inl ⟨a.val, by
          have ha := a.isLt
          have hv : a.val ≠ n := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last n).symm))
          omega⟩
    | .inr k => .inr k.castSucc
  left_inv := by
    rintro (a | j)
    · have hne : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
      simp [hne]
    · by_cases hj : j = Fin.last p
      · subst hj; simp
      · simp [hj]
  right_inv := by
    rintro (a | k)
    · by_cases ha : a = Fin.last n
      · subst ha; simp
      · simp [ha]
    · have hne : k.castSucc ≠ Fin.last p := (Fin.castSucc_lt_last k).ne
      simp [hne]
  map_rel_iff' {x y} := by
    rcases x with a | j₁ <;> rcases y with b | j₂
    · simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj]
    · by_cases hj : j₂ = Fin.last p
      · subst hj
        have ha := a.isLt
        dsimp
        simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.ext_iff]
        omega
      · simp [hj, SimpleGraph.edge_adj]
    · by_cases hj : j₁ = Fin.last p
      · subst hj
        have hb := b.isLt
        dsimp
        simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.ext_iff]
        omega
      · simp [hj, SimpleGraph.edge_adj]
    · by_cases h1 : j₁ = Fin.last p <;> by_cases h2 : j₂ = Fin.last p
      · subst h1 h2; simp
      · simp [h1, h2, SimpleGraph.edge_adj]
      · simp [h1, h2, SimpleGraph.edge_adj]
      · simp [h1, h2, SimpleGraph.edge_adj]

private def isoPathMergeLast {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 1)))).mergeVertices
        (.inl ⟨n - 1, by omega⟩) (.inr (Fin.last p)) ≃g
      SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p)) where
  toFun := fun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr j, hj⟩ => .inr ⟨j.val, by
        have hlt := j.isLt
        have hne : j ≠ Fin.last p := fun h ↦ hj (congrArg Sum.inr h)
        have hv : j.val ≠ p := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last p).symm))
        omega⟩
  invFun := fun
    | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
    | .inr k => ⟨.inr k.castSucc, fun h ↦ (Fin.castSucc_lt_last k).ne (Sum.inr.inj h)⟩
  left_inv := by
    rintro ⟨a | j, _⟩
    · rfl
    · apply Subtype.ext; apply congrArg Sum.inr; exact Fin.ext rfl
  right_inv := by
    rintro (a | k)
    · rfl
    · apply congrArg Sum.inr; exact Fin.ext rfl
  map_rel_iff' {x y} := by
    let u₀ : Fin n := ⟨n - 1, by omega⟩
    have hne : (Sum.inl u₀ : Fin n ⊕ Fin (p + 1)) ≠ Sum.inr (Fin.last p) := Sum.inl_ne_inr
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · by_cases hau : a = u₀ <;> by_cases hbu : b = u₀
      · subst hau hbu; simp
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl u₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hau),
          SimpleGraph.mergeVertices_adj_left hne (fun h ↦ hbu (Sum.inl.inj h))]
        simp
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl u₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbu),
          SimpleGraph.mergeVertices_adj_right hne (fun h ↦ hau (Sum.inl.inj h))]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne (fun h ↦ hau (Sum.inl.inj h))
            (fun h ↦ hbu (Sum.inl.inj h))]
        simp
    · by_cases hau : a = u₀
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl u₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hau),
          SimpleGraph.mergeVertices_adj_left hne Sum.inr_ne_inl]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne (fun h ↦ hau (Sum.inl.inj h)) Sum.inr_ne_inl]
        simp
    · by_cases hbu : b = u₀
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last p)}) = ⟨Sum.inl u₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbu),
          SimpleGraph.mergeVertices_adj_right hne Sum.inr_ne_inl]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl (fun h ↦ hbu (Sum.inl.inj h))]
        simp
    · rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp

/-- Unlabelled theorem in Section 3 (`arXiv:2104.00552`): for all $n \ge 1$ and $p \ge 0$,
$\mathcal{A}(P_n \oplus_g (p + 1) K_1) < \mathcal{A}(P_{n + 1} \oplus_g p K_1)$. -/
theorem avgColorCount_pathGraph_sum_bot_succ_right_lt {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 1)))).avgColorCount <
      (SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p))).avgColorCount := by
  let G := SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 1)))
  let u : Fin n ⊕ Fin (p + 1) := .inl ⟨n - 1, by omega⟩
  let v : Fin n ⊕ Fin (p + 1) := .inr (Fin.last p)
  have hB := graphicalBell_nonedge_deletion_contraction G (u := u) (v := v)
    Sum.inl_ne_inr (by simp [G, u, v])
  have hT := graphicalTwoBell_nonedge_deletion_contraction G (u := u) (v := v)
    Sum.inl_ne_inr (by simp [G, u, v])
  rw [(isoPathAttachLast hn p).graphicalBell_eq, (isoPathMergeLast hn p).graphicalBell_eq] at hB
  rw [(isoPathAttachLast hn p).graphicalTwoBell_eq,
    (isoPathMergeLast hn p).graphicalTwoBell_eq] at hT
  have hlt := avgColorCount_pathGraph_sum_lt_succ n (⊥ : SimpleGraph (Fin p))
  exact prop_seven (𝕜 := ℚ) (r := 1) le_rfl (α := fun _ ↦ 1) (fun _ ↦ by norm_num)
    (by simpa using congrArg (Nat.cast : ℕ → ℚ) hB)
    (by simpa using congrArg (Nat.cast : ℕ → ℚ) hT)
    (fun _ ↦ hlt)

/-- Corollary `cor:9` (`arXiv:2104.00552`): for $n \ge 1$ and $p \ge 0$,
$\left(\sum_{i=0}^{p+1}\binom{p+1}{i} B_{n+i}\right)
\left(\sum_{i=0}^{p}\binom{p}{i} B_{n+i}\right) <
\left(\sum_{i=0}^{p+1}\binom{p+1}{i} B_{n+i-1}\right)
\left(\sum_{i=0}^{p}\binom{p}{i} B_{n+i+1}\right)$. -/
theorem cor_nine {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (∑ i ∈ Finset.range (p + 2), (p + 1).choose i * (n + i).bell) *
        (∑ i ∈ Finset.range (p + 1), p.choose i * (n + i).bell) <
      (∑ i ∈ Finset.range (p + 2), (p + 1).choose i * (n + i - 1).bell) *
        (∑ i ∈ Finset.range (p + 1), p.choose i * (n + i + 1).bell) := by
  have hlt := avgColorCount_pathGraph_sum_bot_succ_right_lt hn p
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff,
    SimpleGraph.graphicalTwoBell_pathGraph_sum_bot hn,
    SimpleGraph.graphicalBell_pathGraph_sum_bot (by omega : 1 ≤ n + 1),
    SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (by omega : 1 ≤ n + 1),
    SimpleGraph.graphicalBell_pathGraph_sum_bot hn,
    Nat.card_fin, Nat.card_fin] at hlt
  have hnorm1 :
      ∑ i ∈ Finset.range (p + 1), p.choose i * (n + 1 + i - 1).bell =
        ∑ i ∈ Finset.range (p + 1), p.choose i * (n + i).bell :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show n + 1 + i - 1 = n + i by omega]
  have hnorm2 :
      ∑ i ∈ Finset.range (p + 1), p.choose i * (n + 1 + i).bell =
        ∑ i ∈ Finset.range (p + 1), p.choose i * (n + i + 1).bell :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show n + 1 + i = n + i + 1 by omega]
  rw [hnorm1, hnorm2, show p + 1 + 1 = p + 2 by omega] at hlt
  conv_rhs at hlt => rw [mul_comm]
  exact hlt

/-- Strict log-convexity of the Bell numbers ($p = 0$ case of `cor:9`):
$B_n^2 < B_{n - 1} B_{n + 1}$ for all $n \ge 1$. -/
theorem bell_sq_lt_bell_mul_bell {n : ℕ} (hn : 1 ≤ n) :
    n.bell ^ 2 < (n - 1).bell * (n + 1).bell := by
  have h := cor_nine hn 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, one_mul, add_zero, Nat.add_sub_cancel] at h
  nlinarith

private lemma summable_pow_div_factorial (m : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ m / (k ! : ℝ) :=
  (hasSum_bell_div_factorial m).summable

private lemma hasSum_bell_mul_bell_range (a b : ℕ) :
    HasSum
      (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((j : ℝ) ^ a / (j ! : ℝ)) * (((k - j : ℕ) : ℝ) ^ b / ((k - j)! : ℝ)))
      ((Real.exp 1) ^ 2 * ((a.bell : ℝ) * (b.bell : ℝ))) := by
  have ha := summable_pow_div_factorial a
  have hb := summable_pow_div_factorial b
  have han : Summable fun k : ℕ ↦ ‖(k : ℝ) ^ a / (k ! : ℝ)‖ :=
    ha.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hbn : Summable fun k : ℕ ↦ ‖(k : ℝ) ^ b / (k ! : ℝ)‖ :=
    hb.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hs := hasSum_sum_range_mul_of_summable_norm han hbn
  have hprod : (∑' k : ℕ, (k : ℝ) ^ a / (k ! : ℝ)) * (∑' k : ℕ, (k : ℝ) ^ b / (k ! : ℝ)) =
      (Real.exp 1) ^ 2 * ((a.bell : ℝ) * (b.bell : ℝ)) := by
    rw [(hasSum_bell_div_factorial a).tsum_eq, (hasSum_bell_div_factorial b).tsum_eq]
    ring
  rwa [hprod] at hs

private lemma sum_range_symm_bell_terms {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
        ((j : ℝ) ^ (n - 1) / (j ! : ℝ)) *
          (((k - j : ℕ) : ℝ) ^ (n + 1) / ((k - j)! : ℝ))) +
      (∑ j ∈ Finset.range (k + 1),
        ((j : ℝ) ^ (n + 1) / (j ! : ℝ)) *
          (((k - j : ℕ) : ℝ) ^ (n - 1) / ((k - j)! : ℝ))) -
      2 * (∑ j ∈ Finset.range (k + 1),
        ((j : ℝ) ^ n / (j ! : ℝ)) * (((k - j : ℕ) : ℝ) ^ n / ((k - j)! : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        (j : ℝ) ^ (n - 1) * ((k - j : ℕ) : ℝ) ^ (n - 1) /
          ((j ! : ℝ) * ((k - j)! : ℝ)) * ((k : ℝ) - 2 * (j : ℝ)) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by omega]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((j : ℝ) ^ (m + 1) / (j ! : ℝ)) * (((k - j : ℕ) : ℝ) ^ (m + 3) / ((k - j)! : ℝ)) +
        ((j : ℝ) ^ (m + 3) / (j ! : ℝ)) * (((k - j : ℕ) : ℝ) ^ (m + 1) / ((k - j)! : ℝ)) -
        2 * (((j : ℝ) ^ (m + 2) / (j ! : ℝ)) *
          (((k - j : ℕ) : ℝ) ^ (m + 2) / ((k - j)! : ℝ))) =
      (j : ℝ) ^ (m + 1) * ((k - j : ℕ) : ℝ) ^ (m + 1) /
        ((j ! : ℝ) * ((k - j)! : ℝ)) * ((k : ℝ) - 2 * (j : ℝ)) ^ 2 := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hjk]
    rw [show m + 3 = (m + 2) + 1 by omega, show m + 2 = (m + 1) + 1 by omega]
    simp only [pow_succ]
    have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hkj_ne : (((k - j)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - j))
    rw [hcast]
    field_simp [hj_ne, hkj_ne]
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjnot ↦ ?_
  · rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.2 (by omega)
  · have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hjnot
    have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rcases hjnot with h0 | hk
    · have hj0 : j = 0 := by omega
      subst hj0
      simp [zero_pow hm0]
    · have hkj0 : k - j = 0 := by omega
      rw [hkj0]
      simp [zero_pow hm0]

/-- Alzer's Dobiński series identity (`arXiv:2104.00552`, Examples after `cor:9`): for $n \ge 2$,
$B_{n-1} B_{n+1} - B_n^2 = \frac{1}{2e^2} \sum_{k=2}^{\infty} \sum_{j=1}^{k-1}
\frac{j^{n-1}(k-j)^{n-1}}{j!(k-j)!}(k - 2j)^2$. -/
theorem alzer_bell_log_convexity_identity {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1).bell : ℝ) * ((n + 1).bell : ℝ) - (n.bell : ℝ) ^ 2 =
      (1 / (2 * Real.exp 1 ^ 2)) *
        ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (k - 1),
          (j : ℝ) ^ (n - 1) * ((k - j : ℕ) : ℝ) ^ (n - 1) /
            ((j ! : ℝ) * ((k - j)! : ℝ)) * ((k : ℝ) - 2 * (j : ℝ)) ^ 2 := by
  have h1 := hasSum_bell_mul_bell_range (n - 1) (n + 1)
  have h2 := hasSum_bell_mul_bell_range (n + 1) (n - 1)
  have h3 := (hasSum_bell_mul_bell_range n n).mul_left 2
  have hcomb := ((h1.add h2).sub h3).congr_fun fun k ↦ (sum_range_symm_bell_terms hn k).symm
  have htsum := hcomb.tsum_eq
  have hlim :
      Real.exp 1 ^ 2 * (((n - 1).bell : ℝ) * ((n + 1).bell : ℝ)) +
          Real.exp 1 ^ 2 * (((n + 1).bell : ℝ) * ((n - 1).bell : ℝ)) -
          2 * (Real.exp 1 ^ 2 * ((n.bell : ℝ) * (n.bell : ℝ))) =
        2 * Real.exp 1 ^ 2 *
          (((n - 1).bell : ℝ) * ((n + 1).bell : ℝ) - (n.bell : ℝ) ^ 2) := by
    ring
  rw [hlim] at htsum
  have hexp : 2 * Real.exp 1 ^ 2 ≠ 0 := by positivity
  rw [htsum]
  field_simp [hexp]

private lemma bell_pos (m : ℕ) : 0 < m.bell := by
  simpa [graphicalBell_bot_fin] using (⊥ : SimpleGraph (Fin m)).graphicalBell_pos

/-- Exact $p = 1$ specialization of `cor:9` (`arXiv:2104.00552`): for $n \ge 1$,
$(B_n + 2 B_{n+1} + B_{n+2})(B_n + B_{n+1}) < (B_{n-1} + 2 B_n + B_{n+1})(B_{n+1} + B_{n+2})$
and equivalently $(B_n + B_{n+1})^2 < (B_{n-1} + B_n)(B_{n+1} + B_{n+2})$. -/
theorem cor_nine_p_one {n : ℕ} (hn : 1 ≤ n) :
    (n.bell + 2 * (n + 1).bell + (n + 2).bell) * (n.bell + (n + 1).bell) <
        ((n - 1).bell + 2 * n.bell + (n + 1).bell) * ((n + 1).bell + (n + 2).bell) ∧
      (n.bell + (n + 1).bell) ^ 2 < ((n - 1).bell + n.bell) * ((n + 1).bell + (n + 2).bell) := by
  have h := cor_nine hn 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num [Nat.choose_zero_right, Nat.choose_self] at h
  rw [show n + 1 + 1 = n + 2 by omega] at h
  refine ⟨h, by nlinarith⟩

/-- Second example after `cor:9` (`arXiv:2104.00552`, L337–L341): for $n \ge 1$,
$(B_n + B_{n+1} + B_{n+2})(B_n + B_{n+1}) < (B_{n-1} + B_n + B_{n+1})(B_{n+1} + B_{n+2})$
and equivalently $B_n (B_n + B_{n+1}) < B_{n-1} (B_{n+1} + B_{n+2})$. -/
theorem bell_mul_bell_add_lt {n : ℕ} (hn : 1 ≤ n) :
    (n.bell + (n + 1).bell + (n + 2).bell) * (n.bell + (n + 1).bell) <
        ((n - 1).bell + n.bell + (n + 1).bell) * ((n + 1).bell + (n + 2).bell) ∧
      n.bell * (n.bell + (n + 1).bell) < (n - 1).bell * ((n + 1).bell + (n + 2).bell) := by
  have h1 : n.bell ^ 2 < (n - 1).bell * (n + 1).bell := bell_sq_lt_bell_mul_bell hn
  have h2 : (n + 1).bell ^ 2 < n.bell * (n + 2).bell := by
    simpa [Nat.add_sub_cancel] using bell_sq_lt_bell_mul_bell (by omega : 1 ≤ n + 1)
  have hmul : n.bell * (n.bell * (n + 1).bell) < n.bell * ((n - 1).bell * (n + 2).bell) := by
    have ha : n.bell ^ 2 * (n + 1).bell < (n - 1).bell * (n + 1).bell ^ 2 := by nlinarith
    have hb : (n - 1).bell * (n + 1).bell ^ 2 < (n - 1).bell * (n.bell * (n + 2).bell) :=
      Nat.mul_lt_mul_of_pos_left h2 (bell_pos (n - 1))
    nlinarith
  have hcross : n.bell * (n + 1).bell < (n - 1).bell * (n + 2).bell :=
    Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨by nlinarith, by nlinarith⟩

end PathVsIsolated

section TailTriangleVsPath

/-- Theorem `thm:10` (`arXiv:2104.00552`): for all $n \ge 4$ and finite $W$ (representing
$p K_1$), $\mathcal{A}(H_{3, n - 3} \oplus_g p K_1) < \mathcal{A}(P_{n + 1} \oplus_g p K_1)$. -/
theorem thm_ten {W : Type*} [Finite W] {n : ℕ} (hn : 4 ≤ n) :
    (tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  have he : tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph W) ≃g
      SimpleGraph.tailTriangleGraph n ⊕g (⊥ : SimpleGraph W) := by
    have e := isoSumCongr (isoTadpoleThree (n - 3))
      (SimpleGraph.Iso.refl (G := (⊥ : SimpleGraph W)))
    rwa [show 3 + (n - 3) = n by omega] at e
  rw [he.avgColorCount_eq]
  simpa using SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt_pathGraph_sum_bot
    (W := W) (n := n + 1) (by omega)

private lemma bell_mono {m n : ℕ} (h : m ≤ n) : m.bell ≤ n.bell := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [Nat.bell_succ]
    have h0 : 0 ∈ Finset.Iic k := Finset.mem_Iic.2 (Nat.zero_le k)
    have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (k.choose x * (k - x).bell)) h0
    simpa [Nat.choose_zero_right] using hle

/-- Corollary after `thm:10` (`arXiv:2104.00552`): for $n \ge 4$ and $p \ge 0$,
$\sum_{i=0}^p \binom{p}{i} B_{n+i} \left(\sum_{\ell=0}^p \binom{p}{\ell}
(B_{n+\ell}-B_{n+\ell-1})\right) < \sum_{i=0}^p \binom{p}{i} B_{n+i+1}
\left(\sum_{\ell=0}^p \binom{p}{\ell}(B_{n+\ell-1}-B_{n+\ell-2})\right)$. -/
theorem cor_ten {n : ℕ} (hn : 4 ≤ n) (p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i).bell : ℤ)) *
        (∑ l ∈ Finset.range (p + 1),
          (p.choose l : ℤ) * (((n + l).bell : ℤ) - ((n + l - 1).bell : ℤ))) <
      (∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i + 1).bell : ℤ)) *
        (∑ l ∈ Finset.range (p + 1),
          (p.choose l : ℤ) * (((n + l - 1).bell : ℤ) - ((n + l - 2).bell : ℤ))) := by
  have hlt := thm_ten (W := Fin p) hn
  rw [SimpleGraph.avgColorCount_lt_avgColorCount_iff] at hlt
  have hB3 := graphicalBell_tadpoleGraph_three_sum (n - 3) (⊥ : SimpleGraph (Fin p))
  have hT3 := graphicalTwoBell_tadpoleGraph_three_sum (n - 3) (⊥ : SimpleGraph (Fin p))
  rw [show 2 + (n - 3) = n - 1 by omega, show 3 + (n - 3) = n by omega] at hB3 hT3
  have hBp1 := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n + 1)
  have hTp1 := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n + 1)
  have hBn := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n)
  have hTn := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n)
  have hBn1 := SimpleGraph.graphicalBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n - 1)
  have hTn1 := SimpleGraph.graphicalTwoBell_pathGraph_sum_bot (W := Fin p) (by omega : 1 ≤ n - 1)
  rw [Nat.card_fin] at hBp1 hTp1 hBn hTn hBn1 hTn1
  have hltZ :
      ((SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) >
        ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) *
          ((SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
    exact_mod_cast hlt
  have hB3Z : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℤ) * (((n + l - 1).bell : ℤ) - ((n + l - 2).bell : ℤ)) := by
    have : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
        ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) -
          ((SimpleGraph.pathGraph (n - 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) := by
      omega
    rw [this, hBn, hBn1]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show n - 1 + l - 1 = n + l - 2 by omega]
    ring
  have hT3Z : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℤ) * (((n + l).bell : ℤ) - ((n + l - 1).bell : ℤ)) := by
    have : ((tadpoleGraph 3 (n - 3) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
        ((SimpleGraph.pathGraph n ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) -
          ((SimpleGraph.pathGraph (n - 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) := by
      omega
    rw [this, hTn, hTn1]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show n - 1 + l = n + l - 1 by omega]
    ring
  have hBp1Z : ((SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i).bell : ℤ) := by
    rw [hBp1]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 + i - 1 = n + i by omega]
  have hTp1Z : ((SimpleGraph.pathGraph (n + 1) ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell : ℤ) =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℤ) * ((n + i + 1).bell : ℤ) := by
    rw [hTp1]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 + i = n + i + 1 by omega]
  rw [hB3Z, hT3Z, hBp1Z, hTp1Z] at hltZ
  linarith

/-- Example after `thm:10` (`p = 0`, `arXiv:2104.00552`): for $n \ge 4$,
$B_n (B_n - B_{n - 1}) < B_{n + 1} (B_{n - 1} - B_{n - 2})$. -/
theorem cor_ten_p_zero {n : ℕ} (hn : 4 ≤ n) :
    (n.bell : ℤ) * ((n.bell : ℤ) - ((n - 1).bell : ℤ)) <
        ((n + 1).bell : ℤ) * (((n - 1).bell : ℤ) - ((n - 2).bell : ℤ)) ∧
      n.bell * (n.bell - (n - 1).bell) < (n + 1).bell * ((n - 1).bell - (n - 2).bell) := by
  have hZ := cor_ten hn 0
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.add_zero] at hZ
  have h1 : (n - 1).bell ≤ n.bell := bell_mono (by omega)
  have h2 : (n - 2).bell ≤ (n - 1).bell := bell_mono (by omega)
  refine ⟨hZ, ?_⟩
  zify [h1, h2]
  exact hZ

end TailTriangleVsPath

end Papers.arxiv_2104_00552
