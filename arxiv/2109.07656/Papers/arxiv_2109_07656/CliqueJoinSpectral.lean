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

public import Papers.arxiv_2109_07656.ConnectivityCut
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Papers.arxiv_2109_07656.EdgeConnectivity
import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Monotonicity of Clique-Join Graphs for `arXiv:2109.07656`

This module establishes adjacency spectral-radius monotonicity for unbalanced clique-join graphs
$K_s \vee (K_a \cup K_b)$, real parameter bounds under the order hypothesis
$n \ge (\delta - k + 2)(k^2 - 2k + 4) + 3$, positivity of the Collatz–Wielandt slack polynomials,
and the strict upper bound
$\rho(K_{k-1} \vee (K_{\delta - k + 3} \cup K_{n - \delta - 2})) < n - \delta + k - 3$ used in the
proof of the Feng–Zhang–Liu adjacency spectral-radius connectivity criterion (``,
`main.tex:213-220`) in Zhang, Feng, Liu, and Zhang ("The $Q$-index and connectivity of graphs",
`arXiv:2109.07656v1`).

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Clique-join adjacency quadratic form and spectral monotonicity -/

section CliqueJoinMonotonicity

/-- Clique-join graph `K_s ∨ (K_a ∪ K_b)` on `Fin s ⊕ (Fin a ⊕ Fin b)`. -/
abbrev joinCliqueSum (s a b : ℕ) : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b)) :=
  (⊤ : SimpleGraph (Fin s)).join ((⊤ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))

/-- Graph isomorphism between clique-join graphs `joinCliqueSum` induced by equalities of part
sizes. -/
def joinCliqueSumIsoOfEq {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    joinCliqueSum s₁ a₁ b₁ ≃g joinCliqueSum s₂ a₂ b₂ :=
  { (Equiv.sumCongr (finCongr hs) (Equiv.sumCongr (finCongr ha) (finCongr hb))) with
    map_rel_iff' := fun {x y} ↦ by
      subst hs; subst ha; subst hb
      rcases x with u | u | u <;> rcases y with v | v | v <;> simp }

private theorem top_adjMatrix_mulVec_apply {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ *ᵥ w) i = (∑ j : Fin m, w j) - w i := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, top_adj]
  have hite : ∀ j : Fin m, (if i ≠ j then (1 : ℝ) else 0) * w j =
      w j - if j = i then w i else 0 := fun j ↦ by
    by_cases hij : j = i
    · subst hij; simp
    · have hne : i ≠ j := Ne.symm hij
      simp [hij, hne]
  simp_rw [hite, Finset.sum_sub_distrib]
  simp

private theorem top_dotProduct_adjMatrix_mulVec {m : ℕ} (w : Fin m → ℝ) :
    w ⬝ᵥ ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ *ᵥ w) =
      (∑ i : Fin m, w i) ^ 2 - ∑ i : Fin m, w i ^ 2 := by
  simp only [dotProduct]
  have hmul : ∀ i : Fin m,
      w i * ((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ *ᵥ w) i =
        w i * (∑ j : Fin m, w j) - w i ^ 2 := fun i ↦ by
    rw [top_adjMatrix_mulVec_apply w i]; ring
  simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private theorem joinCliqueSum_mulVec_inl {s a b : ℕ} (v : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ)
    (y : Fin s) :
    ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inl y) =
      ((⊤ : SimpleGraph (Fin s)).adjMatrix ℝ *ᵥ fun u ↦ v (.inl u)) y +
        (∑ i : Fin a, v (.inr (.inl i))) + ∑ j : Fin b, v (.inr (.inr j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, add_assoc]

private theorem joinCliqueSum_mulVec_inr_inl {s a b : ℕ} (v : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ)
    (i : Fin a) :
    ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inr (.inl i)) =
      (∑ y : Fin s, v (.inl y)) +
        ((⊤ : SimpleGraph (Fin a)).adjMatrix ℝ *ᵥ fun u ↦ v (.inr (.inl u))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply]

private theorem joinCliqueSum_mulVec_inr_inr {s a b : ℕ} (v : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ)
    (j : Fin b) :
    ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inr (.inr j)) =
      (∑ y : Fin s, v (.inl y)) +
        ((⊤ : SimpleGraph (Fin b)).adjMatrix ℝ *ᵥ fun u ↦ v (.inr (.inr u))) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply]

private theorem joinCliqueSum_quadForm {s a b : ℕ} (v : Fin s ⊕ (Fin a ⊕ Fin b) → ℝ) :
    v ⬝ᵥ ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) =
      (fun y ↦ v (.inl y)) ⬝ᵥ
          ((⊤ : SimpleGraph (Fin s)).adjMatrix ℝ *ᵥ fun y ↦ v (.inl y)) +
        2 * (∑ y : Fin s, v (.inl y)) *
          ((∑ i : Fin a, v (.inr (.inl i))) + ∑ j : Fin b, v (.inr (.inr j))) +
        ((∑ i : Fin a, v (.inr (.inl i))) ^ 2 - ∑ i : Fin a, v (.inr (.inl i)) ^ 2) +
        ((∑ j : Fin b, v (.inr (.inr j))) ^ 2 - ∑ j : Fin b, v (.inr (.inr j)) ^ 2) := by
  have hsum_top : v ⬝ᵥ ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) =
      (∑ y : Fin s, v (.inl y) * ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inl y)) +
        ((∑ i : Fin a,
            v (.inr (.inl i)) * ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inr (.inl i))) +
          ∑ j : Fin b,
            v (.inr (.inr j)) * ((joinCliqueSum s a b).adjMatrix ℝ *ᵥ v) (.inr (.inr j))) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hsum_top]
  simp_rw [joinCliqueSum_mulVec_inl, joinCliqueSum_mulVec_inr_inl, joinCliqueSum_mulVec_inr_inr,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hA := top_dotProduct_adjMatrix_mulVec fun i : Fin a ↦ v (.inr (.inl i))
  have hB := top_dotProduct_adjMatrix_mulVec fun j : Fin b ↦ v (.inr (.inr j))
  simp only [dotProduct] at hA hB ⊢
  rw [hA, hB]
  ring

private theorem adjSpectralRadius_joinCliqueSum_step {s a' b : ℕ}
    (hs : 1 ≤ s) (hab : a' + 1 ≤ b) :
    (joinCliqueSum s (a' + 1) b).adjSpectralRadius ≤
      (joinCliqueSum s a' (b + 1)).adjSpectralRadius := by
  let J₁ := joinCliqueSum s (a' + 1) b
  let J₂ := joinCliqueSum s a' (b + 1)
  have hneS : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have hconn₁ : J₁.Connected := connected_join_of_left connected_top
  obtain ⟨z, hz_pos, hz_unit, heig⟩ := hconn₁.exists_pos_unit_eigenvector_adjSpectralRadius
  let lam : ℝ := J₁.adjSpectralRadius
  have hlam_nn : 0 ≤ lam := J₁.adjSpectralRadius_nonneg
  let i₀ : Fin (a' + 1) := ⟨0, Nat.zero_lt_succ a'⟩
  let j₀ : Fin b := ⟨0, by omega⟩
  let α : ℝ := z (.inr (.inl i₀))
  let β : ℝ := z (.inr (.inr j₀))
  let SY : ℝ := ∑ y : Fin s, z (.inl y)
  let SA : ℝ := ∑ i : Fin (a' + 1), z (.inr (.inl i))
  let SB : ℝ := ∑ j : Fin b, z (.inr (.inr j))
  have hα_pos : 0 < α := hz_pos _
  have hβ_pos : 0 < β := hz_pos _
  have heq_A : ∀ i : Fin (a' + 1), (lam + 1) * z (.inr (.inl i)) = SY + SA := fun i ↦ by
    have hi := congrFun heig (.inr (.inl i))
    rw [joinCliqueSum_mulVec_inr_inl, top_adjMatrix_mulVec_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    dsimp only [lam, SY, SA] at hi ⊢
    linarith
  have heq_B : ∀ j : Fin b, (lam + 1) * z (.inr (.inr j)) = SY + SB := fun j ↦ by
    have hj := congrFun heig (.inr (.inr j))
    rw [joinCliqueSum_mulVec_inr_inr, top_adjMatrix_mulVec_apply] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    dsimp only [lam, SY, SB] at hj ⊢
    linarith
  have hzA : ∀ i : Fin (a' + 1), z (.inr (.inl i)) = α := fun i ↦ by
    have h1 := heq_A i
    have h2 := heq_A i₀
    nlinarith
  have hzB : ∀ j : Fin b, z (.inr (.inr j)) = β := fun j ↦ by
    have h1 := heq_B j
    have h2 := heq_B j₀
    nlinarith
  have hSA : SA = ((a' : ℝ) + 1) * α := by simp [SA, hzA]
  have hSB : SB = (b : ℝ) * β := by simp [SB, hzB]
  have hSY_pos : 0 < SY := by
    calc 0 < z (.inl ⟨0, hs⟩) := hz_pos _
      _ ≤ ∑ y : Fin s, z (.inl y) :=
          Finset.single_le_sum (fun _ _ ↦ (hz_pos _).le) (Finset.mem_univ _)
  have hα_le_β : α ≤ β := by
    have hA0 := heq_A i₀
    have hB0 := heq_B j₀
    rw [hSA] at hA0
    rw [hSB] at hB0
    have hrelA : (lam - (a' : ℝ)) * α = SY := by dsimp [α] at hA0 ⊢; linarith
    have hrelB : (lam + 1 - (b : ℝ)) * β = SY := by dsimp [β] at hB0 ⊢; linarith
    have hb_pos : 0 < lam + 1 - (b : ℝ) := by nlinarith
    have hab_real : (a' : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith
  let c : Fin s ⊕ (Fin a' ⊕ Fin (b + 1)) → ℝ := fun x ↦
    match x with
    | .inl y => z (.inl y)
    | .inr (.inl _) => α
    | .inr (.inr j) => if j = Fin.last b then α else β
  have hc_sumA : (∑ i : Fin a', c (.inr (.inl i))) = (a' : ℝ) * α := by simp [c]
  have hc_sqA : (∑ i : Fin a', c (.inr (.inl i)) ^ 2) = (a' : ℝ) * α ^ 2 := by simp [c]
  have hc_sumB : (∑ j : Fin (b + 1), c (.inr (.inr j))) = (b : ℝ) * β + α := by
    rw [Fin.sum_univ_castSucc]
    simp [c, Fin.castSucc_ne_last]
  have hc_sqB : (∑ j : Fin (b + 1), c (.inr (.inr j)) ^ 2) = (b : ℝ) * β ^ 2 + α ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [c, Fin.castSucc_ne_last]
  have hc_unit : c ⬝ᵥ c = 1 := by
    have hz_norm : z ⬝ᵥ z = (∑ y : Fin s, z (.inl y) ^ 2) +
        (((a' : ℝ) + 1) * α ^ 2 + (b : ℝ) * β ^ 2) := by
      simp only [dotProduct, Fintype.sum_sum_type]
      simp_rw [← sq, hzA, hzB]
      simp
    have hc_norm : c ⬝ᵥ c = (∑ y : Fin s, z (.inl y) ^ 2) +
        ((a' : ℝ) * α ^ 2 + ((b : ℝ) * β ^ 2 + α ^ 2)) := by
      simp only [dotProduct, Fintype.sum_sum_type]
      simp_rw [← sq]
      rw [hc_sqA, hc_sqB]
    linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, dotProduct_zero] at hc_unit
    exact zero_ne_one hc_unit
  have hz_ray : z ⬝ᵥ (J₁.adjMatrix ℝ *ᵥ z) = lam * (c ⬝ᵥ c) := by
    rw [heig, dotProduct_smul, smul_eq_mul, hz_unit, hc_unit]
  let QY : ℝ :=
    (fun y ↦ z (.inl y)) ⬝ᵥ ((⊤ : SimpleGraph (Fin s)).adjMatrix ℝ *ᵥ fun y ↦ z (.inl y))
  have hq₁_val : z ⬝ᵥ (J₁.adjMatrix ℝ *ᵥ z) =
      QY + 2 * SY * (((a' : ℝ) + 1) * α + (b : ℝ) * β) +
        ((((a' : ℝ) + 1) * α) ^ 2 - ((a' : ℝ) + 1) * α ^ 2) +
        (((b : ℝ) * β) ^ 2 - (b : ℝ) * β ^ 2) := by
    have hq₁ := joinCliqueSum_quadForm z
    have hzA_sq : (∑ i : Fin (a' + 1), z (.inr (.inl i)) ^ 2) = ((a' : ℝ) + 1) * α ^ 2 := by
      simp [hzA]
    have hzB_sq : (∑ j : Fin b, z (.inr (.inr j)) ^ 2) = (b : ℝ) * β ^ 2 := by simp [hzB]
    dsimp only [J₁, QY, SY]
    rw [hq₁, hzA_sq, hzB_sq]
    simp [hzA, hzB]
  have hq₂_val : c ⬝ᵥ (J₂.adjMatrix ℝ *ᵥ c) =
      QY + 2 * SY * ((a' : ℝ) * α + ((b : ℝ) * β + α)) +
        (((a' : ℝ) * α) ^ 2 - (a' : ℝ) * α ^ 2) +
        (((b : ℝ) * β + α) ^ 2 - ((b : ℝ) * β ^ 2 + α ^ 2)) := by
    have hq₂ := joinCliqueSum_quadForm c
    dsimp only [J₂]
    rw [hq₂, hc_sumA, hc_sqA, hc_sumB, hc_sqB]
  have hquad_le : z ⬝ᵥ (J₁.adjMatrix ℝ *ᵥ z) ≤ c ⬝ᵥ (J₂.adjMatrix ℝ *ᵥ c) := by
    have hdiff : c ⬝ᵥ (J₂.adjMatrix ℝ *ᵥ c) - z ⬝ᵥ (J₁.adjMatrix ℝ *ᵥ z) =
        2 * α * ((b : ℝ) * β - (a' : ℝ) * α) := by
      rw [hq₁_val, hq₂_val]; ring
    have ha'_nn : (0 : ℝ) ≤ (a' : ℝ) := Nat.cast_nonneg a'
    have hab_real : (a' : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    have hprod_le : (a' : ℝ) * α ≤ (b : ℝ) * β := by nlinarith
    have hnn : 0 ≤ 2 * α * ((b : ℝ) * β - (a' : ℝ) * α) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  exact J₂.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne (hz_ray ▸ hquad_le)

/-- Balancing the disjoint clique sizes `a` and `m - a` decreases the adjacency spectral radius
of `joinCliqueSum s a (m - a)` whenever `1 ≤ s`, `a₀ ≤ a`, and `2 * a ≤ m`. -/
theorem adjSpectralRadius_joinCliqueSum_le_of_le {s a₀ a m : ℕ}
    (hs : 1 ≤ s) (ha₀ : a₀ ≤ a) (ham : 2 * a ≤ m) :
    (joinCliqueSum s a (m - a)).adjSpectralRadius ≤
      (joinCliqueSum s a₀ (m - a₀)).adjSpectralRadius := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha₀
  clear ha₀
  induction d with
  | zero =>
    have hiso := joinCliqueSumIsoOfEq (s₁ := s) (s₂ := s) (a₁ := a₀ + 0) (a₂ := a₀)
      (b₁ := m - (a₀ + 0)) (b₂ := m - a₀) rfl (Nat.add_zero a₀) (by simp)
    rw [hiso.adjSpectralRadius_eq]
  | succ d ih =>
    have hstep_cond : a₀ + d + 1 ≤ m - (a₀ + d + 1) := by omega
    have hstep := adjSpectralRadius_joinCliqueSum_step (s := s) hs hstep_cond
    have hiso : (joinCliqueSum s (a₀ + d) (m - (a₀ + d + 1) + 1)).adjSpectralRadius =
        (joinCliqueSum s (a₀ + d) (m - (a₀ + d))).adjSpectralRadius :=
      (joinCliqueSumIsoOfEq (b₂ := m - (a₀ + d)) rfl rfl (by omega)).adjSpectralRadius_eq
    exact (hstep.trans_eq hiso).trans (ih (by omega))

end CliqueJoinMonotonicity

/-! ### Parameter inequalities and Collatz–Wielandt slack bounds -/

section ParameterSlackBounds

/-- Linear lower bound `2 * δ + 11 ≤ n` implied by `3 ≤ k ≤ δ` and
`(δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n`. -/
theorem nat_bound_of_th14_order {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n) :
    2 * δ + 11 ≤ n := by
  have hk_sq : 3 * k ≤ k ^ 2 := by
    calc 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
      _ = k ^ 2 := (sq k).symm
  have hk4 : k + 4 ≤ k ^ 2 - 2 * k + 4 := by omega
  have hmul : (δ - k + 2) * (k + 4) + 3 ≤ (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hk4) 3
  have h3d : 3 * (δ - k) ≤ (δ - k) * k := Nat.mul_comm 3 (δ - k) ▸ Nat.mul_le_mul_left _ hk
  have hexp : (δ - k + 2) * (k + 4) + 3 = (δ - k) * k + 4 * (δ - k) + 2 * k + 11 := by ring
  omega

/-- Real-valued parameter inequalities for `c = δ - k + 2` and `t = n - δ + k - 3` under
`3 ≤ k ≤ δ` and `(δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n`. -/
theorem real_params_th14 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n) :
    let c : ℝ := (δ : ℝ) - (k : ℝ) + 2
    let t : ℝ := (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3
    2 ≤ c ∧ 3 ≤ (k : ℝ) ∧ c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 2 ≤ t ∧ 6 * c + 2 ≤ t := by
  intro c t
  have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
  have hk_sq : 2 * k ≤ k ^ 2 := by
    have : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
    nlinarith
  have hn_real : (((δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hkδ,
    Nat.cast_add, Nat.cast_sub hk_sq] at hn_real
  push_cast at hn_real
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkδ_r : (k : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hkδ
  have hc_ge : 2 ≤ c := by dsimp [c]; linarith
  have ht_ge : c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 2 ≤ t := by dsimp [c, t]; linarith
  have h6c : 6 * c + 2 ≤ t := by
    have hk6 : 6 ≤ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3 := by nlinarith [sq_nonneg ((k : ℝ) - 3)]
    nlinarith [mul_le_mul_of_nonneg_left hk6 (by linarith : 0 ≤ c)]
  exact ⟨hc_ge, hk_r, ht_ge, h6c⟩

private theorem d_A_pos_of_bounds {c k t : ℝ} (hc : 2 ≤ c)
    (ht : c * (k ^ 2 - 2 * k + 3) + 2 ≤ t) (h6c : 6 * c + 2 ≤ t) :
    0 < t * (t - c + 1) - (c + 1) * (k ^ 2 - k) - c := by
  have h1 : k ^ 2 - k + 8 ≤ t := by
    have h2t : 2 * (k ^ 2 - 2 * k + 3) + 2 ≤ t := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ c - 2)
        (by nlinarith [sq_nonneg (k - 1)] : 0 ≤ k ^ 2 - 2 * k + 3)]
    nlinarith [sq_nonneg (k - 3)]
  have h2 : c + 1 ≤ t - c + 1 := by linarith
  have hprod : (k ^ 2 - k + 8) * (c + 1) ≤ t * (t - c + 1) :=
    mul_le_mul h1 h2 (by linarith) (by linarith)
  linarith

/-- Positivity of the Collatz–Wielandt slack expression when deleting an edge inside `Z`. -/
theorem d_ZZ_pos_of_bounds {c k t : ℝ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (ht : c * (k ^ 2 - 2 * k + 3) + 2 ≤ t) :
    0 < t * (2 * t - c * (k ^ 2 - 2 * k + 3) + 4) - 2 * c * (k ^ 2 - k + 1) + 2 := by
  set S : ℝ := c * (k ^ 2 - 2 * k + 3)
  have hS_ge : 12 ≤ S := by
    dsimp [S]
    nlinarith [mul_nonneg (by linarith : 0 ≤ c - 2)
      (by nlinarith [sq_nonneg (k - 3)] : 0 ≤ k ^ 2 - 2 * k - 3)]
  have h2c : 2 * c * (k ^ 2 - k + 1) ≤ 3 * S := by
    dsimp [S]
    nlinarith [mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg (k - 2))]
  have hprod : (S + 2) * (S + 8) ≤ t * (2 * t - S + 4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Positivity of the Collatz–Wielandt slack expression when deleting an edge between `Y` and
`Z`. -/
theorem d_YZ_pos_of_bounds {c k t : ℝ} (hc : 2 ≤ c)
    (ht : c * (k ^ 2 - 2 * k + 3) + 2 ≤ t) :
    0 < t ^ 2 * (2 * t - c * (k ^ 2 - 2 * k + 3) + 4) -
      2 * t * (c * (k ^ 2 - 2 * k + 3)) + 2 * t * (c + 1) - c := by
  set S : ℝ := c * (k ^ 2 - 2 * k + 3)
  have hS_pos : 0 < S := mul_pos (by linarith) (by nlinarith [sq_nonneg (k - 1)])
  have ht_pos : 0 < t := by linarith
  have h1 : 2 * S ≤ t * (S + 8) := by nlinarith
  have h2 : t * (S + 8) ≤ t * (2 * t - S + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  have hsub : 2 * t * S ≤ t ^ 2 * (2 * t - S + 4) := by nlinarith
  have hc_lt : c < 2 * t * (c + 1) := by nlinarith
  linarith

/-- Positivity of the Collatz–Wielandt slack expression when deleting an edge inside `Y`. -/
theorem d_YY_pos_of_bounds {c k t : ℝ} (hc : 2 ≤ c) (hk : 3 ≤ k)
    (ht : c * (k ^ 2 - 2 * k + 3) + 2 ≤ t) :
    0 < t * (2 * t - c * (k ^ 2 - 2 * k + 3) + 4) - 2 * c * (k ^ 2 - 3 * k + 3) + 2 := by
  set S : ℝ := c * (k ^ 2 - 2 * k + 3)
  have hS_ge : 12 ≤ S := by
    dsimp [S]
    nlinarith [mul_nonneg (by linarith : 0 ≤ c - 2)
      (by nlinarith [sq_nonneg (k - 3)] : 0 ≤ k ^ 2 - 2 * k - 3)]
  have h2c : 2 * c * (k ^ 2 - 3 * k + 3) ≤ 2 * S := by
    dsimp [S]
    nlinarith [mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ k)]
  have hprod : (S + 2) * (S + 8) ≤ t * (2 * t - S + 4) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Strict upper bound `ρ(K_{k-1} ∨ (K_{δ-k+3} ∪ K_{n-δ-2})) < n - δ + k - 3` for `3 ≤ k ≤ δ` and
`(δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n`. -/
theorem adjSpectralRadius_joinCliqueSum_succ_lt {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n) :
    (joinCliqueSum (k - 1) (δ - k + 3) (n - δ - 2)).adjSpectralRadius <
      (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 := by
  have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
  obtain ⟨hc_ge, hk_r, ht_ge, h6c⟩ := real_params_th14 hk hkδ hn
  set c : ℝ := (δ : ℝ) - (k : ℝ) + 2
  set t : ℝ := (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3
  have hd_pos := d_A_pos_of_bounds hc_ge ht_ge h6c
  let H := joinCliqueSum (k - 1) (δ - k + 3) (n - δ - 2)
  have hne : Nonempty (Fin (k - 1) ⊕ (Fin (δ - k + 3) ⊕ Fin (n - δ - 2))) :=
    ⟨.inl ⟨0, by omega⟩⟩
  let w0 : ℝ := (t - c) * (t + 1) + (c + 1) * (k : ℝ)
  let w1 : ℝ := (k : ℝ) * (t + 1)
  let w2 : ℝ := (t - c) * (t + 1)
  let w : Fin (k - 1) ⊕ (Fin (δ - k + 3) ⊕ Fin (n - δ - 2)) → ℝ
    | .inl _ => w0
    | .inr (.inl _) => w1
    | .inr (.inr _) => w2
  have htc : 0 < t - c := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hw0 : 0 < w0 := add_pos (mul_pos htc ht1) (mul_pos (by linarith) (by linarith))
  have hw1 : 0 < w1 := mul_pos (by linarith) ht1
  have hw2 : 0 < w2 := mul_pos htc ht1
  have hcast_k1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_c1 : (((δ - k + 3 : ℕ) : ℝ)) = c + 1 := by
    have : δ - k + 3 = (δ - k) + 3 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; push_cast; dsimp [c]; ring
  have hcast_z : (((n - δ - 2 : ℕ) : ℝ)) = t - (k : ℝ) + 1 := by
    have : n - δ - 2 = n - (δ + 2) := rfl
    rw [this, Nat.cast_sub (by omega : δ + 2 ≤ n)]; push_cast; dsimp [t]; ring
  refine adjSpectralRadius_lt_of_mulVec_lt H (w := w) (t := t)
    (fun x ↦ by rcases x with _ | _ | _ <;> assumption) fun x ↦ ?_
  rcases x with u | u | u
  · have hrow := joinCliqueSum_mulVec_inl w u
    rw [top_adjMatrix_mulVec_apply] at hrow
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hcast_k1, hcast_c1, hcast_z] at hrow
    change (H.adjMatrix ℝ *ᵥ w) (.inl u) < t * w0
    rw [hrow]
    have hid : t * w0 - (((k : ℝ) - 1) * w0 - w0 + (c + 1) * w1 + (t - (k : ℝ) + 1) * w2) =
        t * (t - c + 1) - (c + 1) * ((k : ℝ) ^ 2 - (k : ℝ)) - c := by dsimp [w0, w1, w2]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hrow := joinCliqueSum_mulVec_inr_inl w u
    rw [top_adjMatrix_mulVec_apply] at hrow
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hcast_k1, hcast_c1] at hrow
    change (H.adjMatrix ℝ *ᵥ w) (.inr (.inl u)) < t * w1
    rw [hrow]
    have hid : t * w1 - (((k : ℝ) - 1) * w0 + ((c + 1) * w1 - w1)) =
        t * (t - c + 1) - (c + 1) * ((k : ℝ) ^ 2 - (k : ℝ)) - c := by dsimp [w0, w1]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hrow := joinCliqueSum_mulVec_inr_inr w u
    rw [top_adjMatrix_mulVec_apply] at hrow
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hcast_k1, hcast_z] at hrow
    change (H.adjMatrix ℝ *ᵥ w) (.inr (.inr u)) < t * w2
    rw [hrow]
    have hid : t * w2 - (((k : ℝ) - 1) * w0 + ((t - (k : ℝ) + 1) * w2 - w2)) =
        t * (t - c + 1) - (c + 1) * ((k : ℝ) ^ 2 - (k : ℝ)) - c := by dsimp [w0, w2]; ring
    exact sub_pos.mp (hid ▸ hd_pos)

end ParameterSlackBounds

end Papers.arxiv_2109_07656
