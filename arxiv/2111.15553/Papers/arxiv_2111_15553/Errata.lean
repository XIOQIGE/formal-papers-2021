module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Mátyás Kocsis,
   "Hutchinson's Theorem in Semimetric Spaces", arXiv:2111.15553v1,
   https://arxiv.org/abs/2111.15553. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15553.HausdorffPompeiu
public import Papers.arxiv_2111_15553.FixedPoint

import Mathlib.Tactic

/-!
# Source Discrepancy Counterexamples for `arXiv:2111.15553v1`

Formal counterexamples on genuine semimetric spaces witnessing the statement discrepancies
documented in `README.md#formalization-notes` for `main.tex` (`arXiv:2111.15553v1`).

## Main declarations

- `Papers.arxiv_2111_15553.not_forall_isSemimetricBounded_of_isSemimetricTotallyBounded`:
  counterexample on `ℕ` with a semimetric showing that total boundedness does not imply
  boundedness in an arbitrary semimetric space without regularity or a real-valued triangle
  function (Section 2, line 197).
- `Papers.arxiv_2111_15553.counterexample_terror_literal`: counterexample on
  $(\mathbb{R}, \mathrm{dist})$ with $T(x) = x / 2$, $\varphi(t) = t / 2$, $\Phi(u, v) = u + v$,
  $x_1 = 1$, $k = 2$, and $\ell = 1$ refuting the literal inequality
  $d(x_k, x_0) \le \psi(\varphi^{k-\ell}(d(x_k, x_{k+1})))$ of Theorem 12 (line 575).
- `Papers.arxiv_2111_15553.counterexample_tfestimates_literal`: counterexample on
  $(\mathbb{R}, \mathrm{dist})$ with $n = 1$, $T_1(x) = x / 2$, $\varphi(t) = t / 2$,
  $\Phi(u, v) = u + v$, $H_1 = \{1\}$, $k = 2$, and $\ell = 1$ refuting the literal inequality
  $D(H_k, H_0) \le \psi(\varphi^{k-\ell}(D(H_k, H_{k+1})))$ of Theorem 15 (line 634).

## Source correspondence

- `main.tex`:
  - Section 2, line 197 ("totally bounded sets are always bounded"):
    `Papers.arxiv_2111_15553.not_forall_isSemimetricBounded_of_isSemimetricTotallyBounded`.
  - Section 4, Theorem 12, line 575:
    `Papers.arxiv_2111_15553.counterexample_terror_literal`.
  - Section 4, Theorem 15, line 634:
    `Papers.arxiv_2111_15553.counterexample_tfestimates_literal`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_15553

/-! ### Section 2, line 197: Total boundedness without a real-valued triangle function -/

/-- Unbounded semimetric on $\mathbb{N}$ defined by $d(n, n) = 0$, $d(0, n) = d(n, 0) = 1/(n + 1)$
for $n \ge 1$, and $d(m, n) = m + n + 1$ for distinct $m, n \ge 1$. -/
noncomputable def hubUnboundedNat (m n : ℕ) : ℝ :=
  if m = n then 0
  else if m = 0 ∨ n = 0 then 1 / ((max m n : ℝ) + 1)
  else (m : ℝ) + n + 1

/-- Equational unfolding of `Papers.arxiv_2111_15553.hubUnboundedNat`. -/
theorem hubUnboundedNat_def (m n : ℕ) :
    hubUnboundedNat m n =
      if m = n then 0
      else if m = 0 ∨ n = 0 then 1 / ((max m n : ℝ) + 1)
      else (m : ℝ) + n + 1 := rfl

@[simp, grind =]
theorem hubUnboundedNat_apply (m n : ℕ) :
    hubUnboundedNat m n =
      if m = n then 0
      else if m = 0 ∨ n = 0 then 1 / ((max m n : ℝ) + 1)
      else (m : ℝ) + n + 1 := rfl

/-- `Papers.arxiv_2111_15553.hubUnboundedNat` is a genuine semimetric on $\mathbb{N}$. -/
theorem isSemimetric_hubUnboundedNat : IsSemimetric hubUnboundedNat := by
  rw [isSemimetric_iff]
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [hubUnboundedNat_apply]; split_ifs <;> positivity
  · rw [hubUnboundedNat_apply]
    by_cases hmn : m = n
    · simp [hmn]
    · split_ifs
      · refine ⟨fun h0 ↦ False.elim ?_, fun h ↦ False.elim (hmn h)⟩
        have hpos : (0 : ℝ) < 1 / ((max m n : ℝ) + 1) := by positivity
        exact hpos.ne' h0
      · refine ⟨fun h0 ↦ False.elim ?_, fun h ↦ False.elim (hmn h)⟩
        have hpos : (0 : ℝ) < (m : ℝ) + n + 1 := by positivity
        exact hpos.ne' h0
  · simp only [hubUnboundedNat_apply, eq_comm, or_comm, max_comm, add_comm]

/-- `Set.univ` is unbounded in $(\mathbb{N}, \mathrm{hubUnboundedNat})$. -/
theorem not_isSemimetricBounded_univ_hubUnboundedNat :
    ¬ IsSemimetricBounded hubUnboundedNat Set.univ := by
  intro h
  obtain ⟨M, hM0, hM⟩ := isSemimetricBounded_iff_exists.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN_eq
    exact absurd (hM0.trans_lt hN) (by norm_num)
  have h1 : hubUnboundedNat 1 (N + 1) ≤ M := hM 1 (Set.mem_univ _) (N + 1) (Set.mem_univ _)
  have h10 : (1 : ℕ) ≠ N + 1 := Nat.ne_of_lt (Nat.succ_lt_succ hN_pos)
  have h11 : ¬ ((1 : ℕ) = 0 ∨ N + 1 = 0) := by omega
  simp only [hubUnboundedNat_apply, h10, ↓reduceIte, h11] at h1
  have hcast : (M : ℝ) < (N : ℝ) := hN
  push_cast at h1
  linarith

/-- For every $\varepsilon > 0$, choosing $K > \varepsilon^{-1}$ makes `Finset.range (K + 1)` a
finite $\varepsilon$-net for $\mathbb{N}$ under `Papers.arxiv_2111_15553.hubUnboundedNat`, because
every $n \ge K + 1$ lies within distance $1/(n + 1) < \varepsilon$ of $0$. Hence `Set.univ` is
totally bounded yet unbounded. -/
theorem isSemimetricTotallyBounded_univ_hubUnboundedNat :
    IsSemimetricTotallyBounded hubUnboundedNat Set.univ := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (ε⁻¹)
  refine ⟨Finset.range (K + 1), fun n _ ↦ ?_⟩
  by_cases hn : n < K + 1
  · exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn,
      IsSemimetric.mem_semimetricBall_self isSemimetric_hubUnboundedNat n
        (ENNReal.ofReal_pos.mpr hε)⟩
  · have hK_le : K + 1 ≤ n := not_lt.mp hn
    refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K), ?_⟩
    rw [mem_semimetricBall_ofReal hε, hubUnboundedNat_apply]
    split_ifs with hn0 h0
    · exact hε
    · have hmax : max (n : ℝ) (0 : ℝ) = n := max_eq_left (Nat.cast_nonneg n)
      rw [Nat.cast_zero, hmax]
      have hK_lt : ε⁻¹ < (n : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ n + 1))
      simpa [one_div] using inv_lt_of_inv_lt₀ hε hK_lt
    · exfalso; exact h0 (Or.inr rfl)

/-- **Disproof of Section 2, line 197** ("totally bounded sets are always bounded"): there exists a
semimetric space $(X, d)$ and a totally bounded subset $H \subseteq X$ that is not bounded. -/
theorem not_forall_isSemimetricBounded_of_isSemimetricTotallyBounded :
    ¬ ∀ (X : Type) (d : X → X → ℝ), IsSemimetric d →
      ∀ H : Set X, IsSemimetricTotallyBounded d H → IsSemimetricBounded d H := by
  intro h
  exact not_isSemimetricBounded_univ_hubUnboundedNat
    (h ℕ hubUnboundedNat isSemimetric_hubUnboundedNat Set.univ
      isSemimetricTotallyBounded_univ_hubUnboundedNat)

/-! ### Section 4, Theorems 12 (line 575) and 15 (line 634) -/

private lemma errorFun_add_half (t : ℝ) (ht : 0 ≤ t) :
    semimetricErrorFun (fun u v ↦ ENNReal.ofReal (u + v)) (fun s ↦ s / 2) t =
      ENNReal.ofReal (2 * t) := by
  rw [semimetricErrorFun_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ iSup_le fun hs0 ↦ iSup_le fun hs_le ↦ ?_
    have hsum_nn : 0 ≤ t + s / 2 := by linarith
    have hs_real : s ≤ t + s / 2 := (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp hs_le
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine le_iSup_of_le (2 * t) <| le_iSup_of_le (by linarith) <| le_iSup_of_le ?_ le_rfl
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Disproof of literal Theorem 12 (line 575)**: on $(\mathbb{R}, \mathrm{dist})$
with $T(x) = x / 2$, $\varphi(t) = t / 2$, $\Phi(u, v) = u + v$, initial point $x_1 = 1$,
$k = 2$, and $\ell = 1$, we have $d(x_2, x_0) = 1/2 > 1/4 = \psi(\varphi^{2-1}(d(x_2, x_3)))$. -/
theorem counterexample_terror_literal :
    ∃ (X : Type) (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ≥0∞) (φ : ℝ → ℝ) (T : X → X)
      (x₀ x : X) (seq : ℕ → X) (k ℓ : ℕ),
      IsRegularSemimetric d ∧
      IsSemimetricComplete d ∧
      IsTriangleFunction d Φ ∧
      IsSemimetricPhiContraction d φ T ∧
      Function.IsFixedPt T x₀ ∧
      seq 1 = x ∧
      (∀ m ≥ 1, seq (m + 1) = T (seq m)) ∧
      1 ≤ ℓ ∧ ℓ ≤ k ∧
      semimetricErrorFun Φ φ ((φ^[k - ℓ]) (d (seq k) (seq (k + 1)))) <
        ENNReal.ofReal (d (seq k) x₀) := by
  let d : ℝ → ℝ → ℝ := dist
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (u + v)
  let φ : ℝ → ℝ := fun t ↦ t / 2
  let T : ℝ → ℝ := fun x ↦ x / 2
  let seq : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m - 1)
  have hd_reg : IsRegularSemimetric d := isRegularSemimetric_dist ℝ
  have hd_comp : IsSemimetricComplete d :=
    isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance
  have hΦ : IsTriangleFunction d Φ := by
    refine ⟨fun u _ v _ ↦ by simp [Φ, add_comm],
      fun _ _ _ _ _ _ hu hv ↦ ENNReal.ofReal_le_ofReal (add_le_add hu hv),
      by simp [Φ], fun x y z ↦ ENNReal.ofReal_le_ofReal (dist_triangle x z y)⟩
  have hφ : IsComparisonFunction φ :=
    (isComparisonFunction_const_mul (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr
      (fun t _ ↦ by simp only [φ]; ring)
  have hT : IsSemimetricPhiContraction d φ T := by
    refine ⟨hφ, fun x y ↦ ?_⟩
    simp only [d, T, φ, Real.dist_eq]
    rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
  have hfp : Function.IsFixedPt T 0 := by simp [Function.IsFixedPt, T]
  have h1 : seq 1 = 1 := by simp [seq]
  have hsucc : ∀ m ≥ 1, seq (m + 1) = T (seq m) := fun m hm ↦ by
    simp only [seq, T]
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    ring
  refine ⟨ℝ, d, Φ, φ, T, 0, 1, seq, 2, 1, hd_reg, hd_comp, hΦ, hT, hfp, h1, hsucc,
    le_rfl, by omega, ?_⟩
  have hdist_23 : d (seq 2) (seq 3) = (1 / 4 : ℝ) := by
    simp [d, seq, Real.dist_eq]
    norm_num
  have hdist_20 : d (seq 2) 0 = (1 / 2 : ℝ) := by
    simp [d, seq]
  have hiter : (φ^[2 - 1]) (d (seq 2) (seq 3)) = (1 / 8 : ℝ) := by
    rw [hdist_23]
    simp [φ]
    norm_num
  rw [hiter, errorFun_add_half (1 / 8 : ℝ) (by norm_num), hdist_20]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- **Disproof of literal Theorem 15 (line 634)**: on
$(\mathbb{R}, \mathrm{dist})$ with $n = 1$, $T_1(x) = x / 2$, $\varphi(t) = t / 2$,
$\Phi(u, v) = u + v$, $H_1 = \{1\}$, $k = 2$, and $\ell = 1$, we have
$D(H_2, H_0) = 1/2 > 1/4 = \psi(\varphi^{2-1}(D(H_2, H_3)))$. -/
theorem counterexample_tfestimates_literal :
    ∃ (X : Type) (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (T : X → X)
      (H₀ H : SemimetricCompacts d) (seq : ℕ → SemimetricCompacts d) (k ℓ : ℕ),
      IsRegularSemimetric d ∧
      IsSemimetricComplete d ∧
      IsRealTriangleFunction d Φ ∧
      UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∧
      UpperSemicontinuousOn φ (Ici 0) ∧
      IsSemimetricPhiContraction d φ T ∧
      (H₀ : Set X) = T '' (H₀ : Set X) ∧
      seq 1 = H ∧
      (∀ m ≥ 1, (seq (m + 1) : Set X) = T '' (seq m : Set X)) ∧
      1 ≤ ℓ ∧ ℓ ≤ k ∧
      semimetricErrorFun (fun u v ↦ ENNReal.ofReal (Φ u v)) φ
          ((φ^[k - ℓ]) (hausdorffPompeiuDist d (seq k) (seq (k + 1)))) <
        ENNReal.ofReal (hausdorffPompeiuDist d (seq k) H₀) := by
  let d : ℝ → ℝ → ℝ := dist
  let Φ : ℝ → ℝ → ℝ := fun u v ↦ u + v
  let φ : ℝ → ℝ := fun t ↦ t / 2
  let T : ℝ → ℝ := fun x ↦ x / 2
  have hd_reg : IsRegularSemimetric d := isRegularSemimetric_dist ℝ
  have hd_comp : IsSemimetricComplete d :=
    isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance
  have hΦ : IsRealTriangleFunction d Φ :=
    ⟨fun _ hu _ hv ↦ add_nonneg hu hv, fun _ _ _ _ ↦ add_comm _ _,
      fun _ _ _ _ _ _ hu hv ↦ add_le_add hu hv, add_zero 0, fun x y z ↦ dist_triangle x z y⟩
  have husc_Φ : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (continuous_fst.add continuous_snd).continuousOn.upperSemicontinuousOn
  have husc_φ : UpperSemicontinuousOn φ (Ici 0) :=
    (continuous_id.div_const 2).continuousOn.upperSemicontinuousOn
  have hφ : IsComparisonFunction φ :=
    (isComparisonFunction_const_mul (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).congr
      (fun t _ ↦ by simp only [φ]; ring)
  have hT : IsSemimetricPhiContraction d φ T := by
    refine ⟨hφ, fun x y ↦ ?_⟩
    simp only [d, T, φ, Real.dist_eq]
    rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
  let seq : ℕ → SemimetricCompacts d := fun m ↦
    SemimetricCompacts.singleton d ((1 / 2 : ℝ) ^ (m - 1))
  let H₀ : SemimetricCompacts d := SemimetricCompacts.singleton d 0
  let H : SemimetricCompacts d := SemimetricCompacts.singleton d 1
  have hH₀_inv : (H₀ : Set ℝ) = T '' (H₀ : Set ℝ) := by
    simp [H₀, T]
  have h1 : seq 1 = H := by
    ext x; simp [seq, H]
  have hsucc : ∀ m ≥ 1, (seq (m + 1) : Set ℝ) = T '' (seq m : Set ℝ) := fun m hm ↦ by
    simp only [seq, SemimetricCompacts.coe_singleton, Set.image_singleton, T]
    congr 1
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    ring
  have hed_sing : ∀ a b : ℝ,
      hausdorffPompeiuEDist d ({a} : Set ℝ) ({b} : Set ℝ) = ENNReal.ofReal (dist a b) := by
    intro a b
    refine le_antisymm ?_ ?_
    · rw [hausdorffPompeiuEDist_le_iff]
      intro ε hε
      constructor <;> intro x hx <;> rw [Set.mem_singleton_iff.mp hx] <;>
        refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_singleton _, ?_⟩
      · simpa [mem_semimetricBall_iff] using hε
      · simpa [mem_semimetricBall_iff, d, dist_comm] using hε
    · refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
      rw [hausdorffPompeiuEDist_def] at hε
      obtain ⟨δ, ⟨_, hAB, _⟩, hδ_lt⟩ := sInf_lt_iff.mp hε
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hAB (Set.mem_singleton a))
      rw [Set.mem_singleton_iff.mp hy, mem_semimetricBall_iff] at hxy
      exact (hxy.trans hδ_lt).le
  have hdist_sing : ∀ a b : ℝ,
      hausdorffPompeiuDist d ({a} : Set ℝ) ({b} : Set ℝ) = dist a b := fun a b ↦ by
    rw [hausdorffPompeiuDist_def, hed_sing, ENNReal.toReal_ofReal dist_nonneg]
  refine ⟨ℝ, d, Φ, φ, T, H₀, H, seq, 2, 1, hd_reg, hd_comp, hΦ, husc_Φ, husc_φ, hT,
    hH₀_inv, h1, hsucc, le_rfl, by omega, ?_⟩
  have hD23 : hausdorffPompeiuDist d (seq 2) (seq 3) = (1 / 4 : ℝ) := by
    simp only [seq, SemimetricCompacts.coe_singleton, hdist_sing]
    norm_num [Real.dist_eq]
  have hD20 : hausdorffPompeiuDist d (seq 2) H₀ = (1 / 2 : ℝ) := by
    simp only [seq, H₀, SemimetricCompacts.coe_singleton, hdist_sing]
    norm_num [Real.dist_eq]
  have hiter : (φ^[2 - 1]) (hausdorffPompeiuDist d (seq 2) (seq 3)) = (1 / 8 : ℝ) := by
    rw [hD23]; simp [φ]; norm_num
  rw [hiter, errorFun_add_half (1 / 8 : ℝ) (by norm_num), hD20]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2111_15553
