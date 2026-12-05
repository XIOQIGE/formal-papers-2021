module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06497.HomotopySystem
public import Papers.arxiv_2108_06497.MatrixPrelims

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundedness of the KKT Homotopy Path

This module formalizes the boundedness theorems of Dutta, Das, and Jana
(`arXiv:2108.06497` v2, `homotopy.tex:329-416`):

1. **Boundedness of `z₁` (Theorem 3.2, ``)**: along `Γ_y⁽⁰⁾`, boundedness of `x` and
   `z₂` implies boundedness of `z₁` (`bounded_z1_of_bounded_x_z2`, `isBounded_of_bounded_x_z2`).
2. **Inner-product identity & Case 1 (`homotopy.tex:357-360`)**: dot-product identity along
   `Γ_y⁽⁰⁾` (`inner_product_identity_homotopyZeroSet`) and boundedness of `z₂` when `A` is
   invertible, `x` and `z₁` are bounded, and `λ` stays bounded away from `1`
   (`bounded_z2_of_bounded_x_z1_of_isUnit`).
3. **Boundedness from bounded `x` and Corollaries (``, ``,
   `homotopy.tex:350-352, 402-407`)**: `bounded_homotopyZeroSet_of_bounded_x`,
   `bounded_homotopyZeroSet_of_isUnit_and_bounded_x`, `bounded_kktHomotopyZeroLocus_near_one`,
   and `unbounded_kktHomotopyZeroLocus_exists_dir` (`Theorem `,
   `homotopy.tex:369-401`).
4. **Unconditional boundedness (`Theorem `, `homotopy.tex:410-415`)**: for every
   `A : Matrix (Fin n) (Fin n) ℝ`, `q : Fin n → ℝ`, and `y₀ ∈ extendedFeasibleSet A q`, the
   homotopy zero-solution locus in `ℱ₁ × (0, 1]` is bounded (`isBounded_kktHomotopyZeroLocus`),
   with a non-vacuous witness (`isBounded_kktHomotopyZeroLocus_ex1_witness`).

## Main declarations

- `Papers.arxiv_2108_06497.bounded_z1_of_bounded_x_z2`,
  `Papers.arxiv_2108_06497.isBounded_of_bounded_x_z2`.
- `Papers.arxiv_2108_06497.inner_product_identity_homotopyZeroSet`,
  `Papers.arxiv_2108_06497.bounded_z2_of_bounded_x_z1_of_isUnit`.
- `Papers.arxiv_2108_06497.bounded_homotopyZeroSet_of_bounded_x`,
  `Papers.arxiv_2108_06497.bounded_homotopyZeroSet_of_isUnit_and_bounded_x`,
  `Papers.arxiv_2108_06497.isBounded_kktHomotopyZeroLocus`,
  `Papers.arxiv_2108_06497.isBounded_homotopyZeroSet`,
  `Papers.arxiv_2108_06497.bounded_kktHomotopyZeroLocus_near_one`,
  `Papers.arxiv_2108_06497.bounded_homotopyZeroSet_near_one`,
  `Papers.arxiv_2108_06497.unbounded_kktHomotopyZeroLocus_exists_dir`,
  `Papers.arxiv_2108_06497.unbounded_homotopyZeroSet_exists_dir`,
  `Papers.arxiv_2108_06497.isBounded_homotopyZeroSet_ex1_witness`.

## Source correspondence

Read against `homotopy.tex` (v2):

- Theorem 3.2 (``, `homotopy.tex:329-348`): `bounded_z1_of_bounded_x_z2`,
  `isBounded_of_bounded_x_z2`.
- Corollary 3.1 Case 1 (`homotopy.tex:357-360`): `inner_product_identity_homotopyZeroSet`,
  `bounded_z2_of_bounded_x_z1_of_isUnit`.
- Corollary 3.1 (``, `homotopy.tex:350-352`) and unnumbered Corollary
  (`homotopy.tex:405-407`): `bounded_homotopyZeroSet_of_bounded_x`,
  `bounded_homotopyZeroSet_of_isUnit_and_bounded_x`.
- Theorem `` (`homotopy.tex:369-401`): `unbounded_homotopyZeroSet_exists_dir`.
- Remark `` (`homotopy.tex:402-404`): `bounded_homotopyZeroSet_near_one`.
- Theorem `` (`homotopy.tex:410-415`): `isBounded_homotopyZeroSet`,
  `isBounded_kktHomotopyZeroLocus`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2108_06497

/-! ### Sequence extraction helpers -/

section Helpers

private lemma exists_subseq_tendsto_atTop {α : Type*} (f : ℕ → α) (g : α → ℝ)
    (hunbdd : ∀ M : ℝ, ∃ k : ℕ, M < g (f k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ g (f (φ k))) atTop atTop := by
  have hstep : ∀ (n m : ℕ), ∃ k : ℕ, m < k ∧ (n : ℝ) < g (f k) := fun n m ↦ by
    let M := max (n : ℝ)
      ((Finset.Iic m).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ fun j ↦ g (f j))
    obtain ⟨k, hk⟩ := hunbdd M
    refine ⟨k, ?_, lt_of_le_of_lt (le_max_left _ _) hk⟩
    by_contra hle; push Not at hle
    linarith [Finset.le_sup' (fun j ↦ g (f j)) (Finset.mem_Iic.2 hle),
      le_max_right (n : ℝ) ((Finset.Iic m).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩
        fun j ↦ g (f j))]
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hunbdd 0))
    fun n prev ↦ Classical.choose (hstep (n + 1) prev)
  have hφ_succ : ∀ n : ℕ, φ n < φ (n + 1) := fun n ↦
    (Classical.choose_spec (hstep (n + 1) (φ n))).1
  have hφ_val : ∀ n : ℕ, (n : ℝ) < g (f (φ n)) := fun n ↦ by
    cases n with
    | zero => simpa [φ] using Classical.choose_spec (hunbdd 0)
    | succ n => exact (Classical.choose_spec (hstep (n + 1) (φ n))).2
  refine ⟨φ, strictMono_nat_of_lt_succ hφ_succ, tendsto_atTop.2 fun B ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  rw [eventually_atTop]
  exact ⟨N, fun k hk ↦ le_trans hN.le (le_trans (Nat.cast_le.2 hk) (hφ_val k).le)⟩

private lemma exists_coord_unbdd_of_pi_unbdd {n : ℕ} (hn0 : n ≠ 0) (v : ℕ → Fin n → ℝ)
    (hv_nonneg : ∀ k i, 0 ≤ v k i) (hunbdd : ¬ ∃ C : ℝ, ∀ k, ‖v k‖ ≤ C) :
    ∃ i : Fin n, ∀ M : ℝ, ∃ k : ℕ, M < v k i := by
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  by_contra hcoord
  push Not at hcoord
  choose B hB using hcoord
  let C : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty B)
  push Not at hunbdd
  obtain ⟨k, hk⟩ := hunbdd C
  have hle : ‖v k‖ ≤ C := by
    rw [pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    rw [Real.norm_of_nonneg (hv_nonneg k i)]
    exact le_trans (hB i k) (le_trans (Finset.le_sup' B (Finset.mem_univ i)) (le_max_right _ _))
  linarith

end Helpers

/-! ### Theorem 3.2: Boundedness of `z₁` along the homotopy path -/

section Theorem3_2

/-- **Theorem 3.2 (sequential form, ``, `homotopy.tex:329-348`)**: Given
`y₀ ∈ extendedFeasibleSet A q`, if a sequence `u : ℕ → ExtPoint n × ℝ` lies in `Γ_y⁽⁰⁾` and has
bounded `x` and `z₂` components, then its `z₁` component is also bounded. -/
theorem bounded_z1_of_bounded_x_z2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    {u : ℕ → ExtPoint n × ℝ}
    (hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0)
    (hx_bdd : ∃ C₁ : ℝ, ∀ k, ‖(u k).1.1‖ ≤ C₁)
    (hz₂_bdd : ∃ C₂ : ℝ, ∀ k, ‖(u k).1.2.2‖ ≤ C₂) :
    ∃ C₃ : ℝ, ∀ k, ‖(u k).1.2.1‖ ≤ C₃ := by
  obtain ⟨hfeas, _, _⟩ := mem_extendedFeasibleSet.1 hy₀
  obtain ⟨hx₀, _⟩ := mem_feasibleSet.1 hfeas
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, fun k ↦ by have h0 : (u k).1.2.1 = 0 := Subsingleton.elim _ _; simp [h0]⟩
  by_contra hnot
  obtain ⟨i, hi_unbdd⟩ := exists_coord_unbdd_of_pi_unbdd hn0 (fun k ↦ (u k).1.2.1)
    (fun k j ↦ ((mem_extendedFeasibleSet.1 (hu k).1).2.1 j).le) hnot
  obtain ⟨φ₁, hφ₁_mono, hφ₁_top⟩ := exists_subseq_tendsto_atTop u (fun p ↦ p.1.2.1 i) hi_unbdd
  obtain ⟨C₁, hC₁⟩ := hx_bdd
  obtain ⟨C₂, hC₂⟩ := hz₂_bdd
  let K : Set ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) :=
    Metric.closedBall (0 : Fin n → ℝ) C₁ ×ˢ Metric.closedBall (0 : Fin n → ℝ) C₂ ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hseq_K : ∀ m : ℕ, ((u (φ₁ m)).1.1, (u (φ₁ m)).1.2.2, (u (φ₁ m)).2) ∈ K := fun m ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hC₁ (φ₁ m),
     by simpa [Metric.mem_closedBall, dist_zero_right] using hC₂ (φ₁ m),
     Ioc_subset_Icc_self (hu (φ₁ m)).2.1⟩
  obtain ⟨⟨xBar, z₂Bar, lamBar⟩, hlim_K, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq hseq_K
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hz₁_top : Tendsto (fun k ↦ (u (φ k)).1.2.1 i) atTop atTop :=
    hφ₁_top.comp hψ_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k ↦ (u (φ k)).1.1) atTop (𝓝 xBar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hz₂_lim : Tendsto (fun k ↦ (u (φ k)).1.2.2) atTop (𝓝 z₂Bar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hψ_lim
  have hlam_lim : Tendsto (fun k ↦ (u (φ k)).2) atTop (𝓝 lamBar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hψ_lim
  have hlam_mem : lamBar ∈ Icc (0 : ℝ) 1 := hlim_K.2.2
  have hA1_cont : Continuous (fun v : Fin n → ℝ ↦ ((A + Aᵀ) *ᵥ v) i) :=
    (continuous_apply i).comp (A + Aᵀ).mulVecLin.toContinuousLinearMap.continuous
  have hA2_cont : Continuous (fun v : Fin n → ℝ ↦ (Aᵀ *ᵥ v) i) :=
    (continuous_apply i).comp Aᵀ.mulVecLin.toContinuousLinearMap.continuous
  have hmid_lim : Tendsto
      (fun k ↦ ((A + Aᵀ) *ᵥ (u (φ k)).1.1) i + q i - (Aᵀ *ᵥ (u (φ k)).1.2.2) i)
      atTop (𝓝 (((A + Aᵀ) *ᵥ xBar) i + q i - (Aᵀ *ᵥ z₂Bar) i)) :=
    ((hA1_cont.continuousAt.tendsto.comp hx_lim).add tendsto_const_nhds).sub
      (hA2_cont.continuousAt.tendsto.comp hz₂_lim)
  rcases eq_or_lt_of_le hlam_mem.2 with rfl | hlam_lt
  · have hx_zero : Tendsto (fun k ↦ (u (φ k)).1.1 i) atTop (𝓝 0) := by
      have heq : (fun k ↦ (u (φ k)).1.1 i) =
          fun k ↦ ((u (φ k)).2 * (y₀.2.1 i * y₀.1 i)) / (u (φ k)).1.2.1 i := by
        ext k
        have h21 := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) (hu (φ k)).2.2) i
        simp only [kktHomotopy_snd_fst_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
          sub_eq_zero] at h21
        have hz_pos : 0 < (u (φ k)).1.2.1 i := (mem_extendedFeasibleSet.1 (hu (φ k)).1).2.1 i
        field_simp [hz_pos.ne']
        linarith
      rw [heq]
      exact (hlam_lim.mul tendsto_const_nhds).div_atTop hz₁_top
    let rhs : ℕ → ℝ := fun k ↦
      ((1 - (u (φ k)).2) / (u (φ k)).2) *
        (((A + Aᵀ) *ᵥ (u (φ k)).1.1) i + q i - (Aᵀ *ᵥ (u (φ k)).1.2.2) i) +
        (u (φ k)).1.1 i
    have hrhs_lim : Tendsto rhs atTop (𝓝 0) := by
      have hquot : Tendsto (fun k ↦ (1 - (u (φ k)).2) / (u (φ k)).2) atTop (𝓝 ((1 - 1) / 1)) :=
        (tendsto_const_nhds.sub hlam_lim).div hlam_lim one_ne_zero
      simpa [rhs] using (hquot.mul hmid_lim).add hx_zero
    have hy₀_le : ∀ k : ℕ, y₀.1 i ≤ rhs k := by
      intro k
      have h1 := congrFun (congrArg Prod.fst (hu (φ k)).2.2) i
      simp only [kktHomotopy_fst_apply, Pi.add_apply, Pi.sub_apply, Prod.fst_zero,
        Pi.zero_apply] at h1
      have hlam_pos : 0 < (u (φ k)).2 := (hu (φ k)).2.1.1
      have hlam_le1 : (u (φ k)).2 ≤ 1 := (hu (φ k)).2.1.2
      have hz_pos : 0 < (u (φ k)).1.2.1 i := (mem_extendedFeasibleSet.1 (hu (φ k)).1).2.1 i
      have hnonneg : 0 ≤ ((1 - (u (φ k)).2) / (u (φ k)).2) * (u (φ k)).1.2.1 i :=
        mul_nonneg (div_nonneg (sub_nonneg.2 hlam_le1) hlam_pos.le) hz_pos.le
      have hexpr : y₀.1 i = rhs k - ((1 - (u (φ k)).2) / (u (φ k)).2) * (u (φ k)).1.2.1 i := by
        dsimp only [rhs]
        field_simp [hlam_pos.ne']
        linarith
      linarith
    have hy₀_nonpos : y₀.1 i ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim
      (Eventually.of_forall hy₀_le)
    linarith [hx₀ i]
  · have h1sub_ne : 1 - lamBar ≠ 0 := sub_ne_zero.2 hlam_lt.ne'
    have hev_lt : ∀ᶠ k in atTop, (u (φ k)).2 < 1 := hlam_lim (Iio_mem_nhds hlam_lt)
    let rhs : ℕ → ℝ := fun k ↦
      ((A + Aᵀ) *ᵥ (u (φ k)).1.1) i + q i - (Aᵀ *ᵥ (u (φ k)).1.2.2) i +
        ((u (φ k)).2 / (1 - (u (φ k)).2)) * ((u (φ k)).1.1 i - y₀.1 i)
    have hrhs_lim : Tendsto rhs atTop
        (𝓝 (((A + Aᵀ) *ᵥ xBar) i + q i - (Aᵀ *ᵥ z₂Bar) i +
          (lamBar / (1 - lamBar)) * (xBar i - y₀.1 i))) :=
      hmid_lim.add ((hlam_lim.div (tendsto_const_nhds.sub hlam_lim) h1sub_ne).mul
        (((continuous_apply i).continuousAt.tendsto.comp hx_lim).sub tendsto_const_nhds))
    have hev_eq : (fun k ↦ (u (φ k)).1.2.1 i) =ᶠ[atTop] rhs := by
      filter_upwards [hev_lt] with k hk
      have h1 := congrFun (congrArg Prod.fst (hu (φ k)).2.2) i
      simp only [kktHomotopy_fst_apply, Pi.add_apply, Pi.sub_apply, Prod.fst_zero,
        Pi.zero_apply] at h1
      have h1sub_pos : 0 < 1 - (u (φ k)).2 := sub_pos.2 hk
      dsimp only [rhs]
      field_simp [h1sub_pos.ne']
      linarith
    exact not_tendsto_atTop_of_tendsto_nhds (hrhs_lim.congr' hev_eq.symm) hz₁_top

/-- **Theorem 3.2 (set boundedness, ``, `homotopy.tex:329-348`)**: Any subset
`S ⊆ Γ_y⁽⁰⁾` (`y₀ ∈ extendedFeasibleSet A q`) whose `x` and `z₂` projections are bounded is
bounded in `ExtPoint n × ℝ`. -/
theorem isBounded_of_bounded_x_z2 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    {S : Set (ExtPoint n × ℝ)}
    (hS : ∀ p ∈ S, p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ p.1 p.2 = 0)
    (hx_bdd : ∃ C₁ : ℝ, ∀ p ∈ S, ‖p.1.1‖ ≤ C₁)
    (hz₂_bdd : ∃ C₂ : ℝ, ∀ p ∈ S, ‖p.1.2.2‖ ≤ C₂) :
    Bornology.IsBounded S := by
  obtain ⟨C₁, hC₁⟩ := hx_bdd
  obtain ⟨C₂, hC₂⟩ := hz₂_bdd
  have hz₁_bdd : ∃ C₃ : ℝ, ∀ p ∈ S, ‖p.1.2.1‖ ≤ C₃ := by
    by_contra hnot
    push Not at hnot
    choose u huS huk using fun k : ℕ ↦ hnot (k : ℝ)
    obtain ⟨C₃, hC₃⟩ := bounded_z1_of_bounded_x_z2 hy₀ (fun k ↦ hS _ (huS k))
      ⟨C₁, fun k ↦ hC₁ _ (huS k)⟩ ⟨C₂, fun k ↦ hC₂ _ (huS k)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C₃
    linarith [hC₃ N, huk N]
  obtain ⟨C₃, hC₃⟩ := hz₁_bdd
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (max C₁ (max C₃ C₂)) 1, fun p hp ↦ ?_⟩
  have hlam : ‖p.2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hS p hp).2.1.1.le]
    exact (hS p hp).2.1.2
  simp only [Prod.norm_def]
  exact max_le_max (max_le_max (hC₁ p hp) (max_le_max (hC₃ p hp) (hC₂ p hp))) hlam

end Theorem3_2

/-! ### Inner-product identity and Corollary 3.1 Case 1 -/

section Case1

/-- Inner-product identity along `kktHomotopy A q y₀ y lam = 0` for `lam ≠ 0`:
`(y₀.1 - y.1) ⬝ᵥ (y.2.1 + Aᵀ *ᵥ y.2.2)` equals
`((1 - lam) / lam) * (((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) ⬝ᵥ (y.2.1 + Aᵀ *ᵥ y.2.2))`. -/
theorem inner_product_identity_homotopyZeroSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ y : ExtPoint n} {lam : ℝ}
    (hzero : kktHomotopy A q y₀ y lam = 0) (hlam : lam ≠ 0) :
    (y₀.1 - y.1) ⬝ᵥ (y.2.1 + Aᵀ *ᵥ y.2.2) =
      ((1 - lam) / lam) *
        (((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) ⬝ᵥ (y.2.1 + Aᵀ *ᵥ y.2.2)) := by
  have hvec : y₀.1 - y.1 =
      ((1 - lam) / lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) := by
    ext i
    have hi := congrFun (congrArg Prod.fst hzero) i
    simp only [kktHomotopy_fst_apply, Pi.add_apply, Pi.sub_apply, Prod.fst_zero,
      Pi.zero_apply] at hi
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hlam]
    linarith
  rw [hvec, smul_dotProduct, smul_eq_mul]

/-- **Corollary 3.1 Case 1 (`homotopy.tex:357-360`)**: When `A` is invertible (`IsUnit A`) and a
sequence `u k ∈ Γ_y⁽⁰⁾` has bounded `x` and `z₁` components and `λᵏ ≤ 1 - δ` (`0 < δ`), its
`z₂` component is bounded. -/
theorem bounded_z2_of_bounded_x_z1_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hA : IsUnit A)
    {u : ℕ → ExtPoint n × ℝ}
    (hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hlam_away : ∀ k, (u k).2 ≤ 1 - δ)
    (hx_bdd : ∃ C₁ : ℝ, ∀ k, ‖(u k).1.1‖ ≤ C₁)
    (hz₁_bdd : ∃ C₃ : ℝ, ∀ k, ‖(u k).1.2.1‖ ≤ C₃) :
    ∃ C₂ : ℝ, ∀ k, ‖(u k).1.2.2‖ ≤ C₂ := by
  have hAT_det : IsUnit Aᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det A).1 hA
  let B : Matrix (Fin n) (Fin n) ℝ := Aᵀ⁻¹
  have hBA : B * Aᵀ = 1 := Matrix.nonsing_inv_mul Aᵀ hAT_det
  obtain ⟨C₁, hC₁⟩ := hx_bdd
  obtain ⟨C₃, hC₃⟩ := hz₁_bdd
  let LB := B.mulVecLin.toContinuousLinearMap
  let LAA := (A + Aᵀ).mulVecLin.toContinuousLinearMap
  let M : ℝ := ‖LAA‖ * C₁ + ‖q‖ + C₃ + (1 / δ) * (C₁ + ‖y₀.1‖)
  refine ⟨‖LB‖ * M, fun k ↦ ?_⟩
  have h1sub : δ ≤ 1 - (u k).2 := by linarith [hlam_away k]
  have h1sub_pos : 0 < 1 - (u k).2 := lt_of_lt_of_le hδ h1sub
  have hAz₂ : Aᵀ *ᵥ (u k).1.2.2 =
      (A + Aᵀ) *ᵥ (u k).1.1 + q - (u k).1.2.1 +
        ((u k).2 / (1 - (u k).2)) • ((u k).1.1 - y₀.1) := by
    ext i
    have hi := congrFun (congrArg Prod.fst (hu k).2.2) i
    simp only [kktHomotopy_fst_apply, Pi.add_apply, Pi.sub_apply, Prod.fst_zero,
      Pi.zero_apply] at hi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1sub_pos.ne']
    linarith
  have hz₂_eq : (u k).1.2.2 =
      LB ((A + Aᵀ) *ᵥ (u k).1.1 + q - (u k).1.2.1 +
        ((u k).2 / (1 - (u k).2)) • ((u k).1.1 - y₀.1)) := by
    change (u k).1.2.2 = B *ᵥ _
    rw [← hAz₂, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hquot_le : |(u k).2 / (1 - (u k).2)| ≤ 1 / δ := by
    rw [abs_of_nonneg (div_nonneg (hu k).2.1.1.le h1sub_pos.le)]
    exact div_le_div₀ zero_le_one (hu k).2.1.2 hδ h1sub
  have hinner_le :
      ‖(A + Aᵀ) *ᵥ (u k).1.1 + q - (u k).1.2.1 +
        ((u k).2 / (1 - (u k).2)) • ((u k).1.1 - y₀.1)‖ ≤ M := by
    have h1 : ‖(A + Aᵀ) *ᵥ (u k).1.1‖ ≤ ‖LAA‖ * C₁ :=
      le_trans (LAA.le_opNorm _) (mul_le_mul_of_nonneg_left (hC₁ k) (norm_nonneg LAA))
    have h2 : ‖((u k).2 / (1 - (u k).2)) • ((u k).1.1 - y₀.1)‖ ≤ (1 / δ) * (C₁ + ‖y₀.1‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hquot_le (le_trans (norm_sub_le _ _) (add_le_add_left (hC₁ k) _))
        (norm_nonneg _) (div_nonneg zero_le_one hδ.le)
    have := norm_add_le ((A + Aᵀ) *ᵥ (u k).1.1 + q - (u k).1.2.1)
      (((u k).2 / (1 - (u k).2)) • ((u k).1.1 - y₀.1))
    have := norm_sub_le ((A + Aᵀ) *ᵥ (u k).1.1 + q) (u k).1.2.1
    have := norm_add_le ((A + Aᵀ) *ᵥ (u k).1.1) q
    dsimp only [M]
    linarith [hC₃ k]
  rw [hz₂_eq]
  exact le_trans (LB.le_opNorm _) (mul_le_mul_of_nonneg_left hinner_le (norm_nonneg LB))

end Case1

/-! ### Unconditional boundedness of the homotopy zero set and corollaries -/

section PathBoundedness

private lemma dotProduct_transpose_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) : v ⬝ᵥ (Aᵀ *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_y0_sub_identity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ y : ExtPoint n} {lam : ℝ} (hzero : kktHomotopy A q y₀ y lam = 0) :
    (1 - lam) * (y₀.1 ⬝ᵥ y.2.1 + (A *ᵥ y₀.1 + q) ⬝ᵥ y.2.2) +
        lam * ((y.1 - y₀.1) ⬝ᵥ (y.1 - y₀.1)) =
      (1 - lam) * ((y₀.1 - y.1) ⬝ᵥ ((A + Aᵀ) *ᵥ y.1 + q) +
        lam * (y₀.1 ⬝ᵥ y₀.2.1 + (A *ᵥ y₀.1 + q) ⬝ᵥ y₀.2.2)) := by
  have h1 : (1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) + lam • (y.1 - y₀.1) = 0 := by
    ext i
    have hi := congrFun (congrArg Prod.fst hzero) i
    simpa [kktHomotopy_fst_apply] using hi
  have hdot : (y₀.1 - y.1) ⬝ᵥ
      ((1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) + lam • (y.1 - y₀.1)) = 0 := by
    rw [h1, dotProduct_zero]
  have h2 : y.1 ⬝ᵥ y.2.1 = lam * (y₀.1 ⬝ᵥ y₀.2.1) := by
    calc
      y.1 ⬝ᵥ y.2.1 = ∑ i : Fin n, y.2.1 i * y.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i : Fin n, lam * (y₀.2.1 i * y₀.1 i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) hzero) i
        simp only [kktHomotopy_snd_fst_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
          sub_eq_zero] at hi
        exact hi
      _ = lam * (y₀.1 ⬝ᵥ y₀.2.1) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h3 : (A *ᵥ y.1 + q) ⬝ᵥ y.2.2 = lam * ((A *ᵥ y₀.1 + q) ⬝ᵥ y₀.2.2) := by
    calc
      (A *ᵥ y.1 + q) ⬝ᵥ y.2.2 = ∑ i : Fin n, y.2.2 i * (A *ᵥ y.1 + q) i := by
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i : Fin n, lam * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) hzero) i
        simp only [kktHomotopy_snd_snd_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at hi
        exact hi
      _ = lam * ((A *ᵥ y₀.1 + q) ⬝ᵥ y₀.2.2) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hAT : (y₀.1 - y.1) ⬝ᵥ (Aᵀ *ᵥ y.2.2) =
    (A *ᵥ y₀.1 + q) ⬝ᵥ y.2.2 - (A *ᵥ y.1 + q) ⬝ᵥ y.2.2 := by
    rw [dotProduct_transpose_mulVec]
    have hsub : A *ᵥ (y₀.1 - y.1) = (A *ᵥ y₀.1 + q) - (A *ᵥ y.1 + q) := by
      ext i
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsub, sub_dotProduct]
  have hz₁_sub : (y₀.1 - y.1) ⬝ᵥ y.2.1 = y₀.1 ⬝ᵥ y.2.1 - y.1 ⬝ᵥ y.2.1 := sub_dotProduct _ _ _
  have hquad : (y₀.1 - y.1) ⬝ᵥ (y.1 - y₀.1) = -((y.1 - y₀.1) ⬝ᵥ (y.1 - y₀.1)) := by
    have hneg : y₀.1 - y.1 = -(y.1 - y₀.1) := by ext i; simp
    rw [hneg, neg_dotProduct]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_sub, dotProduct_sub, hz₁_sub, hAT, h2, h3, hquad] at hdot
  linarith

private lemma bounded_z2_of_bounded_x {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    {u : ℕ → ExtPoint n × ℝ}
    (hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0)
    (hx_bdd : ∃ Cx : ℝ, ∀ k, ‖(u k).1.1‖ ≤ Cx) :
    ∃ Cz₂ : ℝ, ∀ k, ‖(u k).1.2.2‖ ≤ Cz₂ := by
  obtain ⟨hfeas, hz₁₀, hz₂₀⟩ := mem_extendedFeasibleSet.1 hy₀
  obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.1 hfeas
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, fun k ↦ by have h0 : (u k).1.2.2 = 0 := Subsingleton.elim _ _; simp [h0]⟩
  by_contra hnot
  obtain ⟨i, hi_unbdd⟩ := exists_coord_unbdd_of_pi_unbdd hn0 (fun k ↦ (u k).1.2.2)
    (fun k j ↦ ((mem_extendedFeasibleSet.1 (hu k).1).2.2 j).le) hnot
  obtain ⟨φ₁, hφ₁_mono, hφ₁_top⟩ := exists_subseq_tendsto_atTop u (fun p ↦ p.1.2.2 i) hi_unbdd
  obtain ⟨Cx, hCx⟩ := hx_bdd
  let K : Set ((Fin n → ℝ) × ℝ) := Metric.closedBall (0 : Fin n → ℝ) Cx ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hseq_K : ∀ m : ℕ, ((u (φ₁ m)).1.1, (u (φ₁ m)).2) ∈ K := fun m ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hCx (φ₁ m),
     Ioc_subset_Icc_self (hu (φ₁ m)).2.1⟩
  obtain ⟨⟨xBar, lamBar⟩, hlim_K, ψ, hψ_mono, hψ_lim⟩ := hK_comp.tendsto_subseq hseq_K
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hz₂_top : Tendsto (fun k ↦ (u (φ k)).1.2.2 i) atTop atTop :=
    hφ₁_top.comp hψ_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k ↦ (u (φ k)).1.1) atTop (𝓝 xBar) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hlam_lim : Tendsto (fun k ↦ (u (φ k)).2) atTop (𝓝 lamBar) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hlam_mem : lamBar ∈ Icc (0 : ℝ) 1 := hlim_K.2
  let c₀ : ℝ := y₀.1 ⬝ᵥ y₀.2.1 + (A *ᵥ y₀.1 + q) ⬝ᵥ y₀.2.2
  let rhs : ℕ → ℝ := fun k ↦
    (1 - (u (φ k)).2) *
      ((y₀.1 - (u (φ k)).1.1) ⬝ᵥ ((A + Aᵀ) *ᵥ (u (φ k)).1.1 + q) + (u (φ k)).2 * c₀)
  let rhsLim : ℝ :=
    (1 - lamBar) * ((y₀.1 - xBar) ⬝ᵥ ((A + Aᵀ) *ᵥ xBar + q) + lamBar * c₀)
  have hAA_cont : Continuous (fun v : Fin n → ℝ ↦ (A + Aᵀ) *ᵥ v + q) :=
    (A + Aᵀ).mulVecLin.toContinuousLinearMap.continuous.add continuous_const
  have hdot_cont : Continuous (fun v : Fin n → ℝ ↦ (y₀.1 - v) ⬝ᵥ ((A + Aᵀ) *ᵥ v + q)) :=
    Continuous.dotProduct (continuous_const.sub continuous_id) hAA_cont
  have hrhs_lim : Tendsto rhs atTop (𝓝 rhsLim) :=
    (tendsto_const_nhds.sub hlam_lim).mul
      ((hdot_cont.continuousAt.tendsto.comp hx_lim).add (hlam_lim.mul tendsto_const_nhds))
  let lhs₁ : ℕ → ℝ := fun k ↦
    (1 - (u (φ k)).2) *
      (y₀.1 ⬝ᵥ (u (φ k)).1.2.1 + (A *ᵥ y₀.1 + q) ⬝ᵥ (u (φ k)).1.2.2)
  let lhs₂ : ℕ → ℝ := fun k ↦
    (u (φ k)).2 * (((u (φ k)).1.1 - y₀.1) ⬝ᵥ ((u (φ k)).1.1 - y₀.1))
  have hlhs₁_nonneg : ∀ k : ℕ, 0 ≤ lhs₁ k := fun k ↦ by
    have h1 : 0 ≤ 1 - (u (φ k)).2 := sub_nonneg.2 (hu (φ k)).2.1.2
    have h2 : 0 ≤ y₀.1 ⬝ᵥ (u (φ k)).1.2.1 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx₀ j).le
        ((mem_extendedFeasibleSet.1 (hu (φ k)).1).2.1 j).le
    have h3 : 0 ≤ (A *ᵥ y₀.1 + q) ⬝ᵥ (u (φ k)).1.2.2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAx₀ j).le
        ((mem_extendedFeasibleSet.1 (hu (φ k)).1).2.2 j).le
    exact mul_nonneg h1 (add_nonneg h2 h3)
  have hlhs₂_nonneg : ∀ k : ℕ, 0 ≤ lhs₂ k := fun k ↦
    mul_nonneg (hu (φ k)).2.1.1.le (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
  have hid : ∀ k : ℕ, lhs₁ k + lhs₂ k = rhs k := fun k ↦
    dotProduct_y0_sub_identity (hu (φ k)).2.2
  rcases eq_or_lt_of_le hlam_mem.2 with rfl | hlam_lt
  · have hrhs_zero : Tendsto rhs atTop (𝓝 0) := by
      simpa [rhsLim] using hrhs_lim
    have hlhs₂_zero : Tendsto lhs₂ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
        hlhs₂_nonneg (fun k ↦ by linarith [hlhs₁_nonneg k, hid k])
    have hsq_cont : Continuous (fun v : Fin n → ℝ ↦ (v - y₀.1) ⬝ᵥ (v - y₀.1)) :=
      (continuous_id.sub continuous_const).dotProduct (continuous_id.sub continuous_const)
    have hlhs₂_lim : Tendsto lhs₂ atTop (𝓝 (1 * ((xBar - y₀.1) ⬝ᵥ (xBar - y₀.1)))) :=
      hlam_lim.mul (hsq_cont.continuousAt.tendsto.comp hx_lim)
    have hsq_zero : (xBar - y₀.1) ⬝ᵥ (xBar - y₀.1) = 0 := by
      simpa using tendsto_nhds_unique hlhs₂_lim hlhs₂_zero
    have hxBar_eq : xBar = y₀.1 := by
      ext j
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ mul_self_nonneg (xBar m - y₀.1 m)).1
        hsq_zero j (Finset.mem_univ j)
      exact sub_eq_zero.1 (mul_self_eq_zero.1 hsum0)
    have hAx_cont : Continuous (fun v : Fin n → ℝ ↦ (A *ᵥ v + q) i) :=
      (continuous_apply i).comp (A.mulVecLin.toContinuousLinearMap.continuous.add continuous_const)
    have hAx_lim : Tendsto (fun k ↦ (A *ᵥ (u (φ k)).1.1 + q) i) atTop (𝓝 ((A *ᵥ y₀.1 + q) i)) := by
      have hlim := hAx_cont.continuousAt.tendsto.comp hx_lim
      rw [hxBar_eq] at hlim
      exact hlim
    have hz₂_eq : (fun k ↦ (u (φ k)).1.2.2 i) =
        fun k ↦ ((u (φ k)).2 * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i)) / (A *ᵥ (u (φ k)).1.1 + q) i := by
      ext k
      have h22 := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) (hu (φ k)).2.2) i
      simp only [kktHomotopy_snd_snd_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at h22
      have hAx_pos : 0 < (A *ᵥ (u (φ k)).1.1 + q) i :=
        (mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu (φ k)).1).1).2 i
      field_simp [hAx_pos.ne']
      linarith
    have hz₂_lim : Tendsto (fun k ↦ (u (φ k)).1.2.2 i) atTop (𝓝 (y₀.2.2 i)) := by
      rw [hz₂_eq]
      have hlim :=
        (hlam_lim.mul (tendsto_const_nhds (x := y₀.2.2 i * (A *ᵥ y₀.1 + q) i))).div hAx_lim
          (hAx₀ i).ne'
      have hval : 1 * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i) / (A *ᵥ y₀.1 + q) i = y₀.2.2 i := by
        rw [one_mul, mul_div_cancel_right₀ _ (hAx₀ i).ne']
      rw [hval] at hlim
      exact hlim
    exact not_tendsto_atTop_of_tendsto_nhds hz₂_lim hz₂_top
  · have hc_pos : 0 < (1 - lamBar) / 2 := by linarith
    have hev_lam : ∀ᶠ k in atTop, (u (φ k)).2 < (1 + lamBar) / 2 :=
      hlam_lim (Iio_mem_nhds (by linarith))
    have hev_rhs : ∀ᶠ k in atTop, rhs k < rhsLim + 1 :=
      hrhs_lim (Iio_mem_nhds (by linarith))
    have hev_top : ∀ᶠ k in atTop, (rhsLim + 1) / (((1 - lamBar) / 2) * (A *ᵥ y₀.1 + q) i) <
        (u (φ k)).1.2.2 i :=
      hz₂_top (Ioi_mem_atTop _)
    obtain ⟨k, hk_lam, hk_rhs, hk_top⟩ := (hev_lam.and (hev_rhs.and hev_top)).exists
    have h1sub : (1 - lamBar) / 2 ≤ 1 - (u (φ k)).2 := by linarith
    have hterm_le : (A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i ≤
        y₀.1 ⬝ᵥ (u (φ k)).1.2.1 + (A *ᵥ y₀.1 + q) ⬝ᵥ (u (φ k)).1.2.2 := by
      have hs1 : 0 ≤ y₀.1 ⬝ᵥ (u (φ k)).1.2.1 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx₀ j).le
          ((mem_extendedFeasibleSet.1 (hu (φ k)).1).2.1 j).le
      have hs2 : (A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i ≤ (A *ᵥ y₀.1 + q) ⬝ᵥ (u (φ k)).1.2.2 :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hAx₀ j).le
          ((mem_extendedFeasibleSet.1 (hu (φ k)).1).2.2 j).le) (Finset.mem_univ i)
      linarith
    have hprod_pos : 0 < ((1 - lamBar) / 2) * (A *ᵥ y₀.1 + q) i := mul_pos hc_pos (hAx₀ i)
    have hbound1 : ((1 - lamBar) / 2) * ((A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i) ≤ lhs₁ k := by
      have hz₂_pos : 0 ≤ (A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i :=
        mul_nonneg (hAx₀ i).le ((mem_extendedFeasibleSet.1 (hu (φ k)).1).2.2 i).le
      calc
        ((1 - lamBar) / 2) * ((A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i)
          ≤ (1 - (u (φ k)).2) * ((A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i) :=
            mul_le_mul_of_nonneg_right h1sub hz₂_pos
        _ ≤ lhs₁ k := mul_le_mul_of_nonneg_left hterm_le (sub_nonneg.2 (hu (φ k)).2.1.2)
    have hbound2 : ((1 - lamBar) / 2) * (A *ᵥ y₀.1 + q) i * (u (φ k)).1.2.2 i < rhsLim + 1 := by
      linarith [hid k, hlhs₂_nonneg k]
    rw [div_lt_iff₀ hprod_pos] at hk_top
    linarith

/-- **Boundedness from bounded `x`**: Any sequence `u k ∈ Γ_y⁽⁰⁾` (`y₀ ∈ extendedFeasibleSet A q`)
whose `x`-component is bounded is uniformly bounded in `ExtPoint n × ℝ`, without requiring
`IsUnit A` or extra bounds on `z₁` or `z₂`. -/
theorem bounded_homotopyZeroSet_of_bounded_x {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {y₀ : ExtPoint n}
    (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    {u : ℕ → ExtPoint n × ℝ}
    (hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0)
    (hx_bdd : ∃ Cx : ℝ, ∀ k, ‖(u k).1.1‖ ≤ Cx) :
    ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C := by
  obtain ⟨Cx, hCx⟩ := hx_bdd
  obtain ⟨Cz₂, hCz₂⟩ := bounded_z2_of_bounded_x hy₀ hu ⟨Cx, hCx⟩
  obtain ⟨Cz₁, hCz₁⟩ := bounded_z1_of_bounded_x_z2 hy₀ hu ⟨Cx, hCx⟩ ⟨Cz₂, hCz₂⟩
  refine ⟨max (max Cx (max Cz₁ Cz₂)) 1, fun k ↦ ?_⟩
  have hlam : ‖(u k).2‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hu k).2.1.1.le]
    exact (hu k).2.1.2
  simp only [Prod.norm_def]
  exact max_le_max (max_le_max (hCx k) (max_le_max (hCz₁ k) (hCz₂ k))) hlam

/-- **Corollary 3.1 (``, `homotopy.tex:350-352`) & unnumbered Corollary
(`homotopy.tex:405-407`)**: When `A` is invertible (`IsUnit A`) and `y₀ ∈ extendedFeasibleSet A q`,
any sequence `u k ∈ Γ_y⁽⁰⁾` whose `x`-component is bounded is uniformly bounded in
`ExtPoint n × ℝ`. -/
theorem bounded_homotopyZeroSet_of_isUnit_and_bounded_x {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {y₀ : ExtPoint n}
    (hA : IsUnit A) (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    {u : ℕ → ExtPoint n × ℝ}
    (hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0)
    (hx_bdd : ∃ Cx : ℝ, ∀ k, ‖(u k).1.1‖ ≤ Cx) :
    ∃ C : ℝ, ∀ k, ‖u k‖ ≤ C := by
  by_cases hcase1 :
      (∃ δ : ℝ, 0 < δ ∧ ∀ k, (u k).2 ≤ 1 - δ) ∧ ∃ Cz₁ : ℝ, ∀ k, ‖(u k).1.2.1‖ ≤ Cz₁
  · rcases hcase1 with ⟨⟨δ, hδ, hlam_away⟩, ⟨Cz₁, hCz₁⟩⟩
    obtain ⟨Cx, hCx⟩ := hx_bdd
    obtain ⟨Cz₂, hCz₂⟩ := bounded_z2_of_bounded_x_z1_of_isUnit hA hu hδ hlam_away
      ⟨Cx, hCx⟩ ⟨Cz₁, hCz₁⟩
    refine ⟨max (max Cx (max Cz₁ Cz₂)) 1, fun k ↦ ?_⟩
    have hlam : ‖(u k).2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hu k).2.1.1.le]
      exact (hu k).2.1.2
    simp only [Prod.norm_def]
    exact max_le_max (max_le_max (hCx k) (max_le_max (hCz₁ k) (hCz₂ k))) hlam
  · exact bounded_homotopyZeroSet_of_bounded_x hy₀ hu hx_bdd

private lemma dotProduct_xi_identity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ y : ExtPoint n} {lam : ℝ} (hzero : kktHomotopy A q y₀ y lam = 0) (hlam : 0 < lam)
    (hx : ∀ i, 0 < y.1 i) (hAx : ∀ i, 0 < (A *ᵥ y.1 + q) i) (ξ : Fin n → ℝ) :
    ((1 - lam) / lam) * (ξ ⬝ᵥ (A *ᵥ y.1 + q) + (A *ᵥ ξ) ⬝ᵥ y.1) + ξ ⬝ᵥ y.1 =
      (1 - lam) * ((∑ i : Fin n, ξ i * (y₀.2.1 i * y₀.1 i / y.1 i)) +
        (∑ j : Fin n, (A *ᵥ ξ) j * (y₀.2.2 j * (A *ᵥ y₀.1 + q) j / (A *ᵥ y.1 + q) j))) +
        ξ ⬝ᵥ y₀.1 := by
  have h1 : (1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) + lam • (y.1 - y₀.1) = 0 := by
    ext i
    have hi := congrFun (congrArg Prod.fst hzero) i
    simpa [kktHomotopy_fst_apply] using hi
  have hdot : ξ ⬝ᵥ
      ((1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) + lam • (y.1 - y₀.1)) = 0 := by
    rw [h1, dotProduct_zero]
  have hlin : (A + Aᵀ) *ᵥ y.1 + q = (A *ᵥ y.1 + q) + Aᵀ *ᵥ y.1 := by
    ext i
    simp only [add_mulVec, Pi.add_apply]
    ring
  have h2 : ξ ⬝ᵥ y.2.1 = lam * ∑ i : Fin n, ξ i * (y₀.2.1 i * y₀.1 i / y.1 i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) hzero) i
    simp only [kktHomotopy_snd_fst_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply,
      sub_eq_zero] at hi
    have hdiv2 : y.2.1 i = lam * (y₀.2.1 i * y₀.1 i) / y.1 i := eq_div_of_mul_eq (hx i).ne' hi
    rw [hdiv2]
    ring
  have h3 : (A *ᵥ ξ) ⬝ᵥ y.2.2 =
      lam * ∑ j : Fin n, (A *ᵥ ξ) j * (y₀.2.2 j * (A *ᵥ y₀.1 + q) j / (A *ᵥ y.1 + q) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) hzero) j
    simp only [kktHomotopy_snd_snd_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at hj
    have hdiv3 : y.2.2 j = lam * (y₀.2.2 j * (A *ᵥ y₀.1 + q) j) / (A *ᵥ y.1 + q) j :=
      eq_div_of_mul_eq (hAx j).ne' hj
    rw [hdiv3]
    ring
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_sub, dotProduct_sub, hlin, dotProduct_add, dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec, h2, h3, dotProduct_sub] at hdot
  have hdiv : ((1 - lam) * (ξ ⬝ᵥ (A *ᵥ y.1 + q) + (A *ᵥ ξ) ⬝ᵥ y.1 -
      lam * ∑ i : Fin n, ξ i * (y₀.2.1 i * y₀.1 i / y.1 i) -
      lam * ∑ j : Fin n, (A *ᵥ ξ) j * (y₀.2.2 j * (A *ᵥ y₀.1 + q) j / (A *ᵥ y.1 + q) j)) +
      lam * (ξ ⬝ᵥ y.1 - ξ ⬝ᵥ y₀.1)) / lam = 0 := by
    rw [hdot, zero_div]
  field_simp [hlam.ne'] at hdiv ⊢
  linarith

/-- **Unconditional boundedness (`Theorem `, `homotopy.tex:410-415`)**: For any
matrix `A : Matrix (Fin n) (Fin n) ℝ`, vector `q : Fin n → ℝ`, and initial point
`y₀ ∈ extendedFeasibleSet A q`, the homotopy zero-solution set in `ℱ₁ × (0, 1]` is bounded. -/
theorem isBounded_kktHomotopyZeroLocus {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    Bornology.IsBounded
      {p : ExtPoint n × ℝ |
        p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0} := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun p hp ↦ ?_⟩
    have hp1 : p.1 = 0 := Subsingleton.elim _ _
    have hlam : ‖p.2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg hp.2.1.1.le]
      exact hp.2.1.2
    have hn1 : ‖p.1‖ ≤ 1 := by simp [hp1]
    simp only [Prod.norm_def]
    exact max_le hn1 hlam
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  by_contra hnot
  rw [isBounded_iff_forall_norm_le] at hnot
  push Not at hnot
  choose u hu_mem hu_norm using fun k : ℕ ↦ hnot (k : ℝ)
  have hu : ∀ k, (u k).1 ∈ extendedFeasibleSet A q ∧ (u k).2 ∈ Ioc (0 : ℝ) 1 ∧
      kktHomotopy A q y₀ (u k).1 (u k).2 = 0 := fun k ↦ hu_mem k
  by_cases hx_bdd : ∃ Cx : ℝ, ∀ k, ‖(u k).1.1‖ ≤ Cx
  · obtain ⟨C, hC⟩ := bounded_homotopyZeroSet_of_bounded_x hy₀ hu hx_bdd
    obtain ⟨N, hN⟩ := exists_nat_gt C
    linarith [hC N, hu_norm N]
  · let s : ℕ → ℝ := fun k ↦ ∑ i : Fin n, (u k).1.1 i
    have hs_pos : ∀ k, 0 < s k := fun k ↦
      Finset.sum_pos (fun i _ ↦ (mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu k).1).1).1 i)
        Finset.univ_nonempty
    have hx_le_s : ∀ k, ‖(u k).1.1‖ ≤ s k := fun k ↦ by
      rw [pi_norm_le_iff_of_nonneg (hs_pos k).le]
      intro i
      have hxi : 0 ≤ (u k).1.1 i :=
        ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu k).1).1).1 i).le
      rw [Real.norm_of_nonneg hxi]
      exact Finset.single_le_sum (fun j _ ↦
        ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu k).1).1).1 j).le) (Finset.mem_univ i)
    have hs_unbdd : ∀ M : ℝ, ∃ k : ℕ, M < s k := fun M ↦ by
      push Not at hx_bdd
      obtain ⟨k, hk⟩ := hx_bdd M
      exact ⟨k, lt_of_lt_of_le hk (hx_le_s k)⟩
    obtain ⟨φ₁, hφ₁_mono, hφ₁_top⟩ := exists_subseq_tendsto_atTop (fun k ↦ k) s hs_unbdd
    let v : ℕ → Fin n → ℝ := fun m ↦ (s (φ₁ m))⁻¹ • (u (φ₁ m)).1.1
    have hv_nonneg : ∀ m i, 0 ≤ v m i := fun m i ↦
      mul_nonneg (inv_nonneg.2 (hs_pos (φ₁ m)).le)
        ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu (φ₁ m)).1).1).1 i).le
    have hv_sum : ∀ m, ∑ i : Fin n, v m i = 1 := fun m ↦ by
      simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (hs_pos (φ₁ m)).ne'
    have hv_ball : ∀ m, v m ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_of_nonneg (hv_nonneg m i), ← hv_sum m]
      exact Finset.single_le_sum (fun j _ ↦ hv_nonneg m j) (Finset.mem_univ i)
    obtain ⟨ξ, _, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) 1).tendsto_subseq hv_ball
    let φ : ℕ → ℕ := φ₁ ∘ ψ
    have hs_top : Tendsto (fun k ↦ s (φ k)) atTop atTop := hφ₁_top.comp hψ_mono.tendsto_atTop
    have hv_lim : Tendsto (fun k ↦ v (ψ k)) atTop (𝓝 ξ) := hψ_lim
    have hξ_nonneg : ∀ i, 0 ≤ ξ i := fun i ↦
      ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hv_lim)
        (Eventually.of_forall fun k ↦ hv_nonneg (ψ k) i)
    have hξ_sum : ∑ i : Fin n, ξ i = 1 := by
      have hlim1 : Tendsto (fun k ↦ ∑ i : Fin n, v (ψ k) i) atTop (𝓝 (∑ i : Fin n, ξ i)) :=
        tendsto_finsetSum Finset.univ fun i _ ↦
          (continuous_apply i).continuousAt.tendsto.comp hv_lim
      have hlim2 : Tendsto (fun k ↦ ∑ i : Fin n, v (ψ k) i) atTop (𝓝 1) := by
        simp [hv_sum]
      exact tendsto_nhds_unique hlim1 hlim2
    have hξ_dot_pos : 0 < ξ ⬝ᵥ ξ := by
      have hex : ∃ i₀ : Fin n, 0 < ξ i₀ := by
        by_contra hnone
        push Not at hnone
        have hsum0 : ∑ i : Fin n, ξ i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hξ_nonneg i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hsingle : ξ i₀ * ξ i₀ ≤ ξ ⬝ᵥ ξ :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (ξ j)) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (mul_pos hi₀ hi₀) hsingle
    have hinv_s_zero : Tendsto (fun k ↦ (s (φ k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hs_top
    have hA_cont : Continuous (fun w : Fin n → ℝ ↦ A *ᵥ w) :=
      A.mulVecLin.toContinuousLinearMap.continuous
    have hAξ_nonneg : ∀ j, 0 ≤ (A *ᵥ ξ) j := fun j ↦ by
      have hlim : Tendsto (fun k ↦ (A *ᵥ v (ψ k)) j +
        (s (φ k))⁻¹ * q j) atTop (𝓝 ((A *ᵥ ξ) j)) := by
        simpa using ((continuous_apply j).continuousAt.tendsto.comp
          (hA_cont.continuousAt.tendsto.comp hv_lim)).add (hinv_s_zero.mul tendsto_const_nhds)
      refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hAx_pos : 0 < (A *ᵥ (u (φ k)).1.1 + q) j :=
        (mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu (φ k)).1).1).2 j
      have hmul_eq : (A *ᵥ v (ψ k)) j + (s (φ k))⁻¹ * q j =
          (s (φ k))⁻¹ * (A *ᵥ (u (φ k)).1.1 + q) j := by
        simp only [v, φ, Function.comp_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
        ring
      rw [hmul_eq]
      exact mul_nonneg (inv_nonneg.2 (hs_pos (φ k)).le) hAx_pos.le
    obtain ⟨hfeas₀, hz₁₀, hz₂₀⟩ := mem_extendedFeasibleSet.1 hy₀
    obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.1 hfeas₀
    let sum1 : ℕ → ℝ := fun k ↦
      ∑ i : Fin n, ξ i * (y₀.2.1 i * y₀.1 i / (u (φ k)).1.1 i)
    let sum2 : ℕ → ℝ := fun k ↦
      ∑ j : Fin n, (A *ᵥ ξ) j * (y₀.2.2 j * (A *ᵥ y₀.1 + q) j / (A *ᵥ (u (φ k)).1.1 + q) j)
    have hsum1_lim : Tendsto sum1 atTop (𝓝 0) := by
      have hzero : (∑ _i : Fin n, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← hzero]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      by_cases hξi : ξ i = 0
      · simp [hξi]
      · have hξi_pos : 0 < ξ i := (hξ_nonneg i).lt_of_ne' hξi
        have hx_top : Tendsto (fun k ↦ (u (φ k)).1.1 i) atTop atTop := by
          have heq : (fun k ↦ (u (φ k)).1.1 i) = fun k ↦ s (φ k) * v (ψ k) i := by
            ext k
            simp only [v, φ, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
            have hne0 : s (φ₁ (ψ k)) ≠ 0 := (hs_pos _).ne'
            field_simp [hne0]
          rw [heq]
          exact hs_top.atTop_mul_pos hξi_pos ((continuous_apply i).continuousAt.tendsto.comp hv_lim)
        simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hx_top)
    have hsum2_lim : Tendsto sum2 atTop (𝓝 0) := by
      have hzero : (∑ _j : Fin n, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← hzero]
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      by_cases hAξj : (A *ᵥ ξ) j = 0
      · simp [hAξj]
      · have hAξj_pos : 0 < (A *ᵥ ξ) j := (hAξ_nonneg j).lt_of_ne' hAξj
        have hAx_top : Tendsto (fun k ↦ (A *ᵥ (u (φ k)).1.1 + q) j) atTop atTop := by
          have hlim_v : Tendsto (fun k ↦ (A *ᵥ v (ψ k)) j + (s (φ k))⁻¹ * q j) atTop
              (𝓝 ((A *ᵥ ξ) j)) := by
            simpa using ((continuous_apply j).continuousAt.tendsto.comp
              (hA_cont.continuousAt.tendsto.comp hv_lim)).add (hinv_s_zero.mul tendsto_const_nhds)
          have heq : (fun k ↦ (A *ᵥ (u (φ k)).1.1 + q) j) =
              fun k ↦ s (φ k) * ((A *ᵥ v (ψ k)) j + (s (φ k))⁻¹ * q j) := by
            ext k
            simp only [v, φ, Function.comp_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul,
              Pi.add_apply]
            have hne0 : s (φ₁ (ψ k)) ≠ 0 := (hs_pos _).ne'
            field_simp [hne0]
          rw [heq]
          exact hs_top.atTop_mul_pos hAξj_pos hlim_v
        simpa using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hAx_top)
    let rhs : ℕ → ℝ := fun k ↦ (1 - (u (φ k)).2) * (sum1 k + sum2 k) + ξ ⬝ᵥ y₀.1
    have hrem_zero : Tendsto (fun k ↦ (1 - (u (φ k)).2) * (sum1 k + sum2 k)) atTop (𝓝 0) := by
      have hsum_nonneg : ∀ k, 0 ≤ sum1 k + sum2 k := fun k ↦ by
        refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
        · exact mul_nonneg (hξ_nonneg i) (div_nonneg (mul_nonneg (hz₁₀ i).le (hx₀ i).le)
            ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu (φ k)).1).1).1 i).le)
        · exact mul_nonneg (hAξ_nonneg j) (div_nonneg (mul_nonneg (hz₂₀ j).le (hAx₀ j).le)
            ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 (hu (φ k)).1).1).2 j).le)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsum1_lim.add hsum2_lim)
        (fun k ↦ mul_nonneg (sub_nonneg.2 (hu (φ k)).2.1.2) (hsum_nonneg k))
        (fun k ↦ by
          have h1 : 1 - (u (φ k)).2 ≤ 1 := by linarith [(hu (φ k)).2.1.1]
          simpa using mul_le_mul_of_nonneg_right h1 (hsum_nonneg k))
    have hrhs_lim : Tendsto rhs atTop (𝓝 (ξ ⬝ᵥ y₀.1)) := by
      simpa [rhs] using hrem_zero.add tendsto_const_nhds
    let lhs : ℕ → ℝ := fun k ↦
      ((1 - (u (φ k)).2) / (u (φ k)).2) *
        (ξ ⬝ᵥ (A *ᵥ (u (φ k)).1.1 + q) + (A *ᵥ ξ) ⬝ᵥ (u (φ k)).1.1) + ξ ⬝ᵥ (u (φ k)).1.1
    have hlhs_eq : lhs = rhs := by
      ext k
      have hk := hu (φ k)
      exact dotProduct_xi_identity hk.2.2 hk.2.1.1
        (mem_feasibleSet.1 (mem_extendedFeasibleSet.1 hk.1).1).1
        (mem_feasibleSet.1 (mem_extendedFeasibleSet.1 hk.1).1).2 ξ
    have hlhs_ge : ∀ k, ξ ⬝ᵥ (u (φ k)).1.1 ≤ lhs k := fun k ↦ by
      have hk := hu (φ k)
      have hquot : 0 ≤ (1 - (u (φ k)).2) / (u (φ k)).2 :=
        div_nonneg (sub_nonneg.2 hk.2.1.2) hk.2.1.1.le
      have hd1 : 0 ≤ ξ ⬝ᵥ (A *ᵥ (u (φ k)).1.1 + q) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hξ_nonneg j)
          ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 hk.1).1).2 j).le
      have hd2 : 0 ≤ (A *ᵥ ξ) ⬝ᵥ (u (φ k)).1.1 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hAξ_nonneg j)
          ((mem_feasibleSet.1 (mem_extendedFeasibleSet.1 hk.1).1).1 j).le
      have hterm : 0 ≤ ((1 - (u (φ k)).2) / (u (φ k)).2) *
          (ξ ⬝ᵥ (A *ᵥ (u (φ k)).1.1 + q) + (A *ᵥ ξ) ⬝ᵥ (u (φ k)).1.1) :=
        mul_nonneg hquot (add_nonneg hd1 hd2)
      dsimp only [lhs]
      linarith
    have hdot_top : Tendsto (fun k ↦ ξ ⬝ᵥ (u (φ k)).1.1) atTop atTop := by
      have heq : (fun k ↦ ξ ⬝ᵥ (u (φ k)).1.1) = fun k ↦ s (φ k) * (ξ ⬝ᵥ v (ψ k)) := by
        ext k
        simp only [v, φ, Function.comp_apply, dotProduct_smul, smul_eq_mul]
        have hne0 : s (φ₁ (ψ k)) ≠ 0 := (hs_pos _).ne'
        field_simp [hne0]
      rw [heq]
      have hdot_cont : Continuous (fun w : Fin n → ℝ ↦ ξ ⬝ᵥ w) :=
        continuous_const.dotProduct continuous_id
      exact hs_top.atTop_mul_pos hξ_dot_pos (hdot_cont.continuousAt.tendsto.comp hv_lim)
    have hlhs_top : Tendsto lhs atTop atTop := tendsto_atTop_mono hlhs_ge hdot_top
    rw [hlhs_eq] at hlhs_top
    exact not_tendsto_atTop_of_tendsto_nhds hrhs_lim hlhs_top

/-- **Remark `` (`homotopy.tex:402-404`)** on the explicit zero-locus: for
`y₀ ∈ extendedFeasibleSet A q`, the homotopy zero-locus in `ℱ₁ × (0, 1]` is bounded in a
neighborhood of `λ = 1`. -/
theorem bounded_kktHomotopyZeroLocus_near_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ p : ExtPoint n × ℝ,
      p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0 →
      1 - δ ≤ p.2 → ‖p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isBounded_kktHomotopyZeroLocus hy₀)
  exact ⟨1 / 2, by norm_num, C, fun p hp _ ↦ hC p hp⟩

/-- **Theorem `` (`homotopy.tex:369-401`)** on the explicit zero-locus: if the
homotopy zero-locus in `ℱ₁ × (0, 1]` (`y₀ ∈ extendedFeasibleSet A q`) were unbounded, then there
would exist `(ξ, η, ζ) ∈ ℝⁿ₊ × ℝⁿ₊ × ℝⁿ₊` with `eᵀ ξ = 1` and `ξᵀ A ξ ≤ 0`. -/
theorem unbounded_kktHomotopyZeroLocus_exists_dir {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hunbdd : ¬ Bornology.IsBounded
      {p : ExtPoint n × ℝ |
        p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0}) :
    ∃ (ξ η ζ : Fin n → ℝ), (∀ i, 0 ≤ ξ i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, 0 ≤ ζ i) ∧
      (∑ i, ξ i = 1) ∧ ξ ⬝ᵥ (A *ᵥ ξ) ≤ 0 :=
  absurd (isBounded_kktHomotopyZeroLocus hy₀) hunbdd

/-- Non-vacuity witness for `isBounded_kktHomotopyZeroLocus`: Example 4.1's `2 × 2` system has
`y₀ ∈ extendedFeasibleSet A q`, `(y₀, 1) ∈ homotopyZeroSet A q y₀`, and a bounded
homotopy zero-locus. -/
theorem isBounded_kktHomotopyZeroLocus_ex1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (y₀ : ExtPoint 2),
      y₀ ∈ extendedFeasibleSet A q ∧
      (y₀, (1 : ℝ)) ∈ homotopyZeroSet A q y₀ ∧
      Bornology.IsBounded
        {p : ExtPoint 2 × ℝ |
          p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧
          kktHomotopy A q y₀ p.1 p.2 = 0} := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 3, -1]
  let q : Fin 2 → ℝ := ![1, -1 / 2]
  let y₀ : ExtPoint 2 := (![2 / 5, 1 / 10], ![1, 1], ![1, 1])
  have hy₀ : y₀ ∈ extendedFeasibleSet A q := by
    rw [mem_extendedFeasibleSet, mem_feasibleSet]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Fin.forall_fin_two]; constructor <;> norm_num [y₀]
    · rw [Fin.forall_fin_two]
      simp only [Fin.sum_univ_two, mulVec, dotProduct, A, q, y₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
      constructor <;> norm_num
    · rw [Fin.forall_fin_two]; constructor <;> norm_num [y₀]
    · rw [Fin.forall_fin_two]; constructor <;> norm_num [y₀]
  exact ⟨A, q, y₀, hy₀, self_one_mem_homotopyZeroSet hy₀, isBounded_kktHomotopyZeroLocus hy₀⟩

private lemma homotopyZeroSet_eq_locus {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) :
    homotopyZeroSet A q y₀ =
      {p : ExtPoint n × ℝ |
        p.1 ∈ extendedFeasibleSet A q ∧ p.2 ∈ Ioc (0 : ℝ) 1 ∧ kktHomotopy A q y₀ p.1 p.2 = 0} := by
  ext p
  exact mem_homotopyZeroSet

/-- **Theorem `` (`homotopy.tex:410-415`)**: For any matrix
`A : Matrix (Fin n) (Fin n) ℝ`, vector `q : Fin n → ℝ`, and initial point
`y₀ ∈ extendedFeasibleSet A q`, `homotopyZeroSet A q y₀` is unconditionally bounded. -/
theorem isBounded_homotopyZeroSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    Bornology.IsBounded (homotopyZeroSet A q y₀) := by
  rw [homotopyZeroSet_eq_locus]
  exact isBounded_kktHomotopyZeroLocus hy₀

/-- **Remark `` (`homotopy.tex:402-404`)**: For `y₀ ∈ extendedFeasibleSet A q`,
`homotopyZeroSet A q y₀` is bounded in a neighborhood of `λ = 1`. -/
theorem bounded_homotopyZeroSet_near_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ p ∈ homotopyZeroSet A q y₀, 1 - δ ≤ p.2 → ‖p‖ ≤ C := by
  obtain ⟨δ, hδ, C, hC⟩ := bounded_kktHomotopyZeroLocus_near_one hy₀
  exact ⟨δ, hδ, C, fun p hp ↦ hC p (mem_homotopyZeroSet.mp hp)⟩

/-- **Theorem `` (`homotopy.tex:369-401`)**: If `homotopyZeroSet A q y₀` were
unbounded for `y₀ ∈ extendedFeasibleSet A q`, there would exist `(ξ, η, ζ) ∈ ℝⁿ₊³` with
`∑ i, ξ i = 1` and `ξ ⬝ᵥ (A *ᵥ ξ) ≤ 0`. -/
theorem unbounded_homotopyZeroSet_exists_dir {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hunbdd : ¬ Bornology.IsBounded (homotopyZeroSet A q y₀)) :
    ∃ (ξ η ζ : Fin n → ℝ), (∀ i, 0 ≤ ξ i) ∧ (∀ i, 0 ≤ η i) ∧ (∀ i, 0 ≤ ζ i) ∧
      (∑ i, ξ i = 1) ∧ ξ ⬝ᵥ (A *ᵥ ξ) ≤ 0 :=
  absurd (isBounded_homotopyZeroSet hy₀) hunbdd

/-- Non-vacuity witness for `isBounded_homotopyZeroSet` on Example 4.1's `2 × 2` system. -/
theorem isBounded_homotopyZeroSet_ex1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (y₀ : ExtPoint 2),
      y₀ ∈ extendedFeasibleSet A q ∧
      (y₀, (1 : ℝ)) ∈ homotopyZeroSet A q y₀ ∧
      Bornology.IsBounded (homotopyZeroSet A q y₀) := by
  obtain ⟨A, q, y₀, hy₀, hself, hbdd⟩ := isBounded_kktHomotopyZeroLocus_ex1_witness
  refine ⟨A, q, y₀, hy₀, hself, ?_⟩
  rw [homotopyZeroSet_eq_locus]
  exact hbdd

end PathBoundedness

end Papers.arxiv_2108_06497
