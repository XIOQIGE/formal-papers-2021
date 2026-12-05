module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Satya Bagchi, Debmalya Sain,
   "Birkhoff-James orthogonality in complex Banach spaces and Bhatia-\v{S}emrl Theorem
   revisited", arXiv:2109.12775, https://arxiv.org/abs/2109.12775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12775.Basic
public import Papers.arxiv_2109_12775.Smoothness

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Directional Orthogonality in Hilbert Spaces, Toeplitz-Hausdorff, and Bhatia-Šemrl

This module formalizes Section 4 (and Theorem 1.3) of Roy, Bagchi, and Sain,
*Birkhoff-James orthogonality in complex Banach spaces and Bhatia-Šemrl Theorem revisited*
(`arXiv:2109.12775`), establishing the inner-product characterization of directional
orthogonality in complex Hilbert spaces, the generalized Toeplitz-Hausdorff convexity theorem,
and the Bhatia-Šemrl Theorem.

## Main declarations

* `Papers.arxiv_2109_12775.dirOrthogonal_hilbert_iff`: Theorem 4.1.
* `Papers.arxiv_2109_12775.dirOrthogonal_hilbert_symm`: Corollary 4.2.
* `Papers.arxiv_2109_12775.birkhoffOrthogonal_op_iff_forall_dirOrthogonal`: Theorem 4.3.
* `Papers.arxiv_2109_12775.normAttainmentSubmodule` and
  `isConnected_normAttainmentSet`: Sain-Paul subspace structure of $M_T$ in Hilbert spaces.
* `Papers.arxiv_2109_12775.birkhoffOrthogonal_op_hilbert_iff_forall_dir`: Corollary 4.4.
* `Papers.arxiv_2109_12775.convex_generalizedNumericalRange`: Theorem 4.5 (generalized
  Toeplitz-Hausdorff Theorem).
* `Papers.arxiv_2109_12775.normAttainmentSet_empty_or_convex_image`: Corollary 4.6.
* `Papers.arxiv_2109_12775.convex_numericalRange`: Corollary 4.7 (Toeplitz-Hausdorff Theorem).
* `Papers.arxiv_2109_12775.bhatia_semrl`: Theorem 1.3 / Theorem 4.8 (Bhatia-Šemrl Theorem).

## Source correspondence

* Theorem 1.3 (`\label{Bhatia-Semrl}`, `main.tex`, lines 143–145; proved at lines 641–648).
* Theorem 4.1
  (`\label{Characterization of orthogonality in Hilbert space in a particular direction}`,
  `main.tex`, lines 514–516).
* Corollary 4.2
  (`\label{relation of orthogonality between x and y in a Hilbert space in a particular direction}`,
  `main.tex`, lines 527–529).
* Theorem 4.3 (`\label{Relation between direction and M_T}`, `main.tex`, lines 536–538).
* Corollary 4.4 (`\label{Generalization of Turnsek's result}`, `main.tex`, lines 544–546).
* Theorem 4.5 (`\label{Generalization of Toeplitz-Hausdorff Theorem}`, `main.tex`,
  lines 557–561).
* Corollary 4.6 (`\label{Generalization of Toeplitz-Hausdorff Theorem M}`, `main.tex`,
  lines 623–627).
* Corollary 4.7 (`\label{Toeplitz Hausdorff Theorem}`, `main.tex`, lines 632–636).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12775

open Complex InnerProductSpace Metric Set Topology

section HilbertDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Theorem 4.1**:
in a complex Hilbert space $H$, for nonzero $x, y \in H$ and $\gamma \in S^1$,
$x \perp_\gamma y$ if and only if $\mathrm{Re}(\gamma \langle x, y \rangle) = 0$
(matching $\mathrm{Re}(\gamma \langle y, x \rangle) = 0$ under conjugate-linear first-slot
inner product). -/
theorem dirOrthogonal_hilbert_iff {x y : H} (_hx : x ≠ 0) (_hy : y ≠ 0) (γ : Circle) :
    DirOrthogonal γ x y ↔ ((γ : ℂ) * inner ℂ x y).re = 0 := by
  have hexpand : ∀ t : ℝ,
      ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * t * ((γ : ℂ) * inner ℂ x y).re + t ^ 2 * ‖y‖ ^ 2 := by
    intro t
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, mul_one, mul_assoc (t : ℂ) (γ : ℂ),
      RCLike.re_to_complex, Complex.re_ofReal_mul]
    have hsq : |t| * ‖y‖ * (|t| * ‖y‖) = t ^ 2 * ‖y‖ ^ 2 := by
      calc
        |t| * ‖y‖ * (|t| * ‖y‖) = |t| ^ 2 * ‖y‖ ^ 2 := by ring
        _ = t ^ 2 * ‖y‖ ^ 2 := by rw [sq_abs]
    linarith
  constructor
  · intro h
    by_cases hy0 : ‖y‖ = 0
    · have h1 := dirOrthogonal_iff.mp h 1
      have hm1 := dirOrthogonal_iff.mp h (-1)
      have hsq1 : ‖x‖ ^ 2 ≤ ‖x + (((1 : ℝ) : ℂ) * (γ : ℂ)) • y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x + (((1 : ℝ) : ℂ) * (γ : ℂ)) • y)]
      have hsqm1 : ‖x‖ ^ 2 ≤ ‖x + (((-1 : ℝ) : ℂ) * (γ : ℂ)) • y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x + (((-1 : ℝ) : ℂ) * (γ : ℂ)) • y)]
      rw [hexpand 1, hy0] at hsq1
      rw [hexpand (-1), hy0] at hsqm1
      linarith
    · have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy0
      set d : ℝ := ((γ : ℂ) * inner ℂ x y).re
      by_contra hd
      set t₀ : ℝ := -d / ‖y‖ ^ 2
      have ht₀ := dirOrthogonal_iff.mp h t₀
      have hsq : ‖x‖ ^ 2 ≤ ‖x + ((t₀ : ℂ) * (γ : ℂ)) • y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x + ((t₀ : ℂ) * (γ : ℂ)) • y)]
      rw [hexpand t₀] at hsq
      have hcalc : 2 * t₀ * d + t₀ ^ 2 * ‖y‖ ^ 2 = -d ^ 2 / ‖y‖ ^ 2 := by
        dsimp [t₀]
        field_simp [ne_of_gt hypos]
        ring
      have hneg : -d ^ 2 / ‖y‖ ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hd)) hypos
      linarith
  · intro hre
    rw [dirOrthogonal_iff]
    intro t
    have hsq : ‖x‖ ^ 2 ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖ ^ 2 := by
      rw [hexpand t, hre]
      nlinarith [sq_nonneg t, sq_nonneg ‖y‖]
    nlinarith [norm_nonneg x, norm_nonneg (x + ((t : ℂ) * (γ : ℂ)) • y)]

/-- **Corollary 4.2**:
for nonzero $x, y \in H$ and $\gamma \in S^1$, $x \perp_\gamma y$ if and only if
$y \perp_{\overline{\gamma}} x$ (where $\overline{\gamma} = \gamma^{-1}$ on $S^1$). -/
theorem dirOrthogonal_hilbert_symm {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) (γ : Circle) :
    DirOrthogonal γ x y ↔ DirOrthogonal γ⁻¹ y x := by
  rw [dirOrthogonal_hilbert_iff hx hy γ, dirOrthogonal_hilbert_iff hy hx γ⁻¹]
  have hconj :
      star ((γ : ℂ) * inner ℂ x y) = ((γ⁻¹ : Circle) : ℂ) * inner ℂ y x := by
    rw [Circle.coe_inv_eq_conj, mul_comm, star_mul, Complex.star_def, inner_conj_symm]
  rw [← hconj, Complex.star_def, Complex.conj_re]

end HilbertDirection

section OperatorOrthogonality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma isCompact_normAttainmentSet [FiniteDimensional ℂ X] (T : X →L[ℂ] Y) :
    IsCompact (normAttainmentSet T) := by
  have heq : normAttainmentSet T = Metric.sphere (0 : X) 1 ∩ {x : X | ‖T x‖ = ‖T‖} := by
    ext x
    simp [mem_normAttainmentSet_iff]
  rw [heq]
  exact (isCompact_sphere (0 : X) 1).inter_right
    (isClosed_eq T.continuous.norm continuous_const)

private lemma normAttainmentSet_nonempty [Nontrivial X] [FiniteDimensional ℂ X] (T : X →L[ℂ] Y) :
    (normAttainmentSet T).Nonempty := by
  have hs_cpt : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere (0 : X) 1
  have hs_ne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := hs_cpt.exists_isMaxOn hs_ne T.continuous.norm.continuousOn
  refine ⟨x₀, mem_normAttainmentSet_iff.mpr ⟨mem_sphere_zero_iff_norm.mp hx₀S, ?_⟩⟩
  refine le_antisymm ?_ ?_
  · calc
      ‖T x₀‖ ≤ ‖T‖ * ‖x₀‖ := T.le_opNorm x₀
      _ = ‖T‖ := by rw [mem_sphere_zero_iff_norm.mp hx₀S, mul_one]
  · refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u : X := ‖x‖⁻¹ • x
      have huS : u ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ (ne_of_gt hx_pos)]
      have hle : ‖T u‖ ≤ ‖T x₀‖ := hx₀_max huS
      have hTu : ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ := by
        rw [show u = ‖x‖⁻¹ • x from rfl, T.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hx_pos]
      rw [hTu, inv_mul_le_iff₀ hx_pos, mul_comm] at hle
      exact hle

/-- **Theorem 4.3**: let $X, Y$ be complex Banach
spaces with $X$ finite-dimensional and let $T, A \in \mathbb{L}(X, Y)$ be linear operators such
that $M_T$ is connected. Then $T \perp_B A$ if and only if for each $\gamma \in S^1$, there
exists $x \in M_T$ such that $Tx \perp_\gamma Ax$. -/
theorem birkhoffOrthogonal_op_iff_forall_dirOrthogonal
    [Nontrivial X] [FiniteDimensional ℂ X]
    {T A : X →L[ℂ] Y} (hconn : IsConnected (normAttainmentSet T)) :
    BirkhoffOrthogonal T A ↔
      ∀ γ : Circle, ∃ x ∈ normAttainmentSet T, DirOrthogonal γ (T x) (A x) := by
  constructor
  · intro hB γ
    by_contra hnone
    push Not at hnone
    let U₁ : Set X := {x : X | A x ∈ dirPosPart γ (T x)}
    let U₂ : Set X := {x : X | A x ∈ dirNegPart γ (T x)}
    have hU₁_closed : IsClosed U₁ := by
      have heq : U₁ = ⋂ (t : {t : ℝ // 0 ≤ t}),
          {x : X | ‖T x‖ ≤ ‖T x + ((t.1 : ℂ) * (γ : ℂ)) • A x‖} := by
        ext x
        simp [U₁, mem_dirPosPart_iff]
      rw [heq]
      refine isClosed_iInter fun t ↦ isClosed_le T.continuous.norm ?_
      have hcont : Continuous fun x : X ↦ T x + ((t.1 : ℂ) * (γ : ℂ)) • A x := by fun_prop
      exact hcont.norm
    have hU₂_closed : IsClosed U₂ := by
      have heq : U₂ = ⋂ (t : {t : ℝ // t ≤ 0}),
          {x : X | ‖T x‖ ≤ ‖T x + ((t.1 : ℂ) * (γ : ℂ)) • A x‖} := by
        ext x
        simp [U₂, mem_dirNegPart_iff]
      rw [heq]
      refine isClosed_iInter fun t ↦ isClosed_le T.continuous.norm ?_
      have hcont : Continuous fun x : X ↦ T x + ((t.1 : ℂ) * (γ : ℂ)) • A x := by fun_prop
      exact hcont.norm
    have hsub : normAttainmentSet T ⊆ U₁ ∪ U₂ := fun x _ ↦
      mem_dirPosPart_or_mem_dirNegPart γ (T x) (A x)
    have hdisj : Disjoint (normAttainmentSet T ∩ U₁) (normAttainmentSet T ∩ U₂) := by
      rw [Set.disjoint_left]
      rintro x ⟨hxM, hx1⟩ ⟨_, hx2⟩
      exact hnone x hxM ((dirOrthogonal_iff_mem_inter γ (T x) (A x)).mpr ⟨hx1, hx2⟩)
    have hempty : (normAttainmentSet T ∩ U₁) = ∅ ∨ (normAttainmentSet T ∩ U₂) = ∅ := by
      by_contra hboth
      push Not at hboth
      have hsub_compl : normAttainmentSet T ⊆ U₁ᶜ ∪ U₂ᶜ := by
        intro x hxM
        by_cases hx1 : x ∈ U₁
        · right
          intro hx2
          exact Set.disjoint_left.mp hdisj ⟨hxM, hx1⟩ ⟨hxM, hx2⟩
        · exact Or.inl hx1
      have hne1 : (normAttainmentSet T ∩ U₁ᶜ).Nonempty := by
        obtain ⟨x, hxM, hx2⟩ := hboth.2
        refine ⟨x, hxM, fun hx1 ↦ Set.disjoint_left.mp hdisj ⟨hxM, hx1⟩ ⟨hxM, hx2⟩⟩
      have hne2 : (normAttainmentSet T ∩ U₂ᶜ).Nonempty := by
        obtain ⟨x, hxM, hx1⟩ := hboth.1
        refine ⟨x, hxM, fun hx2 ↦ Set.disjoint_left.mp hdisj ⟨hxM, hx1⟩ ⟨hxM, hx2⟩⟩
      obtain ⟨x, hxM, hxnot1, hxnot2⟩ :=
        hconn.isPreconnected U₁ᶜ U₂ᶜ hU₁_closed.isOpen_compl hU₂_closed.isOpen_compl
          hsub_compl hne1 hne2
      rcases hsub hxM with hx1 | hx2
      · exact hxnot1 hx1
      · exact hxnot2 hx2
    suffices hpos_case :
        ∀ (γ' : Circle), (∀ x ∈ normAttainmentSet T, A x ∉ dirPosPart γ' (T x)) → False by
      rcases hempty with h1 | h2
      · refine hpos_case γ fun x hxM hx1 ↦ ?_
        have : x ∈ normAttainmentSet T ∩ U₁ := ⟨hxM, hx1⟩
        rw [h1] at this
        exact this
      · refine hpos_case (-γ) fun x hxM hx1 ↦ ?_
        rw [dirPosPart_eq_dirNegPart_neg, neg_neg] at hx1
        have : x ∈ normAttainmentSet T ∩ U₂ := ⟨hxM, hx1⟩
        rw [h2] at this
        exact this
    intro γ' hnot_pos
    have hex_t : ∀ x ∈ normAttainmentSet T,
        ∃ t : ℝ, 0 < t ∧ ‖T x + ((t : ℂ) * (γ' : ℂ)) • A x‖ < ‖T‖ := by
      intro x hxM
      have hnp := hnot_pos x hxM
      simp only [mem_dirPosPart_iff] at hnp
      push Not at hnp
      obtain ⟨t, ht_nonneg, hlt⟩ := hnp
      have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (by
        rintro rfl
        simp at hlt)
      rw [mem_normAttainmentSet_iff] at hxM
      exact ⟨t, ht_pos, hxM.2 ▸ hlt⟩
    choose t_fn ht_pos ht_lt using fun (x : normAttainmentSet T) ↦ hex_t x.1 x.2
    let V : normAttainmentSet T → Set X :=
      fun x ↦ {y : X | ‖T y + ((t_fn x : ℂ) * (γ' : ℂ)) • A y‖ < ‖T‖}
    have hV_open : ∀ x : normAttainmentSet T, IsOpen (V x) := by
      intro x
      have hcont : Continuous fun y : X ↦ ‖T y + ((t_fn x : ℂ) * (γ' : ℂ)) • A y‖ := by
        fun_prop
      exact isOpen_lt hcont continuous_const
    have hcover : normAttainmentSet T ⊆ ⋃ x : normAttainmentSet T, V x := by
      intro y hyM
      exact mem_iUnion.mpr ⟨⟨y, hyM⟩, ht_lt ⟨y, hyM⟩⟩
    obtain ⟨s, hs_cover⟩ :=
      (isCompact_normAttainmentSet T).elim_finite_subcover V hV_open hcover
    obtain ⟨x_init, hx_init⟩ := hconn.nonempty
    have hs_ne : s.Nonempty := by
      have hmem := hs_cover hx_init
      simp only [mem_iUnion] at hmem
      obtain ⟨x_i, hx_i, _⟩ := hmem
      exact ⟨x_i, hx_i⟩
    set t₀ : ℝ := s.inf' hs_ne t_fn
    have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ ht_pos i
    have hconvex_step :
        ∀ {y : X} {t₁ t₂ : ℝ}, ‖y‖ = 1 → 0 < t₁ → t₁ ≤ t₂ →
          ‖T y + ((t₂ : ℂ) * (γ' : ℂ)) • A y‖ < ‖T‖ →
          ‖T y + ((t₁ : ℂ) * (γ' : ℂ)) • A y‖ < ‖T‖ := by
      intro y t₁ t₂ hy1 ht₁ ht₁₂ hlt₂
      rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁_lt
      · exact hlt₂
      · set lam : ℝ := t₁ / t₂
        have hlam_pos : 0 < lam := div_pos ht₁ (lt_trans ht₁ ht₁_lt)
        have hlam_lt1 : lam < 1 := (div_lt_one (lt_trans ht₁ ht₁_lt)).mpr ht₁_lt
        have hvec :
            T y + ((t₁ : ℂ) * (γ' : ℂ)) • A y =
              (1 - lam) • T y + lam • (T y + ((t₂ : ℂ) * (γ' : ℂ)) • A y) := by
          rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
          congr 1
          rw [← smul_assoc, Complex.real_smul]
          congr 1
          dsimp [lam]
          push_cast
          field_simp [ne_of_gt (lt_trans ht₁ ht₁_lt)]
        have hTy_le : ‖T y‖ ≤ ‖T‖ := by
          calc
            ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
            _ = ‖T‖ := by rw [hy1, mul_one]
        calc
          ‖T y + ((t₁ : ℂ) * (γ' : ℂ)) • A y‖
            = ‖(1 - lam) • T y + lam • (T y + ((t₂ : ℂ) * (γ' : ℂ)) • A y)‖ := by rw [hvec]
          _ ≤ ‖(1 - lam) • T y‖ + ‖lam • (T y + ((t₂ : ℂ) * (γ' : ℂ)) • A y)‖ :=
              norm_add_le _ _
          _ = (1 - lam) * ‖T y‖ + lam * ‖T y + ((t₂ : ℂ) * (γ' : ℂ)) • A y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hlam_lt1)),
                Real.norm_of_nonneg (le_of_lt hlam_pos)]
          _ < (1 - lam) * ‖T‖ + lam * ‖T‖ :=
              add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left hTy_le (sub_nonneg.mpr (le_of_lt hlam_lt1)))
                (mul_lt_mul_of_pos_left hlt₂ hlam_pos)
          _ = ‖T‖ := by ring
    let W_open : Set X := ⋃ i ∈ s, V i
    have hW_open : IsOpen W_open := isOpen_biUnion fun i _ ↦ hV_open i
    let K : Set X := Metric.sphere (0 : X) 1 \ W_open
    have hK_cpt : IsCompact K := (isCompact_sphere (0 : X) 1).diff hW_open
    suffices hex_t1 : ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ y ∈ Metric.sphere (0 : X) 1, ‖T y + ((t₁ : ℂ) * (γ' : ℂ)) • A y‖ < ‖T‖ by
      obtain ⟨t₁, ht₁_pos, hy_strict⟩ := hex_t1
      have hs_cpt : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere (0 : X) 1
      have hs_ne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      let B_op : X →L[ℂ] Y := T + ((t₁ : ℂ) * (γ' : ℂ)) • A
      have hB_cont : Continuous fun y : X ↦ ‖B_op y‖ := B_op.continuous.norm
      obtain ⟨y₀, hy₀S, hy₀_max⟩ := hs_cpt.exists_isMaxOn hs_ne hB_cont.continuousOn
      have hB_le : ‖B_op‖ ≤ ‖B_op y₀‖ := by
        refine B_op.opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
        by_cases hy : y = 0
        · simp [hy]
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          set u : X := ‖y‖⁻¹ • y
          have huS : u ∈ Metric.sphere (0 : X) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hy_pos, inv_mul_cancel₀ (ne_of_gt hy_pos)]
          have hle : ‖B_op u‖ ≤ ‖B_op y₀‖ := hy₀_max huS
          have hBu : ‖B_op u‖ = ‖y‖⁻¹ * ‖B_op y‖ := by
            rw [show u = ‖y‖⁻¹ • y from rfl, B_op.map_smul_of_tower, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos]
          rw [hBu, inv_mul_le_iff₀ hy_pos, mul_comm] at hle
          exact hle
      have hlt_T : ‖B_op‖ < ‖T‖ := lt_of_le_of_lt hB_le (hy_strict y₀ hy₀S)
      have hcontra := birkhoffOrthogonal_iff.mp hB ((t₁ : ℂ) * (γ' : ℂ))
      linarith
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine ⟨t₀, ht₀_pos, fun y hyS ↦ ?_⟩
      have hyW : y ∈ W_open := by
        by_contra hy_not
        have : y ∈ K := ⟨hyS, hy_not⟩
        rw [hK_empty] at this
        exact this
      simp only [W_open, mem_iUnion] at hyW
      obtain ⟨i, hi_s, hyVi⟩ := hyW
      exact hconvex_step (mem_sphere_zero_iff_norm.mp hyS) ht₀_pos (Finset.inf'_le t_fn hi_s) hyVi
    · obtain ⟨y_K, hy_K_mem, hy_K_max⟩ :=
        hK_cpt.exists_isMaxOn hK_ne T.continuous.norm.continuousOn
      have hy_K_not_M : y_K ∉ normAttainmentSet T := fun hM ↦ hy_K_mem.2 (hs_cover hM)
      have hy_K_norm1 : ‖y_K‖ = 1 := mem_sphere_zero_iff_norm.mp hy_K_mem.1
      have hM₀_lt : ‖T y_K‖ < ‖T‖ := by
        refine lt_of_le_of_ne ?_ ?_
        · calc
            ‖T y_K‖ ≤ ‖T‖ * ‖y_K‖ := T.le_opNorm y_K
            _ = ‖T‖ := by rw [hy_K_norm1, mul_one]
        · intro heq
          exact hy_K_not_M (mem_normAttainmentSet_iff.mpr ⟨hy_K_norm1, heq⟩)
      set t₁ : ℝ := min t₀ ((‖T‖ - ‖T y_K‖) / (2 * (‖A‖ + 1)))
      have ht₁_pos : 0 < t₁ :=
        lt_min ht₀_pos (div_pos (sub_pos.mpr hM₀_lt) (by positivity))
      refine ⟨t₁, ht₁_pos, fun y hyS ↦ ?_⟩
      by_cases hyW : y ∈ W_open
      · simp only [W_open, mem_iUnion] at hyW
        obtain ⟨i, hi_s, hyVi⟩ := hyW
        exact hconvex_step (mem_sphere_zero_iff_norm.mp hyS) ht₁_pos
          (le_trans (min_le_left _ _) (Finset.inf'_le t_fn hi_s)) hyVi
      · have hyK : y ∈ K := ⟨hyS, hyW⟩
        have hy_le_K : ‖T y‖ ≤ ‖T y_K‖ := hy_K_max hyK
        have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hyS
        have hAy_le : ‖A y‖ ≤ ‖A‖ := by
          calc
            ‖A y‖ ≤ ‖A‖ * ‖y‖ := A.le_opNorm y
            _ = ‖A‖ := by rw [hy1, mul_one]
        have ht₁_bound : t₁ * ‖A‖ < ‖T‖ - ‖T y_K‖ := by
          have ht₁_le : t₁ ≤ (‖T‖ - ‖T y_K‖) / (2 * (‖A‖ + 1)) := min_le_right _ _
          have hA_lt : ‖A‖ < 2 * (‖A‖ + 1) := by linarith [norm_nonneg A]
          calc
            t₁ * ‖A‖ ≤ ((‖T‖ - ‖T y_K‖) / (2 * (‖A‖ + 1))) * ‖A‖ :=
              mul_le_mul_of_nonneg_right ht₁_le (norm_nonneg A)
            _ < ((‖T‖ - ‖T y_K‖) / (2 * (‖A‖ + 1))) * (2 * (‖A‖ + 1)) :=
              mul_lt_mul_of_pos_left hA_lt (div_pos (sub_pos.mpr hM₀_lt) (by positivity))
            _ = ‖T‖ - ‖T y_K‖ := div_mul_cancel₀ _ (by positivity)
        calc
          ‖T y + ((t₁ : ℂ) * (γ' : ℂ)) • A y‖
            ≤ ‖T y‖ + ‖((t₁ : ℂ) * (γ' : ℂ)) • A y‖ := norm_add_le _ _
          _ = ‖T y‖ + t₁ * ‖A y‖ := by
              rw [norm_smul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt ht₁_pos), Circle.norm_coe, mul_one]
          _ ≤ ‖T y_K‖ + t₁ * ‖A‖ := by gcongr
          _ < ‖T‖ := by linarith
  · intro hall
    rw [birkhoffOrthogonal_iff]
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · set r : ℝ := ‖c‖
      have hr : 0 < r := norm_pos_iff.mpr hc
      set γ : Circle := ⟨c / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hr), div_self (ne_of_gt hr)])⟩
      obtain ⟨x, hxM, hdir⟩ := hall γ
      rw [mem_normAttainmentSet_iff] at hxM
      have hcr : ((r : ℂ) * (γ : ℂ)) = c := by
        change (r : ℂ) * (c / (r : ℂ)) = c
        exact mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
      calc
        ‖T‖ = ‖T x‖ := hxM.2.symm
        _ ≤ ‖T x + ((r : ℂ) * (γ : ℂ)) • A x‖ := dirOrthogonal_iff.mp hdir r
        _ = ‖(T + c • A) x‖ := by simp [hcr]
        _ ≤ ‖T + c • A‖ * ‖x‖ := (T + c • A).le_opNorm x
        _ = ‖T + c • A‖ := by rw [hxM.1, mul_one]

end OperatorOrthogonality

section SainPaulAndTurnsek

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm-attainment subspace $H_0 := \{x \in H : \|Tx\| = \|T\|\|x\|\}$ of an operator
$T \in \mathbb{L}(H)$ on a complex Hilbert space (`[SP]`, Theorem 2.2, cited at `main.tex`,
lines 549, 621, 646). -/
def normAttainmentSubmodule (T : H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x : H | ‖T x‖ = ‖T‖ * ‖x‖}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [mem_ofPred_eq] at hx hy ⊢
    have hpara_T :
        2 * (‖T (x + y)‖ ^ 2 + ‖T (x - y)‖ ^ 2) = 4 * (‖T x‖ ^ 2 + ‖T y‖ ^ 2) := by
      have h := parallelogram_law_with_norm_mul ℂ (T x) (T y)
      rw [← map_add, ← map_sub] at h
      linarith [sq ‖T (x + y)‖, sq ‖T (x - y)‖, sq ‖T x‖, sq ‖T y‖]
    have hpara_H :
        2 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) = 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h := parallelogram_law_with_norm_mul ℂ x y
      linarith [sq ‖x + y‖, sq ‖x - y‖, sq ‖x‖, sq ‖y‖]
    have hsum_eq :
        ‖T (x + y)‖ ^ 2 + ‖T (x - y)‖ ^ 2 = ‖T‖ ^ 2 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by
      have h1 : 2 * (‖T (x + y)‖ ^ 2 + ‖T (x - y)‖ ^ 2) =
          2 * (‖T‖ ^ 2 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2)) := by
        rw [hpara_T, hx, hy]
        calc
          4 * ((‖T‖ * ‖x‖) ^ 2 + (‖T‖ * ‖y‖) ^ 2)
            = ‖T‖ ^ 2 * (4 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by ring
          _ = ‖T‖ ^ 2 * (2 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2)) := by rw [hpara_H]
          _ = 2 * (‖T‖ ^ 2 * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2)) := by ring
      linarith
    have hle1 : ‖T (x + y)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x + y‖ ^ 2 := by
      have := T.le_opNorm (x + y)
      nlinarith [norm_nonneg (T (x + y)), norm_nonneg T, norm_nonneg (x + y)]
    have hle2 : ‖T (x - y)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x - y‖ ^ 2 := by
      have := T.le_opNorm (x - y)
      nlinarith [norm_nonneg (T (x - y)), norm_nonneg T, norm_nonneg (x - y)]
    have hsq_eq : ‖T (x + y)‖ ^ 2 = (‖T‖ * ‖x + y‖) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq_eq
  smul_mem' c {x} hx := by
    simp only [mem_ofPred_eq] at hx ⊢
    rw [map_smul, norm_smul, norm_smul, hx]
    ring

@[simp]
theorem mem_normAttainmentSubmodule_iff {T : H →L[ℂ] H} {x : H} :
    x ∈ normAttainmentSubmodule T ↔ ‖T x‖ = ‖T‖ * ‖x‖ :=
  Iff.rfl

/-- `normAttainmentSet T` coincides with the unit sphere of `normAttainmentSubmodule T`. -/
theorem normAttainmentSet_eq_image_sphere (T : H →L[ℂ] H) :
    normAttainmentSet T = (↑) '' Metric.sphere (0 : normAttainmentSubmodule T) 1 := by
  ext x
  simp only [mem_normAttainmentSet_iff, mem_image, mem_sphere_zero_iff_norm, Subtype.exists,
    mem_normAttainmentSubmodule_iff]
  constructor
  · rintro ⟨hx1, hTx⟩
    exact ⟨x, by rw [hTx, hx1, mul_one], hx1, rfl⟩
  · rintro ⟨x, hTx, hx1, rfl⟩
    have hx1' : ‖x‖ = 1 := hx1
    exact ⟨hx1', by rw [hTx, hx1', mul_one]⟩

/-- In a nontrivial finite-dimensional complex Hilbert space, $M_T$ is connected. -/
theorem isConnected_normAttainmentSet [Nontrivial H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    IsConnected (normAttainmentSet T) := by
  obtain ⟨x₀, hx₀M⟩ := normAttainmentSet_nonempty T
  rw [normAttainmentSet_eq_image_sphere T] at hx₀M ⊢
  obtain ⟨u₀, hu₀S, _⟩ := hx₀M
  have hu₀_ne : u₀ ≠ 0 := by
    rintro rfl
    simp at hu₀S
  have hli :
      LinearIndependent ℝ (![u₀, (Complex.I : ℂ) • u₀] : Fin 2 → normAttainmentSubmodule T) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hg
    have hcomb : (((g 0 : ℝ) : ℂ) + ((g 1 : ℝ) : ℂ) * Complex.I) • u₀ = 0 := by
      rw [add_smul, mul_smul]
      change g 0 • u₀ + g 1 • (Complex.I • u₀) = 0
      exact hg
    have hzero : ((g 0 : ℝ) : ℂ) + ((g 1 : ℝ) : ℂ) * Complex.I = 0 :=
      (smul_eq_zero.mp hcomb).resolve_right hu₀_ne
    have hg0 : g 0 = 0 := by
      have := congrArg Complex.re hzero
      simpa using this
    have hg1 : g 1 = 0 := by
      have := congrArg Complex.im hzero
      simpa using this
    intro i
    fin_cases i <;> assumption
  have hli' :
      LinearIndependent ℝ
        (fun i : ULift (Fin 2) ↦
          (![u₀, (Complex.I : ℂ) • u₀] : Fin 2 → normAttainmentSubmodule T) i.down) :=
    hli.comp ULift.down ULift.down_injective
  have hrank_ge2 : (2 : Cardinal) ≤ Module.rank ℝ (normAttainmentSubmodule T) := by
    simpa using hli'.cardinal_le_rank
  have hrank_real : 1 < Module.rank ℝ (normAttainmentSubmodule T) :=
    lt_of_lt_of_le (by norm_num) hrank_ge2
  exact (isConnected_sphere hrank_real (0 : normAttainmentSubmodule T) zero_le_one).image
    _ continuous_subtype_val.continuousOn

/-- **Corollary 4.4**: let $H$ be a
finite-dimensional complex Hilbert space and let $T, A \in \mathbb{L}(H)$. Then $T \perp_B A$ if
and only if for each direction $\gamma \in S^1$, there exists $x \in M_T$ such that
$\mathrm{Re}(\gamma \langle Tx, Ax \rangle) = 0$. -/
theorem birkhoffOrthogonal_op_hilbert_iff_forall_dir
    [Nontrivial H] [FiniteDimensional ℂ H] (T A : H →L[ℂ] H) :
    BirkhoffOrthogonal T A ↔
      ∀ γ : Circle, ∃ x ∈ normAttainmentSet T, ((γ : ℂ) * inner ℂ (T x) (A x)).re = 0 := by
  rw [birkhoffOrthogonal_op_iff_forall_dirOrthogonal (isConnected_normAttainmentSet T)]
  refine forall_congr' fun γ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  by_cases hTx : T x = 0
  · simp [hTx]
  · by_cases hAx : A x = 0
    · simp [hAx]
    · exact dirOrthogonal_hilbert_iff hTx hAx γ

end SainPaulAndTurnsek

section ToeplitzHausdorffAndBhatiaSemrl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma exists_quadratic_hyperbola_solution (q : ℝ) {p lam : ℝ}
    (hp : |p| < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 + 2 * p * a * b = 1 ∧ b ^ 2 + q * a * b = lam := by
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · exact ⟨1, 0, by ring, by ring⟩
  rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt1
  · exact ⟨0, 1, by ring, by ring⟩
  let f : ℝ → ℝ := fun t ↦ (1 - lam) * t ^ 2 + (q - 2 * p * lam) * t - lam
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 = -lam := by simp [f]
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_lt1
  set R : ℝ := max 1 ((|q - 2 * p * lam| + lam + 1) / (1 - lam))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hfR : 0 ≤ f R := by
    have hR_bound : (|q - 2 * p * lam| + lam + 1) / (1 - lam) ≤ R := le_max_right _ _
    have hmul : |q - 2 * p * lam| + lam + 1 ≤ (1 - lam) * R :=
      (div_le_iff₀' h1lam).mp hR_bound
    have hR_sq : R ≤ R ^ 2 := by nlinarith
    have hlin : -(|q - 2 * p * lam| * R) ≤ (q - 2 * p * lam) * R := by
      have := neg_abs_le ((q - 2 * p * lam) * R)
      rwa [abs_mul, abs_of_pos hR_pos] at this
    dsimp [f]
    nlinarith [abs_nonneg (q - 2 * p * lam)]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f R) := ⟨by linarith, hfR⟩
  obtain ⟨t, -, hft⟩ := intermediate_value_Icc (le_of_lt hR_pos) hf_cont.continuousOn h0_mem
  have hquad_pos : 0 < t ^ 2 + 2 * p * t + 1 := by
    have hp_sq : p ^ 2 < 1 := by
      nlinarith [sq_abs p, abs_nonneg p]
    nlinarith [sq_nonneg (t + p)]
  set a : ℝ := (Real.sqrt (t ^ 2 + 2 * p * t + 1))⁻¹
  set b : ℝ := t * a
  have ha_sq : a ^ 2 = (t ^ 2 + 2 * p * t + 1)⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hquad_pos)]
  refine ⟨a, b, ?_, ?_⟩
  · calc
      a ^ 2 + b ^ 2 + 2 * p * a * b = a ^ 2 * (t ^ 2 + 2 * p * t + 1) := by
        dsimp [b]
        ring
      _ = (t ^ 2 + 2 * p * t + 1)⁻¹ * (t ^ 2 + 2 * p * t + 1) := by rw [ha_sq]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hquad_pos)
  · have hft_eq : t ^ 2 + q * t = lam * (t ^ 2 + 2 * p * t + 1) := by
      dsimp [f] at hft
      linarith
    calc
      b ^ 2 + q * a * b = a ^ 2 * (t ^ 2 + q * t) := by
        dsimp [b]
        ring
      _ = (t ^ 2 + 2 * p * t + 1)⁻¹ * (lam * (t ^ 2 + 2 * p * t + 1)) := by rw [ha_sq, hft_eq]
      _ = lam := by rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt hquad_pos), mul_one]

/-- **Theorem 4.5**: let $H$ be a
complex Hilbert space, $T, A \in \mathbb{L}(H)$, and $H_0$ a subspace of $H$ on which $T$ is a
scalar multiple of an isometry ($\|Tx\| = c\|x\|$ for all $x \in H_0$). Then
$W_A(T) := \{\langle Ax, Tx \rangle : x \in S_{H_0}\}$ is a convex subset of $\mathbb{C}$. -/
theorem convex_generalizedNumericalRange (T A : H →L[ℂ] H) (H₀ : Submodule ℂ H)
    (hiso : ∃ c : ℝ, 0 ≤ c ∧ ∀ x : H₀, ‖T x‖ = c * ‖(x : H)‖) :
    Convex ℝ (generalizedNumericalRange T A H₀) := by
  obtain ⟨c, hc_nonneg, hc_eq⟩ := hiso
  rcases eq_or_lt_of_le hc_nonneg with rfl | hc_pos
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rw [mem_generalizedNumericalRange_iff] at hz₁ hz₂ ⊢
    obtain ⟨x₁, hx₁1, rfl⟩ := hz₁
    obtain ⟨x₂, hx₂1, rfl⟩ := hz₂
    have hTx₁ : T x₁ = 0 := norm_eq_zero.mp (by simpa using hc_eq x₁)
    have hTx₂ : T x₂ = 0 := norm_eq_zero.mp (by simpa using hc_eq x₂)
    refine ⟨x₁, hx₁1, ?_⟩
    simp [hTx₁, hTx₂]
  · intro μ₁ hμ₁ μ₂ hμ₂ r s hr hs hrs
    by_cases hμ_eq : μ₁ = μ₂
    · subst hμ_eq
      have hcomb : r • μ₁ + s • μ₁ = μ₁ := by
        rw [← add_smul, hrs, one_smul]
      rwa [hcomb]
    · rw [mem_generalizedNumericalRange_iff] at hμ₁ hμ₂
      obtain ⟨u₁, hu₁_norm, hμ₁_eq⟩ := hμ₁
      obtain ⟨u₂, hu₂_norm, hμ₂_eq⟩ := hμ₂
      have hinner_TT : ∀ y : H₀, ‖y‖ = 1 → inner ℂ (T y) (T y) = ((c ^ 2 : ℝ) : ℂ) := by
        intro y hy1
        have hTy : ‖T y‖ = c := by
          rw [hc_eq y]
          change c * ‖y‖ = c
          rw [hy1, mul_one]
        rw [inner_self_eq_norm_sq_to_K, hTy]
        push_cast
        rfl
      set γ₀ : ℂ := (μ₁ - μ₂)⁻¹
      set σ₀ : ℂ := -μ₂ / (μ₁ - μ₂)
      let P : H →L[ℂ] H := γ₀ • A + (σ₀ / ((c ^ 2 : ℝ) : ℂ)) • T
      have hP_aff : ∀ y : H₀, ‖y‖ = 1 → inner ℂ (T y) (P y) = γ₀ * inner ℂ (T y) (A y) + σ₀ := by
        intro y hy1
        simp only [P, add_apply, smul_apply,
          inner_add_right, inner_smul_right, hinner_TT y hy1]
        have hc2_ne : ((c ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hc_pos))
        field_simp [hc2_ne]
      have hPu₁ : inner ℂ (T u₁) (P u₁) = 1 := by
        rw [hP_aff u₁ hu₁_norm, ← hμ₁_eq]
        dsimp [γ₀, σ₀]
        have hdiff : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ_eq
        field_simp [hdiff]
        ring
      have hPu₂ : inner ℂ (T u₂) (P u₂) = 0 := by
        rw [hP_aff u₂ hu₂_norm, ← hμ₂_eq]
        dsimp [γ₀, σ₀]
        have hdiff : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ_eq
        field_simp [hdiff]
        ring
      set z_sum : ℂ := inner ℂ (T u₂) (P u₁) + inner ℂ (T u₁) (P u₂)
      set z_diff : ℂ := inner ℂ (T u₂) (P u₁) - inner ℂ (T u₁) (P u₂)
      set u_im : ℝ := z_sum.im
      set v_re : ℝ := z_diff.re
      obtain ⟨m, n, hmn_sq, hmn_orth⟩ :
          ∃ m n : ℝ, m ^ 2 + n ^ 2 = 1 ∧ m * u_im + n * v_re = 0 := by
        by_cases huv : u_im = 0 ∧ v_re = 0
        · exact ⟨1, 0, by norm_num, by simp [huv.1, huv.2]⟩
        · set rad : ℝ := Real.sqrt (u_im ^ 2 + v_re ^ 2)
          have hrad_pos : 0 < rad := by
            refine Real.sqrt_pos.mpr ?_
            by_contra hle
            push Not at hle
            have hu0 : u_im = 0 := by nlinarith [sq_nonneg u_im, sq_nonneg v_re]
            have hv0 : v_re = 0 := by nlinarith [sq_nonneg u_im, sq_nonneg v_re]
            exact huv ⟨hu0, hv0⟩
          refine ⟨-v_re / rad, u_im / rad, ?_, ?_⟩
          · have hrad_sq : rad ^ 2 = u_im ^ 2 + v_re ^ 2 :=
              Real.sq_sqrt (by positivity)
            field_simp [ne_of_gt hrad_pos]
            linarith
          · field_simp [ne_of_gt hrad_pos]
            ring
      set κ : ℂ := ⟨m, n⟩
      have hκ_norm : ‖κ‖ = 1 := by
        have hsq1 : ‖κ‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          dsimp [κ]
          linarith
        nlinarith [norm_nonneg κ]
      let x₁ : H₀ := κ • u₁
      let x₂ : H₀ := u₂
      have hx₁_norm : ‖x₁‖ = 1 := by
        rw [norm_smul, hκ_norm, one_mul, hu₁_norm]
      have hx₂_norm : ‖x₂‖ = 1 := hu₂_norm
      have hPx₁ : inner ℂ (T x₁) (P x₁) = 1 := by
        have hcoe : (x₁ : H) = κ • (u₁ : H) := rfl
        rw [hcoe, map_smul, map_smul, inner_smul_left, inner_smul_right, hPu₁, mul_one,
          mul_comm (starRingEnd ℂ κ) κ, Complex.mul_conj, ← Complex.sq_norm, hκ_norm]
        norm_num
      have hPx₂ : inner ℂ (T x₂) (P x₂) = 0 := hPu₂
      set N : ℂ := inner ℂ (T x₂) (P x₁) + inner ℂ (T x₁) (P x₂)
      have hN_im : N.im = 0 := by
        have hN_eq :
            N = κ * inner ℂ (T u₂) (P u₁) + star κ * inner ℂ (T u₁) (P u₂) := by
          dsimp [N, x₁, x₂]
          rw [map_smul, map_smul, inner_smul_right, inner_smul_left]
        rw [hN_eq]
        simp only [Complex.add_im, Complex.sub_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, z_sum, z_diff, u_im, v_re] at hmn_orth ⊢
        dsimp [κ]
        linarith
      set p : ℝ := (inner ℂ (x₁ : H) (x₂ : H)).re
      have hp_abs : |p| < 1 := by
        have hcs : ‖inner ℂ (x₁ : H) (x₂ : H)‖ ≤ ‖(x₁ : H)‖ * ‖(x₂ : H)‖ :=
          norm_inner_le_norm _ _
        change ‖inner ℂ (x₁ : H) (x₂ : H)‖ ≤ ‖x₁‖ * ‖x₂‖ at hcs
        rw [hx₁_norm, hx₂_norm, mul_one] at hcs
        have hp_le : |p| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hcs
        refine lt_of_le_of_ne hp_le ?_
        intro hp1
        have hnorm_eq1 : ‖inner ℂ (x₁ : H) (x₂ : H)‖ = 1 := by
          refine le_antisymm hcs ?_
          calc
            (1 : ℝ) = |p| := hp1.symm
            _ ≤ ‖inner ℂ (x₁ : H) (x₂ : H)‖ := Complex.abs_re_le_norm _
        have him0 : (inner ℂ (x₁ : H) (x₂ : H)).im = 0 := by
          have hnsq : Complex.normSq (inner ℂ (x₁ : H) (x₂ : H)) = 1 := by
            rw [← Complex.sq_norm, hnorm_eq1]
            norm_num
          rw [Complex.normSq_apply] at hnsq
          have hpsq : p ^ 2 = 1 := sq_abs p ▸ (by rw [hp1]; norm_num)
          nlinarith [sq_nonneg (inner ℂ (x₁ : H) (x₂ : H)).im]
        rcases abs_eq zero_le_one |>.mp hp1 with hp_one | hp_neg_one
        · have hinner1 : inner ℂ (x₁ : H) (x₂ : H) = 1 := Complex.ext hp_one him0
          have hdiff0 : ‖(x₁ : H) - (x₂ : H)‖ ^ 2 = 0 := by
            rw [@norm_sub_sq ℂ]
            change ‖x₁‖ ^ 2 - 2 * (inner ℂ (x₁ : H) (x₂ : H)).re + ‖x₂‖ ^ 2 = 0
            rw [hx₁_norm, hx₂_norm, hinner1]
            norm_num
          have hx12 : (x₁ : H) = (x₂ : H) :=
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
          rw [hx12, hPx₂] at hPx₁
          norm_num at hPx₁
        · have hinner_m1 : inner ℂ (x₁ : H) (x₂ : H) = -1 :=
            Complex.ext hp_neg_one (by simpa using him0)
          have hsum0 : ‖(x₁ : H) + (x₂ : H)‖ ^ 2 = 0 := by
            rw [@norm_add_sq ℂ]
            change ‖x₁‖ ^ 2 + 2 * (inner ℂ (x₁ : H) (x₂ : H)).re + ‖x₂‖ ^ 2 = 0
            rw [hx₁_norm, hx₂_norm, hinner_m1]
            norm_num
          have hx12 : (x₁ : H) = -(x₂ : H) :=
            add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0))
          rw [hx12, map_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg, hPx₂] at hPx₁
          norm_num at hPx₁
      have hr0 : 0 ≤ r := hr
      have hr1 : r ≤ 1 := by linarith
      obtain ⟨a, b, hab_ell, hab_hyp⟩ :=
        exists_quadratic_hyperbola_solution N.re hp_abs hr0 hr1
      let x₀ : H₀ := (b : ℂ) • x₁ + (a : ℂ) • x₂
      have hx₀_norm : ‖x₀‖ = 1 := by
        have hsq1 : ‖x₀‖ ^ 2 = 1 := by
          have hcoe : (x₀ : H) = (b : ℂ) • (x₁ : H) + (a : ℂ) • (x₂ : H) := rfl
          change ‖(x₀ : H)‖ ^ 2 = 1
          rw [hcoe, @norm_add_sq ℂ, norm_smul, norm_smul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal]
          change (|b| * ‖x₁‖) ^ 2 +
            2 * (((b : ℂ) * ((a : ℂ) * inner ℂ (x₁ : H) (x₂ : H)))).re + (|a| * ‖x₂‖) ^ 2 = 1
          rw [hx₁_norm, hx₂_norm, mul_one, mul_one]
          have hre_term :
              (((b : ℂ) * ((a : ℂ) * inner ℂ (x₁ : H) (x₂ : H)))).re = b * a * p := by
            rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          rw [hre_term]
          calc
            |b| ^ 2 + 2 * (b * a * p) + |a| ^ 2 = a ^ 2 + b ^ 2 + 2 * p * a * b := by
              rw [sq_abs, sq_abs]
              ring
            _ = 1 := hab_ell
        nlinarith [norm_nonneg x₀]
      have hN_real : N = (N.re : ℂ) := Complex.ext rfl (by simpa using hN_im)
      have hPx₀ : inner ℂ (T x₀) (P x₀) = (r : ℂ) := by
        have hcoe : (x₀ : H) = (b : ℂ) • (x₁ : H) + (a : ℂ) • (x₂ : H) := rfl
        rw [hcoe, map_add, map_add, map_smul, map_smul, map_smul, map_smul, inner_add_left,
          inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal, hPx₁, hPx₂]
        have hcross :
            (b : ℂ) * ((a : ℂ) * inner ℂ (T x₁) (P x₂)) +
              (a : ℂ) * ((b : ℂ) * inner ℂ (T x₂) (P x₁)) =
              (a : ℂ) * (b : ℂ) * N := by
          dsimp [N]
          ring
        calc
          (b : ℂ) * ((b : ℂ) * 1) + (b : ℂ) * ((a : ℂ) * inner ℂ (T x₁) (P x₂)) +
              ((a : ℂ) * ((b : ℂ) * inner ℂ (T x₂) (P x₁)) + (a : ℂ) * ((a : ℂ) * 0))
            = (b : ℂ) ^ 2 + ((b : ℂ) * ((a : ℂ) * inner ℂ (T x₁) (P x₂)) +
                (a : ℂ) * ((b : ℂ) * inner ℂ (T x₂) (P x₁))) := by ring
          _ = (b : ℂ) ^ 2 + (a : ℂ) * (b : ℂ) * (N.re : ℂ) := by rw [hcross, ← hN_real]
          _ = ((b ^ 2 + N.re * a * b : ℝ) : ℂ) := by
              push_cast
              ring
          _ = (r : ℂ) := by rw [hab_hyp]
      rw [mem_generalizedNumericalRange_iff]
      refine ⟨x₀, hx₀_norm, ?_⟩
      have haff := hP_aff x₀ hx₀_norm
      rw [hPx₀] at haff
      have hγ₀_ne : γ₀ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hμ_eq)
      have hsolve : inner ℂ (T x₀) (A x₀) = ((r : ℂ) - σ₀) / γ₀ :=
        eq_div_of_mul_eq hγ₀_ne (by linear_combination -haff)
      rw [hsolve]
      dsimp [γ₀, σ₀]
      have hdiff : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ_eq
      have hrs_c : (r : ℂ) + (s : ℂ) = 1 := by
        exact_mod_cast hrs
      field_simp [hdiff]
      linear_combination μ₂ * hrs_c

/-- **Corollary 4.6**: for any
complex Hilbert space $H$ and $T, A \in \mathbb{L}(H)$, either $M_T = \emptyset$ or
$\{\langle Ax, Tx \rangle : x \in M_T\}$ is a convex subset of $\mathbb{C}$. -/
theorem normAttainmentSet_empty_or_convex_image (T A : H →L[ℂ] H) :
    normAttainmentSet T = ∅ ∨
      Convex ℝ {z : ℂ | ∃ x ∈ normAttainmentSet T, z = inner ℂ (T x) (A x)} := by
  by_cases hemp : normAttainmentSet T = ∅
  · exact Or.inl hemp
  · right
    have heq :
        {z : ℂ | ∃ x ∈ normAttainmentSet T, z = inner ℂ (T x) (A x)} =
          generalizedNumericalRange T A (normAttainmentSubmodule T) := by
      ext z
      rw [mem_generalizedNumericalRange_iff, normAttainmentSet_eq_image_sphere T]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hy
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(y : H), ⟨y, ?_, rfl⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        exact hy
    rw [heq]
    exact convex_generalizedNumericalRange T A (normAttainmentSubmodule T)
      ⟨‖T‖, norm_nonneg T, fun x ↦ x.2⟩

/-- **Corollary 4.7 (Toeplitz-Hausdorff Theorem)**:
for any complex Hilbert space $H$ and $A \in \mathbb{L}(H)$, the numerical range
$W(A) := \{\langle Ax, x \rangle : x \in S_H\}$ is a convex subset of $\mathbb{C}$. -/
theorem convex_numericalRange (A : H →L[ℂ] H) : Convex ℝ (numericalRange A) := by
  have heq : numericalRange A =
      generalizedNumericalRange (ContinuousLinearMap.id ℂ H) A ⊤ := by
    ext z
    simp only [mem_numericalRange_iff, mem_generalizedNumericalRange_iff,
      ContinuousLinearMap.id_apply]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      exact ⟨⟨x, trivial⟩, by simpa [AddSubgroupClass.coe_norm] using hx1, rfl⟩
    · rintro ⟨x, hx1, rfl⟩
      exact ⟨x.1, by simpa [AddSubgroupClass.coe_norm] using hx1, rfl⟩
  rw [heq]
  exact convex_generalizedNumericalRange (ContinuousLinearMap.id ℂ H) A ⊤
    ⟨1, zero_le_one, fun x ↦ by simp⟩

/-- **Bhatia-Šemrl Theorem (Theorem 1.3 / Theorem 4.8)** (`\label{Bhatia-Semrl}`, proved at
`main.tex`, lines 641–648): let $H$ be a finite-dimensional complex Hilbert space (with
$H \ne \{0\}$) and let $T, A \in \mathbb{L}(H)$. Then $T \perp_B A$ if and only if there
exists $x \in M_T$ such that $\langle Tx, Ax \rangle = 0$. -/
theorem bhatia_semrl [Nontrivial H] [FiniteDimensional ℂ H] (T A : H →L[ℂ] H) :
    BirkhoffOrthogonal T A ↔ ∃ x ∈ normAttainmentSet T, inner ℂ (T x) (A x) = 0 := by
  constructor
  · intro hB
    by_contra hnone
    push Not at hnone
    let W : Set ℂ := generalizedNumericalRange T A (normAttainmentSubmodule T)
    have hW_eq : W = (fun x : H ↦ inner ℂ (T x) (A x)) '' normAttainmentSet T := by
      ext z
      rw [mem_generalizedNumericalRange_iff, normAttainmentSet_eq_image_sphere T]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(y : H), ⟨y, ?_, rfl⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm]
        exact hy
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hy
        exact ⟨y, hy, rfl⟩
    have hW_conv : Convex ℝ W :=
      convex_generalizedNumericalRange T A (normAttainmentSubmodule T)
        ⟨‖T‖, norm_nonneg T, fun x ↦ x.2⟩
    have hW_cpt : IsCompact W := by
      rw [hW_eq]
      refine (isCompact_normAttainmentSet T).image ?_
      exact continuous_inner.comp (T.continuous.prodMk A.continuous)
    have hW_ne : W.Nonempty := by
      rw [hW_eq]
      exact (normAttainmentSet_nonempty T).image _
    have h0_not_W : (0 : ℂ) ∉ W := by
      rw [hW_eq]
      rintro ⟨x, hxM, hx0⟩
      exact hnone x hxM hx0
    obtain ⟨μ, hμW, hμ_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex hW_ne hW_cpt.isComplete hW_conv 0
    have hμ_ne : μ ≠ 0 := fun h ↦ h0_not_W (h ▸ hμW)
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    have hvar := (norm_eq_iInf_iff_real_inner_le_zero hW_conv hμW).mp hμ_min
    set κ : Circle := Circle.exp (Complex.arg μ)
    have hκ_coe : (κ : ℂ) = μ / (‖μ‖ : ℂ) := by
      refine eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)) ?_
      rw [mul_comm, Circle.coe_exp]
      exact Complex.norm_mul_exp_arg_mul_I μ
    have hre_pos : ∀ x ∈ normAttainmentSet T,
        0 < (((κ⁻¹ : Circle) : ℂ) * inner ℂ (T x) (A x)).re := by
      intro x hxM
      have hwW : inner ℂ (T x) (A x) ∈ W := by
        rw [hW_eq]
        exact ⟨x, hxM, rfl⟩
      have hle := hvar (inner ℂ (T x) (A x)) hwW
      rw [zero_sub] at hle
      have hinner_real :
          inner ℝ (-μ) (inner ℂ (T x) (A x) - μ) =
            -(star μ * inner ℂ (T x) (A x)).re + ‖μ‖ ^ 2 := by
        rw [Complex.inner, map_neg, sub_mul, mul_neg, mul_neg, Complex.sub_re,
          Complex.neg_re, Complex.neg_re, mul_comm _ ((starRingEnd ℂ) μ),
          Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, Complex.star_def]
        ring
      rw [hinner_real] at hle
      have hmu_re : ‖μ‖ ^ 2 ≤ (star μ * inner ℂ (T x) (A x)).re := by linarith
      have hκ_eq : ((κ⁻¹ : Circle) : ℂ) = star μ / (‖μ‖ : ℂ) := by
        rw [Circle.coe_inv_eq_conj, ← Complex.star_def, div_eq_mul_inv, hκ_coe, div_eq_mul_inv]
        simp
      rw [hκ_eq, div_mul_eq_mul_div, div_eq_mul_inv, ← Complex.ofReal_inv,
        mul_comm _ (((‖μ‖)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
      have hpos1 : 0 < (star μ * inner ℂ (T x) (A x)).re :=
        lt_of_lt_of_le (sq_pos_of_pos hμ_pos) hmu_re
      exact mul_pos (inv_pos.mpr hμ_pos) hpos1
    obtain ⟨x, hxM, hdir⟩ :=
      (birkhoffOrthogonal_op_hilbert_iff_forall_dir T A).mp hB κ⁻¹
    linarith [hre_pos x hxM]
  · rintro ⟨x, hxM, hinner0⟩
    rw [birkhoffOrthogonal_iff]
    intro c
    rw [mem_normAttainmentSet_iff] at hxM
    have hsq : ‖T x‖ ^ 2 ≤ ‖(T + c • A) x‖ ^ 2 := by
      simp only [add_apply, smul_apply]
      rw [@norm_add_sq ℂ, inner_smul_right, hinner0, mul_zero, map_zero]
      nlinarith [norm_nonneg (c • A x)]
    have hle : ‖T x‖ ≤ ‖(T + c • A) x‖ := by
      nlinarith [norm_nonneg (T x), norm_nonneg ((T + c • A) x)]
    calc
      ‖T‖ = ‖T x‖ := hxM.2.symm
      _ ≤ ‖(T + c • A) x‖ := hle
      _ ≤ ‖T + c • A‖ * ‖x‖ := (T + c • A).le_opNorm x
      _ = ‖T + c • A‖ := by rw [hxM.1, mul_one]

end ToeplitzHausdorffAndBhatiaSemrl

end Papers.arxiv_2109_12775
