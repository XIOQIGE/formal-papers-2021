module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00078.Jacobian
public import Papers.arxiv_2103_00078.SpectralInvariants

import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Ortho-Derivatives of Quadratic APN Functions

Formalizes Section 4.1.2 (`sec:invariants-list-new`) of `arXiv:2103.00078`
(`ArXiv_final_2.tex`):
the ortho-derivative predicate and its canonical variant, the hyperplane and existence-uniqueness
characterization of quadratic APN functions, the left-kernel correspondence with
`Papers.arxiv_2103_00078.linJacobian`, the extended-affine transformation law
$\pi_G = (A_0^T)^{-1} \circ \pi_F \circ B_0$, EA-invariance of the affine equivalence class and
derived differential, extended Walsh, and thickness spectra of $\pi_F$, and bijectivity of
$\pi_F$ in odd dimensions versus non-bijectivity in even dimensions.

## Main declarations

* `Papers.arxiv_2103_00078.IsOrthoDerivative`,
  `Papers.arxiv_2103_00078.IsCanonicalOrthoDerivative`,
  `Papers.arxiv_2103_00078.isOrthoDerivative_iff_dotProduct_polarizedDeriv`:
  ortho-derivative and canonical ortho-derivative predicates.
* `Papers.arxiv_2103_00078.finrank_range_polarizedDerivLinear_eq_sub_one_iff`,
  `Papers.arxiv_2103_00078.isAlmostPerfectNonlinear_iff_existsUnique_orthoDerivative`,
  `Papers.arxiv_2103_00078.orthoDerivative`: hyperplane characterization of quadratic APN
  functions, existence and uniqueness equivalence, and canonical `orthoDerivative` API.
* `Papers.arxiv_2103_00078.orthoDerivative_vecMul_linJacobian_eq_zero`,
  `Papers.arxiv_2103_00078.orthoDerivative_transpose_mulVec_linJacobian_eq_zero`,
  `Papers.arxiv_2103_00078.vecMul_linJacobian_eq_zero_iff`,
  `Papers.arxiv_2103_00078.transpose_mulVec_linJacobian_eq_zero_iff`:
  left-kernel characterization of $J_{\mathrm{lin}} F(a)$.
* `Papers.arxiv_2103_00078.isCanonicalOrthoDerivative_ea_comp`,
  `Papers.arxiv_2103_00078.orthoDerivative_ea_eq`:
  extended-affine transformation law for ortho-derivatives.
* `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.orthoDerivative_isAffineEquiv`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.diffSpectrum_orthoDerivative_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.extendedWalshSpectrum_orthoDerivative_eq`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.thicknessSpectrum_orthoDerivative_eq`:
  EA-invariance of the affine equivalence class and spectra of the ortho-derivative.
* `Papers.arxiv_2103_00078.componentPolarBilin`,
  `Papers.arxiv_2103_00078.bijective_orthoDerivative_of_odd`,
  `Papers.arxiv_2103_00078.not_bijective_orthoDerivative_of_even`,
  `Papers.arxiv_2103_00078.bijective_orthoDerivative_iff_odd`,
  `Papers.arxiv_2103_00078.finrank_ker_dotProduct_polarizedDeriv_eq_one_of_odd`:
  alternating component polar form, bijectivity in odd dimensions, non-bijectivity in even
  dimensions, and radical dimension $1$ in odd dimensions.
* `Papers.arxiv_2103_00078.exists_even_quadApn_not_bijective_orthoDerivative`,
  `Papers.arxiv_2103_00078.exists_odd_quadApn_bijective_orthoDerivative`:
  concrete quadratic APN witnesses on $\mathbb{F}_2^2$ and $\mathbb{F}_2^3$.

## Source correspondence

* Section 4.1.2 (``, lines 2430–2608) of
  `ArXiv_final_2.tex`:
  `` (lines 2444–2447), existence/uniqueness lemma (lines 2453–2460),
  `` (lines 2466–2470), ``
  (lines 2492–2503), odd-dimension bijectivity and even-dimension non-bijectivity remark
  (lines 2555–2558), and EA-invariance of ortho-derivative spectra (lines 2586–2598).

## Formalization notes

`Papers.arxiv_2103_00078.orthoDerivative_vecMul_linJacobian_eq_zero` omits the ambient APN and
$1 \le n$ hypotheses since left-kernel membership holds for every quadratic map, strictly
generalizing that half of ``.
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset Matrix BooleanFunction
open scoped BigOperators

section OrthoDerivativeDef

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A function $\pi : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is an *ortho-derivative* for
$F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ if
$\pi(a) \cdot (F(x) + F(x+a) + F(0) + F(a)) = 0$ for all $x, a \in \mathbb{F}_2^n$. -/
def IsOrthoDerivative {n : ℕ} (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ x a : Fin n → ZMod 2, dotProduct (π a) (F x + F (x + a) + F 0 + F a) = 0

lemma isOrthoDerivative_def {n : ℕ} (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsOrthoDerivative F π =
      (∀ x a : Fin n → ZMod 2, dotProduct (π a) (F x + F (x + a) + F 0 + F a) = 0) :=
  rfl

lemma isOrthoDerivative_iff {n : ℕ} (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsOrthoDerivative F π ↔
      ∀ x a : Fin n → ZMod 2, dotProduct (π a) (F x + F (x + a) + F 0 + F a) = 0 :=
  Iff.rfl

/-- Characterization of `IsOrthoDerivative` via the polarized derivative `polarizedDeriv F x a`. -/
lemma isOrthoDerivative_iff_dotProduct_polarizedDeriv {n : ℕ}
    (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsOrthoDerivative F π ↔
      ∀ x a : Fin n → ZMod 2, dotProduct (π a) (polarizedDeriv F x a) = 0 := by
  rw [isOrthoDerivative_iff]
  refine forall₂_congr fun x a ↦ ?_
  have hpd : F x + F (x + a) + F 0 + F a = polarizedDeriv F x a := by
    rw [polarizedDeriv_apply]
    abel
  rw [hpd]

lemma IsOrthoDerivative.dotProduct_polarizedDeriv {n : ℕ}
    {F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hπ : IsOrthoDerivative F π)
    (x a : Fin n → ZMod 2) : dotProduct (π a) (polarizedDeriv F x a) = 0 :=
  (isOrthoDerivative_iff_dotProduct_polarizedDeriv F π).mp hπ x a

/-- A *canonical ortho-derivative* for $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is an
ortho-derivative $\pi$ satisfying $\pi(0) = 0$ and $\pi(x) \neq 0$ for all $x \neq 0$. -/
def IsCanonicalOrthoDerivative {n : ℕ} (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  IsOrthoDerivative F π ∧ π 0 = 0 ∧ ∀ x ≠ 0, π x ≠ 0

lemma isCanonicalOrthoDerivative_def {n : ℕ}
    (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsCanonicalOrthoDerivative F π =
      (IsOrthoDerivative F π ∧ π 0 = 0 ∧ ∀ x ≠ 0, π x ≠ 0) :=
  rfl

lemma isCanonicalOrthoDerivative_iff {n : ℕ}
    (F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsCanonicalOrthoDerivative F π ↔
      IsOrthoDerivative F π ∧ π 0 = 0 ∧ ∀ x ≠ 0, π x ≠ 0 :=
  Iff.rfl

lemma IsCanonicalOrthoDerivative.isOrthoDerivative {n : ℕ}
    {F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hπ : IsCanonicalOrthoDerivative F π) :
    IsOrthoDerivative F π :=
  hπ.1

lemma IsCanonicalOrthoDerivative.map_zero {n : ℕ}
    {F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hπ : IsCanonicalOrthoDerivative F π) :
    π 0 = 0 :=
  hπ.2.1

lemma IsCanonicalOrthoDerivative.ne_zero {n : ℕ}
    {F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hπ : IsCanonicalOrthoDerivative F π)
    {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    π x ≠ 0 :=
  hπ.2.2 x hx

end OrthoDerivativeDef

section HyperplaneAndExistenceUniqueness

private def dotProductBilin (n : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) dotProduct
    add_dotProduct
    (fun c u v ↦ by simp [smul_dotProduct])
    dotProduct_add
    (fun c u v ↦ by simp [dotProduct_smul])

private lemma dotProductBilin_apply {n : ℕ} (u v : Fin n → ZMod 2) :
    dotProductBilin n u v = dotProduct u v :=
  rfl

private lemma dotProductBilin_isSymm (n : ℕ) : (dotProductBilin n).IsSymm :=
  ⟨dotProduct_comm⟩

private lemma dotProductBilin_isRefl (n : ℕ) : (dotProductBilin n).IsRefl :=
  (dotProductBilin_isSymm n).isRefl

private lemma dotProductBilin_nondegenerate (n : ℕ) : (dotProductBilin n).Nondegenerate := by
  have hleft : (dotProductBilin n).SeparatingLeft := fun u hu ↦ by
    ext i
    simpa [dotProductBilin_apply, dotProduct_single] using hu (Pi.single i 1)
  exact ⟨hleft, fun v hv ↦ hleft v fun x ↦ (dotProductBilin_isRefl n) x v (hv x)⟩

private lemma mem_orthogonal_range_polarizedDerivLinear_iff {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a v : Fin n → ZMod 2) :
    v ∈ (dotProductBilin n).orthogonal (LinearMap.range (polarizedDerivLinear hF a)) ↔
      ∀ x : Fin n → ZMod 2, dotProduct v (polarizedDeriv F x a) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv x
    rw [dotProduct_comm]
    exact hv (polarizedDeriv F x a) ⟨x, rfl⟩
  · rintro hv w ⟨x, rfl⟩
    rw [dotProductBilin_apply, polarizedDerivLinear_apply, dotProduct_comm]
    exact hv x

/-- A quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ ($n \ge 1$) is APN if and only
if the image of $x \mapsto \Delta_x \Delta_a F(0)$ is a hyperplane (dimension $n - 1$) for every
nonzero $a \in \mathbb{F}_2^n$. -/
theorem finrank_range_polarizedDerivLinear_eq_sub_one_iff {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsAlmostPerfectNonlinear F ↔
      ∀ a ≠ 0, Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a)) = n - 1 := by
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two hn hF]
  refine forall_congr' fun a ↦ imp_congr_right fun ha ↦ ?_
  have ha_ker : a ∈ LinearMap.ker (polarizedDerivLinear hF a) := by
    rw [LinearMap.mem_ker, polarizedDerivLinear_apply, polarizedDeriv_self]
  have hspan_le : Submodule.span (ZMod 2) {a} ≤ LinearMap.ker (polarizedDerivLinear hF a) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_ker)
  have hspan_rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a}) = 1 :=
    finrank_span_singleton ha
  have hker_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (polarizedDerivLinear hF a)) :=
    hspan_rank ▸ Submodule.finrank_mono hspan_le
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a)) +
      Module.finrank (ZMod 2) (LinearMap.ker (polarizedDerivLinear hF a)) = n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_range_add_finrank_ker (polarizedDerivLinear hF a)
  have hmem_span : ∀ x : Fin n → ZMod 2, x ∈ Submodule.span (ZMod 2) {a} ↔ x = 0 ∨ x = a := by
    intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      rcases zmod2_cases c with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
  have hker_iff : (∀ x : Fin n → ZMod 2, polarizedDeriv F x a = 0 → x = 0 ∨ x = a) ↔
      LinearMap.ker (polarizedDerivLinear hF a) = Submodule.span (ZMod 2) {a} := by
    constructor
    · intro h
      refine le_antisymm (fun x hx ↦ (hmem_span x).mpr (h x hx)) hspan_le
    · intro heq x hx
      have hmem : x ∈ Submodule.span (ZMod 2) {a} := heq ▸ hx
      exact (hmem_span x).mp hmem
  have hdim_iff : LinearMap.ker (polarizedDerivLinear hF a) = Submodule.span (ZMod 2) {a} ↔
      Module.finrank (ZMod 2) (LinearMap.ker (polarizedDerivLinear hF a)) = 1 := by
    constructor
    · intro heq
      rw [heq, hspan_rank]
    · intro hdim
      exact (Submodule.eq_of_le_of_finrank_le hspan_le (by omega)).symm
  rw [hker_iff, hdim_iff]
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  omega

private lemma exists_isCanonicalOrthoDerivative_of_vecBoolDeg_le_two {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    ∃ π, IsCanonicalOrthoDerivative F π := by
  classical
  have hex : ∀ a : Fin n → ZMod 2, a ≠ 0 →
      ∃ v : Fin n → ZMod 2, v ≠ 0 ∧ ∀ x, dotProduct v (polarizedDeriv F x a) = 0 := by
    intro a ha
    let L := polarizedDerivLinear hF a
    let W := (dotProductBilin n).orthogonal (LinearMap.range L)
    have ha_ker : a ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, polarizedDerivLinear_apply, polarizedDeriv_self]
    have hspan_le : Submodule.span (ZMod 2) {a} ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_ker)
    have hker_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      rw [← finrank_span_singleton (K := ZMod 2) ha]
      exact Submodule.finrank_mono hspan_le
    have hrank : Module.finrank (ZMod 2) (LinearMap.range L) +
        Module.finrank (ZMod 2) (LinearMap.ker L) = n := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.finrank_range_add_finrank_ker L
    have hW_rank : Module.finrank (ZMod 2) W = n - Module.finrank (ZMod 2) (LinearMap.range L) := by
      simpa [W, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.BilinForm.finrank_orthogonal (dotProductBilin_nondegenerate n)
          (LinearMap.range L)
    have hW_pos : 0 < Module.finrank (ZMod 2) W := by omega
    have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hW_pos
      omega
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW_ne_bot
    exact ⟨v, hv0, (mem_orthogonal_range_polarizedDerivLinear_iff hF a v).mp hvW⟩
  refine ⟨fun a ↦ if ha : a = 0 then 0 else Classical.choose (hex a ha), ?_⟩
  rw [isCanonicalOrthoDerivative_iff, isOrthoDerivative_iff_dotProduct_polarizedDeriv]
  refine ⟨fun x a ↦ ?_, by simp, fun a ha ↦ ?_⟩
  · split_ifs with h0
    · subst h0
      rw [polarizedDeriv_zero_right, dotProduct_zero]
    · exact (Classical.choose_spec (hex a h0)).2 x
  · split_ifs with h0
    · exact absurd h0 ha
    · exact (Classical.choose_spec (hex a h0)).1

/-- A quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ ($n \ge 1$) is APN if and only
if it admits a unique canonical ortho-derivative. -/
theorem isAlmostPerfectNonlinear_iff_existsUnique_orthoDerivative {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsAlmostPerfectNonlinear F ↔ ∃! π, IsCanonicalOrthoDerivative F π := by
  constructor
  · intro hAPN
    obtain ⟨π₀, hπ₀⟩ := exists_isCanonicalOrthoDerivative_of_vecBoolDeg_le_two hF
    refine ⟨π₀, hπ₀, fun π hπ ↦ ?_⟩
    funext a
    by_cases ha : a = 0
    · rw [ha, hπ.2.1, hπ₀.2.1]
    · let W := (dotProductBilin n).orthogonal (LinearMap.range (polarizedDerivLinear hF a))
      have hr : Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a)) = n - 1 :=
        (finrank_range_polarizedDerivLinear_eq_sub_one_iff hn hF).mp hAPN a ha
      have hW_rank : Module.finrank (ZMod 2) W = 1 := by
        have h := LinearMap.BilinForm.finrank_orthogonal (dotProductBilin_nondegenerate n)
          (LinearMap.range (polarizedDerivLinear hF a))
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr] at h
        rw [h, Nat.sub_sub_self hn]
      have hmem₀ : π₀ a ∈ W :=
        (mem_orthogonal_range_polarizedDerivLinear_iff hF a (π₀ a)).mpr
          fun x ↦ hπ₀.1.dotProduct_polarizedDeriv x a
      have hmem : π a ∈ W :=
        (mem_orthogonal_range_polarizedDerivLinear_iff hF a (π a)).mpr
          fun x ↦ hπ.1.dotProduct_polarizedDeriv x a
      have hspan : W = Submodule.span (ZMod 2) {π₀ a} :=
        eq_span_singleton_of_mem_of_finrank_eq_one hW_rank hmem₀ (hπ₀.2.2 a ha)
      rw [hspan, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      rcases zmod2_cases c with rfl | rfl
      · rw [zero_smul] at hc
        exact absurd hc.symm (hπ.2.2 a ha)
      · rw [one_smul] at hc
        exact hc.symm
  · rintro ⟨π₀, -, huniq⟩
    by_contra hnotAPN
    have hnot : ¬ ∀ a ≠ 0,
        Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a)) = n - 1 := by
      rwa [← finrank_range_polarizedDerivLinear_eq_sub_one_iff hn hF]
    push Not at hnot
    rcases hnot with ⟨a₀, ha₀, hne_rank⟩
    let W := (dotProductBilin n).orthogonal (LinearMap.range (polarizedDerivLinear hF a₀))
    have ha₀_ker : a₀ ∈ LinearMap.ker (polarizedDerivLinear hF a₀) := by
      rw [LinearMap.mem_ker, polarizedDerivLinear_apply, polarizedDeriv_self]
    have hker_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (polarizedDerivLinear hF a₀)) := by
      rw [← finrank_span_singleton (K := ZMod 2) ha₀]
      exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha₀_ker))
    have hrank : Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a₀)) +
        Module.finrank (ZMod 2) (LinearMap.ker (polarizedDerivLinear hF a₀)) = n := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.finrank_range_add_finrank_ker (polarizedDerivLinear hF a₀)
    have hW_rank : Module.finrank (ZMod 2) W =
        n - Module.finrank (ZMod 2) (LinearMap.range (polarizedDerivLinear hF a₀)) := by
      simpa [W, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        LinearMap.BilinForm.finrank_orthogonal (dotProductBilin_nondegenerate n)
          (LinearMap.range (polarizedDerivLinear hF a₀))
    have hW_ge_two : 2 ≤ Module.finrank (ZMod 2) W := by
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
      omega
    have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hW_ge_two
      omega
    obtain ⟨v₁, hv₁W, hv₁_ne⟩ := (Submodule.ne_bot_iff W).mp hW_ne_bot
    have hnot_le : ¬ W ≤ Submodule.span (ZMod 2) {v₁} := fun hle ↦ by
      have hle_rank := (Submodule.finrank_mono hle).trans (finrank_span_singleton hv₁_ne).le
      omega
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    rcases hnot_le with ⟨v₂, hv₂W, hv₂_not_span⟩
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv₂_not_span (h0 ▸ Submodule.zero_mem _)
    have hv₁₂_ne : v₁ ≠ v₂ := fun heq ↦
      hv₂_not_span (heq ▸ Submodule.mem_span_singleton_self v₁)
    obtain ⟨πbase, hπbase⟩ := exists_isCanonicalOrthoDerivative_of_vecBoolDeg_le_two hF
    let π₁ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun a ↦ if a = a₀ then v₁ else πbase a
    let π₂ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun a ↦ if a = a₀ then v₂ else πbase a
    have hmk_canon : ∀ v : Fin n → ZMod 2, v ≠ 0 → v ∈ W →
        IsCanonicalOrthoDerivative F (fun a ↦ if a = a₀ then v else πbase a) := by
      intro v hv0 hvW
      rw [isCanonicalOrthoDerivative_iff, isOrthoDerivative_iff_dotProduct_polarizedDeriv]
      refine ⟨fun x a ↦ ?_, by simp [ha₀.symm, hπbase.2.1], fun a ha ↦ ?_⟩
      · split_ifs with h
        · rw [h]
          exact (mem_orthogonal_range_polarizedDerivLinear_iff hF a₀ v).mp hvW x
        · exact hπbase.1.dotProduct_polarizedDeriv x a
      · split_ifs
        · exact hv0
        · exact hπbase.2.2 a ha
    have h1 := huniq π₁ (hmk_canon v₁ hv₁_ne hv₁W)
    have h2 := huniq π₂ (hmk_canon v₂ hv₂_ne hv₂W)
    have h12 : π₁ a₀ = π₂ a₀ := congrFun (h1.trans h2.symm) a₀
    simp only [π₁, π₂, ↓reduceIte] at h12
    exact hv₁₂_ne h12

/-- Canonical ortho-derivative $\pi_F$ of a vectorial Boolean function
$F : \mathbb{F}_2^n \to \mathbb{F}_2^n$. When $F$ is quadratic APN with $n \ge 1$, this is the
unique ortho-derivative satisfying $\pi_F(0) = 0$ and $\pi_F(x) \neq 0$ for all $x \neq 0$. -/
noncomputable def orthoDerivative {n : ℕ}
    (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) → (Fin n → ZMod 2) := by
  classical
  exact if h : ∃ π, IsCanonicalOrthoDerivative F π then Classical.choose h else 0

@[simp, grind =]
lemma orthoDerivative_zero {n : ℕ} (F : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    orthoDerivative F 0 = 0 := by
  classical
  rw [orthoDerivative]
  split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

/-- For every quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$, the canonical choice
`orthoDerivative F` is a canonical ortho-derivative. -/
theorem isCanonicalOrthoDerivative_orthoDerivative {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsCanonicalOrthoDerivative F (orthoDerivative F) := by
  classical
  have hex : ∃ π, IsCanonicalOrthoDerivative F π :=
    exists_isCanonicalOrthoDerivative_of_vecBoolDeg_le_two hF
  rw [orthoDerivative]
  split_ifs
  exact Classical.choose_spec hex

/-- For every quadratic function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$, `orthoDerivative F`
is an ortho-derivative for $F$. -/
theorem isOrthoDerivative_orthoDerivative {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2) :
    IsOrthoDerivative F (orthoDerivative F) :=
  (isCanonicalOrthoDerivative_orthoDerivative hF).1

lemma orthoDerivative_ne_zero {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    {x : Fin n → ZMod 2} (hx : x ≠ 0) :
    orthoDerivative F x ≠ 0 :=
  (isCanonicalOrthoDerivative_orthoDerivative hF).2.2 x hx

lemma orthoDerivative_eq_zero_iff {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (x : Fin n → ZMod 2) :
    orthoDerivative F x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ by_contra fun hne ↦ orthoDerivative_ne_zero hF hne hx,
   fun hx ↦ by rw [hx, orthoDerivative_zero]⟩

/-- Uniqueness of `orthoDerivative F`: any canonical ortho-derivative of a quadratic APN function
$F$ ($n \ge 1$) coincides with `orthoDerivative F`. -/
theorem orthoDerivative_eq_of_isCanonicalOrthoDerivative {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F)
    {π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hπ : IsCanonicalOrthoDerivative F π) :
    orthoDerivative F = π := by
  obtain ⟨π₀, -, huniq⟩ := (isAlmostPerfectNonlinear_iff_existsUnique_orthoDerivative hn hF).mp hAPN
  exact (huniq (orthoDerivative F) (isCanonicalOrthoDerivative_orthoDerivative hF)).trans
    (huniq π hπ).symm

end HyperplaneAndExistenceUniqueness

section LeftKernelOfLinJacobian

private lemma vecMul_linJacobian_eq_zero_iff_forall_dotProduct {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a v : Fin n → ZMod 2) :
    Matrix.vecMul v (linJacobian F a) = 0 ↔
      ∀ x : Fin n → ZMod 2, dotProduct v (polarizedDeriv F x a) = 0 := by
  constructor
  · intro hv x
    rw [polarizedDeriv_comm, ← linJacobian_mulVec_of_vecBoolDeg_le_two hF a x,
      Matrix.dotProduct_mulVec, hv, zero_dotProduct]
  · intro hv
    ext j
    have hj := hv (Pi.single j 1)
    rw [polarizedDeriv_comm, ← linJacobian_mulVec_of_vecBoolDeg_le_two hF a (Pi.single j 1),
      Matrix.dotProduct_mulVec] at hj
    simpa [dotProduct_single] using hj

/-- Any ortho-derivative $\pi$ of a quadratic function $F$ sends every $a \in \mathbb{F}_2^n$ into
the left kernel of $J_{\mathrm{lin}} F(a)$. -/
theorem vecMul_linJacobian_eq_zero_of_isOrthoDerivative {n : ℕ}
    {F π : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hπ : IsOrthoDerivative F π) (a : Fin n → ZMod 2) :
    Matrix.vecMul (π a) (linJacobian F a) = 0 :=
  (vecMul_linJacobian_eq_zero_iff_forall_dotProduct hF a (π a)).mpr fun x ↦
    hπ.dotProduct_polarizedDeriv x a

/-- For every quadratic function $F$ and every $a \in \mathbb{F}_2^n$, the canonical
ortho-derivative value $\pi_F(a)$ lies in the left kernel of $J_{\mathrm{lin}} F(a)$. -/
theorem orthoDerivative_vecMul_linJacobian_eq_zero {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a : Fin n → ZMod 2) :
    Matrix.vecMul (orthoDerivative F a) (linJacobian F a) = 0 :=
  vecMul_linJacobian_eq_zero_of_isOrthoDerivative hF (isOrthoDerivative_orthoDerivative hF) a

/-- Transpose form of left-kernel membership for `orthoDerivative F a`. -/
theorem orthoDerivative_transpose_mulVec_linJacobian_eq_zero {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (a : Fin n → ZMod 2) :
    (linJacobian F a)ᵀ.mulVec (orthoDerivative F a) = 0 := by
  rw [Matrix.mulVec_transpose]
  exact orthoDerivative_vecMul_linJacobian_eq_zero hF a

/-- Left-kernel characterization of $\pi_F(a)$: for a quadratic APN function $F$ ($n \ge 1$) and
$a \neq 0$, a nonzero vector $v$ satisfies $v J_{\mathrm{lin}} F(a) = 0$ if and only if
$v = \pi_F(a)$. -/
theorem vecMul_linJacobian_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) {a : Fin n → ZMod 2} (ha : a ≠ 0)
    (v : Fin n → ZMod 2) :
    (v ≠ 0 ∧ Matrix.vecMul v (linJacobian F a) = 0) ↔ v = orthoDerivative F a := by
  constructor
  · rintro ⟨hv0, hvker⟩
    have hv_orth : ∀ x, dotProduct v (polarizedDeriv F x a) = 0 :=
      (vecMul_linJacobian_eq_zero_iff_forall_dotProduct hF a v).mp hvker
    let π' : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
      fun b ↦ if b = a then v else orthoDerivative F b
    have hπ' : IsCanonicalOrthoDerivative F π' := by
      rw [isCanonicalOrthoDerivative_iff, isOrthoDerivative_iff_dotProduct_polarizedDeriv]
      refine ⟨fun x b ↦ ?_, ?_, fun b hb ↦ ?_⟩
      · dsimp only [π']
        split_ifs with hba
        · rw [hba]
          exact hv_orth x
        · exact (isOrthoDerivative_orthoDerivative hF).dotProduct_polarizedDeriv x b
      · simp [π', ha.symm]
      · by_cases hba : b = a
        · simpa [π', hba] using hv0
        · simp [π', hba, orthoDerivative_ne_zero hF hb]
    have heq := orthoDerivative_eq_of_isCanonicalOrthoDerivative hn hF hAPN hπ'
    have hat := congrFun heq a
    simpa [π'] using hat.symm
  · rintro rfl
    exact ⟨orthoDerivative_ne_zero hF ha, orthoDerivative_vecMul_linJacobian_eq_zero hF a⟩

/-- Transpose form of the left-kernel characterization: for a quadratic APN function $F$ ($n \ge 1$)
and $a \neq 0$, $(v \neq 0 \wedge (J_{\mathrm{lin}} F(a))^T v = 0) \iff v = \pi_F(a)$. -/
theorem transpose_mulVec_linJacobian_eq_zero_iff {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) {a : Fin n → ZMod 2} (ha : a ≠ 0)
    (v : Fin n → ZMod 2) :
    (v ≠ 0 ∧ (linJacobian F a)ᵀ.mulVec v = 0) ↔ v = orthoDerivative F a := by
  rw [Matrix.mulVec_transpose]
  exact vecMul_linJacobian_eq_zero_iff hn hF hAPN ha v

end LeftKernelOfLinJacobian

section EAEquivalenceLaw

/-- Extended-affine transport of canonical ortho-derivatives: if $\pi_F$ is a canonical
ortho-derivative for a quadratic function $F$, then $(A_0^T)^{-1} \circ \pi_F \circ B_0$ is a
canonical ortho-derivative for $G = A \circ F \circ B + C$. -/
theorem isCanonicalOrthoDerivative_ea_comp {n : ℕ}
    {F G πF : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (A B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2))
    (hG : G = fun x ↦ A (F (B x)) + C x)
    (hπF : IsCanonicalOrthoDerivative F πF) :
    IsCanonicalOrthoDerivative G
      (fun a ↦ ((affineLinearMat A)ᵀ)⁻¹.mulVec (πF ((affineLinearMat B).mulVec a))) := by
  have hG_deg : vecBoolDeg G ≤ 2 :=
    (vecBoolDeg_ea_le_two_iff ((isExtendedAffineEquiv_def _ _).mpr ⟨A, B, C, hG⟩)).mp hF
  have hA : IsUnit (affineLinearMat A).det := isUnit_det_affineLinearMat A
  have hAT : IsUnit (affineLinearMat A)ᵀ.det := Matrix.isUnit_det_transpose _ hA
  have hmul_inv : (affineLinearMat A)ᵀ * ((affineLinearMat A)ᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hAT
  have hinv_inj : Function.Injective (((affineLinearMat A)ᵀ)⁻¹).mulVec := fun u v huv ↦ by
    have h1 := congrArg (affineLinearMat A)ᵀ.mulVec huv
    simpa [Matrix.mulVec_mulVec, hmul_inv] using h1
  have hB_inj : Function.Injective (affineLinearMat B).mulVec := fun u v huv ↦ by
    rw [affineLinearMat_mulVec, affineLinearMat_mulVec] at huv
    exact B.linear.injective huv
  rw [isCanonicalOrthoDerivative_iff, isOrthoDerivative_iff_dotProduct_polarizedDeriv]
  refine ⟨fun x a ↦ ?_, ?_, fun a ha ↦ ?_⟩
  · let u := (affineLinearMat B).mulVec a
    let w := ((affineLinearMat A)ᵀ)⁻¹.mulVec (πF u)
    have hker : Matrix.vecMul w (linJacobian G a) = 0 := by
      have hcancel : (affineLinearMat A)ᵀ *ᵥ w = πF u := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      have hinner : (linJacobian F u)ᵀ *ᵥ πF u = 0 := by
        rw [Matrix.mulVec_transpose]
        exact vecMul_linJacobian_eq_zero_of_isOrthoDerivative hF hπF.1 u
      rw [← Matrix.mulVec_transpose, linJacobian_ea_eq hF A B C hG a,
        Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hcancel]
      change (affineLinearMat B)ᵀ *ᵥ ((linJacobian F u)ᵀ *ᵥ πF u) = 0
      rw [hinner, Matrix.mulVec_zero]
    have hdot := congrArg (· ⬝ᵥ x) hker
    rw [zero_dotProduct, ← Matrix.dotProduct_mulVec,
      linJacobian_mulVec_of_vecBoolDeg_le_two hG_deg, polarizedDeriv_comm] at hdot
    exact hdot
  · simp [Matrix.mulVec_zero, hπF.2.1]
  · have hBa : (affineLinearMat B).mulVec a ≠ 0 := fun h0 ↦
      ha (hB_inj (h0.trans (Matrix.mulVec_zero _).symm))
    have hπBa : πF ((affineLinearMat B).mulVec a) ≠ 0 := hπF.2.2 _ hBa
    exact fun h0 ↦ hπBa (hinv_inj (h0.trans (Matrix.mulVec_zero _).symm))

/-- Extended-affine transformation law for ortho-derivatives: if $F : \mathbb{F}_2^n \to
\mathbb{F}_2^n$ ($n \ge 1$) is quadratic APN and $G = A \circ F \circ B + C$ with affine
permutations $A, B$ and affine map $C$, then
$\pi_G = (A_0^T)^{-1} \circ \pi_F \circ B_0$. -/
theorem orthoDerivative_ea_eq {n : ℕ} (hn : 1 ≤ n)
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F)
    (A B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin n → ZMod 2))
    (hG : G = fun x ↦ A (F (B x)) + C x) :
    orthoDerivative G =
      fun a ↦ ((affineLinearMat A)ᵀ)⁻¹.mulVec
        (orthoDerivative F ((affineLinearMat B).mulVec a)) := by
  have hEA : IsExtendedAffineEquiv F G := (isExtendedAffineEquiv_def _ _).mpr ⟨A, B, C, hG⟩
  have hG_deg : vecBoolDeg G ≤ 2 := (vecBoolDeg_ea_le_two_iff hEA).mp hF
  have hG_apn : IsAlmostPerfectNonlinear G := hEA.isAlmostPerfectNonlinear_iff.mp hAPN
  have hcanon := isCanonicalOrthoDerivative_ea_comp hF A B C hG
    (isCanonicalOrthoDerivative_orthoDerivative hF)
  exact orthoDerivative_eq_of_isCanonicalOrthoDerivative hn hG_deg hG_apn hcanon

end EAEquivalenceLaw

section EAInvarianceOfOrthoSpectra

/-- Extended-affine equivalence of quadratic APN functions ($n \ge 1$) induces affine equivalence
of their canonical ortho-derivatives. -/
theorem IsExtendedAffineEquiv.orthoDerivative_isAffineEquiv {n : ℕ} (hn : 1 ≤ n)
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) (h : IsExtendedAffineEquiv F G) :
    IsAffineEquiv (orthoDerivative F) (orthoDerivative G) := by
  rcases (isExtendedAffineEquiv_def _ _).mp h with ⟨A, B, C, hG⟩
  have hA : IsUnit (affineLinearMat A).det := isUnit_det_affineLinearMat A
  have hAT : IsUnit (affineLinearMat A)ᵀ.det := Matrix.isUnit_det_transpose _ hA
  have hAinv_det : IsUnit (((affineLinearMat A)ᵀ)⁻¹).det :=
    Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv _ hAT)
  let A' : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    affineEquivOfMatrix (((affineLinearMat A)ᵀ)⁻¹) hAinv_det 0
  let B' : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2) :=
    affineEquivOfMatrix (affineLinearMat B) (isUnit_det_affineLinearMat B) 0
  refine ⟨A', B', ?_⟩
  rw [orthoDerivative_ea_eq hn hF hAPN A B C hG]
  ext a i
  simp [A', B']

/-- EA-equivalence of quadratic APN functions ($n \ge 1$) preserves the differential spectrum of
their ortho-derivatives. -/
theorem IsExtendedAffineEquiv.diffSpectrum_orthoDerivative_eq {n : ℕ} (hn : 1 ≤ n)
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) (h : IsExtendedAffineEquiv F G) :
    diffSpectrum (orthoDerivative F) = diffSpectrum (orthoDerivative G) :=
  (h.orthoDerivative_isAffineEquiv hn hF hAPN).isExtendedAffineEquiv.diffSpectrum_eq

/-- EA-equivalence of quadratic APN functions ($n \ge 1$) preserves the extended Walsh spectrum of
their ortho-derivatives. -/
theorem IsExtendedAffineEquiv.extendedWalshSpectrum_orthoDerivative_eq {n : ℕ} (hn : 1 ≤ n)
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) (h : IsExtendedAffineEquiv F G) :
    extendedWalshSpectrum (orthoDerivative F) = extendedWalshSpectrum (orthoDerivative G) :=
  (h.orthoDerivative_isAffineEquiv hn hF hAPN).extendedWalshSpectrum_eq

/-- EA-equivalence of quadratic APN functions ($n \ge 1$) preserves the thickness spectrum of their
ortho-derivatives. -/
theorem IsExtendedAffineEquiv.thicknessSpectrum_orthoDerivative_eq {n : ℕ} (hn : 1 ≤ n)
    {F G : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) (h : IsExtendedAffineEquiv F G) :
    thicknessSpectrum (orthoDerivative F) = thicknessSpectrum (orthoDerivative G) :=
  (h.orthoDerivative_isAffineEquiv hn hF hAPN).isExtendedAffineEquiv.thicknessSpectrum_eq

end EAInvarianceOfOrthoSpectra

section BijectivityParity

/-- Alternating bilinear form $(x, a) \mapsto b \cdot \Delta_x \Delta_a F(0)$ associated with a
component $b \in \mathbb{F}_2^n$ of a quadratic function $F$. -/
def componentPolarBilin {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b : Fin n → ZMod 2) : LinearMap.BilinForm (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x a ↦ dotProduct b (polarizedDeriv F x a))
    (fun x y a ↦ by rw [polarizedDeriv_add_left_of_vecBoolDeg_le_two hF, dotProduct_add])
    (fun c x a ↦ by
      rcases zmod2_cases c with rfl | rfl <;>
        [rw [zero_smul, polarizedDeriv_zero_left, dotProduct_zero, zero_smul];
         rw [one_smul, one_smul]])
    (fun x a₁ a₂ ↦ by rw [polarizedDeriv_add_right_of_vecBoolDeg_le_two hF, dotProduct_add])
    (fun c x a ↦ by
      rcases zmod2_cases c with rfl | rfl <;>
        [rw [zero_smul, polarizedDeriv_zero_right, dotProduct_zero, zero_smul];
         rw [one_smul, one_smul]])

lemma componentPolarBilin_def {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b : Fin n → ZMod 2) :
    componentPolarBilin hF b =
      LinearMap.mk₂ (ZMod 2) (fun x a ↦ dotProduct b (polarizedDeriv F x a))
        (fun x y a ↦ by rw [polarizedDeriv_add_left_of_vecBoolDeg_le_two hF, dotProduct_add])
        (fun c x a ↦ by
          rcases zmod2_cases c with rfl | rfl <;>
            [rw [zero_smul, polarizedDeriv_zero_left, dotProduct_zero, zero_smul];
             rw [one_smul, one_smul]])
        (fun x a₁ a₂ ↦ by rw [polarizedDeriv_add_right_of_vecBoolDeg_le_two hF, dotProduct_add])
        (fun c x a ↦ by
          rcases zmod2_cases c with rfl | rfl <;>
            [rw [zero_smul, polarizedDeriv_zero_right, dotProduct_zero, zero_smul];
             rw [one_smul, one_smul]]) :=
  rfl

@[simp, grind =]
lemma componentPolarBilin_apply {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b x a : Fin n → ZMod 2) :
    componentPolarBilin hF b x a = dotProduct b (polarizedDeriv F x a) :=
  rfl

private lemma isAlt_componentPolarBilin {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b : Fin n → ZMod 2) : (componentPolarBilin hF b).IsAlt := fun x ↦ by
  rw [componentPolarBilin_apply, polarizedDeriv_self, dotProduct_zero]

private lemma mem_ker_componentPolarBilin_iff {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b a : Fin n → ZMod 2) :
    a ∈ LinearMap.ker (componentPolarBilin hF b) ↔
      Matrix.vecMul b (linJacobian F a) = 0 := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff, vecMul_linJacobian_eq_zero_iff_forall_dotProduct hF]
  refine forall_congr' fun x ↦ ?_
  change componentPolarBilin hF b a x = 0 ↔ dotProduct b (polarizedDeriv F x a) = 0
  rw [componentPolarBilin_apply, polarizedDeriv_comm]

private lemma even_finrank_quotient_ker_componentPolarBilin {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b : Fin n → ZMod 2) :
    Even (Module.finrank (ZMod 2)
      ((Fin n → ZMod 2) ⧸ LinearMap.ker (componentPolarBilin hF b))) := by
  let B := componentPolarBilin hF b
  have hAlt : B.IsAlt := isAlt_componentPolarBilin hF b
  have hRefl : B.IsRefl := hAlt.isRefl
  let BQ : LinearMap.BilinForm (ZMod 2) ((Fin n → ZMod 2) ⧸ LinearMap.ker B) :=
    LinearMap.IsRefl.liftQ₂ B (LinearMap.ker B) hRefl le_rfl
  have hAltQ : BQ.IsAlt := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H u => exact hAlt u
  have hReflQ : BQ.IsRefl := hAltQ.isRefl
  have hleftQ : BQ.SeparatingLeft := fun q hq ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H u =>
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      exact LinearMap.ext fun y ↦ hq (Submodule.Quotient.mk y)
  have hndQ : BQ.Nondegenerate :=
    ⟨hleftQ, fun q hq ↦ hleftQ q fun p ↦ hReflQ p q (hq p)⟩
  exact LinearMap.BilinForm.IsAlt.even_finrank hAltQ hndQ

private lemma finrank_quotient_add_ker_componentPolarBilin {n : ℕ}
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (b : Fin n → ZMod 2) :
    Module.finrank (ZMod 2)
        ((Fin n → ZMod 2) ⧸ LinearMap.ker (componentPolarBilin hF b)) +
      Module.finrank (ZMod 2) (LinearMap.ker (componentPolarBilin hF b)) = n := by
  have h := (LinearMap.ker (componentPolarBilin hF b)).finrank_quotient_add_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using h

/-- For a quadratic APN function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ with $n$ odd ($n \ge 1$),
its canonical ortho-derivative $\pi_F$ is bijective. -/
theorem bijective_orthoDerivative_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) :
    Function.Bijective (orthoDerivative F) := by
  refine Finite.surjective_iff_bijective.mp fun b ↦ ?_
  by_cases hb : b = 0
  · exact ⟨0, by rw [hb, orthoDerivative_zero]⟩
  · have heven := even_finrank_quotient_ker_componentPolarBilin hF b
    have hsum := finrank_quotient_add_ker_componentPolarBilin hF b
    have hker_odd : Odd (Module.finrank (ZMod 2) (LinearMap.ker (componentPolarBilin hF b))) := by
      rcases heven with ⟨q, hq⟩
      rcases hodd with ⟨k, hk⟩
      refine ⟨k - q, ?_⟩
      omega
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (componentPolarBilin hF b)) :=
      Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0] at hker_odd
        exact Nat.not_odd_zero hker_odd
    have hker_ne_bot : LinearMap.ker (componentPolarBilin hF b) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨a, ha_ker, ha0⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
    have hmul : Matrix.vecMul b (linJacobian F a) = 0 :=
      (mem_ker_componentPolarBilin_iff hF b a).mp ha_ker
    have hpi : b = orthoDerivative F a :=
      (vecMul_linJacobian_eq_zero_iff hn hF hAPN ha0 b).mp ⟨hb, hmul⟩
    exact ⟨a, hpi.symm⟩

/-- For a quadratic APN function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ with $n$ even ($n \ge 1$),
its canonical ortho-derivative $\pi_F$ is never bijective. -/
theorem not_bijective_orthoDerivative_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) :
    ¬ Function.Bijective (orthoDerivative F) := by
  intro hbij
  let b : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have hb : b ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, hn⟩
    simp [b] at h
  obtain ⟨a₀, ha₀_eq⟩ := hbij.2 b
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ by
    rw [h0, orthoDerivative_zero] at ha₀_eq
    exact hb ha₀_eq.symm
  have ha₀_ker : a₀ ∈ LinearMap.ker (componentPolarBilin hF b) := by
    rw [mem_ker_componentPolarBilin_iff hF b a₀]
    have hpair := (vecMul_linJacobian_eq_zero_iff hn hF hAPN ha₀ b).mpr ha₀_eq.symm
    exact hpair.2
  have hker_le : LinearMap.ker (componentPolarBilin hF b) ≤ Submodule.span (ZMod 2) {a₀} := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    · have hmul : Matrix.vecMul b (linJacobian F x) = 0 :=
        (mem_ker_componentPolarBilin_iff hF b x).mp hx
      have hpx : b = orthoDerivative F x :=
        (vecMul_linJacobian_eq_zero_iff hn hF hAPN hx0 b).mp ⟨hb, hmul⟩
      have hxa : x = a₀ := hbij.1 (hpx.symm.trans ha₀_eq.symm)
      rw [hxa]
      exact Submodule.mem_span_singleton_self a₀
  have hker_eq : LinearMap.ker (componentPolarBilin hF b) = Submodule.span (ZMod 2) {a₀} :=
    le_antisymm hker_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha₀_ker))
  have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker (componentPolarBilin hF b)) = 1 := by
    rw [hker_eq, finrank_span_singleton ha₀]
  have hq_even := even_finrank_quotient_ker_componentPolarBilin hF b
  have hsum := finrank_quotient_add_ker_componentPolarBilin hF b
  rw [hker_rank] at hsum
  rcases hq_even with ⟨q, hq⟩
  rcases heven with ⟨k, hk⟩
  omega

/-- For a quadratic APN function $F : \mathbb{F}_2^n \to \mathbb{F}_2^n$ ($n \ge 1$), its
canonical ortho-derivative $\pi_F$ is bijective if and only if $n$ is odd. -/
theorem bijective_orthoDerivative_iff_odd {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) :
    Function.Bijective (orthoDerivative F) ↔ Odd n := by
  refine ⟨fun hbij ↦ ?_, fun hodd ↦ bijective_orthoDerivative_of_odd hn hodd hF hAPN⟩
  rw [← Nat.not_even_iff_odd]
  intro heven
  exact not_bijective_orthoDerivative_of_even hn heven hF hAPN hbij

/-- In odd dimension, for every nonzero $b \in \mathbb{F}_2^n$, the radical of the alternating
bilinear form $(x, a) \mapsto b \cdot \Delta_x \Delta_a F(0)$ has dimension $1$. -/
theorem finrank_ker_dotProduct_polarizedDeriv_eq_one_of_odd {n : ℕ} (hn : 1 ≤ n)
    (hodd : Odd n) {F : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hF : vecBoolDeg F ≤ 2)
    (hAPN : IsAlmostPerfectNonlinear F) {b : Fin n → ZMod 2} (hb : b ≠ 0) :
    Module.finrank (ZMod 2) (LinearMap.ker (componentPolarBilin hF b)) = 1 := by
  have hbij := bijective_orthoDerivative_of_odd hn hodd hF hAPN
  obtain ⟨a₀, ha₀_eq⟩ := hbij.2 b
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ by
    rw [h0, orthoDerivative_zero] at ha₀_eq
    exact hb ha₀_eq.symm
  have ha₀_ker : a₀ ∈ LinearMap.ker (componentPolarBilin hF b) := by
    rw [mem_ker_componentPolarBilin_iff hF b a₀]
    exact ((vecMul_linJacobian_eq_zero_iff hn hF hAPN ha₀ b).mpr ha₀_eq.symm).2
  have hker_le : LinearMap.ker (componentPolarBilin hF b) ≤ Submodule.span (ZMod 2) {a₀} := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    · have hmul : Matrix.vecMul b (linJacobian F x) = 0 :=
        (mem_ker_componentPolarBilin_iff hF b x).mp hx
      have hpx : b = orthoDerivative F x :=
        (vecMul_linJacobian_eq_zero_iff hn hF hAPN hx0 b).mp ⟨hb, hmul⟩
      have hxa : x = a₀ := hbij.1 (hpx.symm.trans ha₀_eq.symm)
      rw [hxa]
      exact Submodule.mem_span_singleton_self a₀
  have hker_eq : LinearMap.ker (componentPolarBilin hF b) = Submodule.span (ZMod 2) {a₀} :=
    le_antisymm hker_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha₀_ker))
  rw [hker_eq, finrank_span_singleton ha₀]

end BijectivityParity

section NonVacuityWitnesses

private def quadApnTwo (x : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 :=
  fun i ↦ if i = 0 then x 0 * x 1 else 0

private lemma vecBoolDeg_quadApnTwo_le_two : vecBoolDeg quadApnTwo ≤ 2 := by
  rw [vecBoolDeg_le_iff]
  intro i
  fin_cases i
  · let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    have hev : (fun x ↦ MvPolynomial.eval x P) = fun x ↦ quadApnTwo x 0 := by
      ext x
      simp [P, quadApnTwo]
    change boolDeg (fun x ↦ quadApnTwo x 0) ≤ 2
    rw [← hev]
    refine (boolDeg_eval_le P).trans ((MvPolynomial.totalDegree_mul _ _).trans ?_)
    simp [MvPolynomial.totalDegree_X]
  · change boolDeg (fun x ↦ quadApnTwo x 1) ≤ 2
    have h0 : (fun x ↦ quadApnTwo x 1) = (0 : (Fin 2 → ZMod 2) → ZMod 2) := by
      ext x
      simp [quadApnTwo]
    rw [h0, boolDeg_zero]
    exact Nat.zero_le 2

private lemma isAlmostPerfectNonlinear_quadApnTwo : IsAlmostPerfectNonlinear quadApnTwo := by
  rw [isAlmostPerfectNonlinear_iff_ddtEntry_le_two (by decide : 1 ≤ 2)]
  decide

/-- Concrete even-dimension witness ($n = 2$): $F(x_0, x_1) = (x_0 x_1, 0)$ is quadratic APN
with constant nonzero ortho-derivative $\pi_F(a) = (0, 1)$ on $a \neq 0$, which is not
bijective. -/
theorem exists_even_quadApn_not_bijective_orthoDerivative :
    ∃ F : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2),
      vecBoolDeg F ≤ 2 ∧ IsAlmostPerfectNonlinear F ∧
        orthoDerivative F = (fun a ↦ if a = 0 then 0 else Pi.single 1 1) ∧
        ¬ Function.Bijective (orthoDerivative F) := by
  let π : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun a ↦ if a = 0 then 0 else Pi.single 1 1
  have hcanon : IsCanonicalOrthoDerivative quadApnTwo π := by
    rw [isCanonicalOrthoDerivative_iff, isOrthoDerivative_iff_dotProduct_polarizedDeriv]
    refine ⟨fun x a ↦ ?_, by simp [π], fun a ha ↦ ?_⟩
    · dsimp only [π]
      split_ifs
      · simp [dotProduct]
      · simp [dotProduct, polarizedDeriv_apply, quadApnTwo, Fin.sum_univ_two]
    · dsimp only [π]
      split_ifs with h0
      · exact absurd h0 ha
      · intro h1
        have := congrFun h1 1
        simp at this
  have heq : orthoDerivative quadApnTwo = π :=
    orthoDerivative_eq_of_isCanonicalOrthoDerivative (by decide : 1 ≤ 2)
      vecBoolDeg_quadApnTwo_le_two isAlmostPerfectNonlinear_quadApnTwo hcanon
  exact ⟨quadApnTwo, vecBoolDeg_quadApnTwo_le_two, isAlmostPerfectNonlinear_quadApnTwo, heq,
    not_bijective_orthoDerivative_of_even (by decide : 1 ≤ 2) (by decide : Even 2)
      vecBoolDeg_quadApnTwo_le_two isAlmostPerfectNonlinear_quadApnTwo⟩

private def quadApnThree (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  fun i ↦ if i = 0 then x 1 * x 2 else if i = 1 then x 0 * x 1 + x 0 * x 2 else x 0 * x 1

private lemma vecBoolDeg_quadApnThree_le_two : vecBoolDeg quadApnThree ≤ 2 := by
  rw [vecBoolDeg_le_iff]
  intro i
  have hdeg : ∀ (P : MvPolynomial (Fin 3) (ZMod 2)),
      (∀ x, MvPolynomial.eval x P = quadApnThree x i) → P.totalDegree ≤ 2 →
      boolDeg (fun x ↦ quadApnThree x i) ≤ 2 := fun P hP hle ↦ by
    rw [← funext hP]; exact (boolDeg_eval_le P).trans hle
  fin_cases i
  · exact hdeg (MvPolynomial.X 1 * MvPolynomial.X 2) (fun x ↦ by simp [quadApnThree])
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
  · exact hdeg (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2)
      (fun x ↦ by simp [quadApnThree]) ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))))
  · exact hdeg (MvPolynomial.X 0 * MvPolynomial.X 1) (fun x ↦ by simp [quadApnThree])
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X]))

private lemma isAlmostPerfectNonlinear_quadApnThree : IsAlmostPerfectNonlinear quadApnThree := by
  rw [isAlmostPerfectNonlinear_iff_polarizedDeriv_eq_zero_of_vecBoolDeg_le_two
    (by decide : 1 ≤ 3) vecBoolDeg_quadApnThree_le_two]
  intro a ha x hx
  have htwo : (2 : ZMod 2) = 0 := rfl
  have h0 : x 1 * a 2 + a 1 * x 2 = 0 := by
    have c0 := congrFun hx 0
    simp only [polarizedDeriv_apply, quadApnThree, Pi.add_apply, Pi.zero_apply, ite_true] at c0
    rw [← c0]; ring_nf; simp [htwo]
  have h1 : (x 0 * a 1 + a 0 * x 1) + (x 0 * a 2 + a 0 * x 2) = 0 := by
    have c1 := congrFun hx 1
    simp only [polarizedDeriv_apply, quadApnThree, Pi.add_apply, Pi.zero_apply,
      show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true] at c1
    rw [← c1]; ring_nf; simp [htwo]
  have h2 : x 0 * a 1 + a 0 * x 1 = 0 := by
    have c2 := congrFun hx 2
    simp only [polarizedDeriv_apply, quadApnThree, Pi.add_apply, Pi.zero_apply,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false] at c2
    rw [← c2]; ring_nf; simp [htwo]
  have h12 : x 0 * a 2 + a 0 * x 2 = 0 := by
    have hsub : (x 0 * a 1 + a 0 * x 1) + (x 0 * a 2 + a 0 * x 2) -
        (x 0 * a 1 + a 0 * x 1) = 0 := by rw [h1, h2, sub_zero]
    simpa [add_sub_cancel_left] using hsub
  rcases zmod2_cases (a 0) with ha0 | ha0
  · have hx0 : x 0 = 0 := by
      by_contra hx0ne
      have hx01 : x 0 = 1 := (zmod2_cases (x 0)).resolve_left hx0ne
      rw [hx01, ha0, one_mul, zero_mul, add_zero] at h2 h12
      exact ha (funext fun i ↦ by fin_cases i <;> assumption)
    rcases zmod2_cases (a 1) with ha1 | ha1
    · have ha2 : a 2 = 1 := by
        by_contra ha2ne
        have ha20 : a 2 = 0 := (zmod2_cases (a 2)).resolve_right ha2ne
        exact ha (funext fun i ↦ by fin_cases i <;> assumption)
      rw [ha2, ha1, mul_one, zero_mul, add_zero] at h0
      rcases zmod2_cases (x 2) with hx2 | hx2
      · left; exact funext fun i ↦ by fin_cases i <;> assumption
      · right; exact funext fun i ↦ by fin_cases i <;> simp [*]
    · rw [ha1, one_mul] at h0
      rcases zmod2_cases (x 1) with hx1 | hx1
      · have hx2 : x 2 = 0 := by simpa [hx1] using h0
        left; exact funext fun i ↦ by fin_cases i <;> assumption
      · have hx2 : x 2 = a 2 := by
          have : a 2 + x 2 = 0 := by simpa [hx1] using h0
          simpa [add_assoc, add_self_zmod2] using (congrArg (· + x 2) this).symm
        right; exact funext fun i ↦ by fin_cases i <;> simp [*]
  · have hx1 : x 1 = x 0 * a 1 := by
      have : x 0 * a 1 + x 1 = 0 := by simpa [ha0] using h2
      simpa [add_assoc, add_self_zmod2] using (congrArg (· + x 1) this).symm
    have hx2 : x 2 = x 0 * a 2 := by
      have : x 0 * a 2 + x 2 = 0 := by simpa [ha0] using h12
      simpa [add_assoc, add_self_zmod2] using (congrArg (· + x 2) this).symm
    rcases zmod2_cases (x 0) with hx0 | hx0
    · left; exact funext fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2]
    · right; exact funext fun i ↦ by fin_cases i <;> simp [ha0, hx0, hx1, hx2]

/-- Concrete odd-dimension witness ($n = 3$): $F(x_0, x_1, x_2) = (x_1 x_2, x_0 x_1 + x_0 x_2,
x_0 x_1)$ is quadratic APN with bijective canonical ortho-derivative. -/
theorem exists_odd_quadApn_bijective_orthoDerivative :
    ∃ F : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2),
      vecBoolDeg F ≤ 2 ∧ IsAlmostPerfectNonlinear F ∧
        Function.Bijective (orthoDerivative F) :=
  ⟨quadApnThree, vecBoolDeg_quadApnThree_le_two, isAlmostPerfectNonlinear_quadApnThree,
    bijective_orthoDerivative_of_odd (by decide : 1 ≤ 3) (by decide : Odd 3)
      vecBoolDeg_quadApnThree_le_two isAlmostPerfectNonlinear_quadApnThree⟩

end NonVacuityWitnesses

end Papers.arxiv_2103_00078
