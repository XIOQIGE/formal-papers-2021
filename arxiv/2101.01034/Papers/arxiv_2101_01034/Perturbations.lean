module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sidon sets for linear
   forms", arXiv:2101.01034 (v3), https://arxiv.org/abs/2101.01034 (DOI:
   https://doi.org/10.1016/j.jnt.2021.08.005). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.NumberTheory.Ostrowski
public import Papers.arxiv_2101_01034.Contractions

/-!
# Perturbations of Linear Forms and Asymptotic $\varphi$-Sidon Sequences

This module formalizes Section 4 (`\label{LinearPerturb:section:Perturbations}`,
`main.tex`, lines 626–858) of Melvyn B. Nathanson,
*Sidon sets for linear forms* (`arXiv:2101.01034`), working over the canonical shared carriers in
`PaperLib.Combinatorics.LinearFormSidon.Basic` and
`PaperLib.Combinatorics.LinearFormSidon.Extension` (`Finset.linearFormEval`,
`Finset.HasPropertyN`, `Finset.contractCoeff`, `Set.linearFormImage`,
`Set.linearFormContractImage`, `Set.linearFormTranslate`, `Set.IsLinearFormSidon`). All
paper-specific theorems and definitions live strictly in `namespace Papers.«arxiv-2101.01034»`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.01034».hasPropertyN_toAbs_iff`,
  `Papers.«arxiv-2101.01034».isLinearFormSidon_toAbs_iff`,
  `Papers.«arxiv-2101.01034».isLinearFormSidon_toAbs_image_iff`:
  `WithAbs` transfer lemmas for `Finset.HasPropertyN` and `Set.IsLinearFormSidon` (paired with a
  private local `NontriviallyNormedField (WithAbs v)` constructor from `v.IsNontrivial` avoiding
  typeclass diamonds and root namespace leaks).
* `Papers.«arxiv-2101.01034».norm_pi_eq_sup'_apply`,
  `Papers.«arxiv-2101.01034».norm_piLp_one_eq_sum`:
  benchmark $\ell^\infty$ and $\ell^1$ norm formulas on finite products.
* `Papers.«arxiv-2101.01034».infinite_nontriviallyNormedField`,
  `Papers.«arxiv-2101.01034».infinite_small_norm_field`,
  `Papers.«arxiv-2101.01034».sInf_norm_ne_zero_eq_zero`,
  `Papers.«arxiv-2101.01034».sInf_norm_pow_eq_zero`,
  `Papers.«arxiv-2101.01034».infinite_small_norm_vector`,
  `Papers.«arxiv-2101.01034».infinite_nontrivial_normedSpace`,
  `Papers.«arxiv-2101.01034».sInf_vec_norm_ne_zero_eq_zero`,
  `Papers.«arxiv-2101.01034».sInf_vec_norm_pow_smul_eq_zero`:
  infinitude of nonzero small elements and zero infima `(infiniteF)` and `(infiniteV)`.
* `Papers.«arxiv-2101.01034».infinite_perturbation_pairwise_disjoint_linearFormTranslate`,
  `Papers.«arxiv-2101.01034».infinite_perturbation_pairwise_disjoint_linearFormTranslate_withAbs`:
  given property $N$, a finite set `A'`, a target `b`, and `ε > 0`, infinitely many nonzero
  vectors `a` satisfy `‖a - b‖ < ε` and yield pairwise disjoint slice translates
  `Set.linearFormTranslate c J A' a`.
* `Papers.«arxiv-2101.01034».IsEpsilonPerturbation`,
  `Papers.«arxiv-2101.01034».isEpsilonPerturbation_def`,
  `Papers.«arxiv-2101.01034».isEpsilonPerturbation_iff`,
  `Papers.«arxiv-2101.01034».exists_linearFormSidon_perturbation`,
  `Papers.«arxiv-2101.01034».exists_linearFormSidon_tendsto_sub`,
  `Papers.«arxiv-2101.01034».exists_linearFormSidon_perturbation_withAbs`,
  `Papers.«arxiv-2101.01034».exists_linearFormSidon_tendsto_sub_withAbs`:
  `ε`-perturbation predicate and asymptotic `φ`-Sidon perturbation theorems (both for
  `NontriviallyNormedField` and via `WithAbs v`, without requiring `[Nontrivial V]`).
* `Papers.«arxiv-2101.01034».exists_linearFormSidon_tendsto_piLp_one_rat`:
  non-1D intended-domain witness in `PiLp 1 (fun _ : Fin 2 ↦ WithAbs Rat.AbsoluteValue.real)`.

## Source correspondence

Section 4 (`\label{LinearPerturb:section:Perturbations}`,
`main.tex`, lines 626–858):
* Benchmark $\ell^\infty$ and $\ell^1$ norms (lines 652–661): `norm_pi_eq_sup'_apply`,
  `norm_piLp_one_eq_sum`.
* Infimum equations `(infiniteF)` and `(infiniteV)` (lines 663–686):
  `infinite_nontriviallyNormedField`, `infinite_small_norm_field`, `sInf_norm_ne_zero_eq_zero`,
  `sInf_norm_pow_eq_zero`, `infinite_small_norm_vector`, `infinite_nontrivial_normedSpace`,
  `sInf_vec_norm_ne_zero_eq_zero`, `sInf_vec_norm_pow_smul_eq_zero`.
* `\label{LinearPerturb:lemma:disjointPhi}` (lines 691–710):
  `infinite_perturbation_pairwise_disjoint_linearFormTranslate`,
  `infinite_perturbation_pairwise_disjoint_linearFormTranslate_withAbs`.
* $\varepsilon$-perturbation (lines 793–799): `IsEpsilonPerturbation`, `isEpsilonPerturbation_def`,
  `isEpsilonPerturbation_iff`.
* `\label{LinearPerturb:theorem:asymptotic}` (lines 803–816):
  `exists_linearFormSidon_perturbation`, `exists_linearFormSidon_perturbation_withAbs`.
* `\label{LinearPerturb:theorem:limit}` (lines 842–851):
  `exists_linearFormSidon_tendsto_sub`, `exists_linearFormSidon_tendsto_sub_withAbs`.

## Formalization notes

* `main.tex:714` repeats $\varphi_J(\emptyset) = \{0\}$ for all $J$
  in the `A' = ∅` branch of `\label{LinearPerturb:lemma:disjointPhi}`, whereas natural set
  comprehension gives `Set.linearFormContractImage c ∅ ∅ = {0}` and
  `Set.linearFormContractImage c J ∅ = ∅` for `J.Nonempty`. Our unified avoidance proof handles
  both `A' = ∅` and `A'.Nonempty` directly.
* `main.tex:789–799` indexes sequences by positive integers
  $k \in \{1, 2, 3, \dots\}$; we use `0`-indexed `ℕ`-sequences `a b : ℕ → V`.
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib

/-! ### 1. `WithAbs` Bridge Without Typeclass Diamonds -/

section WithAbsBridge

@[instance_reducible]
private noncomputable def nontriviallyNormedFieldOfIsNontrivial {F : Type*}
    [Field F] {v : AbsoluteValue F ℝ} (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) where
  toNormedField := WithAbs.normedField v
  non_trivial := by
    obtain ⟨x, hx0, hx1⟩ := hv
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · refine ⟨WithAbs.toAbs v x⁻¹, ?_⟩
      rw [WithAbs.norm_toAbs_eq, map_inv₀]
      exact one_lt_inv₀ (v.pos hx0) |>.mpr hlt
    · refine ⟨WithAbs.toAbs v x, ?_⟩
      rw [WithAbs.norm_toAbs_eq]
      exact hgt

/-- Lifting coefficients along `WithAbs.toAbs v` preserves and reflects property $N$. -/
theorem hasPropertyN_toAbs_iff {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {h : ℕ}
    {c : Fin h → F} :
    Finset.HasPropertyN (WithAbs.toAbs v ∘ c) ↔ Finset.HasPropertyN c := by
  have hsum : ∀ I : Finset (Fin h),
      ∑ i ∈ I, (WithAbs.toAbs v ∘ c) i = WithAbs.toAbs v (∑ i ∈ I, c i) := by
    intro I
    simp only [Function.comp_apply]
    exact (map_sum (WithAbs.equiv v).symm c I).symm
  simp only [Finset.hasPropertyN_iff, hsum, ne_eq, (WithAbs.toAbs_injective v).eq_iff]

/-- Over `[Field F] [AddCommMonoid V] [Module F V]`, `Set.IsLinearFormSidon` is invariant under
lifting coefficients along `WithAbs.toAbs v` (using `WithAbs.moduleLeft v`). -/
theorem isLinearFormSidon_toAbs_iff {F V : Type*} [Field F] [AddCommMonoid V] [Module F V]
    (v : AbsoluteValue F ℝ) {h : ℕ} {c : Fin h → F} {A : Set V} :
    Set.IsLinearFormSidon (WithAbs.toAbs v ∘ c) A ↔ Set.IsLinearFormSidon c A := by
  let f : V →ₛₗ[(WithAbs.equiv v).symm.toRingHom] V :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change WithAbs.toAbs v r • x = r • x
        rw [WithAbs.smul_left_def, WithAbs.ofAbs_toAbs] }
  have himg : ⇑f '' A = A := Set.image_id A
  have hcomp : ((WithAbs.equiv v).symm.toRingHom ∘ c) = WithAbs.toAbs v ∘ c := rfl
  conv_lhs => rw [← hcomp, ← himg]
  exact isLinearFormSidon_semilinearMap_iff f Function.injective_id (c := c) (A := A)

/-- Transfer of `Set.IsLinearFormSidon` from `F` to `WithAbs v` along `WithAbs.toAbs v`. -/
theorem isLinearFormSidon_toAbs_image_iff {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {h : ℕ} {c : Fin h → F} {A : Set F} :
    Set.IsLinearFormSidon (WithAbs.toAbs v ∘ c) (WithAbs.toAbs v '' A) ↔
      Set.IsLinearFormSidon c A := by
  let f : F →ₛₗ[(WithAbs.equiv v).symm.toRingHom] WithAbs v :=
    { toFun := WithAbs.toAbs v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact isLinearFormSidon_semilinearMap_iff f (WithAbs.toAbs_injective v) (c := c) (A := A)

end WithAbsBridge

/-! ### 2. Benchmark Norms and Infimum Equations `(infiniteF)` & `(infiniteV)` -/

section BenchmarkNorms

/-- On the finite product `Fin (n + 1) → E`, the canonical `ℓ^∞` norm equals the `Finset.sup'` of
coordinate norms. -/
theorem norm_pi_eq_sup'_apply {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (x : Fin (n + 1) → E) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖x j‖ := by
  rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty NNReal.toReal
    (fun a b ↦ NNReal.coe_mono.map_max)

/-- On `PiLp 1 (fun _ : Fin n ↦ E)`, the `ℓ^1` norm equals the sum of the coordinate norms. -/
theorem norm_piLp_one_eq_sum {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (x : PiLp 1 (fun _ : Fin n ↦ E)) :
    ‖x‖ = ∑ j : Fin n, ‖x j‖ :=
  PiLp.norm_eq_of_L1 x

end BenchmarkNorms

section InfimumEquations

/-- Every nontrivially normed field `F` is infinite (`(Set.univ : Set F).Infinite`). -/
theorem infinite_nontriviallyNormedField {F : Type*} [NontriviallyNormedField F] :
    (Set.univ : Set F).Infinite :=
  Set.infinite_univ

/-- Every nontrivially normed field `F` contains infinitely many nonzero elements of norm `< ε`
for every `ε > 0`. -/
theorem infinite_small_norm_field {F : Type*} [NontriviallyNormedField F] {ε : ℝ} (hε : 0 < ε) :
    {c : F | 0 < ‖c‖ ∧ ‖c‖ < ε}.Infinite := by
  obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ := NormedField.exists_norm_lt F (lt_min one_pos hε)
  have hc₀_lt_one : ‖c₀‖ < 1 := lt_of_lt_of_le hc₀_lt (min_le_left _ _)
  have hc₀_lt_eps : ‖c₀‖ < ε := lt_of_lt_of_le hc₀_lt (min_le_right _ _)
  have hdec : StrictAnti fun n : ℕ ↦ ‖c₀ ^ (n + 1)‖ := by
    intro m n hmn
    simp only [norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ hc₀_pos hc₀_lt_one (Nat.succ_lt_succ hmn)
  have hinj : Function.Injective fun n : ℕ ↦ c₀ ^ (n + 1) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hdec hlt).ne' (congrArg norm hmn)
    · exact (hdec hgt).ne (congrArg norm hmn)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨by rw [norm_pow]; exact pow_pos hc₀_pos _, ?_⟩
  rw [norm_pow]
  exact lt_of_le_of_lt (pow_le_of_le_one hc₀_pos.le hc₀_lt_one.le (Nat.succ_ne_zero n))
    hc₀_lt_eps

/-- `(infiniteF)`: in any nontrivially normed field `F`, the infimum of norms of nonzero elements
equals `0`. -/
theorem sInf_norm_ne_zero_eq_zero {F : Type*} [NontriviallyNormedField F] :
    sInf {r : ℝ | ∃ c : F, c ≠ 0 ∧ ‖c‖ = r} = 0 := by
  let S : Set ℝ := {r : ℝ | ∃ c : F, c ≠ 0 ∧ ‖c‖ = r}
  have hS_ne : S.Nonempty := ⟨‖(1 : F)‖, 1, one_ne_zero, rfl⟩
  have hS_nonneg : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro _ ⟨c, _, rfl⟩
    exact norm_nonneg c
  refine le_antisymm ?_ (le_csInf hS_ne hS_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt F hε
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  exact le_trans (csInf_le ⟨0, hS_nonneg⟩ ⟨c, hc_ne, rfl⟩) hc_lt.le

/-- `(infiniteF)` (power sequence): for `0 < ‖c₀‖ < 1`, the infimum of `‖c₀ ^ n‖` over `n > 0`
equals `0`. -/
theorem sInf_norm_pow_eq_zero {F : Type*} [NormedField F] {c₀ : F}
    (hc₀_pos : 0 < ‖c₀‖) (hc₀_lt : ‖c₀‖ < 1) :
    sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ ‖c₀ ^ n‖ = r} = 0 := by
  let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 0 < n ∧ ‖c₀ ^ n‖ = r}
  have hS_ne : S.Nonempty := ⟨‖c₀ ^ 1‖, 1, Nat.one_pos, rfl⟩
  have hS_nonneg : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro _ ⟨n, _, rfl⟩
    exact norm_nonneg _
  refine le_antisymm ?_ (le_csInf hS_ne hS_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hc₀_lt
  have hpow_le : ‖c₀ ^ (k + 1)‖ ≤ ‖c₀‖ ^ k := by
    rw [norm_pow, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hc₀_pos.le k) hc₀_lt.le
  exact le_trans (csInf_le ⟨0, hS_nonneg⟩ ⟨k + 1, Nat.succ_pos k, rfl⟩) (hpow_le.trans hk.le)

/-- Given a nontrivial normed space `V` over a nontrivially normed field `F` and `ε > 0`, there
are infinitely many nonzero vectors `x : V` with `‖x‖ < ε`. -/
theorem infinite_small_norm_vector (F : Type*) [NontriviallyNormedField F] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V] {ε : ℝ} (hε : 0 < ε) :
    {x : V | x ≠ 0 ∧ ‖x‖ < ε}.Infinite := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hinf := infinite_small_norm_field (F := F) (div_pos hε hv₀_pos)
  refine (hinf.image ((smul_left_injective F hv₀).injOn)).mono ?_
  rintro _ ⟨c, ⟨hc_pos, hc_lt⟩, rfl⟩
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  refine ⟨smul_ne_zero hc_ne hv₀, ?_⟩
  rw [norm_smul, ← lt_div_iff₀ hv₀_pos]
  exact hc_lt

/-- Every nontrivial normed space `V` over a nontrivially normed field `F` is infinite. -/
theorem infinite_nontrivial_normedSpace (F : Type*) [NontriviallyNormedField F] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V] :
    (Set.univ : Set V).Infinite :=
  (infinite_small_norm_vector F (V := V) one_pos).mono fun _ _ ↦ Set.mem_univ _

/-- `(infiniteV)`: in any nontrivial normed space `V` over a nontrivially normed field `F`, the
infimum of norms of nonzero vectors equals `0`. -/
theorem sInf_vec_norm_ne_zero_eq_zero (F : Type*) [NontriviallyNormedField F] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V] :
    sInf {r : ℝ | ∃ x : V, x ≠ 0 ∧ ‖x‖ = r} = 0 := by
  let S : Set ℝ := {r : ℝ | ∃ x : V, x ≠ 0 ∧ ‖x‖ = r}
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hS_ne : S.Nonempty := ⟨‖v₀‖, v₀, hv₀, rfl⟩
  have hS_nonneg : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg x
  refine le_antisymm ?_ (le_csInf hS_ne hS_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨x, hx_ne, hx_lt⟩ := (infinite_small_norm_vector F (V := V) hε).nonempty
  exact le_trans (csInf_le ⟨0, hS_nonneg⟩ ⟨x, hx_ne, rfl⟩) hx_lt.le

/-- `(infiniteV)` (power sequence): for `0 < ‖c₀‖ < 1` and `v₀ ≠ 0`, the infimum of
`‖c₀ ^ n • v₀‖` over `n > 0` equals `0`. -/
theorem sInf_vec_norm_pow_smul_eq_zero {F V : Type*} [NormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] {c₀ : F} (hc₀_pos : 0 < ‖c₀‖)
    (hc₀_lt : ‖c₀‖ < 1) {v₀ : V} (hv₀ : v₀ ≠ 0) :
    sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ ‖c₀ ^ n • v₀‖ = r} = 0 := by
  let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 0 < n ∧ ‖c₀ ^ n • v₀‖ = r}
  have hS_ne : S.Nonempty := ⟨‖c₀ ^ 1 • v₀‖, 1, Nat.one_pos, rfl⟩
  have hS_nonneg : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro _ ⟨n, _, rfl⟩
    exact norm_nonneg _
  refine le_antisymm ?_ (le_csInf hS_ne hS_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hv₀_pos) hc₀_lt
  have hpow_le : ‖c₀ ^ (k + 1) • v₀‖ ≤ ‖c₀‖ ^ k * ‖v₀‖ := by
    rw [norm_smul, norm_pow, pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hc₀_pos.le k) hc₀_lt.le) hv₀_pos.le
  have hlt : ‖c₀ ^ (k + 1) • v₀‖ < ε :=
    hpow_le.trans_lt ((lt_div_iff₀ hv₀_pos).mp hk)
  exact le_trans (csInf_le ⟨0, hS_nonneg⟩ ⟨k + 1, Nat.succ_pos k, rfl⟩) hlt.le

end InfimumEquations

/-! ### 3. Perturbation Avoidance Lemma (`\label{LinearPerturb:lemma:disjointPhi}`) -/

section DisjointPhi

private lemma linearFormContractImage_finite {ι R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) (J : Finset ι) {A : Set V} (hA : A.Finite) :
    (Set.linearFormContractImage c J A).Finite := by
  let S : Finset V := hA.toFinset
  let f : (J → S) → V := fun x ↦ Finset.linearFormEval (Finset.contractCoeff c J) fun j ↦ x j
  refine (Set.finite_range f).subset ?_
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Set.mem_linearFormContractImage_iff.mp hv
  exact ⟨fun j ↦ ⟨x j, hA.mem_toFinset.mpr (hx j)⟩, rfl⟩

/-- **Perturbation avoidance lemma**: given a linear form `c` with property $N$ over a
nontrivially normed field `F`, a finite subset `A'` of a nontrivial normed space `V`, a target
vector `b : V`, and `ε > 0`, there are infinitely many nonzero vectors `a : V` with `‖a - b‖ < ε`
such that the slice translates `Set.linearFormTranslate c J A' a` are pairwise disjoint across
`J : Finset (Fin h)`. -/
theorem infinite_perturbation_pairwise_disjoint_linearFormTranslate {F V : Type*}
    [NontriviallyNormedField F] [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V]
    {h : ℕ} {c : Fin h → F} (hc : Finset.HasPropertyN c) {A' : Set V} (hA' : A'.Finite)
    (b : V) {ε : ℝ} (hε : 0 < ε) :
    {a : V | a ≠ 0 ∧ ‖a - b‖ < ε ∧
      Pairwise
        (Function.onFun Disjoint fun J : Finset (Fin h) ↦
          Set.linearFormTranslate c J A' a)}.Infinite := by
  classical
  let badX : Set V :=
    ⋃ (J₁ : Finset (Fin h)) (J₂ : Finset (Fin h)) (_ : J₁ ≠ J₂),
      (fun p : V × V ↦
        (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j)⁻¹ • (p.1 - p.2) - b) ''
        (Set.linearFormContractImage c J₁ A' ×ˢ Set.linearFormContractImage c J₂ A')
  have hbadX : badX.Finite :=
    Set.finite_iUnion fun J₁ ↦ Set.finite_iUnion fun J₂ ↦ Set.finite_iUnion fun _ ↦
      ((linearFormContractImage_finite c J₁ hA').prod
        (linearFormContractImage_finite c J₂ hA')).image _
  have hS_fin : (badX \ ({0} : Set V)).Finite := hbadX.sdiff
  let S : Finset V := hS_fin.toFinset
  let δ : ℝ := if hS : S.Nonempty then (S.image norm).min' (hS.image norm) else 1
  have hδ_pos : 0 < δ := by
    by_cases hS : S.Nonempty
    · simp only [δ, hS, ↓reduceDIte]
      obtain ⟨x, hxS, hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image norm) (hS.image norm))
      have hx_ne : x ≠ 0 := by
        have hx_diff := hS_fin.mem_toFinset.mp hxS
        exact fun hx0 ↦ hx_diff.2 (hx0 ▸ Set.mem_singleton (0 : V))
      rw [← hx_eq]
      exact norm_pos_iff.mpr hx_ne
    · simp [δ, hS]
  have hδ_le : ∀ x ∈ badX, x ≠ 0 → δ ≤ ‖x‖ := by
    intro x hx_bad hx_ne
    have hxS : x ∈ S := hS_fin.mem_toFinset.mpr ⟨hx_bad, hx_ne⟩
    have hS : S.Nonempty := ⟨x, hxS⟩
    simp only [δ, hS, ↓reduceDIte]
    exact Finset.min'_le (S.image norm) ‖x‖ (Finset.mem_image_of_mem norm hxS)
  let ε' : ℝ := min δ ε
  have hε' : 0 < ε' := lt_min hδ_pos hε
  have hT : ({x : V | x ≠ 0 ∧ ‖x‖ < ε'} \ {-b}).Infinite :=
    (infinite_small_norm_vector F hε').sdiff (Set.finite_singleton (-b))
  refine (hT.image (add_right_injective b).injOn).mono ?_
  rintro a ⟨x₀, ⟨⟨hx₀_ne, hx₀_lt⟩, hx₀_nb⟩, rfl⟩
  have ha_ne : b + x₀ ≠ 0 := fun h0 ↦ hx₀_nb (eq_neg_of_add_eq_zero_right h0)
  have ha_dist : ‖b + x₀ - b‖ < ε := by
    rw [add_sub_cancel_left]
    exact lt_of_lt_of_le hx₀_lt (min_le_right _ _)
  have hx₀_not_bad : x₀ ∉ badX := fun hmem ↦
    not_le_of_gt (lt_of_lt_of_le hx₀_lt (min_le_left _ _)) (hδ_le x₀ hmem hx₀_ne)
  refine ⟨ha_ne, ha_dist, fun J₁ J₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
  dsimp only at hw₁ hw₂
  rw [Set.linearFormTranslate_def, Set.mem_image] at hw₁ hw₂
  obtain ⟨v₁, hv₁, rfl⟩ := hw₁
  obtain ⟨v₂, hv₂, hEq⟩ := hw₂
  have hd : ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0 := hc.sum_compl_sub_ne_zero hne
  have hdiff : v₁ - v₂ = (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) • (b + x₀) := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ v₂, hEq])
  have hx₀_eq : (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j)⁻¹ • (v₁ - v₂) - b = x₀ := by
    rw [hdiff, smul_smul, inv_mul_cancel₀ hd, one_smul, add_sub_cancel_left]
  exact hx₀_not_bad (Set.mem_iUnion.mpr ⟨J₁, Set.mem_iUnion.mpr ⟨J₂, Set.mem_iUnion.mpr
    ⟨hne, ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, hx₀_eq⟩⟩⟩⟩)

/-- `WithAbs` corollary of `infinite_perturbation_pairwise_disjoint_linearFormTranslate` for a
nontrivial real absolute value `v` on `F`. -/
theorem infinite_perturbation_pairwise_disjoint_linearFormTranslate_withAbs {F V : Type*}
    [Field F] {v : AbsoluteValue F ℝ} (hv : v.IsNontrivial) [NormedAddCommGroup V]
    [NormedSpace (WithAbs v) V] [Nontrivial V] {h : ℕ} {c : Fin h → WithAbs v}
    (hc : Finset.HasPropertyN c) {A' : Set V} (hA' : A'.Finite) (b : V) {ε : ℝ} (hε : 0 < ε) :
    {a : V | a ≠ 0 ∧ ‖a - b‖ < ε ∧
      Pairwise
        (Function.onFun Disjoint fun J : Finset (Fin h) ↦
          Set.linearFormTranslate c J A' a)}.Infinite := by
  have hres := @infinite_perturbation_pairwise_disjoint_linearFormTranslate (WithAbs v) V
    (nontriviallyNormedFieldOfIsNontrivial hv) _ ‹_› ‹_› h c hc A' hA' b ε hε
  exact hres

end DisjointPhi

/-! ### 4. $\varepsilon$-Perturbations and Asymptotic $\varphi$-Sidon Theorems -/

section PerturbationTheorems

/-- A sequence `a : ℕ → V` is an `ε`-perturbation of `b : ℕ → V` if `‖a k - b k‖ < ε k` for all
`k : ℕ`. -/
@[expose] def IsEpsilonPerturbation {V : Type*} [NormedAddCommGroup V]
    (ε : ℕ → ℝ) (a b : ℕ → V) : Prop :=
  ∀ k : ℕ, ‖a k - b k‖ < ε k

/-- Definitional equality unfolding `Papers.«arxiv-2101.01034».IsEpsilonPerturbation`. -/
theorem isEpsilonPerturbation_def {V : Type*} [NormedAddCommGroup V]
    (ε : ℕ → ℝ) (a b : ℕ → V) :
    IsEpsilonPerturbation ε a b = (∀ k : ℕ, ‖a k - b k‖ < ε k) :=
  rfl

/-- Logical characterization of `Papers.«arxiv-2101.01034».IsEpsilonPerturbation`. -/
@[simp, grind =]
theorem isEpsilonPerturbation_iff {V : Type*} [NormedAddCommGroup V]
    {ε : ℕ → ℝ} {a b : ℕ → V} :
    IsEpsilonPerturbation ε a b ↔ ∀ k : ℕ, ‖a k - b k‖ < ε k :=
  Iff.rfl

private noncomputable def perturbChain {F V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V] {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    (n : ℕ) →
      {g : ℕ → V //
        (∀ k ≤ n, ‖g k - b k‖ < ε k) ∧ Set.IsLinearFormSidon c (g '' Set.Iio (n + 1))}
  | 0 =>
    ⟨fun _ ↦ b 0, fun k hk ↦ by
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa using hε 0, by
      have hsing : ((fun _ : ℕ ↦ b 0) '' Set.Iio 1) = {b 0} := by
        ext x
        simp
      rw [hsing]
      exact Set.isLinearFormSidon_singleton c (b 0)⟩
  | n + 1 => by
    let prev := perturbChain hc b hε n
    let A' : Set V := prev.1 '' Set.Iio (n + 1)
    have hA' : A'.Finite := (Set.finite_Iio (n + 1)).image prev.1
    have hex := (infinite_perturbation_pairwise_disjoint_linearFormTranslate hc hA'
      (b (n + 1)) (hε (n + 1))).nonempty
    let aNext : V := hex.choose
    have ha_dist : ‖aNext - b (n + 1)‖ < ε (n + 1) := hex.choose_spec.2.1
    have ha_disj := hex.choose_spec.2.2
    let gNext : ℕ → V := fun k ↦ if k = n + 1 then aNext else prev.1 k
    refine ⟨gNext, fun k hk ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · have hne : k ≠ n + 1 := Nat.ne_of_lt hlt
        simpa [gNext, hne] using prev.2.1 k (Nat.lt_succ_iff.mp hlt)
      · simpa [gNext] using ha_dist
    · have himg : gNext '' Set.Iio (n + 2) = insert aNext A' := by
        ext x
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, A']
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inr ⟨k, hlt, by simp [gNext, Nat.ne_of_lt hlt]⟩
          · exact Or.inl (by simp [gNext])
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact ⟨n + 1, Nat.lt_succ_self _, by simp [gNext]⟩
          · exact ⟨k, Nat.lt_succ_of_lt hk, by simp [gNext, Nat.ne_of_lt hk]⟩
      rw [himg]
      exact Set.isLinearFormSidon_insert_of_pairwise_disjoint prev.2.2 ha_disj

private lemma perturbChain_eq_of_le {F V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] [Nontrivial V] {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {k n : ℕ}
    (hkn : k ≤ n) :
    (perturbChain hc b hε n).1 k = (perturbChain hc b hε k).1 k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hne : k ≠ n + 1 := Nat.ne_of_lt hlt
      change (if k = n + 1 then _ else (perturbChain hc b hε n).1 k) = _
      simp [hne, ih hle]
    · rfl

/-- **Asymptotic `ε`-perturbation theorem**:
given a linear form `c : Fin h → F` with property $N$ over a nontrivially normed field `F`, any
normed space `V` over `F`, any sequence `b : ℕ → V`, and positive tolerances `ε : ℕ → ℝ`, there
exists a sequence `a : ℕ → V` whose range is `φ`-Sidon and which is an `ε`-perturbation of `b`. -/
theorem exists_linearFormSidon_perturbation {F V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    ∃ a : ℕ → V, Set.IsLinearFormSidon c (Set.range a) ∧ IsEpsilonPerturbation ε a b := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · have hrange : Set.range (fun _ : ℕ ↦ (0 : V)) = {0} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, rfl⟩, fun x _ ↦ Subsingleton.elim x 0⟩
      rw [hrange]
      exact Set.isLinearFormSidon_singleton c 0
    · intro k
      rw [Subsingleton.elim (0 : V) (b k), sub_self, norm_zero]
      exact hε k
  · let a : ℕ → V := fun k ↦ (perturbChain hc b hε k).1 k
    refine ⟨a, Set.isLinearFormSidon_iff.mpr fun u v hu hv huv ↦ ?_, fun k ↦ ?_⟩
    · choose nu hnu using hu
      choose nv hnv using hv
      let N : ℕ := (Finset.univ.sup nu) ⊔ (Finset.univ.sup nv)
      let AN : Set V := (perturbChain hc b hε N).1 '' Set.Iio (N + 1)
      have huN : ∀ i, u i ∈ AN := fun i ↦ by
        have hle : nu i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left
        refine ⟨nu i, Nat.lt_succ_of_le hle, ?_⟩
        rw [perturbChain_eq_of_le hc b hε hle]
        exact hnu i
      have hvN : ∀ i, v i ∈ AN := fun i ↦ by
        have hle : nv i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right
        refine ⟨nv i, Nat.lt_succ_of_le hle, ?_⟩
        rw [perturbChain_eq_of_le hc b hε hle]
        exact hnv i
      exact (Set.isLinearFormSidon_iff.mp (perturbChain hc b hε N).2.2) huN hvN huv
    · exact (perturbChain hc b hε k).2.1 k le_rfl

/-- **Zero-limit asymptotic perturbation theorem**:
given a linear form `c : Fin h → F` with property $N$ over a nontrivially normed field `F`, any
normed space `V` over `F`, and any sequence `b : ℕ → V`, there exists a sequence `a : ℕ → V` whose
range is `φ`-Sidon and `‖a k - b k‖ → 0` as `k → ∞`. -/
theorem exists_linearFormSidon_tendsto_sub {F V : Type*} [NontriviallyNormedField F]
    [NormedAddCommGroup V] [NormedSpace F V] {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) :
    ∃ a : ℕ → V, Set.IsLinearFormSidon c (Set.range a) ∧
      Filter.Tendsto (fun k ↦ ‖a k - b k‖) Filter.atTop (nhds 0) := by
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  obtain ⟨a, ha_sid, ha_eps⟩ := exists_linearFormSidon_perturbation hc b hε
  refine ⟨a, ha_sid, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ norm_nonneg _)
    (fun k ↦ (isEpsilonPerturbation_iff.mp ha_eps k).le)⟩

/-- `WithAbs` corollary of `exists_linearFormSidon_perturbation` for a nontrivial real absolute
value `v` on `F`. -/
theorem exists_linearFormSidon_perturbation_withAbs {F V : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : v.IsNontrivial) [NormedAddCommGroup V]
    [NormedSpace (WithAbs v) V] {h : ℕ} {c : Fin h → WithAbs v}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) :
    ∃ a : ℕ → V, Set.IsLinearFormSidon c (Set.range a) ∧ IsEpsilonPerturbation ε a b :=
  @exists_linearFormSidon_perturbation (WithAbs v) V
    (nontriviallyNormedFieldOfIsNontrivial hv) _ ‹_› h c hc b ε hε

/-- `WithAbs` corollary of `exists_linearFormSidon_tendsto_sub` for a nontrivial real absolute
value `v` on `F`. -/
theorem exists_linearFormSidon_tendsto_sub_withAbs {F V : Type*} [Field F]
    {v : AbsoluteValue F ℝ} (hv : v.IsNontrivial) [NormedAddCommGroup V]
    [NormedSpace (WithAbs v) V] {h : ℕ} {c : Fin h → WithAbs v}
    (hc : Finset.HasPropertyN c) (b : ℕ → V) :
    ∃ a : ℕ → V, Set.IsLinearFormSidon c (Set.range a) ∧
      Filter.Tendsto (fun k ↦ ‖a k - b k‖) Filter.atTop (nhds 0) :=
  @exists_linearFormSidon_tendsto_sub (WithAbs v) V
    (nontriviallyNormedFieldOfIsNontrivial hv) _ ‹_› h c hc b

end PerturbationTheorems

/-! ### 5. Non-1D Intended-Domain Witness -/

section Witness

/-- Non-1D intended-domain non-vacuity witness: over `WithAbs Rat.AbsoluteValue.real`, in the
2-dimensional $\ell^1$-normed space `V = PiLp 1 (fun _ : Fin 2 ↦ WithAbs Rat.AbsoluteValue.real)`,
the dyadic linear form `c = fun i : Fin 3 ↦ WithAbs.toAbs _ ((2 : ℚ) ^ (i : ℕ))` and sequence
`b k = WithLp.toLp 1 ![WithAbs.toAbs _ (k : ℚ), 0]` admit a `φ`-Sidon asymptotic approximation
`a : ℕ → V` with `‖a k - b k‖ → 0`. -/
theorem exists_linearFormSidon_tendsto_piLp_one_rat :
    let c : Fin 3 → WithAbs Rat.AbsoluteValue.real :=
      fun i : Fin 3 ↦ WithAbs.toAbs Rat.AbsoluteValue.real ((2 : ℚ) ^ (i : ℕ))
    let b : ℕ → PiLp 1 (fun _ : Fin 2 ↦ WithAbs Rat.AbsoluteValue.real) :=
      fun k ↦ WithLp.toLp 1 ![WithAbs.toAbs Rat.AbsoluteValue.real (k : ℚ), 0]
    Rat.AbsoluteValue.real.IsNontrivial ∧
      Finset.HasPropertyN c ∧
      ∃ a : ℕ → PiLp 1 (fun _ : Fin 2 ↦ WithAbs Rat.AbsoluteValue.real),
        Set.IsLinearFormSidon c (Set.range a) ∧
        Filter.Tendsto (fun k ↦ ‖a k - b k‖) Filter.atTop (nhds 0) := by
  intro c b
  have hv : Rat.AbsoluteValue.real.IsNontrivial :=
    ⟨2, by norm_num, by norm_num [Rat.AbsoluteValue.real_eq_abs]⟩
  have hc : Finset.HasPropertyN c :=
    (hasPropertyN_toAbs_iff Rat.AbsoluteValue.real).mpr (hasPropertyN_two_pow 3)
  exact ⟨hv, hc, exists_linearFormSidon_tendsto_sub_withAbs hv hc b⟩

end Witness

end Papers.arxiv_2101_01034
