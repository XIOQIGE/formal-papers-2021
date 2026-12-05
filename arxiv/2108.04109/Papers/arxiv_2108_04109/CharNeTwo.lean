module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Algebra.Length.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Algebras of Length One in Characteristic Different from Two

Formalization of Section 3 of Markova, Martínez, and Rodrigues, *Algebras of length one*
(`arXiv:2108.04109`), under standard Lean axioms, characterizing unital finite-dimensional
nonassociative algebras of length one over a field of characteristic different from `2` via
canonical and special bases.

## Main declarations

- `Papers.«arxiv-2108.04109».IsCanonicalBasis`,
  `Papers.«arxiv-2108.04109».IsSpecialBasisWith`,
  `Papers.«arxiv-2108.04109».IsSpecialBasis`: canonical and special basis predicates.
- `Papers.«arxiv-2108.04109».lemma3_1`, `Papers.«arxiv-2108.04109».lemma3_2`: existence of a
  canonical basis and anticommutativity of distinct non-unit basis elements modulo `F · 1`.
- `Papers.«arxiv-2108.04109».prop_dim_three_charNeTwo`,
  `Papers.«arxiv-2108.04109».cor_dim_three_charNeTwo`: three-dimensional characterization of
  length one via a canonical basis with `b 1 * b 2 + b 2 * b 1 ∈ span F {1}`.
- `Papers.«arxiv-2108.04109».theorem3_5`,
  `Papers.«arxiv-2108.04109».algLength_eq_one_of_isSpecialBasis`,
  `Papers.«arxiv-2108.04109».main_theorem`: every canonical basis of a length-one algebra over
  characteristic `≠ 2` is special, and for `2 ≤ n`, `algLength F A = 1` holds if and only if
  `A` admits a special basis.

## Source correspondence

- `main.tex`, Section 3 (`\label{lemma3.1}`–`\label{main}`):
  - Lemma 3.1 (`\label{lemma3.1}`) — `lemma3_1`
  - Lemma 3.3 (`\label{3.2}`) — `lemma3_2`
  - Proposition 3.4 & Corollary 3.5 (lines 304–330) — `prop_dim_three_charNeTwo`,
    `cor_dim_three_charNeTwo`
  - Definition 3.6 (`\label{definition3.6}`), Proposition 3.7 (`\label{theorem3.5}`) —
    `IsSpecialBasisWith`, `IsSpecialBasis`, `theorem3_5`
  - Theorem 3.8 (`\label{main}`) — `algLength_eq_one_of_isSpecialBasis`, `main_theorem`

## Formalization Notes

None for canonical/special basis characterizations (Section 3, through Theorem 3.8 `\label{main}`);
see `CharNeTwoJordanFlex.lean` and `Errata.lean` for Theorem 3.13 (`\label{theorem3.9}`) and
Remark 3.14.
-/

public section

namespace Papers.arxiv_2108_04109

/-! ### 1. Canonical and special bases -/

section BasisDefs

/-- A basis `b` of a unital nonassociative `F`-algebra `A` indexed by `Fin n` is *canonical* if
`b 0 = 1` and every `b i` (`i ≠ 0`) has square in `F · 1`. -/
@[expose]
def IsCanonicalBasis {F A : Type*} [Semiring F] [NonAssocSemiring A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) : Prop :=
  b 0 = 1 ∧ ∀ i : Fin n, i ≠ 0 → ∃ μ : F, b i * b i = μ • (1 : A)

/-- Definitional unfolding of `IsCanonicalBasis`. -/
theorem isCanonicalBasis_def {F A : Type*} [Semiring F] [NonAssocSemiring A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) :
    IsCanonicalBasis b ↔ b 0 = 1 ∧ ∀ i : Fin n, i ≠ 0 → ∃ μ : F, b i * b i = μ • (1 : A) :=
  Iff.rfl

/-- Characterization of `IsCanonicalBasis`. -/
@[simp, grind =]
theorem isCanonicalBasis_iff {F A : Type*} [Semiring F] [NonAssocSemiring A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) :
    IsCanonicalBasis b ↔ b 0 = 1 ∧ ∀ i : Fin n, i ≠ 0 → ∃ μ : F, b i * b i = μ • (1 : A) :=
  Iff.rfl

/-- A basis `b` of a unital nonassociative `F`-algebra `A` is *special with parameters*
`(μ, β, α)` if `b 0 = 1`, `b i * b i = μ i • 1` for `i ≠ 0`, and
`b i * b j = α i j • 1 + β j • b i - β i • b j` for distinct `i, j ≠ 0`. -/
@[expose]
def IsSpecialBasisWith {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A)
    (μ β : Fin n → F) (α : Fin n → Fin n → F) : Prop :=
  b 0 = 1 ∧
    (∀ i : Fin n, i ≠ 0 → b i * b i = μ i • (1 : A)) ∧
    (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
      b i * b j = α i j • (1 : A) + β j • b i - β i • b j)

/-- Definitional unfolding of `IsSpecialBasisWith`. -/
theorem isSpecialBasisWith_def {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A)
    (μ β : Fin n → F) (α : Fin n → Fin n → F) :
    IsSpecialBasisWith b μ β α ↔
      b 0 = 1 ∧
        (∀ i : Fin n, i ≠ 0 → b i * b i = μ i • (1 : A)) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          b i * b j = α i j • (1 : A) + β j • b i - β i • b j) :=
  Iff.rfl

/-- Characterization of `IsSpecialBasisWith`. -/
theorem isSpecialBasisWith_iff {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A)
    (μ β : Fin n → F) (α : Fin n → Fin n → F) :
    IsSpecialBasisWith b μ β α ↔
      b 0 = 1 ∧
        (∀ i : Fin n, i ≠ 0 → b i * b i = μ i • (1 : A)) ∧
        (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
          b i * b j = α i j • (1 : A) + β j • b i - β i • b j) :=
  Iff.rfl

/-- Every special basis with explicit parameters `(μ, β, α)` is canonical. -/
theorem IsSpecialBasisWith.isCanonicalBasis {F A : Type*} [Semiring F] [NonAssocRing A]
    [Module F A] {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α) :
    IsCanonicalBasis b :=
  ⟨hb.1, fun i hi ↦ ⟨μ i, hb.2.1 i hi⟩⟩

/-- A basis `b` of a unital nonassociative `F`-algebra `A` is *special* if it satisfies
`IsSpecialBasisWith b μ β α` for some parameters `μ, β, α`. -/
@[expose]
def IsSpecialBasis {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) : Prop :=
  ∃ (μ β : Fin n → F) (α : Fin n → Fin n → F), IsSpecialBasisWith b μ β α

/-- Definitional unfolding of `IsSpecialBasis`. -/
theorem isSpecialBasis_def {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) :
    IsSpecialBasis b ↔ ∃ (μ β : Fin n → F) (α : Fin n → Fin n → F), IsSpecialBasisWith b μ β α :=
  Iff.rfl

/-- Characterization of `IsSpecialBasis`. -/
@[simp, grind =]
theorem isSpecialBasis_iff {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) F A) :
    IsSpecialBasis b ↔ ∃ (μ β : Fin n → F) (α : Fin n → Fin n → F), IsSpecialBasisWith b μ β α :=
  Iff.rfl

/-- Every special basis is canonical. -/
theorem IsSpecialBasis.isCanonicalBasis {F A : Type*} [Semiring F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb : IsSpecialBasis b) :
    IsCanonicalBasis b := by
  rcases hb with ⟨_, _, _, h⟩
  exact h.isCanonicalBasis

end BasisDefs

private lemma coord_basis_self {F A ι : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    (b : Module.Basis ι F A) (i : ι) : b.coord i (b i) = 1 := by
  classical
  simp

private lemma coord_basis_ne {F A ι : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    (b : Module.Basis ι F A) {i j : ι} (hij : i ≠ j) : b.coord j (b i) = 0 := by
  classical
  simp [hij.symm]

private lemma coord_zero_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (a c d : F) :
    b.coord 0 (a • (1 : A) + c • b i + d • b j) = a := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_self, coord_basis_ne b hi, coord_basis_ne b hj]
  ring

private lemma coord_left_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hi : i ≠ 0) (hij : i ≠ j) (a c d : F) :
    b.coord i (a • (1 : A) + c • b i + d • b j) = c := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_ne b hi.symm, coord_basis_self, coord_basis_ne b hij.symm]
  ring

private lemma coord_right_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hj : j ≠ 0) (hij : i ≠ j) (a c d : F) :
    b.coord j (a • (1 : A) + c • b i + d • b j) = d := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_ne b hj.symm, coord_basis_ne b hij, coord_basis_self]
  ring

/-! ### 2. Canonical bases and anticommutativity modulo `F · 1` -/

section CanonicalBasisExistence

private lemma exists_basis_zero_eq_one {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [FiniteDimensional F A] {n : ℕ} [NeZero n] (hdim : Module.finrank F A = n) :
    ∃ b : Module.Basis (Fin n) F A, b 0 = 1 := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (hdim ▸ hn_pos)
  let S₁ : Submodule F A := Submodule.span F {(1 : A)}
  obtain ⟨W, hCompl⟩ := Submodule.exists_isCompl S₁
  have hS₁_dim : Module.finrank F S₁ = 1 := finrank_span_singleton (one_ne_zero : (1 : A) ≠ 0)
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq S₁ W
  rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim,
    hS₁_dim] at hdim_sum
  let m := Module.finrank F W
  have hm_eq : m + 1 = n := by omega
  let bW : Module.Basis (Fin m) F W := Module.finBasis F W
  let v : Fin (m + 1) → A := Fin.cons (1 : A) (fun i ↦ (bW i : A))
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have hv0 : v 0 = (1 : A) := rfl
    have hvs : ∀ i : Fin m, v i.succ = (bW i : A) := fun _ ↦ rfl
    simp only [hv0, hvs] at hc
    have h1_mem : c 0 • (1 : A) ∈ S₁ :=
      Submodule.smul_mem S₁ (c 0) (Submodule.mem_span_singleton_self 1)
    have hW_mem : (∑ i : Fin m, c i.succ • (bW i : A)) ∈ W :=
      Submodule.sum_mem W fun i _ ↦ W.smul_mem (c i.succ) (bW i).2
    have hneg : c 0 • (1 : A) = -(∑ i : Fin m, c i.succ • (bW i : A)) :=
      eq_neg_of_add_eq_zero_left hc
    have hinf : c 0 • (1 : A) ∈ S₁ ⊓ W := ⟨h1_mem, hneg ▸ W.neg_mem hW_mem⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hinf
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hinf).resolve_right one_ne_zero
    rw [hinf, zero_add] at hc
    have hW_zero : (∑ i : Fin m, c i.succ • bW i) = 0 := by
      apply Subtype.ext
      simpa using hc
    have hc_succ : ∀ i : Fin m, c i.succ = 0 :=
      Fintype.linearIndependent_iff.mp bW.linearIndependent _ hW_zero
    exact Fin.cases hc0 hc_succ
  have hv_span : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    have hx : x ∈ S₁ ⊔ W := hCompl.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    have hw_repr : (⟨w, hw⟩ : W) = ∑ i : Fin m, bW.repr ⟨w, hw⟩ i • bW i :=
      (bW.sum_repr ⟨w, hw⟩).symm
    have hw_A : w = ∑ i : Fin m, bW.repr ⟨w, hw⟩ i • (bW i : A) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hw_repr
    refine add_mem ?_ ?_
    · exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    · rw [hw_A]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
  let b₀ : Module.Basis (Fin (m + 1)) F A := Module.Basis.mk hv_li hv_span
  let b : Module.Basis (Fin n) F A := b₀.reindex (finCongr hm_eq)
  refine ⟨b, ?_⟩
  rw [Module.Basis.reindex_apply]
  have h0 : (finCongr hm_eq).symm (0 : Fin n) = 0 := by ext; simp
  rw [h0, Module.Basis.mk_apply]
  rfl

/-- Over a field of characteristic different from `2`, any finite-dimensional unital algebra of
length `1` admits a canonical basis. -/
theorem lemma3_1 {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) [FiniteDimensional F A]
    (hlen : NonAssocAlgebra.algLength F A = 1)
    {n : ℕ} [NeZero n] (hdim : Module.finrank F A = n) :
    ∃ b : Module.Basis (Fin n) F A, IsCanonicalBasis b := by
  classical
  obtain ⟨b', hb'0⟩ := exists_basis_zero_eq_one (F := F) (A := A) hdim
  have hsq : ∀ i : Fin n, ∃ α γ : F, α • (1 : A) + γ • b' i = b' i * b' i := fun i ↦
    Submodule.mem_span_pair.mp (NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le (b' i))
  choose α₀ γ₀ hsq₀ using hsq
  let γ : Fin n → F := fun i ↦ if i = 0 then 0 else γ₀ i
  let c : Fin n → F := fun i ↦ (2 : F)⁻¹ * γ i
  let T : A →ₗ[F] A := b'.constr F fun i ↦ b' i - c i • (1 : A)
  let S : A →ₗ[F] A := b'.constr F fun i ↦ b' i + c i • (1 : A)
  have hc0 : c 0 = 0 := by simp [c, γ]
  have hT0 : T 1 = 1 := by
    rw [← hb'0]
    dsimp [T]
    rw [Module.Basis.constr_basis]
    simp [hc0, hb'0]
  have hS0 : S 1 = 1 := by
    rw [← hb'0]
    dsimp [S]
    rw [Module.Basis.constr_basis]
    simp [hc0, hb'0]
  have hST : S.comp T = LinearMap.id := by
    apply b'.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    dsimp [T]
    rw [Module.Basis.constr_basis, map_sub, map_smul, hS0]
    dsimp [S]
    rw [Module.Basis.constr_basis]
    module
  have hTS : T.comp S = LinearMap.id := by
    apply b'.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    dsimp [S]
    rw [Module.Basis.constr_basis, map_add, map_smul, hT0]
    dsimp [T]
    rw [Module.Basis.constr_basis]
    module
  let e : A ≃ₗ[F] A := LinearEquiv.ofLinearMap T S hTS hST
  let b : Module.Basis (Fin n) F A := b'.map e
  have hb_apply : ∀ i : Fin n, b i = b' i - c i • (1 : A) := fun i ↦ by
    change T (b' i) = b' i - c i • (1 : A)
    dsimp [T]
    rw [Module.Basis.constr_basis]
  refine ⟨b, ?_, ?_⟩
  · rw [hb_apply 0, hc0, zero_smul, sub_zero, hb'0]
  · intro i hi
    refine ⟨α₀ i + c i * c i, ?_⟩
    rw [hb_apply i]
    have hmul : (b' i - c i • (1 : A)) * (b' i - c i • (1 : A)) =
        b' i * b' i - (2 * c i) • b' i + (c i * c i) • (1 : A) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_one]
      rw [two_mul, add_smul, smul_smul]
      module
    have h2c : 2 * c i = γ i := by
      dsimp [c]
      rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    have hγi : γ i = γ₀ i := by simp [γ, hi]
    rw [hmul, h2c, hγi, ← hsq₀ i]
    module

/-- In an algebra of length `1` over a field of characteristic different from `2`, any canonical
basis satisfies `b i * b j + b j * b i ∈ span F {1}` for distinct non-unit basis elements. -/
theorem lemma3_2 {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) (hlen : NonAssocAlgebra.algLength F A = 1)
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb : IsCanonicalBasis b) :
    ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
      b i * b j + b j * b i ∈ Submodule.span F {(1 : A)} := by
  have : FiniteDimensional F A := b.finiteDimensional_of_finite
  have hmul := NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le
  intro i j hi hj hij
  obtain ⟨μi, hμi⟩ := hb.2 i hi
  obtain ⟨μj, hμj⟩ := hb.2 j hj
  obtain ⟨α₁, β₁, γ₁, hmul₁⟩ := Submodule.mem_span_triple.mp (hmul (b i) (b j))
  obtain ⟨α₂, β₂, γ₂, hmul₂⟩ := Submodule.mem_span_triple.mp (hmul (b j) (b i))
  let c₀ := α₁ + α₂
  let c₁ := β₁ + γ₂
  let c₂ := γ₁ + β₂
  have hsum : b i * b j + b j * b i = c₀ • (1 : A) + c₁ • b i + c₂ • b j := by
    rw [← hmul₁, ← hmul₂]
    dsimp [c₀, c₁, c₂]
    module
  obtain ⟨p₁, q₁, hpq₁⟩ := Submodule.mem_span_pair.mp
    (NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le (b i + b j))
  obtain ⟨p₂, q₂, hpq₂⟩ := Submodule.mem_span_pair.mp
    (NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le (b i - b j))
  have hexp₁ : (b i + b j) * (b i + b j) =
      (μi + μj + c₀) • (1 : A) + c₁ • b i + c₂ • b j := by
    calc (b i + b j) * (b i + b j)
        = b i * b i + b j * b j + (b i * b j + b j * b i) := by
          simp only [add_mul, mul_add]
          abel
      _ = (μi + μj + c₀) • (1 : A) + c₁ • b i + c₂ • b j := by
          rw [hμi, hμj, hsum]
          module
  have hexp₂ : (b i - b j) * (b i - b j) =
      (μi + μj - c₀) • (1 : A) - c₁ • b i - c₂ • b j := by
    calc (b i - b j) * (b i - b j)
        = b i * b i + b j * b j - (b i * b j + b j * b i) := by
          simp only [sub_mul, mul_sub]
          abel
      _ = (μi + μj - c₀) • (1 : A) - c₁ • b i - c₂ • b j := by
          rw [hμi, hμj, hsum]
          module
  have heq₁ : p₁ • (1 : A) + q₁ • b i + q₁ • b j =
      (μi + μj + c₀) • (1 : A) + c₁ • b i + c₂ • b j := by
    calc p₁ • (1 : A) + q₁ • b i + q₁ • b j
        = p₁ • (1 : A) + q₁ • (b i + b j) := by rw [smul_add, add_assoc]
      _ = (μi + μj + c₀) • (1 : A) + c₁ • b i + c₂ • b j := hpq₁.trans hexp₁
  have heq₂ : p₂ • (1 : A) + q₂ • b i + (-q₂) • b j =
      (μi + μj - c₀) • (1 : A) + (-c₁) • b i + (-c₂) • b j := by
    calc p₂ • (1 : A) + q₂ • b i + (-q₂) • b j
        = p₂ • (1 : A) + q₂ • (b i - b j) := by
          rw [smul_sub, neg_smul, ← sub_eq_add_neg, add_sub_assoc]
      _ = (μi + μj - c₀) • (1 : A) - c₁ • b i - c₂ • b j := hpq₂.trans hexp₂
      _ = (μi + μj - c₀) • (1 : A) + (-c₁) • b i + (-c₂) • b j := by
          rw [neg_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg]
  have hr₁_i : q₁ = c₁ := by
    have h := congrArg (b.coord i) heq₁
    rwa [coord_left_triple hb.1 hi hij, coord_left_triple hb.1 hi hij] at h
  have hr₁_j : q₁ = c₂ := by
    have h := congrArg (b.coord j) heq₁
    rwa [coord_right_triple hb.1 hj hij, coord_right_triple hb.1 hj hij] at h
  have hr₂_i : q₂ = -c₁ := by
    have h := congrArg (b.coord i) heq₂
    rwa [coord_left_triple hb.1 hi hij, coord_left_triple hb.1 hi hij] at h
  have hr₂_j : -q₂ = -c₂ := by
    have h := congrArg (b.coord j) heq₂
    rwa [coord_right_triple hb.1 hj hij, coord_right_triple hb.1 hj hij] at h
  have hc₁ : c₁ = 0 := by
    have h2c₁ : 2 * c₁ = 0 := by linear_combination -hr₁_i + hr₁_j + hr₂_i + hr₂_j
    exact (mul_eq_zero.mp h2c₁).resolve_left h2
  have hc₂ : c₂ = 0 := by linear_combination hr₁_i - hr₁_j + hc₁
  rw [hsum, hc₁, hc₂, zero_smul, zero_smul, add_zero, add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩

end CanonicalBasisExistence

/-! ### 3. Dimension three and special-basis characterization -/

section DimensionThreeAndSpecial

/-- Over an arbitrary field `F`, a 3-dimensional unital algebra admitting a canonical basis
`{1, b 1, b 2}` with `b 1 * b 2 + b 2 * b 1 ∈ span F {1}` has length `1`. -/
theorem prop_dim_three_charNeTwo {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {b : Module.Basis (Fin 3) F A} (hb : IsCanonicalBasis b)
    (h12 : b 1 * b 2 + b 2 * b 1 ∈ Submodule.span F {(1 : A)}) :
    NonAssocAlgebra.algLength F A = 1 := by
  have : FiniteDimensional F A := b.finiteDimensional_of_finite
  have hdim3 : Module.finrank F A = 3 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hnt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by omega, ?_⟩
  obtain ⟨μ₁, hμ₁⟩ := hb.2 1 (by decide)
  obtain ⟨μ₂, hμ₂⟩ := hb.2 2 (by decide)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp h12
  have hsq : ∀ x : A, x * x ∈ Submodule.span F {(1 : A), x} := by
    intro x
    have hx : x = b.repr x 0 • (1 : A) + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      have hsr := (b.sum_repr x).symm
      rw [Fin.sum_univ_three, hb.1] at hsr
      linear_combination (norm := abel) hsr
    let l₀ := b.repr x 0
    let l₁ := b.repr x 1
    let l₂ := b.repr x 2
    let v : A := l₁ • b 1 + l₂ • b 2
    have hxv : x = l₀ • (1 : A) + v := by
      change x = b.repr x 0 • (1 : A) + (b.repr x 1 • b 1 + b.repr x 2 • b 2)
      rw [add_assoc] at hx
      exact hx
    have hvv : v * v = (l₁ ^ 2 * μ₁ + l₂ ^ 2 * μ₂ + l₁ * l₂ * α) • (1 : A) := by
      dsimp [v]
      calc (l₁ • b 1 + l₂ • b 2) * (l₁ • b 1 + l₂ • b 2)
          = (l₁ * l₁) • (b 1 * b 1) + (l₂ * l₂) • (b 2 * b 2) +
              (l₁ * l₂) • (b 1 * b 2 + b 2 * b 1) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
            rw [mul_comm l₂ l₁]
            abel
        _ = (l₁ ^ 2 * μ₁ + l₂ ^ 2 * μ₂ + l₁ * l₂ * α) • (1 : A) := by
            rw [hμ₁, hμ₂, ← hα, smul_smul, smul_smul, smul_smul, ← sq, ← sq]
            module
    have hxx : x * x =
        (-l₀ ^ 2 + l₁ ^ 2 * μ₁ + l₂ ^ 2 * μ₂ + l₁ * l₂ * α) • (1 : A) + (2 * l₀) • x := by
      calc x * x
          = (l₀ • (1 : A) + v) * (l₀ • (1 : A) + v) := by rw [hxv]
        _ = (l₀ * l₀) • (1 : A) + (2 * l₀) • v + v * v := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              smul_add, smul_smul]
            rw [two_mul, add_smul]
            abel
        _ = (l₀ * l₀) • (1 : A) + (2 * l₀) • (x - l₀ • (1 : A)) +
              (l₁ ^ 2 * μ₁ + l₂ ^ 2 * μ₂ + l₁ * l₂ * α) • (1 : A) := by
            rw [hvv, hxv, add_sub_cancel_left]
        _ = (-l₀ ^ 2 + l₁ ^ 2 * μ₁ + l₂ ^ 2 * μ₂ + l₁ * l₂ * α) • (1 : A) + (2 * l₀) • x := by
            rw [sq]
            module
    rw [Submodule.mem_span_pair]
    exact ⟨_, 2 * l₀, hxx.symm⟩
  intro x y
  by_cases hli : LinearIndependent F ![1, x, y]
  · have htop : Submodule.span F ({1, x, y} : Set A) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hrange : Set.range ![1, x, y] = ({1, x, y} : Set A) := by
        ext u
        simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim3]
    rw [htop]
    exact Submodule.mem_top
  · rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨c, hc0, i₀, hi₀⟩ := hli
    rw [Fin.sum_univ_three] at hc0
    dsimp at hc0
    by_cases hc2 : c 2 = 0
    · rw [hc2, zero_smul, add_zero] at hc0
      have hc1 : c 1 ≠ 0 := by
        intro hc1_0
        rw [hc1_0, zero_smul, add_zero] at hc0
        have hc0_0 : c 0 = 0 := (smul_eq_zero.mp hc0).resolve_right one_ne_zero
        fin_cases i₀ <;> simp_all
      have hx1 : x = (-(c 1)⁻¹ * c 0) • (1 : A) := by
        have h : c 1 • x = (-c 0) • (1 : A) := by
          calc c 1 • x = -(c 0 • (1 : A)) := eq_neg_of_add_eq_zero_right hc0
            _ = (-c 0) • (1 : A) := (neg_smul _ _).symm
        calc x = ((c 1)⁻¹ * c 1) • x := by rw [inv_mul_cancel₀ hc1, one_smul]
          _ = (c 1)⁻¹ • (c 1 • x) := mul_smul _ _ _
          _ = (c 1)⁻¹ • ((-c 0) • (1 : A)) := by rw [h]
          _ = (-(c 1)⁻¹ * c 0) • (1 : A) := by rw [smul_smul]; ring_nf
      rw [hx1, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have hy_eq : y = (-(c 2)⁻¹ * c 0) • (1 : A) + (-(c 2)⁻¹ * c 1) • x := by
        have h : c 2 • y = (-c 0) • (1 : A) + (-c 1) • x := by
          calc c 2 • y = -(c 0 • (1 : A) + c 1 • x) := eq_neg_of_add_eq_zero_right hc0
            _ = (-c 0) • (1 : A) + (-c 1) • x := by rw [neg_add, neg_smul, neg_smul]
        calc y = ((c 2)⁻¹ * c 2) • y := by rw [inv_mul_cancel₀ hc2, one_smul]
          _ = (c 2)⁻¹ • (c 2 • y) := mul_smul _ _ _
          _ = (c 2)⁻¹ • ((-c 0) • (1 : A) + (-c 1) • x) := by rw [h]
          _ = (-(c 2)⁻¹ * c 0) • (1 : A) + (-(c 2)⁻¹ * c 1) • x := by
            rw [smul_add, smul_smul, smul_smul]; ring_nf
      have h1x : Submodule.span F ({1, x} : Set A) ≤ Submodule.span F ({1, x, y} : Set A) :=
        Submodule.span_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
      have hxy_rw : x * y = (-(c 2)⁻¹ * c 0) • x + (-(c 2)⁻¹ * c 1) • (x * x) := by
        rw [hy_eq, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
      rw [hxy_rw]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
      exact Submodule.smul_mem _ _ (h1x (hsq x))

/-- In characteristic different from `2`, a 3-dimensional unital algebra has length `1` if and
only if it admits a canonical basis `{1, b 1, b 2}` with `b 1 * b 2 + b 2 * b 1 ∈ span F {1}`. -/
theorem cor_dim_three_charNeTwo {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) [FiniteDimensional F A] (hdim : Module.finrank F A = 3) :
    NonAssocAlgebra.algLength F A = 1 ↔
      ∃ b : Module.Basis (Fin 3) F A,
        IsCanonicalBasis b ∧ b 1 * b 2 + b 2 * b 1 ∈ Submodule.span F {(1 : A)} := by
  refine ⟨fun hlen ↦ ?_, fun ⟨b, hb, h12⟩ ↦ prop_dim_three_charNeTwo hb h12⟩
  obtain ⟨b, hb⟩ := lemma3_1 h2 hlen hdim
  exact ⟨b, hb, lemma3_2 h2 hlen hb 1 2 (by decide) (by decide) (by decide)⟩

/-- In characteristic different from `2`, every canonical basis of an algebra of length `1` is
special. -/
theorem theorem3_5 {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) (hlen : NonAssocAlgebra.algLength F A = 1)
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb : IsCanonicalBasis b) :
    IsSpecialBasis b := by
  classical
  have : FiniteDimensional F A := b.finiteDimensional_of_finite
  have hmul := NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le
  have hμ_ex : ∀ i : Fin n, ∃ μ : F, i ≠ 0 → b i * b i = μ • (1 : A) := fun i ↦
    if hi : i = 0 then ⟨0, fun h ↦ absurd hi h⟩
    else let ⟨μ, h⟩ := hb.2 i hi; ⟨μ, fun _ ↦ h⟩
  choose μ₀ hμ using hμ_ex
  have hraw : ∀ i j : Fin n,
      ∃ α₀ β₀ γ₀ : F, α₀ • (1 : A) + β₀ • b i + γ₀ • b j = b i * b j := fun i j ↦
    Submodule.mem_span_triple.mp (hmul (b i) (b j))
  choose α₀ β₀ γ₀ hmul₀ using hraw
  have hanti : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → γ₀ i j = -β₀ j i := by
    intro i j hi hj hij
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (lemma3_2 h2 hlen hb i j hi hj hij)
    have hsum : (α₀ i j + α₀ j i) • (1 : A) + (β₀ i j + γ₀ j i) • b i +
        (γ₀ i j + β₀ j i) • b j = c • (1 : A) := by
      have h12 := (congrArg₂ (· + ·) (hmul₀ i j) (hmul₀ j i)).trans hc.symm
      linear_combination (norm := module) h12
    have hsum' : (α₀ i j + α₀ j i) • (1 : A) + (β₀ i j + γ₀ j i) • b i +
        (γ₀ i j + β₀ j i) • b j = c • (1 : A) + (0 : F) • b i + (0 : F) • b j := by
      simpa using hsum
    have hr := congrArg (b.coord j) hsum'
    rw [coord_right_triple hb.1 hj hij, coord_right_triple hb.1 hj hij] at hr
    exact eq_neg_of_add_eq_zero_left hr
  by_cases hn3 : n ≤ 2
  · refine ⟨μ₀, 0, α₀, hb.1, hμ, fun i j hi hj hij ↦ ?_⟩
    omega
  · have hn3' : 3 ≤ n := by omega
    have h1_ne_0 : (1 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this
    have h2_ne_0 : (2 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at this
    have h1_ne_2 : (1 : Fin n) ≠ 2 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)] at this
    have hconst : ∀ i j k : Fin n, i ≠ 0 → j ≠ 0 → k ≠ 0 →
        i ≠ j → i ≠ k → j ≠ k → β₀ j i = β₀ k i := by
      intro i j k hi hj hk hij hik hjk
      obtain ⟨p, q, r, hpqr⟩ := Submodule.mem_span_triple.mp (hmul (b i) (b j + b k))
      have heq : p • (1 : A) + q • b i + r • b j + r • b k =
          (α₀ i j + α₀ i k) • (1 : A) + (β₀ i j + β₀ i k) • b i +
            (-β₀ j i) • b j + (-β₀ k i) • b k := by
        calc p • (1 : A) + q • b i + r • b j + r • b k
            = p • (1 : A) + q • b i + r • (b j + b k) := by rw [smul_add, add_assoc]
          _ = b i * (b j + b k) := hpqr
          _ = (α₀ i j + α₀ i k) • (1 : A) + (β₀ i j + β₀ i k) • b i +
                (-β₀ j i) • b j + (-β₀ k i) • b k := by
              rw [mul_add, ← hmul₀ i j, ← hmul₀ i k, hanti i j hi hj hij, hanti i k hi hk hik]
              module
      have hrj := congrArg (b.coord j) heq
      have hrk := congrArg (b.coord k) heq
      rw [← hb.1] at hrj hrk
      simp only [map_add, map_smul, smul_eq_mul, coord_basis_self,
        coord_basis_ne b hj.symm, coord_basis_ne b hk.symm, coord_basis_ne b hij,
        coord_basis_ne b hik, coord_basis_ne b hjk, coord_basis_ne b hjk.symm] at hrj hrk
      linear_combination hrj - hrk
    let witness : Fin n → Fin n := fun i ↦ if i = 1 then 2 else 1
    have hw_ne0 : ∀ i : Fin n, witness i ≠ 0 := fun i ↦ by
      dsimp [witness]; split_ifs <;> assumption
    have hw_ne : ∀ i : Fin n, witness i ≠ i := fun i ↦ by
      dsimp [witness]; split_ifs with hi1
      · rw [hi1]; exact h1_ne_2.symm
      · exact Ne.symm hi1
    let β : Fin n → F := fun i ↦ β₀ (witness i) i
    refine ⟨μ₀, β, α₀, hb.1, hμ, fun i j hi hj hij ↦ ?_⟩
    have hβj : β j = β₀ i j := by
      dsimp [β]
      by_cases hw : witness j = i
      · rw [hw]
      · exact hconst j (witness j) i hj (hw_ne0 j) hi (hw_ne j).symm hij.symm hw
    have hβi : β i = β₀ j i := by
      dsimp [β]
      by_cases hw : witness i = j
      · rw [hw]
      · exact hconst i (witness i) j hi (hw_ne0 i) hj (hw_ne i).symm hij hw
    rw [hβj, hβi, ← hmul₀ i j, hanti i j hi hj hij]
    module

/-- Over an arbitrary field `F`, a unital algebra of dimension `n ≥ 2` admitting a special basis
has length `1`. -/
theorem algLength_eq_one_of_isSpecialBasis {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {b : Module.Basis (Fin n) F A} (hb : IsSpecialBasis b) :
    NonAssocAlgebra.algLength F A = 1 := by
  classical
  have : FiniteDimensional F A := b.finiteDimensional_of_finite
  have hdim : Module.finrank F A = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rcases hb with ⟨μ, β, α, hb0, hb_sq, hb_mul⟩
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨by omega, ?_⟩
  intro x' y'
  let S : Finset (Fin n) := Finset.univ.erase 0
  let c := b.repr x'
  let d := b.repr y'
  let x : A := ∑ i ∈ S, c i • b i
  let y : A := ∑ j ∈ S, d j • b j
  have hx' : x' = c 0 • (1 : A) + x := by
    have hsr := (b.sum_repr x').symm
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i • b i) (Finset.mem_univ 0), hb0] at hsr
    exact hsr
  have hy' : y' = d 0 • (1 : A) + y := by
    have hsr := (b.sum_repr y').symm
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ d i • b i) (Finset.mem_univ 0), hb0] at hsr
    exact hsr
  have hxy_sub : x * y ∈ Submodule.span F ({1, x, y} : Set A) := by
    let r₁ : F := ∑ i ∈ S, c i * d i * μ i +
      ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else c i * d j * α i j
    let s₁ : F := ∑ j ∈ S, β j * d j
    let t₁ : F := ∑ i ∈ S, β i * c i
    have hxy_eq : x * y = r₁ • (1 : A) + s₁ • x - t₁ • y := by
      have hmul_sum : x * y = ∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (b i * b j) := by
        dsimp [x, y]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hterm : ∀ i ∈ S, ∀ j ∈ S,
          (c i * d j) • (b i * b j) =
            (if i = j then c i * d i * μ i else c i * d j * α i j) • (1 : A) +
              ((β j * d j * c i) • b i - (β i * c i * d j) • b j) := by
        intro i hi j hj
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [hb_sq i hi0, smul_smul]
          have hsub0 : (β i * d i * c i) • b i - (β i * c i * d i) • b i = 0 := by
            rw [mul_right_comm (β i) (d i) (c i), sub_self]
          rw [hsub0, add_zero, mul_assoc]
        · simp only [hij, ↓reduceIte]
          rw [hb_mul i j hi0 hj0 hij]
          simp only [smul_add, smul_sub, smul_smul]
          have hc1 : c i * d j * β j = β j * d j * c i := by ring
          have hc2 : c i * d j * β i = β i * c i * d j := by ring
          rw [mul_assoc, hc1, hc2, add_sub_assoc]
      have h1_sum : (∑ i ∈ S, ∑ j ∈ S,
          (if i = j then c i * d i * μ i else c i * d j * α i j) • (1 : A)) = r₁ • (1 : A) := by
        simp only [← Finset.sum_smul]
        congr 1
        have hdiag : ∀ i ∈ S,
            (∑ j ∈ S, if i = j then c i * d i * μ i else c i * d j * α i j) =
              c i * d i * μ i + ∑ j ∈ S, if i = j then 0 else c i * d j * α i j := by
          intro i hi
          have hsplit : ∀ j ∈ S,
              (if i = j then c i * d i * μ i else c i * d j * α i j) =
                (if j = i then c i * d i * μ i else 0) +
                  (if i = j then 0 else c i * d j * α i j) := fun j _ ↦ by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' S i _]
          simp [hi]
        rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
      have hsx : (∑ i ∈ S, ∑ j ∈ S, (β j * d j * c i) • b i) = s₁ • x := by
        rw [Finset.sum_comm]
        dsimp [s₁, x]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
      have hty : (∑ i ∈ S, ∑ j ∈ S, (β i * c i * d j) • b j) = t₁ • y := by
        dsimp [t₁, y]
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      rw [hmul_sum]
      calc (∑ i ∈ S, ∑ j ∈ S, (c i * d j) • (b i * b j))
          = ∑ i ∈ S, ∑ j ∈ S,
              ((if i = j then c i * d i * μ i else c i * d j * α i j) • (1 : A) +
                ((β j * d j * c i) • b i - (β i * c i * d j) • b j)) := by
            refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
        _ = (∑ i ∈ S, ∑ j ∈ S,
                (if i = j then c i * d i * μ i else c i * d j * α i j) • (1 : A)) +
              (∑ i ∈ S, ∑ j ∈ S, (β j * d j * c i) • b i) -
              (∑ i ∈ S, ∑ j ∈ S, (β i * c i * d j) • b j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            abel
        _ = r₁ • (1 : A) + s₁ • x - t₁ • y := by rw [h1_sum, hsx, hty]
    rw [hxy_eq, sub_eq_add_neg, ← neg_smul]
    exact Submodule.mem_span_triple.mpr ⟨r₁, s₁, -t₁, rfl⟩
  have hx_mem : x ∈ Submodule.span F ({1, x', y'} : Set A) := by
    have h : x = x' - c 0 • (1 : A) := eq_sub_of_add_eq' hx'.symm
    rw [h]
    exact sub_mem (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hy_mem : y ∈ Submodule.span F ({1, x', y'} : Set A) := by
    have h : y = y' - d 0 • (1 : A) := eq_sub_of_add_eq' hy'.symm
    rw [h]
    exact sub_mem (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hsub : Submodule.span F ({1, x, y} : Set A) ≤ Submodule.span F ({1, x', y'} : Set A) := by
    rw [Submodule.span_le]
    intro u hu
    rcases hu with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact hx_mem
    · exact hy_mem
  have hmul_xy : x' * y' =
      (c 0 * d 0) • (1 : A) + c 0 • y + d 0 • x + x * y := by
    calc x' * y'
        = (c 0 • (1 : A) + x) * (d 0 • (1 : A) + y) := by rw [hx', hy']
      _ = (c 0 * d 0) • (1 : A) + c 0 • y + d 0 • x + x * y := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_add, smul_smul]
        rw [mul_comm (d 0) (c 0)]
        abel
  rw [hmul_xy]
  exact add_mem
    (add_mem
      (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ hy_mem))
      (Submodule.smul_mem _ _ hx_mem))
    (hsub hxy_sub)

/-- **Main theorem (characteristic `≠ 2`)**: a finite-dimensional unital algebra of dimension
`n ≥ 2` over a field of characteristic different from `2` has length `1` if and only if it admits a
special basis. -/
theorem main_theorem {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) [FiniteDimensional F A]
    {n : ℕ} [NeZero n] (hdim : Module.finrank F A = n) (hn : 2 ≤ n) :
    NonAssocAlgebra.algLength F A = 1 ↔ ∃ b : Module.Basis (Fin n) F A, IsSpecialBasis b := by
  refine ⟨fun hlen ↦ ?_, fun ⟨b, hb⟩ ↦ algLength_eq_one_of_isSpecialBasis hn hb⟩
  obtain ⟨b, hb⟩ := lemma3_1 h2 hlen hdim
  exact ⟨b, theorem3_5 h2 hlen hb⟩

end DimensionThreeAndSpecial

end Papers.arxiv_2108_04109

end
