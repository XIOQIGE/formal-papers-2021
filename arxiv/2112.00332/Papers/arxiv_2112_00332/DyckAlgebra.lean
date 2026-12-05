module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Brzeziński, "Homothetic Rota-Baxter systems and Dyck^m-algebras", arXiv:2112.00332 (v1),
https://arxiv.org/abs/2112.00332v1. Original paper copyright (c) 2021 Tomasz Brzeziński, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.RingTheory.RotaBaxter.Dendriform
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin

/-!
# $\mathrm{Dyck}^m$-Algebras, Total Associativity, and Low-Degree Equivalences

This module formalizes $\mathrm{Dyck}^m$-algebras over commutative semirings, introduced by
López, Préville-Ratelle, and Ronco in the study of algebraic structures on $m$-Dyck paths and
recalled in Subsection 2.3 of Brzeziński (`arXiv:2112.00332v1`). For each $m \in \mathbb{N}$, a
$\mathrm{Dyck}^m$-algebra structure on an $R$-module $A$ consists of $m + 1$ bilinear operations
$\ast_0, \ldots, \ast_m : A \to_R A \to_R A$ splitting an associative total product
$a \ast b = \sum_{i=0}^m a \ast_i b$.

## Main declarations

- `IsDyckAlgebra`, `DyckAlgebra`: unbundled predicate and bundled carrier for $(m + 1)$-tuples of
  $R$-bilinear operations on an $R$-module $A$ satisfying the four $\mathrm{Dyck}^m$-algebra axiom
  families, together with unified interval associativity `IsDyckAlgebra.Iic_Ici_assoc` and
  `DyckAlgebra.Iic_Ici_assoc`.
- `IsDyckHom`, `DyckHom`: unbundled predicate and bundled $R$-linear morphisms of
  $\mathrm{Dyck}^m$-algebras, equipped with `FunLike`, `LinearMapClass`, identity, and composition.
- `DyckAlgebra.totalMul`, `DyckAlgebra.totalMul_assoc`, `DyckAlgebra.Assoc`: total multiplication
  $a \ast b = \sum_{i=0}^m a \ast_i b$, proof that `totalMul` is associative for all
  $m \in \mathbb{N}$, and carrier wrapper equipping $A$ with `NonUnitalSemiring` (and
  `NonUnitalRing` over additive commutative groups), `Module R`, `IsScalarTower R`, and
  `SMulCommClass R`.
- `isDyckAlgebra_zero_iff`, `DyckAlgebra.zeroEquivAssoc`, `DyckAlgebra.ofNonUnitalSemiring`:
  characterization and equivalence identifying $\mathrm{Dyck}^0$-algebras with associative
  $R$-bilinear multiplications.
- `isDyckAlgebra_one_iff`, `DyckAlgebra.oneEquivDendriform`,
  `DyckAlgebra.oneEquivDendriform_totalMul`: characterization and equivalence identifying
  $\mathrm{Dyck}^1$-algebras with Loday's dendriform algebras via
  $(\prec, \succ) = (\ast_1, \ast_0)$, compatible with `totalMul`.
- `Prod.fstProjDyckAlgebra`, `Prod.coordSplitDyckAlgebra`, `isDyckAlgebra_zero_ring_self`,
  `not_isDyckAlgebra_zero_intFstSnd`, `not_isDyckAlgebra_one_int_mul`: nontrivial positive
  realizations on $R \times R$ with distinct operations and negative witnesses over $\mathbb{Z}$.

## Source correspondence

- `main.tex` (`arXiv:2112.00332v1`), Subsection 2.3 (lines 210–231):
  - Eqs. (10a)–(10d) (lines 213–228): `IsDyckAlgebra`, `isDyckAlgebra_iff`, `DyckAlgebra`,
    `IsDyckHom`, `DyckHom`.
  - Splitting of associativity (López–Préville-Ratelle–Ronco, lines 211, 230):
    `DyckAlgebra.totalMul`, `DyckAlgebra.totalMul_assoc`, `DyckAlgebra.Assoc`,
    `DyckHom.toAssocMulHom`.
  - Low-degree specializations $m = 0$ (associative algebras) and $m = 1$ (Loday's dendriform
    algebras, line 230): `isDyckAlgebra_zero_iff`, `DyckAlgebra.zeroEquivAssoc`,
    `DyckAlgebra.ofNonUnitalSemiring`, `isDyckAlgebra_one_iff`, `DyckAlgebra.oneEquivDendriform`,
    `DyckAlgebra.oneEquivDendriform_totalMul`.

See `README.md` for paper-wide formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2112_00332

/-! ### 1. Definition of $\mathrm{Dyck}^m$-algebras and morphisms -/

section DyckSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

private lemma sum_bilin_apply {ι : Type*} (s : Finset ι) (f : ι → A →ₗ[R] A →ₗ[R] A) (a b : A) :
    (∑ i ∈ s, f i) a b = ∑ i ∈ s, f i a b := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, LinearMap.add_apply, LinearMap.add_apply, ih]

private lemma smul_sum_eq {ι : Type*} (r : R) (s : Finset ι) (f : ι → A) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i :=
  map_sum (LinearMap.lsmul R A r) f s

/-- An $(m + 1)$-tuple `ops` of $R$-bilinear operations $\ast_0, \ldots, \ast_m$ on an $R$-module
$A$ over a commutative semiring $R$ defines a $\mathrm{Dyck}^m$-algebra if for all $a, b, c \in A$:
1. $a \ast_i (b \ast_j c) = (a \ast_i b) \ast_j c$ whenever $0 \le i < j \le m$,
2. $a \ast_0 (b \ast_0 c) = (\sum_{i=0}^m a \ast_i b) \ast_0 c$,
3. $a \ast_m (\sum_{i=0}^m b \ast_i c) = (a \ast_m b) \ast_m c$,
4. $a \ast_i (\sum_{k=0}^i b \ast_k c) = (\sum_{k=i}^m a \ast_k b) \ast_i c$ whenever
   $0 < i < m$. -/
def IsDyckAlgebra (m : ℕ) (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ i j : Fin (m + 1), i < j → ∀ a b c : A, ops i a (ops j b c) = ops j (ops i a b) c) ∧
    (∀ a b c : A, ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin (m + 1), ops i a b) c) ∧
    (∀ a b c : A,
      ops (Fin.last m) a (∑ i : Fin (m + 1), ops i b c) =
        ops (Fin.last m) (ops (Fin.last m) a b) c) ∧
    (∀ i : Fin (m + 1), (0 : Fin (m + 1)) < i → i < Fin.last m →
      ∀ a b c : A,
        ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
          ops i (∑ k ∈ Finset.Ici i, ops k a b) c)

theorem isDyckAlgebra_def (m : ℕ) (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A) :
    IsDyckAlgebra m ops =
      ((∀ i j : Fin (m + 1), i < j → ∀ a b c : A, ops i a (ops j b c) = ops j (ops i a b) c) ∧
        (∀ a b c : A, ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin (m + 1), ops i a b) c) ∧
        (∀ a b c : A,
          ops (Fin.last m) a (∑ i : Fin (m + 1), ops i b c) =
            ops (Fin.last m) (ops (Fin.last m) a b) c) ∧
        (∀ i : Fin (m + 1), (0 : Fin (m + 1)) < i → i < Fin.last m →
          ∀ a b c : A,
            ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
              ops i (∑ k ∈ Finset.Ici i, ops k a b) c)) :=
  rfl

@[simp, grind =]
lemma isDyckAlgebra_iff {m : ℕ} {ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A} :
    IsDyckAlgebra m ops ↔
      (∀ i j : Fin (m + 1), i < j → ∀ a b c : A, ops i a (ops j b c) = ops j (ops i a b) c) ∧
        (∀ a b c : A, ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin (m + 1), ops i a b) c) ∧
        (∀ a b c : A,
          ops (Fin.last m) a (∑ i : Fin (m + 1), ops i b c) =
            ops (Fin.last m) (ops (Fin.last m) a b) c) ∧
        (∀ i : Fin (m + 1), (0 : Fin (m + 1)) < i → i < Fin.last m →
          ∀ a b c : A,
            ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
              ops i (∑ k ∈ Finset.Ici i, ops k a b) c) :=
  Iff.rfl

namespace IsDyckAlgebra

variable {m : ℕ} {ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A}

/-- Strict-order mixed associativity $a \ast_i (b \ast_j c) = (a \ast_i b) \ast_j c$ for $i < j$. -/
theorem assoc_lt (h : IsDyckAlgebra m ops) {i j : Fin (m + 1)} (hij : i < j) (a b c : A) :
    ops i a (ops j b c) = ops j (ops i a b) c :=
  h.1 i j hij a b c

/-- Bottom-index identity $a \ast_0 (b \ast_0 c) = (\sum_{i=0}^m a \ast_i b) \ast_0 c$. -/
theorem zero_assoc (h : IsDyckAlgebra m ops) (a b c : A) :
    ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin (m + 1), ops i a b) c :=
  h.2.1 a b c

/-- Top-index identity $a \ast_m (\sum_{i=0}^m b \ast_i c) = (a \ast_m b) \ast_m c$. -/
theorem last_assoc (h : IsDyckAlgebra m ops) (a b c : A) :
    ops (Fin.last m) a (∑ i : Fin (m + 1), ops i b c) =
      ops (Fin.last m) (ops (Fin.last m) a b) c :=
  h.2.2.1 a b c

/-- Interior-index identity
$a \ast_i (\sum_{k \le i} b \ast_k c) = (\sum_{k \ge i} a \ast_k b) \ast_i c$ for $0 < i < m$. -/
theorem mid_assoc (h : IsDyckAlgebra m ops) {i : Fin (m + 1)}
    (hi₀ : (0 : Fin (m + 1)) < i) (hiₘ : i < Fin.last m) (a b c : A) :
    ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
      ops i (∑ k ∈ Finset.Ici i, ops k a b) c :=
  h.2.2.2 i hi₀ hiₘ a b c

/-- Unified interval identity holding uniformly for every $i \in \{0, \ldots, m\}$:
$a \ast_i (\sum_{k \le i} b \ast_k c) = (\sum_{k \ge i} a \ast_k b) \ast_i c$. -/
theorem Iic_Ici_assoc (h : IsDyckAlgebra m ops) (i : Fin (m + 1)) (a b c : A) :
    ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
      ops i (∑ k ∈ Finset.Ici i, ops k a b) c := by
  by_cases hi₀ : i = 0
  · subst hi₀
    have hIic : Finset.Iic (0 : Fin (m + 1)) = {0} := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
    have hIci : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_univ, Fin.zero_le]
    rw [hIic, hIci, Finset.sum_singleton]
    exact h.zero_assoc a b c
  · by_cases hiₘ : i = Fin.last m
    · subst hiₘ
      have hIic : Finset.Iic (Fin.last m) = Finset.univ := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_univ, Fin.le_last]
      have hIci : Finset.Ici (Fin.last m) = {Fin.last m} := by
        ext k
        simp only [Finset.mem_Ici, Finset.mem_singleton]
        exact ⟨fun hk ↦ le_antisymm (Fin.le_last k) hk, fun hk ↦ hk ▸ le_rfl⟩
      rw [hIic, hIci, Finset.sum_singleton]
      exact h.last_assoc a b c
    · exact h.mid_assoc (Fin.pos_iff_ne_zero.mpr hi₀) (lt_of_le_of_ne (Fin.le_last i) hiₘ) a b c

/-- Scaling all operations of a $\mathrm{Dyck}^m$-algebra family by $r \in R$ preserves
`IsDyckAlgebra`. -/
theorem smul (h : IsDyckAlgebra m ops) (r : R) :
    IsDyckAlgebra m (r • ops) := by
  refine ⟨fun i j hij a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun i hi₀ hiₘ a b c ↦ ?_⟩
  · simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, h.assoc_lt hij a b c]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, ← smul_sum_eq, map_smul, h.zero_assoc a b c]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, ← smul_sum_eq, map_smul, h.last_assoc a b c]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, ← smul_sum_eq, map_smul,
      h.mid_assoc hi₀ hiₘ a b c]

end IsDyckAlgebra

/-- The zero family of bilinear maps on any $R$-module forms a $\mathrm{Dyck}^m$-algebra for every
$m \in \mathbb{N}$. -/
theorem isDyckAlgebra_zero_ops (m : ℕ) :
    IsDyckAlgebra m (0 : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A) := by
  refine ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_⟩ <;>
    simp only [Pi.zero_apply, LinearMap.zero_apply]

end DyckSemiring

/-- Bundled $\mathrm{Dyck}^m$-algebra structure on an $R$-module $A$ over a commutative semiring
$R$, consisting of $m + 1$ bilinear operations $\ast_0, \ldots, \ast_m : A \to_R A \to_R A$
satisfying the four $\mathrm{Dyck}^m$-algebra axiom families. -/
@[ext]
structure DyckAlgebra (R : Type*) (m : ℕ) (A : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] where
  /-- The indexed family of $R$-bilinear operations $\ast_0, \ldots, \ast_m$. -/
  ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A
  /-- Mixed associativity $a \ast_i (b \ast_j c) = (a \ast_i b) \ast_j c$ for $i < j$. -/
  assoc_lt' : ∀ i j : Fin (m + 1), i < j → ∀ a b c : A, ops i a (ops j b c) = ops j (ops i a b) c
  /-- Bottom-index identity $a \ast_0 (b \ast_0 c) = (\sum_{i=0}^m a \ast_i b) \ast_0 c$. -/
  zero_assoc' : ∀ a b c : A, ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin (m + 1), ops i a b) c
  /-- Top-index identity $a \ast_m (\sum_{i=0}^m b \ast_i c) = (a \ast_m b) \ast_m c$. -/
  last_assoc' : ∀ a b c : A,
    ops (Fin.last m) a (∑ i : Fin (m + 1), ops i b c) =
      ops (Fin.last m) (ops (Fin.last m) a b) c
  /-- Interior-index identity
  $a \ast_i (\sum_{k \le i} b \ast_k c) = (\sum_{k \ge i} a \ast_k b) \ast_i c$ for $0 < i < m$. -/
  mid_assoc' : ∀ i : Fin (m + 1), (0 : Fin (m + 1)) < i → i < Fin.last m →
    ∀ a b c : A,
      ops i a (∑ k ∈ Finset.Iic i, ops k b c) =
        ops i (∑ k ∈ Finset.Ici i, ops k a b) c

section DyckSemiring

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

namespace DyckAlgebra

variable {m : ℕ}

/-- Strict-order mixed associativity $a \ast_i (b \ast_j c) = (a \ast_i b) \ast_j c$ for $i < j$. -/
theorem assoc_lt (D : DyckAlgebra R m A) {i j : Fin (m + 1)} (hij : i < j) (a b c : A) :
    D.ops i a (D.ops j b c) = D.ops j (D.ops i a b) c :=
  D.assoc_lt' i j hij a b c

/-- Bottom-index identity $a \ast_0 (b \ast_0 c) = (\sum_{i=0}^m a \ast_i b) \ast_0 c$. -/
theorem zero_assoc (D : DyckAlgebra R m A) (a b c : A) :
    D.ops 0 a (D.ops 0 b c) = D.ops 0 (∑ i : Fin (m + 1), D.ops i a b) c :=
  D.zero_assoc' a b c

/-- Top-index identity $a \ast_m (\sum_{i=0}^m b \ast_i c) = (a \ast_m b) \ast_m c$. -/
theorem last_assoc (D : DyckAlgebra R m A) (a b c : A) :
    D.ops (Fin.last m) a (∑ i : Fin (m + 1), D.ops i b c) =
      D.ops (Fin.last m) (D.ops (Fin.last m) a b) c :=
  D.last_assoc' a b c

/-- Interior-index identity
$a \ast_i (\sum_{k \le i} b \ast_k c) = (\sum_{k \ge i} a \ast_k b) \ast_i c$ for $0 < i < m$. -/
theorem mid_assoc (D : DyckAlgebra R m A) {i : Fin (m + 1)}
    (hi₀ : (0 : Fin (m + 1)) < i) (hiₘ : i < Fin.last m) (a b c : A) :
    D.ops i a (∑ k ∈ Finset.Iic i, D.ops k b c) =
      D.ops i (∑ k ∈ Finset.Ici i, D.ops k a b) c :=
  D.mid_assoc' i hi₀ hiₘ a b c

/-- The underlying operations `D.ops` of a `DyckAlgebra` satisfy `IsDyckAlgebra`. -/
theorem isDyckAlgebra (D : DyckAlgebra R m A) :
    IsDyckAlgebra m D.ops :=
  ⟨D.assoc_lt', D.zero_assoc', D.last_assoc', D.mid_assoc'⟩

/-- Unified interval identity holding for every $i \in \{0, \ldots, m\}$ in a `DyckAlgebra`:
$a \ast_i (\sum_{k \le i} b \ast_k c) = (\sum_{k \ge i} a \ast_k b) \ast_i c$. -/
theorem Iic_Ici_assoc (D : DyckAlgebra R m A) (i : Fin (m + 1)) (a b c : A) :
    D.ops i a (∑ k ∈ Finset.Iic i, D.ops k b c) =
      D.ops i (∑ k ∈ Finset.Ici i, D.ops k a b) c :=
  D.isDyckAlgebra.Iic_Ici_assoc i a b c

/-- Constructs a `DyckAlgebra` from an $(m + 1)$-tuple of $R$-bilinear maps satisfying
`IsDyckAlgebra`. -/
def ofIsDyckAlgebra (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (h : IsDyckAlgebra m ops) : DyckAlgebra R m A where
  ops := ops
  assoc_lt' := h.1
  zero_assoc' := h.2.1
  last_assoc' := h.2.2.1
  mid_assoc' := h.2.2.2

theorem ofIsDyckAlgebra_def (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (h : IsDyckAlgebra m ops) :
    ofIsDyckAlgebra ops h = ⟨ops, h.1, h.2.1, h.2.2.1, h.2.2.2⟩ :=
  rfl

@[simp, grind =]
theorem ofIsDyckAlgebra_ops (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (h : IsDyckAlgebra m ops) :
    (ofIsDyckAlgebra ops h).ops = ops :=
  rfl

@[grind =]
theorem ofIsDyckAlgebra_ops_apply (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (h : IsDyckAlgebra m ops) (i : Fin (m + 1)) (a b : A) :
    (ofIsDyckAlgebra ops h).ops i a b = ops i a b :=
  rfl

/-- Trivial $\mathrm{Dyck}^m$-algebra structure on $A$ with all operations equal to $0$. -/
instance instZero : Zero (DyckAlgebra R m A) where
  zero := ofIsDyckAlgebra 0 (isDyckAlgebra_zero_ops m)

/-- Default inhabited instance on `DyckAlgebra R m A` given by the zero structure. -/
instance instInhabited : Inhabited (DyckAlgebra R m A) where
  default := 0

@[simp, grind =]
theorem zero_ops : (0 : DyckAlgebra R m A).ops = 0 :=
  rfl

@[grind =]
theorem zero_ops_apply (i : Fin (m + 1)) (a b : A) :
    (0 : DyckAlgebra R m A).ops i a b = 0 :=
  rfl

/-- Scalar action of $R$ on `DyckAlgebra R m A` scaling all $m + 1$ bilinear operations by
$r \in R$. -/
instance instMulAction : MulAction R (DyckAlgebra R m A) where
  smul r D := ofIsDyckAlgebra (r • D.ops) (D.isDyckAlgebra.smul r)
  one_smul D := DyckAlgebra.ext (one_smul R D.ops)
  mul_smul r s D := DyckAlgebra.ext (mul_smul r s D.ops)

@[simp, grind =]
theorem smul_ops (r : R) (D : DyckAlgebra R m A) :
    (r • D).ops = r • D.ops :=
  rfl

@[grind =]
theorem smul_ops_apply (r : R) (D : DyckAlgebra R m A) (i : Fin (m + 1)) (a b : A) :
    (r • D).ops i a b = r • D.ops i a b :=
  rfl

end DyckAlgebra

/-- Predicate asserting that an $R$-linear map $f : A \to_R B$ intertwines two families of
$(m + 1)$ bilinear operations `ops₁` and `ops₂`. -/
def IsDyckHom {m : ℕ} (ops₁ : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (ops₂ : Fin (m + 1) → B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) : Prop :=
  ∀ (i : Fin (m + 1)) (a b : A), f (ops₁ i a b) = ops₂ i (f a) (f b)

theorem isDyckHom_def {m : ℕ} (ops₁ : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (ops₂ : Fin (m + 1) → B →ₗ[R] B →ₗ[R] B) (f : A →ₗ[R] B) :
    IsDyckHom ops₁ ops₂ f =
      ∀ (i : Fin (m + 1)) (a b : A), f (ops₁ i a b) = ops₂ i (f a) (f b) :=
  rfl

@[simp, grind =]
lemma isDyckHom_iff {m : ℕ} {ops₁ : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A}
    {ops₂ : Fin (m + 1) → B →ₗ[R] B →ₗ[R] B} {f : A →ₗ[R] B} :
    IsDyckHom ops₁ ops₂ f ↔
      ∀ (i : Fin (m + 1)) (a b : A), f (ops₁ i a b) = ops₂ i (f a) (f b) :=
  Iff.rfl

/-- The zero $R$-linear map satisfies `IsDyckHom` between any two $(m + 1)$-operation families. -/
theorem isDyckHom_zero {m : ℕ} (ops₁ : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A)
    (ops₂ : Fin (m + 1) → B →ₗ[R] B →ₗ[R] B) :
    IsDyckHom ops₁ ops₂ (0 : A →ₗ[R] B) :=
  fun i _ _ ↦ ((ops₂ i).map_zero₂ 0).symm

/-- The identity $R$-linear map satisfies `IsDyckHom` for any $(m + 1)$-operation family. -/
theorem isDyckHom_id {m : ℕ} (ops : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A) :
    IsDyckHom ops ops (LinearMap.id : A →ₗ[R] A) :=
  fun _ _ _ ↦ rfl

/-- Composition of $R$-linear maps preserves `IsDyckHom`. -/
theorem IsDyckHom.comp {m : ℕ} {ops₁ : Fin (m + 1) → A →ₗ[R] A →ₗ[R] A}
    {ops₂ : Fin (m + 1) → B →ₗ[R] B →ₗ[R] B} {ops₃ : Fin (m + 1) → C →ₗ[R] C →ₗ[R] C}
    {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsDyckHom ops₂ ops₃ g) (hf : IsDyckHom ops₁ ops₂ f) :
    IsDyckHom ops₁ ops₃ (g.comp f) :=
  fun i a b ↦ by rw [LinearMap.comp_apply, hf i a b, hg i (f a) (f b)]; rfl

/-- Bundled $R$-linear homomorphism between $\mathrm{Dyck}^m$-algebras $D_1$ on $A$ and $D_2$ on
$B$, intertwining each of the $m + 1$ bilinear operations $\ast_i$. -/
structure DyckHom {m : ℕ} (D₁ : DyckAlgebra R m A) (D₂ : DyckAlgebra R m B)
    extends A →ₗ[R] B where
  /-- Compatibility with each operation $\ast_i$ for $i \in \{0, \ldots, m\}$. -/
  map_ops' : ∀ (i : Fin (m + 1)) (a b : A), toFun (D₁.ops i a b) = D₂.ops i (toFun a) (toFun b)

namespace DyckHom

variable {m : ℕ} {D₁ : DyckAlgebra R m A} {D₂ : DyckAlgebra R m B} {D₃ : DyckAlgebra R m C}

attribute [coe] DyckHom.toLinearMap

/-- Function-like coercion from `DyckHom D₁ D₂` to functions $A \to B$. -/
instance instFunLike : FunLike (DyckHom D₁ D₂) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨fₗ, _⟩
    rcases g with ⟨gₗ, _⟩
    obtain rfl : fₗ = gₗ := DFunLike.coe_injective h
    rfl

/-- $R$-linear map class instance on `DyckHom D₁ D₂`. -/
instance instLinearMapClass : LinearMapClass (DyckHom D₁ D₂) R A B where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Coercion from `DyckHom D₁ D₂` to $R$-linear maps `A →ₗ[R] B`. -/
instance instCoeOut : CoeOut (DyckHom D₁ D₂) (A →ₗ[R] B) where
  coe := DyckHom.toLinearMap

/-- Two $\mathrm{Dyck}^m$-algebra homomorphisms are equal if they agree at every element of $A$. -/
@[ext]
theorem ext {f g : DyckHom D₁ D₂} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp, norm_cast]
theorem coe_toLinearMap (f : DyckHom D₁ D₂) : ⇑f.toLinearMap = f :=
  rfl

theorem toLinearMap_apply (f : DyckHom D₁ D₂) (a : A) : f.toLinearMap a = f a :=
  rfl

@[simp, grind =]
theorem mk_apply (f : A →ₗ[R] B)
    (hops : ∀ (i : Fin (m + 1)) (a b : A), f (D₁.ops i a b) = D₂.ops i (f a) (f b)) (a : A) :
    (DyckHom.mk f hops) a = f a :=
  rfl

@[simp, grind =]
theorem map_ops (f : DyckHom D₁ D₂) (i : Fin (m + 1)) (a b : A) :
    f (D₁.ops i a b) = D₂.ops i (f a) (f b) :=
  f.map_ops' i a b

/-- The underlying $R$-linear map of a `DyckHom` satisfies `IsDyckHom`. -/
theorem isDyckHom (f : DyckHom D₁ D₂) :
    IsDyckHom D₁.ops D₂.ops f.toLinearMap :=
  f.map_ops

/-- Bundles an $R$-linear map satisfying `IsDyckHom` as a `DyckHom`. -/
def ofIsDyckHom (f : A →ₗ[R] B) (hf : IsDyckHom D₁.ops D₂.ops f) : DyckHom D₁ D₂ where
  toLinearMap := f
  map_ops' := hf

theorem ofIsDyckHom_def (f : A →ₗ[R] B) (hf : IsDyckHom D₁.ops D₂.ops f) :
    ofIsDyckHom (D₁ := D₁) (D₂ := D₂) f hf = ⟨f, hf⟩ :=
  rfl

@[simp, grind =]
theorem ofIsDyckHom_apply (f : A →ₗ[R] B) (hf : IsDyckHom D₁.ops D₂.ops f) (a : A) :
    ofIsDyckHom (D₁ := D₁) (D₂ := D₂) f hf a = f a :=
  rfl

@[simp, grind =]
theorem toLinearMap_ofIsDyckHom (f : A →ₗ[R] B) (hf : IsDyckHom D₁.ops D₂.ops f) :
    (ofIsDyckHom (D₁ := D₁) (D₂ := D₂) f hf).toLinearMap = f :=
  rfl

/-- Zero $\mathrm{Dyck}^m$-algebra homomorphism sending every element to $0$. -/
instance instZero : Zero (DyckHom D₁ D₂) where
  zero := ofIsDyckHom 0 (isDyckHom_zero D₁.ops D₂.ops)

/-- Default inhabited instance on `DyckHom D₁ D₂` given by the zero morphism. -/
instance instInhabited : Inhabited (DyckHom D₁ D₂) where
  default := 0

@[simp, grind =]
theorem zero_apply (a : A) : (0 : DyckHom D₁ D₂) a = 0 :=
  rfl

@[simp, grind =]
theorem toLinearMap_zero : (0 : DyckHom D₁ D₂).toLinearMap = 0 :=
  rfl

variable (D₁) in
/-- Identity $\mathrm{Dyck}^m$-algebra homomorphism on $D_1$. -/
def id : DyckHom D₁ D₁ :=
  ofIsDyckHom LinearMap.id (isDyckHom_id D₁.ops)

theorem id_def :
    id D₁ = ofIsDyckHom LinearMap.id (isDyckHom_id D₁.ops) :=
  rfl

@[simp, grind =]
theorem id_apply (a : A) : id D₁ a = a :=
  rfl

@[simp, grind =]
theorem toLinearMap_id : (id D₁).toLinearMap = LinearMap.id :=
  rfl

/-- Composition of $\mathrm{Dyck}^m$-algebra homomorphisms. -/
def comp (g : DyckHom D₂ D₃) (f : DyckHom D₁ D₂) : DyckHom D₁ D₃ :=
  ofIsDyckHom (g.toLinearMap.comp f.toLinearMap) (g.isDyckHom.comp f.isDyckHom)

theorem comp_def (g : DyckHom D₂ D₃) (f : DyckHom D₁ D₂) :
    g.comp f = ofIsDyckHom (g.toLinearMap.comp f.toLinearMap) (g.isDyckHom.comp f.isDyckHom) :=
  rfl

@[simp, grind =]
theorem comp_apply (g : DyckHom D₂ D₃) (f : DyckHom D₁ D₂) (a : A) :
    g.comp f a = g (f a) :=
  rfl

@[simp, grind =]
theorem toLinearMap_comp (g : DyckHom D₂ D₃) (f : DyckHom D₁ D₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- Associativity of composition of $\mathrm{Dyck}^m$-algebra homomorphisms. -/
theorem comp_assoc {E : Type*} [AddCommMonoid E] [Module R E] {D₄ : DyckAlgebra R m E}
    (h : DyckHom D₃ D₄) (g : DyckHom D₂ D₃) (f : DyckHom D₁ D₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

@[simp, grind =]
theorem id_comp (f : DyckHom D₁ D₂) : (id D₂).comp f = f :=
  ext fun _ ↦ rfl

@[simp, grind =]
theorem comp_id (f : DyckHom D₁ D₂) : f.comp (id D₁) = f :=
  ext fun _ ↦ rfl

end DyckHom

/-! ### 2. Total multiplication and splitting of associativity -/

namespace DyckAlgebra

variable {m : ℕ}

/-- The total multiplication $a \ast b = \sum_{i=0}^m a \ast_i b$ of a $\mathrm{Dyck}^m$-algebra
$D$ as an $R$-bilinear map on $A$. -/
def totalMul (D : DyckAlgebra R m A) : A →ₗ[R] A →ₗ[R] A :=
  ∑ i : Fin (m + 1), D.ops i

theorem totalMul_def (D : DyckAlgebra R m A) :
    D.totalMul = ∑ i : Fin (m + 1), D.ops i :=
  rfl

@[simp, grind =]
theorem totalMul_apply (D : DyckAlgebra R m A) (a b : A) :
    D.totalMul a b = ∑ i : Fin (m + 1), D.ops i a b :=
  sum_bilin_apply Finset.univ D.ops a b

/-- The total multiplication of the zero $\mathrm{Dyck}^m$-algebra structure is zero. -/
@[simp, grind =]
theorem zero_totalMul : (0 : DyckAlgebra R m A).totalMul = 0 := by
  simp only [totalMul_def, zero_ops, Pi.zero_apply, Finset.sum_const_zero]

/-- Scaling a $\mathrm{Dyck}^m$-algebra by $r \in R$ scales its total multiplication pointwise by
$r$. -/
@[grind =]
theorem smul_totalMul_apply (r : R) (D : DyckAlgebra R m A) (a b : A) :
    (r • D).totalMul a b = r • D.totalMul a b := by
  simp only [totalMul_apply, smul_ops, Pi.smul_apply, LinearMap.smul_apply, smul_sum_eq]

/-- Splitting of associativity (López–Préville-Ratelle–Ronco): for every $m \in \mathbb{N}$ and
every $\mathrm{Dyck}^m$-algebra $D$ over a commutative semiring $R$, the total multiplication
$a \ast b = \sum_{i=0}^m a \ast_i b$ is associative. -/
theorem totalMul_assoc (D : DyckAlgebra R m A) (a b c : A) :
    D.totalMul a (D.totalMul b c) = D.totalMul (D.totalMul a b) c := by
  have hsplit_left : ∀ i : Fin (m + 1),
      D.ops i a (∑ j : Fin (m + 1), D.ops j b c) =
        D.ops i a (∑ j ∈ Finset.Iic i, D.ops j b c) +
          ∑ j ∈ Finset.Ioi i, D.ops i a (D.ops j b c) := by
    intro i
    have hdisj : Disjoint (Finset.Iic i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        not_lt_of_ge (Finset.mem_Iic.mp h₁) (Finset.mem_Ioi.mp h₂)
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.disjUnion (Finset.Iic i) (Finset.Ioi i) hdisj := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_Iic, Finset.mem_Ioi, true_iff]
      exact le_or_gt j i
    conv_lhs => rw [huniv, Finset.sum_disjUnion]
    rw [map_add, map_sum (D.ops i a) _ (Finset.Ioi i)]
  have hsplit_right : ∀ j : Fin (m + 1),
      D.ops j (∑ i : Fin (m + 1), D.ops i a b) c =
        D.ops j (∑ i ∈ Finset.Ici j, D.ops i a b) c +
          ∑ i ∈ Finset.Iio j, D.ops j (D.ops i a b) c := by
    intro j
    have hdisj : Disjoint (Finset.Ici j) (Finset.Iio j) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        not_lt_of_ge (Finset.mem_Ici.mp h₁) (Finset.mem_Iio.mp h₂)
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.disjUnion (Finset.Ici j) (Finset.Iio j) hdisj := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_Ici, Finset.mem_Iio, true_iff]
      exact le_or_gt j i
    conv_lhs => rw [huniv, Finset.sum_disjUnion]
    rw [LinearMap.map_add₂, LinearMap.map_sum₂ (D.ops j) (Finset.Iio j)]
  simp only [totalMul_apply]
  have hlt_swap :
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, D.ops i a (D.ops j b c)) =
        ∑ j : Fin (m + 1), ∑ i ∈ Finset.Iio j, D.ops j (D.ops i a b) c := by
    calc
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, D.ops i a (D.ops j b c))
          = ∑ i : Fin (m + 1), ∑ j ∈ Finset.Ioi i, D.ops j (D.ops i a b) c := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            exact D.assoc_lt (Finset.mem_Ioi.mp hj) a b c
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (if i < j then D.ops j (D.ops i a b) c else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j
            simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
      _ = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
            (if i < j then D.ops j (D.ops i a b) c else 0) := Finset.sum_comm
      _ = ∑ j : Fin (m + 1), ∑ i ∈ Finset.Iio j, D.ops j (D.ops i a b) c := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  calc
    (∑ i : Fin (m + 1), D.ops i a (∑ j : Fin (m + 1), D.ops j b c))
        = ∑ i : Fin (m + 1), (D.ops i a (∑ j ∈ Finset.Iic i, D.ops j b c) +
            ∑ j ∈ Finset.Ioi i, D.ops i a (D.ops j b c)) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit_left i
    _ = (∑ i : Fin (m + 1), D.ops i (∑ k ∈ Finset.Ici i, D.ops k a b) c) +
          ∑ j : Fin (m + 1), ∑ i ∈ Finset.Iio j, D.ops j (D.ops i a b) c := by
          rw [Finset.sum_add_distrib, hlt_swap]
          exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ D.Iic_Ici_assoc i a b c)
    _ = ∑ j : Fin (m + 1), (D.ops j (∑ i ∈ Finset.Ici j, D.ops i a b) c +
          ∑ i ∈ Finset.Iio j, D.ops j (D.ops i a b) c) :=
          Finset.sum_add_distrib.symm
    _ = ∑ j : Fin (m + 1), D.ops j (∑ i : Fin (m + 1), D.ops i a b) c :=
          Finset.sum_congr rfl fun j _ ↦ (hsplit_right j).symm

/-- Type wrapper equipping an $R$-module $A$ with the associative non-unital semiring (or ring)
structure induced by `D.totalMul` for a $\mathrm{Dyck}^m$-algebra $D$. -/
@[ext]
structure Assoc (D : DyckAlgebra R m A) where
  /-- Wraps an element of $A$ into `D.Assoc`. -/
  ofAssoc ::
  /-- Extracts the underlying element of $A$ from `D.Assoc`. -/
  val : A

namespace Assoc

variable {D : DyckAlgebra R m A}

@[simp, grind =]
theorem ofAssoc_val (x : D.Assoc) : ofAssoc x.val = x :=
  rfl

/-- Injectivity of `Assoc.val`. -/
theorem val_injective : Function.Injective (val : D.Assoc → A) :=
  fun _ _ ↦ Assoc.ext

/-- Zero element of `D.Assoc`. -/
instance instZero : Zero D.Assoc := ⟨⟨0⟩⟩

/-- Inhabited instance on `D.Assoc` given by zero. -/
instance instInhabited : Inhabited D.Assoc := ⟨0⟩

/-- Addition on `D.Assoc` inherited from $A$. -/
instance instAdd : Add D.Assoc := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Scalar multiplication on `D.Assoc` inherited from $A$. -/
instance instSMul {S : Type*} [SMul S A] : SMul S D.Assoc := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Multiplication on `D.Assoc` given by the total $\mathrm{Dyck}^m$ product `D.totalMul`. -/
instance instMul : Mul D.Assoc := ⟨fun x y ↦ ⟨D.totalMul x.val y.val⟩⟩

@[simp, grind =]
theorem zero_val : (0 : D.Assoc).val = 0 :=
  rfl

@[simp, grind =]
theorem add_val (x y : D.Assoc) : (x + y).val = x.val + y.val :=
  rfl

@[simp, grind =]
theorem smul_val {S : Type*} [SMul S A] (s : S) (x : D.Assoc) : (s • x).val = s • x.val :=
  rfl

@[simp, grind =]
theorem mul_val (x y : D.Assoc) : (x * y).val = D.totalMul x.val y.val :=
  rfl

/-- Additive commutative monoid structure on `D.Assoc`. -/
instance instAddCommMonoid : AddCommMonoid D.Assoc :=
  val_injective.addCommMonoid val rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Associative non-unital semiring structure on `D.Assoc` with product
$\sum_{i=0}^m x \ast_i y$. -/
instance instNonUnitalSemiring : NonUnitalSemiring D.Assoc where
  __ := instAddCommMonoid
  mul := (· * ·)
  left_distrib x y z := Assoc.ext (map_add (D.totalMul x.val) y.val z.val)
  right_distrib x y z := Assoc.ext (D.totalMul.map_add₂ x.val y.val z.val)
  zero_mul x := Assoc.ext (D.totalMul.map_zero₂ x.val)
  mul_zero x := Assoc.ext (map_zero (D.totalMul x.val))
  mul_assoc x y z := Assoc.ext (D.totalMul_assoc x.val y.val z.val).symm

/-- $R$-module structure on `D.Assoc` inherited from $A$. -/
instance instModule : Module R D.Assoc where
  one_smul x := Assoc.ext (one_smul R x.val)
  mul_smul r s x := Assoc.ext (mul_smul r s x.val)
  smul_zero r := Assoc.ext (smul_zero r)
  smul_add r x y := Assoc.ext (smul_add r x.val y.val)
  add_smul r s x := Assoc.ext (add_smul r s x.val)
  zero_smul x := Assoc.ext (zero_smul R x.val)

/-- Left scalar compatibility `(r • x) * y = r • (x * y)` on `D.Assoc`. -/
instance instIsScalarTower : IsScalarTower R D.Assoc D.Assoc where
  smul_assoc r x y := Assoc.ext (D.totalMul.map_smul₂ r x.val y.val)

/-- Right scalar compatibility `r • (x * y) = x * (r • y)` on `D.Assoc`. -/
instance instSMulCommClass : SMulCommClass R D.Assoc D.Assoc where
  smul_comm r x y := Assoc.ext ((D.totalMul x.val).map_smul r y.val).symm

end Assoc

end DyckAlgebra

namespace DyckHom

variable {m : ℕ} {D₁ : DyckAlgebra R m A} {D₂ : DyckAlgebra R m B}

/-- Every $\mathrm{Dyck}^m$-algebra homomorphism preserves the total associative multiplication
`totalMul`. -/
@[grind =]
theorem map_totalMul (f : DyckHom D₁ D₂) (a b : A) :
    f (D₁.totalMul a b) = D₂.totalMul (f a) (f b) := by
  simp only [DyckAlgebra.totalMul_apply, map_sum, map_ops]

/-- Bundled non-unital ring homomorphism `D₁.Assoc →ₙ+* D₂.Assoc` induced by a `DyckHom`. -/
def toAssocMulHom (f : DyckHom D₁ D₂) : D₁.Assoc →ₙ+* D₂.Assoc where
  toFun x := ⟨f x.val⟩
  map_mul' x y := DyckAlgebra.Assoc.ext (f.map_totalMul x.val y.val)
  map_zero' := DyckAlgebra.Assoc.ext (map_zero f)
  map_add' x y := DyckAlgebra.Assoc.ext (map_add f x.val y.val)

theorem toAssocMulHom_def (f : DyckHom D₁ D₂) :
    f.toAssocMulHom =
      ⟨⟨fun x ↦ ⟨f x.val⟩, fun x y ↦ DyckAlgebra.Assoc.ext (f.map_totalMul x.val y.val)⟩,
        DyckAlgebra.Assoc.ext (map_zero f),
        fun x y ↦ DyckAlgebra.Assoc.ext (map_add f x.val y.val)⟩ :=
  rfl

@[simp, grind =]
theorem toAssocMulHom_val (f : DyckHom D₁ D₂) (x : D₁.Assoc) :
    (f.toAssocMulHom x).val = f x.val :=
  rfl

end DyckHom

end DyckSemiring

section DyckAssocRing

variable {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]

namespace DyckAlgebra.Assoc

variable {m : ℕ} {D : DyckAlgebra R m A}

/-- Negation on `D.Assoc` inherited from an additive commutative group $A$. -/
instance instNeg : Neg D.Assoc := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `D.Assoc` inherited from an additive commutative group $A$. -/
instance instSub : Sub D.Assoc := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp, grind =]
theorem neg_val (x : D.Assoc) : (-x).val = -x.val :=
  rfl

@[simp, grind =]
theorem sub_val (x y : D.Assoc) : (x - y).val = x.val - y.val :=
  rfl

/-- Additive commutative group structure on `D.Assoc` when $A$ is an additive commutative group. -/
instance instAddCommGroup : AddCommGroup D.Assoc :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Associative non-unital ring structure on `D.Assoc` when $A$ is an additive commutative group. -/
instance instNonUnitalRing : NonUnitalRing D.Assoc where
  __ := instAddCommGroup
  __ := instNonUnitalSemiring

end DyckAlgebra.Assoc

end DyckAssocRing

/-! ### 3. Low-degree equivalences: $m = 0$ associative algebras and $m = 1$ dendriform algebras -/

section LowDegreeEquivalences

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- A single bilinear operation `ops : Fin 1 → A →ₗ[R] A →ₗ[R] A` defines a
$\mathrm{Dyck}^0$-algebra if and only if `ops 0` is associative. -/
theorem isDyckAlgebra_zero_iff {ops : Fin 1 → A →ₗ[R] A →ₗ[R] A} :
    IsDyckAlgebra 0 ops ↔ ∀ a b c : A, ops 0 a (ops 0 b c) = ops 0 (ops 0 a b) c := by
  rw [isDyckAlgebra_iff]
  constructor
  · intro h a b c
    have h₀ : ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin 1, ops i a b) c := h.2.1 a b c
    rwa [Fin.sum_univ_one] at h₀
  · intro hassoc
    refine ⟨fun i j hij ↦ by rw [Fin.eq_zero i, Fin.eq_zero j] at hij; exact (lt_irrefl 0 hij).elim,
      fun a b c ↦ ?_, fun a b c ↦ ?_,
      fun i hi₀ _ ↦ by rw [Fin.eq_zero i] at hi₀; exact (lt_irrefl 0 hi₀).elim⟩
    · change ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin 1, ops i a b) c
      rw [Fin.sum_univ_one]
      exact hassoc a b c
    · change ops 0 a (∑ i : Fin 1, ops i b c) = ops 0 (ops 0 a b) c
      rw [Fin.sum_univ_one]
      exact hassoc a b c

/-- A pair of bilinear operations `ops : Fin 2 → A →ₗ[R] A →ₗ[R] A` defines a
$\mathrm{Dyck}^1$-algebra if and only if `(ops 1, ops 0)` is a Loday dendriform pair
$(\prec, \succ) = (\ast_1, \ast_0)$. -/
theorem isDyckAlgebra_one_iff {ops : Fin 2 → A →ₗ[R] A →ₗ[R] A} :
    IsDyckAlgebra 1 ops ↔ IsDendriformPair (ops 1) (ops 0) := by
  rw [isDyckAlgebra_iff, isDendriformPair_iff]
  constructor
  · rintro ⟨hlt, h₀, h₁, _⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have hlast : ops 1 a (∑ i : Fin 2, ops i b c) = ops 1 (ops 1 a b) c := h₁ a b c
      rw [Fin.sum_univ_two, add_comm (ops 0 b c) (ops 1 b c)] at hlast
      exact hlast.symm
    · exact (hlt 0 1 (by decide) a b c).symm
    · have hzero : ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin 2, ops i a b) c := h₀ a b c
      rwa [Fin.sum_univ_two, add_comm (ops 0 a b) (ops 1 a b)] at hzero
  · rintro ⟨hprec_prec, hprec_succ, hsucc_succ⟩
    refine ⟨fun i j hij a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun i hi₀ hi₁ ↦ ?_⟩
    · match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (lt_irrefl (0 : Fin 2) hij).elim
      | ⟨0, _⟩, ⟨1, _⟩ => exact (hprec_succ a b c).symm
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change (1 : ℕ) < 0 at hij
        omega
      | ⟨1, _⟩, ⟨1, _⟩ => exact (lt_irrefl (1 : Fin 2) hij).elim
    · change ops 0 a (ops 0 b c) = ops 0 (∑ i : Fin 2, ops i a b) c
      rw [Fin.sum_univ_two, add_comm (ops 0 a b) (ops 1 a b)]
      exact hsucc_succ a b c
    · change ops 1 a (∑ k : Fin 2, ops k b c) = ops 1 (ops 1 a b) c
      rw [Fin.sum_univ_two, add_comm (ops 0 b c) (ops 1 b c)]
      exact (hprec_prec a b c).symm
    · match i with
      | ⟨0, _⟩ => exact (lt_irrefl (0 : Fin 2) hi₀).elim
      | ⟨1, _⟩ => exact (lt_irrefl (1 : Fin 2) hi₁).elim

namespace DyckAlgebra

/-- Canonical equivalence between $\mathrm{Dyck}^0$-algebras on $A$ and associative $R$-bilinear
multiplications on $A$. -/
def zeroEquivAssoc :
    DyckAlgebra R 0 A ≃
      { mul : A →ₗ[R] A →ₗ[R] A // ∀ a b c : A, mul a (mul b c) = mul (mul a b) c } where
  toFun D := ⟨D.ops 0, isDyckAlgebra_zero_iff.mp D.isDyckAlgebra⟩
  invFun m := ofIsDyckAlgebra (fun _ ↦ m.1) (isDyckAlgebra_zero_iff.mpr m.2)
  left_inv D := by
    ext i a b
    rw [Fin.eq_zero i]
    rfl
  right_inv _ := rfl

theorem zeroEquivAssoc_def :
    (zeroEquivAssoc : DyckAlgebra R 0 A ≃
        { mul : A →ₗ[R] A →ₗ[R] A // ∀ a b c : A, mul a (mul b c) = mul (mul a b) c }) =
      ⟨fun D ↦ ⟨D.ops 0, isDyckAlgebra_zero_iff.mp D.isDyckAlgebra⟩,
        fun m ↦ ofIsDyckAlgebra (fun _ ↦ m.1) (isDyckAlgebra_zero_iff.mpr m.2),
        fun D ↦ by ext i a b; rw [Fin.eq_zero i]; rfl,
        fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
theorem zeroEquivAssoc_apply_coe (D : DyckAlgebra R 0 A) :
    (zeroEquivAssoc D : A →ₗ[R] A →ₗ[R] A) = D.ops 0 :=
  rfl

@[simp, grind =]
theorem zeroEquivAssoc_symm_ops_apply
    (m : { mul : A →ₗ[R] A →ₗ[R] A // ∀ a b c : A, mul a (mul b c) = mul (mul a b) c })
    (i : Fin 1) (a b : A) :
    (zeroEquivAssoc.symm m).ops i a b = m.1 a b :=
  rfl

/-- For $m = 0$, the total multiplication of a $\mathrm{Dyck}^0$-algebra $D$ coincides with its
unique operation `D.ops 0`. -/
@[simp, grind =]
theorem zero_totalMul_eq_ops_zero (D : DyckAlgebra R 0 A) :
    D.totalMul = D.ops 0 := by
  ext a b
  rw [totalMul_apply]
  exact Fin.sum_univ_one fun i : Fin 1 ↦ D.ops i a b

end DyckAlgebra

end LowDegreeEquivalences

namespace DyckAlgebra

/-- Canonical $\mathrm{Dyck}^0$-algebra structure on any non-unital associative $R$-algebra $B$. -/
def ofNonUnitalSemiring (R B : Type*) [CommSemiring R] [NonUnitalSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] : DyckAlgebra R 0 B :=
  zeroEquivAssoc.symm ⟨LinearMap.mul R B, fun a b c ↦ (mul_assoc a b c).symm⟩

theorem ofNonUnitalSemiring_def (R B : Type*) [CommSemiring R] [NonUnitalSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] :
    ofNonUnitalSemiring R B =
      zeroEquivAssoc.symm ⟨LinearMap.mul R B, fun a b c ↦ (mul_assoc a b c).symm⟩ :=
  rfl

@[simp, grind =]
theorem ofNonUnitalSemiring_ops_apply {R B : Type*} [CommSemiring R] [NonUnitalSemiring B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (i : Fin 1) (a b : B) :
    (ofNonUnitalSemiring R B).ops i a b = a * b :=
  rfl

@[grind =]
theorem ofNonUnitalSemiring_totalMul_apply {R B : Type*} [CommSemiring R] [NonUnitalSemiring B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (a b : B) :
    (ofNonUnitalSemiring R B).totalMul a b = a * b := by
  simp only [zero_totalMul_eq_ops_zero, ofNonUnitalSemiring_ops_apply]

end DyckAlgebra

section OneEquivDendriform

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

namespace DyckAlgebra

/-- Canonical equivalence between $\mathrm{Dyck}^1$-algebras on $A$ and Loday's dendriform algebras
on $A$, identifying $(\prec, \succ)$ with $(\ast_1, \ast_0)$. -/
def oneEquivDendriform : DyckAlgebra R 1 A ≃ DendriformAlgebra R A where
  toFun D := DendriformAlgebra.ofIsDendriformPair (D.ops 1) (D.ops 0)
    (isDyckAlgebra_one_iff.mp D.isDyckAlgebra)
  invFun D := ofIsDyckAlgebra (fun i ↦ if i = 0 then D.succ else D.prec)
    (isDyckAlgebra_one_iff.mpr D.isDendriformPair)
  left_inv D := by
    ext i a b
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv D := DendriformAlgebra.ext (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

theorem oneEquivDendriform_def :
    (oneEquivDendriform : DyckAlgebra R 1 A ≃ DendriformAlgebra R A) =
      ⟨fun D ↦ DendriformAlgebra.ofIsDendriformPair (D.ops 1) (D.ops 0)
          (isDyckAlgebra_one_iff.mp D.isDyckAlgebra),
        fun D ↦ ofIsDyckAlgebra (fun i ↦ if i = 0 then D.succ else D.prec)
          (isDyckAlgebra_one_iff.mpr D.isDendriformPair),
        fun D ↦ by ext i a b; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl,
        fun D ↦ DendriformAlgebra.ext (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩ :=
  rfl

@[simp, grind =]
theorem oneEquivDendriform_prec (D : DyckAlgebra R 1 A) :
    (oneEquivDendriform D).prec = D.ops 1 :=
  rfl

@[simp, grind =]
theorem oneEquivDendriform_succ (D : DyckAlgebra R 1 A) :
    (oneEquivDendriform D).succ = D.ops 0 :=
  rfl

@[grind =]
theorem oneEquivDendriform_prec_apply (D : DyckAlgebra R 1 A) (a b : A) :
    (oneEquivDendriform D).prec a b = D.ops 1 a b :=
  rfl

@[grind =]
theorem oneEquivDendriform_succ_apply (D : DyckAlgebra R 1 A) (a b : A) :
    (oneEquivDendriform D).succ a b = D.ops 0 a b :=
  rfl

@[simp, grind =]
theorem oneEquivDendriform_symm_ops_zero (D : DendriformAlgebra R A) :
    (oneEquivDendriform.symm D).ops 0 = D.succ :=
  rfl

@[simp, grind =]
theorem oneEquivDendriform_symm_ops_one (D : DendriformAlgebra R A) :
    (oneEquivDendriform.symm D).ops 1 = D.prec :=
  rfl

@[grind =]
theorem oneEquivDendriform_symm_ops_zero_apply (D : DendriformAlgebra R A) (a b : A) :
    (oneEquivDendriform.symm D).ops 0 a b = D.succ a b :=
  rfl

@[grind =]
theorem oneEquivDendriform_symm_ops_one_apply (D : DendriformAlgebra R A) (a b : A) :
    (oneEquivDendriform.symm D).ops 1 a b = D.prec a b :=
  rfl

/-- Compatibility of `oneEquivDendriform` with total associative multiplications:
`(oneEquivDendriform D).totalMul = D.totalMul`. -/
@[simp, grind =]
theorem oneEquivDendriform_totalMul (D : DyckAlgebra R 1 A) :
    (oneEquivDendriform D).totalMul = D.totalMul := by
  ext a b
  rw [DendriformAlgebra.totalMul_apply, oneEquivDendriform_prec, oneEquivDendriform_succ,
    totalMul_apply, Fin.sum_univ_two fun i : Fin 2 ↦ D.ops i a b, add_comm]

/-- Compatibility of `oneEquivDendriform.symm` with total associative multiplications. -/
@[simp, grind =]
theorem oneEquivDendriform_symm_totalMul (D : DendriformAlgebra R A) :
    (oneEquivDendriform.symm D).totalMul = D.totalMul := by
  rw [← oneEquivDendriform_totalMul (oneEquivDendriform.symm D), Equiv.apply_symm_apply]

end DyckAlgebra

end OneEquivDendriform

/-! ### 4. Nontrivial realizations and negative benchmark witnesses -/

namespace Prod

section CommRing

variable (R : Type*) [CommRing R]

/-- Nontrivial $\mathrm{Dyck}^1$-algebra structure on $R \times R$ over a commutative ring $R$,
induced from `Prod.fstProjDendriformAlgebra R` via `DyckAlgebra.oneEquivDendriform.symm`, with
$x \ast_0 y = (x_1 y_1, 0)$ and $x \ast_1 y = (0, -x_2 y_2)$. -/
def fstProjDyckAlgebra : DyckAlgebra R 1 (R × R) :=
  DyckAlgebra.oneEquivDendriform.symm (Prod.fstProjDendriformAlgebra R)

theorem fstProjDyckAlgebra_def :
    fstProjDyckAlgebra R =
      DyckAlgebra.oneEquivDendriform.symm (Prod.fstProjDendriformAlgebra R) :=
  rfl

@[simp, grind =]
theorem fstProjDyckAlgebra_ops_zero_apply (x y : R × R) :
    (fstProjDyckAlgebra R).ops 0 x y = (x.1 * y.1, 0) :=
  rfl

@[simp, grind =]
theorem fstProjDyckAlgebra_ops_one_apply (x y : R × R) :
    (fstProjDyckAlgebra R).ops 1 x y = (0, -(x.2 * y.2)) :=
  rfl

/-- Over any nontrivial commutative ring $R$, the two operations $\ast_0$ and $\ast_1$ of
`Prod.fstProjDyckAlgebra R` are distinct. -/
theorem fstProjDyckAlgebra_ops_zero_ne_ops_one [Nontrivial R] :
    (fstProjDyckAlgebra R).ops 0 ≠ (fstProjDyckAlgebra R).ops 1 := by
  intro h
  have h1 := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (1, 0) (1, 0)).1) h
  simp only [fstProjDyckAlgebra_ops_zero_apply, fstProjDyckAlgebra_ops_one_apply, mul_one] at h1
  exact one_ne_zero h1

end CommRing

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Coordinate-splitting left dendriform operation $x \prec y = (0, x_2 y_2)$ on $R \times R$ over
any commutative semiring $R$. -/
def coordSplitPrec : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ ((0 : R), x.2 * y.2))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem coordSplitPrec_def :
    coordSplitPrec R =
      LinearMap.mk₂ R (fun x y : R × R ↦ ((0 : R), x.2 * y.2))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

@[simp, grind =]
theorem coordSplitPrec_apply (x y : R × R) :
    coordSplitPrec R x y = (0, x.2 * y.2) :=
  rfl

/-- Coordinate-splitting right dendriform operation $x \succ y = (x_1 y_1, 0)$ on $R \times R$ over
any commutative semiring $R$. -/
def coordSplitSucc : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem coordSplitSucc_def :
    coordSplitSucc R =
      LinearMap.mk₂ R (fun x y : R × R ↦ (x.1 * y.1, (0 : R)))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

@[simp, grind =]
theorem coordSplitSucc_apply (x y : R × R) :
    coordSplitSucc R x y = (x.1 * y.1, 0) :=
  rfl

/-- `(Prod.coordSplitPrec R, Prod.coordSplitSucc R)` satisfies Loday's dendriform identities over
any commutative semiring $R$. -/
theorem isDendriformPair_coordSplit :
    IsDendriformPair (coordSplitPrec R) (coordSplitSucc R) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · exact Prod.ext rfl (by simp only [coordSplitPrec_apply, coordSplitSucc_apply, Prod.snd_add,
      add_zero, mul_assoc])
  · exact Prod.ext (mul_zero x.1).symm (zero_mul z.2)
  · exact Prod.ext (by simp only [coordSplitPrec_apply, coordSplitSucc_apply, Prod.fst_add,
      zero_add, mul_assoc]) rfl

/-- Nontrivial $\mathrm{Dyck}^1$-algebra structure on $R \times R$ over any commutative semiring
$R$, with $x \ast_0 y = (x_1 y_1, 0)$ and $x \ast_1 y = (0, x_2 y_2)$ splitting coordinatewise
multiplication on $R \times R$. -/
def coordSplitDyckAlgebra : DyckAlgebra R 1 (R × R) :=
  DyckAlgebra.oneEquivDendriform.symm
    (DendriformAlgebra.ofIsDendriformPair (coordSplitPrec R) (coordSplitSucc R)
      (isDendriformPair_coordSplit R))

theorem coordSplitDyckAlgebra_def :
    coordSplitDyckAlgebra R =
      DyckAlgebra.oneEquivDendriform.symm
        (DendriformAlgebra.ofIsDendriformPair (coordSplitPrec R) (coordSplitSucc R)
          (isDendriformPair_coordSplit R)) :=
  rfl

@[simp, grind =]
theorem coordSplitDyckAlgebra_ops_zero_apply (x y : R × R) :
    (coordSplitDyckAlgebra R).ops 0 x y = (x.1 * y.1, 0) :=
  rfl

@[simp, grind =]
theorem coordSplitDyckAlgebra_ops_one_apply (x y : R × R) :
    (coordSplitDyckAlgebra R).ops 1 x y = (0, x.2 * y.2) :=
  rfl

@[grind =]
theorem coordSplitDyckAlgebra_totalMul_apply (x y : R × R) :
    (coordSplitDyckAlgebra R).totalMul x y = x * y := by
  rw [DyckAlgebra.totalMul_apply, Fin.sum_univ_two, coordSplitDyckAlgebra_ops_zero_apply,
    coordSplitDyckAlgebra_ops_one_apply]
  exact Prod.ext (add_zero (x.1 * y.1)) (zero_add (x.2 * y.2))

/-- Over any nontrivial commutative semiring $R$, the operations $\ast_0$ and $\ast_1$ of
`Prod.coordSplitDyckAlgebra R` are distinct. -/
theorem coordSplitDyckAlgebra_ops_zero_ne_ops_one [Nontrivial R] :
    (coordSplitDyckAlgebra R).ops 0 ≠ (coordSplitDyckAlgebra R).ops 1 := by
  intro h
  have h1 := congrArg (fun f : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) ↦ (f (1, 0) (1, 0)).1) h
  simp only [coordSplitDyckAlgebra_ops_zero_apply, coordSplitDyckAlgebra_ops_one_apply,
    mul_one] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative semiring $R$, $R \times R$ admits a $\mathrm{Dyck}^1$-algebra
structure whose operations $\ast_0$ and $\ast_1$ are distinct. -/
theorem exists_dyckAlgebra_one_ops_ne [Nontrivial R] :
    ∃ D : DyckAlgebra R 1 (R × R), D.ops 0 ≠ D.ops 1 :=
  ⟨coordSplitDyckAlgebra R, coordSplitDyckAlgebra_ops_zero_ne_ops_one R⟩

end CommSemiring

end Prod

section DyckBenchmarks

/-- Over any commutative semiring $R$, every $R$-bilinear operation family on the rank-$1$ module
$R$ itself automatically satisfies `IsDyckAlgebra 0`, because every $R$-bilinear map on $R$ has the
associative form $(a, b) \mapsto a (b c_0)$. -/
theorem isDyckAlgebra_zero_ring_self {R : Type*} [CommSemiring R]
    (ops : Fin 1 → R →ₗ[R] R →ₗ[R] R) :
    IsDyckAlgebra 0 ops := by
  rw [isDyckAlgebra_zero_iff]
  have heval : ∀ x y : R, ops 0 x y = x * (y * ops 0 1 1) := fun x y ↦ by
    conv_lhs => rw [← mul_one x, ← mul_one y]
    rw [← smul_eq_mul x 1, ← smul_eq_mul y 1, LinearMap.map_smul₂, map_smul,
      smul_eq_mul, smul_eq_mul]
  intro a b c
  rw [heval b c, heval a _, heval a b, heval _ c]
  rw [mul_assoc b (c * ops 0 1 1) (ops 0 1 1), mul_assoc c (ops 0 1 1) (ops 0 1 1),
    mul_assoc a (b * ops 0 1 1) (c * ops 0 1 1), mul_assoc b (ops 0 1 1) (c * ops 0 1 1),
    mul_left_comm (ops 0 1 1) c (ops 0 1 1)]

/-- Off-diagonal $\mathbb{Z}$-bilinear operation $((x_1, x_2), (y_1, y_2)) \mapsto
(x_1 y_2, 0)$ on $\mathbb{Z} \times \mathbb{Z}$, serving as a genuine $\mathbb{Z}$-bilinear
negative witness failing `IsDyckAlgebra 0`. -/
def intFstSndBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ (x.1 * y.2, (0 : ℤ)))
    (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
    (fun c x y ↦ by ext <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
    (fun c x y ↦ by ext <;> simp [mul_left_comm])

theorem intFstSndBilin_def :
    intFstSndBilin =
      LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ (x.1 * y.2, (0 : ℤ)))
        (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
        (fun c x y ↦ by ext <;> simp [mul_assoc])
        (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
        (fun c x y ↦ by ext <;> simp [mul_left_comm]) :=
  rfl

@[simp, grind =]
theorem intFstSndBilin_apply (x y : ℤ × ℤ) :
    intFstSndBilin x y = (x.1 * y.2, 0) :=
  rfl

/-- `intFstSndBilin` does not satisfy `IsDyckAlgebra 0` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem not_isDyckAlgebra_zero_intFstSnd :
    ¬ IsDyckAlgebra 0 (fun _ : Fin 1 ↦ intFstSndBilin) := by
  rw [isDyckAlgebra_zero_iff]
  intro h
  have h1 := congrArg Prod.fst (h (1, 0) (0, 1) (0, 1))
  simp only [intFstSndBilin_apply] at h1
  omega

/-- Repeating integer multiplication on both components of `Fin 2` does not satisfy
`IsDyckAlgebra 1` on $\mathbb{Z}$. -/
theorem not_isDyckAlgebra_one_int_mul :
    ¬ IsDyckAlgebra 1 (fun _ : Fin 2 ↦ LinearMap.mul ℤ ℤ) := by
  rw [isDyckAlgebra_one_iff]
  exact not_isDendriformPair_int_mul

end DyckBenchmarks

end Papers.arxiv_2112_00332
