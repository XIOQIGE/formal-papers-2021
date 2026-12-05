module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.GroupTheory.FiniteSimpleGroup.ZappaCoset
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
public import PaperLib.RingTheory.PowerSeries.DieudonneDwork
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Shared Definitions for `arXiv:2106.06084`

Core definitions, structures, structural instances, and `@[simp]` / unfolding API lemmas for
Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients* (`arXiv:2106.06084v1`),
formalized under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_06084
open scoped Finset

/-- Formal Artin–Hasse logarithm power series
$\sum_{k=0}^\infty X^{p^k} / p^k \in \mathbb{Q}\llbracket X \rrbracket$. -/
def artinHasseLog (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if 1 < p ∧ n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0
theorem artinHasseLog_def (p : ℕ) : artinHasseLog p =
    PowerSeries.mk fun n ↦ if 1 < p ∧ n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0 := by
  rw [artinHasseLog]
@[simp, grind =] theorem coeff_artinHasseLog (p n : ℕ) : PowerSeries.coeff n (artinHasseLog p) =
    if 1 < p ∧ n ≠ 0 ∧ p ^ Nat.log p n = n then (n : ℚ)⁻¹ else 0 := by
  rw [artinHasseLog_def, PowerSeries.coeff_mk]
@[simp] theorem constantCoeff_artinHasseLog (p : ℕ) :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_artinHasseLog]; simp
/-- The formal Artin–Hasse exponential series
$E(X) = \exp\bigl(\sum_{k=0}^{\infty} X^{p^k} / p^k\bigr) \in \mathbb{Q}\llbracket X \rrbracket$. -/
def artinHasseExp (p : ℕ) : PowerSeries ℚ := (PowerSeries.exp ℚ).subst (artinHasseLog p)
theorem artinHasseExp_def (p : ℕ) :
    artinHasseExp p = (PowerSeries.exp ℚ).subst (artinHasseLog p) := by rw [artinHasseExp]
/-- The `n`-th coefficient $u_n \in \mathbb{Q}$ of the Artin–Hasse exponential $E(X)$. -/
def artinHasseU (p n : ℕ) : ℚ := PowerSeries.coeff n (artinHasseExp p)
theorem artinHasseU_def (p n : ℕ) :
    artinHasseU p n = PowerSeries.coeff n (artinHasseExp p) := by rw [artinHasseU]
@[simp, grind =] theorem coeff_artinHasseExp (p n : ℕ) :
    PowerSeries.coeff n (artinHasseExp p) = artinHasseU p n := by rw [artinHasseU_def]
/-- Integer-indexed Artin–Hasse coefficient $u_n \in \mathbb{Q}$, extended by $u_n = 0$ for
$n < 0$. -/
def artinHasseUInt (p : ℕ) (n : ℤ) : ℚ := if n < 0 then 0 else artinHasseU p n.toNat
theorem artinHasseUInt_def (p : ℕ) (n : ℤ) :
    artinHasseUInt p n = if n < 0 then 0 else artinHasseU p n.toNat := by rw [artinHasseUInt]
@[simp, grind =] theorem artinHasseUInt_natCast (p n : ℕ) :
    artinHasseUInt p n = artinHasseU p n := by rw [artinHasseUInt_def]; simp
theorem artinHasseUInt_of_neg {p : ℕ} {n : ℤ} (hn : n < 0) : artinHasseUInt p n = 0 := by
  rw [artinHasseUInt_def, ite_eq_left hn]
/-- Reciprocal factorial $(m!)^{-1} \in \mathbb{Q}$ for $m \in \mathbb{Z}$, extended by $0$ for
$m < 0$. -/
def invFactorialInt (m : ℤ) : ℚ := if m < 0 then 0 else ((m.toNat).factorial : ℚ)⁻¹
theorem invFactorialInt_def (m : ℤ) :
    invFactorialInt m = if m < 0 then 0 else ((m.toNat).factorial : ℚ)⁻¹ := by
  rw [invFactorialInt]
@[simp, grind =] theorem invFactorialInt_natCast (n : ℕ) :
    invFactorialInt n = (n.factorial : ℚ)⁻¹ := by rw [invFactorialInt_def]; simp
@[simp] theorem invFactorialInt_of_neg {m : ℤ} (hm : m < 0) : invFactorialInt m = 0 := by
  rw [invFactorialInt_def, ite_eq_left hm]
/-- The $\ell \times \ell$ Artin–Hasse determinant matrix $(u_{p i - j})_{1 \le i, j \le \ell}$
over $\mathbb{Q}$. -/
def artinHasseMinorMatrix (p ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℚ :=
  Matrix.of fun i j ↦ artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))
theorem artinHasseMinorMatrix_def (p ℓ : ℕ) : artinHasseMinorMatrix p ℓ =
    Matrix.of fun i j : Fin ℓ ↦ artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
  rw [artinHasseMinorMatrix]
@[simp, grind =] theorem artinHasseMinorMatrix_apply (p : ℕ) {ℓ : ℕ} (i j : Fin ℓ) :
    artinHasseMinorMatrix p ℓ i j = artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
  rw [artinHasseMinorMatrix_def, Matrix.of_apply]
/-- Predicate asserting that a permutation `σ` has `p`-power multiplicative order, using the
canonical `PaperLib` definition `Group.IsPElement`. -/
abbrev IsPElement (p : ℕ) {α : Type*} (σ : Equiv.Perm α) : Prop := Group.IsPElement p σ
theorem isPElement_def (p : ℕ) {α : Type*} (σ : Equiv.Perm α) :
    IsPElement p σ ↔ ∃ k : ℕ, orderOf σ = p ^ k := Group.isPElement_def p σ
/-- Scoped decidability instance for `IsPElement p` on permutations of a finite type. -/
scoped instance instDecidablePredIsPElement (p : ℕ) {α : Type*}
    [Fintype α] : DecidablePred (IsPElement p (α := α)) := fun σ ↦
  decidable_of_iff (orderOf σ = p ^ Nat.log p (orderOf σ)) (by
    rw [isPElement_def]
    refine ⟨fun h ↦ ⟨Nat.log p (orderOf σ), h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    have hpos : 0 < orderOf σ := orderOf_pos σ
    rcases lt_trichotomy p 1 with hp0 | rfl | hp1
    · have hpz : p = 0 := by omega
      subst hpz; rcases k with _ | k <;> simp_all
    · simp_all
    · rw [hk, Nat.log_pow hp1])
/-- Number $h_n$ of $p$-elements in the symmetric group $S_n = \mathrm{Perm}(\mathrm{Fin}\;n)$. -/
def pElementCount (p n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsPElement p)).card
theorem pElementCount_def (p n : ℕ) : pElementCount p n =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsPElement p)).card := by
  rw [pElementCount]
/-- Integer-indexed $p$-element count $h_n$, extended by $h_n = 0$ for $n < 0$. -/
def pElementCountInt (p : ℕ) (n : ℤ) : ℕ := if n < 0 then 0 else pElementCount p n.toNat
theorem pElementCountInt_def (p : ℕ) (n : ℤ) :
    pElementCountInt p n = if n < 0 then 0 else pElementCount p n.toNat := by
  rw [pElementCountInt]
@[simp, grind =] theorem pElementCountInt_natCast (p n : ℕ) :
    pElementCountInt p n = pElementCount p n := by rw [pElementCountInt_def]; simp
theorem pElementCountInt_of_neg {p : ℕ} {n : ℤ} (hn : n < 0) : pElementCountInt p n = 0 := by
  rw [pElementCountInt_def, ite_eq_left hn]
/-- Set $I_n$ of non-trivial cycle types realized by $p$-elements in $S_n$. -/
def pCycleTypesIn (p n : ℕ) : Finset (Multiset ℕ) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsPElement p)).image Equiv.Perm.cycleType
theorem pCycleTypesIn_def (p n : ℕ) : pCycleTypesIn p n =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (IsPElement p)).image
      Equiv.Perm.cycleType := by rw [pCycleTypesIn]
/-- Set $I^k$ of $p$-element cycle types whose non-fixed-point support has size $p k$. -/
def pCycleTypesOfMul (p k : ℕ) : Finset (Multiset ℕ) :=
  (pCycleTypesIn p (p * k)).filter (fun t ↦ t.sum = p * k)
theorem pCycleTypesOfMul_def (p k : ℕ) :
    pCycleTypesOfMul p k = (pCycleTypesIn p (p * k)).filter (fun t ↦ t.sum = p * k) := by
  rw [pCycleTypesOfMul]
/-- Number $C_t^n$ of $p$-elements in $S_n$ with non-trivial cycle type `t`. -/
def cycleTypeCount (p n : ℕ) (t : Multiset ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ ↦ IsPElement p σ ∧ σ.cycleType = t)).card
theorem cycleTypeCount_def (p n : ℕ) (t : Multiset ℕ) : cycleTypeCount p n t =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ IsPElement p σ ∧ σ.cycleType = t)).card := by rw [cycleTypeCount]
/-- Number $C_k = \sum_{t \in I^k} C_t^{k p}$ of fixed-point-free $p$-elements in $S_{k p}$. -/
def derangedPElementCount (p k : ℕ) : ℕ :=
  ∑ t ∈ pCycleTypesOfMul p k, cycleTypeCount p (k * p) t
theorem derangedPElementCount_def (p k : ℕ) :
    derangedPElementCount p k = ∑ t ∈ pCycleTypesOfMul p k, cycleTypeCount p (k * p) t := by
  rw [derangedPElementCount]

/-- An integer filling of a Young diagram `μ`, normalized to vanish outside `μ`. -/
structure IntTableau (μ : YoungDiagram) where
  /-- The 0-indexed integer entry at row `i` and column `j`. -/
  entry : ℕ → ℕ → ℤ
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0

namespace IntTableau
instance instFunLike {μ : YoungDiagram} : FunLike (IntTableau μ) ℕ (ℕ → ℤ) where
  coe := IntTableau.entry
  coe_injective T T' h := by cases T; cases T'; congr
@[simp] theorem entry_eq_coe {μ : YoungDiagram} (T : IntTableau μ) :
    T.entry = (T : ℕ → ℕ → ℤ) := rfl
@[simp] theorem mk_apply {μ : YoungDiagram} (entry : ℕ → ℕ → ℤ)
    (zeros' : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0) (i j : ℕ) :
    (IntTableau.mk entry zeros' : IntTableau μ) i j = entry i j := rfl
theorem zeros {μ : YoungDiagram} (T : IntTableau μ) {i j : ℕ} (h : (i, j) ∉ μ) : T i j = 0 :=
  T.zeros' h
@[ext] theorem ext {μ : YoungDiagram} {T T' : IntTableau μ} (h : ∀ i j, T i j = T' i j) : T = T' :=
  DFunLike.ext T T' fun i ↦ funext (h i)
theorem ext_on_mem {μ : YoungDiagram} {T T' : IntTableau μ}
    (h : ∀ ⦃i j : ℕ⦄, (i, j) ∈ μ → T i j = T' i j) : T = T' := by
  ext i j; by_cases hij : (i, j) ∈ μ; · exact h hij
  · rw [T.zeros hij, T'.zeros hij]
/-- Restrict an arbitrary grid `f : ℕ → ℕ → ℤ` to an `IntTableau μ`, zeroing cells outside `μ`. -/
def ofFn (μ : YoungDiagram) (f : ℕ → ℕ → ℤ) : IntTableau μ where
  entry i j := if (i, j) ∈ μ then f i j else 0
  zeros' h := ite_eq_right h
@[simp, grind =] theorem ofFn_apply (μ : YoungDiagram) (f : ℕ → ℕ → ℤ) (i j : ℕ) :
    ofFn μ f i j = if (i, j) ∈ μ then f i j else 0 := by rw [ofFn]; rfl
instance instInhabited {μ : YoungDiagram} : Inhabited (IntTableau μ) := ⟨ofFn μ fun _ _ ↦ 0⟩
@[simp] theorem default_apply {μ : YoungDiagram} (i j : ℕ) : (default : IntTableau μ) i j = 0 := by
  simp [default]
instance instDecidableEq {μ : YoungDiagram} : DecidableEq (IntTableau μ) := fun T T' ↦
  decidable_of_iff (∀ c ∈ μ.cells, T c.1 c.2 = T' c.1 c.2)
    ⟨fun h ↦ ext_on_mem fun _ _ hc ↦ h _ ((YoungDiagram.mem_cells _).mpr hc),
      fun h _ _ ↦ h ▸ rfl⟩
end IntTableau

/-- Construct an integer tableau on `YoungDiagram.staircase n` from a function `f : ℕ → ℕ → ℤ`. -/
def staircaseOfFn (n : ℕ) (f : ℕ → ℕ → ℤ) : IntTableau (YoungDiagram.staircase n) where
  entry i j := if i + j < n then f i j else 0
  zeros' {i j} h := by
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.staircase_def,
      YoungDiagram.rowLen_shiftedStaircase] at h
    exact ite_eq_right (by split_ifs at h <;> omega)
@[simp, grind =] theorem staircaseOfFn_apply (n : ℕ) (f : ℕ → ℕ → ℤ) (i j : ℕ) :
    staircaseOfFn n f i j = if i + j < n then f i j else 0 := by rw [staircaseOfFn]; rfl
/-- 1-indexed block lookup `(T)_{i, j}` returning `T (i - 1) (j - 1)` for `1 ≤ i, j` and `0`
otherwise. -/
def blockEntry {μ : YoungDiagram} (T : IntTableau μ) (i j : ℕ) : ℤ :=
  if 1 ≤ i ∧ 1 ≤ j then T (i - 1) (j - 1) else 0
theorem blockEntry_def {μ : YoungDiagram} (T : IntTableau μ) (i j : ℕ) :
    blockEntry T i j = if 1 ≤ i ∧ 1 ≤ j then T (i - 1) (j - 1) else 0 := by rw [blockEntry]
@[simp, grind =] theorem blockEntry_succ {μ : YoungDiagram} (T : IntTableau μ) (i j : ℕ) :
    blockEntry T (i + 1) (j + 1) = T i j := by simp [blockEntry_def]
@[simp] theorem blockEntry_zero_left {μ : YoungDiagram} (T : IntTableau μ) (j : ℕ) :
    blockEntry T 0 j = 0 := by simp [blockEntry_def]
@[simp] theorem blockEntry_zero_right {μ : YoungDiagram} (T : IntTableau μ) (i : ℕ) :
    blockEntry T i 0 = 0 := by simp [blockEntry_def]

/-- Staircase tableau predicate on `IntTableau (YoungDiagram.staircase n)` with parameter `p`. -/
def IsStaircaseTableau (p n : ℕ) (T : IntTableau (YoungDiagram.staircase n)) : Prop :=
  ∀ ⦃i j : ℕ⦄, (i, j) ∈ YoungDiagram.staircase n →
    1 ≤ T i j ∧ T i j ≤ (p : ℤ) + ∑ k ∈ Finset.range i, (T k (j + 1) - T k j)
theorem isStaircaseTableau_def (p n : ℕ) (T : IntTableau (YoungDiagram.staircase n)) :
    IsStaircaseTableau p n T ↔
      ∀ ⦃i j : ℕ⦄, (i, j) ∈ YoungDiagram.staircase n →
        1 ≤ T i j ∧ T i j ≤ (p : ℤ) + ∑ k ∈ Finset.range i, (T k (j + 1) - T k j) := by
  rw [IsStaircaseTableau]
instance instDecidableIsStaircaseTableau (p n : ℕ) (T : IntTableau (YoungDiagram.staircase n)) :
    Decidable (IsStaircaseTableau p n T) :=
  decidable_of_iff
    (∀ i : Fin n, ∀ j : Fin (n - i.1), 1 ≤ T i.1 j.1 ∧
      T i.1 j.1 ≤ (p : ℤ) + ∑ k ∈ Finset.range i.1, (T k (j.1 + 1) - T k j.1))
    (by
      rw [isStaircaseTableau_def]
      refine ⟨fun h i j hij ↦ ?_, fun h i j ↦ h ?_⟩
      · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.staircase_def,
          YoungDiagram.rowLen_shiftedStaircase] at hij
        split_ifs at hij with hi; · exact h ⟨i, hi⟩ ⟨j, by dsimp; omega⟩
        · omega
      · rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.staircase_def,
          YoungDiagram.rowLen_shiftedStaircase, ite_eq_left_iff.mpr fun h' ↦ absurd i.2 h']
        have := j.2; omega)
/-- The finite type $T_n$ of valid staircase tableaux of shape $(n, n-1, \dots, 1)$ with parameter
`p`. -/
abbrev StaircaseTableau (p n : ℕ) : Type :=
  {T : IntTableau (YoungDiagram.staircase n) // IsStaircaseTableau p n T}
/-- Gluing operation $G(S, T, u)$ prepending the first column of `S` and bottom entry `u` to `T`. -/
def glueTableau {n : ℕ} (S T : IntTableau (YoungDiagram.staircase (n - 1))) (u : ℤ) :
    IntTableau (YoungDiagram.staircase n) :=
  staircaseOfFn n fun i j ↦ if j = 0 then if i = n - 1 then u else S i 0 else T i (j - 1)
@[simp, grind =] theorem glueTableau_apply {n : ℕ}
    (S T : IntTableau (YoungDiagram.staircase (n - 1))) (u : ℤ) (i j : ℕ) :
    glueTableau S T u i j =
      if i + j < n then if j = 0 then if i = n - 1 then u else S i 0 else T i (j - 1)
      else 0 := by simp [glueTableau]
/-- The upper bound $p + \sum_{k=1}^{m} ((T)_{k,1} - (S)_{k,1})$ for `u` in an
`(m+1)`-admissible triple. -/
def admissibleUpperBound (p m : ℕ) (S T : IntTableau (YoungDiagram.staircase m)) : ℤ :=
  (p : ℤ) + ∑ k ∈ Finset.range m, (T k 0 - S k 0)
theorem admissibleUpperBound_def (p m : ℕ) (S T : IntTableau (YoungDiagram.staircase m)) :
    admissibleUpperBound p m S T = (p : ℤ) + ∑ k ∈ Finset.range m, (T k 0 - S k 0) := by
  rw [admissibleUpperBound]

/-- Predicate asserting `(S, T, u)` with `S, T ∈ T_{n-1}` is an `n`-admissible triple. -/
def IsAdmissibleTriple (p n : ℕ) (S T : StaircaseTableau p (n - 1)) (u : ℤ) : Prop :=
  1 ≤ u ∧ u ≤ admissibleUpperBound p (n - 1) S T
@[simp, grind =] theorem isAdmissibleTriple_iff (p n : ℕ)
    (S T : StaircaseTableau p (n - 1)) (u : ℤ) :
    IsAdmissibleTriple p n S T u ↔ 1 ≤ u ∧ u ≤ admissibleUpperBound p (n - 1) S T := by
  rw [IsAdmissibleTriple]
/-- The finite type of `n`-admissible triples `(S, T, u) ∈ T_{n-1} × T_{n-1} × ℤ`. -/
abbrev AdmissibleTriple (p n : ℕ) : Type :=
  {x : StaircaseTableau p (n - 1) × StaircaseTableau p (n - 1) × ℤ //
    IsAdmissibleTriple p n x.1 x.2.1 x.2.2}

end Papers.arxiv_2106_06084
end
