module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic
public import Papers.arxiv_2107_01020.CesaroLimits
public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.MonotoneClass

/-!
# Boolean Quotients, Monotone Class Theorem, and Properties of $[\mathcal{F}]$

This module formalizes Section 4 (`\ref{Boolean_review}`) and Section 6 Part 1
(`\ref{quotient_space}`, through Lemma `quotient_properties`) of `arXiv:2107.01020`:

1. **Monotone Class Theorem for Boolean Algebras (Section 4)**:
   - `BsubA_is_monotone` (`lem:BsubA_is_monotone`): a Boolean subalgebra that is a monotone class
     is an ambient $\sigma$-complete subalgebra.
   - `monotone_for_Boolean` (`thm:monotone_for_Boolean`): for a Boolean subalgebra $\mathcal{A}_0$
     contained in a monotone class $\mathcal{M}$, the smallest monotone class containing
     $\mathcal{A}_0$ is contained in $\mathcal{M}$ and is the least ambient $\sigma$-complete
     subalgebra containing $\mathcal{A}_0$.
2. **Null Ideal and Boolean Quotient $\mathcal{P}(\mathbb{N}) / \mathcal{N}$ (Section 4)**:
   - `nullIdeal`, `nullIdeal_isProper`, `CesaroQuotient`, `quotientMk`, and `quotientImage`.
3. **Quotient Functionals and Properties of $[\mathcal{F}]$ (Section 6 Part 1)**:
   - `dance` (`lem:dance`): invariance of $\nu^+$ and $\nu^-$ under null symmetric difference.
   - `quotientUpperCesaro`, `quotientLowerCesaro`, `quotientCesaroFamily`, and
     `quotientCesaroLimit`.
   - `QuotientDisjoint` and `quotientDisjoint_mk_iff`.
   - `quotient_properties_1` through `quotient_properties_7` (and `quotient_properties_7_fin`).

## Source correspondence

- `main.tex` (`arXiv:2107.01020`):
  - `lem:BsubA_is_monotone`: `BsubA_is_monotone`
  - `thm:monotone_for_Boolean`: `monotone_for_Boolean`
  - Section 4 (`main.tex:544-570`): `nullIdeal`, `nullIdeal_isProper`, `CesaroQuotient`,
    `quotientMk`, `quotientImage`
  - `lem:dance`: `dance`
  - Section 6 (`main.tex:1070-1116`): `quotientUpperCesaro`, `quotientLowerCesaro`,
    `quotientCesaroFamily`, `quotientCesaroLimit`, `QuotientDisjoint`, `quotientDisjoint_mk_iff`
  - `lem:quotient_properties`: `quotient_properties_1` through `quotient_properties_7`,
    `quotient_properties_7_fin`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Function Set
open scoped Topology symmDiff

/-! ### Section 4: Monotone Class Theorem for Boolean Algebras -/

/-- **Lemma `BsubA_is_monotone`** (`main.tex:600-602`): a Boolean subalgebra `M` of a Boolean
algebra `B` that is also a monotone class in `B` is an ambient $\sigma$-complete subalgebra. -/
theorem BsubA_is_monotone {B : Type*} [BooleanAlgebra B] (M : BooleanSubalgebra B)
    (hM : BooleanAlgebra.IsMonotoneClass (M : Set B)) :
    BooleanAlgebra.IsSigmaCompleteSubalgebra M :=
  BooleanAlgebra.isSigmaCompleteSubalgebra_of_isMonotoneClass hM

/-- **Theorem `monotone_for_Boolean`** (`main.tex:612-614`): if `M` is a monotone class in a
Boolean algebra `B` and `A₀` is a Boolean subalgebra with `(A₀ : Set B) ⊆ M`, then the smallest
monotone class `BooleanAlgebra.monotoneClosureSubalgebra hM A₀ hA` containing `A₀` lies inside `M`
and is the least ambient $\sigma$-complete subalgebra of `B` containing `A₀`. -/
theorem monotone_for_Boolean {B : Type*} [BooleanAlgebra B] {M : Set B}
    (hM : BooleanAlgebra.IsMonotoneClass M) (A₀ : BooleanSubalgebra B)
    (hA : (A₀ : Set B) ⊆ M) :
    ((BooleanAlgebra.monotoneClosureSubalgebra hM A₀ hA : BooleanSubalgebra B) : Set B) ⊆ M ∧
      IsLeast {T : BooleanSubalgebra B | A₀ ≤ T ∧
        BooleanAlgebra.IsSigmaCompleteSubalgebra T}
        (BooleanAlgebra.monotoneClosureSubalgebra hM A₀ hA) :=
  ⟨BooleanAlgebra.monotoneClosureSubalgebra_subset hM A₀ hA,
    BooleanAlgebra.isLeast_monotoneClosureSubalgebra hM A₀ hA⟩

/-! ### Section 4: Null Ideal and Boolean Quotient $\mathcal{P}(\mathbb{N}) / \mathcal{N}$ -/

/-- The order ideal `nullIdeal` of `Set ℕ` whose carrier is the collection `nullSets`
($\mathcal{N}$) of subsets of $\mathbb{N}$ with zero Cesàro limit (`main.tex:544`). -/
@[expose] def nullIdeal : Order.Ideal (Set ℕ) where
  carrier := nullSets
  lower' _ _ hBA hA := mem_nullSets_subset hA hBA
  nonempty' := ⟨∅, empty_mem_nullSets⟩
  directed' A hA B hB :=
    ⟨A ∪ B, union_mem_nullSets hA hB, Set.subset_union_left, Set.subset_union_right⟩

/-- Definitional carrier equality for `nullIdeal`. -/
lemma nullIdeal_def : (nullIdeal : Set (Set ℕ)) = nullSets := rfl

@[simp] lemma mem_nullIdeal {A : Set ℕ} : A ∈ nullIdeal ↔ A ∈ nullSets := Iff.rfl

/-- The ideal `nullIdeal` is proper (`Set.univ ∉ nullSets`), so $\mathcal{P}(\mathbb{N}) /
\mathcal{N}$ is nontrivial. -/
lemma nullIdeal_isProper : nullIdeal.IsProper := by
  rw [Order.Ideal.isProper_iff_top_notMem, mem_nullIdeal, mem_nullSets_iff_mem_and_limit_zero]
  rintro ⟨_, h1⟩
  change cesaroLimit Set.univ = 0 at h1
  rw [cesaroLimit_univ] at h1
  norm_num at h1

instance instIsProperNullIdeal : nullIdeal.IsProper := nullIdeal_isProper

/-- The Boolean quotient $\mathcal{P}(\mathbb{N}) / \mathcal{N}$ modulo null sets
(`main.tex:552-558`). -/
abbrev CesaroQuotient := nullIdeal.BooleanQuotient

/-- Canonical quotient projection $\xi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N}) /
\mathcal{N}$ (`main.tex:558, 1066`). -/
@[expose] def quotientMk : BoundedLatticeHom (Set ℕ) CesaroQuotient :=
  nullIdeal.mkBooleanQuotient

/-- Definitional formula for `quotientMk`. -/
lemma quotientMk_def :
    (quotientMk : Set ℕ → CesaroQuotient) = nullIdeal.mkBooleanQuotient := rfl

/-- Induction principle on `CesaroQuotient` along `quotientMk`. -/
@[elab_as_elim]
lemma quotient_ind {motive : CesaroQuotient → Prop}
    (h : ∀ A : Set ℕ, motive (quotientMk A)) (x : CesaroQuotient) : motive x :=
  Order.Ideal.BooleanQuotient.ind h x

@[simp] lemma quotientMk_eq_iff (A B : Set ℕ) :
    quotientMk A = quotientMk B ↔ A ∆ B ∈ nullSets :=
  Order.Ideal.mkBooleanQuotient_eq_iff

@[simp] lemma quotientMk_le_iff (A B : Set ℕ) :
    quotientMk A ≤ quotientMk B ↔ A \ B ∈ nullSets :=
  Order.Ideal.mkBooleanQuotient_le_iff

@[simp] lemma quotientMk_eq_bot_iff (A : Set ℕ) :
    quotientMk A = ⊥ ↔ A ∈ nullSets :=
  Order.Ideal.mkBooleanQuotient_eq_bot_iff

@[simp] lemma quotientMk_eq_top_iff (A : Set ℕ) :
    quotientMk A = ⊤ ↔ Aᶜ ∈ nullSets :=
  Order.Ideal.mkBooleanQuotient_eq_top_iff

lemma quotientMk_compl (A : Set ℕ) : quotientMk Aᶜ = (quotientMk A)ᶜ :=
  map_compl' quotientMk A

lemma quotientMk_sdiff (A B : Set ℕ) : quotientMk (B \ A) = quotientMk B \ quotientMk A :=
  map_sdiff' quotientMk B A

lemma quotientMk_symmDiff (A B : Set ℕ) : quotientMk (A ∆ B) = quotientMk A ∆ quotientMk B :=
  map_symmDiff' quotientMk A B

/-- Image $[\mathcal{A}'] := \{ [A] : A \in \mathcal{A}' \}$ of a family $\mathcal{A}' \subseteq
\mathcal{P}(\mathbb{N})$ in $\mathcal{P}(\mathbb{N}) / \mathcal{N}$ (`main.tex:568`). -/
@[expose] def quotientImage (S : Set (Set ℕ)) : Set CesaroQuotient :=
  quotientMk '' S

/-- Definitional formula for `quotientImage`. -/
lemma quotientImage_def (S : Set (Set ℕ)) : quotientImage S = quotientMk '' S := rfl

@[simp] lemma mem_quotientImage {S : Set (Set ℕ)} {x : CesaroQuotient} :
    x ∈ quotientImage S ↔ ∃ A ∈ S, quotientMk A = x := Iff.rfl

/-! ### Section 6 Part 1: Lemma `dance` and Induced Quotient Functionals -/

/-- **Lemma `dance`** (`main.tex:1082-1084`): if $A \triangle B \in \mathcal{N}$, then
$\nu^+(A) = \nu^+(B)$ and $\nu^-(A) = \nu^-(B)$. -/
theorem dance {A B : Set ℕ} (h : A ∆ B ∈ nullSets) :
    upperCesaro A = upperCesaro B ∧ lowerCesaro A = lowerCesaro B := by
  have hAB : A \ B ∈ nullSets := mem_nullSets_subset h (fun _ hx ↦ Or.inl hx)
  have hBA : B \ A ∈ nullSets := mem_nullSets_subset h (fun _ hx ↦ Or.inr hx)
  have hunion : (B \ A) ∪ A = (A \ B) ∪ B := by ext x; simp; tauto
  refine ⟨?_, ?_⟩
  · calc upperCesaro A = upperCesaro ((B \ A) ∪ A) := (upperCesaro_union_null hBA A).symm
      _ = upperCesaro ((A \ B) ∪ B) := by rw [hunion]
      _ = upperCesaro B := upperCesaro_union_null hAB B
  · calc lowerCesaro A = lowerCesaro ((B \ A) ∪ A) := (lowerCesaro_union_null hBA A).symm
      _ = lowerCesaro ((A \ B) ∪ B) := by rw [hunion]
      _ = lowerCesaro B := lowerCesaro_union_null hAB B

/-- If `A ∉ cesaroFamily`, then `cesaroLimit A = 0` by totalization of
`ProbabilityTheory.setAsymptoticDensity`. -/
lemma cesaroLimit_eq_zero_of_notMem {A : Set ℕ} (hA : A ∉ cesaroFamily) :
    cesaroLimit A = 0 :=
  ProbabilityTheory.setAsymptoticDensity_of_not_exists hA

/-- Induced upper Cesàro functional $\nu^+([A]) := \nu^+(A)$ on $\mathcal{P}(\mathbb{N}) /
\mathcal{N}$ (`main.tex:1078`). -/
@[expose] noncomputable def quotientUpperCesaro : CesaroQuotient → ℝ :=
  Quotient.lift upperCesaro fun _ _ h ↦ (dance h).1

/-- Induced lower Cesàro functional $\nu^-([A]) := \nu^-(A)$ on $\mathcal{P}(\mathbb{N}) /
\mathcal{N}$ (`main.tex:1078`). -/
@[expose] noncomputable def quotientLowerCesaro : CesaroQuotient → ℝ :=
  Quotient.lift lowerCesaro fun _ _ h ↦ (dance h).2

/-- The image $[\mathcal{F}] \subseteq \mathcal{P}(\mathbb{N}) / \mathcal{N}$ of the family of
Cesàro-limitable sets (`main.tex:1070`). -/
@[expose] def quotientCesaroFamily : Set CesaroQuotient :=
  quotientImage cesaroFamily

/-- Induced Cesàro limit functional $\nu([A]) := \nu(A)$ on $\mathcal{P}(\mathbb{N}) /
\mathcal{N}$, evaluating to $0$ outside $[\mathcal{F}]$ (`main.tex:1074`). -/
@[expose] noncomputable def quotientCesaroLimit : CesaroQuotient → ℝ :=
  Quotient.lift cesaroLimit fun A B h ↦ by
    by_cases hA : A ∈ cesaroFamily
    · exact (mem_cesaroFamily_of_symmDiff_null h hA).2.symm
    · have hB : B ∉ cesaroFamily := fun hB ↦
        hA (mem_cesaroFamily_of_symmDiff_null (symmDiff_comm A B ▸ h) hB).1
      rw [cesaroLimit_eq_zero_of_notMem hA, cesaroLimit_eq_zero_of_notMem hB]

lemma quotientUpperCesaro_def :
    quotientUpperCesaro = Quotient.lift upperCesaro fun _ _ h ↦ (dance h).1 := rfl

lemma quotientLowerCesaro_def :
    quotientLowerCesaro = Quotient.lift lowerCesaro fun _ _ h ↦ (dance h).2 := rfl

lemma quotientCesaroFamily_def :
    quotientCesaroFamily = quotientImage cesaroFamily := rfl

@[simp] lemma quotientUpperCesaro_mk (A : Set ℕ) :
    quotientUpperCesaro (quotientMk A) = upperCesaro A := rfl

@[simp] lemma quotientLowerCesaro_mk (A : Set ℕ) :
    quotientLowerCesaro (quotientMk A) = lowerCesaro A := rfl

@[simp] lemma quotientCesaroLimit_mk (A : Set ℕ) :
    quotientCesaroLimit (quotientMk A) = cesaroLimit A := rfl

@[simp] lemma mem_quotientCesaroFamily_iff {A : Set ℕ} :
    quotientMk A ∈ quotientCesaroFamily ↔ A ∈ cesaroFamily := by
  refine ⟨?_, fun hA ↦ ⟨A, hA, rfl⟩⟩
  rintro ⟨B, hBF, hBA⟩
  exact (mem_cesaroFamily_of_symmDiff_null ((quotientMk_eq_iff B A).mp hBA) hBF).1

/-- Characterization $x \in [\mathcal{F}] \iff \nu^-(x) = \nu^+(x)$ (`main.tex:1107`). -/
lemma mem_quotientCesaroFamily_iff_lower_eq_upper (x : CesaroQuotient) :
    x ∈ quotientCesaroFamily ↔ quotientLowerCesaro x = quotientUpperCesaro x := by
  induction x using quotient_ind with
  | h A =>
      rw [mem_quotientCesaroFamily_iff, quotientLowerCesaro_mk, quotientUpperCesaro_mk,
        mem_cesaroFamily_iff_lower_eq_upper]

/-- For $x \in [\mathcal{F}]$, $\nu(x) = \nu^+(x)$ (`main.tex:1107`). -/
lemma quotientCesaroLimit_eq_upperCesaro {x : CesaroQuotient} (hx : x ∈ quotientCesaroFamily) :
    quotientCesaroLimit x = quotientUpperCesaro x := by
  induction x using quotient_ind with
  | h A => exact cesaroLimit_eq_upperCesaro (mem_quotientCesaroFamily_iff.mp hx)

/-- For $x \in [\mathcal{F}]$, $\nu(x) = \nu^-(x)$. -/
lemma quotientCesaroLimit_eq_lowerCesaro {x : CesaroQuotient} (hx : x ∈ quotientCesaroFamily) :
    quotientCesaroLimit x = quotientLowerCesaro x := by
  induction x using quotient_ind with
  | h A => exact cesaroLimit_eq_lowerCesaro (mem_quotientCesaroFamily_iff.mp hx)

lemma quotientUpperCesaro_nonneg (x : CesaroQuotient) : 0 ≤ quotientUpperCesaro x := by
  induction x using quotient_ind with
  | h A => exact upperCesaro_nonneg A

lemma quotientUpperCesaro_le_one (x : CesaroQuotient) : quotientUpperCesaro x ≤ 1 := by
  induction x using quotient_ind with
  | h A => exact upperCesaro_le_one A

lemma quotientLowerCesaro_nonneg (x : CesaroQuotient) : 0 ≤ quotientLowerCesaro x := by
  induction x using quotient_ind with
  | h A => exact lowerCesaro_nonneg A

lemma quotientLowerCesaro_le_one (x : CesaroQuotient) : quotientLowerCesaro x ≤ 1 := by
  induction x using quotient_ind with
  | h A => exact lowerCesaro_le_one A

lemma quotientLowerCesaro_le_upperCesaro (x : CesaroQuotient) :
    quotientLowerCesaro x ≤ quotientUpperCesaro x := by
  induction x using quotient_ind with
  | h A => exact lowerCesaro_le_upperCesaro A

lemma quotientCesaroLimit_nonneg (x : CesaroQuotient) : 0 ≤ quotientCesaroLimit x := by
  induction x using quotient_ind with
  | h A => exact cesaroLimit_nonneg A

lemma quotientCesaroLimit_le_one (x : CesaroQuotient) : quotientCesaroLimit x ≤ 1 := by
  induction x using quotient_ind with
  | h A => exact cesaroLimit_le_one A

/-! ### Section 6 Part 1: Disjointness and Lemma `quotient_properties` -/

/-- Two equivalence classes $x, y \in \mathcal{P}(\mathbb{N}) / \mathcal{N}$ are disjoint when
$x \wedge y = [\emptyset]$ (`main.tex:1113-1115`). -/
def QuotientDisjoint (x y : CesaroQuotient) : Prop :=
  x ⊓ y = ⊥

/-- Unfolding characterization of `QuotientDisjoint`. -/
lemma quotientDisjoint_def (x y : CesaroQuotient) : QuotientDisjoint x y ↔ x ⊓ y = ⊥ := Iff.rfl

/-- Equivalence $[A] \wedge [B] = [\emptyset] \iff A \cap B \in \mathcal{N}$
(`main.tex:1114-1116`). -/
theorem quotientDisjoint_mk_iff (A B : Set ℕ) :
    QuotientDisjoint (quotientMk A) (quotientMk B) ↔ A ∩ B ∈ nullSets := by
  rw [quotientDisjoint_def, ← map_inf quotientMk, quotientMk_eq_bot_iff]

/-- **Lemma `quotient_properties` (Item 1)** (`main.tex:1121`):
$[\emptyset], [\mathbb{N}] \in [\mathcal{F}]$, with $\nu[\emptyset] = 0$ and
$\nu[\mathbb{N}] = 1$. -/
theorem quotient_properties_1 :
    (⊥ : CesaroQuotient) ∈ quotientCesaroFamily ∧
      (⊤ : CesaroQuotient) ∈ quotientCesaroFamily ∧
      quotientCesaroLimit ⊥ = 0 ∧
      quotientCesaroLimit ⊤ = 1 := by
  change quotientMk ∅ ∈ quotientCesaroFamily ∧ quotientMk Set.univ ∈ quotientCesaroFamily ∧
    quotientCesaroLimit (quotientMk ∅) = 0 ∧ quotientCesaroLimit (quotientMk Set.univ) = 1
  simp only [mem_quotientCesaroFamily_iff, quotientCesaroLimit_mk,
    empty_mem_cesaroFamily, univ_mem_cesaroFamily, cesaroLimit_empty, cesaroLimit_univ, and_self]

/-- **Lemma `quotient_properties` (Item 2)** (`main.tex:1122`):
for all $[A] \in [\mathcal{F}]$, $[A]^c \in [\mathcal{F}]$ with $\nu([A]^c) = 1 - \nu[A]$. -/
theorem quotient_properties_2 {x : CesaroQuotient} (hx : x ∈ quotientCesaroFamily) :
    xᶜ ∈ quotientCesaroFamily ∧ quotientCesaroLimit xᶜ = 1 - quotientCesaroLimit x := by
  induction x using quotient_ind with
  | h A =>
      have hA : A ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hx
      rw [← quotientMk_compl]
      simp only [mem_quotientCesaroFamily_iff, quotientCesaroLimit_mk]
      exact ⟨compl_mem_cesaroFamily hA, cesaroLimit_compl hA⟩

/-- **Lemma `quotient_properties` (Item 3)** (`main.tex:1123`):
for all $[A], [B] \in [\mathcal{F}]$, $[A] \vee [B] \in [\mathcal{F}] \iff [A] \wedge [B] \in
[\mathcal{F}]$, and if either holds then $\nu([A] \vee [B]) = \nu[A] + \nu[B] - \nu([A] \wedge
[B])$. -/
theorem quotient_properties_3 {x y : CesaroQuotient}
    (hx : x ∈ quotientCesaroFamily) (hy : y ∈ quotientCesaroFamily) :
    (x ⊔ y ∈ quotientCesaroFamily ↔ x ⊓ y ∈ quotientCesaroFamily) ∧
      ((x ⊔ y ∈ quotientCesaroFamily ∨ x ⊓ y ∈ quotientCesaroFamily) →
        quotientCesaroLimit (x ⊔ y) =
          quotientCesaroLimit x + quotientCesaroLimit y - quotientCesaroLimit (x ⊓ y)) := by
  induction x using quotient_ind with
  | h A =>
      induction y using quotient_ind with
      | h B =>
          have hA : A ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hx
          have hB : B ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hy
          rw [← map_sup quotientMk, ← map_inf quotientMk]
          simp only [mem_quotientCesaroFamily_iff, quotientCesaroLimit_mk]
          exact calFproperties_3 hA hB

/-- **Lemma `quotient_properties` (Item 4)** (`main.tex:1124`):
$\nu^+([A] \vee [B]) \le \nu^+[A] + \nu^+[B]$ for all $[A], [B] \in \mathcal{P}(\mathbb{N}) /
\mathcal{N}$, and $\nu([A] \vee [B]) \le \nu[A] + \nu[B]$ when $[A], [B], [A] \vee [B] \in
[\mathcal{F}]$. -/
theorem quotient_properties_4 :
    (∀ x y : CesaroQuotient,
      quotientUpperCesaro (x ⊔ y) ≤ quotientUpperCesaro x + quotientUpperCesaro y) ∧
      (∀ {x y : CesaroQuotient}, x ∈ quotientCesaroFamily → y ∈ quotientCesaroFamily →
        x ⊔ y ∈ quotientCesaroFamily →
        quotientCesaroLimit (x ⊔ y) ≤ quotientCesaroLimit x + quotientCesaroLimit y) := by
  refine ⟨fun x y ↦ ?_, fun {x y} hx hy hxy ↦ ?_⟩
  · induction x using quotient_ind with
    | h A =>
        induction y using quotient_ind with
        | h B =>
            rw [← map_sup quotientMk]
            simp only [quotientUpperCesaro_mk]
            exact upperCesaro_union_le A B
  · induction x using quotient_ind with
    | h A =>
        induction y using quotient_ind with
        | h B =>
            have hA : A ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hx
            have hB : B ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hy
            rw [← map_sup quotientMk] at hxy ⊢
            have hAB : A ∪ B ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hxy
            simp only [quotientCesaroLimit_mk]
            exact (calFproperties_4 A B).2 hA hB hAB

/-- **Lemma `quotient_properties` (Item 5a–5d)** (`main.tex:1125-1131`):
for $[A] \le [B]$ in $\mathcal{P}(\mathbb{N}) / \mathcal{N}$, monotonicity of $\nu^+$ and $\nu^-$
and difference inequalities for $[B] - [A]$. -/
theorem quotient_properties_5_upper_lower {x y : CesaroQuotient} (hxy : x ≤ y) :
    quotientUpperCesaro x ≤ quotientUpperCesaro y ∧
      quotientUpperCesaro y - quotientUpperCesaro x ≤ quotientUpperCesaro (y \ x) ∧
      quotientLowerCesaro x ≤ quotientLowerCesaro y ∧
      quotientLowerCesaro (y \ x) ≤ quotientLowerCesaro y - quotientLowerCesaro x := by
  induction x using quotient_ind with
  | h A =>
      induction y using quotient_ind with
      | h B =>
          have hAB : A \ B ∈ nullSets := (quotientMk_le_iff A B).mp hxy
          have hAeq : quotientMk (A ∩ B) = quotientMk A := by
            rw [quotientMk_eq_iff]
            have hsd : (A ∩ B) ∆ A = A \ B := by
              ext n; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]; tauto
            rwa [hsd]
          rw [← hAeq, ← quotientMk_sdiff]
          simp only [quotientUpperCesaro_mk, quotientLowerCesaro_mk]
          exact calFproperties_5_upper_lower (Set.inter_subset_right : A ∩ B ⊆ B)

/-- **Lemma `quotient_properties` (Item 5e–5h)** (`main.tex:1132-1138`):
for $[A] \le [B]$ with $[A], [B] \in [\mathcal{F}]$, $\nu[A] \le \nu[B]$, $[B] - [A] \in
[\mathcal{F}]$, $\nu([B] - [A]) = \nu[B] - \nu[A]$, and $\nu[A] = \nu[B] \iff [A] = [B]$. -/
theorem quotient_properties_5_cesaro {x y : CesaroQuotient} (hxy : x ≤ y)
    (hx : x ∈ quotientCesaroFamily) (hy : y ∈ quotientCesaroFamily) :
    quotientCesaroLimit x ≤ quotientCesaroLimit y ∧
      y \ x ∈ quotientCesaroFamily ∧
      quotientCesaroLimit (y \ x) = quotientCesaroLimit y - quotientCesaroLimit x ∧
      (quotientCesaroLimit x = quotientCesaroLimit y ↔ x = y) := by
  induction x using quotient_ind with
  | h A =>
      induction y using quotient_ind with
      | h B =>
          have hAB : A \ B ∈ nullSets := (quotientMk_le_iff A B).mp hxy
          have hAeq : quotientMk (A ∩ B) = quotientMk A := by
            rw [quotientMk_eq_iff]
            have hsd : (A ∩ B) ∆ A = A \ B := by
              ext n; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_sdiff]; tauto
            rwa [hsd]
          have hA' : A ∩ B ∈ cesaroFamily :=
            mem_quotientCesaroFamily_iff.mp (hAeq ▸ hx)
          have hB : B ∈ cesaroFamily := mem_quotientCesaroFamily_iff.mp hy
          obtain ⟨h1, h2, h3, h4⟩ :=
            calFproperties_5_cesaro (Set.inter_subset_right : A ∩ B ⊆ B) hA' hB
          rw [← hAeq, ← quotientMk_sdiff]
          simp only [quotientCesaroLimit_mk, mem_quotientCesaroFamily_iff]
          refine ⟨h1, h2, h3, h4.trans ?_⟩
          rw [← quotientMk_le_iff B (A ∩ B)]
          exact ⟨fun hBA ↦ le_antisymm (hAeq.symm ▸ hxy) hBA, fun hEq ↦ hEq.ge⟩

/-- **Lemma `quotient_properties` (Item 6)** (`main.tex:1139`):
for $[A] \in \mathcal{P}(\mathbb{N}) / \mathcal{N}$, $\nu^+[A] = 0 \iff [A] = [\emptyset]$. -/
theorem quotient_properties_6 (x : CesaroQuotient) :
    quotientUpperCesaro x = 0 ↔ x = ⊥ := by
  induction x using quotient_ind with
  | h A =>
      rw [quotientUpperCesaro_mk, quotientMk_eq_bot_iff, mem_nullSets_iff_upperCesaro_eq_zero]

/-- **Lemma `quotient_properties` (Item 7)** (`main.tex:1140-1143`):
for pairwise disjoint elements $x_i \in [\mathcal{F}]$ indexed by a finite set $s$,
$\bigvee_{i \in s} x_i \in [\mathcal{F}]$ and
$\nu(\bigvee_{i \in s} x_i) = \sum_{i \in s} \nu(x_i)$. -/
theorem quotient_properties_7 {ι : Type*} (s : Finset ι) {x : ι → CesaroQuotient}
    (hd : (s : Set ι).Pairwise (QuotientDisjoint on x))
    (hF : ∀ i ∈ s, x i ∈ quotientCesaroFamily) :
    s.sup x ∈ quotientCesaroFamily ∧
      quotientCesaroLimit (s.sup x) = ∑ i ∈ s, quotientCesaroLimit (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sup_empty, Finset.sum_empty]
      exact ⟨quotient_properties_1.1, quotient_properties_1.2.2.1⟩
  | @insert a t hat ih =>
      obtain ⟨ht_mem, ht_lim⟩ := ih (Set.Pairwise.mono (by simp) hd)
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have ha_mem := hF a (Finset.mem_insert_self a t)
      have hdisj_all : ∀ u : Finset ι, (∀ i ∈ u, x a ⊓ x i = ⊥) → x a ⊓ u.sup x = ⊥ := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; simp
        | @insert b v hbv ihu =>
            intro hu
            rw [Finset.sup_insert, inf_sup_left, hu b (Finset.mem_insert_self b v),
              ihu fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), bot_sup_eq]
      have hdisj : x a ⊓ t.sup x = ⊥ := hdisj_all t fun i hit ↦
        hd (by simp) (by simp [hit]) (ne_of_mem_of_not_mem hit hat).symm
      have hbot_mem : x a ⊓ t.sup x ∈ quotientCesaroFamily := by
        rw [hdisj]; exact quotient_properties_1.1
      obtain ⟨hiff, hlim⟩ := quotient_properties_3 ha_mem ht_mem
      rw [Finset.sup_insert, Finset.sum_insert hat]
      refine ⟨hiff.mpr hbot_mem, ?_⟩
      rw [hlim (Or.inr hbot_mem), hdisj, quotient_properties_1.2.2.1, sub_zero, ht_lim]

/-- Finite-index (`Fin K`) specialization of `quotient_properties_7`. -/
theorem quotient_properties_7_fin {K : ℕ} {x : Fin K → CesaroQuotient}
    (hd : Pairwise (QuotientDisjoint on x))
    (hF : ∀ k : Fin K, x k ∈ quotientCesaroFamily) :
    Finset.univ.sup x ∈ quotientCesaroFamily ∧
      quotientCesaroLimit (Finset.univ.sup x) = ∑ k : Fin K, quotientCesaroLimit (x k) :=
  quotient_properties_7 Finset.univ (fun _ _ _ _ hab ↦ hd hab) (fun k _ ↦ hF k)

end Papers.arxiv_2107_01020
