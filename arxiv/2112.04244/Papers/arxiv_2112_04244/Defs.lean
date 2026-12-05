module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $k$-Subset Sum and Variations

Core definitions and notation from Section 2 (`sec:prelim`), Section 3 (`sec:kss`), and
Section 4 (`sec:kss_cardinality`) of Antonopoulos, Pagourtzis, Petsalakis, and Vasilakis,
*Faster Algorithms for $k$-Subset Sum and Variations* (`arXiv:2112.04244`, `main.tex`).

## Main definitions

* `box`, `cube`: multidimensional integer boxes `∏ i, [0, B i]` and `[0, t]^k`.
* `sumset`, `cappedSumset`, `cappedSumsetUniform`: multidimensional pairwise sumsets `X ⊕ Y`
  and capped sumsets `X ⊕_B Y`, `X ⊕_t Y` (`main.tex` L210–220).
* `subsetSumsUpTo`: `t`-capped subset sums `S_t(Z)` bridged to `Finset.subsetSum` (`main.tex` L206).
* `charPoly`, `kCharPoly`, `setToMvPoly`: characteristic polynomial `f_Z(x)`, `k`-modified
  characteristic polynomial `f_Z^k(x₁, ..., x_k)`, and indicator multivariate polynomials
  (`main.tex` L202–204).
* `HasKSubsetSum`, `HasKSubsetSumCard`: decision predicates for $k$-Subset Sum and
  cardinality-constrained $k$-Subset Sum (`main.tex` L240, L603).
* `packPair`, `unpackFst`, `unpackSnd`: packing/unpacking `2k`-tuples of sums and cardinalities.
* `singletonLift`, `singletonLiftCard`, `setLift`, `setLiftCard`: coordinate lifts for
  `DisjointSC`, `ColorCoding`, and `CardColorCoding`.
* `IsLayerInstance`: $l$-layer instances (`main.tex` L459).
-/

public section

namespace Papers.arxiv_2112_04244

open Finset

/-! ### Multidimensional boxes and capped sumsets -/

/-- The `d`-dimensional discrete box `∏ i, {0, ..., B i}`. -/
def box {d : ℕ} (B : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.Iic (B i)

/-- The `k`-dimensional discrete cube `{0, ..., t}^k`. -/
abbrev cube (k t : ℕ) : Finset (Fin k → ℕ) :=
  box (fun _ : Fin k ↦ t)

/-- Membership in `box B` is coordinatewise `≤ B i`. -/
theorem mem_box {d : ℕ} {B : Fin d → ℕ} {v : Fin d → ℕ} :
    v ∈ box B ↔ ∀ i, v i ≤ B i := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Iic]

/-- Membership in `cube k t` is coordinatewise `≤ t`. -/
theorem mem_cube {k t : ℕ} {v : Fin k → ℕ} :
    v ∈ cube k t ↔ ∀ i, v i ≤ t :=
  mem_box

/-- The zero vector always lies in `box B`. -/
@[simp] theorem zero_mem_box {d : ℕ} (B : Fin d → ℕ) : (0 : Fin d → ℕ) ∈ box B :=
  mem_box.mpr fun _ ↦ Nat.zero_le _

/-- Cardinality of `box B` is `∏ i, (B i + 1)`. -/
theorem card_box {d : ℕ} (B : Fin d → ℕ) :
    (box B).card = ∏ i : Fin d, (B i + 1) := by
  simp only [box, Fintype.card_piFinset, Nat.card_Iic]

/-- Cardinality of `cube k t` is `(t + 1) ^ k`. -/
theorem card_cube (k t : ℕ) : (cube k t).card = (t + 1) ^ k := by
  rw [card_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `box` in the upper-bound vector. -/
@[gcongr] theorem box_mono {d : ℕ} {B₁ B₂ : Fin d → ℕ} (h : ∀ i, B₁ i ≤ B₂ i) :
    box B₁ ⊆ box B₂ :=
  fun _ hv ↦ mem_box.mpr fun i ↦ (mem_box.mp hv i).trans (h i)

/-- Pairwise sumset `X ⊕ Y = {x + y | x ∈ X ∪ {0}, y ∈ Y ∪ {0}}` (`main.tex` L212, L219). -/
def sumset {d : ℕ} (X Y : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (insert 0 X ×ˢ insert 0 Y).image fun p ↦ p.1 + p.2

/-- Membership characterization for `sumset`. -/
theorem mem_sumset {d : ℕ} {X Y : Finset (Fin d → ℕ)} {v : Fin d → ℕ} :
    v ∈ sumset X Y ↔ ∃ x ∈ insert 0 X, ∃ y ∈ insert 0 Y, x + y = v := by
  simp only [sumset, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Zero always belongs to `sumset X Y`. -/
@[simp] theorem zero_mem_sumset {d : ℕ} (X Y : Finset (Fin d → ℕ)) :
    (0 : Fin d → ℕ) ∈ sumset X Y :=
  mem_sumset.mpr ⟨0, mem_insert_self _ _, 0, mem_insert_self _ _, zero_add 0⟩

/-- `X` is contained in `sumset X Y`. -/
theorem subset_sumset_left {d : ℕ} (X Y : Finset (Fin d → ℕ)) : X ⊆ sumset X Y :=
  fun x hx ↦ mem_sumset.mpr ⟨x, mem_insert_of_mem hx, 0, mem_insert_self _ _, add_zero x⟩

/-- `Y` is contained in `sumset X Y`. -/
theorem subset_sumset_right {d : ℕ} (X Y : Finset (Fin d → ℕ)) : Y ⊆ sumset X Y :=
  fun y hy ↦ mem_sumset.mpr ⟨0, mem_insert_self _ _, y, mem_insert_of_mem hy, zero_add y⟩

/-- Adding two elements from `X` and `Y` lands in `sumset X Y`. -/
theorem add_mem_sumset {d : ℕ} {X Y : Finset (Fin d → ℕ)} {x y : Fin d → ℕ}
    (hx : x ∈ X) (hy : y ∈ Y) : x + y ∈ sumset X Y :=
  mem_sumset.mpr ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, rfl⟩

/-- `sumset` is commutative. -/
theorem sumset_comm {d : ℕ} (X Y : Finset (Fin d → ℕ)) : sumset X Y = sumset Y X := by
  ext v
  simp only [mem_sumset]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, by rw [add_comm, hxy]⟩,
    fun ⟨y, hy, x, hx, hyx⟩ ↦ ⟨x, hx, y, hy, by rw [add_comm, hyx]⟩⟩

/-- `sumset` is monotone in both arguments. -/
@[gcongr] theorem sumset_mono {d : ℕ} {X₁ X₂ Y₁ Y₂ : Finset (Fin d → ℕ)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) : sumset X₁ Y₁ ⊆ sumset X₂ Y₂ := by
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sumset.mp hv
  exact mem_sumset.mpr ⟨x, insert_subset_insert 0 hX hx, y, insert_subset_insert 0 hY hy, rfl⟩

/-- `sumset` with the empty set inserts zero. -/
@[simp] theorem sumset_empty_right {d : ℕ} (X : Finset (Fin d → ℕ)) :
    sumset X ∅ = insert 0 X := by
  ext v
  simp only [mem_sumset, mem_insert, notMem_empty, or_false]
  constructor
  · rintro ⟨x, hx, y, rfl, rfl⟩
    simpa only [add_zero] using hx
  · intro hv
    exact ⟨v, hv, 0, rfl, add_zero v⟩

/-- `sumset` with the empty set on the left inserts zero. -/
@[simp] theorem sumset_empty_left {d : ℕ} (Y : Finset (Fin d → ℕ)) :
    sumset ∅ Y = insert 0 Y := by
  rw [sumset_comm, sumset_empty_right]

/-- `sumset` is associative. -/
theorem sumset_assoc {d : ℕ} (X Y Z : Finset (Fin d → ℕ)) :
    sumset (sumset X Y) Z = sumset X (sumset Y Z) := by
  ext v
  simp only [mem_sumset, insert_eq_of_mem (zero_mem_sumset _ _)]
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, y + z, ⟨y, hy, z, hz, rfl⟩, (add_assoc x y z).symm⟩
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, add_assoc x y z⟩

/-- Box-capped pairwise sumset `X ⊕_B Y = (X ⊕ Y) ∩ box B`. -/
def cappedSumset {d : ℕ} (B : Fin d → ℕ) (X Y : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (sumset X Y).filter fun v ↦ ∀ i, v i ≤ B i

/-- Uniform `t`-capped pairwise sumset `X ⊕_t Y = (X ⊕ Y) ∩ [t]^d` (`main.tex` L214, L219). -/
abbrev cappedSumsetUniform {d : ℕ} (t : ℕ) (X Y : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  cappedSumset (fun _ : Fin d ↦ t) X Y

/-- Membership characterization for `cappedSumset`. -/
theorem mem_cappedSumset {d : ℕ} {B : Fin d → ℕ} {X Y : Finset (Fin d → ℕ)} {v : Fin d → ℕ} :
    v ∈ cappedSumset B X Y ↔ v ∈ sumset X Y ∧ ∀ i, v i ≤ B i := by
  simp only [cappedSumset, mem_filter]

/-- `cappedSumset B X Y` is a subset of `box B`. -/
theorem cappedSumset_subset_box {d : ℕ} (B : Fin d → ℕ) (X Y : Finset (Fin d → ℕ)) :
    cappedSumset B X Y ⊆ box B :=
  fun _ hv ↦ mem_box.mpr (mem_cappedSumset.mp hv).2

/-- Zero always belongs to `cappedSumset B X Y`. -/
@[simp] theorem zero_mem_cappedSumset {d : ℕ} (B : Fin d → ℕ) (X Y : Finset (Fin d → ℕ)) :
    (0 : Fin d → ℕ) ∈ cappedSumset B X Y :=
  mem_cappedSumset.mpr ⟨zero_mem_sumset X Y, fun _ ↦ Nat.zero_le _⟩

/-- `cappedSumset B X Y` equals `sumset X Y ∩ box B`. -/
theorem cappedSumset_eq_sumset_inter_box {d : ℕ} (B : Fin d → ℕ) (X Y : Finset (Fin d → ℕ)) :
    cappedSumset B X Y = sumset X Y ∩ box B := by
  ext v
  simp only [mem_cappedSumset, mem_inter, mem_box]

/-- `cappedSumset` is commutative. -/
theorem cappedSumset_comm {d : ℕ} (B : Fin d → ℕ) (X Y : Finset (Fin d → ℕ)) :
    cappedSumset B X Y = cappedSumset B Y X := by
  simp only [cappedSumset, sumset_comm]

/-- `cappedSumset` is monotone in its bound and set arguments. -/
@[gcongr] theorem cappedSumset_mono {d : ℕ} {B₁ B₂ : Fin d → ℕ}
    {X₁ X₂ Y₁ Y₂ : Finset (Fin d → ℕ)}
    (hB : ∀ i, B₁ i ≤ B₂ i) (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    cappedSumset B₁ X₁ Y₁ ⊆ cappedSumset B₂ X₂ Y₂ := by
  intro v hv
  obtain ⟨hvS, hvB⟩ := mem_cappedSumset.mp hv
  exact mem_cappedSumset.mpr ⟨sumset_mono hX hY hvS, fun i ↦ (hvB i).trans (hB i)⟩

/-- `cappedSumset` with `∅` on the right filters `insert 0 X` to `box B`. -/
theorem cappedSumset_empty_right {d : ℕ} (B : Fin d → ℕ) (X : Finset (Fin d → ℕ)) :
    cappedSumset B X ∅ = (insert 0 X).filter fun v ↦ ∀ i, v i ≤ B i := by
  simp only [cappedSumset, sumset_empty_right]

/-- `cappedSumset` with `∅` on the left filters `insert 0 Y` to `box B`. -/
theorem cappedSumset_empty_left {d : ℕ} (B : Fin d → ℕ) (Y : Finset (Fin d → ℕ)) :
    cappedSumset B ∅ Y = (insert 0 Y).filter fun v ↦ ∀ i, v i ≤ B i := by
  rw [cappedSumset_comm, cappedSumset_empty_right]

/-- Because entries are nonnegative, `cappedSumset B` is associative. -/
theorem cappedSumset_assoc {d : ℕ} (B : Fin d → ℕ) (X Y Z : Finset (Fin d → ℕ)) :
    cappedSumset B (cappedSumset B X Y) Z = cappedSumset B X (cappedSumset B Y Z) := by
  ext v
  simp only [mem_cappedSumset, mem_sumset, insert_eq_of_mem (zero_mem_cappedSumset B _ _)]
  constructor
  · rintro ⟨⟨xy, ⟨⟨x, hx, y, hy, rfl⟩, _⟩, z, hz, rfl⟩, hvB⟩
    refine ⟨⟨x, hx, y + z, ?_, (add_assoc x y z).symm⟩, hvB⟩
    refine ⟨⟨y, hy, z, hz, rfl⟩, fun i ↦ ?_⟩
    have hi := hvB i
    simp only [Pi.add_apply] at hi ⊢
    omega
  · rintro ⟨⟨x, hx, yz, ⟨⟨y, hy, z, hz, rfl⟩, _⟩, rfl⟩, hvB⟩
    refine ⟨⟨x + y, ?_, z, hz, add_assoc x y z⟩, hvB⟩
    refine ⟨⟨x, hx, y, hy, rfl⟩, fun i ↦ ?_⟩
    have hi := hvB i
    simp only [Pi.add_apply] at hi ⊢
    omega

/-- Adding elements from `X` and `Y` whose sum lies in `box B` lands in `cappedSumset B X Y`. -/
theorem add_mem_cappedSumset {d : ℕ} {B : Fin d → ℕ} {X Y : Finset (Fin d → ℕ)}
    {x y : Fin d → ℕ} (hx : x ∈ X) (hy : y ∈ Y) (hxy : ∀ i, x i + y i ≤ B i) :
    x + y ∈ cappedSumset B X Y :=
  mem_cappedSumset.mpr ⟨add_mem_sumset hx hy, hxy⟩

/-! ### Subset sums and characteristic polynomials -/

/-- The set `S_t(Z)` of all subset sums of `Z` up to `t` (`main.tex` L206), defined via
Mathlib's `Finset.subsetSum`. -/
def subsetSumsUpTo (Z : Finset ℕ) (t : ℕ) : Finset ℕ :=
  Z.subsetSum.filter (· ≤ t)

/-- Membership in `subsetSumsUpTo Z t`. -/
theorem mem_subsetSumsUpTo {Z : Finset ℕ} {t s : ℕ} :
    s ∈ subsetSumsUpTo Z t ↔ (∃ X ⊆ Z, X.sum id = s) ∧ s ≤ t := by
  simp only [subsetSumsUpTo, mem_filter, Finset.mem_subsetSum_iff, id_eq]

/-- Characteristic polynomial `f_Z(x) = ∑_{z ∈ Z} x^z` (`main.tex` L202). -/
noncomputable def charPoly (Z : Finset ℕ) : Polynomial ℕ :=
  ∑ z ∈ Z, Polynomial.monomial z 1

/-- The `k`-modified characteristic polynomial `f_Z^k(x₁, ..., x_k) = ∑_{z ∈ Z} ∑_{i=1}^k x_i^z`
(`main.tex` L204). -/
noncomputable def kCharPoly (k : ℕ) (Z : Finset ℕ) : MvPolynomial (Fin k) ℕ :=
  ∑ z ∈ Z, ∑ i : Fin k, MvPolynomial.X i ^ z

/-- Indicator multivariate polynomial `∑_{v ∈ S} x^v` for a finite set of exponent vectors. -/
noncomputable def setToMvPoly {d : ℕ} (S : Finset (Fin d → ℕ)) : MvPolynomial (Fin d) ℕ :=
  ∑ v ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) 1

/-- Coefficient of `setToMvPoly S` at exponent vector `v`. -/
theorem coeff_setToMvPoly {d : ℕ} (S : Finset (Fin d → ℕ)) (v : Fin d → ℕ) :
    (setToMvPoly S).coeff (Finsupp.equivFunOnFinite.symm v) = if v ∈ S then 1 else 0 := by
  classical
  simp only [setToMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Equiv.apply_eq_iff_eq]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte]
    · intro w _ hwv; simp only [hwv, ↓reduceIte]
    · intro h; exact absurd hv h
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp only [hne, ↓reduceIte]

/-- A monomial `x^v` has nonzero coefficient in
`setToMvPoly (insert 0 X) * setToMvPoly (insert 0 Y)` iff `v ∈ sumset X Y`. -/
theorem coeff_mul_setToMvPoly_ne_zero_iff {d : ℕ} (X Y : Finset (Fin d → ℕ)) (v : Fin d → ℕ) :
    (setToMvPoly (insert 0 X) * setToMvPoly (insert 0 Y)).coeff
      (Finsupp.equivFunOnFinite.symm v) ≠ 0 ↔ v ∈ sumset X Y := by
  classical
  rw [MvPolynomial.coeff_mul]
  constructor
  · intro hne
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hab
    have ha_ne : (setToMvPoly (insert 0 X)).coeff a ≠ 0 := left_ne_zero_of_mul hterm
    have hb_ne : (setToMvPoly (insert 0 Y)).coeff b ≠ 0 := right_ne_zero_of_mul hterm
    have ha_eq : a = Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite a) := by
      simp only [Equiv.symm_apply_apply]
    have hb_eq : b = Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite b) := by
      simp only [Equiv.symm_apply_apply]
    rw [ha_eq, coeff_setToMvPoly] at ha_ne
    rw [hb_eq, coeff_setToMvPoly] at hb_ne
    have hx : Finsupp.equivFunOnFinite a ∈ insert 0 X := by
      by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at ha_ne
    have hy : Finsupp.equivFunOnFinite b ∈ insert 0 Y := by
      by_contra h; simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hb_ne
    refine mem_sumset.mpr ⟨_, hx, _, hy, ?_⟩
    ext i
    have hi := congr_arg (fun f : Fin d →₀ ℕ ↦ f i) hab
    exact hi
  · intro hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sumset.mp hv
    set a := Finsupp.equivFunOnFinite.symm x
    set b := Finsupp.equivFunOnFinite.symm y
    have hab : a + b = Finsupp.equivFunOnFinite.symm (x + y) := by
      ext i
      change x i + y i = (x + y) i
      rfl
    have hpos : 0 < (setToMvPoly (insert 0 X)).coeff a * (setToMvPoly (insert 0 Y)).coeff b := by
      simp only [a, b, coeff_setToMvPoly, hx, hy, ↓reduceIte, mul_one, Nat.zero_lt_one]
    have hmem : (a, b) ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm (x + y)) :=
      Finset.mem_antidiagonal.mpr hab
    have hle : (setToMvPoly (insert 0 X)).coeff a * (setToMvPoly (insert 0 Y)).coeff b ≤
        ∑ p ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm (x + y)),
          (setToMvPoly (insert 0 X)).coeff p.1 * (setToMvPoly (insert 0 Y)).coeff p.2 :=
      Finset.single_le_sum (f := fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦
        (setToMvPoly (insert 0 X)).coeff p.1 * (setToMvPoly (insert 0 Y)).coeff p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
    omega

/-! ### Packing pairs of `k`-tuples into `2k`-tuples -/

/-- Pack two `k`-tuples `(s, c)` into a `2k`-tuple. -/
@[expose] def packPair {k : ℕ} (s c : Fin k → ℕ) : Fin (2 * k) → ℕ :=
  fun i ↦ if h : i.val < k then s ⟨i.val, h⟩ else c ⟨i.val - k, by omega⟩

/-- First `k` coordinates (sums) of a `2k`-tuple. -/
@[expose] def unpackFst {k : ℕ} (v : Fin (2 * k) → ℕ) : Fin k → ℕ :=
  fun i ↦ v ⟨i.val, by omega⟩

/-- Last `k` coordinates (cardinalities) of a `2k`-tuple. -/
@[expose] def unpackSnd {k : ℕ} (v : Fin (2 * k) → ℕ) : Fin k → ℕ :=
  fun i ↦ v ⟨k + i.val, by omega⟩

/-- Extracting the first half of `packPair s c` recovers `s`. -/
@[simp] theorem unpackFst_packPair {k : ℕ} (s c : Fin k → ℕ) :
    unpackFst (packPair s c) = s := by
  ext i
  simp only [unpackFst, packPair, i.isLt, ↓reduceDIte]

/-- Extracting the second half of `packPair s c` recovers `c`. -/
@[simp] theorem unpackSnd_packPair {k : ℕ} (s c : Fin k → ℕ) :
    unpackSnd (packPair s c) = c := by
  ext i
  have hnot : ¬ (k + i.val < k) := by omega
  simp only [unpackSnd, packPair, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Repacking `unpackFst v` and `unpackSnd v` recovers `v`. -/
@[simp] theorem packPair_unpack {k : ℕ} (v : Fin (2 * k) → ℕ) :
    packPair (unpackFst v) (unpackSnd v) = v := by
  ext i
  simp only [packPair, unpackFst, unpackSnd]
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp only; omega

/-- `packPair 0 0 = 0`. -/
@[simp] theorem packPair_zero {k : ℕ} : packPair (0 : Fin k → ℕ) (0 : Fin k → ℕ) = 0 := by
  ext i
  simp only [packPair, Pi.zero_apply, dite_eq_ite, ite_self]

/-- `packPair` preserves addition. -/
@[simp] theorem packPair_add {k : ℕ} (s₁ c₁ s₂ c₂ : Fin k → ℕ) :
    packPair s₁ c₁ + packPair s₂ c₂ = packPair (s₁ + s₂) (c₁ + c₂) := by
  ext i
  simp only [Pi.add_apply, packPair]
  split_ifs <;> rfl

/-- `unpackFst` preserves addition. -/
@[simp] theorem unpackFst_add {k : ℕ} (u v : Fin (2 * k) → ℕ) :
    unpackFst (u + v) = unpackFst u + unpackFst v := rfl

/-- `unpackSnd` preserves addition. -/
@[simp] theorem unpackSnd_add {k : ℕ} (u v : Fin (2 * k) → ℕ) :
    unpackSnd (u + v) = unpackSnd u + unpackSnd v := rfl

/-- `unpackFst 0 = 0`. -/
@[simp] theorem unpackFst_zero {k : ℕ} : unpackFst (0 : Fin (2 * k) → ℕ) = 0 := rfl

/-- `unpackSnd 0 = 0`. -/
@[simp] theorem unpackSnd_zero {k : ℕ} : unpackSnd (0 : Fin (2 * k) → ℕ) = 0 := rfl

/-- Coordinatewise bound on `packPair` splits into bounds on both halves. -/
theorem packPair_le_iff {k : ℕ} {s c B₁ B₂ : Fin k → ℕ} :
    (∀ i, packPair s c i ≤ packPair B₁ B₂ i) ↔ (∀ i, s i ≤ B₁ i) ∧ (∀ i, c i ≤ B₂ i) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa only [packPair, i.isLt, ↓reduceDIte] using h ⟨i.val, by omega⟩
    · have hnot : ¬ (k + i.val < k) := by omega
      simpa only [packPair, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] using
        h ⟨k + i.val, by omega⟩
  · rintro ⟨h₁, h₂⟩ i
    simp only [packPair]
    split_ifs with h
    · exact h₁ ⟨i.val, h⟩
    · exact h₂ ⟨i.val - k, by omega⟩

/-! ### Decision predicates for $k$-Subset Sum and cardinality-constrained $k$-Subset Sum -/

/-- The **$k$-Subset Sum** decision predicate (`main.tex` L120, L240): there exist `k`
pairwise disjoint subsets `Y 0, ..., Y (k - 1) ⊆ Z` with `∑_{z ∈ Y i} z = targets i`. -/
def HasKSubsetSum (k : ℕ) (Z : Finset ℕ) (targets : Fin k → ℕ) : Prop :=
  ∃ Y : Fin k → Finset ℕ,
    (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      ∀ i, (Y i).sum id = targets i

/-- The **cardinality-constrained $k$-Subset Sum** decision predicate (`main.tex` L603):
there exist `k` pairwise disjoint subsets `Y 0, ..., Y (k - 1) ⊆ Z` with
`∑_{z ∈ Y i} z = targets i` and `|Y i| = cards i`. -/
def HasKSubsetSumCard (k : ℕ) (Z : Finset ℕ) (targets cards : Fin k → ℕ) : Prop :=
  ∃ Y : Fin k → Finset ℕ,
    (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
      (∀ i, (Y i).sum id = targets i) ∧ ∀ i, (Y i).card = cards i

/-- Unfolding characterization of `HasKSubsetSum` (not `@[simp]`). -/
theorem hasKSubsetSum_iff {k : ℕ} {Z : Finset ℕ} {targets : Fin k → ℕ} :
    HasKSubsetSum k Z targets ↔
      ∃ Y : Fin k → Finset ℕ,
        (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
          ∀ i, (Y i).sum id = targets i :=
  Iff.rfl

/-- Unfolding characterization of `HasKSubsetSumCard` (not `@[simp]`). -/
theorem hasKSubsetSumCard_iff {k : ℕ} {Z : Finset ℕ} {targets cards : Fin k → ℕ} :
    HasKSubsetSumCard k Z targets cards ↔
      ∃ Y : Fin k → Finset ℕ,
        (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧
          (∀ i, (Y i).sum id = targets i) ∧ ∀ i, (Y i).card = cards i :=
  Iff.rfl

/-- Zero targets are always achievable via empty subsets. -/
theorem hasKSubsetSum_zero (k : ℕ) (Z : Finset ℕ) : HasKSubsetSum k Z 0 :=
  ⟨fun _ ↦ ∅, fun _ ↦ empty_subset Z, fun _ _ _ ↦ disjoint_empty_left _, fun _ ↦ sum_empty⟩

/-- Zero targets and zero cardinalities are always achievable via empty subsets. -/
theorem hasKSubsetSumCard_zero (k : ℕ) (Z : Finset ℕ) : HasKSubsetSumCard k Z 0 0 :=
  ⟨fun _ ↦ ∅, fun _ ↦ empty_subset Z, fun _ _ _ ↦ disjoint_empty_left _,
    fun _ ↦ sum_empty, fun _ ↦ card_empty⟩

/-- `HasKSubsetSumCard` implies `HasKSubsetSum`. -/
theorem HasKSubsetSumCard.toHasKSubsetSum {k : ℕ} {Z : Finset ℕ} {targets cards : Fin k → ℕ}
    (h : HasKSubsetSumCard k Z targets cards) : HasKSubsetSum k Z targets :=
  let ⟨Y, hsub, hdisj, hsum, _⟩ := h
  ⟨Y, hsub, hdisj, hsum⟩

/-- Monotonicity of `HasKSubsetSum` in the ambient set `Z`. -/
theorem HasKSubsetSum.mono {k : ℕ} {Z₁ Z₂ : Finset ℕ} {targets : Fin k → ℕ}
    (hZ : Z₁ ⊆ Z₂) (h : HasKSubsetSum k Z₁ targets) : HasKSubsetSum k Z₂ targets :=
  let ⟨Y, hsub, hdisj, hsum⟩ := h
  ⟨Y, fun i ↦ (hsub i).trans hZ, hdisj, hsum⟩

/-- Monotonicity of `HasKSubsetSumCard` in the ambient set `Z`. -/
theorem HasKSubsetSumCard.mono {k : ℕ} {Z₁ Z₂ : Finset ℕ} {targets cards : Fin k → ℕ}
    (hZ : Z₁ ⊆ Z₂) (h : HasKSubsetSumCard k Z₁ targets cards) :
    HasKSubsetSumCard k Z₂ targets cards :=
  let ⟨Y, hsub, hdisj, hsum, hcard⟩ := h
  ⟨Y, fun i ↦ (hsub i).trans hZ, hdisj, hsum, hcard⟩

/-- Filtering `Z` to elements `≤ t` preserves `HasKSubsetSum` whenever all targets are `≤ t`. -/
theorem hasKSubsetSum_filter_le_iff {k : ℕ} {Z : Finset ℕ} {t : ℕ} {targets : Fin k → ℕ}
    (ht : ∀ i, targets i ≤ t) :
    HasKSubsetSum k (Z.filter (· ≤ t)) targets ↔ HasKSubsetSum k Z targets := by
  constructor
  · exact HasKSubsetSum.mono (filter_subset _ _)
  · rintro ⟨Y, hsub, hdisj, hsum⟩
    refine ⟨Y, fun i x hx ↦ mem_filter.mpr ⟨hsub i hx, ?_⟩, hdisj, hsum⟩
    have hle : x ≤ (Y i).sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
    exact hle.trans ((hsum i).le.trans (ht i))

/-- Filtering `Z` to elements `≤ t` preserves `HasKSubsetSumCard` whenever all targets are `≤ t`. -/
theorem hasKSubsetSumCard_filter_le_iff {k : ℕ} {Z : Finset ℕ} {t : ℕ}
    {targets cards : Fin k → ℕ} (ht : ∀ i, targets i ≤ t) :
    HasKSubsetSumCard k (Z.filter (· ≤ t)) targets cards ↔ HasKSubsetSumCard k Z targets cards := by
  constructor
  · exact HasKSubsetSumCard.mono (filter_subset _ _)
  · rintro ⟨Y, hsub, hdisj, hsum, hcard⟩
    refine ⟨Y, fun i x hx ↦ mem_filter.mpr ⟨hsub i hx, ?_⟩, hdisj, hsum, hcard⟩
    have hle : x ≤ (Y i).sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
    exact hle.trans ((hsum i).le.trans (ht i))

/-- Combining disjoint-set solutions across two disjoint sets `A` and `B`. -/
theorem HasKSubsetSum.of_disjoint_union {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B)
    {sA sB : Fin k → ℕ} (hA : HasKSubsetSum k A sA) (hB : HasKSubsetSum k B sB) :
    HasKSubsetSum k (A ∪ B) (sA + sB) := by
  obtain ⟨YA, hYAsub, hYAdisj, hYAsum⟩ := hA
  obtain ⟨YB, hYBsub, hYBdisj, hYBsum⟩ := hB
  refine ⟨fun i ↦ YA i ∪ YB i, fun i ↦ union_subset_union (hYAsub i) (hYBsub i), ?_, fun i ↦ ?_⟩
  · intro i j hij
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hYAdisj hij, hAB.mono (hYAsub i) (hYBsub j)⟩,
      ⟨hAB.symm.mono (hYBsub i) (hYAsub j), hYBdisj hij⟩⟩
  · rw [sum_union (hAB.mono (hYAsub i) (hYBsub i)), hYAsum i, hYBsum i, Pi.add_apply]

/-- Combining cardinality-tracked disjoint-set solutions across two disjoint sets `A` and `B`. -/
theorem HasKSubsetSumCard.of_disjoint_union {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B)
    {sA cA sB cB : Fin k → ℕ}
    (hA : HasKSubsetSumCard k A sA cA) (hB : HasKSubsetSumCard k B sB cB) :
    HasKSubsetSumCard k (A ∪ B) (sA + sB) (cA + cB) := by
  obtain ⟨YA, hYAsub, hYAdisj, hYAsum, hYAcard⟩ := hA
  obtain ⟨YB, hYBsub, hYBdisj, hYBsum, hYBcard⟩ := hB
  refine ⟨fun i ↦ YA i ∪ YB i, fun i ↦ union_subset_union (hYAsub i) (hYBsub i), ?_,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · intro i j hij
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hYAdisj hij, hAB.mono (hYAsub i) (hYBsub j)⟩,
      ⟨hAB.symm.mono (hYBsub i) (hYAsub j), hYBdisj hij⟩⟩
  · rw [sum_union (hAB.mono (hYAsub i) (hYBsub i)), hYAsum i, hYBsum i, Pi.add_apply]
  · rw [card_union_of_disjoint (hAB.mono (hYAsub i) (hYBsub i)), hYAcard i, hYBcard i, Pi.add_apply]

/-- Splitting a `HasKSubsetSum` solution on `A ∪ B` (with `Disjoint A B`) into solutions on
`A` and `B`. -/
theorem HasKSubsetSum.split_disjoint_union {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B)
    {s : Fin k → ℕ} (h : HasKSubsetSum k (A ∪ B) s) :
    ∃ sA sB : Fin k → ℕ, HasKSubsetSum k A sA ∧ HasKSubsetSum k B sB ∧ sA + sB = s := by
  obtain ⟨Y, hsub, hdisj, hsum⟩ := h
  refine ⟨fun i ↦ (Y i ∩ A).sum id, fun i ↦ (Y i ∩ B).sum id, ?_, ?_, ?_⟩
  · exact ⟨fun i ↦ Y i ∩ A, fun i ↦ inter_subset_right,
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left, fun _ ↦ rfl⟩
  · exact ⟨fun i ↦ Y i ∩ B, fun i ↦ inter_subset_right,
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left, fun _ ↦ rfl⟩
  · ext i
    simp only [Pi.add_apply]
    have hdisjAB : Disjoint (Y i ∩ A) (Y i ∩ B) :=
      hAB.mono inter_subset_right inter_subset_right
    rw [← sum_union hdisjAB, ← inter_union_distrib_left, inter_eq_left.mpr (hsub i), hsum i]

/-- Splitting a `HasKSubsetSumCard` solution on `A ∪ B` (with `Disjoint A B`) into solutions on
`A` and `B`. -/
theorem HasKSubsetSumCard.split_disjoint_union {k : ℕ} {A B : Finset ℕ} (hAB : Disjoint A B)
    {s c : Fin k → ℕ} (h : HasKSubsetSumCard k (A ∪ B) s c) :
    ∃ sA cA sB cB : Fin k → ℕ,
      HasKSubsetSumCard k A sA cA ∧ HasKSubsetSumCard k B sB cB ∧
        sA + sB = s ∧ cA + cB = c := by
  obtain ⟨Y, hsub, hdisj, hsum, hcard⟩ := h
  refine ⟨fun i ↦ (Y i ∩ A).sum id, fun i ↦ (Y i ∩ A).card,
    fun i ↦ (Y i ∩ B).sum id, fun i ↦ (Y i ∩ B).card, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i ↦ Y i ∩ A, fun i ↦ inter_subset_right,
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun i ↦ Y i ∩ B, fun i ↦ inter_subset_right,
      fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  · ext i
    simp only [Pi.add_apply]
    have hdisjAB : Disjoint (Y i ∩ A) (Y i ∩ B) :=
      hAB.mono inter_subset_right inter_subset_right
    rw [← sum_union hdisjAB, ← inter_union_distrib_left, inter_eq_left.mpr (hsub i), hsum i]
  · ext i
    simp only [Pi.add_apply]
    have hdisjAB : Disjoint (Y i ∩ A) (Y i ∩ B) :=
      hAB.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hdisjAB, ← inter_union_distrib_left,
      inter_eq_left.mpr (hsub i), hcard i]

/-! ### Coordinate lifts for singletons and buckets -/

/-- Singleton lift `{0} ∪ {e_i(s) | i : Fin k}` in `ℕ^k`. -/
def singletonLift (k s : ℕ) : Finset (Fin k → ℕ) :=
  insert 0 (Finset.univ.image fun i : Fin k ↦ Pi.single i s)

/-- Singleton lift `{0} ∪ {(e_i(s), e_i(1)) | i : Fin k}` in `ℕ^{2k}` (Algorithm 2 leaf,
`main.tex` L339). -/
def singletonLiftCard (k s : ℕ) : Finset (Fin (2 * k) → ℕ) :=
  insert 0 (Finset.univ.image fun i : Fin k ↦ packPair (Pi.single i s) (Pi.single i 1))

/-- Bucket lift `Z'_i ∪ {0}` for a bucket `S ⊆ ℕ` (Algorithm 4, `main.tex` L428). -/
def setLift (k : ℕ) (S : Finset ℕ) : Finset (Fin k → ℕ) :=
  insert 0 (S.biUnion fun s ↦ Finset.univ.image fun i : Fin k ↦ Pi.single i s)

/-- Cardinality-tracked bucket lift `Z'_i ∪ {0}` for a bucket `S ⊆ ℕ`
(Algorithm 8, `main.tex` L689). -/
def setLiftCard (k : ℕ) (S : Finset ℕ) : Finset (Fin (2 * k) → ℕ) :=
  insert 0 (S.biUnion fun s ↦
    Finset.univ.image fun i : Fin k ↦ packPair (Pi.single i s) (Pi.single i 1))

/-- Zero lies in `singletonLift k s`. -/
@[simp] theorem zero_mem_singletonLift (k s : ℕ) : (0 : Fin k → ℕ) ∈ singletonLift k s :=
  mem_insert_self _ _

/-- Zero lies in `singletonLiftCard k s`. -/
@[simp] theorem zero_mem_singletonLiftCard (k s : ℕ) :
    (0 : Fin (2 * k) → ℕ) ∈ singletonLiftCard k s :=
  mem_insert_self _ _

/-- Zero lies in `setLift k S`. -/
@[simp] theorem zero_mem_setLift (k : ℕ) (S : Finset ℕ) : (0 : Fin k → ℕ) ∈ setLift k S :=
  mem_insert_self _ _

/-- Zero lies in `setLiftCard k S`. -/
@[simp] theorem zero_mem_setLiftCard (k : ℕ) (S : Finset ℕ) :
    (0 : Fin (2 * k) → ℕ) ∈ setLiftCard k S :=
  mem_insert_self _ _

/-- Exact characterization of `singletonLiftCard k s` as disjoint subset sums with cardinalities
from `{s}`. -/
theorem mem_singletonLiftCard_iff {k s : ℕ} {v : Fin (2 * k) → ℕ} :
    v ∈ singletonLiftCard k s ↔ HasKSubsetSumCard k {s} (unpackFst v) (unpackSnd v) := by
  classical
  simp only [singletonLiftCard, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i₀, rfl⟩)
    · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k {s}
    · refine ⟨fun i ↦ if i = i₀ then {s} else ∅, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> simp
      · intro i j hij
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · exact absurd (hi.trans hj.symm) hij
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      · intro i
        simp only [unpackFst_packPair, Pi.single_apply]
        split_ifs <;> simp
      · intro i
        simp only [unpackSnd_packPair, Pi.single_apply]
        split_ifs <;> simp
  · rintro ⟨Y, hsub, hdisj, hsum, hcard⟩
    by_cases hall : ∀ i, Y i = ∅
    · left
      rw [← packPair_unpack v]
      have hs : unpackFst v = 0 := by ext i; rw [← hsum i, hall i]; simp
      have hc : unpackSnd v = 0 := by ext i; rw [← hcard i, hall i]; simp
      rw [hs, hc, packPair_zero]
    · right
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hYi₀ : Y i₀ = {s} := by
        rcases Finset.subset_singleton_iff.mp (hsub i₀) with h | h
        · exact absurd h hi₀.ne_empty
        · exact h
      have hother : ∀ i ≠ i₀, Y i = ∅ := by
        intro i hi
        rcases Finset.subset_singleton_iff.mp (hsub i) with h | h
        · exact h
        · exfalso
          have hdj : Disjoint (Y i) (Y i₀) := hdisj hi
          rw [h, hYi₀] at hdj
          exact Finset.disjoint_left.mp hdj (mem_singleton_self s) (mem_singleton_self s)
      refine ⟨i₀, ?_⟩
      rw [← packPair_unpack v]
      congr 1
      · ext i
        rw [← hsum i, Pi.single_apply]
        by_cases hi : i = i₀
        · subst hi; simp [hYi₀]
        · simp [hi, hother i hi]
      · ext i
        rw [← hcard i, Pi.single_apply]
        by_cases hi : i = i₀
        · subst hi; simp [hYi₀]
        · simp [hi, hother i hi]

/-- Every element of `setLift k S` corresponds to a valid `HasKSubsetSum` on `S`. -/
theorem hasKSubsetSum_of_mem_setLift {k : ℕ} {S : Finset ℕ} {v : Fin k → ℕ}
    (hv : v ∈ setLift k S) : HasKSubsetSum k S v := by
  classical
  simp only [setLift, mem_insert, mem_biUnion, mem_image, mem_univ, true_and] at hv
  rcases hv with rfl | ⟨s, hs, i₀, rfl⟩
  · exact hasKSubsetSum_zero k S
  · refine ⟨fun i ↦ if i = i₀ then {s} else ∅, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> simp [hs]
    · intro i j hij
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    · intro i; simp only [Pi.single_apply]; split_ifs <;> simp

/-- Every element of `setLiftCard k S` corresponds to a valid `HasKSubsetSumCard` on `S`. -/
theorem hasKSubsetSumCard_of_mem_setLiftCard {k : ℕ} {S : Finset ℕ} {v : Fin (2 * k) → ℕ}
    (hv : v ∈ setLiftCard k S) : HasKSubsetSumCard k S (unpackFst v) (unpackSnd v) := by
  classical
  simp only [setLiftCard, mem_insert, mem_biUnion, mem_image, mem_univ, true_and] at hv
  rcases hv with rfl | ⟨s, hs, i₀, rfl⟩
  · simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k S
  · refine ⟨fun i ↦ if i = i₀ then {s} else ∅, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> simp [hs]
    · intro i j hij
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    · intro i; simp only [unpackFst_packPair, Pi.single_apply]; split_ifs <;> simp
    · intro i; simp only [unpackSnd_packPair, Pi.single_apply]; split_ifs <;> simp

/-- Membership characterization for `setLift k S`. -/
theorem mem_setLift_iff {k : ℕ} {S : Finset ℕ} {v : Fin k → ℕ} :
    v ∈ setLift k S ↔ v = 0 ∨ ∃ s ∈ S, ∃ i : Fin k, v = Pi.single i s := by
  classical
  simp only [setLift, mem_insert, mem_biUnion, mem_image, mem_univ, true_and]
  exact or_congr_right (exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦ eq_comm)

/-- If `s ∈ S` then `Pi.single i s ∈ setLift k S`. -/
theorem single_mem_setLift {k : ℕ} {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) (i : Fin k) :
    Pi.single i s ∈ setLift k S :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩)

/-- If `s ∈ S` then `packPair (Pi.single i s) (Pi.single i 1) ∈ setLiftCard k S`. -/
theorem single_mem_setLiftCard {k : ℕ} {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) (i : Fin k) :
    packPair (Pi.single i s) (Pi.single i 1) ∈ setLiftCard k S :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩)

/-! ### `$l$-layer` instances (`main.tex` L459) -/

/-- An **$l$-layer instance** (`main.tex` L459): `l ≥ 1` and either `Z ⊆ [t/l, 2t/l]`
or (`Z ⊆ [0, 2t/l]` and `|Z| ≤ l`). -/
def IsLayerInstance (Z : Finset ℕ) (t l : ℕ) : Prop :=
  1 ≤ l ∧
    ((∀ z ∈ Z, (t : ℝ) / l ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * t / l) ∨
      ((∀ z ∈ Z, (z : ℝ) ≤ 2 * t / l) ∧ Z.card ≤ l))

/-- Unfolding characterization of `IsLayerInstance` (not `@[simp]`). -/
theorem isLayerInstance_iff {Z : Finset ℕ} {t l : ℕ} :
    IsLayerInstance Z t l ↔
      1 ≤ l ∧
        ((∀ z ∈ Z, (t : ℝ) / l ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * t / l) ∨
          ((∀ z ∈ Z, (z : ℝ) ≤ 2 * t / l) ∧ Z.card ≤ l)) :=
  Iff.rfl

/-- Every element of an `$l$-layer` instance satisfies `z ≤ 2t / l`. -/
theorem IsLayerInstance.elem_le {Z : Finset ℕ} {t l : ℕ} (h : IsLayerInstance Z t l)
    {z : ℕ} (hz : z ∈ Z) : (z : ℝ) ≤ 2 * t / l := by
  rcases h.2 with h1 | ⟨h2, _⟩
  · exact (h1 z hz).2
  · exact h2 z hz

/-- In an `$l$-layer` instance of positive integers, every subset with sum `≤ t` has
cardinality at most `l` (`main.tex` L460). -/
theorem IsLayerInstance.card_le_of_sum_le {Z : Finset ℕ} {t l : ℕ}
    (h : IsLayerInstance Z t l) (hpos : ∀ z ∈ Z, 0 < z) {Y : Finset ℕ}
    (hYZ : Y ⊆ Z) (hsum : Y.sum id ≤ t) : Y.card ≤ l := by
  rcases h.2 with h1 | ⟨_, hcard⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · have hYempty : Y = ∅ := by
        by_contra hne
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1z : 0 < z := hpos z (hYZ hz)
        have hle : z ≤ Y.sum id := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hz
        omega
      rw [hYempty, card_empty]
      exact Nat.zero_le l
    · have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by have := h.1; omega : 0 < l)
      have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hreal : (Y.card : ℝ) * ((t : ℝ) / l) ≤ (t : ℝ) := by
        calc (Y.card : ℝ) * ((t : ℝ) / l)
            = ∑ _z ∈ Y, ((t : ℝ) / l) := by simp only [sum_const, nsmul_eq_mul]
          _ ≤ ∑ z ∈ Y, (z : ℝ) := Finset.sum_le_sum fun z hz ↦ (h1 z (hYZ hz)).1
          _ = ((Y.sum id : ℕ) : ℝ) := by simp only [Nat.cast_sum, id_eq]
          _ ≤ (t : ℝ) := by exact_mod_cast hsum
      have hcardR : (Y.card : ℝ) ≤ (l : ℝ) := by
        have hdiv : (Y.card : ℝ) * (t : ℝ) ≤ (t : ℝ) * (l : ℝ) := by
          have := mul_le_mul_of_nonneg_right hreal hlpos.le
          rwa [mul_assoc, div_mul_cancel₀ _ hlpos.ne'] at this
        nlinarith
      exact_mod_cast hcardR
  · exact (Finset.card_le_card hYZ).trans hcard

end Papers.arxiv_2112_04244
