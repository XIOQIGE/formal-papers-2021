module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaisar Tulenbaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "On the Lie-solvability of Novikov algebras", arXiv:2112.13457,
   https://arxiv.org/abs/2112.13457, DOI: https://doi.org/10.1142/s0219498823501177. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13457.IdentitiesAndIdeals
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.Algebra.Lie.Solvable

/-!
# Solvability, Right-Nilpotency, and Lie-Solvability of Novikov Algebras

This module formalizes under standard Lean axioms the structural relationship between solvability,
right-nilpotency, and Lie-solvability for non-associative and left Novikov algebras over an
arbitrary commutative ring `R`:

1. **Right-nilpotency implies solvability (`isSolvable_of_isRightNilpotent`,
   `leftPreLie_isSolvable_of_isRightNilpotent`)**: every right-nilpotent non-associative
   `R`-algebra `A` is solvable because `derivedSeries R A m ≤ rightPower R A (m + 1)`.
2. **Shestakov–Zhang theorem (`novikov_isRightNilpotent_of_isSolvable`,
   `novikov_isRightNilpotent_iff_isSolvable`)**: every solvable left Novikov `R`-algebra `N` is
   right-nilpotent, so right-nilpotency and solvability coincide for left Novikov algebras.
   Using right-commutativity `(x * y) * z = (x * z) * y` and left-symmetry of the associator, three
   consecutive right multiplications map `N²` into `(N²)²` and `rightPower R N (3 * s + 2)` into
   the image of `rightPower R (squareSubalgebra R N) (s + 1)`, reducing right-nilpotency of `N` to
   that of `N²` and proceeding by induction on the solvability index.
3. **Lie-solvability bridge (`lie_isSolvable_of_subalgebra_isRightNilpotent`,
   `commSubalgebra_isRightNilpotent_implies_lie_isSolvable`)**: if `S` is any non-unital
   `R`-subalgebra of a left Novikov `R`-algebra `N` containing all commutator brackets `⁅x, y⁆`,
   then `LieAlgebra.derivedSeries R N (k + 1)` is contained in the image of
   `NonAssocAlgebra.derivedSeries R S k`; in particular, over a field `K` of characteristic `≠ 2`,
   right-nilpotency of `commSubalgebra K N h2` implies Lie-solvability of `N`.

## Main declarations

- `subalgebraSubtype`, `subalgebraSubtype_apply`
- `derivedSeries_le_rightPower_succ`, `isSolvable_of_isRightNilpotent`,
  `derivedSeries_le_rightPower_sup_leftMul`, `leftPreLie_isSolvable_of_isRightNilpotent`
- `squareSubalgebra`, `squareSubalgebra_toSubmodule`, `mem_squareSubalgebra_iff`,
  `isRightIdealSubmodule_map_rightPower_square`, `rightPower_square_triple_right_le`,
  `rightPower_le_map_rightPower_square`, `isRightNilpotent_of_squareSubalgebra`,
  `derivedSeries_squareSubalgebra_map_le`, `novikov_isRightNilpotent_of_isSolvable`,
  `novikov_isRightNilpotent_iff_isSolvable`
- `lieDerivedSeries_succ_le_map_derivedSeries`,
  `lie_isSolvable_of_subalgebra_isRightNilpotent`,
  `commSubalgebra_isRightNilpotent_implies_lie_isSolvable`

## Source correspondence

- `main.tex` (Section 1, Section 2 lines 338–341, Section 3
  converse):
  - `isSolvable_of_isRightNilpotent` — every right-nilpotent algebra is solvable (Section 2).
  - `novikov_isRightNilpotent_of_isSolvable` — Shestakov–Zhang theorem (Section 1–2, `\cite{ShZh}`).
  - `commSubalgebra_isRightNilpotent_implies_lie_isSolvable` — converse direction of the main
    equivalence in Abstract and Section 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13457

/-! ### 1. Submodule and subalgebra helpers -/

section SubmoduleHelpers

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- The canonical `R`-linear inclusion of a non-unital `R`-subalgebra `S` into `A`. -/
def subalgebraSubtype (S : NonUnitalSubalgebra R A) : S →ₗ[R] A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem subalgebraSubtype_apply (S : NonUnitalSubalgebra R A) (x : S) :
    subalgebraSubtype S x = (x : A) := by rfl

private theorem range_subalgebraSubtype (S : NonUnitalSubalgebra R A) :
    LinearMap.range (subalgebraSubtype S) = S.toSubmodule := by
  ext x
  simp [subalgebraSubtype]

private theorem mulSubmodule_bot_right (I : Submodule R A) :
    NonAssocAlgebra.mulSubmodule R I ⊥ = ⊥ := by
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro _ _ y hy
  rw [(Submodule.mem_bot R).mp hy, mul_zero]
  exact Submodule.zero_mem ⊥

private theorem mulSubmodule_map_subtype (S : NonUnitalSubalgebra R A) (I J : Submodule R S) :
    (NonAssocAlgebra.mulSubmodule R I J).map (subalgebraSubtype S) =
      NonAssocAlgebra.mulSubmodule R
        (I.map (subalgebraSubtype S)) (J.map (subalgebraSubtype S)) := by
  rw [NonAssocAlgebra.mulSubmodule_def, NonAssocAlgebra.mulSubmodule_def, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, subalgebraSubtype,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨(x : A), ⟨x, hx, rfl⟩, (y : A), ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

private theorem rightPower_succ_le {n : ℕ} (hn : 1 ≤ n) :
    NonAssocAlgebra.rightPower R A (n + 1) ≤ NonAssocAlgebra.rightPower R A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    rw [NonAssocAlgebra.rightPower_succ R A le_rfl, NonAssocAlgebra.rightPower_one]
    exact le_top
  | succ m ih =>
    rw [NonAssocAlgebra.rightPower_succ R A (by omega),
      NonAssocAlgebra.rightPower_succ R A (by omega)]
    exact NonAssocAlgebra.mulSubmodule_mono ih le_rfl

private theorem rightPower_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    NonAssocAlgebra.rightPower R A n ≤ NonAssocAlgebra.rightPower R A m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih =>    exact le_trans (rightPower_succ_le (n := m + d) (by omega)) ih

end SubmoduleHelpers

/-- In any non-associative `R`-algebra `A`, the `m`-th derived power is contained in
`rightPower R A (m + 1)`. -/
theorem derivedSeries_le_rightPower_succ (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (m : ℕ) :
    NonAssocAlgebra.derivedSeries R A m ≤ NonAssocAlgebra.rightPower R A (m + 1) := by
  induction m with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.rightPower_one]
  | succ m ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.rightPower_succ R A (by omega)]
    exact NonAssocAlgebra.mulSubmodule_mono ih le_top

/-- Every right-nilpotent non-associative `R`-algebra is solvable. -/
theorem isSolvable_of_isRightNilpotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : NonAssocAlgebra.IsRightNilpotent R A) :
    NonAssocAlgebra.IsSolvable R A := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k - 1, le_bot_iff.mp ?_⟩
  have hle := derivedSeries_le_rightPower_succ R A (k - 1)
  rwa [Nat.sub_add_cancel hk, hbot] at hle

/-! ### 2. Left pre-Lie algebras: right-nilpotency implies solvability -/

section LeftPreLie

section PrivateLeftPreLie

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

private theorem leftMul_rightPower_mul_top_le {k : ℕ} (hk : 1 ≤ k) :
    NonAssocAlgebra.mulSubmodule R
        (NonAssocAlgebra.rightPower R A k ⊔
          NonAssocAlgebra.mulSubmodule R ⊤ (NonAssocAlgebra.rightPower R A k)) ⊤ ≤
      NonAssocAlgebra.rightPower R A (k + 1) ⊔
        NonAssocAlgebra.mulSubmodule R ⊤ (NonAssocAlgebra.rightPower R A (k + 1)) := by
  rw [NonAssocAlgebra.mulSubmodule_le_iff]
  intro x hx b _
  rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [add_mul]
  refine Submodule.add_mem _ ?_ ?_
  · apply Submodule.mem_sup_left
    rw [NonAssocAlgebra.rightPower_succ R A hk]
    exact NonAssocAlgebra.mul_mem_mulSubmodule hx₁ Submodule.mem_top
  · clear hx x₁ hx₁
    induction hx₂ using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, _, u, hu, rfl⟩
      have hassoc := LeftPreLieRing.assoc_symm a u b
      simp only [associator_apply] at hassoc
      have hrew : (a * u) * b = a * (u * b) + (u * a) * b - u * (a * b) := by
        calc (a * u) * b
            = ((a * u) * b - a * (u * b)) + a * (u * b) := (sub_add_cancel _ _).symm
          _ = ((u * a) * b - u * (a * b)) + a * (u * b) := by rw [hassoc]
          _ = a * (u * b) + (u * a) * b - u * (a * b) := by
            rw [sub_add_eq_add_sub, add_comm]
      rw [hrew]
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · apply Submodule.mem_sup_right
        refine NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top ?_
        rw [NonAssocAlgebra.rightPower_succ R A hk]
        exact NonAssocAlgebra.mul_mem_mulSubmodule hu Submodule.mem_top
      · apply Submodule.mem_sup_left
        refine rightPower_succ_le (n := k + 1) (by omega) ?_
        rw [NonAssocAlgebra.rightPower_succ R A (by omega),
          NonAssocAlgebra.rightPower_succ R A hk]
        exact NonAssocAlgebra.mul_mem_mulSubmodule
          (NonAssocAlgebra.mul_mem_mulSubmodule hu Submodule.mem_top) Submodule.mem_top
      · apply Submodule.mem_sup_left
        rw [NonAssocAlgebra.rightPower_succ R A hk]
        exact NonAssocAlgebra.mul_mem_mulSubmodule hu Submodule.mem_top
    | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ihy₁ ihy₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ihy₁ ihy₂
    | smul r y _ ihy =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ihy

end PrivateLeftPreLie

/-- In any left pre-Lie `R`-algebra `A`, the `m`-th derived power is contained in the sum of
`rightPower R A (m + 1)` and its left `A`-multiple. -/
theorem derivedSeries_le_rightPower_sup_leftMul (R A : Type*) [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (m : ℕ) :
    NonAssocAlgebra.derivedSeries R A m ≤
      NonAssocAlgebra.rightPower R A (m + 1) ⊔
        NonAssocAlgebra.mulSubmodule R ⊤ (NonAssocAlgebra.rightPower R A (m + 1)) := by
  induction m with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.rightPower_one]
    exact le_sup_left
  | succ m ih =>
    rw [NonAssocAlgebra.derivedSeries_succ]
    refine le_trans (NonAssocAlgebra.mulSubmodule_mono ih ih) ?_
    refine le_trans (NonAssocAlgebra.mulSubmodule_mono le_rfl le_top) ?_
    exact leftMul_rightPower_mul_top_le (by omega)

/-- Every right-nilpotent left pre-Lie `R`-algebra is solvable. -/
theorem leftPreLie_isSolvable_of_isRightNilpotent {R A : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] (h : NonAssocAlgebra.IsRightNilpotent R A) :
    NonAssocAlgebra.IsSolvable R A :=
  isSolvable_of_isRightNilpotent h

end LeftPreLie

/-! ### 3. Left Novikov algebras: Shestakov–Zhang theorem -/

section LeftNovikov

/-- The square `N²` of a left Novikov `R`-algebra `N` as a non-unital `R`-subalgebra. -/
def squareSubalgebra (R N : Type*) [CommRing R] [LeftNovikovRing N] [LeftNovikovAlgebra R N] :
    NonUnitalSubalgebra R N :=
  (NonAssocAlgebra.squareSubmodule R N).toNonUnitalSubalgebra fun x y _ _ ↦
    NonAssocAlgebra.mul_mem_squareSubmodule x y

/-- The underlying submodule of `squareSubalgebra R N` is `NonAssocAlgebra.squareSubmodule R N`. -/
theorem squareSubalgebra_toSubmodule (R N : Type*) [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] :
    (squareSubalgebra R N).toSubmodule = NonAssocAlgebra.squareSubmodule R N := by
  rfl

/-- Membership in `squareSubalgebra R N` coincides with membership in
`NonAssocAlgebra.squareSubmodule R N`. -/
@[simp, grind =]
theorem mem_squareSubalgebra_iff {R N : Type*} [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (x : N) :
    x ∈ squareSubalgebra R N ↔ x ∈ NonAssocAlgebra.squareSubmodule R N :=
  Iff.rfl

section SquareRightPowers

variable {R N : Type*} [CommRing R] [LeftNovikovRing N] [LeftNovikovAlgebra R N]

private theorem map_rightPower_square_one :
    (NonAssocAlgebra.rightPower R (squareSubalgebra R N) 1).map
        (subalgebraSubtype (squareSubalgebra R N)) =
      NonAssocAlgebra.squareSubmodule R N := by
  rw [NonAssocAlgebra.rightPower_one, Submodule.map_top, range_subalgebraSubtype,
    squareSubalgebra_toSubmodule]

private theorem map_rightPower_square_succ {s : ℕ} (hs : 1 ≤ s) :
    (NonAssocAlgebra.rightPower R (squareSubalgebra R N) (s + 1)).map
        (subalgebraSubtype (squareSubalgebra R N)) =
      NonAssocAlgebra.mulSubmodule R
        ((NonAssocAlgebra.rightPower R (squareSubalgebra R N) s).map
          (subalgebraSubtype (squareSubalgebra R N)))
        (NonAssocAlgebra.squareSubmodule R N) := by
  rw [NonAssocAlgebra.rightPower_succ R (squareSubalgebra R N) hs,
    mulSubmodule_map_subtype, Submodule.map_top, range_subalgebraSubtype,
    squareSubalgebra_toSubmodule]

/-- For every `s ≥ 1`, the image of the `s`-th right power of `squareSubalgebra R N` inside `N`
is a right ideal submodule of `N`. -/
theorem isRightIdealSubmodule_map_rightPower_square {s : ℕ} (hs : 1 ≤ s) :
    NonAssocAlgebra.IsRightIdealSubmodule R
      ((NonAssocAlgebra.rightPower R (squareSubalgebra R N) s).map
        (subalgebraSubtype (squareSubalgebra R N))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction m with
  | zero =>
    rw [map_rightPower_square_one, NonAssocAlgebra.squareSubmodule_def]
    exact mulSubmodule_isRightIdeal (NonAssocAlgebra.isRightIdealSubmodule_top R)
  | succ m ih =>
    rw [map_rightPower_square_succ (by omega)]
    exact mulSubmodule_isRightIdeal ih

/-- Three consecutive right multiplications send the image of the `s`-th right power of
`squareSubalgebra R N` into the image of its `(s + 1)`-st right power. -/
theorem rightPower_square_triple_right_le {s : ℕ} (hs : 1 ≤ s) {z : N}
    (hz : z ∈ (NonAssocAlgebra.rightPower R (squareSubalgebra R N) s).map
      (subalgebraSubtype (squareSubalgebra R N))) (a b c : N) :
    ((z * a) * b) * c ∈ (NonAssocAlgebra.rightPower R (squareSubalgebra R N) (s + 1)).map
      (subalgebraSubtype (squareSubalgebra R N)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction m generalizing z a b c with
  | zero =>
    rw [map_rightPower_square_one, NonAssocAlgebra.squareSubmodule_def] at hz
    rw [map_rightPower_square_succ le_rfl, map_rightPower_square_one]
    have hR : NonAssocAlgebra.IsRightIdealSubmodule R
        (NonAssocAlgebra.mulSubmodule R
          (NonAssocAlgebra.squareSubmodule R N) (NonAssocAlgebra.squareSubmodule R N)) :=
      mulSubmodule_isRightIdeal
        (mulSubmodule_isRightIdeal (NonAssocAlgebra.isRightIdealSubmodule_top R))
    have hsqR : NonAssocAlgebra.IsRightIdealSubmodule R (NonAssocAlgebra.squareSubmodule R N) :=
      mulSubmodule_isRightIdeal (NonAssocAlgebra.isRightIdealSubmodule_top R)
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, _, y, _, rfl⟩
      have hassoc := LeftPreLieRing.assoc_symm (x * y) a b
      simp only [associator_apply] at hassoc
      have hrew : ((x * y) * a) * b =
          (x * y) * (a * b) + (a * (x * y)) * b - a * ((x * y) * b) := by
        calc ((x * y) * a) * b
            = (((x * y) * a) * b - (x * y) * (a * b)) + (x * y) * (a * b) :=
              (sub_add_cancel _ _).symm
          _ = ((a * (x * y)) * b - a * ((x * y) * b)) + (x * y) * (a * b) := by rw [hassoc]
          _ = (x * y) * (a * b) + (a * (x * y)) * b - a * ((x * y) * b) := by
            rw [sub_add_eq_add_sub, add_comm]
      rw [hrew, sub_mul, add_mul]
      refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hR _ (NonAssocAlgebra.mul_mem_mulSubmodule
          (NonAssocAlgebra.mul_mem_squareSubmodule x y)
          (NonAssocAlgebra.mul_mem_squareSubmodule a b)) c
      · rw [LeftNovikovRing.mul_right_comm a (x * y) b]
        exact hR _ (NonAssocAlgebra.mul_mem_mulSubmodule
          (NonAssocAlgebra.mul_mem_squareSubmodule a b)
          (NonAssocAlgebra.mul_mem_squareSubmodule x y)) c
      · rw [LeftNovikovRing.mul_right_comm a ((x * y) * b) c]
        exact NonAssocAlgebra.mul_mem_mulSubmodule
          (NonAssocAlgebra.mul_mem_squareSubmodule a c)
          (hsqR (x * y) (NonAssocAlgebra.mul_mem_squareSubmodule x y) b)
    | zero =>
      simp only [zero_mul]
      exact Submodule.zero_mem _
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      simp only [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r z _ ih =>
      simp only [smul_mul_assoc]
      exact Submodule.smul_mem _ r ih
  | succ m ih =>
    rw [map_rightPower_square_succ (by omega)] at hz
    rw [map_rightPower_square_succ (by omega)]
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      have hcomm : (((x * y) * a) * b) * c = (((x * a) * b) * c) * y := by
        calc (((x * y) * a) * b) * c
            = (((x * a) * y) * b) * c := by rw [LeftNovikovRing.mul_right_comm x y a]
          _ = (((x * a) * b) * y) * c := by rw [LeftNovikovRing.mul_right_comm (x * a) y b]
          _ = (((x * a) * b) * c) * y := LeftNovikovRing.mul_right_comm ((x * a) * b) y c
      rw [hcomm]
      exact NonAssocAlgebra.mul_mem_mulSubmodule (ih a b c hx) hy
    | zero =>
      simp only [zero_mul]
      exact Submodule.zero_mem _
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      simp only [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r z _ ih =>
      simp only [smul_mul_assoc]
      exact Submodule.smul_mem _ r ih

end SquareRightPowers

/-- For every `s : ℕ`, `rightPower R N (3 * s + 2)` is contained in the image of
`rightPower R (squareSubalgebra R N) (s + 1)`. -/
theorem rightPower_le_map_rightPower_square (R N : Type*) [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (s : ℕ) :
    NonAssocAlgebra.rightPower R N (3 * s + 2) ≤
      (NonAssocAlgebra.rightPower R (squareSubalgebra R N) (s + 1)).map
        (subalgebraSubtype (squareSubalgebra R N)) := by
  induction s with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, map_rightPower_square_one,
      NonAssocAlgebra.rightPower_succ R N le_rfl, NonAssocAlgebra.rightPower_one,
      NonAssocAlgebra.squareSubmodule_def]
  | succ s ih =>
    have hstep : 3 * (s + 1) + 2 = (3 * s + 2) + 1 + 1 + 1 := by omega
    rw [hstep,
      NonAssocAlgebra.rightPower_succ R N (by omega),
      NonAssocAlgebra.rightPower_succ R N (by omega),
      NonAssocAlgebra.rightPower_succ R N (by omega),
      NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu c _
    induction hu using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨v, hv, b, _, rfl⟩
      induction hv using Submodule.span_induction with
      | mem w' hw' =>
        rcases hw' with ⟨z, hz, a, _, rfl⟩
        exact rightPower_square_triple_right_le (by omega) (ih hz) a b c
      | zero =>
        simp only [zero_mul]
        exact Submodule.zero_mem _
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        simp only [add_mul]
        exact Submodule.add_mem _ ih₁ ih₂
      | smul r v _ ihv =>
        simp only [smul_mul_assoc]
        exact Submodule.smul_mem _ r ihv
    | zero =>
      rw [zero_mul]
      exact Submodule.zero_mem _
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r u _ ihu =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r ihu

/-- If the square subalgebra `squareSubalgebra R N` of a left Novikov `R`-algebra `N` is
right-nilpotent, then `N` itself is right-nilpotent. -/
theorem isRightNilpotent_of_squareSubalgebra {R N : Type*} [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (h : NonAssocAlgebra.IsRightNilpotent R (squareSubalgebra R N)) :
    NonAssocAlgebra.IsRightNilpotent R N := by
  rcases h with ⟨k, hk, hbot⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨3 * s + 2, by omega, le_bot_iff.mp ?_⟩
  have hle := rightPower_le_map_rightPower_square R N s
  rwa [hbot, Submodule.map_bot] at hle

/-- The `k`-th derived power of `squareSubalgebra R N` maps into the `(k + 1)`-st derived power
of `N`. -/
theorem derivedSeries_squareSubalgebra_map_le (R N : Type*) [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (k : ℕ) :
    (NonAssocAlgebra.derivedSeries R (squareSubalgebra R N) k).map
        (subalgebraSubtype (squareSubalgebra R N)) ≤
      NonAssocAlgebra.derivedSeries R N (k + 1) := by
  induction k with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, Submodule.map_top, range_subalgebraSubtype,
      squareSubalgebra_toSubmodule, NonAssocAlgebra.derivedSeries_succ,
      NonAssocAlgebra.derivedSeries_zero]
    rfl
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, mulSubmodule_map_subtype,
      NonAssocAlgebra.derivedSeries_succ]
    exact NonAssocAlgebra.mulSubmodule_mono ih ih

/-- **Shestakov–Zhang theorem**: every solvable left Novikov `R`-algebra is right-nilpotent. -/
theorem novikov_isRightNilpotent_of_isSolvable {R N : Type*} [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (h : NonAssocAlgebra.IsSolvable R N) :
    NonAssocAlgebra.IsRightNilpotent R N := by
  rcases h with ⟨m, hm⟩
  induction m generalizing N with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero] at hm
    refine ⟨1, le_rfl, ?_⟩
    rw [NonAssocAlgebra.rightPower_one]
    exact hm
  | succ m ih =>
    have hsub : NonAssocAlgebra.derivedSeries R (squareSubalgebra R N) m = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx0 : subalgebraSubtype (squareSubalgebra R N) x ∈ (⊥ : Submodule R N) :=
        hm ▸ derivedSeries_squareSubalgebra_map_le R N m (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      exact Subtype.ext ((Submodule.mem_bot R).mp hx0)
    exact isRightNilpotent_of_squareSubalgebra (ih hsub)

/-- A left Novikov `R`-algebra is right-nilpotent if and only if it is solvable. -/
theorem novikov_isRightNilpotent_iff_isSolvable {R N : Type*} [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] :
    NonAssocAlgebra.IsRightNilpotent R N ↔ NonAssocAlgebra.IsSolvable R N :=
  ⟨isSolvable_of_isRightNilpotent, novikov_isRightNilpotent_of_isSolvable⟩

end LeftNovikov

/-! ### 4. Lie-solvability bridge -/

section LieSolvable

/-- If `S` is a non-unital `R`-subalgebra of a left Novikov `R`-algebra `N` containing all
commutator brackets `⁅x, y⁆`, then the `(k + 1)`-st Lie derived ideal of `N` is contained in the
image of the `k`-th non-associative derived power of `S`. -/
theorem lieDerivedSeries_succ_le_map_derivedSeries {R N : Type*} [CommRing R] [LeftNovikovRing N]
    [LeftNovikovAlgebra R N] (S : NonUnitalSubalgebra R N)
    (hS : ∀ x y : N, ⁅x, y⁆ ∈ S) (k : ℕ) :
    (LieAlgebra.derivedSeries R N (k + 1) : Submodule R N) ≤
      (NonAssocAlgebra.derivedSeries R S k).map (subalgebraSubtype S) := by
  induction k with
  | zero =>
    rw [LieAlgebra.coe_derivedSeries_one_eq, NonAssocAlgebra.derivedSeries_zero,
      Submodule.map_top, range_subalgebraSubtype, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact hS x y
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieIdeal.toLieSubalgebra_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.mp (ih hx)
    obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp (ih hy)
    refine ⟨x' * y' - y' * x', Submodule.sub_mem _
        (NonAssocAlgebra.mul_mem_mulSubmodule hx' hy')
        (NonAssocAlgebra.mul_mem_mulSubmodule hy' hx'), ?_⟩
    simp only [subalgebraSubtype_apply, Ring.lie_def]
    rfl

/-- If `S` is a right-nilpotent non-unital `R`-subalgebra of a left Novikov `R`-algebra `N`
containing all commutator brackets `⁅x, y⁆`, then `N` is Lie-solvable. -/
theorem lie_isSolvable_of_subalgebra_isRightNilpotent {R N : Type*} [CommRing R]
    [LeftNovikovRing N] [LeftNovikovAlgebra R N] (S : NonUnitalSubalgebra R N)
    (hS : ∀ x y : N, ⁅x, y⁆ ∈ S) (hNil : NonAssocAlgebra.IsRightNilpotent R S) :
    LieAlgebra.IsSolvable N := by
  obtain ⟨k, hk⟩ := isSolvable_of_isRightNilpotent hNil
  refine LieAlgebra.IsSolvable.mk (R := R) (k := k + 1) ?_
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  have hle := lieDerivedSeries_succ_le_map_derivedSeries S hS k
  rwa [hk, Submodule.map_bot] at hle

/-- Over a field `K` of characteristic `≠ 2`, if the commutator ideal `commSubalgebra K N h2` is
right-nilpotent, then `N` is Lie-solvable. -/
theorem commSubalgebra_isRightNilpotent_implies_lie_isSolvable {K N : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) [LeftNovikovRing N] [LeftNovikovAlgebra K N]
    (hNil : NonAssocAlgebra.IsRightNilpotent K (commSubalgebra K N h2)) :
    LieAlgebra.IsSolvable N :=
  lie_isSolvable_of_subalgebra_isRightNilpotent (commSubalgebra K N h2)
    (fun _ _ ↦ (mem_commSubalgebra_iff h2 _).mpr (lie_mem_commSubmodule trivial trivial)) hNil

end LieSolvable

end Papers.arxiv_2112_13457
