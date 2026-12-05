module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Ogadoa
   Amassayoga, Babatunde Onasanya, Yuming Feng, "Existence theorem of finite Krasner
   hyperfields", arXiv:2104.08888 (v1), https://arxiv.org/abs/2104.08888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08888.Defs
public import PaperLib.Algebra.Hyperstructure.Massouros

import Mathlib.Tactic.NormNum

/-!
# Examples of Krasner Hyperfields (`arXiv:2104.08888v1`, Section 2)

Formalization of Section 2 (`Examples 2.9–2.11`) of *Existence theorem of finite Krasner
hyperfields* (`arXiv:2104.08888v1`), together with source discrepancy witnesses for `Example 2.11`:

1. **Example 2.9 (`KrasnerQuotient`)**: Krasner's multiplicative quotient hyperfield `F / G`
   for a field `F` and subgroup `G ≤ Fˣ`, coset hyperaddition and multiplication laws, the
   predicate `IsKrasnerHyperfield`, and the 2-element specialization `ℚ / ℚˣ`.
2. **Example 2.10 (`FiveElt`)**: complete finite verification that the 5-element tables on
   `{0, 1, a, b, c}` form a `KrasnerHyperfield` (and satisfy `IsKrasnerHyperfield`), with
   `a ^ 4 = 1`, `1 ⊕ b = a ⊕ c = Set.univ`, and `x ⊕ x = {x}` for nonzero `x`.
3. **Example 2.11 (`MassourosHyperfield`)**: Massouros's hyperfield construction on any field `F`
   (including `IsKrasnerHyperfield`), together with general and concrete witnesses for the omitted
   diagonal case `a ⊕ a` when `a ≠ -a` and the `0 ⊕ 0` clause conflict.
-/

public section

namespace Papers.arxiv_2104_08888

private lemma krasnerHyperfield_to_isKrasnerHyperfield_aux {R : Type*}
    [KrasnerHyperfield R] : IsKrasnerHyperfield R := by
  simp only [isKrasnerHyperfield_def, isBilaterallyAbsorbing_def]
  refine ⟨Polygroup.hadd_nonempty, Polygroup.hadd_assoc, AddCanonicalHypergroup.hadd_comm,
    0, 1, Polygroup.zero_hadd,
    fun x ↦ ⟨-x, Polygroup.zero_mem_hadd_neg x, fun y hy ↦ Polygroup.zero_mem_hadd_iff.mp hy⟩,
    fun x y z x' y' hx hy hz ↦ ?_,
    mul_assoc, fun x ↦ ⟨mul_zero x, zero_mul x⟩,
    NonUnitalKrasnerHyperring.isDistributive (R := R),
    mul_comm, fun x ↦ ⟨one_mul x, mul_one x⟩, one_ne_zero,
    fun _ _ hx hy ↦ mul_ne_zero hx hy,
    fun x hx ↦ ⟨x⁻¹, inv_ne_zero hx, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩⟩
  rw [Polygroup.zero_mem_hadd_iff] at hx hy
  subst hx hy
  have hrev := Polygroup.mem_hadd_rev hz
  exact ⟨hrev.2, hrev.1⟩

/-! ### Example 2.9: Krasner Multiplicative Quotient Hyperfields -/

/-- **Example 2.9** (`lines 140–148`, Krasner 1983): given a field `F` and any multiplicative
subgroup `G ≤ Fˣ`, the orbit quotient `KrasnerQuotient G` carries a canonical `KrasnerHyperfield`
structure. -/
@[instance_reducible] noncomputable def quotientKrasnerHyperfield (F : Type*) [Field F]
    (G : Subgroup Fˣ) : KrasnerHyperfield (KrasnerQuotient G) :=
  KrasnerQuotient.instKrasnerHyperfield G

/-- `KrasnerQuotient G` satisfies the raw `IsKrasnerHyperfield` predicate directly via its
canonical `KrasnerHyperfield` structure. -/
theorem quotientKrasnerHyperfield_isKrasnerHyperfield {F : Type*} [Field F] (G : Subgroup Fˣ) :
    IsKrasnerHyperfield (KrasnerQuotient G) :=
  krasnerHyperfield_to_isKrasnerHyperfield_aux

/-- Coset hyperaddition formula in Example 2.9: `aG ⊕ bG` consists of those `cG` expressible as
`c = a * u + b * v` for `u, v ∈ G` (`line 143`). -/
theorem quotientKrasnerHyperfield_hadd_mk {F : Type*} [Field F] (G : Subgroup Fˣ)
    (a b c : F) :
    KrasnerQuotient.mk G c ∈
      HyperAdd.hadd (KrasnerQuotient.mk G a) (KrasnerQuotient.mk G b) ↔
      ∃ u ∈ G, ∃ v ∈ G, c = a * (u : F) + b * (v : F) :=
  KrasnerQuotient.mem_hadd_mk_iff

/-- Set-image coset hyperaddition formula in Example 2.9 (`line 143`):
`aG ⊕ bG = {cG | cG ∈ aG + bG}` expressed as the quotient image of `{a * u + b * v | u, v ∈ G}`. -/
theorem quotientKrasnerHyperfield_hadd_eq_image {F : Type*} [Field F] (G : Subgroup Fˣ)
    (a b : F) :
    HyperAdd.hadd (KrasnerQuotient.mk G a) (KrasnerQuotient.mk G b) =
      KrasnerQuotient.mk G '' {d : F | ∃ u ∈ G, ∃ v ∈ G, d = a * (u : F) + b * (v : F)} := by
  ext q
  refine KrasnerQuotient.ind (fun c ↦ ?_) q
  constructor
  · intro hc
    exact ⟨c, (quotientKrasnerHyperfield_hadd_mk G a b c).mp hc, rfl⟩
  · rintro ⟨d, hd, hdc⟩
    rw [← hdc]
    exact (quotientKrasnerHyperfield_hadd_mk G a b d).mpr hd

/-- Coset multiplication formula in Example 2.9: `aG * bG = (a * b)G` (`line 144`). -/
theorem quotientKrasnerHyperfield_mul_mk {F : Type*} [Field F] (G : Subgroup Fˣ) (a b : F) :
    KrasnerQuotient.mk G a * KrasnerQuotient.mk G b = KrasnerQuotient.mk G (a * b) :=
  KrasnerQuotient.mk_mul G a b

/-- Concrete specialization of Example 2.9 to `ℚ / ℚˣ`, forming a 2-element Krasner hyperfield. -/
theorem quotientKrasnerHyperfield_rat_units_card :
    ∃ hfin : Fintype (KrasnerQuotient (⊤ : Subgroup ℚˣ)),
      @Fintype.card _ hfin = 2 := by
  classical
  let eQ : (ℚˣ ⧸ (⊤ : Subgroup ℚˣ)) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 1
      left_inv := fun q ↦ QuotientGroup.induction_on q fun _ ↦
        (QuotientGroup.eq.mpr (Subgroup.mem_top _)).symm
      right_inv := fun _ ↦ rfl }
  let _ : Fintype (ℚˣ ⧸ (⊤ : Subgroup ℚˣ)) := Fintype.ofEquiv Unit eQ.symm
  have hfin : Fintype (KrasnerQuotient (⊤ : Subgroup ℚˣ)) :=
    Fintype.ofEquiv _ (KrasnerQuotient.equivOptionQuotient (⊤ : Subgroup ℚˣ)).symm
  refine ⟨hfin, ?_⟩
  rw [@KrasnerQuotient.card_eq_index_add_one ℚ _ (⊤ : Subgroup ℚˣ) hfin]
  simp

/-! ### Example 2.10: Explicit 5-Element Krasner Hyperfield -/

namespace FiveElt

/-- Injectivity of `FiveElt.toFin`. -/
theorem toFin_injective : Function.Injective toFin := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

/-- Canonical equivalence `FiveElt ≃ Fin 5`. -/
def equivFin : FiveElt ≃ Fin 5 where
  toFun := toFin
  invFun := ofFin
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- `Fintype` instance on `FiveElt` via `FiveElt.equivFin`. -/
instance instFintype : Fintype FiveElt := Fintype.ofEquiv (Fin 5) equivFin.symm

/-- `FiveElt` has cardinality `5`. -/
@[simp] theorem card_eq : Fintype.card FiveElt = 5 :=
  (Fintype.card_congr equivFin).trans (Fintype.card_fin 5)

/-- Associativity of the finite hyperaddition table `FiveElt.haddFinset`, verified over `Fin 5`. -/
theorem hadd_assoc_finset (x y z : FiveElt) :
    (haddFinset x y).biUnion (haddFinset · z) = (haddFinset y z).biUnion (haddFinset x ·) := by
  have hx : ∀ i j k : Fin 5,
      ((haddFinset (ofFin i) (ofFin j)).biUnion (haddFinset · (ofFin k))).image toFin =
      ((haddFinset (ofFin j) (ofFin k)).biUnion (haddFinset (ofFin i) ·)).image toFin := by
    decide
  have h := hx (toFin x) (toFin y) (toFin z)
  have hleft : ofFin (toFin x) = x := by cases x <;> rfl
  have hmid : ofFin (toFin y) = y := by cases y <;> rfl
  have hright : ofFin (toFin z) = z := by cases z <;> rfl
  rw [hleft, hmid, hright] at h
  ext w
  have hw := congrArg (toFin w ∈ ·) h
  simp only [Finset.mem_image, toFin_injective.eq_iff, exists_eq_right] at hw
  exact hw.to_iff

/-- Reversibility of `FiveElt.haddFinset` with respect to `FiveElt.negTable`. -/
theorem hadd_rev_finset (x y z : FiveElt) :
    z ∈ haddFinset x y → x ∈ haddFinset z (negTable y) ∧ y ∈ haddFinset (negTable x) z := by
  have h : ∀ u v w : FiveElt,
      w ∈ haddFinset u v → u ∈ haddFinset w (negTable v) ∧ v ∈ haddFinset (negTable u) w := by
    decide
  exact h x y z

/-- Left distributivity of `FiveElt.mulTable` over `FiveElt.haddFinset`, verified over `Fin 5`. -/
theorem mul_hadd_finset (x y z : FiveElt) :
    (haddFinset y z).image (mulTable x ·) = haddFinset (mulTable x y) (mulTable x z) := by
  have hx : ∀ i j k : Fin 5,
      ((haddFinset (ofFin j) (ofFin k)).image (fun u ↦ toFin (mulTable (ofFin i) u))) =
      (haddFinset (mulTable (ofFin i) (ofFin j)) (mulTable (ofFin i) (ofFin k))).image toFin := by
    decide
  have h := hx (toFin x) (toFin y) (toFin z)
  have hleft : ofFin (toFin x) = x := by cases x <;> rfl
  have hmid : ofFin (toFin y) = y := by cases y <;> rfl
  have hright : ofFin (toFin z) = z := by cases z <;> rfl
  rw [hleft, hmid, hright] at h
  ext w
  have hw := congrArg (toFin w ∈ ·) h
  simp only [Finset.mem_image, toFin_injective.eq_iff, exists_eq_right] at hw
  simpa only [Finset.mem_image] using hw.to_iff

/-- Right distributivity of `FiveElt.mulTable` over `FiveElt.haddFinset`. -/
theorem hadd_mul_finset (x y z : FiveElt) :
    (haddFinset x y).image (mulTable · z) = haddFinset (mulTable x z) (mulTable y z) := by
  have hcomm : ∀ u v : FiveElt, mulTable u v = mulTable v u := by
    intro u v; cases u <;> cases v <;> rfl
  rw [show (mulTable · z) = (mulTable z ·) from funext (fun u ↦ hcomm u z),
    mul_hadd_finset, hcomm z x, hcomm z y]

private theorem coe_biUnion_left (A : Finset FiveElt) (u : FiveElt) :
    haddRight (A : Set FiveElt) u = ((A.biUnion (haddFinset · u) : Finset FiveElt) : Set FiveElt) :=
  by ext z; simp [haddRight_def, Hyperop.mem_hopRight_iff]

private theorem coe_biUnion_right (u : FiveElt) (B : Finset FiveElt) :
    haddLeft u (B : Set FiveElt) = ((B.biUnion (haddFinset u ·) : Finset FiveElt) : Set FiveElt) :=
  by ext z; simp [haddLeft_def, Hyperop.mem_hopLeft_iff]

/-- Verified `KrasnerHyperfield` instance on the 5-element table `FiveElt` (`Example 2.10`). -/
instance instKrasnerHyperfield : KrasnerHyperfield FiveElt where
  hadd_nonempty x y := by
    refine Finset.coe_nonempty.mpr ?_
    have hx : ∀ i j : Fin 5, (haddFinset (ofFin i) (ofFin j)).Nonempty := by decide
    have hleft : ofFin (toFin x) = x := by cases x <;> rfl
    have hright : ofFin (toFin y) = y := by cases y <;> rfl
    simpa [hleft, hright] using hx (toFin x) (toFin y)
  hadd_assoc x y z := by
    change haddRight (haddFinset x y : Set FiveElt) z = haddLeft x (haddFinset y z : Set FiveElt)
    rw [coe_biUnion_left, coe_biUnion_right, hadd_assoc_finset]
  zero_hadd x := by
    ext z
    simp only [mem_hadd_iff, Set.mem_singleton_iff]
    have h : ∀ u w : FiveElt, w ∈ haddFinset .zero u ↔ w = u := by decide
    exact h x z
  hadd_zero x := by
    ext z
    simp only [mem_hadd_iff, Set.mem_singleton_iff]
    have h : ∀ u w : FiveElt, w ∈ haddFinset u .zero ↔ w = u := by decide
    exact h x z
  mem_hadd_rev {x y z} hz := hadd_rev_finset x y z hz
  hadd_comm x y := by
    ext z
    simp only [mem_hadd_iff]
    have h : ∀ u v w : FiveElt, w ∈ haddFinset u v ↔ w ∈ haddFinset v u := by decide
    exact h x y z
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  zero_mul x := by cases x <;> rfl
  mul_zero x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  exists_pair_ne := ⟨.zero, .one, FiveElt.noConfusion⟩
  inv_zero := rfl
  mul_inv_cancel x hx := by
    change mulTable x (invTable x) = .one
    cases x with
    | zero => exact (hx rfl).elim
    | _ => rfl
  mul_hadd x y z := by
    change ((mulTable x ·) '' (haddFinset y z : Set FiveElt)) =
      (haddFinset (mulTable x y) (mulTable x z) : Set FiveElt)
    rw [← Finset.coe_image, mul_hadd_finset]
  hadd_mul x y z := by
    change ((mulTable · z) '' (haddFinset x y : Set FiveElt)) =
      (haddFinset (mulTable x z) (mulTable y z) : Set FiveElt)
    rw [← Finset.coe_image, hadd_mul_finset]

/-- In `Example 2.10`, `1 ⊕ b = Set.univ`. -/
theorem hadd_one_b : HyperAdd.hadd (1 : FiveElt) .b = Set.univ := by
  ext z
  simp only [mem_hadd_iff, Set.mem_univ, iff_true]
  have h : ∀ w : FiveElt, w ∈ haddFinset 1 .b := by decide
  exact h z

/-- In `Example 2.10`, `a ⊕ c = Set.univ`. -/
theorem hadd_a_c : HyperAdd.hadd FiveElt.a FiveElt.c = Set.univ := by
  ext z
  simp only [mem_hadd_iff, Set.mem_univ, iff_true]
  have h : ∀ w : FiveElt, w ∈ haddFinset .a .c := by decide
  exact h z

/-- In `Example 2.10`, `a ^ 2 = b`, `a ^ 3 = c`, and `a ^ 4 = 1`. -/
theorem a_pow_four :
    FiveElt.a ^ 2 = FiveElt.b ∧ FiveElt.a ^ 3 = FiveElt.c ∧ FiveElt.a ^ 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change mulTable .a .a = .b; rfl
  · change mulTable (mulTable .a .a) .a = .c; rfl
  · change mulTable (mulTable (mulTable .a .a) .a) .a = .one; rfl

/-- In `Example 2.10`, every nonzero element satisfies `x ⊕ x = {x}` (distinguishing it from
weak hyperfields of order `5`, where `x ⊕ x = Set.univ`). -/
theorem hadd_self_of_ne_zero {x : FiveElt} (hx : x ≠ 0) :
    HyperAdd.hadd x x = {x} := by
  ext z
  simp only [mem_hadd_iff, Set.mem_singleton_iff]
  have h : ∀ u w : FiveElt, u ≠ 0 → (w ∈ haddFinset u u ↔ w = u) := by decide
  exact h x z hx

/-- `FiveElt` satisfies the raw `IsKrasnerHyperfield` predicate (`Definition 2.8`) directly via
its verified `KrasnerHyperfield` structure. -/
theorem isKrasnerHyperfield : IsKrasnerHyperfield FiveElt :=
  krasnerHyperfield_to_isKrasnerHyperfield_aux

end FiveElt

/-! ### Example 2.11: Massouros Hyperfields and Self-Sum / Zero-Clause Witnesses -/

/-- **Example 2.11** (``, `lines 177–181`, Massouros 1985): for every field `F`,
`MassourosHyperfield F` equips `F` with a `KrasnerHyperfield` structure (using the complete
branching `y ≠ -x` on `x, y ∈ F*` rather than `x ≠ y`). -/
@[instance_reducible] def massourosHyperfield (F : Type*) [Field F] :
    KrasnerHyperfield (MassourosHyperfield F) :=
  MassourosHyperfield.instKrasnerHyperfield

/-- `MassourosHyperfield F` satisfies the raw `IsKrasnerHyperfield` predicate directly via its
canonical `KrasnerHyperfield` structure. -/
theorem massourosHyperfield_isKrasnerHyperfield (F : Type*) [Field F] :
    IsKrasnerHyperfield (MassourosHyperfield F) :=
  krasnerHyperfield_to_isKrasnerHyperfield_aux

/-- Non-opposite nonzero sum in `MassourosHyperfield F`: `x ⊕ y = {x, y, x + y}`. -/
theorem massourosHyperfield_hadd_ne_neg {F : Type*} [Field F] {x y : MassourosHyperfield F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : y ≠ -x) :
    HyperAdd.hadd x y = {x, y, ⟨x.val + y.val⟩} :=
  MassourosHyperfield.hadd_of_ne_zero_of_ne_neg hx hy hne

/-- Opposite nonzero sum in `MassourosHyperfield F`: `x ⊕ (-x) = Set.univ`. -/
theorem massourosHyperfield_hadd_neg {F : Type*} [Field F] {x : MassourosHyperfield F}
    (hx : x ≠ 0) : HyperAdd.hadd x (-x) = Set.univ :=
  MassourosHyperfield.hadd_neg_of_ne_zero hx

/-- Left scalar identity `0 ⊕ x = {x}` in `MassourosHyperfield F`. -/
theorem massourosHyperfield_zero_hadd {F : Type*} [Field F] (x : MassourosHyperfield F) :
    HyperAdd.hadd 0 x = {x} :=
  MassourosHyperfield.zero_hadd x

/-- Right scalar identity `x ⊕ 0 = {x}` in `MassourosHyperfield F`. -/
theorem massourosHyperfield_hadd_zero {F : Type*} [Field F] (x : MassourosHyperfield F) :
    HyperAdd.hadd x 0 = {x} :=
  MassourosHyperfield.hadd_zero x

/-- Source discrepancy witness for `Example 2.11` (`line 178`) over `ℚ`:
`a = 1 : ℚ` satisfies `a ≠ 0`, `a = a`, and `a ≠ -a`, falling outside the literal clauses of
Example 2.11, whereas `MassourosHyperfield ℚ` sets `1 ⊕ 1 = {1, 2}`. -/
theorem example_2_11_self_sum_unspecified_rat :
    ∃ a : ℚ, a ≠ 0 ∧ a = a ∧ a ≠ -a ∧
      HyperAdd.hadd (⟨a⟩ : MassourosHyperfield ℚ) ⟨a⟩ = {⟨1⟩, ⟨2⟩} := by
  refine ⟨1, one_ne_zero, rfl, by norm_num, ?_⟩
  have h1ne : (⟨1⟩ : MassourosHyperfield ℚ) ≠ 0 := fun h ↦
    one_ne_zero (congrArg MassourosHyperfield.val h)
  have h1neg : (⟨1⟩ : MassourosHyperfield ℚ) ≠ -⟨1⟩ := fun h ↦ by
    have h1 : (1 : ℚ) = -1 := congrArg MassourosHyperfield.val h
    norm_num at h1
  refine (MassourosHyperfield.hadd_of_ne_zero_of_ne_neg h1ne h1ne h1neg).trans ?_
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, MassourosHyperfield.ext_iff]
  have h12 : (1 : ℚ) + 1 = 2 := by norm_num
  rw [h12]
  exact ⟨fun h ↦ h.elim .inl (fun h' ↦ h'.elim .inl .inr),
    fun h ↦ h.elim .inl (fun h' ↦ .inr (.inr h'))⟩

/-- Finite-field source discrepancy witness for `Example 2.11` (`line 178`) over `ZMod 3`:
`a = 1 : ZMod 3` satisfies `a ≠ 0`, `a = a`, and `a ≠ -a`, falling outside the literal clauses of
Example 2.11, whereas `MassourosHyperfield (ZMod 3)` sets `1 ⊕ 1 = {1, 2}`. -/
theorem example_2_11_self_sum_unspecified_zmod3 :
    ∃ a : ZMod 3, a ≠ 0 ∧ a = a ∧ a ≠ -a ∧
      HyperAdd.hadd (⟨a⟩ : MassourosHyperfield (ZMod 3)) ⟨a⟩ = {⟨1⟩, ⟨2⟩} := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨1, by decide, rfl, by decide, ?_⟩
  ext z
  simp only [MassourosHyperfield.mem_hadd_iff, MassourosHyperfield.ext_iff,
    MassourosHyperfield.val_zero, MassourosHyperfield.val_neg, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h1ne0 : (1 : ZMod 3) ≠ 0 := by decide
  have h1neneg : (1 : ZMod 3) ≠ -1 := by decide
  have h1neM : (⟨1⟩ : MassourosHyperfield (ZMod 3)) ≠ 0 := fun h ↦
    h1ne0 (congrArg MassourosHyperfield.val h)
  have h1nenegM : (⟨1⟩ : MassourosHyperfield (ZMod 3)) ≠ -⟨1⟩ := fun h ↦
    h1neneg (congrArg MassourosHyperfield.val h)
  have h12 : (1 : ZMod 3) + 1 = 2 := by decide
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h | h | h⟩)
    · exact absurd h h1ne0
    · exact absurd h h1ne0
    · exact absurd h h1neneg
    · exact .inl h
    · exact .inl h
    · exact .inr (h.trans h12)
  · rintro (h | h)
    · exact .inr (.inr (.inr ⟨h1neM, h1neM, h1nenegM, .inl h⟩))
    · exact .inr (.inr (.inr ⟨h1neM, h1neM, h1nenegM, .inr (.inr (h.trans h12.symm))⟩))

/-- Clause conflict at `0 ⊕ 0` in `Example 2.11` (`line 179`): the scalar identity clause gives
`0 ⊕ 0 = {0}`, whereas instantiating `a ⊕ a' = F` at `a = 0` would require `{0} = F`, impossible
since `1 ≠ 0` in every field `F`. -/
theorem example_2_11_zero_clause_conflict (F : Type*) [Field F] :
    HyperAdd.hadd (0 : MassourosHyperfield F) 0 = {(0 : MassourosHyperfield F)} ∧
      ({(0 : MassourosHyperfield F)} : Set (MassourosHyperfield F)) ≠ Set.univ :=
  ⟨MassourosHyperfield.zero_hadd 0, fun h ↦
    one_ne_zero (congrArg MassourosHyperfield.val (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ 1)))⟩

private lemma massouros_rat_self_sum_mem (q : ℚ) (hq : q ≠ 0) :
    (⟨q + q⟩ : MassourosHyperfield ℚ) ∈
      HyperAdd.hadd (⟨q⟩ : MassourosHyperfield ℚ) ⟨q⟩ := by
  have hq0 : (⟨q⟩ : MassourosHyperfield ℚ) ≠ 0 := fun h ↦
    hq (congrArg MassourosHyperfield.val h)
  have hqneg : (⟨q⟩ : MassourosHyperfield ℚ) ≠ -⟨q⟩ := fun h ↦
    hq (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (congrArg MassourosHyperfield.val h)))
  exact MassourosHyperfield.mem_hadd_iff.mpr (.inr (.inr (.inr ⟨hq0, hq0, hqneg, .inr (.inr rfl)⟩)))

/-- Associativity witness for `Example 2.11` over `ℚ`: `2 ∈ 1 ⊕ 1` and `4 ∈ (1 ⊕ 1) ⊕ 2`. -/
theorem example_2_11_self_sum_forced_by_assoc :
    (⟨2⟩ : MassourosHyperfield ℚ) ∈ HyperAdd.hadd (⟨1⟩ : MassourosHyperfield ℚ) ⟨1⟩ ∧
      (⟨4⟩ : MassourosHyperfield ℚ) ∈
        haddRight (HyperAdd.hadd (⟨1⟩ : MassourosHyperfield ℚ) ⟨1⟩) ⟨2⟩ := by
  have h2 : (⟨2⟩ : MassourosHyperfield ℚ) ∈
      HyperAdd.hadd (⟨1⟩ : MassourosHyperfield ℚ) ⟨1⟩ := by
    simpa [show (1 : ℚ) + 1 = 2 by norm_num] using massouros_rat_self_sum_mem 1 one_ne_zero
  have h4 : (⟨4⟩ : MassourosHyperfield ℚ) ∈
      HyperAdd.hadd (⟨2⟩ : MassourosHyperfield ℚ) ⟨2⟩ := by
    simpa [show (2 : ℚ) + 2 = 4 by norm_num] using massouros_rat_self_sum_mem 2 (by norm_num)
  exact ⟨h2, mem_haddRight_iff.mpr ⟨⟨2⟩, h2, h4⟩⟩

/-- Direct inconsistency of the literal clauses `0 ⊕ a = {a}` and `a ⊕ (-a) = F` of Example 2.11
on every field `F`: instantiating both at `a = 0` yields `{0} = Set.univ`, contradicting `1 ≠ 0`. -/
theorem example_2_11_literal_clauses_inconsistent (F : Type*) [Field F]
    (hadd : F → F → Set F) (hz : ∀ a : F, hadd 0 a = {a})
    (hneg : ∀ a : F, hadd a (-a) = Set.univ) : False := by
  have h0 := hz 0
  have hn := hneg 0
  rw [neg_zero] at hn
  have heq : ({0} : Set F) = Set.univ := h0.symm.trans hn
  exact one_ne_zero (Set.mem_singleton_iff.mp (heq ▸ Set.mem_univ (1 : F)))

/-- General diagonal-clause gap in Example 2.11: whenever `1 + 1 ≠ 0` in a field `F`, the element
`a = 1` satisfies `a ≠ 0`, `¬ (a ≠ a)`, and `a ≠ -a`, falling outside all three literal clauses. -/
theorem example_2_11_literal_clauses_gap (F : Type*) [Field F] (h2 : (1 + 1 : F) ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ¬ (a ≠ a) ∧ a ≠ -a :=
  ⟨1, one_ne_zero, not_not.mpr rfl, fun h ↦ h2 (eq_neg_iff_add_eq_zero.mp h)⟩

end Papers.arxiv_2104_08888
