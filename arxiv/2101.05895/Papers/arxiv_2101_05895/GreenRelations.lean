module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05895.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Basic

/-!
# Green's Relations, Equivalent Characterization of Regular `𝒟`-Length, and Table Monoids

Formalization of Appendix B (`app:Green`, `main.tex:3077–3253`) and the regular `𝒟`-length table
in Section 1.3 (`sec:regLength`, `main.tex:547–598`) of Ismaël Jecker's
*A Ramsey Theorem for Finite Monoids* (`arXiv:2101.05895`):

- `GreenLLE`, `GreenRLE`, `GreenHLE`, `GreenDLE` and their induced equivalences.
- `DClass`, `IsRegularDClass`, `HasRegularDChain`, `maxRegularDChainLength`.
- `greenHEquiv_of_greenDEquiv_of_greenHLE` (`lemma_Rclass`, `main.tex:3118`).
- `eq_of_isIdempotentElem_of_greenHEquiv` (`lemma_Hclass_idem`, `main.tex:3126`).
- `regularDLength_eq_maxRegularDChainLength` (Proposition in Appendix B, `main.tex:3135`).
- `regularDLength_group`, `regularDLength_maxMonoid`, `PartialTrans`, `card_partialTrans`, and
  `regularDLength_partialTrans` (Section 1.3 table entries for `G`, `H_n`, `T_n`).
-/

public section

namespace Papers.arxiv_2101_05895

section GreenPreorders

/-- Green's `ℒ`-preorder: `m ≤_ℒ m'` iff `m = s * m'` for some `s ∈ M`. -/
def GreenLLE {M : Type*} [Monoid M] (m m' : M) : Prop :=
  ∃ s : M, s * m' = m

/-- Green's `ℛ`-preorder: `m ≤_ℛ m'` iff `m = m' * t` for some `t ∈ M`. -/
def GreenRLE {M : Type*} [Monoid M] (m m' : M) : Prop :=
  ∃ t : M, m' * t = m

/-- Green's `ℋ`-preorder (`main.tex:3092`): `m ≤_ℋ m'` iff `s * m' = m = m' * t` for some
`s, t ∈ M`. -/
def GreenHLE {M : Type*} [Monoid M] (m m' : M) : Prop :=
  ∃ s t : M, s * m' = m ∧ m' * t = m

/-- Green's `𝒟`-preorder (two-sided divisibility `≤_𝒥` / `≤_𝒟`, `main.tex:3097`):
`m ≤_𝒟 m'` iff `m = s * m' * t` for some `s, t ∈ M`. -/
def GreenDLE {M : Type*} [Monoid M] (m m' : M) : Prop :=
  ∃ s t : M, m = s * m' * t

/-- Green's `ℒ`-equivalence. -/
def GreenLEquiv {M : Type*} [Monoid M] (m m' : M) : Prop :=
  GreenLLE m m' ∧ GreenLLE m' m

/-- Green's `ℛ`-equivalence. -/
def GreenREquiv {M : Type*} [Monoid M] (m m' : M) : Prop :=
  GreenRLE m m' ∧ GreenRLE m' m

/-- Green's `ℋ`-equivalence (`main.tex:3104`): symmetric closure of `≤_ℋ`. -/
def GreenHEquiv {M : Type*} [Monoid M] (m m' : M) : Prop :=
  GreenHLE m m' ∧ GreenHLE m' m

/-- Green's `𝒟`-equivalence (`main.tex:3108`): symmetric closure of `≤_𝒟`. -/
def GreenDEquiv {M : Type*} [Monoid M] (m m' : M) : Prop :=
  GreenDLE m m' ∧ GreenDLE m' m

/-- Characterization of `GreenLLE`. -/
theorem greenLLE_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenLLE m m' ↔ ∃ s : M, s * m' = m := Iff.rfl

/-- Characterization of `GreenRLE`. -/
theorem greenRLE_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenRLE m m' ↔ ∃ t : M, m' * t = m := Iff.rfl

/-- Characterization of `GreenHLE`. -/
theorem greenHLE_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenHLE m m' ↔ ∃ s t : M, s * m' = m ∧ m' * t = m := Iff.rfl

/-- Characterization of `GreenDLE`. -/
theorem greenDLE_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenDLE m m' ↔ ∃ s t : M, m = s * m' * t := Iff.rfl

/-- Characterization of `GreenLEquiv`. -/
theorem greenLEquiv_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenLEquiv m m' ↔ GreenLLE m m' ∧ GreenLLE m' m := Iff.rfl

/-- Characterization of `GreenREquiv`. -/
theorem greenREquiv_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenREquiv m m' ↔ GreenRLE m m' ∧ GreenRLE m' m := Iff.rfl

/-- Characterization of `GreenHEquiv`. -/
theorem greenHEquiv_iff {M : Type*} [Monoid M] {m m' : M} :
    GreenHEquiv m m' ↔ GreenHLE m m' ∧ GreenHLE m' m := Iff.rfl

/-- `GreenLLE` is reflexive. -/
theorem greenLLE_refl {M : Type*} [Monoid M] (m : M) : GreenLLE m m :=
  ⟨1, one_mul m⟩

/-- `GreenLLE` is transitive. -/
theorem greenLLE_trans {M : Type*} [Monoid M] {a b c : M}
    (hab : GreenLLE a b) (hbc : GreenLLE b c) : GreenLLE a c := by
  obtain ⟨s, rfl⟩ := hab
  obtain ⟨s', rfl⟩ := hbc
  exact ⟨s * s', mul_assoc s s' c⟩

/-- `GreenRLE` is reflexive. -/
theorem greenRLE_refl {M : Type*} [Monoid M] (m : M) : GreenRLE m m :=
  ⟨1, mul_one m⟩

/-- `GreenRLE` is transitive. -/
theorem greenRLE_trans {M : Type*} [Monoid M] {a b c : M}
    (hab : GreenRLE a b) (hbc : GreenRLE b c) : GreenRLE a c := by
  obtain ⟨t, rfl⟩ := hab
  obtain ⟨t', rfl⟩ := hbc
  exact ⟨t' * t, (mul_assoc c t' t).symm⟩

/-- `GreenDLE` is reflexive. -/
theorem greenDLE_refl {M : Type*} [Monoid M] (m : M) : GreenDLE m m :=
  ⟨1, 1, by simp⟩

/-- `GreenDLE` is transitive. -/
theorem greenDLE_trans {M : Type*} [Monoid M] {a b c : M}
    (hab : GreenDLE a b) (hbc : GreenDLE b c) : GreenDLE a c := by
  obtain ⟨s₁, t₁, rfl⟩ := hab
  obtain ⟨s₂, t₂, rfl⟩ := hbc
  exact ⟨s₁ * s₂, t₂ * t₁, by simp only [mul_assoc]⟩

/-- Every element lies below `1` in `≤_𝒟`. -/
theorem greenDLE_one {M : Type*} [Monoid M] (m : M) : GreenDLE m 1 :=
  ⟨m, 1, by simp⟩

/-- `a * b ≤_𝒟 a` and `a * b ≤_𝒟 b`. -/
theorem greenDLE_mul_left {M : Type*} [Monoid M] (a b : M) : GreenDLE (a * b) b :=
  ⟨a, 1, by simp⟩

/-- `a * b ≤_𝒟 a`. -/
theorem greenDLE_mul_right {M : Type*} [Monoid M] (a b : M) : GreenDLE (a * b) a :=
  ⟨1, b, by simp⟩

/-- `GreenLLE` implies `GreenDLE`. -/
theorem greenDLE_of_greenLLE {M : Type*} [Monoid M] {a b : M} (h : GreenLLE a b) :
    GreenDLE a b := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, 1, by simp⟩

/-- `GreenRLE` implies `GreenDLE`. -/
theorem greenDLE_of_greenRLE {M : Type*} [Monoid M] {a b : M} (h : GreenRLE a b) :
    GreenDLE a b := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨1, t, by simp⟩

/-- Stability of finite monoids on the left: if `m ~_𝒟 m'` and `m ≤_ℒ m'`, then `m ~_ℒ m'`. -/
theorem greenLEquiv_of_greenDEquiv_of_greenLLE {M : Type*} [Monoid M] [Finite M] {m m' : M}
    (hD : GreenDEquiv m m') (hL : GreenLLE m m') : GreenLEquiv m m' := by
  refine ⟨hL, ?_⟩
  obtain ⟨s, rfl⟩ := hL
  obtain ⟨a, b, hab⟩ := hD.2
  have hiter : ∀ k : ℕ, m' = (a * s) ^ k * m' * b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        m' = (a * s) ^ k * m' * b ^ k := ih
        _ = (a * s) ^ k * (a * (s * m') * b) * b ^ k := by rw [← hab]
        _ = ((a * s) ^ k * (a * s)) * m' * (b * b ^ k) := by simp only [mul_assoc]
        _ = (a * s) ^ (k + 1) * m' * b ^ (k + 1) := by rw [pow_succ, pow_succ']
  obtain ⟨p, hp_pos, hp_idem⟩ := exists_pow_isIdempotentElem (a * s)
  have hfix : (a * s) ^ p * m' = m' := by
    calc
      (a * s) ^ p * m' = (a * s) ^ p * ((a * s) ^ p * m' * b ^ p) := by rw [← hiter p]
      _ = ((a * s) ^ p * (a * s) ^ p) * m' * b ^ p := by simp only [mul_assoc]
      _ = (a * s) ^ p * m' * b ^ p := by rw [hp_idem.eq]
      _ = m' := (hiter p).symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos.ne'
  refine ⟨(a * s) ^ r * a, ?_⟩
  calc
    (a * s) ^ r * a * (s * m') = ((a * s) ^ r * (a * s)) * m' := by simp only [mul_assoc]
    _ = (a * s) ^ (r + 1) * m' := by rw [pow_succ]
    _ = m' := hfix

/-- Stability of finite monoids on the right: if `m ~_𝒟 m'` and `m ≤_ℛ m'`, then `m ~_ℛ m'`. -/
theorem greenREquiv_of_greenDEquiv_of_greenRLE {M : Type*} [Monoid M] [Finite M] {m m' : M}
    (hD : GreenDEquiv m m') (hR : GreenRLE m m') : GreenREquiv m m' := by
  refine ⟨hR, ?_⟩
  obtain ⟨t, rfl⟩ := hR
  obtain ⟨a, b, hab⟩ := hD.2
  have hiter : ∀ k : ℕ, m' = a ^ k * m' * (t * b) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        m' = a ^ k * m' * (t * b) ^ k := ih
        _ = a ^ k * (a * (m' * t) * b) * (t * b) ^ k := by rw [← hab]
        _ = (a ^ k * a) * m' * ((t * b) * (t * b) ^ k) := by simp only [mul_assoc]
        _ = a ^ (k + 1) * m' * (t * b) ^ (k + 1) := by rw [pow_succ, pow_succ']
  obtain ⟨q, hq_pos, hq_idem⟩ := exists_pow_isIdempotentElem (t * b)
  have hfix : m' * (t * b) ^ q = m' := by
    calc
      m' * (t * b) ^ q = (a ^ q * m' * (t * b) ^ q) * (t * b) ^ q := by rw [← hiter q]
      _ = a ^ q * m' * ((t * b) ^ q * (t * b) ^ q) := by simp only [mul_assoc]
      _ = a ^ q * m' * (t * b) ^ q := by rw [hq_idem.eq]
      _ = m' := (hiter q).symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
  refine ⟨b * (t * b) ^ r, ?_⟩
  calc
    m' * t * (b * (t * b) ^ r) = m' * ((t * b) * (t * b) ^ r) := by simp only [mul_assoc]
    _ = m' * (t * b) ^ (r + 1) := by rw [pow_succ']
    _ = m' := hfix

/-- **Lemma `lemma_Rclass`** (`main.tex:3118`): if `m` and `m'` lie in the same `𝒟`-class of a
finite monoid `M` and `s * m' = m = m' * t` for some `s, t ∈ M`, then `m ~_ℋ m'`. -/
theorem greenHEquiv_of_greenDEquiv_of_greenHLE {M : Type*} [Monoid M] [Finite M] {m m' : M}
    (hD : GreenDEquiv m m') (hH : GreenHLE m m') : GreenHEquiv m m' := by
  obtain ⟨s, t, hs, ht⟩ := hH
  obtain ⟨_, u, hu⟩ := greenLEquiv_of_greenDEquiv_of_greenLLE hD ⟨s, hs⟩
  obtain ⟨_, v, hv⟩ := greenREquiv_of_greenDEquiv_of_greenRLE hD ⟨t, ht⟩
  exact ⟨⟨s, t, hs, ht⟩, ⟨u, v, hu, hv⟩⟩

/-- **Lemma `lemma_Hclass_idem`** (`main.tex:3126`): each `ℋ`-class of a monoid contains at most
one idempotent element. -/
theorem eq_of_isIdempotentElem_of_greenHEquiv {M : Type*} [Monoid M] {e f : M}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hH : GreenHEquiv e f) : e = f := by
  obtain ⟨⟨s, _, hs, _⟩, ⟨_, v, _, hv⟩⟩ := hH
  have hef1 : e * f = e := by
    rw [← hs, mul_assoc, hf.eq]
  have hef2 : e * f = f := by
    rw [← hv, ← mul_assoc, he.eq]
  exact hef1.symm.trans hef2

end GreenPreorders

section DClasses

/-- The `𝒟`-equivalence setoid on a monoid `M`. -/
@[expose]
def greenDSetoid (M : Type*) [Monoid M] : Setoid M where
  r := GreenDEquiv
  iseqv :=
    { refl := by intro m; exact ⟨greenDLE_refl m, greenDLE_refl m⟩
      symm := by intro _ _ h; exact ⟨h.2, h.1⟩
      trans := by intro _ _ _ h₁ h₂; exact ⟨greenDLE_trans h₁.1 h₂.1, greenDLE_trans h₂.2 h₁.2⟩ }

/-- The type of `𝒟`-classes of a monoid `M`. -/
@[expose]
def DClass (M : Type*) [Monoid M] : Type _ :=
  Quotient (greenDSetoid M)

/-- The `𝒟`-class `𝒟(m)` of an element `m ∈ M`. -/
@[expose]
def dClassOf {M : Type*} [Monoid M] (m : M) : DClass M :=
  Quotient.mk (greenDSetoid M) m

/-- Two elements have the same `𝒟`-class iff they are `𝒟`-equivalent. -/
theorem dClassOf_eq_iff {M : Type*} [Monoid M] {a b : M} :
    dClassOf a = dClassOf b ↔ GreenDEquiv a b :=
  Quotient.eq (r := greenDSetoid M)

/-- `dClassOf` is surjective. -/
theorem dClassOf_surjective {M : Type*} [Monoid M] :
    Function.Surjective (dClassOf (M := M)) :=
  Quotient.exists_rep

instance {M : Type*} [Monoid M] [Finite M] : Finite (DClass M) :=
  Finite.of_surjective dClassOf dClassOf_surjective

instance {M : Type*} [Monoid M] : PartialOrder (DClass M) where
  le := Quotient.lift₂ (s₁ := greenDSetoid M) (s₂ := greenDSetoid M) GreenDLE
    (by
      intro _ _ _ _ h₁ h₂
      exact propext
        ⟨fun h ↦ greenDLE_trans h₁.2 (greenDLE_trans h h₂.1),
         fun h ↦ greenDLE_trans h₁.1 (greenDLE_trans h h₂.2)⟩)
  le_refl D := Quotient.inductionOn (s := greenDSetoid M) D greenDLE_refl
  le_trans D₁ D₂ D₃ := Quotient.inductionOn₃ (s₁ := greenDSetoid M) (s₂ := greenDSetoid M)
    (s₃ := greenDSetoid M) D₁ D₂ D₃ fun _ _ _ ↦ greenDLE_trans
  le_antisymm D₁ D₂ := Quotient.inductionOn₂ (s₁ := greenDSetoid M) (s₂ := greenDSetoid M)
    D₁ D₂ (by intro _ _ h₁ h₂; exact Quotient.sound (s := greenDSetoid M) ⟨h₁, h₂⟩)

/-- Order on `𝒟`-classes agrees with `GreenDLE`. -/
theorem dClassOf_le_iff {M : Type*} [Monoid M] {a b : M} :
    dClassOf a ≤ dClassOf b ↔ GreenDLE a b := by
  rfl

/-- `𝒟(1)` is the top `𝒟`-class of `M`. -/
theorem dClassOf_le_one {M : Type*} [Monoid M] (D : DClass M) : D ≤ dClassOf (1 : M) := by
  obtain ⟨m, rfl⟩ := dClassOf_surjective D
  exact dClassOf_le_iff.mpr (greenDLE_one m)

/-- A `𝒟`-class is regular if it contains at least one idempotent element (`main.tex:3112`). -/
def IsRegularDClass {M : Type*} [Monoid M] (D : DClass M) : Prop :=
  ∃ e : M, dClassOf e = D ∧ IsIdempotentElem e

/-- The top `𝒟`-class `𝒟(1)` is regular. -/
theorem isRegularDClass_one {M : Type*} [Monoid M] : IsRegularDClass (dClassOf (1 : M)) :=
  ⟨1, rfl, IsIdempotentElem.one⟩

/-- Existence of a strictly increasing chain of `ℓ` regular `𝒟`-classes. -/
def HasRegularDChain (M : Type*) [Monoid M] (ℓ : ℕ) : Prop :=
  ∃ D : Fin ℓ → DClass M, StrictMono D ∧ ∀ i : Fin ℓ, IsRegularDClass (D i)

/-- Every monoid has a chain of `1` regular `𝒟`-class (namely `𝒟(1)`). -/
theorem hasRegularDChain_one (M : Type*) [Monoid M] : HasRegularDChain M 1 :=
  ⟨fun _ ↦ dClassOf 1, fun a b hab ↦ absurd (Fin.ext (by omega) : a = b) (ne_of_lt hab),
    fun _ ↦ isRegularDClass_one⟩

/-- Any chain of regular `𝒟`-classes in a finite monoid has length at most `Nat.card (DClass M)`. -/
theorem HasRegularDChain.le_card {M : Type*} [Monoid M] [Finite M] {ℓ : ℕ}
    (h : HasRegularDChain M ℓ) : ℓ ≤ Nat.card (DClass M) := by
  obtain ⟨D, hD, _⟩ := h
  have hle := Nat.card_le_card_of_injective D hD.injective
  simpa using hle

/-- The maximum size of a chain of regular `𝒟`-classes of `M` (Appendix B). -/
noncomputable def maxRegularDChainLength (M : Type*) [Monoid M] : ℕ :=
  sSup { ℓ : ℕ | HasRegularDChain M ℓ }

/-- `maxRegularDChainLength M` is the greatest `ℓ` admitting a chain of `ℓ` regular `𝒟`-classes. -/
theorem isGreatest_maxRegularDChainLength (M : Type*) [Monoid M] [Finite M] :
    IsGreatest { ℓ : ℕ | HasRegularDChain M ℓ } (maxRegularDChainLength M) := by
  have hbdd : BddAbove { ℓ : ℕ | HasRegularDChain M ℓ } :=
    ⟨Nat.card (DClass M), fun _ h ↦ h.le_card⟩
  exact ⟨Nat.sSup_mem ⟨1, hasRegularDChain_one M⟩ hbdd, fun _ h ↦ le_csSup hbdd h⟩

/-- Every max-monoid embedding `H_ℓ ↪ M` yields a strictly increasing chain of `ℓ` regular
`𝒟`-classes (`main.tex:3151–3183`). -/
theorem hasRegularDChain_of_hasMaxMonoidEmbedding {M : Type*} [Monoid M] [Finite M] {ℓ : ℕ}
    (h : HasMaxMonoidEmbedding M ℓ) : HasRegularDChain M ℓ := by
  obtain ⟨hℓ, φ, hφ⟩ := h.exists_hom
  -- Reverse order: `i ↦ 𝒟(φ(ℓ - 1 - i))` is strictly increasing.
  let D : Fin ℓ → DClass M := fun i ↦ dClassOf (φ ⟨⟨ℓ - 1 - i.val, by omega⟩⟩)
  refine ⟨D, ?_, ?_⟩
  · intro i j hij
    set a : MaxMonoid ℓ := ⟨⟨ℓ - 1 - j.val, by omega⟩⟩
    set b : MaxMonoid ℓ := ⟨⟨ℓ - 1 - i.val, by omega⟩⟩
    have hab_lt : a.val < b.val := by
      change ℓ - 1 - j.val < ℓ - 1 - i.val
      omega
    have hmul_ab : a * b = b := by
      apply MaxMonoid.ext
      rw [MaxMonoid.val_mul]
      exact max_eq_right hab_lt.le
    have hmul_ba : b * a = b := by
      apply MaxMonoid.ext
      rw [MaxMonoid.val_mul]
      exact max_eq_left hab_lt.le
    have hφ_ab : φ a * φ b = φ b := by rw [← map_mul, hmul_ab]
    have hφ_ba : φ b * φ a = φ b := by rw [← map_mul, hmul_ba]
    have hle : dClassOf (φ b) ≤ dClassOf (φ a) :=
      dClassOf_le_iff.mpr ⟨1, φ b, by simp [hφ_ab]⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hD_eq : GreenDEquiv (φ b) (φ a) := dClassOf_eq_iff.mp heq
    have hH_eq : GreenHEquiv (φ b) (φ a) :=
      greenHEquiv_of_greenDEquiv_of_greenHLE hD_eq ⟨φ b, φ b, hφ_ba, hφ_ab⟩
    have hba_eq : φ b = φ a :=
      eq_of_isIdempotentElem_of_greenHEquiv ((MaxMonoid.isIdempotentElem b).map φ)
        ((MaxMonoid.isIdempotentElem a).map φ) hH_eq
    have : b = a := hφ hba_eq
    exact (ne_of_lt hab_lt) (congrArg MaxMonoid.val this).symm
  · intro i
    exact ⟨φ ⟨⟨ℓ - 1 - i.val, by omega⟩⟩, rfl, (MaxMonoid.isIdempotentElem _).map φ⟩

/-- Constructing a chain of `m + 1` commuting idempotents in decreasing regular `𝒟`-classes
starting from `1_M` when the top class is `𝒟(1)` (`main.tex:3184–3253`). -/
private lemma exists_idempotent_chain_of_regularDChain {M : Type*} [Monoid M] :
    ∀ (m : ℕ) (D : Fin (m + 1) → DClass M),
      StrictMono D → (∀ i, IsRegularDClass (D i)) → D (Fin.last m) = dClassOf (1 : M) →
      ∃ e : Fin (m + 1) → M,
        e 0 = 1 ∧
        (∀ i : Fin (m + 1), IsIdempotentElem (e i)) ∧
        (∀ i : Fin (m + 1), dClassOf (e i) = D ⟨m - i.val, by omega⟩) ∧
        (∀ i j : Fin (m + 1), i ≤ j → e j * e i = e j ∧ e i * e j = e j)
  | 0, D, _, _, htop => by
    refine ⟨fun _ ↦ 1, rfl, fun _ ↦ IsIdempotentElem.one, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      exact htop.symm
    · intro _ _ _; simp
  | m + 1, D, hD, hreg, htop => by
    -- Apply IH to the top `m + 1` classes `D 1 < ⋯ < D (m + 1)`.
    let D' : Fin (m + 1) → DClass M := fun i ↦ D i.succ
    have hD' : StrictMono D' := fun a b hab ↦ hD (Fin.succ_lt_succ_iff.mpr hab)
    have hreg' : ∀ i, IsRegularDClass (D' i) := fun i ↦ hreg i.succ
    have htop' : D' (Fin.last m) = dClassOf (1 : M) := htop
    obtain ⟨e', he'0, he'_idem, he'_class, he'_mul⟩ :=
      exists_idempotent_chain_of_regularDChain m D' hD' hreg' htop'
    -- Pick an idempotent `f` in `D 0`.
    obtain ⟨f, hf_class, hf_idem⟩ := hreg 0
    -- `D 0 < D 1 = D' 0 = dClassOf (e' (Fin.last m))`, so `f = s * e_m * t`.
    have he'last_class : dClassOf (e' (Fin.last m)) = D 1 := by
      have h := he'_class (Fin.last m)
      have hsub : m - (Fin.last m).val = 0 := Nat.sub_self m
      simpa [D', hsub] using h
    have hle : GreenDLE f (e' (Fin.last m)) := by
      rw [← dClassOf_le_iff, hf_class, he'last_class]
      exact (hD (Fin.zero_lt_one (n := m + 1))).le
    obtain ⟨s, t, hfst⟩ := hle
    set ePrev := e' (Fin.last m)
    have hePrev_idem : IsIdempotentElem ePrev := he'_idem (Fin.last m)
    set eNew : M := ePrev * t * f * s * ePrev
    -- Equation (`equ:JchainHAHA`): `eNew` is idempotent.
    have heNew_idem : IsIdempotentElem eNew := by
      rw [isIdempotentElem_iff]
      dsimp only [eNew]
      calc
        ePrev * t * f * s * ePrev * (ePrev * t * f * s * ePrev)
            = ePrev * t * f * (s * (ePrev * ePrev) * t) * f * s * ePrev := by
              simp only [mul_assoc]
        _ = ePrev * t * f * (s * ePrev * t) * f * s * ePrev := by rw [hePrev_idem.eq]
        _ = ePrev * t * (f * f * f) * s * ePrev := by rw [← hfst]; simp only [mul_assoc]
        _ = ePrev * t * f * s * ePrev := by rw [hf_idem.eq, hf_idem.eq]
    -- Equation (`equ:JchainHAHAHA`): `eNew ~_𝒟 f`, so `dClassOf eNew = D 0`.
    have heNew_class : dClassOf eNew = D 0 := by
      rw [← hf_class, dClassOf_eq_iff]
      refine ⟨⟨ePrev * t, s * ePrev, by dsimp only [eNew]; simp only [mul_assoc]⟩, ⟨s, t, ?_⟩⟩
      dsimp only [eNew]
      calc
        f = f * f * f := by rw [hf_idem.eq, hf_idem.eq]
        _ = (s * ePrev * t) * f * (s * ePrev * t) := by rw [← hfst]
        _ = s * (ePrev * t * f * s * ePrev) * t := by simp only [mul_assoc]
    -- Equation (`equ:Jchain`): `eNew * ePrev = eNew = ePrev * eNew`.
    have heNew_prev : eNew * ePrev = eNew ∧ ePrev * eNew = eNew := by
      constructor
      · dsimp only [eNew]
        rw [mul_assoc, hePrev_idem.eq]
      · dsimp only [eNew]
        simp only [← mul_assoc, hePrev_idem.eq]
    let e : Fin (m + 2) → M := Fin.snoc e' eNew
    have he_castSucc : ∀ i : Fin (m + 1), e i.castSucc = e' i := fun i ↦ by simp [e]
    have he_last : e (Fin.last (m + 1)) = eNew := by simp [e]
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · change e (0 : Fin (m + 1)).castSucc = 1
      rw [he_castSucc, he'0]
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [he_last]; exact heNew_idem
      · rw [he_castSucc]; exact he'_idem i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [he_last, heNew_class]
        congr 1
        exact Fin.ext (by simp)
      · rw [he_castSucc, he'_class i']
        dsimp only [D']
        congr 1
        apply Fin.ext
        have hlt : i'.val ≤ m := Nat.le_of_lt_succ i'.isLt
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        intro hij
        have hj : j = Fin.last (m + 1) := le_antisymm (Fin.le_last j) hij
        subst hj
        rw [he_last]
        exact ⟨heNew_idem.eq, heNew_idem.eq⟩
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          intro _
          rw [he_last, he_castSucc]
          have hprev_i := he'_mul i' (Fin.last m) (Fin.le_last i')
          constructor
          · calc
              eNew * e' i' = (eNew * ePrev) * e' i' := by rw [heNew_prev.1]
              _ = eNew * (ePrev * e' i') := mul_assoc _ _ _
              _ = eNew * ePrev := by rw [hprev_i.1]
              _ = eNew := heNew_prev.1
          · calc
              e' i' * eNew = e' i' * (ePrev * eNew) := by rw [heNew_prev.2]
              _ = (e' i' * ePrev) * eNew := (mul_assoc _ _ _).symm
              _ = ePrev * eNew := by rw [hprev_i.2]
              _ = eNew := heNew_prev.2
        | cast j' =>
          intro hij
          rw [he_castSucc, he_castSucc]
          exact he'_mul i' j' (Fin.castSucc_le_castSucc_iff.mp hij)

/-- **Proposition (Appendix B, `main.tex:3135–3253`)**: for every finite monoid `M`, the regular
`𝒟`-length `L(M)` (maximum size of an embedded max monoid `H_ℓ`) equals the maximum length of a
strictly increasing chain of regular `𝒟`-classes of `M`. -/
theorem regularDLength_eq_maxRegularDChainLength (M : Type*) [Monoid M] [Finite M] :
    regularDLength M = maxRegularDChainLength M := by
  apply le_antisymm
  · exact (isGreatest_maxRegularDChainLength M).2
      (hasRegularDChain_of_hasMaxMonoidEmbedding (hasMaxMonoidEmbedding_regularDLength M))
  · set L := maxRegularDChainLength M
    have hL_ge : 1 ≤ L := (isGreatest_maxRegularDChainLength M).2 (hasRegularDChain_one M)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    have hchain : HasRegularDChain M (m + 1) := by
      have hm' : m + 1 = L := hm.symm
      rw [hm']
      exact (isGreatest_maxRegularDChainLength M).1
    obtain ⟨D, hD, hreg⟩ := hchain
    -- Maximality of `L` forces `D (Fin.last m) = dClassOf 1`.
    have htop : D (Fin.last m) = dClassOf (1 : M) := by
      by_contra hne
      have hlt : D (Fin.last m) < dClassOf (1 : M) :=
        lt_of_le_of_ne (dClassOf_le_one _) hne
      have hlonger : HasRegularDChain M (m + 2) := by
        refine ⟨Fin.snoc D (dClassOf 1), ?_, ?_⟩
        · intro a b
          induction a using Fin.lastCases with
          | last =>
            intro hab
            exact absurd hab (not_lt_of_ge (Fin.le_last b))
          | cast a' =>
            induction b using Fin.lastCases with
            | last =>
              intro _
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact lt_of_le_of_lt (hD.monotone (Fin.le_last a')) hlt
            | cast b' =>
              intro hab
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hD (Fin.castSucc_lt_castSucc_iff.mp hab)
        · intro i
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]; exact isRegularDClass_one
          | cast i' => rw [Fin.snoc_castSucc]; exact hreg i'
      have hle := (isGreatest_maxRegularDChainLength M).2 hlonger
      omega
    obtain ⟨e, he0, _, he_class, he_mul⟩ :=
      exists_idempotent_chain_of_regularDChain m D hD hreg htop
    have hinj : Function.Injective e := by
      intro a b hab
      have hD_eq : D ⟨m - a.val, by omega⟩ = D ⟨m - b.val, by omega⟩ := by
        rw [← he_class a, ← he_class b, hab]
      have hval : m - a.val = m - b.val := congrArg Fin.val (hD.injective hD_eq)
      apply Fin.ext
      omega
    have hemb : HasMaxMonoidEmbedding M (m + 1) :=
      HasMaxMonoidEmbedding.of_hom (MaxMonoid.monoidHomOfChain e he0 he_mul)
        (MaxMonoid.monoidHomOfChain_injective he0 he_mul hinj)
    rw [hm]
    exact le_regularDLength_of_embedding hemb

end DClasses

section TableMonoids

/-- Table entry (`main.tex:573`, `580–581`): every finite group `G` has regular `𝒟`-length `1`. -/
theorem regularDLength_group (G : Type*) [Group G] [Finite G] :
    regularDLength G = 1 := by
  apply le_antisymm
  · rw [regularDLength_le_iff]
    intro ℓ hℓ
    obtain ⟨hℓ_nz, φ, hφ⟩ := hℓ.exists_hom
    by_contra hgt
    have h2 : 2 ≤ ℓ := by omega
    set a : MaxMonoid ℓ := ⟨⟨0, by omega⟩⟩
    set b : MaxMonoid ℓ := ⟨⟨1, by omega⟩⟩
    have ha1 : φ a = 1 := IsIdempotentElem.iff_eq_one.mp ((MaxMonoid.isIdempotentElem a).map φ)
    have hb1 : φ b = 1 := IsIdempotentElem.iff_eq_one.mp ((MaxMonoid.isIdempotentElem b).map φ)
    have hab : a = b := hφ (ha1.trans hb1.symm)
    have h01 : (0 : ℕ) = 1 := congrArg (fun x : MaxMonoid ℓ ↦ x.val.val) hab
    omega
  · exact one_le_regularDLength G

/-- Table entry (`main.tex:573`, `582–585`): the max monoid `H_n` (`n ≥ 1`) has regular `𝒟`-length
`n`. -/
theorem regularDLength_maxMonoid (n : ℕ) [NeZero n] :
    regularDLength (MaxMonoid n) = n := by
  apply le_antisymm
  · simpa [natCard_maxMonoid] using regularDLength_le_natCard (MaxMonoid n)
  · exact le_regularDLength_of_embedding
      (HasMaxMonoidEmbedding.of_hom (MonoidHom.id (MaxMonoid n)) Function.injective_id)

/-- The full partial transformation monoid `T_n` of all partial functions from `Fin n` to `Fin n`
equipped with composition (Sections 1.1 and 1.3, `main.tex:340–359`, `558–598`). -/
@[ext]
structure PartialTrans (n : ℕ) where
  /-- The underlying partial function `Fin n → Option (Fin n)`. -/
  toFun : Fin n → Option (Fin n)
  deriving DecidableEq

instance (n : ℕ) : Fintype (PartialTrans n) :=
  Fintype.ofEquiv (Fin n → Option (Fin n))
    ⟨PartialTrans.mk, PartialTrans.toFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Table entry (`main.tex:569`): the full partial transformation monoid `T_n` has cardinality
`(n + 1) ^ n`. -/
theorem card_partialTrans (n : ℕ) : Fintype.card (PartialTrans n) = (n + 1) ^ n := by
  rw [Fintype.card_congr ⟨PartialTrans.toFun, PartialTrans.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

instance (n : ℕ) : Monoid (PartialTrans n) where
  one := ⟨some⟩
  mul f g := ⟨fun x ↦ (g.toFun x).bind f.toFun⟩
  mul_assoc f g h := by
    apply PartialTrans.ext
    funext x
    exact (Option.bind_assoc (h.toFun x) g.toFun f.toFun).symm
  one_mul f := by
    apply PartialTrans.ext
    funext x
    exact Option.bind_fun_some (f.toFun x)
  mul_one f := by
    apply PartialTrans.ext
    funext x
    rfl

/-- Application of a product of partial transformations. -/
@[simp]
theorem PartialTrans.mul_toFun {n : ℕ} (f g : PartialTrans n) (x : Fin n) :
    (f * g).toFun x = (g.toFun x).bind f.toFun := by
  rfl

/-- Application of the identity partial transformation. -/
@[simp]
theorem PartialTrans.one_toFun {n : ℕ} (x : Fin n) :
    (1 : PartialTrans n).toFun x = some x := by
  rfl

/-- The image (range) of a partial transformation as a `Finset (Fin n)`. -/
def PartialTrans.imageSet {n : ℕ} (f : PartialTrans n) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n ↦ ∃ x : Fin n, f.toFun x = some y

/-- Membership in `PartialTrans.imageSet f`. -/
theorem PartialTrans.mem_imageSet_iff {n : ℕ} {f : PartialTrans n} {y : Fin n} :
    y ∈ f.imageSet ↔ ∃ x : Fin n, f.toFun x = some y := by
  simp [PartialTrans.imageSet]

/-- Rank (image cardinality) is submultiplicative on the left: `|im(f * g)| ≤ |im(f)|`. -/
private lemma PartialTrans.card_imageSet_mul_le_left {n : ℕ} (f g : PartialTrans n) :
    (f * g).imageSet.card ≤ f.imageSet.card := by
  apply Finset.card_le_card
  intro y hy
  rw [PartialTrans.mem_imageSet_iff] at hy ⊢
  obtain ⟨x, hx⟩ := hy
  rw [PartialTrans.mul_toFun] at hx
  cases hg : g.toFun x with
  | none => simp only [hg, Option.bind_none, reduceCtorEq] at hx
  | some z =>
    simp only [hg, Option.bind_some] at hx
    exact ⟨z, hx⟩

/-- Rank (image cardinality) is submultiplicative on the right: `|im(f * g)| ≤ |im(g)|`. -/
private lemma PartialTrans.card_imageSet_mul_le_right {n : ℕ} (f g : PartialTrans n) :
    (f * g).imageSet.card ≤ g.imageSet.card := by
  classical
  have hsub : (f * g).imageSet ⊆ g.imageSet.biUnion
      (fun z ↦ match f.toFun z with | none => ∅ | some y => {y}) := by
    intro y hy
    rw [PartialTrans.mem_imageSet_iff] at hy
    obtain ⟨x, hx⟩ := hy
    rw [PartialTrans.mul_toFun] at hx
    cases hg : g.toFun x with
    | none => simp only [hg, Option.bind_none, reduceCtorEq] at hx
    | some z =>
      simp only [hg, Option.bind_some] at hx
      rw [Finset.mem_biUnion]
      refine ⟨z, PartialTrans.mem_imageSet_iff.mpr ⟨x, hg⟩, ?_⟩
      simp [hx]
  calc
    (f * g).imageSet.card
        ≤ (g.imageSet.biUnion fun z ↦ match f.toFun z with | none => ∅ | some y => {y}).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ z ∈ g.imageSet,
          (match f.toFun z with | none => (∅ : Finset (Fin n)) | some y => {y}).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ g.imageSet, 1 := by
          apply Finset.sum_le_sum
          intro z _
          cases f.toFun z <;> simp
    _ = g.imageSet.card := by simp

/-- If `f ≤_𝒟 g` in `T_n`, then `|im(f)| ≤ |im(g)|`. -/
private lemma PartialTrans.card_imageSet_le_of_greenDLE {n : ℕ} {f g : PartialTrans n}
    (h : GreenDLE f g) : f.imageSet.card ≤ g.imageSet.card := by
  obtain ⟨s, t, rfl⟩ := h
  exact le_trans (PartialTrans.card_imageSet_mul_le_left (s * g) t)
    (PartialTrans.card_imageSet_mul_le_right s g)

/-- Two partial transformations with the same image size are `𝒟`-equivalent (in fact
`f ≤_𝒟 g ↔ |im(f)| ≤ |im(g)|`). -/
private lemma PartialTrans.greenDLE_of_card_imageSet_le {n : ℕ} {f g : PartialTrans n}
    (h : f.imageSet.card ≤ g.imageSet.card) : GreenDLE f g := by
  classical
  -- Inject `f.imageSet` into `g.imageSet` using `Finset.equivFin`.
  let ef := f.imageSet.equivFin
  let eg := g.imageSet.equivFin
  let inj : f.imageSet → g.imageSet := fun y ↦ eg.symm ⟨(ef y).val, lt_of_lt_of_le (ef y).isLt h⟩
  have hinj : Function.Injective inj := by
    intro a b hab
    have hval := congrArg (fun z : g.imageSet ↦ (eg z).val) hab
    simp only [inj, Equiv.apply_symm_apply] at hval
    exact ef.injective (Fin.ext hval)
  -- For each `z ∈ g.imageSet`, choose a preimage under `g`.
  let preG : g.imageSet → Fin n := fun z ↦
    (PartialTrans.mem_imageSet_iff.mp z.property).choose
  have hpreG : ∀ z : g.imageSet, g.toFun (preG z) = some z.val := fun z ↦
    (PartialTrans.mem_imageSet_iff.mp z.property).choose_spec
  -- Define `t(x) = some (preG (inj (f x)))` if `f x = some y`, else `none`.
  let t : PartialTrans n :=
    ⟨fun x ↦ if hx : ∃ y : Fin n, f.toFun x = some y then
      some (preG (inj ⟨hx.choose, PartialTrans.mem_imageSet_iff.mpr ⟨x, hx.choose_spec⟩⟩))
    else none⟩
  -- Define `s(z) = some y` if `z = inj y`, else `none`.
  let s : PartialTrans n :=
    ⟨fun z ↦ if hz : ∃ y : f.imageSet, (inj y).val = z then some hz.choose.val else none⟩
  refine ⟨s, t, ?_⟩
  apply PartialTrans.ext
  funext x
  rw [PartialTrans.mul_toFun]
  cases hf : f.toFun x with
  | none =>
    have hnex : ¬ ∃ y : Fin n, f.toFun x = some y := by simp [hf]
    have ht : t.toFun x = none := dite_eq_right_iff.mpr (fun h ↦ absurd h hnex)
    rw [ht, Option.bind_none]
  | some y =>
    have hex_x : ∃ y₀ : Fin n, f.toFun x = some y₀ := ⟨y, hf⟩
    have hy_choose : hex_x.choose = y := Option.some.inj (hex_x.choose_spec.symm.trans hf)
    set y' : f.imageSet := ⟨y, PartialTrans.mem_imageSet_iff.mpr ⟨x, hf⟩⟩
    have ht : t.toFun x = some (preG (inj y')) := by
      dsimp only [t]
      split_ifs
      congr 3
      exact Subtype.ext hy_choose
    rw [ht, Option.bind_some, PartialTrans.mul_toFun, hpreG (inj y'), Option.bind_some]
    have hex : ∃ w : f.imageSet, (inj w).val = (inj y').val := ⟨y', rfl⟩
    have hs : s.toFun (inj y').val = some y := by
      dsimp only [s]
      split_ifs
      congr 1
      have hchoose_eq : hex.choose = y' := hinj (Subtype.ext hex.choose_spec)
      rw [hchoose_eq]
    rw [hs]

/-- Table entry (`main.tex:573`, `586–597`): the full partial transformation monoid `T_n` has
regular `𝒟`-length `n + 1`. -/
theorem regularDLength_partialTrans (n : ℕ) :
    regularDLength (PartialTrans n) = n + 1 := by
  apply le_antisymm
  · rw [regularDLength_eq_maxRegularDChainLength]
    set L := maxRegularDChainLength (PartialTrans n)
    obtain ⟨D, hD, _⟩ := (isGreatest_maxRegularDChainLength (PartialTrans n)).1
    let rep : Fin L → PartialTrans n := fun i ↦ (dClassOf_surjective (D i)).choose
    have hrep : ∀ i : Fin L, dClassOf (rep i) = D i := fun i ↦
      (dClassOf_surjective (D i)).choose_spec
    let rank : Fin L → Fin (n + 1) := fun i ↦
      ⟨(rep i).imageSet.card, Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ (rep i).imageSet)⟩
    have hrank_strict : StrictMono rank := by
      intro i j hij
      have hlt : dClassOf (rep i) < dClassOf (rep j) := by
        rw [hrep i, hrep j]; exact hD hij
      have hle_card : (rep i).imageSet.card ≤ (rep j).imageSet.card :=
        PartialTrans.card_imageSet_le_of_greenDLE (dClassOf_le_iff.mp hlt.le)
      have hne_card : (rep i).imageSet.card ≠ (rep j).imageSet.card := by
        intro heq
        have hge : GreenDLE (rep j) (rep i) :=
          PartialTrans.greenDLE_of_card_imageSet_le (le_of_eq heq.symm)
        exact not_le_of_gt hlt (dClassOf_le_iff.mpr hge)
      change (rep i).imageSet.card < (rep j).imageSet.card
      omega
    have hcard := Fintype.card_le_of_injective rank hrank_strict.injective
    simpa using hcard
  · -- Lower bound: explicit embedding `H_{n+1} ↪ T_n` sending `i` to identity on `{x | x + i < n}`.
    let e : Fin (n + 1) → PartialTrans n := fun i ↦
      ⟨fun x ↦ if x.val < n - i.val then some x else none⟩
    have he0 : e ⟨0, Nat.succ_pos n⟩ = 1 := by
      apply PartialTrans.ext
      funext x
      simp [e]
    have hmul : ∀ i j : Fin (n + 1), i ≤ j → e j * e i = e j ∧ e i * e j = e j := by
      intro i j hij
      have hle : n - j.val ≤ n - i.val := Nat.sub_le_sub_left (Fin.le_def.mp hij) n
      constructor
      · apply PartialTrans.ext
        funext x
        rw [PartialTrans.mul_toFun]
        by_cases h1 : x.val < n - j.val
        · have h2 : x.val < n - i.val := lt_of_lt_of_le h1 hle
          simp [e, h1, h2]
        · by_cases h2 : x.val < n - i.val <;> simp [e, h1, h2]
      · apply PartialTrans.ext
        funext x
        rw [PartialTrans.mul_toFun]
        by_cases h1 : x.val < n - j.val
        · have h2 : x.val < n - i.val := lt_of_lt_of_le h1 hle
          simp [e, h1, h2]
        · simp [e, h1]
    have hinj : Function.Injective e := by
      intro i j hij
      by_contra hne
      wlog hlt : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) (by omega)
      set x : Fin n := ⟨n - j.val, by omega⟩
      have h1 : (e i).toFun x = some x := by
        have hx : x.val < n - i.val := by dsimp [x]; omega
        simp [e, hx]
      have h2 : (e j).toFun x = none := by
        have hx : ¬ x.val < n - j.val := by dsimp [x]; omega
        simp [e, hx]
      have hEq := congrArg (fun f : PartialTrans n ↦ f.toFun x) hij
      rw [h1, h2] at hEq
      cases hEq
    exact le_regularDLength_of_embedding
      (HasMaxMonoidEmbedding.of_hom (MaxMonoid.monoidHomOfChain e he0 hmul)
        (MaxMonoid.monoidHomOfChain_injective he0 hmul hinj))

end TableMonoids

end Papers.arxiv_2101_05895
