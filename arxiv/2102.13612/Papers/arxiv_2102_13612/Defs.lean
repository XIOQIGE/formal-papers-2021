module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.InverseHull
public import PaperLib.GroupTheory.Semigroup.InversePremorphism

/-!
# Preliminaries and Inverse Hulls with Zero (§2)

This module formalizes Section 2 (*Preliminaries*, lines 116–139) of Beaupré, Dickson, Milan,
and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Inverse semigroups, Green's relations, and combinatoriality (§2)**:
   `InverseSemigroupWithZero`, strict natural partial order `NaturalLT`, idempotent order
   identities, the combinatoriality criterion `isCombinatorial_iff_forall_star_mul_self_eq`,
   Green's $\mathcal{D}$-relation sandwich characterization
   `greenD_iff_exists_mul_star_sandwich`, and idempotent upset/downset operators
   `idempotentUpset`, `idempotentDownset`, `principalDownset`, and `IsMutuallyOrthogonal`.
2. **Left-composition partial bijections with zero and inverse hulls (§2)**:
   scoped `Zero`, `SemigroupWithZero`, and `InverseSemigroupWithZero` instances on `PartialPerm X`
   and `(PartialPerm X)ᵐᵒᵖ`, left partial identities `leftPartialId`, $0$-left cancellative
   semigroups `IsZeroLeftCancel` and $0$-cancellative semigroups `IsZeroCancel`, the partial
   bijections `hullTheta` on `{x : S // x ≠ 0}`, and the inverse hull `ZeroInverseHull`.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup

/-! ### 1. Inverse Semigroup Order, Combinatoriality, and Green's Relations (§2) -/

/-- An inverse semigroup with a two-sided absorbing zero element `0`. Combining `InverseSemigroup`
and `SemigroupWithZero` in a single class avoids `[Mul H]` instance diamonds. -/
class InverseSemigroupWithZero (H : Type*) extends InverseSemigroup H, SemigroupWithZero H

section InverseSemigroupPreliminaries

variable {S : Type*} [InverseSemigroup S]

/-- Strict natural partial order $a < b$ on an inverse semigroup $S$. -/
def NaturalLT (a b : S) : Prop := NaturalLE a b ∧ a ≠ b

lemma naturalLT_def (a b : S) : NaturalLT a b = (NaturalLE a b ∧ a ≠ b) := by rfl

@[simp]
theorem naturalLT_iff {a b : S} : NaturalLT a b ↔ NaturalLE a b ∧ a ≠ b := Iff.rfl

theorem NaturalLT.naturalLE {a b : S} (h : NaturalLT a b) : NaturalLE a b := h.1

theorem NaturalLT.ne {a b : S} (h : NaturalLT a b) : a ≠ b := h.2

theorem NaturalLT.not_naturalLE {a b : S} (h : NaturalLT a b) : ¬ NaturalLE b a :=
  fun hba ↦ h.2 (NaturalLE.antisymm h.1 hba)

theorem NaturalLT.trans_le {a b c : S} (hab : NaturalLT a b) (hbc : NaturalLE b c) :
    NaturalLT a c :=
  ⟨hab.1.trans hbc, fun hac ↦ hab.not_naturalLE (hac ▸ hbc)⟩

theorem NaturalLE.trans_lt {a b c : S} (hab : NaturalLE a b) (hbc : NaturalLT b c) :
    NaturalLT a c :=
  ⟨hab.trans hbc.1, fun hac ↦ hbc.not_naturalLE (hac ▸ hab)⟩

theorem NaturalLT.trans {a b c : S} (hab : NaturalLT a b) (hbc : NaturalLT b c) :
    NaturalLT a c :=
  hab.trans_le hbc.1

/-- On idempotents $e, f \in E(S)$, the natural partial order satisfies $e \le f \iff e = f e$. -/
theorem naturalLE_idempotent_iff_eq_mul {e f : S} (he : e ∈ idempotents S) :
    NaturalLE e f ↔ e = f * e := by
  rw [naturalLE_iff, star_eq_self_of_mem_idempotents he, mul_assoc, mem_idempotents_iff.mp he]

/-- On idempotents $e, f \in E(S)$, $e \le f \iff e = e f$. -/
theorem naturalLE_idempotent_iff_mul_eq {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : NaturalLE e f ↔ e = e * f := by
  rw [naturalLE_idempotent_iff_eq_mul he, InverseSemigroup.comm_of_idempotent hf he]

/-- For any idempotents $e, f \in E(S)$, the product $e f$ satisfies $e f \le e$. -/
theorem naturalLE_mul_left_of_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : NaturalLE (e * f) e := by
  rw [naturalLE_idempotent_iff_eq_mul (mul_mem_idempotents he hf), ← mul_assoc,
    mem_idempotents_iff.mp he]

/-- For any idempotents $e, f \in E(S)$, the product $e f$ satisfies $e f \le f$. -/
theorem naturalLE_mul_right_of_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) : NaturalLE (e * f) f := by
  rw [InverseSemigroup.comm_of_idempotent he hf]
  exact naturalLE_mul_left_of_idempotents hf he

/-- For any $s \in S$ and idempotent $e \in E(S)$, $s e s^*$ is an idempotent. -/
theorem conj_star_right_mem_idempotents (s : S) {e : S} (he : e ∈ idempotents S) :
    s * e * star s ∈ idempotents S := by
  simpa only [star_star] using InverseSemigroup.conj_mem_idempotents (star s) he

/-- For any $s \in S$ and idempotent $e \in E(S)$, $s e s^* \le s s^*$. -/
theorem naturalLE_conj_star_right (s : S) {e : S} (he : e ∈ idempotents S) :
    NaturalLE (s * e * star s) (s * star s) := by
  rw [naturalLE_idempotent_iff_eq_mul (conj_star_right_mem_idempotents s he)]
  calc
    s * e * star s = (s * star s * s) * e * star s := by rw [InverseSemigroup.mul_star_mul_self]
    _ = (s * star s) * (s * e * star s) := by simp only [mul_assoc]

/-- For any $s \in S$ and idempotent $e \in E(S)$, $s^* e s \le s^* s$. -/
theorem naturalLE_conj_star_left (s : S) {e : S} (he : e ∈ idempotents S) :
    NaturalLE (star s * e * s) (star s * s) := by
  simpa only [star_star] using naturalLE_conj_star_right (star s) he

/-- **Section 2 combinatoriality criterion**: an inverse semigroup $S$ is combinatorial
($s \mathrel{\mathcal{H}} t \implies s = t$) if and only if $s^* s = s s^*$ implies $s \in E(S)$
for all $s \in S$. -/
theorem isCombinatorial_iff_forall_star_mul_self_eq :
    IsCombinatorial S ↔ ∀ s : S, star s * s = s * star s → s ∈ idempotents S := by
  rw [isCombinatorial_iff]
  refine ⟨fun hcomb s hs ↦ ?_, fun hidem s t hst ↦ ?_⟩
  · have he : s * star s ∈ idempotents S := mul_star_self_mem_idempotents s
    have hH : GreenH s (s * star s) := by
      rw [greenH_iff, greenL_iff_star_mul_eq, greenR_iff_mul_star_eq,
        star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]
      exact ⟨hs, rfl⟩
    exact hcomb hH ▸ he
  · rw [greenH_iff, greenL_iff_star_mul_eq, greenR_iff_mul_star_eq] at hst
    rcases hst with ⟨hL, hR⟩
    let x : S := s * star t
    have hx_right : x * star x = s * star s := by
      dsimp only [x]
      rw [star_mul, star_star, mul_assoc s (star t), ← mul_assoc (star t) t, ← hL,
        InverseSemigroup.star_mul_self_mul_star]
    have hx_left : star x * x = s * star s := by
      dsimp only [x]
      rw [star_mul, star_star, mul_assoc t (star s), ← mul_assoc (star s) s, hL,
        InverseSemigroup.star_mul_self_mul_star, ← hR]
    have hx_idem : x ∈ idempotents S := hidem x (hx_left.trans hx_right.symm)
    have hx_eq : s * star t = t * star t := by
      calc
        s * star t = x * star x := by
          rw [star_eq_self_of_mem_idempotents hx_idem, mem_idempotents_iff.mp hx_idem]
        _ = t * star t := hx_right.trans hR
    calc
      s = s * (star s * s) := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
      _ = (s * star t) * t := by rw [hL, mul_assoc]
      _ = t * star t * t := by rw [hx_eq]
      _ = t := InverseSemigroup.mul_star_mul_self t

/-- **Section 2 Green's $\mathcal{D}$-relation characterization** on an inverse semigroup $S$:
$s \mathrel{\mathcal{D}} t$ if and only if there exist $a, b \in S$ such that
$a^* a = t^* t$, $a a^* = s^* s$, $b^* b = t t^*$, $b b^* = s s^*$, and $t = b^* s a$. -/
theorem greenD_iff_exists_mul_star_sandwich {s t : S} :
    GreenD s t ↔ ∃ a b : S,
      star a * a = star t * t ∧ a * star a = star s * s ∧
      star b * b = t * star t ∧ b * star b = s * star s ∧ t = star b * s * a := by
  rw [greenD_iff]
  refine ⟨fun ⟨c, hL, hR⟩ ↦ ?_, fun ⟨_, b, _, _, hb1, hb2, _⟩ ↦ ?_⟩
  · rw [greenL_iff_star_mul_eq] at hL
    rw [greenR_iff_mul_star_eq] at hR
    refine ⟨star c * t, s * star c, ?_, ?_, ?_, ?_, ?_⟩
    · rw [star_mul, star_star, mul_assoc (star t) c, ← mul_assoc c (star c), hR,
        InverseSemigroup.mul_star_mul_self]
    · rw [star_mul, star_star, mul_assoc (star c) t, ← mul_assoc t (star t), ← hR,
        InverseSemigroup.mul_star_mul_self, hL]
    · rw [star_mul, star_star, mul_assoc c (star s), ← mul_assoc (star s) s, hL,
        InverseSemigroup.star_mul_self_mul_star, hR]
    · rw [star_mul, star_star, mul_assoc s (star c), ← mul_assoc (star c) c, ← hL,
        InverseSemigroup.star_mul_self_mul_star]
    · rw [star_mul, star_star, mul_assoc c (star s) s, hL, ← mul_assoc c (star c) c,
        InverseSemigroup.mul_star_mul_self, ← mul_assoc c (star c) t, hR,
        InverseSemigroup.mul_star_mul_self]
  · refine ⟨star b * s, ?_, ?_⟩
    · rw [greenL_iff_star_mul_eq, star_mul, star_star, mul_assoc (star s) b (star b * s),
        ← mul_assoc b (star b) s, hb2, InverseSemigroup.mul_star_mul_self]
    · rw [greenR_iff_mul_star_eq, star_mul, star_star, mul_assoc (star b) s (star s * b),
        ← mul_assoc s (star s) b, ← hb2, InverseSemigroup.mul_star_mul_self, hb1]

end InverseSemigroupPreliminaries

/-! ### 2. Inverse Semigroups with Zero and Idempotent Order Sets (§3 & §4) -/

section InverseSemigroupWithZeroLemmas

variable {H : Type*} [InverseSemigroupWithZero H]

theorem zero_mem_idempotents : (0 : H) ∈ idempotents H := by
  rw [mem_idempotents_iff, zero_mul]

@[simp]
theorem star_zero_eq : star (0 : H) = 0 :=
  star_eq_self_of_mem_idempotents zero_mem_idempotents

theorem naturalLE_zero_left (s : H) : NaturalLE (0 : H) s := by
  rw [naturalLE_iff, star_zero_eq, mul_zero]

theorem naturalLE_zero_right_iff {s : H} : NaturalLE s (0 : H) ↔ s = 0 := by
  rw [naturalLE_iff, zero_mul, zero_mul]

@[simp]
theorem star_eq_zero_iff {s : H} : star s = 0 ↔ s = 0 :=
  ⟨fun h ↦ by rw [← star_star s, h, star_zero_eq], fun h ↦ by rw [h, star_zero_eq]⟩

@[simp]
theorem mul_star_self_eq_zero_iff {s : H} : s * star s = 0 ↔ s = 0 :=
  ⟨fun h ↦ by rw [← InverseSemigroup.mul_star_mul_self s, h, zero_mul],
    fun h ↦ by rw [h, zero_mul]⟩

@[simp]
theorem star_mul_self_eq_zero_iff {s : H} : star s * s = 0 ↔ s = 0 :=
  ⟨fun h ↦ by rw [← InverseSemigroup.mul_star_mul_self s, mul_assoc, h, mul_zero],
    fun h ↦ by rw [h, mul_zero]⟩

theorem mul_ne_zero_iff_star_mul_mul_star_ne_zero {a b : H} :
    a * b ≠ 0 ↔ (star a * a) * (b * star b) ≠ 0 := by
  refine ⟨fun h hab ↦ h ?_, fun h hab ↦ h ?_⟩
  · calc
      a * b = a * ((star a * a) * (b * star b)) * b := by
        rw [← mul_assoc a (star a * a), ← mul_assoc a (star a) a,
          InverseSemigroup.mul_star_mul_self, mul_assoc, InverseSemigroup.mul_star_mul_self]
      _ = 0 := by rw [hab, mul_zero, zero_mul]
  · calc
      (star a * a) * (b * star b) = star a * (a * b) * star b := by simp only [mul_assoc]
      _ = 0 := by rw [hab, mul_zero, zero_mul]

end InverseSemigroupWithZeroLemmas

section IdempotentUpsetDownset

variable {H : Type*} [InverseSemigroup H]

/-- The idempotent upset $\mathcal{O}^{\uparrow} = \{\alpha \in E(H) : \exists e \in \mathcal{O},\,
e \le \alpha\}$. -/
def idempotentUpset (O : Set H) : Set H :=
  {α ∈ idempotents H | ∃ e ∈ O, NaturalLE e α}

lemma idempotentUpset_def (O : Set H) :
    idempotentUpset O = {α ∈ idempotents H | ∃ e ∈ O, NaturalLE e α} := by rfl

@[simp]
theorem mem_idempotentUpset_iff {O : Set H} {α : H} :
    α ∈ idempotentUpset O ↔ α ∈ idempotents H ∧ ∃ e ∈ O, NaturalLE e α := Iff.rfl

/-- The idempotent downset $\mathcal{O}^{\downarrow} = \{\alpha \in E(H) :
\exists e \in \mathcal{O},\, \alpha \le e\}$. -/
def idempotentDownset (O : Set H) : Set H :=
  {α ∈ idempotents H | ∃ e ∈ O, NaturalLE α e}

lemma idempotentDownset_def (O : Set H) :
    idempotentDownset O = {α ∈ idempotents H | ∃ e ∈ O, NaturalLE α e} := by rfl

@[simp]
theorem mem_idempotentDownset_iff {O : Set H} {α : H} :
    α ∈ idempotentDownset O ↔ α ∈ idempotents H ∧ ∃ e ∈ O, NaturalLE α e := Iff.rfl

/-- The principal idempotent downset $\alpha^{\downarrow} = \{e \in E(H) : e \le \alpha\}$. -/
def principalDownset (α : H) : Set H :=
  {e ∈ idempotents H | NaturalLE e α}

lemma principalDownset_def (α : H) :
    principalDownset α = {e ∈ idempotents H | NaturalLE e α} := by rfl

@[simp]
theorem mem_principalDownset_iff {α e : H} :
    e ∈ principalDownset α ↔ e ∈ idempotents H ∧ NaturalLE e α := Iff.rfl

theorem subset_idempotentUpset {O : Set H} (hO : O ⊆ idempotents H) :
    O ⊆ idempotentUpset O :=
  fun e he ↦ ⟨hO he, e, he, NaturalLE.refl e⟩

theorem subset_idempotentDownset {O : Set H} (hO : O ⊆ idempotents H) :
    O ⊆ idempotentDownset O :=
  fun e he ↦ ⟨hO he, e, he, NaturalLE.refl e⟩

/-- A subset $\mathcal{O} \subseteq H$ is *mutually orthogonal* if $e f = 0$ for all distinct
$e, f \in \mathcal{O}$. -/
def IsMutuallyOrthogonal [Zero H] (O : Set H) : Prop :=
  ∀ ⦃e : H⦄, e ∈ O → ∀ ⦃f : H⦄, f ∈ O → e ≠ f → e * f = 0

lemma isMutuallyOrthogonal_def [Zero H] (O : Set H) :
    IsMutuallyOrthogonal O = ∀ ⦃e : H⦄, e ∈ O → ∀ ⦃f : H⦄, f ∈ O → e ≠ f → e * f = 0 := by rfl

@[simp]
theorem isMutuallyOrthogonal_iff [Zero H] {O : Set H} :
    IsMutuallyOrthogonal O ↔ ∀ ⦃e : H⦄, e ∈ O → ∀ ⦃f : H⦄, f ∈ O → e ≠ f → e * f = 0 := Iff.rfl

end IdempotentUpsetDownset

section IdempotentOrthogonalLemmas

variable {H : Type*} [InverseSemigroupWithZero H]

/-- Distinct nonzero mutually orthogonal idempotents are incomparable in the natural order. -/
theorem IsMutuallyOrthogonal.eq_of_naturalLE {O : Set H}
    (hO_idem : O ⊆ idempotents H) (hO_ne : ∀ e ∈ O, e ≠ 0) (horth : IsMutuallyOrthogonal O)
    {e f : H} (he : e ∈ O) (hf : f ∈ O) (hle : NaturalLE e f) : e = f := by
  by_contra hne
  have hmul : e = f * e := (naturalLE_idempotent_iff_eq_mul (hO_idem he)).mp hle
  exact hO_ne e he (hmul.trans (horth hf he (Ne.symm hne)))

/-- When $\mathcal{O}$ consists of mutually orthogonal nonzero idempotents,
$\mathcal{O}^{\uparrow} - \mathcal{O}$ and $\mathcal{O}^{\downarrow}$ are disjoint. -/
theorem IsMutuallyOrthogonal.disjoint_upset_sdiff_downset {O : Set H}
    (hO_idem : O ⊆ idempotents H) (hO_ne : ∀ e ∈ O, e ≠ 0) (horth : IsMutuallyOrthogonal O) :
    Disjoint (idempotentUpset O \ O) (idempotentDownset O) := by
  rw [Set.disjoint_left]
  rintro α ⟨⟨_, e, he, heα⟩, hαO⟩ ⟨_, f, hf, hαf⟩
  have hef : e = f := horth.eq_of_naturalLE hO_idem hO_ne he hf (heα.trans hαf)
  subst hef
  exact hαO (NaturalLE.antisymm hαf heα ▸ he)

/-- When $\mathcal{O}$ consists of mutually orthogonal nonzero idempotents,
$\mathcal{O}^{\uparrow} - \mathcal{O}$ is the set of idempotents strictly above some element of
$\mathcal{O}$. -/
theorem IsMutuallyOrthogonal.mem_upset_sdiff_iff {O : Set H}
    (hO_idem : O ⊆ idempotents H) (hO_ne : ∀ e ∈ O, e ≠ 0) (horth : IsMutuallyOrthogonal O)
    {τ : H} :
    τ ∈ idempotentUpset O \ O ↔ τ ∈ idempotents H ∧ ∃ e ∈ O, NaturalLT e τ := by
  refine ⟨fun ⟨⟨hτ, e, he, heτ⟩, hτO⟩ ↦ ⟨hτ, e, he, heτ, fun hEq ↦ hτO (hEq ▸ he)⟩, ?_⟩
  rintro ⟨hτ, e, he, heτ, hne⟩
  refine ⟨⟨hτ, e, he, heτ⟩, fun hτO ↦ hne ?_⟩
  exact horth.eq_of_naturalLE hO_idem hO_ne he hτO heτ

end IdempotentOrthogonalLemmas

/-! ### 3. Partial Bijections with Zero and Inverse Hulls (§2) -/

section PartialPermWithZero

variable {X : Type*}

/-- The zero partial bijection `0 : PartialPerm X` with empty domain. -/
scoped instance instZeroPartialPerm : Zero (PartialPerm X) := ⟨⟨⊥⟩⟩

lemma zero_toPEquiv : (0 : PartialPerm X).toPEquiv = ⊥ := by rfl

@[scoped simp]
theorem toPEquiv_zero_apply (x : X) : (0 : PartialPerm X).toPEquiv x = none := by rfl

@[scoped simp]
theorem dom_zero_partialPerm : (0 : PartialPerm X).dom = ∅ := by
  ext x
  simp [PartialPerm.dom_def, zero_toPEquiv]

@[scoped simp]
theorem ran_zero_partialPerm : (0 : PartialPerm X).ran = ∅ := by
  ext x
  simp [PartialPerm.ran_def, zero_toPEquiv]

/-- Semigroup with zero structure on `PartialPerm X`. -/
scoped instance instSemigroupWithZeroPartialPerm : SemigroupWithZero (PartialPerm X) where
  zero_mul _ := PartialPerm.ext (PEquiv.bot_trans _)
  mul_zero _ := PartialPerm.ext (PEquiv.trans_bot _)

/-- Inverse semigroup with zero structure on `PartialPerm X`. -/
scoped instance instInverseSemigroupWithZeroPartialPerm :
    InverseSemigroupWithZero (PartialPerm X) where

/-- Opposite inverse semigroup with zero structure on `(PartialPerm X)ᵐᵒᵖ`. -/
scoped instance instInverseSemigroupWithZeroPartialPermOp :
    InverseSemigroupWithZero (PartialPerm X)ᵐᵒᵖ where

@[scoped simp]
theorem partialId_empty : PartialPerm.partialId (∅ : Set X) = 0 := by
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  rw [PartialPerm.mem_toPEquiv_partialId_iff]
  simp [zero_toPEquiv]

theorem eq_zero_iff_dom_eq_empty_partialPerm {f : PartialPerm X} :
    f = 0 ↔ f.dom = ∅ := by
  refine ⟨fun h ↦ h ▸ dom_zero_partialPerm, fun h ↦ ?_⟩
  rw [← InverseSemigroup.mul_star_mul_self f, PartialPerm.mul_star_self_eq_partialId_dom, h,
    partialId_empty, zero_mul]

/-- The partial identity on $A \subseteq X$ viewed in the left-composition inverse semigroup
`(PartialPerm X)ᵐᵒᵖ`. -/
noncomputable def leftPartialId (A : Set X) : (PartialPerm X)ᵐᵒᵖ :=
  MulOpposite.op (PartialPerm.partialId A)

lemma leftPartialId_def (A : Set X) :
    leftPartialId A = MulOpposite.op (PartialPerm.partialId A) := by rfl

@[simp]
theorem unop_leftPartialId (A : Set X) :
    (leftPartialId A).unop = PartialPerm.partialId A := by rfl

theorem dom_unop_leftPartialId (A : Set X) :
    (leftPartialId A).unop.dom = A := by
  rw [unop_leftPartialId, PartialPerm.dom_partialId]

theorem ran_unop_leftPartialId (A : Set X) :
    (leftPartialId A).unop.ran = A := by
  rw [unop_leftPartialId, PartialPerm.ran_partialId]

@[simp]
theorem leftPartialId_empty : leftPartialId (∅ : Set X) = 0 := by
  rw [leftPartialId_def, partialId_empty, MulOpposite.op_zero]

@[simp]
theorem leftPartialId_univ : leftPartialId (Set.univ : Set X) = 1 := by
  rw [leftPartialId_def, PartialPerm.partialId_univ, MulOpposite.op_one]

@[simp]
theorem leftPartialId_mul_leftPartialId (A B : Set X) :
    leftPartialId A * leftPartialId B = leftPartialId (A ∩ B) := by
  rw [leftPartialId_def, leftPartialId_def, ← MulOpposite.op_mul,
    PartialPerm.partialId_mul_partialId, Set.inter_comm, leftPartialId_def]

@[simp]
theorem star_leftPartialId (A : Set X) :
    star (leftPartialId A) = leftPartialId A := by
  rw [leftPartialId_def, ← MulOpposite.op_star, PartialPerm.star_partialId]

theorem leftPartialId_mem_idempotents (A : Set X) :
    leftPartialId A ∈ idempotents (PartialPerm X)ᵐᵒᵖ := by
  rw [mem_idempotents_iff, leftPartialId_mul_leftPartialId, Set.inter_self]

@[simp]
theorem leftPartialId_inj {A B : Set X} :
    leftPartialId A = leftPartialId B ↔ A = B := by
  rw [leftPartialId_def, leftPartialId_def, MulOpposite.op_inj, PartialPerm.partialId_inj]

theorem naturalLE_leftPartialId_iff {A B : Set X} :
    NaturalLE (leftPartialId A) (leftPartialId B) ↔ A ⊆ B := by
  rw [leftPartialId_def, leftPartialId_def, naturalLE_op_iff, PartialPerm.naturalLE_iff_le,
    PartialPerm.partialId_le_partialId_iff]

theorem naturalLT_leftPartialId_iff {A B : Set X} :
    NaturalLT (leftPartialId A) (leftPartialId B) ↔ A ⊂ B := by
  rw [naturalLT_iff, naturalLE_leftPartialId_iff, Ne, leftPartialId_inj, Set.ssubset_iff_subset_ne]

@[scoped simp]
theorem mul_star_self_eq_leftPartialId_ran (f : (PartialPerm X)ᵐᵒᵖ) :
    f * star f = leftPartialId f.unop.ran := by
  simpa only [MulOpposite.op_unop, leftPartialId_def] using PartialPerm.op_mul_star_self f.unop

@[scoped simp]
theorem star_mul_self_eq_leftPartialId_dom (f : (PartialPerm X)ᵐᵒᵖ) :
    star f * f = leftPartialId f.unop.dom := by
  simpa only [MulOpposite.op_unop, leftPartialId_def] using PartialPerm.star_op_mul_self f.unop

theorem mem_idempotents_op_iff_eq_leftPartialId {e : (PartialPerm X)ᵐᵒᵖ} :
    e ∈ idempotents (PartialPerm X)ᵐᵒᵖ ↔ e = leftPartialId e.unop.dom := by
  rw [← mem_idempotents_unop_iff, PartialPerm.mem_idempotents_iff_eq_partialId, leftPartialId_def]
  exact ⟨fun h ↦ MulOpposite.unop_injective h, fun h ↦ congrArg MulOpposite.unop h⟩

theorem eq_zero_iff_dom_unop_eq_empty {f : (PartialPerm X)ᵐᵒᵖ} :
    f = 0 ↔ f.unop.dom = ∅ := by
  rw [← MulOpposite.unop_inj, MulOpposite.unop_zero, eq_zero_iff_dom_eq_empty_partialPerm]

theorem ne_zero_iff_dom_unop_nonempty {f : (PartialPerm X)ᵐᵒᵖ} :
    f ≠ 0 ↔ f.unop.dom.Nonempty := by
  rw [Ne, eq_zero_iff_dom_unop_eq_empty, Set.nonempty_iff_ne_empty]

theorem dom_unop_mul (f g : (PartialPerm X)ᵐᵒᵖ) :
    (f * g).unop.dom = {x : X | ∃ y : X, y ∈ g.unop.toPEquiv x ∧ y ∈ f.unop.dom} :=
  PartialPerm.dom_mul g.unop f.unop

theorem ran_unop_mul (f g : (PartialPerm X)ᵐᵒᵖ) :
    (f * g).unop.ran = {z : X | ∃ y : X, y ∈ g.unop.ran ∧ z ∈ f.unop.toPEquiv y} :=
  PartialPerm.ran_mul g.unop f.unop

end PartialPermWithZero

/-! ### 4. Inverse Hull $H(S)$ of a $0$-Left Cancellative Semigroup (§2) -/

section ZeroLeftCancelInverseHull

/-- A semigroup with zero $S$ is *$0$-left cancellative* if $s x = s y \neq 0 \implies x = y$. -/
def IsZeroLeftCancel (S : Type*) [SemigroupWithZero S] : Prop :=
  ∀ ⦃s x y : S⦄, s * x ≠ 0 → s * x = s * y → x = y

lemma isZeroLeftCancel_def (S : Type*) [SemigroupWithZero S] :
    IsZeroLeftCancel S = ∀ ⦃s x y : S⦄, s * x ≠ 0 → s * x = s * y → x = y := by rfl

@[simp]
theorem isZeroLeftCancel_iff {S : Type*} [SemigroupWithZero S] :
    IsZeroLeftCancel S ↔ ∀ ⦃s x y : S⦄, s * x ≠ 0 → s * x = s * y → x = y := Iff.rfl

/-- A semigroup with zero $S$ is *$0$-right cancellative* if $x s = y s \neq 0 \implies x = y$. -/
def IsZeroRightCancel (S : Type*) [SemigroupWithZero S] : Prop :=
  ∀ ⦃s x y : S⦄, x * s ≠ 0 → x * s = y * s → x = y

lemma isZeroRightCancel_def (S : Type*) [SemigroupWithZero S] :
    IsZeroRightCancel S = ∀ ⦃s x y : S⦄, x * s ≠ 0 → x * s = y * s → x = y := by rfl

@[simp]
theorem isZeroRightCancel_iff {S : Type*} [SemigroupWithZero S] :
    IsZeroRightCancel S ↔ ∀ ⦃s x y : S⦄, x * s ≠ 0 → x * s = y * s → x = y := Iff.rfl

/-- A semigroup with zero $S$ is *$0$-cancellative* if it is both $0$-left and $0$-right
cancellative. -/
def IsZeroCancel (S : Type*) [SemigroupWithZero S] : Prop :=
  IsZeroLeftCancel S ∧ IsZeroRightCancel S

lemma isZeroCancel_def (S : Type*) [SemigroupWithZero S] :
    IsZeroCancel S = (IsZeroLeftCancel S ∧ IsZeroRightCancel S) := by rfl

@[simp]
theorem isZeroCancel_iff {S : Type*} [SemigroupWithZero S] :
    IsZeroCancel S ↔ IsZeroLeftCancel S ∧ IsZeroRightCancel S := Iff.rfl

/-- The type $S \setminus \{0\}$ of nonzero elements of $S$. -/
abbrev NonzeroElem (S : Type*) [Zero S] := {x : S // x ≠ 0}

variable {S : Type*} [SemigroupWithZero S]

/-- The Exel–Steinberg left partial bijection $\theta_s \in I(S \setminus \{0\})$ associated to
$s \in S$ in a $0$-left cancellative semigroup $S$, with domain
$F_s = \{x \in S \setminus \{0\} : s x \neq 0\}$ and range
$E_s = \{y \in S \setminus \{0\} : \exists x \in S \setminus \{0\},\, y = s x \neq 0\}$. -/
noncomputable def hullTheta (hS : IsZeroLeftCancel S) (s : S) :
    (PartialPerm (NonzeroElem S))ᵐᵒᵖ := by
  classical
  exact MulOpposite.op ⟨{
    toFun := fun x ↦ if h : s * x.1 ≠ 0 then some ⟨s * x.1, h⟩ else none
    invFun := fun y ↦
      if h : ∃ x : NonzeroElem S, s * x.1 = y.1 then some (Classical.choose h) else none
    inv := fun x y ↦ by
      refine ⟨fun hinv ↦ ?_, fun hto ↦ ?_⟩
      · split_ifs at hinv with hy
        rcases hinv with ⟨⟩
        have hspec : s * (Classical.choose hy).1 = y.1 := Classical.choose_spec hy
        have hne : s * (Classical.choose hy).1 ≠ 0 := hspec.symm ▸ y.2
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact congrArg some (Subtype.ext hspec)
      · split_ifs at hto with hx
        rcases hto with ⟨⟩
        have hy : ∃ z : NonzeroElem S, s * z.1 = s * x.1 := ⟨x, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hy)]
        exact congrArg some (Subtype.ext (hS (by rw [Classical.choose_spec hy]; exact hx)
          (Classical.choose_spec hy))) }⟩

theorem mem_toPEquiv_unop_hullTheta_iff (hS : IsZeroLeftCancel S) {s : S}
    {x y : NonzeroElem S} :
    y ∈ (hullTheta hS s).unop.toPEquiv x ↔ y.1 = s * x.1 := by
  classical
  change (if h : s * x.1 ≠ 0 then some ⟨s * x.1, h⟩ else none) = some y ↔ y.1 = s * x.1
  by_cases hx : s * x.1 ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hx), Option.some.injEq, Subtype.ext_iff, eq_comm]
  · rw [dite_eq_right_of_eq_false (eq_false hx)]
    have hne : y.1 ≠ s * x.1 := by
      rw [not_not] at hx
      rw [hx]
      exact y.2
    refine ⟨?_, fun h ↦ (hne h).elim⟩
    rintro ⟨⟩

@[simp]
theorem dom_unop_hullTheta (hS : IsZeroLeftCancel S) (s : S) :
    (hullTheta hS s).unop.dom = {x : NonzeroElem S | s * x.1 ≠ 0} := by
  ext x
  rw [PartialPerm.mem_dom_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨⟨s * x.1, hx⟩, ?_⟩⟩
  · rw [mem_toPEquiv_unop_hullTheta_iff] at hy
    exact hy ▸ y.2
  · rw [mem_toPEquiv_unop_hullTheta_iff]

@[simp]
theorem ran_unop_hullTheta (hS : IsZeroLeftCancel S) (s : S) :
    (hullTheta hS s).unop.ran = {y : NonzeroElem S | ∃ x : NonzeroElem S, y.1 = s * x.1} := by
  ext y
  rw [PartialPerm.mem_ran_iff, Set.mem_ofPred_eq]
  simp only [mem_toPEquiv_unop_hullTheta_iff]

@[simp]
theorem hullTheta_zero (hS : IsZeroLeftCancel S) :
    hullTheta hS 0 = 0 := by
  rw [eq_zero_iff_dom_unop_eq_empty, dom_unop_hullTheta]
  ext x
  simp

/-- The inverse hull subsemigroup $H(S) \subseteq I(S \setminus \{0\})$ of a $0$-left cancellative
semigroup $S$, generated as an inverse semigroup with zero by $\{\theta_s : s \in S,\, s \neq 0\}$
(equivalently, generated as an inverse subsemigroup by $\{\theta_s : s \in S\}$ with
$\theta_0 = 0$). -/
noncomputable def zeroInverseHullSubsemigroup (hS : IsZeroLeftCancel S) :
    InverseSubsemigroup (PartialPerm (NonzeroElem S))ᵐᵒᵖ :=
  InverseSubsemigroup.closure (Set.range (hullTheta hS))

lemma zeroInverseHullSubsemigroup_def (hS : IsZeroLeftCancel S) :
    zeroInverseHullSubsemigroup hS =
      InverseSubsemigroup.closure (Set.range (hullTheta hS)) := by rfl

theorem zeroInverseHullSubsemigroup_eq_closure_insert_zero (hS : IsZeroLeftCancel S) :
    zeroInverseHullSubsemigroup hS =
      InverseSubsemigroup.closure (insert (0 : (PartialPerm (NonzeroElem S))ᵐᵒᵖ)
        {f | ∃ s : S, s ≠ 0 ∧ hullTheta hS s = f}) := by
  rw [zeroInverseHullSubsemigroup_def]
  refine le_antisymm ?_ ?_ <;> rw [InverseSubsemigroup.closure_le]
  · rintro _ ⟨s, rfl⟩
    by_cases hs : s = 0
    · subst hs; rw [hullTheta_zero]; exact InverseSubsemigroup.subset_closure (Or.inl rfl)
    · exact InverseSubsemigroup.subset_closure (Or.inr ⟨s, hs, rfl⟩)
  · rintro _ (rfl | ⟨s, _, rfl⟩)
    · rw [← hullTheta_zero hS]; exact InverseSubsemigroup.subset_closure ⟨0, rfl⟩
    · exact InverseSubsemigroup.subset_closure ⟨s, rfl⟩

/-- The carrier type $H(S)$ of the inverse hull of a $0$-left cancellative semigroup $S$. -/
abbrev ZeroInverseHull (hS : IsZeroLeftCancel S) : Type _ :=
  zeroInverseHullSubsemigroup hS

theorem hullTheta_mem_zeroInverseHullSubsemigroup (hS : IsZeroLeftCancel S) (s : S) :
    hullTheta hS s ∈ zeroInverseHullSubsemigroup hS :=
  InverseSubsemigroup.subset_closure ⟨s, rfl⟩

theorem zero_mem_zeroInverseHullSubsemigroup (hS : IsZeroLeftCancel S) :
    (0 : (PartialPerm (NonzeroElem S))ᵐᵒᵖ) ∈ zeroInverseHullSubsemigroup hS := by
  rw [← hullTheta_zero hS]
  exact hullTheta_mem_zeroInverseHullSubsemigroup hS 0

/-- Zero element `0` in `ZeroInverseHull hS`. -/
noncomputable scoped instance instZeroZeroInverseHull (hS : IsZeroLeftCancel S) :
    Zero (ZeroInverseHull hS) :=
  ⟨⟨0, zero_mem_zeroInverseHullSubsemigroup hS⟩⟩

@[scoped simp]
theorem coe_zero_zeroInverseHull (hS : IsZeroLeftCancel S) :
    (((0 : ZeroInverseHull hS) : (PartialPerm (NonzeroElem S))ᵐᵒᵖ)) = 0 := by rfl

/-- Semigroup with zero structure on `ZeroInverseHull hS`. -/
noncomputable scoped instance instSemigroupWithZeroZeroInverseHull (hS : IsZeroLeftCancel S) :
    SemigroupWithZero (ZeroInverseHull hS) where
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)

/-- Inverse semigroup with zero structure on `ZeroInverseHull hS`. -/
noncomputable scoped instance instInverseSemigroupWithZeroZeroInverseHull
    (hS : IsZeroLeftCancel S) : InverseSemigroupWithZero (ZeroInverseHull hS) where

/-- The canonical generator $\theta_s \in H(S)$ for $s \in S$. -/
noncomputable def theta (hS : IsZeroLeftCancel S) (s : S) : ZeroInverseHull hS :=
  ⟨hullTheta hS s, hullTheta_mem_zeroInverseHullSubsemigroup hS s⟩

lemma theta_def (hS : IsZeroLeftCancel S) (s : S) :
    theta hS s = ⟨hullTheta hS s, hullTheta_mem_zeroInverseHullSubsemigroup hS s⟩ := by rfl

@[simp]
theorem coe_theta (hS : IsZeroLeftCancel S) (s : S) :
    (theta hS s : (PartialPerm (NonzeroElem S))ᵐᵒᵖ) = hullTheta hS s := by rfl

@[simp]
theorem theta_zero (hS : IsZeroLeftCancel S) :
    theta hS 0 = 0 :=
  Subtype.ext (hullTheta_zero hS)

end ZeroLeftCancelInverseHull

end Papers.arxiv_2102_13612
