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

public import Papers.arxiv_2102_13612.Characterization

/-!
# Domain Sets $D_\alpha$, Relative Right Reductivity, and Lemma 4.7–Proposition 4.8 (§4.2)

This module formalizes the first part of §4.2 (*The isomorphism*, lines 398–484) of Beaupré,
Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Domain sets $D_\alpha$ and relative right reductivity**: `hullDomainSet`,
   `IsRightReductiveRelativeTo`, and `optionMul`.
2. **Lemma 4.7** (``, lines 412–446):
   `mul_star_self_ne_star_hullNormalForm_mul_self`, `mem_hullDomainSet_hullNormalForm_none_iff`,
   `mem_hullDomainSet_hullNormalForm_iff`, and `mem_hullDomainSet_hullNormalForm_some_iff`.
3. **Proposition 4.8** (lines 447–483): `hullNormalFormCoreIdempotent`,
   `hullDomainSet_nonempty_of_ne_zero`, `hullDomainSet_eq_empty_iff`, and
   `isRightReductiveRelativeTo_of_generatesWithZero`.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Domain Sets $D_\alpha$, Relative Right Reductivity, and Lemma 4.7 (§4.2) -/

section DomainSetsAndLemma47

variable {H : Type*} [InverseSemigroupWithZero H]

/-- The domain set $D_\alpha = \{x \in L : x x^* < \alpha^* \alpha\}$ (Section 4.2, line 403). -/
def hullDomainSet (O : Set H) (α : H) : Set H :=
  {x ∈ hullLanguage O | NaturalLT (x * star x) (star α * α)}

lemma hullDomainSet_def (O : Set H) (α : H) :
    hullDomainSet O α = {x ∈ hullLanguage O | NaturalLT (x * star x) (star α * α)} := by rfl

@[simp] theorem mem_hullDomainSet_iff {O : Set H} {α x : H} :
    x ∈ hullDomainSet O α ↔ x ∈ hullLanguage O ∧ NaturalLT (x * star x) (star α * α) := Iff.rfl

@[simp] theorem hullDomainSet_zero (O : Set H) : hullDomainSet O (0 : H) = ∅ := by
  ext x; rw [mem_hullDomainSet_iff, star_zero_eq, zero_mul, naturalLT_iff,
    naturalLE_zero_right_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ⟨h0, hne⟩ ↦ hne h0

theorem ne_zero_of_mem_hullDomainSet {O : Set H} {α x : H} (hx : x ∈ hullDomainSet O α) : x ≠ 0 :=
  ne_zero_of_mem_hullLanguage hx.1

theorem right_ne_zero_of_mem_hullDomainSet {O : Set H} {α x : H} (hx : x ∈ hullDomainSet O α) :
    α ≠ 0 := by rintro rfl; rw [hullDomainSet_zero] at hx; exact hx

theorem star_mul_self_mul_of_mem_hullDomainSet {O : Set H} {α x : H} (hx : x ∈ hullDomainSet O α) :
    (star α * α) * x = x := by
  have hEq := (naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents x)).mp hx.2.naturalLE
  rw [← InverseSemigroup.mul_star_mul_self x, ← mul_assoc (star α * α), ← hEq]

theorem star_mul_mul_of_mem_hullDomainSet {O : Set H} {α x : H} (hx : x ∈ hullDomainSet O α) :
    star α * (α * x) = x := by rw [← mul_assoc, star_mul_self_mul_of_mem_hullDomainSet hx]

theorem mul_ne_zero_of_mem_hullDomainSet {O : Set H} {α x : H} (hx : x ∈ hullDomainSet O α) :
    α * x ≠ 0 := fun h0 ↦
  ne_zero_of_mem_hullDomainSet hx (by rw [← star_mul_mul_of_mem_hullDomainSet hx, h0, mul_zero])

/-- $H$ is *right reductive relative to $L$* if $D_\alpha = D_\beta$ and $\forall x \in D_\alpha,\,
\alpha x = \beta x$ imply $\alpha = \beta$ (lines 405–410). -/
def IsRightReductiveRelativeTo (O : Set H) : Prop :=
  ∀ ⦃α β : H⦄, hullDomainSet O α = hullDomainSet O β →
    (∀ x ∈ hullDomainSet O α, α * x = β * x) → α = β

lemma isRightReductiveRelativeTo_def (O : Set H) :
    IsRightReductiveRelativeTo O = ∀ ⦃α β : H⦄, hullDomainSet O α = hullDomainSet O β →
      (∀ x ∈ hullDomainSet O α, α * x = β * x) → α = β := by rfl

@[simp] theorem isRightReductiveRelativeTo_iff {O : Set H} :
    IsRightReductiveRelativeTo O ↔ ∀ ⦃α β : H⦄, hullDomainSet O α = hullDomainSet O β →
      (∀ x ∈ hullDomainSet O α, α * x = β * x) → α = β := Iff.rfl

/-- Left multiplication of $y \in H$ by $w \in L^1$ (`Option H`). -/
def optionMul : Option H → H → H | none, y => y | some u, y => u * y

lemma optionMul_def (w : Option H) (y : H) :
    optionMul w y = match w with | none => y | some u => u * y := by cases w <;> rfl

@[simp] theorem optionMul_none (y : H) : optionMul none y = y := by rfl

@[simp] theorem optionMul_some (u y : H) : optionMul (some u) y = u * y := by rfl

@[simp] theorem optionMul_zero (w : Option H) : optionMul w (0 : H) = 0 := by cases w <;> simp

theorem optionMul_mul (w : Option H) (x y : H) : optionMul w (x * y) = optionMul w x * y := by
  cases w <;> simp [mul_assoc]

theorem optionMul_mem_hullLanguage_iff {O : Set H} {w : Option H}
    (hw : ∀ u ∈ w, u ∈ hullLanguage O) {y : H} (hy : y ∈ hullLanguage O) :
    optionMul w y ∈ hullLanguage O ↔ optionMul w y ≠ 0 := by
  cases w with
  | none => simp [hy, ne_zero_of_mem_hullLanguage hy]
  | some u => exact ⟨ne_zero_of_mem_hullLanguage, mul_mem_hullLanguage (hw u rfl) hy⟩

theorem hullNormalForm_none_right_mul (w : Option H) (as : List H) (x : H) :
    hullNormalForm w as none * x = optionMul w (hullDomainProd as * x) := by
  cases w <;> simp [mul_assoc]

theorem hullNormalForm_some_right_mul (w : Option H) (as : List H) (u x : H) :
    hullNormalForm w as (some u) * x = optionMul w (hullDomainProd as * (star u * x)) := by
  cases w <;> simp [mul_assoc]

variable {O : Set H}

theorem star_hullNormalForm_none_mul_self_mem_insert_zero (hO : IsMarkovIdempotentSet O)
    {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) {as : List H} (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) :
    star (hullNormalForm w as none) * hullNormalForm w as none ∈
      insert (0 : H) (idempotentUpset O \ O) := by
  have hdom := hullDomainProd_mem_insert_zero_idempotentUpset_sdiff hO has hA
  cases w with
  | none => rwa [hullNormalForm_none_none, star_hullDomainProd,
      mem_idempotents_iff.mp (hullDomainProd_mem_idempotents as)]
  | some u =>
    have hu_up : star u * u ∈ insert (0 : H) (idempotentUpset O \ O) :=
      Or.inr (star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage hO (hw u rfl))
    rw [hullNormalForm_some_none, star_mul, star_hullDomainProd,
      mul_assoc (hullDomainProd as) (star u) (u * hullDomainProd as),
      ← mul_assoc (star u) u (hullDomainProd as)]
    exact hO.upset_sdiff_mul_mem _ hdom _ (hO.upset_sdiff_mul_mem _ hu_up _ hdom)

/-- **Strictness lemma for Lemma 4.7** (`Markov.tex:439–443`): For any valid normal-form components
$(w, as, v)$ and $y \in L$ with $x = v y \in L$, $x x^* \neq \alpha^* \alpha$. -/
theorem mul_star_self_ne_star_hullNormalForm_mul_self (hO : IsMarkovIdempotentSet O)
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O)
    {y : H} (hy : y ∈ hullLanguage O) (hne : optionMul v y ≠ 0 ∨ hullNormalForm w as v ≠ 0) :
    optionMul v y * star (optionMul v y) ≠
      star (hullNormalForm w as v) * hullNormalForm w as v := by
  have hy_ne : y * star y ≠ 0 := mul_star_self_eq_zero_iff.not.mpr (ne_zero_of_mem_hullLanguage hy)
  have hy_not_up := mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage hO hy
  have hβ_up := star_hullNormalForm_none_mul_self_mem_insert_zero hO hw has hA
  cases v with
  | none => rw [optionMul_none]; exact fun hEq ↦ (hEq ▸ hβ_up).elim hy_ne hy_not_up
  | some u =>
    have hu : u ∈ hullLanguage O := hv u rfl; rw [optionMul_some] at hne ⊢
    by_cases hux0 : u * y = 0
    · refine hne.elim (fun h ↦ (h hux0).elim) fun hne_α hEq ↦ hne_α ?_
      rwa [hux0, star_zero_eq, zero_mul, eq_comm, star_mul_self_eq_zero_iff] at hEq
    · have hux : u * y ∈ hullLanguage O := mul_mem_hullLanguage hu hy hux0
      have hstar_ux := star_word_mul_word_of_mul_right hO hu hux hy rfl
      intro hEq; have hconj := congrArg (fun z ↦ star u * z * u) hEq
      have hleft : star u * ((u * y) * star (u * y)) * u = y * star y := by
        rw [show star u * ((u * y) * star (u * y)) * u =
          (star u * (u * y)) * star (star u * (u * y)) by simp [star_mul, mul_assoc], hstar_ux]
      have hu_up : star u * u ∈ insert (0 : H) (idempotentUpset O \ O) :=
        Or.inr (star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage hO hu)
      have hright :
          star u * (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * u ∈
            insert (0 : H) (idempotentUpset O \ O) := by
        rw [hullNormalForm_some_right, star_mul, star_star,
          show star u * (u * star (hullNormalForm w as none) *
              (hullNormalForm w as none * star u)) * u =
            (star u * u) * (star (hullNormalForm w as none) * hullNormalForm w as none) *
              (star u * u) by simp only [mul_assoc]]
        exact hO.upset_sdiff_mul_mem _ (hO.upset_sdiff_mul_mem _ hu_up _ hβ_up) _ hu_up
      rw [hleft] at hconj; exact (hconj ▸ hright).elim hy_ne hy_not_up

private lemma star_mul_self_mul_word_iff (hO : IsMarkovIdempotentSet O) {a y : H}
    (ha : a ∈ hullAlphabet O) (hy : y ∈ hullLanguage O) :
    ((star a * a) * y ≠ 0 ↔ a * y ∈ hullLanguage O) ∧
      (a * y ∈ hullLanguage O → (star a * a) * y = y) := by
  have haL : a ∈ hullLanguage O := hullAlphabet_subset_hullLanguage hO ha
  have h1 : a * y ∈ hullLanguage O → (star a * a) * y = y := fun hay ↦ by
    rw [mul_assoc]; exact star_word_mul_word_of_mul_right hO haL hay hy rfl
  refine ⟨⟨fun hne ↦ ?_, fun hay ↦ (h1 hay).symm ▸ ne_zero_of_mem_hullLanguage hy⟩, h1⟩
  rw [mul_assoc] at hne; exact mul_mem_hullLanguage haL hy (right_ne_zero_of_mul hne)

theorem hullDomainProd_mul_word_iff (hO : IsMarkovIdempotentSet O) {as : List H}
    (has : as ≠ []) (hA : ∀ a ∈ as, a ∈ hullAlphabet O) {y : H} (hy : y ∈ hullLanguage O) :
    (hullDomainProd as * y ≠ 0 ↔ ∀ a ∈ as, a * y ∈ hullLanguage O) ∧
      ((∀ a ∈ as, a * y ∈ hullLanguage O) → hullDomainProd as * y = y) := by
  induction as with
  | nil => exact (has rfl).elim
  | cons a t ih =>
    have ha : a ∈ hullAlphabet O := hA a List.mem_cons_self
    rcases t with _ | ⟨b, t'⟩
    · simp only [hullDomainProd_singleton, List.mem_singleton, forall_eq]
      exact star_mul_self_mul_word_iff hO ha hy
    · obtain ⟨ih_iff, ih_eq⟩ :=
        ih (List.cons_ne_nil b t') (fun c hc ↦ hA c (List.mem_cons_of_mem a hc))
      obtain ⟨ha_iff, ha_eq⟩ := star_mul_self_mul_word_iff hO ha hy
      have h2 : (∀ c ∈ a :: b :: t', c * y ∈ hullLanguage O) →
          hullDomainProd (a :: b :: t') * y = y := fun hall ↦ by
        rw [hullDomainProd_cons_cons, mul_assoc,
          ih_eq (fun c hc ↦ hall c (List.mem_cons_of_mem a hc)),
          ha_eq (hall a List.mem_cons_self)]
      refine ⟨⟨fun hne c hc ↦ ?_, fun hall ↦ (h2 hall).symm ▸ ne_zero_of_mem_hullLanguage hy⟩, h2⟩
      rw [hullDomainProd_cons_cons, mul_assoc] at hne
      have hbt_all := ih_iff.mp (right_ne_zero_of_mul hne)
      rcases List.mem_cons.mp hc with rfl | hct
      · rw [ih_eq hbt_all] at hne; exact ha_iff.mp hne
      · exact hbt_all c hct

theorem hullNormalForm_none_mul_word_iff (hO : IsMarkovIdempotentSet O)
    {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) {as : List H} (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) {y : H} (hy : y ∈ hullLanguage O) :
    (hullNormalForm w as none * y ≠ 0 ↔
        optionMul w y ∈ hullLanguage O ∧ ∀ a ∈ as, a * y ∈ hullLanguage O) ∧
      ((optionMul w y ∈ hullLanguage O ∧ ∀ a ∈ as, a * y ∈ hullLanguage O) →
        hullNormalForm w as none * y = optionMul w y ∧
          (star (hullNormalForm w as none) * hullNormalForm w as none) * y = y) := by
  obtain ⟨hdom_iff, hdom_eq⟩ := hullDomainProd_mul_word_iff hO has hA hy
  have h1 : (optionMul w y ∈ hullLanguage O ∧ ∀ a ∈ as, a * y ∈ hullLanguage O) →
      hullNormalForm w as none * y = optionMul w y ∧
        (star (hullNormalForm w as none) * hullNormalForm w as none) * y = y := by
    rintro ⟨hwy, hall⟩
    have hmul : hullNormalForm w as none * y = optionMul w y := by
      rw [hullNormalForm_none_right_mul, hdom_eq hall]
    refine ⟨hmul, ?_⟩; rw [mul_assoc, hmul]
    cases w with
    | none => rw [hullNormalForm_none_none, star_hullDomainProd, optionMul_none, hdom_eq hall]
    | some u =>
      rw [optionMul_some] at hwy
      rw [hullNormalForm_some_none, star_mul, star_hullDomainProd, optionMul_some, mul_assoc,
        star_word_mul_word_of_mul_right hO (hw u rfl) hwy hy rfl, hdom_eq hall]
  refine ⟨⟨fun hne ↦ ?_, fun h ↦ (h1 h).1.symm ▸ ne_zero_of_mem_hullLanguage h.1⟩, h1⟩
  rw [hullNormalForm_none_right_mul] at hne
  have hall := hdom_iff.mp (fun h0 ↦ hne (by rw [h0, optionMul_zero]))
  rw [hdom_eq hall] at hne; exact ⟨(optionMul_mem_hullLanguage_iff hw hy).mpr hne, hall⟩

/-- **Lemma 4.7(2)** (``, line 417): For $\alpha = w a_1^* a_1 \cdots
a_n^* a_n$, $x \in D_\alpha$ iff $x \in L$, $w x \in L$, and $a_i x \in L$ for all $i$. -/
theorem mem_hullDomainSet_hullNormalForm_none_iff (hO : IsMarkovIdempotentSet O)
    {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) {as : List H} (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) {x : H} :
    x ∈ hullDomainSet O (hullNormalForm w as none) ↔
      x ∈ hullLanguage O ∧ optionMul w x ∈ hullLanguage O ∧ ∀ a ∈ as, a * x ∈ hullLanguage O := by
  refine ⟨fun hx ↦ ?_, fun ⟨hxL, hwx, hall⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA hx.1).1.mp
      (mul_ne_zero_of_mem_hullDomainSet hx)
    exact ⟨hx.1, h1, h2⟩
  · obtain ⟨_, hdom_x⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA hxL).2 ⟨hwx, hall⟩
    refine ⟨hxL, naturalLT_iff.mpr ⟨?_, ?_⟩⟩
    · rw [naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents x), ← mul_assoc, hdom_x]
    · simpa only [optionMul_none] using
        mul_star_self_ne_star_hullNormalForm_mul_self (v := none) hO hw has hA (by simp) hxL
          (Or.inl (by simpa using ne_zero_of_mem_hullLanguage hxL))

theorem hullNormalForm_none_mul_of_mem_hullDomainSet (hO : IsMarkovIdempotentSet O)
    {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) {as : List H} (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) {x : H}
    (hx : x ∈ hullDomainSet O (hullNormalForm w as none)) :
    hullNormalForm w as none * x = optionMul w x := by
  obtain ⟨hxL, hwx, hall⟩ := (mem_hullDomainSet_hullNormalForm_none_iff hO hw has hA).mp hx
  exact ((hullNormalForm_none_mul_word_iff hO hw has hA hxL).2 ⟨hwx, hall⟩).1

private lemma eq_or_exists_mul_of_naturalLE_mul_star_self (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {x u : H} (hx : x ∈ hullLanguage O) (hu : u ∈ hullLanguage O)
    (hle : NaturalLE (x * star x) (u * star u)) : x = u ∨ ∃ y ∈ hullLanguage O, x = u * y := by
  have hEq := (naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents x)).mp hle
  have hx_eq : (u * star u) * x = x := by
    rw [← InverseSemigroup.mul_star_mul_self x, ← mul_assoc (u * star u), ← hEq]
  have hstar_ne : star u * x ≠ 0 := fun h0 ↦
    ne_zero_of_mem_hullLanguage hx (by rw [← hx_eq, mul_assoc, h0, mul_zero])
  obtain ⟨a, ha, hua⟩ := exists_last_letter_of_mem_hullLanguage hu
  rcases star_word_mul_word hcomb hO hu hx ha hua with
    ⟨y, hy, hxy, _⟩ | ⟨y, hy, hux, _⟩ | ⟨hEq', _⟩ | ⟨_, _, _, h0⟩
  · exact Or.inr ⟨y, hy, hxy⟩
  · have hle_rev : NaturalLE (u * star u) (x * star x) := by
      rw [hux, star_mul,
        show x * y * (star y * star x) = x * (y * star y) * star x by simp only [mul_assoc]]
      exact naturalLE_conj_star_right x (mul_star_self_mem_idempotents y)
    have hEq_idem : u * star u = x * star x := NaturalLE.antisymm hle_rev hle
    have hy_eq : star x * u = y := star_word_mul_word_of_mul_right hO hx hu hy hux
    have hy_idem : y * star y = star x * x := by
      rw [← hy_eq, star_mul, star_star, mul_assoc (star x) u, ← mul_assoc u (star u) x, hEq_idem,
        ← mul_assoc (star x), ← mul_assoc (star x) x, InverseSemigroup.star_mul_self_mul_star]
    have hup : y * star y ∈ idempotentUpset O \ O :=
      hy_idem ▸ star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage hO hx
    exact (mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage hO hy hup).elim
  · exact Or.inl hEq'.symm
  · exact (hstar_ne h0).elim

/-- **Lemma 4.7 (uniform form)** (``, lines 412–446): For any valid normal
form $\alpha = \mathrm{hullNormalForm}\ w\ as\ v$, $x \in D_\alpha$ iff $x \in L$ and $\exists y
\in L$ with $x = v y$, $w y \in L$, and $a y \in L$ for all $a \in as$. -/
theorem mem_hullDomainSet_hullNormalForm_iff (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {w v : Option H} {as : List H}
    (hw : ∀ u ∈ w, u ∈ hullLanguage O) (has : as ≠ []) (hA : ∀ a ∈ as, a ∈ hullAlphabet O)
    (hv : ∀ u ∈ v, u ∈ hullLanguage O) {x : H} :
    x ∈ hullDomainSet O (hullNormalForm w as v) ↔
      x ∈ hullLanguage O ∧ ∃ y ∈ hullLanguage O,
        x = optionMul v y ∧ optionMul w y ∈ hullLanguage O ∧ ∀ a ∈ as, a * y ∈ hullLanguage O := by
  cases v with
  | none =>
    rw [mem_hullDomainSet_hullNormalForm_none_iff hO hw has hA]
    refine ⟨fun ⟨hxL, hwx, hall⟩ ↦ ⟨hxL, x, hxL, rfl, hwx, hall⟩,
      fun ⟨hxL, y, _, hxy, hwy, hall⟩ ↦ ?_⟩
    rw [optionMul_none] at hxy; subst hxy; exact ⟨hxL, hwy, hall⟩
  | some u =>
    have hu : u ∈ hullLanguage O := hv u rfl
    refine ⟨fun hx ↦ ?_, fun ⟨hxL, y, hyL, hxy, hwy, hall⟩ ↦ ?_⟩
    · have hxL : x ∈ hullLanguage O := hx.1
      have hle_α : NaturalLE (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u))
          (u * star u) := by
        rw [hullNormalForm_some_right, star_mul, star_star,
          show u * star (hullNormalForm w as none) * (hullNormalForm w as none * star u) =
            u * (star (hullNormalForm w as none) * hullNormalForm w as none) * star u by
            simp only [mul_assoc]]
        exact naturalLE_conj_star_right u (star_mul_self_mem_idempotents _)
      have hlt_u : NaturalLT (x * star x) (u * star u) := hx.2.trans_le hle_α
      rcases eq_or_exists_mul_of_naturalLE_mul_star_self hcomb hO hxL hu hlt_u.naturalLE with
        rfl | ⟨y, hyL, rfl⟩
      · exact (hlt_u.ne rfl).elim
      · have hstar_uy := star_word_mul_word_of_mul_right hO hu hxL hyL rfl
        have hne : hullNormalForm w as none * y ≠ 0 := by
          have hα_ne := mul_ne_zero_of_mem_hullDomainSet hx
          rwa [hullNormalForm_some_right, mul_assoc, hstar_uy] at hα_ne
        obtain ⟨hwy, hall⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA hyL).1.mp hne
        exact ⟨hxL, y, hyL, rfl, hwy, hall⟩
    · rw [optionMul_some] at hxy; subst hxy
      have hstar_uy := star_word_mul_word_of_mul_right hO hu hxL hyL rfl
      obtain ⟨_, hβ_y⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA hyL).2 ⟨hwy, hall⟩
      have hα_uy :
          (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * (u * y) =
            u * y := by
        rw [hullNormalForm_some_right, star_mul, star_star,
          show u * star (hullNormalForm w as none) * (hullNormalForm w as none * star u) *
              (u * y) =
            u * ((star (hullNormalForm w as none) * hullNormalForm w as none) *
              (star u * (u * y))) by simp only [mul_assoc], hstar_uy, hβ_y]
      refine ⟨hxL, naturalLT_iff.mpr ⟨?_, ?_⟩⟩
      · rw [naturalLE_idempotent_iff_eq_mul (mul_star_self_mem_idempotents (u * y)),
          ← mul_assoc, hα_uy]
      · simpa only [optionMul_some] using
          mul_star_self_ne_star_hullNormalForm_mul_self hO hw has hA hv hyL
            (Or.inl (ne_zero_of_mem_hullLanguage hxL))

theorem hullNormalForm_mul_of_mem_hullDomainSet (hO : IsMarkovIdempotentSet O)
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O)
    {x y : H} (hxL : x ∈ hullLanguage O) (hyL : y ∈ hullLanguage O) (hxy : x = optionMul v y)
    (hwy : optionMul w y ∈ hullLanguage O) (hall : ∀ a ∈ as, a * y ∈ hullLanguage O) :
    hullNormalForm w as v * x = optionMul w y := by
  subst hxy
  cases v with
  | none =>
    rw [optionMul_none]
    exact ((hullNormalForm_none_mul_word_iff hO hw has hA hyL).2 ⟨hwy, hall⟩).1
  | some u =>
    rw [optionMul_some] at hxL ⊢; rw [hullNormalForm_some_right, mul_assoc,
      star_word_mul_word_of_mul_right hO (hv u rfl) hxL hyL rfl]
    exact ((hullNormalForm_none_mul_word_iff hO hw has hA hyL).2 ⟨hwy, hall⟩).1

/-- **Lemma 4.7(1)** (``, line 415): For $\alpha = w a_1^* a_1 \cdots
a_n^* a_n u^*$ with $u \in L$, $x \in D_\alpha$ iff $\exists y \in L$, $x = u y$ and
$\alpha x = w y \in L$. -/
theorem mem_hullDomainSet_hullNormalForm_some_iff (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {w : Option H} (hw : ∀ s ∈ w, s ∈ hullLanguage O)
    {as : List H} (has : as ≠ []) (hA : ∀ a ∈ as, a ∈ hullAlphabet O)
    {u : H} (hu : u ∈ hullLanguage O) {x : H} :
    x ∈ hullDomainSet O (hullNormalForm w as (some u)) ↔
      ∃ y ∈ hullLanguage O, x = u * y ∧
        hullNormalForm w as (some u) * x = optionMul w y ∧ optionMul w y ∈ hullLanguage O := by
  have hv : ∀ s ∈ (some u : Option H), s ∈ hullLanguage O := by
    intro s hs; simp only [Option.mem_def, Option.some.injEq] at hs; exact hs ▸ hu
  rw [mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv]
  refine ⟨fun ⟨hxL, y, hyL, hxy, hwy, hall⟩ ↦
    ⟨y, hyL, hxy, hullNormalForm_mul_of_mem_hullDomainSet hO hw has hA hv hxL hyL hxy hwy hall,
      hwy⟩, fun ⟨y, hyL, hxy, hmul, hwy⟩ ↦ ?_⟩
  have hαx_ne : hullNormalForm w as (some u) * x ≠ 0 :=
    hmul.symm ▸ ne_zero_of_mem_hullLanguage hwy
  have hxL : x ∈ hullLanguage O :=
    hxy ▸ mul_mem_hullLanguage hu hyL (hxy ▸ right_ne_zero_of_mul hαx_ne)
  have hβ_ne : hullNormalForm w as none * y ≠ 0 := by
    rwa [hullNormalForm_some_right, mul_assoc,
      star_word_mul_word_of_mul_right hO hu hxL hyL hxy] at hαx_ne
  exact ⟨hxL, y, hyL, hxy, hwy, ((hullNormalForm_none_mul_word_iff hO hw has hA hyL).1.mp hβ_ne).2⟩

end DomainSetsAndLemma47

/-! ### 2. Proposition 4.8: Nonemptiness of $D_\alpha$ and Relative Right Reductivity (§4.2) -/

section RightReductiveRelativeTo

variable {H : Type*} [InverseSemigroupWithZero H] {O : Set H}

/-- The core idempotent $\tau_\alpha \in (\mathcal{O}^{\uparrow} - \mathcal{O}) \cup \{0\}$
associated with $\alpha = \mathrm{hullNormalForm}\ w\ as\ v$ (lines 451–453 and 474–476). -/
def hullNormalFormCoreIdempotent (w : Option H) (as : List H) (v : Option H) : H :=
  match v with
  | none => star (hullNormalForm w as none) * hullNormalForm w as none
  | some u => star u * (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * u

private def optionMulRight (x : H) : Option H → H | none => x | some u => x * star u

private lemma hullNormalForm_none_eq_coreIdempotent (w : Option H) (as : List H) :
    hullNormalForm w as none = optionMul w (hullNormalFormCoreIdempotent w as none) := by
  cases w with
  | none =>
    simp only [hullNormalFormCoreIdempotent, optionMul, hullNormalForm_none_none,
      star_hullDomainProd, mem_idempotents_iff.mp (hullDomainProd_mem_idempotents as)]
  | some s =>
    simp only [hullNormalFormCoreIdempotent, optionMul]
    nth_rw 1 [← InverseSemigroup.mul_star_mul_self (hullNormalForm (some s) as none)]
    simp only [hullNormalForm_some_none, star_mul, star_hullDomainProd, mul_assoc]
    rw [← mul_assoc (hullDomainProd as) (hullDomainProd as),
      mem_idempotents_iff.mp (hullDomainProd_mem_idempotents as)]

private lemma hullNormalForm_eq_coreIdempotent (w : Option H) (as : List H) (v : Option H) :
    hullNormalForm w as v =
      optionMul w (optionMulRight (hullNormalFormCoreIdempotent w as v) v) := by
  cases v with
  | none => exact hullNormalForm_none_eq_coreIdempotent w as
  | some u =>
    let β := hullNormalForm w as none
    have hcore : hullNormalFormCoreIdempotent w as (some u) * star u =
        hullNormalFormCoreIdempotent w as none * star u := by
      simp only [hullNormalFormCoreIdempotent, hullNormalForm_some_right, star_mul, star_star]
      rw [show star u * (u * star β * (β * star u)) * u =
          (star u * u) * (star β * β) * (star u * u) by simp only [β, mul_assoc],
        InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents u)
          (star_mul_self_mem_idempotents β),
        mul_assoc (star β * β), mem_idempotents_iff.mp (star_mul_self_mem_idempotents u),
        mul_assoc, InverseSemigroup.star_mul_self_mul_star]
    rw [optionMulRight, hcore, optionMul_mul, ← hullNormalForm_none_eq_coreIdempotent w as,
      hullNormalForm_some_right]

private lemma hullNormalFormCoreIdempotent_mem_idempotents (w : Option H) (as : List H)
    (v : Option H) : hullNormalFormCoreIdempotent w as v ∈ idempotents H := by
  cases v with
  | none => exact star_mul_self_mem_idempotents _
  | some u =>
    simpa only [hullNormalFormCoreIdempotent, star_star] using
      conj_star_right_mem_idempotents (star u)
        (star_mul_self_mem_idempotents (hullNormalForm w as (some u)))

private lemma hullNormalFormCoreIdempotent_eq_zero_iff (w : Option H) (as : List H)
    (v : Option H) : hullNormalFormCoreIdempotent w as v = 0 ↔ hullNormalForm w as v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by cases v <;> simp [hullNormalFormCoreIdempotent, h0]⟩
  rw [hullNormalForm_eq_coreIdempotent w as v, h0]; cases v <;> simp [optionMulRight]

private lemma hullNormalFormCoreIdempotent_mem_insert_zero (hO : IsMarkovIdempotentSet O)
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O) :
    hullNormalFormCoreIdempotent w as v ∈ insert (0 : H) (idempotentUpset O \ O) := by
  have hβ := star_hullNormalForm_none_mul_self_mem_insert_zero hO hw has hA
  cases v with
  | none => exact hβ
  | some u =>
    have hu_up : star u * u ∈ insert (0 : H) (idempotentUpset O \ O) :=
      Or.inr (star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage hO (hv u rfl))
    change star u * (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * u ∈ _
    rw [hullNormalForm_some_right, star_mul, star_star,
      show star u * (u * star (hullNormalForm w as none) *
          (hullNormalForm w as none * star u)) * u =
        (star u * u) * (star (hullNormalForm w as none) * hullNormalForm w as none) *
          (star u * u) by simp only [mul_assoc]]
    exact hO.upset_sdiff_mul_mem _ (hO.upset_sdiff_mul_mem _ hu_up _ hβ) _ hu_up

private lemma naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet
    (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    {w v : Option H} {as : List H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) (has : as ≠ [])
    (hA : ∀ a ∈ as, a ∈ hullAlphabet O) (hv : ∀ u ∈ v, u ∈ hullLanguage O)
    {a : H} (ha : a ∈ hullAlphabet O) :
    NaturalLE (a * star a) (hullNormalFormCoreIdempotent w as v) ↔
      optionMul v a ∈ hullDomainSet O (hullNormalForm w as v) := by
  have haL : a ∈ hullLanguage O := hullAlphabet_subset_hullLanguage hO ha
  have ha_idem : a * star a ∈ idempotents H := mul_star_self_mem_idempotents a
  have hτ_idem := hullNormalFormCoreIdempotent_mem_idempotents w as v
  have hτ_a : NaturalLE (a * star a) (hullNormalFormCoreIdempotent w as v) ↔
      hullNormalFormCoreIdempotent w as v * a ≠ 0 := by
    rw [naturalLE_idempotent_iff_eq_mul ha_idem]
    refine ⟨fun hEq h0 ↦ ne_zero_of_mem_hullAlphabet hO ha ?_, fun hne ↦ ?_⟩
    · rw [← InverseSemigroup.mul_star_mul_self a, hEq, mul_assoc,
        InverseSemigroup.mul_star_mul_self, h0]
    · have hτ_up : hullNormalFormCoreIdempotent w as v ∈ insert (0 : H) (idempotentUpset O) :=
        (hullNormalFormCoreIdempotent_mem_insert_zero hO hw has hA hv).imp id And.left
      have ha_up : a * star a ∈ insert (0 : H) (idempotentUpset O) :=
        Or.inr (subset_idempotentUpset hO.subset_idempotents (mem_hullAlphabet_iff.mp ha).2)
      have hprod_ne : hullNormalFormCoreIdempotent w as v * (a * star a) ≠ 0 := fun h0 ↦
        hne (by rw [← InverseSemigroup.mul_star_mul_self a,
          ← mul_assoc (hullNormalFormCoreIdempotent w as v), h0, zero_mul])
      obtain ⟨_, e, he, he_le⟩ :=
        mem_idempotentUpset_iff.mp ((hO.upset_mul_mem _ hτ_up _ ha_up).resolve_left hprod_ne)
      have hle_right := naturalLE_mul_right_of_idempotents hτ_idem ha_idem
      have he_eq : e = a * star a :=
        hO.orthogonal.eq_of_naturalLE hO.subset_idempotents hO.ne_zero
          he (mem_hullAlphabet_iff.mp ha).2 (he_le.trans hle_right)
      exact NaturalLE.antisymm (he_eq ▸ he_le) hle_right
  rw [hτ_a, mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv]
  cases v with
  | none =>
    simp only [hullNormalFormCoreIdempotent, optionMul_none]
    refine ⟨fun hne ↦ ?_, fun ⟨_, y, _, hxy, hwy, hall⟩ ↦ ?_⟩
    · obtain ⟨hwa, hall⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA haL).1.mp
        (right_ne_zero_of_mul (by rwa [mul_assoc] at hne))
      exact ⟨haL, a, haL, rfl, hwa, hall⟩
    · subst y; rw [((hullNormalForm_none_mul_word_iff hO hw has hA haL).2 ⟨hwy, hall⟩).2]
      exact ne_zero_of_mem_hullLanguage haL
  | some u =>
    have hu : u ∈ hullLanguage O := hv u rfl
    simp only [hullNormalFormCoreIdempotent, optionMul_some]
    refine ⟨fun hne ↦ ?_, fun ⟨huaL, y, hyL, huy, hwy, hall⟩ ↦ ?_⟩
    · have hrew :
          star u * (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * u * a =
            (star u * u) * ((star (hullNormalForm w as none) * hullNormalForm w as none) *
              (star u * (u * a))) := by
        rw [hullNormalForm_some_right, star_mul, star_star]; simp only [mul_assoc]
      rw [hrew] at hne
      have hua_ne : u * a ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, mul_zero, mul_zero])
      have huaL : u * a ∈ hullLanguage O := mul_mem_hullLanguage hu haL hua_ne
      rw [star_word_mul_word_of_mul_right hO hu huaL haL rfl] at hne
      obtain ⟨hwa, hall⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA haL).1.mp
        (right_ne_zero_of_mul (by rw [← mul_assoc]; exact right_ne_zero_of_mul hne))
      exact ⟨huaL, a, haL, rfl, hwa, hall⟩
    · have hya : y = a := by
        rw [← star_word_mul_word_of_mul_right hO hu huaL haL rfl,
          ← star_word_mul_word_of_mul_right hO hu huaL hyL huy]
      subst y; have hstar_ua := star_word_mul_word_of_mul_right hO hu huaL haL rfl
      obtain ⟨_, hβ_a⟩ := (hullNormalForm_none_mul_word_iff hO hw has hA haL).2 ⟨hwy, hall⟩
      have hEq :
          star u * (star (hullNormalForm w as (some u)) * hullNormalForm w as (some u)) * u * a =
            a := by
        rw [hullNormalForm_some_right, star_mul, star_star,
          show star u * (u * star (hullNormalForm w as none) *
              (hullNormalForm w as none * star u)) * u * a =
            star u * (u * ((star (hullNormalForm w as none) * hullNormalForm w as none) *
              (star u * (u * a)))) by simp only [mul_assoc], hstar_ua, hβ_a, hstar_ua]
      rw [hEq]; exact ne_zero_of_mem_hullLanguage haL

/-- **First part of Proposition 4.8** (`Markov.tex:450–458`): If $L$ generates $H$, then
$\alpha \neq 0$ implies $D_\alpha \neq \emptyset$. -/
theorem hullDomainSet_nonempty_of_ne_zero (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O))
    {α : H} (hα : α ≠ 0) : (hullDomainSet O α).Nonempty := by
  obtain ⟨w, as, v, hw, has, hA, hv, rfl⟩ :=
    exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen α hα) hα
  have hτ_up : hullNormalFormCoreIdempotent w as v ∈ idempotentUpset O \ O :=
    (hullNormalFormCoreIdempotent_mem_insert_zero hO hw has hA hv).resolve_left
      ((hullNormalFormCoreIdempotent_eq_zero_iff w as v).not.mpr hα)
  obtain ⟨_, e, he, he_le⟩ := mem_idempotentUpset_iff.mp hτ_up.1
  rw [eq_mul_star_image_hullAlphabet hcomb hO hgen] at he; rcases he with ⟨a, ha, rfl⟩
  exact ⟨optionMul v a,
    (naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet hcomb hO hw has hA hv ha).mp he_le⟩

theorem hullDomainSet_eq_empty_iff (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) {α : H} :
    hullDomainSet O α = ∅ ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hullDomainSet_zero O⟩
  by_contra hα; exact (hullDomainSet_nonempty_of_ne_zero hcomb hO hgen hα).ne_empty h

private lemma exists_wordList_optionMul {w : Option H} (hw : ∀ u ∈ w, u ∈ hullLanguage O) :
    ∃ l : List H, (∀ c ∈ l, c ∈ hullAlphabet O) ∧ (w = none ↔ l = []) ∧
      (∀ u, w = some u → l ≠ [] ∧ listProdZero l = u) ∧
      ∀ {y : List H}, y ≠ [] → listProdZero (l ++ y) = optionMul w (listProdZero y) := by
  cases w with
  | none => refine ⟨[], by simp, by simp, by simp, fun _ ↦ by simp⟩
  | some u =>
    rcases mem_hullLanguage_iff.mp (hw u rfl) with ⟨_, l, hl, hAl, rfl⟩
    refine ⟨l, hAl, by simp [hl], fun u' hu' ↦ by cases hu'; exact ⟨hl, rfl⟩,
      fun hy ↦ by simp [listProdZero_append hl hy]⟩

private lemma optionMul_letter_eq_optionMul_imp (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O)
    {w₁ w₂ : Option H} (hw₁ : ∀ u ∈ w₁, u ∈ hullLanguage O) (hw₂ : ∀ u ∈ w₂, u ∈ hullLanguage O)
    {a₁ a₂ y₁ y₂ : H} (ha₁ : a₁ ∈ hullAlphabet O) (ha₂ : a₂ ∈ hullAlphabet O)
    (hy₁ : y₁ ∈ hullLanguage O) (hy₂ : y₂ ∈ hullLanguage O)
    (h₁L : optionMul w₁ a₁ ∈ hullLanguage O) (h₂L : optionMul w₂ a₂ ∈ hullLanguage O)
    (h₁ : optionMul w₁ a₁ = optionMul w₂ y₁) (h₂ : optionMul w₂ a₂ = optionMul w₁ y₂) :
    w₁ = w₂ := by
  obtain ⟨l₁, hAl₁, hnone₁, hsome₁, hprod₁⟩ := exists_wordList_optionMul hw₁
  obtain ⟨l₂, hAl₂, hnone₂, hsome₂, hprod₂⟩ := exists_wordList_optionMul hw₂
  rcases mem_hullLanguage_iff.mp hy₁ with ⟨_, ly₁, hly₁, hAly₁, rfl⟩
  rcases mem_hullLanguage_iff.mp hy₂ with ⟨_, ly₂, hly₂, hAly₂, rfl⟩
  have h1_prod : listProdZero (l₁ ++ [a₁]) = listProdZero (l₂ ++ ly₁) := by
    rw [hprod₁ (List.cons_ne_nil a₁ []), hprod₂ hly₁, listProdZero_singleton, h₁]
  have h2_prod : listProdZero (l₂ ++ [a₂]) = listProdZero (l₁ ++ ly₂) := by
    rw [hprod₂ (List.cons_ne_nil a₂ []), hprod₁ hly₂, listProdZero_singleton, h₂]
  have h1_ne : listProdZero (l₁ ++ [a₁]) ≠ 0 := by
    rw [hprod₁ (List.cons_ne_nil a₁ []), listProdZero_singleton]
    exact ne_zero_of_mem_hullLanguage h₁L
  have h2_ne : listProdZero (l₂ ++ [a₂]) ≠ 0 := by
    rw [hprod₂ (List.cons_ne_nil a₂ []), listProdZero_singleton]
    exact ne_zero_of_mem_hullLanguage h₂L
  have hA_app : ∀ {p q : List H}, (∀ c ∈ p, c ∈ hullAlphabet O) →
      (∀ c ∈ q, c ∈ hullAlphabet O) → ∀ c ∈ p ++ q, c ∈ hullAlphabet O :=
    fun hp hq c hc ↦ (List.mem_append.mp hc).elim (hp c) (hq c)
  have hlist₁ := wordList_eq_of_listProdZero_eq hcomb hO
    (List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil a₁ []))
    (List.append_ne_nil_of_right_ne_nil l₂ hly₁)
    (hA_app hAl₁ (by simpa using ha₁)) (hA_app hAl₂ hAly₁) h1_ne h1_prod
  have hlist₂ := wordList_eq_of_listProdZero_eq hcomb hO
    (List.append_ne_nil_of_right_ne_nil l₂ (List.cons_ne_nil a₂ []))
    (List.append_ne_nil_of_right_ne_nil l₁ hly₂)
    (hA_app hAl₂ (by simpa using ha₂)) (hA_app hAl₁ hAly₂) h2_ne h2_prod
  have hlen₁ := congrArg List.length hlist₁; have hlen₂ := congrArg List.length hlist₂
  have hpos₁ := List.length_pos_of_ne_nil hly₁; have hpos₂ := List.length_pos_of_ne_nil hly₂
  simp only [List.length_append, List.length_singleton] at hlen₁ hlen₂
  have hl_eq : l₁ = l₂ := (List.append_inj hlist₁ (by omega)).1
  cases w₁ with
  | none => exact (hnone₂.mpr (hl_eq ▸ hnone₁.mp rfl)).symm
  | some u₁ =>
    obtain ⟨hl₁_ne, rfl⟩ := hsome₁ u₁ rfl
    cases w₂ with
    | none => exact (hl₁_ne (hl_eq.symm ▸ hnone₂.mp rfl)).elim
    | some u₂ => obtain ⟨_, rfl⟩ := hsome₂ u₂ rfl; rw [hl_eq]

/-- **Proposition 4.8** (`Markov.tex:447–483`): If $L$ generates $H$, then $H$ is right reductive
relative to $L$. -/
theorem isRightReductiveRelativeTo_of_generatesWithZero (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) (hgen : GeneratesWithZero (hullLanguage O)) :
    IsRightReductiveRelativeTo O := by
  intro α β hD hmul
  by_cases hα0 : α = 0
  · subst hα0; rw [hullDomainSet_zero, eq_comm, hullDomainSet_eq_empty_iff hcomb hO hgen] at hD
    exact hD.symm
  · have hβ0 : β ≠ 0 := fun h0 ↦ hα0 <| by
      rwa [h0, hullDomainSet_zero, hullDomainSet_eq_empty_iff hcomb hO hgen] at hD
    obtain ⟨w, as, v, hw, has, hA, hv, rfl⟩ :=
      exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen α hα0) hα0
    obtain ⟨t, bs, z, ht, hbs, hB, hz, rfl⟩ :=
      exists_hullNormalForm_of_mem_closure hcomb hO (generatesWithZero_iff.mp hgen β hβ0) hβ0
    have hτα_up : hullNormalFormCoreIdempotent w as v ∈ idempotentUpset O \ O :=
      (hullNormalFormCoreIdempotent_mem_insert_zero hO hw has hA hv).resolve_left
        ((hullNormalFormCoreIdempotent_eq_zero_iff w as v).not.mpr hα0)
    have hτβ_up : hullNormalFormCoreIdempotent t bs z ∈ idempotentUpset O \ O :=
      (hullNormalFormCoreIdempotent_mem_insert_zero hO ht hbs hB hz).resolve_left
        ((hullNormalFormCoreIdempotent_eq_zero_iff t bs z).not.mpr hβ0)
    obtain ⟨_, e₁, he₁, he₁_le⟩ := mem_idempotentUpset_iff.mp hτα_up.1
    obtain ⟨_, e₂, he₂, he₂_le⟩ := mem_idempotentUpset_iff.mp hτβ_up.1
    rw [eq_mul_star_image_hullAlphabet hcomb hO hgen] at he₁ he₂
    rcases he₁ with ⟨a, ha, rfl⟩; rcases he₂ with ⟨b, hb, rfl⟩
    have hva_Dα : optionMul v a ∈ hullDomainSet O (hullNormalForm w as v) :=
      (naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet hcomb hO hw has hA hv ha).mp
        he₁_le
    have hzb_Dβ : optionMul z b ∈ hullDomainSet O (hullNormalForm t bs z) :=
      (naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet hcomb hO ht hbs hB hz hb).mp
        he₂_le
    obtain ⟨hvaL, y₁, hy₁L, hva_eq, hty₁, hall_β⟩ :=
      (mem_hullDomainSet_hullNormalForm_iff hcomb hO ht hbs hB hz).mp (hD ▸ hva_Dα)
    obtain ⟨hzbL, y₂, hy₂L, hzb_eq, _, _⟩ :=
      (mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv).mp (hD.symm ▸ hzb_Dβ)
    have hvz : v = z :=
      optionMul_letter_eq_optionMul_imp hcomb hO hv hz ha hb hy₁L hy₂L hvaL hzbL hva_eq hzb_eq
    subst hvz; have haL : a ∈ hullLanguage O := hullAlphabet_subset_hullLanguage hO ha
    obtain ⟨_, y₀, hy₀L, hva_self, hwy₀, hall_α⟩ :=
      (mem_hullDomainSet_hullNormalForm_iff hcomb hO hw has hA hv).mp hva_Dα
    have hcancel : ∀ {y : H}, y ∈ hullLanguage O → optionMul v a = optionMul v y → y = a :=
      fun hy hEq ↦ by
        cases v with
        | none => exact hEq.symm
        | some u =>
          rw [← star_word_mul_word_of_mul_right hO (hv u rfl) hvaL haL rfl,
            ← star_word_mul_word_of_mul_right hO (hv u rfl) hvaL hy hEq]
    cases hcancel hy₀L hva_self; cases hcancel hy₁L hva_eq
    have hα_va :=
      hullNormalForm_mul_of_mem_hullDomainSet hO hw has hA hv hvaL haL rfl hwy₀ hall_α
    have hβ_va :=
      hullNormalForm_mul_of_mem_hullDomainSet hO ht hbs hB hv hvaL haL rfl hty₁ hall_β
    have hwa_eq_ta : optionMul w a = optionMul t a := by
      rw [← hα_va, ← hβ_va]; exact hmul (optionMul v a) hva_Dα
    have hwt : w = t :=
      optionMul_letter_eq_optionMul_imp hcomb hO hw ht ha ha haL haL hwy₀ hty₁
        hwa_eq_ta hwa_eq_ta.symm
    subst hwt
    have hinter : O ∩ principalDownset (hullNormalFormCoreIdempotent w as v) =
        O ∩ principalDownset (hullNormalFormCoreIdempotent w bs v) := by
      ext e; simp only [Set.mem_inter_iff, mem_principalDownset_iff]
      refine and_congr_right fun heO ↦ and_congr_right fun _ ↦ ?_
      rw [eq_mul_star_image_hullAlphabet hcomb hO hgen] at heO; rcases heO with ⟨c, hc, rfl⟩
      rw [naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet hcomb hO hw has hA hv hc, hD,
        naturalLE_coreIdempotent_iff_optionMul_mem_hullDomainSet hcomb hO hw hbs hB hv hc]
    have hcore_eq := hO.eq_of_inter_principalDownset_eq _ hτα_up _ hτβ_up hinter
    rw [hullNormalForm_eq_coreIdempotent w as v, hullNormalForm_eq_coreIdempotent w bs v, hcore_eq]

end RightReductiveRelativeTo

end Papers.arxiv_2102_13612
