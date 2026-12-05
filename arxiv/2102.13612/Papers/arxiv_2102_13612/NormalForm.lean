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

public import Papers.arxiv_2102_13612.MarkovShift

/-!
# Product Rules and Normal Form in $H(S_T)$ (§3)

This module formalizes Lemma 3.1, Remark 3.2, and Theorem 3.3 (lines 158–215) of Beaupré,
Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. Action, domain, and range of generators $\theta_u \in H(S_T)$ on $L_T$.
2. **Lemma 3.1** (``): products $\theta_u \theta_v$ and
   $\theta_u^{-1} \theta_v$.
3. **Remark 3.2** (``) & last-letter domain idempotent identity
   (`star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast`).
4. **Theorem 3.3**: normal form
   $\theta_s \theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n} \theta_w^{-1}$
   (`markovNormalForm`) for nonzero elements (`exists_markovNormalForm_of_ne_zero`) and nonzero
   idempotents (`exists_idempotent_markovNormalForm_of_ne_zero`) of $H(S_T)$.
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

variable {A : Type*} {T : Matrix A A ℕ}

/-! ### 1. Domain, Range, and Evaluation of $\theta_u$ on $L_T$ -/

private lemma ext_markovInverseHull {γ₁ γ₂ : MarkovInverseHull T}
    (h : ∀ x y : NonzeroElem (MarkovSemigroup T),
      y ∈ (γ₁ : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv x ↔
        y ∈ (γ₂ : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv x) :
    γ₁ = γ₂ :=
  Subtype.ext (MulOpposite.unop_injective (PartialPerm.ext_mem_iff h))

theorem languageEquivNonzero_symm_mem (x : NonzeroElem (MarkovSemigroup T)) :
    (MarkovSemigroup.languageEquivNonzero.symm x : List A) ∈ markovLanguage T :=
  (MarkovSemigroup.languageEquivNonzero.symm x).2

theorem languageEquivNonzero_symm_ne_nil (x : NonzeroElem (MarkovSemigroup T)) :
    (MarkovSemigroup.languageEquivNonzero.symm x : List A) ≠ [] :=
  ne_nil_of_mem_markovLanguage (languageEquivNonzero_symm_mem x)

private lemma val_eq_word_languageEquivNonzero_symm (x : NonzeroElem (MarkovSemigroup T)) :
    x.1 = MarkovSemigroup.word (MarkovSemigroup.languageEquivNonzero.symm x : List A)
      (languageEquivNonzero_symm_mem x) := by
  rw [← MarkovSemigroup.languageEquivNonzero_apply, Equiv.apply_symm_apply]

theorem mem_markovLanguage_of_mem_withOne_of_ne_nil {s : List A}
    (hs : s ∈ markovLanguageWithOne T) (hs0 : s ≠ []) : s ∈ markovLanguage T :=
  (mem_markovLanguageWithOne_iff.mp hs).resolve_left hs0

/-- On nonzero elements $x, y \in S_T \setminus \{0\}$ identified with words in $L_T$ via
`MarkovSemigroup.languageEquivNonzero`, $y = \theta_u(x)$ if and only if the word of $y$ is the
concatenation $u x$. -/
theorem mem_toPEquiv_unop_markovTheta_iff {u : List A} (hu : u ∈ markovLanguage T)
    {x y : NonzeroElem (MarkovSemigroup T)} :
    y ∈ (markovTheta u hu : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv x ↔
      (MarkovSemigroup.languageEquivNonzero.symm y : List A) =
        u ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) := by
  rw [coe_markovTheta, mem_toPEquiv_unop_hullTheta_iff]
  let xw : List A := (MarkovSemigroup.languageEquivNonzero.symm x : List A)
  let hxw : xw ∈ markovLanguage T := languageEquivNonzero_symm_mem x
  let yw : List A := (MarkovSemigroup.languageEquivNonzero.symm y : List A)
  let hyw : yw ∈ markovLanguage T := languageEquivNonzero_symm_mem y
  rw [val_eq_word_languageEquivNonzero_symm x, val_eq_word_languageEquivNonzero_symm y]
  change MarkovSemigroup.word yw hyw = MarkovSemigroup.word u hu * MarkovSemigroup.word xw hxw ↔
    yw = u ++ xw
  by_cases hux : u ++ xw ∈ markovLanguage T
  · rw [MarkovSemigroup.word_mul_word_of_mem hu hxw hux, MarkovSemigroup.word_inj]
  · rw [MarkovSemigroup.word_mul_word_of_notMem hu hxw hux]
    exact ⟨fun h ↦ (MarkovSemigroup.word_ne_zero yw hyw h).elim,
      fun h ↦ (hux (h ▸ hyw)).elim⟩

theorem mem_toPEquiv_unop_star_markovTheta_iff {u : List A} (hu : u ∈ markovLanguage T)
    {x y : NonzeroElem (MarkovSemigroup T)} :
    y ∈ ((star (markovTheta u hu) : MarkovInverseHull T) :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv x ↔
      (MarkovSemigroup.languageEquivNonzero.symm x : List A) =
        u ++ (MarkovSemigroup.languageEquivNonzero.symm y : List A) := by
  change y ∈ (markovTheta u hu :
      (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv.symm x ↔ _
  rw [Option.mem_def, PEquiv.eq_some_iff, ← Option.mem_def, mem_toPEquiv_unop_markovTheta_iff]

/-- The domain of $\theta_u$ is $\{x \in S_T \setminus \{0\} : u x \in L_T\}$. -/
theorem dom_unop_markovTheta {u : List A} (hu : u ∈ markovLanguage T) :
    (markovTheta u hu : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (MarkovSemigroup T) |
        u ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) ∈ markovLanguage T} := by
  ext x; rw [PartialPerm.mem_dom_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hux ↦ ⟨MarkovSemigroup.languageEquivNonzero ⟨u ++ _, hux⟩, ?_⟩⟩
  · rw [mem_toPEquiv_unop_markovTheta_iff] at hy; exact hy ▸ languageEquivNonzero_symm_mem y
  · rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply]

/-- The range of $\theta_u$ is $u L_T = \{y \in S_T \setminus \{0\} : \exists x \in L_T,\,
y = u x\}$ (Section 3, line 218). -/
theorem ran_unop_markovTheta {u : List A} (hu : u ∈ markovLanguage T) :
    (markovTheta u hu : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.ran =
      {y : NonzeroElem (MarkovSemigroup T) |
        ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = u ++ x} := by
  ext y; rw [PartialPerm.mem_ran_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨xw, hxw, hy⟩ ↦ ?_⟩
  · rw [mem_toPEquiv_unop_markovTheta_iff] at hx; exact ⟨_, languageEquivNonzero_symm_mem x, hx⟩
  · refine ⟨MarkovSemigroup.languageEquivNonzero ⟨xw, hxw⟩, ?_⟩
    rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply]; exact hy

/-- The range idempotent $\theta_u \theta_u^{-1}$ is the partial identity on $u L_T$
(Section 3, line 218). -/
theorem markovTheta_mul_star_self {u : List A} (hu : u ∈ markovLanguage T) :
    ((markovTheta u hu * star (markovTheta u hu) : MarkovInverseHull T) :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) =
      leftPartialId {y : NonzeroElem (MarkovSemigroup T) |
        ∃ x ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm y : List A) = u ++ x} := by
  rw [InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star,
    mul_star_self_eq_leftPartialId_ran, ran_unop_markovTheta]

/-- The domain idempotent $\theta_u^{-1} \theta_u$ is the partial identity on
$\{x \in S_T \setminus \{0\} : u x \in L_T\}$. -/
theorem star_markovTheta_mul_self {u : List A} (hu : u ∈ markovLanguage T) :
    ((star (markovTheta u hu) * markovTheta u hu : MarkovInverseHull T) :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) =
      leftPartialId {x : NonzeroElem (MarkovSemigroup T) |
        u ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) ∈ markovLanguage T} := by
  rw [InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star,
    star_mul_self_eq_leftPartialId_dom, dom_unop_markovTheta]

/-- Under `HasNoZeroRows T`, every generator $\theta_u$ ($u \in L_T$) is nonzero. -/
theorem markovTheta_ne_zero (hrow : HasNoZeroRows T) {u : List A} (hu : u ∈ markovLanguage T) :
    markovTheta u hu ≠ 0 := by
  have hu_ne : u ≠ [] := ne_nil_of_mem_markovLanguage hu
  rw [Ne, Subtype.ext_iff, coe_zero_zeroInverseHull, ← Ne, ne_zero_iff_dom_unop_nonempty,
    dom_unop_markovTheta]
  obtain ⟨b, hb⟩ := hasNoZeroRows_iff.mp hrow (u.getLast hu_ne)
  have hb_mem : [b] ∈ markovLanguage T := singleton_mem_markovLanguage hrow b
  refine ⟨MarkovSemigroup.languageEquivNonzero ⟨[b], hb_mem⟩, ?_⟩
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact (append_mem_markovLanguage_iff hrow hu_ne (List.cons_ne_nil b [])).mpr ⟨hu, hb_mem, hb⟩

/-! ### 2. Lemma 3.1: Products of Generators $\theta_u \theta_v$ and $\theta_u^{-1} \theta_v$ -/

/-- **Lemma 3.1, first assertion (valid product case, ``)**:
for $u, v \in L_T$ with $u v \in L_T$, $\theta_u \theta_v = \theta_{u v}$. -/
theorem markovTheta_mul_markovTheta_of_mem {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) (huv : u ++ v ∈ markovLanguage T) :
    markovTheta u hu * markovTheta v hv = markovTheta (u ++ v) huv := by
  refine ext_markovInverseHull fun x y ↦ ?_
  rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff,
    mem_toPEquiv_unop_markovTheta_iff]
  refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [mem_toPEquiv_unop_markovTheta_iff] at hzx hyz; rw [hyz, hzx, List.append_assoc]
  · have hvx : v ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) ∈ markovLanguage T := by
      have hy_mem := languageEquivNonzero_symm_mem y; rw [hy, List.append_assoc] at hy_mem
      exact right_mem_markovLanguage_of_append
        (List.append_ne_nil_of_left_ne_nil (ne_nil_of_mem_markovLanguage hv) _) hy_mem
    refine ⟨MarkovSemigroup.languageEquivNonzero ⟨v ++ _, hvx⟩, ?_, ?_⟩
    · rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply]
    · rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply, hy, List.append_assoc]

/-- **Lemma 3.1, first assertion (zero product case, ``)**:
for $u, v \in L_T$ with $u v \notin L_T$, $\theta_u \theta_v = 0$. -/
theorem markovTheta_mul_markovTheta_of_notMem {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) (huv : u ++ v ∉ markovLanguage T) :
    markovTheta u hu * markovTheta v hv = 0 := by
  refine ext_markovInverseHull fun x y ↦ ?_
  rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff, coe_zero_zeroInverseHull]
  refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun h ↦ by cases h⟩
  rw [mem_toPEquiv_unop_markovTheta_iff] at hzx hyz
  have hy_mem := languageEquivNonzero_symm_mem y; rw [hyz, hzx, ← List.append_assoc] at hy_mem
  exact (huv (left_mem_markovLanguage_of_append
    (List.append_ne_nil_of_left_ne_nil (ne_nil_of_mem_markovLanguage hu) v) hy_mem)).elim

/-- **Lemma 3.1, first assertion (``, lines 159–164)**:
for $u, v \in L_T$, $\theta_u \theta_v = \theta_{u v}$ if $u v \in L_T$, and $0$ otherwise. -/
theorem markovTheta_mul_markovTheta {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) :
    (∀ huv : u ++ v ∈ markovLanguage T,
      markovTheta u hu * markovTheta v hv = markovTheta (u ++ v) huv) ∧
    (u ++ v ∉ markovLanguage T → markovTheta u hu * markovTheta v hv = 0) :=
  ⟨markovTheta_mul_markovTheta_of_mem hu hv, markovTheta_mul_markovTheta_of_notMem hu hv⟩

/-- **Lemma 3.1, second assertion (right extension case, ``)**:
if $v = u v'$ for $u, v, v' \in L_T$, then $\theta_u^{-1} \theta_v = \theta_{v'}$. -/
theorem star_markovTheta_mul_markovTheta_of_append_right (hrow : HasNoZeroRows T)
    {u v v' : List A} (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T)
    (hv' : v' ∈ markovLanguage T) (h : v = u ++ v') :
    star (markovTheta u hu) * markovTheta v hv = markovTheta v' hv' := by
  refine ext_markovInverseHull fun x y ↦ ?_
  rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff,
    mem_toPEquiv_unop_markovTheta_iff]
  refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [mem_toPEquiv_unop_markovTheta_iff] at hzx
    rw [mem_toPEquiv_unop_star_markovTheta_iff] at hyz
    have hEq : u ++ (MarkovSemigroup.languageEquivNonzero.symm y : List A) =
        u ++ (v' ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A)) := by
      rw [← hyz, hzx, h, List.append_assoc]
    exact List.append_cancel_left hEq
  · have hlast : v.getLast (ne_nil_of_mem_markovLanguage hv) =
        v'.getLast (ne_nil_of_mem_markovLanguage hv') := by
      subst h; exact List.getLast_append_of_ne_nil
        (ne_nil_of_mem_markovLanguage hv) (ne_nil_of_mem_markovLanguage hv')
    have hvx : v ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) ∈ markovLanguage T := by
      rw [append_mem_markovLanguage_iff_getLast_cons hrow hv (languageEquivNonzero_symm_ne_nil x),
        hlast, ← append_mem_markovLanguage_iff_getLast_cons hrow hv'
          (languageEquivNonzero_symm_ne_nil x), ← hy]
      exact languageEquivNonzero_symm_mem y
    refine ⟨MarkovSemigroup.languageEquivNonzero ⟨v ++ _, hvx⟩, ?_, ?_⟩
    · rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply]
    · rw [mem_toPEquiv_unop_star_markovTheta_iff, Equiv.symm_apply_apply]
      dsimp only; rw [hy, h, List.append_assoc]

/-- **Lemma 3.1, second assertion (left extension case, ``)**:
if $u = v u'$ for $u, v, u' \in L_T$, then $\theta_u^{-1} \theta_v = \theta_{u'}^{-1}$. -/
theorem star_markovTheta_mul_markovTheta_of_append_left (hrow : HasNoZeroRows T)
    {u v u' : List A} (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T)
    (hu' : u' ∈ markovLanguage T) (h : u = v ++ u') :
    star (markovTheta u hu) * markovTheta v hv = star (markovTheta u' hu') := by
  rw [← star_star (star (markovTheta u hu) * markovTheta v hv), star_mul, star_star,
    star_markovTheta_mul_markovTheta_of_append_right hrow hv hu hu' h]

/-- **Lemma 3.1, second assertion (equal words case, ``)**:
if $u = v$, then $\theta_u^{-1} \theta_v = \theta_u^{-1} \theta_u$. -/
theorem star_markovTheta_mul_markovTheta_self {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) (h : u = v) :
    star (markovTheta u hu) * markovTheta v hv = star (markovTheta u hu) * markovTheta u hu := by
  subst h; rfl

/-- **Lemma 3.1, second assertion (prefix-incomparable case, ``)**:
if $v$ is not of the form $u v'$ ($v' \in L_T$), $u$ is not of the form $v u'$ ($u' \in L_T$),
and $u \neq v$, then $\theta_u^{-1} \theta_v = 0$. -/
theorem star_markovTheta_mul_markovTheta_of_incomparable {u v : List A}
    (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T)
    (hright : ∀ v' ∈ markovLanguage T, v ≠ u ++ v')
    (hleft : ∀ u' ∈ markovLanguage T, u ≠ v ++ u') (hne : u ≠ v) :
    star (markovTheta u hu) * markovTheta v hv = 0 := by
  refine ext_markovInverseHull fun x y ↦ ?_
  rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff, coe_zero_zeroInverseHull]
  refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun h ↦ by cases h⟩
  rw [mem_toPEquiv_unop_markovTheta_iff] at hzx; rw [mem_toPEquiv_unop_star_markovTheta_iff] at hyz
  have hEq : v ++ (MarkovSemigroup.languageEquivNonzero.symm x : List A) =
      u ++ (MarkovSemigroup.languageEquivNonzero.symm y : List A) := hzx.symm.trans hyz
  rcases List.append_eq_append_iff.mp hEq with ⟨u', hu_eq, _⟩ | ⟨v', hv_eq, _⟩
  · rcases eq_or_ne u' [] with rfl | hu'_ne
    · rw [List.append_nil] at hu_eq; exact (hne hu_eq).elim
    · exact (hleft u' (right_mem_markovLanguage_of_append hu'_ne (hu_eq ▸ hu)) hu_eq).elim
  · rcases eq_or_ne v' [] with rfl | hv'_ne
    · rw [List.append_nil] at hv_eq; exact (hne hv_eq.symm).elim
    · exact (hright v' (right_mem_markovLanguage_of_append hv'_ne (hv_eq ▸ hv)) hv_eq).elim

/-- **Lemma 3.1, second assertion (``, lines 166–173)**:
complete four-way classification of $\theta_u^{-1} \theta_v$ for $u, v \in L_T$. -/
theorem star_markovTheta_mul_markovTheta (hrow : HasNoZeroRows T) {u v : List A}
    (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T) :
    (∀ v' (hv' : v' ∈ markovLanguage T), v = u ++ v' →
      star (markovTheta u hu) * markovTheta v hv = markovTheta v' hv') ∧
    (∀ u' (hu' : u' ∈ markovLanguage T), u = v ++ u' →
      star (markovTheta u hu) * markovTheta v hv = star (markovTheta u' hu')) ∧
    (u = v →
      star (markovTheta u hu) * markovTheta v hv = star (markovTheta u hu) * markovTheta u hu) ∧
    ((∀ v' ∈ markovLanguage T, v ≠ u ++ v') →
      (∀ u' ∈ markovLanguage T, u ≠ v ++ u') → u ≠ v →
      star (markovTheta u hu) * markovTheta v hv = 0) :=
  ⟨fun _ hv' h ↦ star_markovTheta_mul_markovTheta_of_append_right hrow hu hv hv' h,
   fun _ hu' h ↦ star_markovTheta_mul_markovTheta_of_append_left hrow hu hv hu' h,
   star_markovTheta_mul_markovTheta_self hu hv,
   star_markovTheta_mul_markovTheta_of_incomparable hu hv⟩

/-! ### 3. Remark 3.2 and Last-Letter Domain Idempotent Identity -/

/-- **Remark 3.2 (valid concatenation case, ``, lines 184–191)**:
for $u, v \in L_T$ with $u v \in L_T$, $\theta_u^{-1} \theta_u \theta_v = \theta_v$. -/
theorem star_markovTheta_mul_self_mul_markovTheta_of_mem (hrow : HasNoZeroRows T)
    {u v : List A} (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T)
    (huv : u ++ v ∈ markovLanguage T) :
    star (markovTheta u hu) * markovTheta u hu * markovTheta v hv = markovTheta v hv := by
  rw [mul_assoc, markovTheta_mul_markovTheta_of_mem hu hv huv,
    star_markovTheta_mul_markovTheta_of_append_right hrow hu huv hv rfl]

/-- **Remark 3.2 (invalid concatenation case, ``, lines 184–191)**:
for $u, v \in L_T$ with $u v \notin L_T$, $\theta_u^{-1} \theta_u \theta_v = 0$. -/
theorem star_markovTheta_mul_self_mul_markovTheta_of_notMem {u v : List A}
    (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T) (huv : u ++ v ∉ markovLanguage T) :
    star (markovTheta u hu) * markovTheta u hu * markovTheta v hv = 0 := by
  rw [mul_assoc, markovTheta_mul_markovTheta_of_notMem hu hv huv, mul_zero]

/-- **Remark 3.2 (``, lines 184–191)**:
for $u, v \in L_T$, $\theta_u^{-1} \theta_u \theta_v = \theta_v$ if $u v \in L_T$, and $0$
otherwise. -/
theorem star_markovTheta_mul_self_mul_markovTheta (hrow : HasNoZeroRows T)
    {u v : List A} (hu : u ∈ markovLanguage T) (hv : v ∈ markovLanguage T) :
    (u ++ v ∈ markovLanguage T →
      star (markovTheta u hu) * markovTheta u hu * markovTheta v hv = markovTheta v hv) ∧
    (u ++ v ∉ markovLanguage T →
      star (markovTheta u hu) * markovTheta u hu * markovTheta v hv = 0) :=
  ⟨star_markovTheta_mul_self_mul_markovTheta_of_mem hrow hu hv,
   star_markovTheta_mul_self_mul_markovTheta_of_notMem hu hv⟩

/-- For any word $w \in L_T$, $\theta_w^{-1} \theta_w = \theta_a^{-1} \theta_a$ where $a$ is the
last letter of $w$ (Section 3, line 204). -/
theorem star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast (hrow : HasNoZeroRows T)
    {w : List A} (hw : w ∈ markovLanguage T) :
    star (markovTheta w hw) * markovTheta w hw =
      markovDomainIdempotent hrow (w.getLast (ne_nil_of_mem_markovLanguage hw)) := by
  apply Subtype.ext
  rw [markovDomainIdempotent_def, markovLetterTheta_def, star_markovTheta_mul_self,
    star_markovTheta_mul_self, leftPartialId_inj]
  ext x; simp only [Set.mem_ofPred_eq, List.singleton_append]
  exact append_mem_markovLanguage_iff_getLast_cons hrow hw (languageEquivNonzero_symm_ne_nil x)

theorem markovLetterTheta_ne_zero (hrow : HasNoZeroRows T) (a : A) :
    markovLetterTheta hrow a ≠ 0 := by
  rw [markovLetterTheta_def]; exact markovTheta_ne_zero hrow (singleton_mem_markovLanguage hrow a)

theorem markovRangeIdempotent_ne_zero (hrow : HasNoZeroRows T) (a : A) :
    markovRangeIdempotent hrow a ≠ 0 := by
  rw [markovRangeIdempotent_def, Ne, mul_star_self_eq_zero_iff]
  exact markovLetterTheta_ne_zero hrow a

theorem markovDomainIdempotent_ne_zero (hrow : HasNoZeroRows T) (a : A) :
    markovDomainIdempotent hrow a ≠ 0 := by
  rw [markovDomainIdempotent_def, Ne, star_mul_self_eq_zero_iff]
  exact markovLetterTheta_ne_zero hrow a

theorem markovDomainIdempotent_mul_markovTheta_of_mem (hrow : HasNoZeroRows T) (a : A)
    {v : List A} (hv : v ∈ markovLanguage T) (hav : (a :: v) ∈ markovLanguage T) :
    markovDomainIdempotent hrow a * markovTheta v hv = markovTheta v hv := by
  rw [markovDomainIdempotent_def, markovLetterTheta_def]
  exact star_markovTheta_mul_self_mul_markovTheta_of_mem hrow
    (singleton_mem_markovLanguage hrow a) hv hav

theorem markovDomainIdempotent_mul_markovTheta_of_notMem (hrow : HasNoZeroRows T) (a : A)
    {v : List A} (hv : v ∈ markovLanguage T) (hav : (a :: v) ∉ markovLanguage T) :
    markovDomainIdempotent hrow a * markovTheta v hv = 0 := by
  rw [markovDomainIdempotent_def, markovLetterTheta_def]
  exact star_markovTheta_mul_self_mul_markovTheta_of_notMem
    (singleton_mem_markovLanguage hrow a) hv hav

theorem markovTheta_mul_markovDomainIdempotent_getLast (hrow : HasNoZeroRows T)
    {u : List A} (hu : u ∈ markovLanguage T) :
    markovTheta u hu * markovDomainIdempotent hrow (u.getLast (ne_nil_of_mem_markovLanguage hu)) =
      markovTheta u hu := by
  rw [← star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast hrow hu, ← mul_assoc,
    InverseSemigroup.mul_star_mul_self]

theorem markovDomainIdempotent_getLast_mul_star_markovTheta (hrow : HasNoZeroRows T)
    {w : List A} (hw : w ∈ markovLanguage T) :
    markovDomainIdempotent hrow (w.getLast (ne_nil_of_mem_markovLanguage hw)) *
        star (markovTheta w hw) = star (markovTheta w hw) := by
  rw [← star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast hrow hw,
    InverseSemigroup.star_mul_self_mul_star]

/-! ### 4. Theorem 3.3: Normal Form in $H(S_T)$ -/

/-- Product $\theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n} \in H(S_T)$ of
letter domain idempotents for a list $xs = [x_1, \dots, x_n]$ of letters in $A$ (mapping `[]` to
`0`). -/
noncomputable def markovDomainProd (hrow : HasNoZeroRows T) : List A → MarkovInverseHull T
  | [] => 0
  | [a] => markovDomainIdempotent hrow a
  | a :: b :: t => markovDomainIdempotent hrow a * markovDomainProd hrow (b :: t)

@[simp] theorem markovDomainProd_nil (hrow : HasNoZeroRows T) :
    markovDomainProd hrow [] = 0 := by rfl

@[simp] theorem markovDomainProd_singleton (hrow : HasNoZeroRows T) (a : A) :
    markovDomainProd hrow [a] = markovDomainIdempotent hrow a := by rfl

theorem markovDomainProd_cons_of_ne_nil (hrow : HasNoZeroRows T) (a : A) {xs : List A}
    (hxs : xs ≠ []) :
    markovDomainProd hrow (a :: xs) =
      markovDomainIdempotent hrow a * markovDomainProd hrow xs := by
  rcases xs with _ | ⟨b, t⟩; · exact (hxs rfl).elim
  rfl

theorem markovDomainProd_append (hrow : HasNoZeroRows T) {xs ys : List A}
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    markovDomainProd hrow (xs ++ ys) =
      markovDomainProd hrow xs * markovDomainProd hrow ys := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rw [List.singleton_append, markovDomainProd_singleton,
        markovDomainProd_cons_of_ne_nil hrow a hys]
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hty : b :: (t' ++ ys) ≠ [] := List.cons_ne_nil b (t' ++ ys)
      simp only [List.cons_append]; rw [markovDomainProd_cons_of_ne_nil hrow a hty,
        markovDomainProd_cons_of_ne_nil hrow a ht, ← List.cons_append, ih ht, mul_assoc]

theorem markovDomainProd_mem_idempotents (hrow : HasNoZeroRows T) (xs : List A) :
    markovDomainProd hrow xs ∈ idempotents (MarkovInverseHull T) := by
  induction xs with
  | nil => exact zero_mem_idempotents
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · exact markovDomainIdempotent_mem_idempotents hrow a
    · rw [markovDomainProd_cons_of_ne_nil hrow a (List.cons_ne_nil b t')]
      exact mul_mem_idempotents (markovDomainIdempotent_mem_idempotents hrow a) ih

@[simp] theorem star_markovDomainProd (hrow : HasNoZeroRows T) (xs : List A) :
    star (markovDomainProd hrow xs) = markovDomainProd hrow xs :=
  star_eq_self_of_mem_idempotents (markovDomainProd_mem_idempotents hrow xs)

/-- For any nonempty list of letters $xs$, `markovDomainProd hrow xs` is the left partial identity
on $\{x \in S_T \setminus \{0\} : \forall a \in xs,\, a x \in L_T\}$ (Section 3, line 237). -/
theorem coe_markovDomainProd_of_ne_nil (hrow : HasNoZeroRows T) {xs : List A} (hxs : xs ≠ []) :
    (markovDomainProd hrow xs : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) =
      leftPartialId {x : NonzeroElem (MarkovSemigroup T) |
        ∀ a ∈ xs, (a :: (MarkovSemigroup.languageEquivNonzero.symm x : List A)) ∈
          markovLanguage T} := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rw [markovDomainProd_singleton, markovDomainIdempotent_def, markovLetterTheta_def,
        star_markovTheta_mul_self]; congr 1; ext x; simp
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [markovDomainProd_cons_of_ne_nil hrow a ht, InverseSubsemigroup.coe_mul, ih ht,
        markovDomainIdempotent_def, markovLetterTheta_def, star_markovTheta_mul_self,
        leftPartialId_mul_leftPartialId]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.singleton_append, List.mem_cons,
        forall_eq_or_imp]

theorem dom_unop_markovDomainProd_of_ne_nil (hrow : HasNoZeroRows T) {xs : List A}
    (hxs : xs ≠ []) :
    (markovDomainProd hrow xs : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (MarkovSemigroup T) |
        ∀ a ∈ xs, (a :: (MarkovSemigroup.languageEquivNonzero.symm x : List A)) ∈
          markovLanguage T} := by
  rw [coe_markovDomainProd_of_ne_nil hrow hxs, dom_unop_leftPartialId]

theorem markovDomainProd_mul_markovTheta_of_forall_mem (hrow : HasNoZeroRows T) {xs : List A}
    (hxs : xs ≠ []) {v : List A} (hv : v ∈ markovLanguage T)
    (h : ∀ a ∈ xs, (a :: v) ∈ markovLanguage T) :
    markovDomainProd hrow xs * markovTheta v hv = markovTheta v hv := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rw [markovDomainProd_singleton]
      exact markovDomainIdempotent_mul_markovTheta_of_mem hrow a hv (h a List.mem_cons_self)
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [markovDomainProd_cons_of_ne_nil hrow a ht, mul_assoc,
        ih ht (fun c hc ↦ h c (List.mem_cons_of_mem a hc)),
        markovDomainIdempotent_mul_markovTheta_of_mem hrow a hv (h a List.mem_cons_self)]

theorem markovDomainProd_mul_markovTheta_of_exists_notMem (hrow : HasNoZeroRows T) {xs : List A}
    (hxs : xs ≠ []) {v : List A} (hv : v ∈ markovLanguage T)
    (h : ∃ a ∈ xs, (a :: v) ∉ markovLanguage T) :
    markovDomainProd hrow xs * markovTheta v hv = 0 := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t'⟩
    · rcases h with ⟨c, hc, hcv⟩; rw [List.mem_singleton] at hc; subst hc
      rw [markovDomainProd_singleton]
      exact markovDomainIdempotent_mul_markovTheta_of_notMem hrow c hv hcv
    · have ht : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [markovDomainProd_cons_of_ne_nil hrow a ht, mul_assoc]
      by_cases htail : ∃ c ∈ b :: t', (c :: v) ∉ markovLanguage T
      · rw [ih ht htail, mul_zero]
      · push Not at htail; rcases h with ⟨c, hc, hcv⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [markovDomainProd_mul_markovTheta_of_forall_mem hrow ht hv htail,
            markovDomainIdempotent_mul_markovTheta_of_notMem hrow c hv hcv]
        · exact (hcv (htail c hc)).elim

/-- The normal form $\theta_s \theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n}
\theta_w^{-1} \in H(S_T)$ of Theorem 3.3 (line 199), parameterized by $s, w \in L_T^1$ and
$xs = [x_1, \dots, x_n] \in A^*$ (where $s = []$ or $w = []$ omits the outer $\theta_s$ or
$\theta_w^{-1}$ factor). -/
noncomputable def markovNormalForm (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) (xs : List A) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) : MarkovInverseHull T :=
  if hs0 : s = [] then
    if hw0 : w = [] then markovDomainProd hrow xs
    else markovDomainProd hrow xs *
      star (markovTheta w (mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0))
  else if hw0 : w = [] then
    markovTheta s (mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0) * markovDomainProd hrow xs
  else
    markovTheta s (mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0) *
      markovDomainProd hrow xs *
      star (markovTheta w (mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0))

@[simp] theorem markovNormalForm_nil_nil (hrow : HasNoZeroRows T)
    (hs : ([] : List A) ∈ markovLanguageWithOne T) (xs : List A)
    (hw : ([] : List A) ∈ markovLanguageWithOne T) :
    markovNormalForm hrow [] hs xs [] hw = markovDomainProd hrow xs := by simp [markovNormalForm]

theorem markovNormalForm_of_mem_nil (hrow : HasNoZeroRows T) {s : List A}
    (hs : s ∈ markovLanguage T) (hs1 : s ∈ markovLanguageWithOne T) (xs : List A)
    (hw : ([] : List A) ∈ markovLanguageWithOne T) :
    markovNormalForm hrow s hs1 xs [] hw = markovTheta s hs * markovDomainProd hrow xs := by
  have hs0 : s ≠ [] := ne_nil_of_mem_markovLanguage hs; simp [markovNormalForm, hs0]

theorem markovNormalForm_nil_of_mem (hrow : HasNoZeroRows T)
    (hs : ([] : List A) ∈ markovLanguageWithOne T) (xs : List A) {w : List A}
    (hw : w ∈ markovLanguage T) (hw1 : w ∈ markovLanguageWithOne T) :
    markovNormalForm hrow [] hs xs w hw1 =
      markovDomainProd hrow xs * star (markovTheta w hw) := by
  have hw0 : w ≠ [] := ne_nil_of_mem_markovLanguage hw; simp [markovNormalForm, hw0]

theorem markovNormalForm_of_mem_of_mem (hrow : HasNoZeroRows T) {s : List A}
    (hs : s ∈ markovLanguage T) (hs1 : s ∈ markovLanguageWithOne T) (xs : List A)
    {w : List A} (hw : w ∈ markovLanguage T) (hw1 : w ∈ markovLanguageWithOne T) :
    markovNormalForm hrow s hs1 xs w hw1 =
      markovTheta s hs * markovDomainProd hrow xs * star (markovTheta w hw) := by
  have hs0 : s ≠ [] := ne_nil_of_mem_markovLanguage hs
  have hw0 : w ≠ [] := ne_nil_of_mem_markovLanguage hw; simp [markovNormalForm, hs0, hw0]

/-- Taking `star` of a `markovNormalForm` swaps $s$ and $w$. -/
@[simp] theorem star_markovNormalForm (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) (xs : List A) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) :
    star (markovNormalForm hrow s hs xs w hw) = markovNormalForm hrow w hw xs s hs := by
  by_cases hs0 : s = [] <;> by_cases hw0 : w = [] <;>
    simp [markovNormalForm, hs0, hw0, star_mul, mul_assoc]

/-- Every symmetric normal form ($s = w$) is idempotent in $H(S_T)$. -/
theorem markovNormalForm_self_mem_idempotents (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) (xs : List A) :
    markovNormalForm hrow s hs xs s hs ∈ idempotents (MarkovInverseHull T) := by
  by_cases hs0 : s = []
  · subst hs0; rw [markovNormalForm_nil_nil]; exact markovDomainProd_mem_idempotents hrow xs
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    rw [markovNormalForm_of_mem_of_mem hrow hs' hs xs hs' hs]
    exact conj_star_right_mem_idempotents (markovTheta s hs')
      (markovDomainProd_mem_idempotents hrow xs)

/-- Every generator $\theta_u$ ($u \in L_T$) is in normal form with $s = u$,
$xs = [\mathrm{last}(u)]$, and $w = []$. -/
theorem markovTheta_eq_markovNormalForm (hrow : HasNoZeroRows T) {u : List A}
    (hu : u ∈ markovLanguage T) :
    markovTheta u hu =
      markovNormalForm hrow u (subset_markovLanguageWithOne T hu)
        [u.getLast (ne_nil_of_mem_markovLanguage hu)] [] (nil_mem_markovLanguageWithOne T) := by
  rw [markovNormalForm_of_mem_nil hrow hu (subset_markovLanguageWithOne T hu)
    [u.getLast (ne_nil_of_mem_markovLanguage hu)] (nil_mem_markovLanguageWithOne T),
    markovDomainProd_singleton, markovTheta_mul_markovDomainIdempotent_getLast hrow hu]

/-- Unified partial-bijection evaluation formula for `markovNormalForm hrow s hs xs w hw`
when $xs \neq []$: $y = \gamma(x)$ iff there exists $u \in L_T$ such that $x = w u$, $y = s u$,
and $a u \in L_T$ for all $a \in xs$. -/
theorem mem_toPEquiv_unop_markovNormalForm_iff (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) {xs : List A} (hxs : xs ≠ []) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) {x y : NonzeroElem (MarkovSemigroup T)} :
    y ∈ (markovNormalForm hrow s hs xs w hw :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.toPEquiv x ↔
      ∃ u ∈ markovLanguage T,
        (MarkovSemigroup.languageEquivNonzero.symm x : List A) = w ++ u ∧
        (MarkovSemigroup.languageEquivNonzero.symm y : List A) = s ++ u ∧
        ∀ a ∈ xs, (a :: u) ∈ markovLanguage T := by
  by_cases hs0 : s = []
  · subst hs0
    by_cases hw0 : w = []
    · subst hw0
      rw [markovNormalForm_nil_nil, coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
        PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hx, hxy⟩ ↦ ?_, fun ⟨u, _, hxu, hyu, hu⟩ ↦ ?_⟩
      · subst hxy; exact ⟨_, languageEquivNonzero_symm_mem x, rfl, rfl, hx⟩
      · rw [List.nil_append] at hxu hyu
        exact ⟨hxu ▸ hu,
          MarkovSemigroup.languageEquivNonzero.symm.injective (Subtype.ext (hxu.trans hyu.symm))⟩
    · have hw' : w ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0
      rw [markovNormalForm_nil_of_mem hrow hs xs hw' hw, InverseSubsemigroup.coe_mul,
        PartialPerm.mem_unop_mul_iff]
      refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun ⟨u, hu, hxu, hyu, hxs_u⟩ ↦ ?_⟩
      · rw [mem_toPEquiv_unop_star_markovTheta_iff] at hzx
        rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
          PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq] at hyz
        rcases hyz with ⟨hz, rfl⟩; exact ⟨_, languageEquivNonzero_symm_mem z, hzx, rfl, hz⟩
      · rw [List.nil_append] at hyu; refine ⟨y, ?_, ?_⟩
        · rw [mem_toPEquiv_unop_star_markovTheta_iff, hyu, hxu]
        · rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
            PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq, hyu]; exact ⟨hxs_u, rfl⟩
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    by_cases hw0 : w = []
    · subst hw0
      rw [markovNormalForm_of_mem_nil hrow hs' hs xs hw, InverseSubsemigroup.coe_mul,
        PartialPerm.mem_unop_mul_iff]
      refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun ⟨u, _, hxu, hyu, hxs_u⟩ ↦ ?_⟩
      · rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
          PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq] at hzx
        rcases hzx with ⟨hx, rfl⟩; rw [mem_toPEquiv_unop_markovTheta_iff] at hyz
        exact ⟨_, languageEquivNonzero_symm_mem x, rfl, hyz, hx⟩
      · rw [List.nil_append] at hxu; refine ⟨x, ?_, ?_⟩
        · rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
            PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq, hxu]; exact ⟨hxs_u, rfl⟩
        · rw [mem_toPEquiv_unop_markovTheta_iff, hxu, hyu]
    · have hw' : w ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0
      rw [markovNormalForm_of_mem_of_mem hrow hs' hs xs hw' hw, mul_assoc,
        InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff]
      refine ⟨fun ⟨z, hzx, hyz⟩ ↦ ?_, fun ⟨u, hu, hxu, hyu, hxs_u⟩ ↦ ?_⟩
      · rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff] at hzx
        rcases hzx with ⟨z', hz'x, hzz'⟩
        rw [mem_toPEquiv_unop_star_markovTheta_iff] at hz'x
        rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
          PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq] at hzz'
        rcases hzz' with ⟨hz', rfl⟩; rw [mem_toPEquiv_unop_markovTheta_iff] at hyz
        exact ⟨_, languageEquivNonzero_symm_mem z', hz'x, hyz, hz'⟩
      · let z : NonzeroElem (MarkovSemigroup T) := MarkovSemigroup.languageEquivNonzero ⟨u, hu⟩
        refine ⟨z, ?_, ?_⟩
        · rw [InverseSubsemigroup.coe_mul, PartialPerm.mem_unop_mul_iff]; refine ⟨z, ?_, ?_⟩
          · rw [mem_toPEquiv_unop_star_markovTheta_iff, Equiv.symm_apply_apply]; exact hxu
          · rw [coe_markovDomainProd_of_ne_nil hrow hxs, unop_leftPartialId,
              PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
            exact ⟨hxs_u, rfl⟩
        · rw [mem_toPEquiv_unop_markovTheta_iff, Equiv.symm_apply_apply]; exact hyu

/-- Domain of `markovNormalForm hrow s hs xs w hw` ($xs \neq []$):
$\{x \in S_T \setminus \{0\} : \exists u \in L_T,\, x = w u \wedge s u \in L_T \wedge
\forall a \in xs,\, a u \in L_T\}$ (Section 3, line 274). -/
theorem dom_unop_markovNormalForm (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) {xs : List A} (hxs : xs ≠ []) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) :
    (markovNormalForm hrow s hs xs w hw :
        (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ).unop.dom =
      {x : NonzeroElem (MarkovSemigroup T) |
        ∃ u ∈ markovLanguage T,
          (MarkovSemigroup.languageEquivNonzero.symm x : List A) = w ++ u ∧
          s ++ u ∈ markovLanguage T ∧ ∀ a ∈ xs, (a :: u) ∈ markovLanguage T} := by
  ext x; rw [PartialPerm.mem_dom_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨u, hu, hxu, hsu, hxs_u⟩ ↦ ?_⟩
  · rw [mem_toPEquiv_unop_markovNormalForm_iff hrow s hs hxs w hw] at hy
    rcases hy with ⟨u, hu, hxu, hyu, hxs_u⟩
    exact ⟨u, hu, hxu, hyu ▸ languageEquivNonzero_symm_mem y, hxs_u⟩
  · refine ⟨MarkovSemigroup.languageEquivNonzero ⟨s ++ u, hsu⟩, ?_⟩
    rw [mem_toPEquiv_unop_markovNormalForm_iff hrow s hs hxs w hw, Equiv.symm_apply_apply]
    exact ⟨u, hu, hxu, rfl, hxs_u⟩

/-- Singleton list containing the last letter of `s`, or `[]` when `s = []`. -/
def wordLastList (s : List A) : List A :=
  match s.getLast? with | none => [] | some a => [a]

@[simp] theorem wordLastList_nil : wordLastList ([] : List A) = [] := by rfl

theorem append_mem_markovLanguage_iff_wordLastList (hrow : HasNoZeroRows T)
    {s : List A} (hs : s ∈ markovLanguageWithOne T) {u : List A} (hu : u ∈ markovLanguage T) :
    s ++ u ∈ markovLanguage T ↔ ∀ a ∈ wordLastList s, (a :: u) ∈ markovLanguage T := by
  by_cases hs0 : s = []
  · subst hs0; simp [wordLastList, hu]
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    rw [wordLastList, List.getLast?_eq_some_getLast hs0]; simp only [List.mem_singleton, forall_eq]
    exact append_mem_markovLanguage_iff_getLast_cons hrow hs' (ne_nil_of_mem_markovLanguage hu)

theorem star_markovNormalForm_mul_self (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) {xs : List A} (hxs : xs ≠ []) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) :
    star (markovNormalForm hrow s hs xs w hw) * markovNormalForm hrow s hs xs w hw =
      markovNormalForm hrow w hw (wordLastList s ++ xs) w hw := by
  have hxs' : wordLastList s ++ xs ≠ [] := List.append_ne_nil_of_right_ne_nil _ hxs
  have hidem1 : star (markovNormalForm hrow s hs xs w hw) * markovNormalForm hrow s hs xs w hw ∈
      idempotents (MarkovInverseHull T) := star_mul_self_mem_idempotents _
  have hidem2 : markovNormalForm hrow w hw (wordLastList s ++ xs) w hw ∈
      idempotents (MarkovInverseHull T) :=
    markovNormalForm_self_mem_idempotents hrow w hw (wordLastList s ++ xs)
  rw [InverseSubsemigroup.mem_idempotents_subtype_iff,
    mem_idempotents_op_iff_eq_leftPartialId] at hidem1 hidem2
  apply Subtype.ext; rw [hidem1, hidem2, leftPartialId_inj, InverseSubsemigroup.coe_mul,
    InverseSubsemigroup.coe_star, star_mul_self_eq_leftPartialId_dom,
    dom_unop_leftPartialId, dom_unop_markovNormalForm hrow s hs hxs w hw,
    dom_unop_markovNormalForm hrow w hw hxs' w hw]
  ext x; simp only [Set.mem_ofPred_eq, List.mem_append]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ and_congr_right fun hxu ↦ ?_
  have hwu : w ++ u ∈ markovLanguage T := hxu ▸ languageEquivNonzero_symm_mem x
  rw [append_mem_markovLanguage_iff_wordLastList hrow hs hu]; simp only [or_imp, forall_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hwu, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem markovNormalForm_mul_star_self (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) {xs : List A} (hxs : xs ≠ []) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) :
    markovNormalForm hrow s hs xs w hw * star (markovNormalForm hrow s hs xs w hw) =
      markovNormalForm hrow s hs (wordLastList w ++ xs) s hs := by
  have h := star_markovNormalForm_mul_self hrow w hw hxs s hs
  rwa [← star_markovNormalForm hrow s hs xs w hw, star_star] at h

private noncomputable def markovRightFactor (hrow : HasNoZeroRows T) (xs : List A)
    (w : List A) (hw : w ∈ markovLanguageWithOne T) : MarkovInverseHull T :=
  if hw0 : w = [] then markovDomainProd hrow xs
  else markovDomainProd hrow xs *
    star (markovTheta w (mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0))

private lemma markovNormalForm_eq_markovRightFactor (hrow : HasNoZeroRows T) (s : List A)
    (hs : s ∈ markovLanguageWithOne T) (xs : List A) (w : List A)
    (hw : w ∈ markovLanguageWithOne T) :
    markovNormalForm hrow s hs xs w hw =
      if hs0 : s = [] then markovRightFactor hrow xs w hw
      else markovTheta s (mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0) *
        markovRightFactor hrow xs w hw := by
  by_cases hs0 : s = [] <;> by_cases hw0 : w = [] <;>
    simp [markovNormalForm, markovRightFactor, hs0, hw0, mul_assoc]

private def IsZeroOrMarkovNormalForm (hrow : HasNoZeroRows T) (γ : MarkovInverseHull T) : Prop :=
  γ = 0 ∨ ∃ (s : List A) (hs : s ∈ markovLanguageWithOne T) (xs : List A),
    xs ≠ [] ∧ ∃ (w : List A) (hw : w ∈ markovLanguageWithOne T),
      γ = markovNormalForm hrow s hs xs w hw

private lemma isZeroOrMarkovNormalForm_zero (hrow : HasNoZeroRows T) :
    IsZeroOrMarkovNormalForm hrow 0 := Or.inl rfl

private lemma isZeroOrMarkovNormalForm_of_markovNormalForm (hrow : HasNoZeroRows T)
    (s : List A) (hs : s ∈ markovLanguageWithOne T) {xs : List A} (hxs : xs ≠ [])
    (w : List A) (hw : w ∈ markovLanguageWithOne T) :
    IsZeroOrMarkovNormalForm hrow (markovNormalForm hrow s hs xs w hw) :=
  Or.inr ⟨s, hs, xs, hxs, w, hw, rfl⟩

private lemma isZeroOrMarkovNormalForm_star (hrow : HasNoZeroRows T) {γ : MarkovInverseHull T}
    (hγ : IsZeroOrMarkovNormalForm hrow γ) :
    IsZeroOrMarkovNormalForm hrow (star γ) := by
  rcases hγ with rfl | ⟨s, hs, xs, hxs, w, hw, rfl⟩
  · rw [star_zero_eq]; exact isZeroOrMarkovNormalForm_zero hrow
  · rw [star_markovNormalForm]
    exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow w hw hxs s hs

private lemma isZeroOrMarkovNormalForm_mul_markovTheta_left (hrow : HasNoZeroRows T)
    {u : List A} (hu : u ∈ markovLanguage T) {γ : MarkovInverseHull T}
    (hγ : IsZeroOrMarkovNormalForm hrow γ) :
    IsZeroOrMarkovNormalForm hrow (markovTheta u hu * γ) := by
  have hu_ne : u ≠ [] := ne_nil_of_mem_markovLanguage hu
  rcases hγ with rfl | ⟨s, hs, xs, hxs, w, hw, rfl⟩
  · rw [mul_zero]; exact isZeroOrMarkovNormalForm_zero hrow
  · rw [markovNormalForm_eq_markovRightFactor]
    by_cases hs0 : s = []
    · rw [dite_eq_left_of_eq_true (eq_true hs0)]
      have hEq : markovTheta u hu * markovRightFactor hrow xs w hw =
          markovNormalForm hrow u (subset_markovLanguageWithOne T hu) xs w hw := by
        rw [markovNormalForm_eq_markovRightFactor, dite_eq_right_of_eq_false (eq_false hu_ne)]
      rw [hEq]; exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow u
        (subset_markovLanguageWithOne T hu) hxs w hw
    · rw [dite_eq_right_of_eq_false (eq_false hs0), ← mul_assoc]
      have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
      by_cases hus : u ++ s ∈ markovLanguage T
      · have hus_ne : u ++ s ≠ [] := ne_nil_of_mem_markovLanguage hus
        rw [markovTheta_mul_markovTheta_of_mem hu hs' hus]
        have hEq : markovTheta (u ++ s) hus * markovRightFactor hrow xs w hw =
            markovNormalForm hrow (u ++ s) (subset_markovLanguageWithOne T hus) xs w hw := by
          rw [markovNormalForm_eq_markovRightFactor, dite_eq_right_of_eq_false (eq_false hus_ne)]
        rw [hEq]; exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow (u ++ s)
          (subset_markovLanguageWithOne T hus) hxs w hw
      · rw [markovTheta_mul_markovTheta_of_notMem hu hs' hus, zero_mul]
        exact isZeroOrMarkovNormalForm_zero hrow

private lemma isZeroOrMarkovNormalForm_mul_markovDomainProd_left (hrow : HasNoZeroRows T)
    {ys : List A} (hys : ys ≠ []) {γ : MarkovInverseHull T}
    (hγ : IsZeroOrMarkovNormalForm hrow γ) :
    IsZeroOrMarkovNormalForm hrow (markovDomainProd hrow ys * γ) := by
  rcases hγ with rfl | ⟨s, hs, xs, hxs, w, hw, rfl⟩
  · rw [mul_zero]; exact isZeroOrMarkovNormalForm_zero hrow
  · rw [markovNormalForm_eq_markovRightFactor]
    by_cases hs0 : s = []
    · subst hs0; rw [dite_eq_left_of_eq_true (eq_true rfl)]
      have hEq : markovDomainProd hrow ys * markovRightFactor hrow xs w hw =
          markovNormalForm hrow [] hs (ys ++ xs) w hw := by
        by_cases hw0 : w = [] <;> simp [markovNormalForm, markovRightFactor, hw0,
          markovDomainProd_append hrow hys hxs, mul_assoc]
      rw [hEq]; exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow [] hs
        (List.append_ne_nil_of_left_ne_nil hys xs) w hw
    · rw [dite_eq_right_of_eq_false (eq_false hs0), ← mul_assoc]
      have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
      by_cases hall : ∀ a ∈ ys, (a :: s) ∈ markovLanguage T
      · rw [markovDomainProd_mul_markovTheta_of_forall_mem hrow hys hs' hall]
        have hEq : markovTheta s hs' * markovRightFactor hrow xs w hw =
            markovNormalForm hrow s hs xs w hw := by
          rw [markovNormalForm_eq_markovRightFactor, dite_eq_right_of_eq_false (eq_false hs0)]
        rw [hEq]; exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow s hs hxs w hw
      · push Not at hall
        rw [markovDomainProd_mul_markovTheta_of_exists_notMem hrow hys hs' hall, zero_mul]
        exact isZeroOrMarkovNormalForm_zero hrow

private lemma isZeroOrMarkovNormalForm_star_markovTheta_mul_rightFactor (hrow : HasNoZeroRows T)
    {u : List A} (hu : u ∈ markovLanguage T) {xs : List A} (hxs : xs ≠ [])
    (w : List A) (hw : w ∈ markovLanguageWithOne T) :
    IsZeroOrMarkovNormalForm hrow (star (markovTheta u hu) * markovRightFactor hrow xs w hw) := by
  have hstar_prod : star (markovTheta u hu) * markovDomainProd hrow xs = 0 ∨
      star (markovTheta u hu) * markovDomainProd hrow xs = star (markovTheta u hu) := by
    by_cases hall : ∀ a ∈ xs, (a :: u) ∈ markovLanguage T
    · refine Or.inr ?_; rw [← star_star (star (markovTheta u hu) * markovDomainProd hrow xs),
        star_mul, star_star, star_markovDomainProd,
        markovDomainProd_mul_markovTheta_of_forall_mem hrow hxs hu hall]
    · push Not at hall; refine Or.inl ?_; rw [← star_eq_zero_iff, star_mul, star_star,
        star_markovDomainProd, markovDomainProd_mul_markovTheta_of_exists_notMem hrow hxs hu hall]
  rcases hstar_prod with h0 | hEq
  · by_cases hw0 : w = [] <;>
      simp [markovRightFactor, hw0, ← mul_assoc, h0, isZeroOrMarkovNormalForm_zero]
  · by_cases hw0 : w = []
    · subst hw0; simp only [markovRightFactor, dite_true, hEq]
      have hstar_u := congrArg star (markovTheta_eq_markovNormalForm hrow hu)
      rw [star_markovNormalForm] at hstar_u; rw [hstar_u]
      exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow [] (nil_mem_markovLanguageWithOne T)
        (List.cons_ne_nil _ []) u (subset_markovLanguageWithOne T hu)
    · have hw' : w ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0
      simp only [markovRightFactor, dite_eq_right_of_eq_false (eq_false hw0), ← mul_assoc, hEq]
      rw [← star_mul]
      by_cases hwu : w ++ u ∈ markovLanguage T
      · rw [markovTheta_mul_markovTheta_of_mem hw' hu hwu]
        have hstar_wu := congrArg star (markovTheta_eq_markovNormalForm hrow hwu)
        rw [star_markovNormalForm] at hstar_wu; rw [hstar_wu]
        exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow []
          (nil_mem_markovLanguageWithOne T) (List.cons_ne_nil _ []) (w ++ u)
          (subset_markovLanguageWithOne T hwu)
      · rw [markovTheta_mul_markovTheta_of_notMem hw' hu hwu, star_zero_eq]
        exact isZeroOrMarkovNormalForm_zero hrow

private lemma isZeroOrMarkovNormalForm_mul_star_markovTheta_left (hrow : HasNoZeroRows T)
    {u : List A} (hu : u ∈ markovLanguage T) {γ : MarkovInverseHull T}
    (hγ : IsZeroOrMarkovNormalForm hrow γ) :
    IsZeroOrMarkovNormalForm hrow (star (markovTheta u hu) * γ) := by
  rcases hγ with rfl | ⟨s, hs, xs, hxs, w, hw, rfl⟩; · rw [mul_zero]; exact Or.inl rfl
  by_cases hs0 : s = []
  · subst hs0; rw [markovNormalForm_eq_markovRightFactor, dite_eq_left_of_eq_true (eq_true rfl)]
    exact isZeroOrMarkovNormalForm_star_markovTheta_mul_rightFactor hrow hu hxs w hw
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    rw [markovNormalForm_eq_markovRightFactor, dite_eq_right_of_eq_false (eq_false hs0),
      ← mul_assoc]
    have hbase : IsZeroOrMarkovNormalForm hrow (markovRightFactor hrow xs w hw) := by
      have hEq : markovRightFactor hrow xs w hw =
          markovNormalForm hrow [] (nil_mem_markovLanguageWithOne T) xs w hw := by
        rw [markovNormalForm_eq_markovRightFactor, dite_eq_left_of_eq_true (eq_true rfl)]
      rw [hEq]; exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow []
        (nil_mem_markovLanguageWithOne T) hxs w hw
    by_cases hright : ∃ v' ∈ markovLanguage T, s = u ++ v'
    · rcases hright with ⟨v', hv', hsu⟩
      rw [star_markovTheta_mul_markovTheta_of_append_right hrow hu hs' hv' hsu]
      exact isZeroOrMarkovNormalForm_mul_markovTheta_left hrow hv' hbase
    · by_cases hleft : ∃ u' ∈ markovLanguage T, u = s ++ u'
      · rcases hleft with ⟨u', hu', hus⟩
        rw [star_markovTheta_mul_markovTheta_of_append_left hrow hu hs' hu' hus]
        exact isZeroOrMarkovNormalForm_star_markovTheta_mul_rightFactor hrow hu' hxs w hw
      · by_cases heq : u = s
        · rw [star_markovTheta_mul_markovTheta_self hu hs' heq,
            star_markovTheta_mul_self_eq_markovDomainIdempotent_getLast hrow hu,
            ← markovDomainProd_singleton]
          exact isZeroOrMarkovNormalForm_mul_markovDomainProd_left hrow
            (List.cons_ne_nil _ []) hbase
        · push Not at hright hleft
          rw [star_markovTheta_mul_markovTheta_of_incomparable hu hs' hright hleft heq, zero_mul]
          exact isZeroOrMarkovNormalForm_zero hrow

private lemma isZeroOrMarkovNormalForm_mul (hrow : HasNoZeroRows T)
    {γ₁ γ₂ : MarkovInverseHull T} (hγ₁ : IsZeroOrMarkovNormalForm hrow γ₁)
    (hγ₂ : IsZeroOrMarkovNormalForm hrow γ₂) :
    IsZeroOrMarkovNormalForm hrow (γ₁ * γ₂) := by
  rcases hγ₁ with rfl | ⟨s, hs, xs, hxs, w, hw, rfl⟩; · rw [zero_mul]; exact Or.inl rfl
  by_cases hs0 : s = []
  · subst hs0; by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_nil_nil]
      exact isZeroOrMarkovNormalForm_mul_markovDomainProd_left hrow hxs hγ₂
    · have hw' : w ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0
      rw [markovNormalForm_nil_of_mem hrow hs xs hw' hw, mul_assoc]
      exact isZeroOrMarkovNormalForm_mul_markovDomainProd_left hrow hxs
        (isZeroOrMarkovNormalForm_mul_star_markovTheta_left hrow hw' hγ₂)
  · have hs' : s ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hs hs0
    by_cases hw0 : w = []
    · subst hw0; rw [markovNormalForm_of_mem_nil hrow hs' hs xs hw, mul_assoc]
      exact isZeroOrMarkovNormalForm_mul_markovTheta_left hrow hs'
        (isZeroOrMarkovNormalForm_mul_markovDomainProd_left hrow hxs hγ₂)
    · have hw' : w ∈ markovLanguage T := mem_markovLanguage_of_mem_withOne_of_ne_nil hw hw0
      rw [markovNormalForm_of_mem_of_mem hrow hs' hs xs hw' hw, mul_assoc, mul_assoc]
      exact isZeroOrMarkovNormalForm_mul_markovTheta_left hrow hs'
        (isZeroOrMarkovNormalForm_mul_markovDomainProd_left hrow hxs
          (isZeroOrMarkovNormalForm_mul_star_markovTheta_left hrow hw' hγ₂))

/-- The product of two normal forms in $H(S_T)$ is either $0$ or another normal form. -/
theorem markovNormalForm_mul_eq_zero_or_exists_markovNormalForm (hrow : HasNoZeroRows T)
    (s₁ : List A) (hs₁ : s₁ ∈ markovLanguageWithOne T) {xs₁ : List A} (hxs₁ : xs₁ ≠ [])
    (w₁ : List A) (hw₁ : w₁ ∈ markovLanguageWithOne T)
    (s₂ : List A) (hs₂ : s₂ ∈ markovLanguageWithOne T) {xs₂ : List A} (hxs₂ : xs₂ ≠ [])
    (w₂ : List A) (hw₂ : w₂ ∈ markovLanguageWithOne T) :
    markovNormalForm hrow s₁ hs₁ xs₁ w₁ hw₁ * markovNormalForm hrow s₂ hs₂ xs₂ w₂ hw₂ = 0 ∨
      ∃ (s : List A) (hs : s ∈ markovLanguageWithOne T) (xs : List A),
        xs ≠ [] ∧ ∃ (w : List A) (hw : w ∈ markovLanguageWithOne T),
          markovNormalForm hrow s₁ hs₁ xs₁ w₁ hw₁ * markovNormalForm hrow s₂ hs₂ xs₂ w₂ hw₂ =
            markovNormalForm hrow s hs xs w hw :=
  isZeroOrMarkovNormalForm_mul hrow
    (isZeroOrMarkovNormalForm_of_markovNormalForm hrow s₁ hs₁ hxs₁ w₁ hw₁)
    (isZeroOrMarkovNormalForm_of_markovNormalForm hrow s₂ hs₂ hxs₂ w₂ hw₂)

private lemma isZeroOrMarkovNormalForm_all (hrow : HasNoZeroRows T)
    (γ : MarkovInverseHull T) : IsZeroOrMarkovNormalForm hrow γ := by
  let U : InverseSubsemigroup (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ :=
    { carrier := {f | ∃ hf : f ∈ zeroInverseHullSubsemigroup
        (MarkovSemigroup.isZeroLeftCancel (T := T)), IsZeroOrMarkovNormalForm hrow ⟨f, hf⟩}
      mul_mem' := fun {_ _} ⟨hf, hnf⟩ ⟨hg, hng⟩ ↦ ⟨(zeroInverseHullSubsemigroup _).mul_mem hf hg,
        isZeroOrMarkovNormalForm_mul hrow hnf hng⟩
      star_mem' := fun {_} ⟨hf, hnf⟩ ↦ ⟨(zeroInverseHullSubsemigroup _).star_mem hf,
        isZeroOrMarkovNormalForm_star hrow hnf⟩ }
  have hle : zeroInverseHullSubsemigroup (MarkovSemigroup.isZeroLeftCancel (T := T)) ≤ U := by
    rw [zeroInverseHullSubsemigroup_def, InverseSubsemigroup.closure_le]
    rintro f ⟨x, rfl⟩; refine ⟨hullTheta_mem_zeroInverseHullSubsemigroup _ x, ?_⟩
    rcases x with _ | ⟨u, hu⟩
    · have h0 : (⟨hullTheta MarkovSemigroup.isZeroLeftCancel MarkovSemigroup.zero,
          hullTheta_mem_zeroInverseHullSubsemigroup _ _⟩ : MarkovInverseHull T) = 0 :=
        Subtype.ext (hullTheta_zero MarkovSemigroup.isZeroLeftCancel)
      rw [h0]; exact isZeroOrMarkovNormalForm_zero hrow
    · have hu_eq : (⟨hullTheta MarkovSemigroup.isZeroLeftCancel (MarkovSemigroup.word u hu),
          hullTheta_mem_zeroInverseHullSubsemigroup _ _⟩ : MarkovInverseHull T) =
          markovTheta u hu := Subtype.ext (coe_markovTheta u hu).symm
      rw [hu_eq, markovTheta_eq_markovNormalForm hrow hu]
      exact isZeroOrMarkovNormalForm_of_markovNormalForm hrow u
        (subset_markovLanguageWithOne T hu) (List.cons_ne_nil _ []) []
        (nil_mem_markovLanguageWithOne T)
  exact (hle γ.2).2

/-- **Theorem 3.3 (Normal form for nonzero elements of $H(S_T)$, lines 197–208)**:
every nonzero element $\gamma \in H(S_T)$ is of the form
$\theta_s \theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n} \theta_w^{-1}$
(`markovNormalForm hrow s hs xs w hw`) for some $s, w \in L_T^1$ and nonempty $xs \in A^+$. -/
theorem exists_markovNormalForm_of_ne_zero (hrow : HasNoZeroRows T)
    {γ : MarkovInverseHull T} (hγ : γ ≠ 0) :
    ∃ (s : List A) (hs : s ∈ markovLanguageWithOne T) (xs : List A),
      xs ≠ [] ∧ ∃ (w : List A) (hw : w ∈ markovLanguageWithOne T),
        γ = markovNormalForm hrow s hs xs w hw :=
  (isZeroOrMarkovNormalForm_all hrow γ).resolve_left hγ

/-- **Corollary to Theorem 3.3 (Normal form for nonzero idempotents of $H(S_T)$, lines 210–214)**:
every nonzero idempotent $\tau \in E(H(S_T))$ is of the form
$\theta_s \theta_{x_1}^{-1} \theta_{x_1} \cdots \theta_{x_n}^{-1} \theta_{x_n} \theta_s^{-1}$
(`markovNormalForm hrow s hs xs s hs`) for some $s \in L_T^1$ and nonempty $xs \in A^+$. -/
theorem exists_idempotent_markovNormalForm_of_ne_zero (hrow : HasNoZeroRows T)
    {τ : MarkovInverseHull T} (hτ_idem : τ ∈ idempotents (MarkovInverseHull T)) (hτ : τ ≠ 0) :
    ∃ (s : List A) (hs : s ∈ markovLanguageWithOne T) (xs : List A),
      xs ≠ [] ∧ τ = markovNormalForm hrow s hs xs s hs := by
  obtain ⟨s, hs, xs, hxs, w, hw, hEq⟩ := exists_markovNormalForm_of_ne_zero hrow hτ
  refine ⟨w, hw, wordLastList s ++ xs, List.append_ne_nil_of_right_ne_nil _ hxs, ?_⟩
  calc τ = star τ * τ := by
        rw [star_eq_self_of_mem_idempotents hτ_idem, mem_idempotents_iff.mp hτ_idem]
    _ = markovNormalForm hrow w hw (wordLastList s ++ xs) w hw := by
        rw [hEq, star_markovNormalForm_mul_self hrow s hs hxs w hw]

end Papers.arxiv_2102_13612
