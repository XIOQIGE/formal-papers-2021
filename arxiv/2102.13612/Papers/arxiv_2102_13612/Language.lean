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

public import Papers.arxiv_2102_13612.LanguageDefs

/-!
# Letter Products, Word Bijection, and General Product Rules (§4 & §4.1)

This module formalizes Proposition 4.1, Corollary 4.2, and Proposition 4.5 (lines 309–346,
371–380) of Beaupré, Dickson, Milan, and Sum, *On the Inverse Hull of a Markov Shift*
(`arXiv:2102.13612v1`):

1. **Proposition 4.1 (``)**:
   Letter products $a b \neq 0 \iff b b^* \le a^* a$ (`letter_mul_ne_zero_iff`), injectivity of
   $a \mapsto a a^*$ on $A$ (`mul_star_injOn_hullAlphabet`), and $a^* b \neq 0 \iff a = b$
   (`letter_star_mul_ne_zero_iff`).
2. **Proposition 4.5**:
   Unique factorization of elements of $L$ into words in $M \subseteq A^*$
   (`wordList_eq_of_listProdZero_eq`, `validAlphabetWords`, `wordEval`, `wordEval_bijective`).
3. **Corollary 4.2 (``)**:
   Four-way product law for $u^* v$ with $u, v \in L$ (`star_word_mul_word_of_mul_right`,
   `star_word_mul_word_of_mul_left`, `star_word_mul_word_self`,
   `star_word_mul_word_of_incomparable`, and `star_word_mul_word`).
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Proposition 4.1: Letter Products (§4, lines 309–325) -/

section LetterProducts

variable {H : Type*} [InverseSemigroupWithZero H] {O : Set H}

private lemma greenD_mul_star_self_star_mul_self (a : H) :
    GreenD (a * star a) (star a * a) := by
  rw [greenD_iff]
  refine ⟨star a, ?_, ?_⟩
  · rw [greenL_iff_star_mul_eq, star_eq_self_of_mem_idempotents (mul_star_self_mem_idempotents a),
      mem_idempotents_iff.mp (mul_star_self_mem_idempotents a), star_star]
  · rw [greenR_iff_mul_star_eq, star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a),
      mem_idempotents_iff.mp (star_mul_self_mem_idempotents a), star_star]

/-- **Proposition 4.1(1)** (``, line 312): For letters $a, b \in A$,
$a b \neq 0 \iff b b^* \le a^* a$. -/
theorem letter_mul_ne_zero_iff (hO : IsMarkovIdempotentSet O) {a b : H}
    (ha : a ∈ hullAlphabet O) (hb : b ∈ hullAlphabet O) :
    a * b ≠ 0 ↔ NaturalLE (b * star b) (star a * a) := by
  rw [mem_hullAlphabet_iff] at ha hb
  have ha_idem : star a * a ∈ idempotents H := (mem_idempotentUpset_iff.mp ha.1.1).1
  have hb_idem : b * star b ∈ idempotents H := hO.subset_idempotents hb.2
  have hb_ne : b * star b ≠ 0 := hO.ne_zero (b * star b) hb.2
  rw [mul_ne_zero_iff_star_mul_mul_star_ne_zero, naturalLE_idempotent_iff_eq_mul hb_idem]
  refine ⟨fun hne ↦ ?_, fun hEq ↦ hEq ▸ hb_ne⟩
  have ha_up : star a * a ∈ insert (0 : H) (idempotentUpset O) := Or.inr ha.1.1
  have hb_up : b * star b ∈ insert (0 : H) (idempotentUpset O) :=
    Or.inr (subset_idempotentUpset hO.subset_idempotents hb.2)
  rcases hO.upset_mul_mem _ ha_up _ hb_up with hzero | hup
  · exact (hne hzero).elim
  · obtain ⟨_, e, he, he_le⟩ := mem_idempotentUpset_iff.mp hup
    have hle_right : NaturalLE ((star a * a) * (b * star b)) (b * star b) :=
      naturalLE_mul_right_of_idempotents ha_idem hb_idem
    have he_eq : e = b * star b :=
      hO.orthogonal.eq_of_naturalLE hO.subset_idempotents hO.ne_zero he hb.2
        (he_le.trans hle_right)
    subst he_eq; exact NaturalLE.antisymm he_le hle_right

/-- In a combinatorial inverse semigroup satisfying (O1)–(O5), letters in $A$ are uniquely
determined by their range idempotent $a a^* \in \mathcal{O}$ (Section 4, proof of Prop. 4.1(2)). -/
theorem mul_star_injOn_hullAlphabet (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    {a b : H} (ha : a ∈ hullAlphabet O) (hb : b ∈ hullAlphabet O)
    (hran : a * star a = b * star b) : a = b := by
  rw [mem_hullAlphabet_iff] at ha hb
  have hDa : GreenD (a * star a) (star a * a) := greenD_mul_star_self_star_mul_self a
  have hDb : GreenD (a * star a) (star b * b) := hran ▸ greenD_mul_star_self_star_mul_self b
  have hdom : star a * a = star b * b :=
    hO.eq_of_greenD (a * star a) ha.2 (star a * a) ha.1 (star b * b) hb.1 hDa hDb
  have hH : GreenH a b := by
    rw [greenH_iff, greenL_iff_star_mul_eq, greenR_iff_mul_star_eq]; exact ⟨hdom, hran⟩
  exact isCombinatorial_iff.mp hcomb hH

/-- **Proposition 4.1(2)** (``, line 313): For letters $a, b \in A$,
$a^* b \neq 0 \iff a = b$. -/
theorem letter_star_mul_ne_zero_iff (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    {a b : H} (ha : a ∈ hullAlphabet O) (hb : b ∈ hullAlphabet O) :
    star a * b ≠ 0 ↔ a = b := by
  refine ⟨fun hne ↦ ?_, fun hEq ↦ ?_⟩
  · rw [mul_ne_zero_iff_star_mul_mul_star_ne_zero, star_star] at hne
    have hran : a * star a = b * star b := by
      by_contra hdiff
      exact hne (isMutuallyOrthogonal_iff.mp hO.orthogonal
        (mem_hullAlphabet_iff.mp ha).2 (mem_hullAlphabet_iff.mp hb).2 hdiff)
    exact mul_star_injOn_hullAlphabet hcomb hO ha hb hran
  · subst hEq; rw [Ne, star_mul_self_eq_zero_iff]; exact ne_zero_of_mem_hullAlphabet hO ha

end LetterProducts

/-! ### 2. Proposition 4.5 (Bijection $M \to L$) and Corollary 4.2 (§4, lines 329–346, 371–380) -/

section GeneralProductsAndWordBijection

variable {H : Type*} [InverseSemigroupWithZero H] {O : Set H}

/-- For any nonempty list `w : List H`, the range idempotent of `listProdZero w` lies below the
range idempotent of its first letter `w.head hw`. -/
theorem listProdZero_mul_star_self_le_head {w : List H} (hw : w ≠ []) :
    NaturalLE (listProdZero w * star (listProdZero w)) (w.head hw * star (w.head hw)) := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact (hw rfl).elim
  · simp only [List.head_cons, listProdZero_singleton]
    exact NaturalLE.refl (a * star a)
  · rw [List.head_cons, listProdZero_cons_cons, star_mul,
      show a * listProdZero (b :: t) * (star (listProdZero (b :: t)) * star a) =
        a * (listProdZero (b :: t) * star (listProdZero (b :: t))) * star a by
        simp only [mul_assoc]]
    exact naturalLE_conj_star_right a (mul_star_self_mem_idempotents _)

/-- If consecutive letters in a nonempty list `w` of letters from `hullAlphabet O` have nonzero
products, then `star (listProdZero w) * listProdZero w` equals the domain idempotent of the last
letter of `w`. -/
theorem star_listProdZero_mul_self_of_isChain (hO : IsMarkovIdempotentSet O) {w : List H}
    (hw : w ≠ []) (hA : ∀ a ∈ w, a ∈ hullAlphabet O)
    (hchain : w.IsChain (fun a b ↦ a * b ≠ 0)) :
    star (listProdZero w) * listProdZero w = star (w.getLast hw) * w.getLast hw := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp
    · obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hchain
      have ht : b :: t ≠ [] := List.cons_ne_nil b t
      have ha : a ∈ hullAlphabet O := hA a List.mem_cons_self
      have hb : b ∈ hullAlphabet O := hA b (List.mem_cons_of_mem a List.mem_cons_self)
      have hAt : ∀ x ∈ b :: t, x ∈ hullAlphabet O :=
        fun x hx ↦ hA x (List.mem_cons_of_mem a hx)
      have hle1 :
          NaturalLE (listProdZero (b :: t) * star (listProdZero (b :: t))) (b * star b) :=
        listProdZero_mul_star_self_le_head ht
      have hle2 : NaturalLE (b * star b) (star a * a) :=
        (letter_mul_ne_zero_iff hO ha hb).mp hab
      have hle :
          NaturalLE (listProdZero (b :: t) * star (listProdZero (b :: t))) (star a * a) :=
        hle1.trans hle2
      have habsorb : (star a * a) * listProdZero (b :: t) = listProdZero (b :: t) := by
        have hidem := mul_star_self_mem_idempotents (listProdZero (b :: t))
        have hEq := (naturalLE_idempotent_iff_eq_mul hidem).mp hle
        calc
          (star a * a) * listProdZero (b :: t) =
              ((star a * a) *
                (listProdZero (b :: t) * star (listProdZero (b :: t)))) *
                listProdZero (b :: t) := by
            rw [mul_assoc (star a * a), InverseSemigroup.mul_star_mul_self]
          _ = listProdZero (b :: t) := by
            rw [← hEq, InverseSemigroup.mul_star_mul_self]
      calc
        star (listProdZero (a :: b :: t)) * listProdZero (a :: b :: t) =
            star (listProdZero (b :: t)) * ((star a * a) * listProdZero (b :: t)) := by
          rw [listProdZero_cons_cons, star_mul]
          simp only [mul_assoc]
        _ = star (listProdZero (b :: t)) * listProdZero (b :: t) := by rw [habsorb]
        _ = star ((a :: b :: t).getLast hw) * (a :: b :: t).getLast hw := by
          rw [ih ht hAt htail, List.getLast_cons ht]

private lemma isChain_mul_ne_zero_of_listProdZero_ne_zero :
    ∀ {w : List H}, listProdZero w ≠ 0 → w.IsChain (fun a b ↦ a * b ≠ 0)
  | [], h => (h (listProdZero_nil)).elim
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, h => by
    rw [listProdZero_cons_cons] at h
    have hbt : listProdZero (b :: t) ≠ 0 := right_ne_zero_of_mul h
    have hab : a * b ≠ 0 := by
      rcases t with _ | ⟨c, t⟩
      · simpa using h
      · rw [listProdZero_cons_cons, ← mul_assoc] at h
        exact left_ne_zero_of_mul h
    exact List.IsChain.cons_cons hab (isChain_mul_ne_zero_of_listProdZero_ne_zero hbt)

/-- For any valid word `w` in `hullAlphabet O` with `listProdZero w ≠ 0`, the domain idempotent
`star (listProdZero w) * listProdZero w` equals `star a * a` where `a` is the last letter of `w`. -/
theorem star_listProdZero_mul_self (hO : IsMarkovIdempotentSet O) {w : List H}
    (hw : w ≠ []) (hA : ∀ a ∈ w, a ∈ hullAlphabet O) (hne : listProdZero w ≠ 0) :
    star (listProdZero w) * listProdZero w = star (w.getLast hw) * w.getLast hw :=
  star_listProdZero_mul_self_of_isChain hO hw hA
    (isChain_mul_ne_zero_of_listProdZero_ne_zero hne)

theorem mul_star_self_mem_idempotentDownset_of_mem_hullLanguage {u : H}
    (hu : u ∈ hullLanguage O) : u * star u ∈ idempotentDownset O := by
  rcases mem_hullLanguage_iff.mp hu with ⟨_, w, hw, hA, rfl⟩
  have hhead : w.head hw ∈ hullAlphabet O := hA (w.head hw) (List.head_mem hw)
  rw [mem_idempotentDownset_iff]
  exact ⟨mul_star_self_mem_idempotents _, w.head hw * star (w.head hw),
    (mem_hullAlphabet_iff.mp hhead).2, listProdZero_mul_star_self_le_head hw⟩

theorem mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage
    (hO : IsMarkovIdempotentSet O) {u : H} (hu : u ∈ hullLanguage O) :
    u * star u ∉ idempotentUpset O \ O := by
  have hdown := mul_star_self_mem_idempotentDownset_of_mem_hullLanguage hu
  have hdisj := hO.orthogonal.disjoint_upset_sdiff_downset hO.subset_idempotents hO.ne_zero
  exact Set.disjoint_right.mp hdisj hdown

theorem star_mul_self_mem_idempotentUpset_sdiff_of_mem_hullLanguage
    (hO : IsMarkovIdempotentSet O) {u : H} (hu : u ∈ hullLanguage O) :
    star u * u ∈ idempotentUpset O \ O := by
  rcases mem_hullLanguage_iff.mp hu with ⟨hne, w, hw, hA, rfl⟩
  rw [star_listProdZero_mul_self hO hw hA hne]
  exact (mem_hullAlphabet_iff.mp (hA (w.getLast hw) (List.getLast_mem hw))).1

private lemma star_mul_listProdZero_cons (hO : IsMarkovIdempotentSet O) {a : H}
    (ha : a ∈ hullAlphabet O) {u : List H} (hu : u ≠ []) (hAu : ∀ x ∈ u, x ∈ hullAlphabet O)
    (hne : listProdZero (a :: u) ≠ 0) :
    star a * listProdZero (a :: u) = listProdZero u := by
  rcases u with _ | ⟨b, t⟩
  · exact (hu rfl).elim
  · have hchain := isChain_mul_ne_zero_of_listProdZero_ne_zero hne
    obtain ⟨hab, _⟩ := List.isChain_cons_cons.mp hchain
    have hb : b ∈ hullAlphabet O := hAu b List.mem_cons_self
    have hle1 :
        NaturalLE (listProdZero (b :: t) * star (listProdZero (b :: t))) (b * star b) :=
      listProdZero_mul_star_self_le_head hu
    have hle2 : NaturalLE (b * star b) (star a * a) :=
      (letter_mul_ne_zero_iff hO ha hb).mp hab
    have hle := hle1.trans hle2
    have hidem := mul_star_self_mem_idempotents (listProdZero (b :: t))
    have hEq := (naturalLE_idempotent_iff_eq_mul hidem).mp hle
    calc
      star a * listProdZero (a :: b :: t) =
          ((star a * a) *
            (listProdZero (b :: t) * star (listProdZero (b :: t)))) *
            listProdZero (b :: t) := by
        rw [listProdZero_cons_cons, ← mul_assoc (star a) a,
          mul_assoc (star a * a), InverseSemigroup.mul_star_mul_self]
      _ = listProdZero (b :: t) := by
        rw [← hEq, InverseSemigroup.mul_star_mul_self]

private lemma star_listProdZero_mul_listProdZero_append (hO : IsMarkovIdempotentSet O)
    {u v : List H} (hu : u ≠ []) (hv : v ≠ []) (hAu : ∀ a ∈ u, a ∈ hullAlphabet O)
    (hAv : ∀ b ∈ v, b ∈ hullAlphabet O) (hne : listProdZero (u ++ v) ≠ 0) :
    star (listProdZero u) * listProdZero (u ++ v) = listProdZero v := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a t ih =>
    have ha : a ∈ hullAlphabet O := hAu a List.mem_cons_self
    have hAt : ∀ x ∈ t, x ∈ hullAlphabet O := fun x hx ↦ hAu x (List.mem_cons_of_mem a hx)
    rcases t with _ | ⟨b, t⟩
    · simpa using star_mul_listProdZero_cons hO ha hv hAv (by simpa using hne)
    · have ht : b :: t ≠ [] := List.cons_ne_nil b t
      have htv : b :: t ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil ht v
      have hAtv : ∀ x ∈ b :: t ++ v, x ∈ hullAlphabet O := by
        intro x hx
        rcases List.mem_append.mp hx with hxt | hxv
        · exact hAt x hxt
        · exact hAv x hxv
      have hne_tv : listProdZero (b :: t ++ v) ≠ 0 := by
        rw [List.cons_append, listProdZero_cons_of_ne_nil a htv] at hne
        exact right_ne_zero_of_mul hne
      calc
        star (listProdZero (a :: b :: t)) * listProdZero ((a :: b :: t) ++ v) =
            star (listProdZero (b :: t)) *
              (star a * listProdZero (a :: (b :: t ++ v))) := by
          rw [listProdZero_cons_cons, star_mul, List.cons_append, mul_assoc]
        _ = star (listProdZero (b :: t)) * listProdZero (b :: t ++ v) := by
          rw [star_mul_listProdZero_cons hO ha htv hAtv (by simpa using hne)]
        _ = listProdZero v := ih ht hAt hne_tv

private lemma first_letter_eq_of_star_listProdZero_mul_ne_zero (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {u v : List H} (hu : u ≠ []) (hv : v ≠ [])
    (hAu : ∀ a ∈ u, a ∈ hullAlphabet O) (hAv : ∀ b ∈ v, b ∈ hullAlphabet O)
    (hne : star (listProdZero u) * listProdZero v ≠ 0) :
    u.head hu = v.head hv := by
  rcases u with _ | ⟨a, u'⟩
  · exact (hu rfl).elim
  · rcases v with _ | ⟨b, v'⟩
    · exact (hv rfl).elim
    · have ha : a ∈ hullAlphabet O := hAu a List.mem_cons_self
      have hb : b ∈ hullAlphabet O := hAv b List.mem_cons_self
      have hab : star a * b ≠ 0 := by
        rcases u' with _ | ⟨a₂, u''⟩ <;> rcases v' with _ | ⟨b₂, v''⟩
        · simpa using hne
        · rw [listProdZero_singleton, listProdZero_cons_cons, ← mul_assoc] at hne
          exact left_ne_zero_of_mul hne
        · rw [listProdZero_cons_cons, star_mul, listProdZero_singleton, mul_assoc] at hne
          exact right_ne_zero_of_mul hne
        · rw [listProdZero_cons_cons, star_mul, listProdZero_cons_cons,
            mul_assoc (star (listProdZero (a₂ :: u''))),
            ← mul_assoc (star a) b] at hne
          exact left_ne_zero_of_mul (right_ne_zero_of_mul hne)
      exact (letter_star_mul_ne_zero_iff hcomb hO ha hb).mp hab

/-- **Proposition 4.5 (Word Uniqueness)** (Section 4.1, lines 376–380): If two nonempty lists
$u, v$ of letters in $A$ have the same nonzero product in $H$, then $u = v$. -/
theorem wordList_eq_of_listProdZero_eq (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) :
    ∀ {u v : List H} (_ : u ≠ []) (_ : v ≠ [])
      (_ : ∀ a ∈ u, a ∈ hullAlphabet O) (_ : ∀ b ∈ v, b ∈ hullAlphabet O),
      listProdZero u ≠ 0 → listProdZero u = listProdZero v → u = v
  | [], _, hu, _, _, _, _, _ => (hu rfl).elim
  | _, [], _, hv, _, _, _, _ => (hv rfl).elim
  | a :: u', b :: v', hu, hv, hAu, hAv, hne, hEq => by
    have hstar_ne : star (listProdZero (a :: u')) * listProdZero (b :: v') ≠ 0 := by
      rw [← hEq, Ne, star_mul_self_eq_zero_iff]
      exact hne
    have hab : a = b :=
      first_letter_eq_of_star_listProdZero_mul_ne_zero hcomb hO hu hv hAu hAv hstar_ne
    subst hab
    have ha : a ∈ hullAlphabet O := hAu a List.mem_cons_self
    have hAu' : ∀ x ∈ u', x ∈ hullAlphabet O := fun x hx ↦ hAu x (List.mem_cons_of_mem a hx)
    have hAv' : ∀ x ∈ v', x ∈ hullAlphabet O := fun x hx ↦ hAv x (List.mem_cons_of_mem a hx)
    rcases u' with _ | ⟨a₂, u''⟩ <;> rcases v' with _ | ⟨b₂, v''⟩
    · rfl
    · have hv' : b₂ :: v'' ≠ [] := List.cons_ne_nil b₂ v''
      have hprod_eq : listProdZero (b₂ :: v'') = star a * a := by
        calc
          listProdZero (b₂ :: v'') = star a * listProdZero (a :: b₂ :: v'') :=
            (star_mul_listProdZero_cons hO ha hv' hAv' (hEq ▸ hne)).symm
          _ = star a * a := by rw [← hEq, listProdZero_singleton]
      have hmemL : listProdZero (b₂ :: v'') ∈ hullLanguage O := by
        rw [mem_hullLanguage_iff]
        exact ⟨by rw [hprod_eq, Ne, star_mul_self_eq_zero_iff]
                  exact ne_zero_of_mem_hullAlphabet hO ha,
          b₂ :: v'', hv', hAv', rfl⟩
      have hnot_up := mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage hO hmemL
      have h_up :
          listProdZero (b₂ :: v'') * star (listProdZero (b₂ :: v'')) ∈ idempotentUpset O \ O := by
        rw [hprod_eq, star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a),
          mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
        exact (mem_hullAlphabet_iff.mp ha).1
      exact (hnot_up h_up).elim
    · have hu' : a₂ :: u'' ≠ [] := List.cons_ne_nil a₂ u''
      have hprod_eq : listProdZero (a₂ :: u'') = star a * a := by
        calc
          listProdZero (a₂ :: u'') = star a * listProdZero (a :: a₂ :: u'') :=
            (star_mul_listProdZero_cons hO ha hu' hAu' hne).symm
          _ = star a * a := by rw [hEq, listProdZero_singleton]
      have hmemL : listProdZero (a₂ :: u'') ∈ hullLanguage O := by
        rw [mem_hullLanguage_iff]
        exact ⟨by rw [hprod_eq, Ne, star_mul_self_eq_zero_iff]
                  exact ne_zero_of_mem_hullAlphabet hO ha,
          a₂ :: u'', hu', hAu', rfl⟩
      have hnot_up := mul_star_self_notMem_idempotentUpset_sdiff_of_mem_hullLanguage hO hmemL
      have h_up :
          listProdZero (a₂ :: u'') * star (listProdZero (a₂ :: u'')) ∈ idempotentUpset O \ O := by
        rw [hprod_eq, star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a),
          mem_idempotents_iff.mp (star_mul_self_mem_idempotents a)]
        exact (mem_hullAlphabet_iff.mp ha).1
      exact (hnot_up h_up).elim
    · have hu' : a₂ :: u'' ≠ [] := List.cons_ne_nil a₂ u''
      have hv' : b₂ :: v'' ≠ [] := List.cons_ne_nil b₂ v''
      have hEq' : listProdZero (a₂ :: u'') = listProdZero (b₂ :: v'') := by
        calc
          listProdZero (a₂ :: u'') = star a * listProdZero (a :: a₂ :: u'') :=
            (star_mul_listProdZero_cons hO ha hu' hAu' hne).symm
          _ = star a * listProdZero (a :: b₂ :: v'') := by rw [hEq]
          _ = listProdZero (b₂ :: v'') :=
            star_mul_listProdZero_cons hO ha hv' hAv' (hEq ▸ hne)
      have hne' : listProdZero (a₂ :: u'') ≠ 0 := by
        rw [listProdZero_cons_cons] at hne
        exact right_ne_zero_of_mul hne
      exact congrArg (List.cons a)
        (wordList_eq_of_listProdZero_eq hcomb hO hu' hv' hAu' hAv' hne' hEq')

/-- The set $M = \{a_1 \circ \cdots \circ a_n \in A^* : a_1 \cdots a_n \in L\}$ of valid nonempty
words over `hullAlphabet O` (Section 4.1, line 373). -/
def validAlphabetWords (O : Set H) : Set (List (hullAlphabet O)) :=
  {w : List (hullAlphabet O) | w ≠ [] ∧ listProdZero (w.map Subtype.val) ∈ hullLanguage O}

lemma validAlphabetWords_def (O : Set H) :
    validAlphabetWords O =
      {w : List (hullAlphabet O) |
        w ≠ [] ∧ listProdZero (w.map Subtype.val) ∈ hullLanguage O} := by rfl

@[simp]
theorem mem_validAlphabetWords_iff {w : List (hullAlphabet O)} :
    w ∈ validAlphabetWords O ↔
      w ≠ [] ∧ listProdZero (w.map Subtype.val) ∈ hullLanguage O := by rfl

theorem mem_validAlphabetWords_iff_ne_zero {w : List (hullAlphabet O)} :
    w ∈ validAlphabetWords O ↔ w ≠ [] ∧ listProdZero (w.map Subtype.val) ≠ 0 := by
  rw [mem_validAlphabetWords_iff]
  refine ⟨fun ⟨hw, hL⟩ ↦ ⟨hw, (mem_hullLanguage_iff.mp hL).1⟩, fun ⟨hw, hne⟩ ↦ ⟨hw, ?_⟩⟩
  rw [mem_hullLanguage_iff]
  refine ⟨hne, w.map Subtype.val, mt List.map_eq_nil_iff.mp hw, ?_, rfl⟩
  intro a ha
  rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
  exact x.2

/-- The word evaluation map $M \to L$ sending $a_1 \circ \cdots \circ a_n \in M$ to the product
$a_1 \cdots a_n \in L$ (Section 4.1, line 376). -/
def wordEval (w : validAlphabetWords O) : hullLanguage O :=
  ⟨listProdZero (w.1.map Subtype.val), (mem_validAlphabetWords_iff.mp w.2).2⟩

lemma wordEval_def (w : validAlphabetWords O) :
    wordEval w = ⟨listProdZero (w.1.map Subtype.val), (mem_validAlphabetWords_iff.mp w.2).2⟩ := by
  rfl

@[simp]
theorem coe_wordEval (w : validAlphabetWords O) :
    (wordEval w : H) = listProdZero (w.1.map Subtype.val) := by rfl

/-- **Proposition 4.5** (Section 4.1, line 376): The evaluation map
$a_1 \circ \cdots \circ a_n \mapsto a_1 \cdots a_n$ from $M$ (`validAlphabetWords O`) to $L$
(`hullLanguage O`) is a bijection. -/
theorem wordEval_bijective (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O) :
    Function.Bijective (wordEval (O := O)) := by
  refine ⟨fun w₁ w₂ hEq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hval :
        listProdZero (w₁.1.map Subtype.val) = listProdZero (w₂.1.map Subtype.val) :=
      congrArg Subtype.val hEq
    have hw₁ := mem_validAlphabetWords_iff.mp w₁.2
    have hw₂ := mem_validAlphabetWords_iff.mp w₂.2
    have hw₁_ne : w₁.1.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp hw₁.1
    have hw₂_ne : w₂.1.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp hw₂.1
    have hA₁ : ∀ a ∈ w₁.1.map Subtype.val, a ∈ hullAlphabet O := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨y, _, rfl⟩
      exact y.2
    have hA₂ : ∀ b ∈ w₂.1.map Subtype.val, b ∈ hullAlphabet O := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨y, _, rfl⟩
      exact y.2
    have hmap_eq :=
      wordList_eq_of_listProdZero_eq hcomb hO hw₁_ne hw₂_ne hA₁ hA₂
        (mem_hullLanguage_iff.mp hw₁.2).1 hval
    exact Subtype.ext (List.map_injective_iff.mpr Subtype.val_injective hmap_eq)
  · rcases mem_hullLanguage_iff.mp hx with ⟨hne, w, hw, hA, rfl⟩
    let wA : List (hullAlphabet O) := w.attach.map fun ⟨a, ha⟩ ↦ ⟨a, hA a ha⟩
    have hwA_map : wA.map Subtype.val = w := by
      dsimp only [wA]
      rw [List.map_map]
      exact List.attach_map_subtype_val w
    have hwA_ne : wA ≠ [] := by
      intro hnil
      apply hw
      rw [← hwA_map, hnil, List.map_nil]
    have hwA_mem : wA ∈ validAlphabetWords O := by
      rw [mem_validAlphabetWords_iff, hwA_map, mem_hullLanguage_iff]
      exact ⟨hwA_ne, hne, w, hw, hA, rfl⟩
    exact ⟨⟨wA, hwA_mem⟩, Subtype.ext (by simp [hwA_map])⟩

/-- **Corollary 4.2(1)** (``, line 332): For $u, v, w \in L$ with
$v = u w$, we have $u^* v = w$. -/
theorem star_word_mul_word_of_mul_right (hO : IsMarkovIdempotentSet O) {u v w : H}
    (hu : u ∈ hullLanguage O) (hv : v ∈ hullLanguage O) (hw : w ∈ hullLanguage O)
    (hvw : v = u * w) : star u * v = w := by
  have hv_ne : v ≠ 0 := (mem_hullLanguage_iff.mp hv).1
  rcases mem_hullLanguage_iff.mp hu with ⟨_, wu, hwu, hAu, rfl⟩
  rcases mem_hullLanguage_iff.mp hw with ⟨_, ww, hww, hAw, rfl⟩
  have hprod : listProdZero (wu ++ ww) = listProdZero wu * listProdZero ww :=
    listProdZero_append hwu hww
  rw [hvw, ← hprod]
  exact star_listProdZero_mul_listProdZero_append hO hwu hww hAu hAw (hprod.symm ▸ hvw ▸ hv_ne)

/-- **Corollary 4.2(2)** (``, line 333): For $u, v, w \in L$ with
$u = v w$, we have $u^* v = w^*$. -/
theorem star_word_mul_word_of_mul_left (hO : IsMarkovIdempotentSet O) {u v w : H}
    (hu : u ∈ hullLanguage O) (hv : v ∈ hullLanguage O) (hw : w ∈ hullLanguage O)
    (huw : u = v * w) : star u * v = star w := by
  calc
    star u * v = star (star v * u) := by rw [star_mul, star_star]
    _ = star w := congrArg star (star_word_mul_word_of_mul_right hO hv hu hw huw)

/-- **Corollary 4.2(3)** (``, line 334): For $u \in L$ and $a \in A$
with $u = a$ or $u = x a$ for some $x \in L$ (i.e. $u = x a$ with $x \in L^1$),
$u^* u = a^* a$. -/
theorem star_word_mul_word_self (hO : IsMarkovIdempotentSet O) {u a : H}
    (hu : u ∈ hullLanguage O) (ha : a ∈ hullAlphabet O)
    (hua : u = a ∨ ∃ x ∈ hullLanguage O, u = x * a) :
    star u * u = star a * a := by
  rcases hua with rfl | ⟨x, hx, rfl⟩
  · rfl
  · have hu_ne : x * a ≠ 0 := (mem_hullLanguage_iff.mp hu).1
    rcases mem_hullLanguage_iff.mp hx with ⟨_, wx, hwx, hAx, rfl⟩
    have hprod : listProdZero (wx ++ [a]) = listProdZero wx * a := by
      rw [listProdZero_append hwx (List.cons_ne_nil a []), listProdZero_singleton]
    have hAw : ∀ b ∈ wx ++ [a], b ∈ hullAlphabet O := by
      intro b hb
      rcases List.mem_append.mp hb with hbx | hba
      · exact hAx b hbx
      · simp only [List.mem_singleton] at hba
        exact hba ▸ ha
    have hne : listProdZero (wx ++ [a]) ≠ 0 := hprod.symm ▸ hu_ne
    have hlast := star_listProdZero_mul_self hO
      (List.append_ne_nil_of_left_ne_nil hwx [a]) hAw hne
    simpa [hprod] using hlast

private lemma eq_or_exists_mul_of_star_listProdZero_mul_ne_zero (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) :
    ∀ {wu wv : List H} (_ : wu ≠ []) (_ : wv ≠ [])
      (_ : ∀ a ∈ wu, a ∈ hullAlphabet O) (_ : ∀ b ∈ wv, b ∈ hullAlphabet O),
      listProdZero wu ≠ 0 → listProdZero wv ≠ 0 →
      star (listProdZero wu) * listProdZero wv ≠ 0 →
      listProdZero wu = listProdZero wv ∨
        (∃ w ∈ hullLanguage O, listProdZero wv = listProdZero wu * w) ∨
        (∃ w ∈ hullLanguage O, listProdZero wu = listProdZero wv * w)
  | [], _, hwu, _, _, _, _, _, _ => (hwu rfl).elim
  | _, [], _, hwv, _, _, _, _, _ => (hwv rfl).elim
  | a :: u', b :: v', hwu, hwv, hAu, hAv, hneu, hnev, hstar => by
    have hab : a = b :=
      first_letter_eq_of_star_listProdZero_mul_ne_zero hcomb hO hwu hwv hAu hAv hstar
    subst hab
    have ha : a ∈ hullAlphabet O := hAu a List.mem_cons_self
    have hAu' : ∀ x ∈ u', x ∈ hullAlphabet O := fun x hx ↦ hAu x (List.mem_cons_of_mem a hx)
    have hAv' : ∀ x ∈ v', x ∈ hullAlphabet O := fun x hx ↦ hAv x (List.mem_cons_of_mem a hx)
    rcases u' with _ | ⟨a₂, u''⟩ <;> rcases v' with _ | ⟨b₂, v''⟩
    · exact Or.inl rfl
    · have hv' : b₂ :: v'' ≠ [] := List.cons_ne_nil b₂ v''
      have hnev' : listProdZero (b₂ :: v'') ≠ 0 :=
        right_ne_zero_of_mul (by rwa [listProdZero_cons_cons] at hnev)
      exact Or.inr (Or.inl ⟨listProdZero (b₂ :: v''),
        mem_hullLanguage_iff.mpr ⟨hnev', b₂ :: v'', hv', hAv', rfl⟩,
        by rw [listProdZero_cons_cons, listProdZero_singleton]⟩)
    · have hu' : a₂ :: u'' ≠ [] := List.cons_ne_nil a₂ u''
      have hneu' : listProdZero (a₂ :: u'') ≠ 0 :=
        right_ne_zero_of_mul (by rwa [listProdZero_cons_cons] at hneu)
      exact Or.inr (Or.inr ⟨listProdZero (a₂ :: u''),
        mem_hullLanguage_iff.mpr ⟨hneu', a₂ :: u'', hu', hAu', rfl⟩,
        by rw [listProdZero_cons_cons, listProdZero_singleton]⟩)
    · have hu' : a₂ :: u'' ≠ [] := List.cons_ne_nil a₂ u''
      have hv' : b₂ :: v'' ≠ [] := List.cons_ne_nil b₂ v''
      have hneu' : listProdZero (a₂ :: u'') ≠ 0 :=
        right_ne_zero_of_mul (by rwa [listProdZero_cons_cons] at hneu)
      have hnev' : listProdZero (b₂ :: v'') ≠ 0 :=
        right_ne_zero_of_mul (by rwa [listProdZero_cons_cons] at hnev)
      have hstar' : star (listProdZero (a₂ :: u'')) * listProdZero (b₂ :: v'') ≠ 0 := by
        have hEq :
            star (listProdZero (a :: a₂ :: u'')) * listProdZero (a :: b₂ :: v'') =
              star (listProdZero (a₂ :: u'')) * listProdZero (b₂ :: v'') := by
          rw [listProdZero_cons_cons a a₂ u'', star_mul, mul_assoc,
            star_mul_listProdZero_cons hO ha hv' hAv' hnev]
        rwa [← hEq]
      rcases eq_or_exists_mul_of_star_listProdZero_mul_ne_zero hcomb hO
          hu' hv' hAu' hAv' hneu' hnev' hstar' with
        hEq | ⟨w, hwL, hvw⟩ | ⟨w, hwL, huw⟩
      · exact Or.inl (by simp [listProdZero_cons_cons, hEq])
      · exact Or.inr (Or.inl ⟨w, hwL, by simp [listProdZero_cons_cons, hvw, mul_assoc]⟩)
      · exact Or.inr (Or.inr ⟨w, hwL, by simp [listProdZero_cons_cons, huw, mul_assoc]⟩)

/-- **Corollary 4.2(4)** (``, line 335): For $u, v \in L$, if there is
no $w \in L$ with $v = u w$, no $w \in L$ with $u = v w$, and $u \neq v$, then $u^* v = 0$. -/
theorem star_word_mul_word_of_incomparable (hcomb : IsCombinatorial H)
    (hO : IsMarkovIdempotentSet O) {u v : H} (hu : u ∈ hullLanguage O)
    (hv : v ∈ hullLanguage O) (hnot_right : ∀ w ∈ hullLanguage O, v ≠ u * w)
    (hnot_left : ∀ w ∈ hullLanguage O, u ≠ v * w) (hne : u ≠ v) :
    star u * v = 0 := by
  by_contra hstar
  rcases mem_hullLanguage_iff.mp hu with ⟨hneu, wu, hwu, hAu, rfl⟩
  rcases mem_hullLanguage_iff.mp hv with ⟨hnev, wv, hwv, hAv, rfl⟩
  rcases eq_or_exists_mul_of_star_listProdZero_mul_ne_zero hcomb hO
      hwu hwv hAu hAv hneu hnev hstar with
    hEq | ⟨w, hwL, hvw⟩ | ⟨w, hwL, huw⟩
  · exact hne hEq
  · exact hnot_right w hwL hvw
  · exact hnot_left w hwL huw

/-- **Corollary 4.2** (``, lines 329–337): Complete 4-way product law
for $u^* v$ where $u, v \in L$ and $u = x a$ with $x \in L^1$ and $a \in A$. -/
theorem star_word_mul_word (hcomb : IsCombinatorial H) (hO : IsMarkovIdempotentSet O)
    {u v a : H} (hu : u ∈ hullLanguage O) (hv : v ∈ hullLanguage O)
    (ha : a ∈ hullAlphabet O) (hua : u = a ∨ ∃ x ∈ hullLanguage O, u = x * a) :
    (∃ w ∈ hullLanguage O, v = u * w ∧ star u * v = w) ∨
      (∃ w ∈ hullLanguage O, u = v * w ∧ star u * v = star w) ∨
      (u = v ∧ star u * v = star a * a) ∨
      ((∀ w ∈ hullLanguage O, v ≠ u * w) ∧ (∀ w ∈ hullLanguage O, u ≠ v * w) ∧
        u ≠ v ∧ star u * v = 0) := by
  by_cases hright : ∃ w ∈ hullLanguage O, v = u * w
  · rcases hright with ⟨w, hw, hvw⟩
    exact Or.inl ⟨w, hw, hvw, star_word_mul_word_of_mul_right hO hu hv hw hvw⟩
  · by_cases hleft : ∃ w ∈ hullLanguage O, u = v * w
    · rcases hleft with ⟨w, hw, huw⟩
      exact Or.inr (Or.inl ⟨w, hw, huw, star_word_mul_word_of_mul_left hO hu hv hw huw⟩)
    · by_cases hEq : u = v
      · refine Or.inr (Or.inr (Or.inl ⟨hEq, ?_⟩))
        rw [← hEq]
        exact star_word_mul_word_self hO hu ha hua
      · push Not at hright hleft
        exact Or.inr (Or.inr (Or.inr ⟨hright, hleft, hEq,
          star_word_mul_word_of_incomparable hcomb hO hu hv hright hleft hEq⟩))

theorem exists_last_letter_of_mem_hullLanguage {u : H} (hu : u ∈ hullLanguage O) :
    ∃ a ∈ hullAlphabet O, u = a ∨ ∃ x ∈ hullLanguage O, u = x * a := by
  rcases mem_hullLanguage_iff.mp hu with ⟨hne, w, hw, hA, rfl⟩
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton p a _ =>
    have ha : a ∈ hullAlphabet O := hA a (by simp)
    rcases p with _ | ⟨b, t⟩
    · exact ⟨a, ha, Or.inl (by simp)⟩
    · have hp : b :: t ≠ [] := List.cons_ne_nil b t
      have hAp : ∀ x ∈ b :: t, x ∈ hullAlphabet O :=
        fun x hx ↦ hA x (List.mem_append_left [a] hx)
      have hprod : listProdZero (b :: t ++ [a]) = listProdZero (b :: t) * a := by
        rw [listProdZero_append hp (List.cons_ne_nil a []), listProdZero_singleton]
      have hp_ne : listProdZero (b :: t) ≠ 0 := left_ne_zero_of_mul (hprod ▸ hne)
      exact ⟨a, ha, Or.inr ⟨listProdZero (b :: t),
        mem_hullLanguage_iff.mpr ⟨hp_ne, b :: t, hp, hAp, rfl⟩, hprod⟩⟩

end GeneralProductsAndWordBijection

end Papers.arxiv_2102_13612
