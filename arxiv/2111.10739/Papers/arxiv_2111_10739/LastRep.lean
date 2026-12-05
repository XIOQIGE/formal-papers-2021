module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_10739.Defs

/-!
# Last-Repetition Indices and Cyclic Substrings $C_1, C_2$

Formalizes Definition 3 (`IsLastRep`, `lastRepIndices?`, `lastRepC₁`, `lastRepC₂`) from Mario
DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two variables*
(`arXiv:2111.10739v1`, Section 2, `main.tex:153-161`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.IsLastRep`, `Papers.arxiv_2111_10739.isLastRep_def`,
  `Papers.arxiv_2111_10739.isLastRep_iff`, `Papers.arxiv_2111_10739.IsLastRep.unique`,
  `Papers.arxiv_2111_10739.exists_isLastRep_of_not_injective`,
  `Papers.arxiv_2111_10739.exists_isLastRep_iff_not_injective`: last-repetition indices
  $(l_1, l_2)$ of a tuple $\lambda : \mathrm{Fin}(m + 1) \to \mathrm{Fin}\,n$.
- `Papers.arxiv_2111_10739.lastRepIndices?`, `Papers.arxiv_2111_10739.lastRepIndices?_def`,
  `Papers.arxiv_2111_10739.lastRepC₁`, `Papers.arxiv_2111_10739.lastRepC₁_def`,
  `Papers.arxiv_2111_10739.lastRepC₂`, `Papers.arxiv_2111_10739.lastRepC₂_def`,
  `Papers.arxiv_2111_10739.lastRepC₁_eq_of_isLastRep`,
  `Papers.arxiv_2111_10739.lastRepC₂_eq_of_isLastRep`,
  `Papers.arxiv_2111_10739.lastRepC₁_eq_nil_of_injective`,
  `Papers.arxiv_2111_10739.lastRepC₂_eq_nil_of_injective`,
  `Papers.arxiv_2111_10739.lastRepC₁_nodup`, `Papers.arxiv_2111_10739.lastRepC₂_nodup`,
  `Papers.arxiv_2111_10739.lastRepC₁_perm_lastRepC₂`: cyclic substrings $C_1(\lambda)$ and
  $C_2(\lambda)$ and their distinctness and permutation API.

## Source correspondence

- Definition 3 (`main.tex:153-161`): `IsLastRep`, `lastRepIndices?`, `lastRepC₁`, `lastRepC₂`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10739

section LastRep

/-- Predicate asserting that `(l₁, l₂)` are the last-repetition indices of
$\lambda : \mathrm{Fin}(m + 1) \to \mathrm{Fin}\,n$: $l_1 < l_2$, $\lambda(l_1) = \lambda(l_2)$,
and $\lambda(i) \neq \lambda(j)$ for all $l_1 < i < j$. -/
@[expose]
def IsLastRep {m n : ℕ} (lam : Fin (m + 1) → Fin n) (l₁ l₂ : Fin (m + 1)) : Prop :=
  l₁ < l₂ ∧ lam l₁ = lam l₂ ∧ ∀ i j : Fin (m + 1), l₁ < i → i < j → lam i ≠ lam j

/-- Definitional expansion of `Papers.arxiv_2111_10739.IsLastRep`. -/
theorem isLastRep_def {m n : ℕ} (lam : Fin (m + 1) → Fin n) (l₁ l₂ : Fin (m + 1)) :
    IsLastRep lam l₁ l₂ ↔
      l₁ < l₂ ∧ lam l₁ = lam l₂ ∧ ∀ i j : Fin (m + 1), l₁ < i → i < j → lam i ≠ lam j := by
  rfl

@[simp, grind =]
theorem isLastRep_iff {m n : ℕ} (lam : Fin (m + 1) → Fin n) (l₁ l₂ : Fin (m + 1)) :
    IsLastRep lam l₁ l₂ ↔
      l₁ < l₂ ∧ lam l₁ = lam l₂ ∧ ∀ i j : Fin (m + 1), l₁ < i → i < j → lam i ≠ lam j := by
  rfl

instance instDecidableIsLastRep {m n : ℕ} (lam : Fin (m + 1) → Fin n)
    (l₁ l₂ : Fin (m + 1)) : Decidable (IsLastRep lam l₁ l₂) :=
  decidable_of_iff' _ (isLastRep_iff lam l₁ l₂)

/-- Uniqueness of last-repetition indices: if `(l₁, l₂)` and `(l₁', l₂')` both satisfy
`IsLastRep lam`, then `l₁ = l₁'` and `l₂ = l₂'`. -/
theorem IsLastRep.unique {m n : ℕ} {lam : Fin (m + 1) → Fin n} {l₁ l₂ l₁' l₂' : Fin (m + 1)}
    (h : IsLastRep lam l₁ l₂) (h' : IsLastRep lam l₁' l₂') : l₁ = l₁' ∧ l₂ = l₂' := by
  have hl1 : l₁ = l₁' := (lt_trichotomy l₁ l₁').elim (fun h1 ↦ absurd h'.2.1 (h.2.2 _ _ h1 h'.1))
    (Or.rec id fun h1 ↦ absurd h.2.1 (h'.2.2 _ _ h1 h.1))
  subst hl1; refine ⟨rfl, (lt_trichotomy l₂ l₂').elim
    (fun h2 ↦ absurd (h.2.1.symm.trans h'.2.1) (h.2.2 _ _ h.1 h2))
    (Or.rec id fun h2 ↦ absurd (h'.2.1.symm.trans h.2.1) (h'.2.2 _ _ h'.1 h2))⟩

/-- Existence of last-repetition indices whenever `lam : Fin (m + 1) → Fin n` is not
injective. -/
theorem exists_isLastRep_of_not_injective {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    (hninj : ¬Function.Injective lam) : ∃ l₁ l₂ : Fin (m + 1), IsLastRep lam l₁ l₂ := by
  classical
  let S₁ := Finset.univ.filter fun l₁ : Fin (m + 1) ↦ ∃ l₂, l₁ < l₂ ∧ lam l₁ = lam l₂
  have hne : S₁.Nonempty := by
    simp only [Function.Injective, not_forall] at hninj; rcases hninj with ⟨a, b, hab, hnab⟩
    exact (lt_trichotomy a b).elim
      (fun h ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, h, hab⟩⟩)
      (Or.rec (fun h ↦ (hnab h).elim) fun h ↦
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, h, hab.symm⟩⟩)
  rcases (Finset.mem_filter.mp (S₁.max'_mem hne)).2 with ⟨l₂, hlt, heq⟩
  exact ⟨S₁.max' hne, l₂, hlt, heq, fun i j hi hij he ↦ absurd
    (S₁.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij, he⟩)) (not_le.mpr hi)⟩

/-- A tuple `lam : Fin (m + 1) → Fin n` admits last-repetition indices if and only if it is
not injective. -/
theorem exists_isLastRep_iff_not_injective {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    (∃ l₁ l₂ : Fin (m + 1), IsLastRep lam l₁ l₂) ↔ ¬Function.Injective lam :=
  ⟨fun ⟨_, _, hlt, heq, _⟩ hinj ↦ hlt.ne (hinj heq), exists_isLastRep_of_not_injective⟩

/-- Distinctness of entries on the half-open interval `[l₁, l₂)` of `IsLastRep`. -/
theorem IsLastRep.ne_of_le_lt_lt {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {l₁ l₂ : Fin (m + 1)} (h : IsLastRep lam l₁ l₂)
    {i j : Fin (m + 1)} (hi : l₁ ≤ i) (hij : i < j) (hj : j < l₂) : lam i ≠ lam j := by
  rcases eq_or_lt_of_le hi with rfl | h'
  · exact fun heq ↦ h.2.2 j l₂ hij hj (heq.symm.trans h.2.1)
  · exact h.2.2 i j h' hij

/-- Distinctness between `[l₁, l₂]` and `(l₂, m]` under `IsLastRep`. -/
theorem IsLastRep.ne_of_le_le_lt {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {l₁ l₂ : Fin (m + 1)} (h : IsLastRep lam l₁ l₂)
    {i j : Fin (m + 1)} (hi : l₁ ≤ i) (hil₂ : i ≤ l₂) (hj : l₂ < j) : lam i ≠ lam j :=
  (eq_or_lt_of_le hi).elim (fun h' ↦ h' ▸ h.2.1.symm ▸ h.2.2 l₂ j h.1 hj)
    (fun h' ↦ h.2.2 i j h' (hil₂.trans_lt hj))

/-- Decidable extraction of the unique last-repetition pair `(l₁, l₂)` of `lam`, returning
`none` if and only if `lam` is injective. -/
@[expose]
def lastRepIndices? {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    Option (Fin (m + 1) × Fin (m + 1)) :=
  (List.finRange (m + 1)).findSome? fun l₁ ↦
    ((List.finRange (m + 1)).find? fun l₂ ↦ decide (IsLastRep lam l₁ l₂)).map (l₁, ·)

/-- Definitional expansion of `Papers.arxiv_2111_10739.lastRepIndices?`. -/
theorem lastRepIndices?_def {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    lastRepIndices? lam = (List.finRange (m + 1)).findSome? fun l₁ ↦
      ((List.finRange (m + 1)).find? fun l₂ ↦ decide (IsLastRep lam l₁ l₂)).map (l₁, ·) := rfl

private lemma lastRepIndices?_some_imp {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {l₁ l₂ : Fin (m + 1)} (h : lastRepIndices? lam = some (l₁, l₂)) : IsLastRep lam l₁ l₂ := by
  rw [lastRepIndices?_def, List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, a, _, _, hfa, _⟩; rcases Option.map_eq_some_iff.mp hfa with ⟨b, hfb, heq⟩
  cases heq
  exact of_decide_eq_true (List.find?_some (p := fun l₂ ↦ decide (IsLastRep lam l₁ l₂)) hfb)

@[simp]
theorem lastRepIndices?_eq_some_iff {m n : ℕ} {lam : Fin (m + 1) → Fin n} {l₁ l₂ : Fin (m + 1)} :
    lastRepIndices? lam = some (l₁, l₂) ↔ IsLastRep lam l₁ l₂ := by
  refine ⟨lastRepIndices?_some_imp, fun h ↦ ?_⟩
  cases hres : lastRepIndices? lam with
  | none =>
    rw [lastRepIndices?_def, List.findSome?_eq_none_iff] at hres
    exact absurd (decide_eq_true h) ((List.find?_eq_none.mp (Option.map_eq_none_iff.mp
      (hres l₁ (List.mem_finRange l₁)))) l₂ (List.mem_finRange l₂))
  | some p => rcases (lastRepIndices?_some_imp hres).unique h with ⟨rfl, rfl⟩; rfl

@[simp]
theorem lastRepIndices?_eq_none_iff {m n : ℕ} {lam : Fin (m + 1) → Fin n} :
    lastRepIndices? lam = none ↔ Function.Injective lam := by
  rw [← not_iff_not, ← exists_isLastRep_iff_not_injective]
  cases hres : lastRepIndices? lam with
  | none => exact ⟨fun h ↦ absurd rfl h, fun ⟨_, _, h⟩ ↦ by
      have h' := lastRepIndices?_eq_some_iff.mpr h; rw [hres] at h'; cases h'⟩
  | some p => exact ⟨fun _ ↦ ⟨p.1, p.2, lastRepIndices?_eq_some_iff.mp hres⟩, fun _ ↦ by simp⟩

/-- The first repeated substring $C_1(\lambda) = (\lambda(l_1), \dots, \lambda(l_2 - 1))$
associated with the last-repetition indices $(l_1, l_2)$ of $\lambda$, or `[]` when $\lambda$
is injective. -/
@[expose]
def lastRepC₁ {m n : ℕ} (lam : Fin (m + 1) → Fin n) : List (Fin n) :=
  match lastRepIndices? lam with
  | none => []
  | some (l₁, l₂) =>
    if _ : l₁ < l₂ then List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + t.1, by omega⟩ else []

/-- Definitional expansion of `Papers.arxiv_2111_10739.lastRepC₁`. -/
theorem lastRepC₁_def {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    lastRepC₁ lam = match lastRepIndices? lam with
      | none => []
      | some (l₁, l₂) =>
        if _ : l₁ < l₂ then List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + t.1, by omega⟩
        else [] := rfl

/-- The second repeated substring $C_2(\lambda) = (\lambda(l_1 + 1), \dots, \lambda(l_2))$
associated with the last-repetition indices $(l_1, l_2)$ of $\lambda$, or `[]` when $\lambda$
is injective. -/
@[expose]
def lastRepC₂ {m n : ℕ} (lam : Fin (m + 1) → Fin n) : List (Fin n) :=
  match lastRepIndices? lam with
  | none => []
  | some (l₁, l₂) =>
    if _ : l₁ < l₂ then List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + 1 + t.1, by omega⟩
    else []

/-- Definitional expansion of `Papers.arxiv_2111_10739.lastRepC₂`. -/
theorem lastRepC₂_def {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    lastRepC₂ lam = match lastRepIndices? lam with
      | none => []
      | some (l₁, l₂) =>
        if _ : l₁ < l₂ then List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + 1 + t.1, by omega⟩
        else [] := rfl

/-- Explicit `List.ofFn` formula for `lastRepC₁` given `IsLastRep lam l₁ l₂`. -/
theorem lastRepC₁_eq_of_isLastRep {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {l₁ l₂ : Fin (m + 1)} (h : IsLastRep lam l₁ l₂) :
    lastRepC₁ lam = List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + t.1, by omega⟩ := by
  rw [lastRepC₁_def, lastRepIndices?_eq_some_iff.mpr h]; exact dite_eq_left h.1

/-- Explicit `List.ofFn` formula for `lastRepC₂` given `IsLastRep lam l₁ l₂`. -/
theorem lastRepC₂_eq_of_isLastRep {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    {l₁ l₂ : Fin (m + 1)} (h : IsLastRep lam l₁ l₂) :
    lastRepC₂ lam = List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + 1 + t.1, by omega⟩ := by
  rw [lastRepC₂_def, lastRepIndices?_eq_some_iff.mpr h]; exact dite_eq_left h.1

/-- When `lam` is injective, `lastRepC₁ lam` is empty. -/
theorem lastRepC₁_eq_nil_of_injective {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    (h : Function.Injective lam) : lastRepC₁ lam = [] := by
  rw [lastRepC₁_def, lastRepIndices?_eq_none_iff.mpr h]

/-- When `lam` is injective, `lastRepC₂ lam` is empty. -/
theorem lastRepC₂_eq_nil_of_injective {m n : ℕ} {lam : Fin (m + 1) → Fin n}
    (h : Function.Injective lam) : lastRepC₂ lam = [] := by
  rw [lastRepC₂_def, lastRepIndices?_eq_none_iff.mpr h]

private lemma list_ofFn_nodup_of_lt_ne {k n : ℕ} {f : Fin k → Fin n}
    (hf : ∀ a b : Fin k, a < b → f a ≠ f b) : (List.ofFn f).Nodup :=
  List.nodup_ofFn.mpr fun a b hab ↦ (lt_trichotomy a b).elim (fun h ↦ absurd hab (hf a b h))
    (Or.rec id fun h ↦ absurd hab.symm (hf b a h))

/-- All entries of `lastRepC₁ lam` are pairwise distinct. -/
theorem lastRepC₁_nodup {m n : ℕ} (lam : Fin (m + 1) → Fin n) : (lastRepC₁ lam).Nodup := by
  by_cases hinj : Function.Injective lam
  · rw [lastRepC₁_eq_nil_of_injective hinj]; exact List.nodup_nil
  · rcases exists_isLastRep_of_not_injective hinj with ⟨l₁, l₂, h⟩
    rw [lastRepC₁_eq_of_isLastRep h]
    exact list_ofFn_nodup_of_lt_ne fun a b hab ↦ h.ne_of_le_lt_lt
      (Fin.le_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))

/-- All entries of `lastRepC₂ lam` are pairwise distinct. -/
theorem lastRepC₂_nodup {m n : ℕ} (lam : Fin (m + 1) → Fin n) : (lastRepC₂ lam).Nodup := by
  by_cases hinj : Function.Injective lam
  · rw [lastRepC₂_eq_nil_of_injective hinj]; exact List.nodup_nil
  · rcases exists_isLastRep_of_not_injective hinj with ⟨l₁, l₂, h⟩
    rw [lastRepC₂_eq_of_isLastRep h]
    exact list_ofFn_nodup_of_lt_ne fun a b hab ↦ h.2.2 _ _
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

/-- The substrings `lastRepC₁ lam` and `lastRepC₂ lam` are permutations of one another. -/
theorem lastRepC₁_perm_lastRepC₂ {m n : ℕ} (lam : Fin (m + 1) → Fin n) :
    (lastRepC₁ lam).Perm (lastRepC₂ lam) := by
  by_cases hinj : Function.Injective lam
  · rw [lastRepC₁_eq_nil_of_injective hinj, lastRepC₂_eq_nil_of_injective hinj]
  · rcases exists_isLastRep_of_not_injective hinj with ⟨l₁, l₂, h⟩
    rw [lastRepC₁_eq_of_isLastRep h, lastRepC₂_eq_of_isLastRep h]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt h.1)
    let f₁ : Fin (d + 1) → Fin n := fun t ↦ lam ⟨l₁.1 + t.1, by have := l₂.2; omega⟩
    let f₂ : Fin (d + 1) → Fin n := fun t ↦ lam ⟨l₁.1 + 1 + t.1, by have := l₂.2; omega⟩
    have h1 : (List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + t.1, by omega⟩) =
        List.ofFn f₁ :=
      List.ext_getElem (by simp [hd]) fun _ _ _ ↦ by simp only [List.getElem_ofFn]; rfl
    have h2 : (List.ofFn fun t : Fin (l₂.1 - l₁.1) ↦ lam ⟨l₁.1 + 1 + t.1, by omega⟩) =
        List.ofFn f₂ :=
      List.ext_getElem (by simp [hd]) fun _ _ _ ↦ by simp only [List.getElem_ofFn]; rfl
    rw [h1, h2, List.ofFn_succ, List.ofFn_succ', show List.ofFn (fun i : Fin d ↦ f₁ i.succ) =
        List.ofFn (fun i : Fin d ↦ f₂ i.castSucc) from
      congrArg List.ofFn (funext fun i ↦ congrArg lam (Fin.ext (by dsimp [f₁, f₂]; omega))),
      show f₁ 0 = f₂ (Fin.last d) from ((congrArg lam (Fin.ext (by dsimp [f₁]))).trans
        h.2.1).trans (congrArg lam (Fin.ext (by dsimp [f₂]; omega))), List.concat_eq_append]
    exact (List.perm_append_singleton _ _).symm

end LastRep

end Papers.arxiv_2111_10739
