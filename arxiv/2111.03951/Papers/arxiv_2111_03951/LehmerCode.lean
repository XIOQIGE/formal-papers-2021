module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Zawiślak, "The Lehmer factorial norm
   on $S_{n}$", arXiv:2111.03951 (v1), https://arxiv.org/abs/2111.03951. Original paper copyright
   (c) 2021 Paweł Zawiślak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Perm.FirstReturn.LexOrder
public import PaperLib.GroupTheory.Perm.LehmerSpectrum

/-!
# Lehmer Code Properties, Adjacent Transpositions, and Lexicographic Rank (`arXiv:2111.03951`)

This module formalizes the permutation and Lehmer code preliminaries of Paweł Zawiślak,
*The Lehmer factorial norm on $S_n$* (`arXiv:2111.03951v1`), using 0-indexed `Fin n` in place of
`[n] = {1, ..., n}`:

1. **Reverse permutation**: `Papers.arxiv_2111_03951.lehmerRev`, defined by $\bar{\sigma}(i) =
  \sigma(n - 1 - i)$
   via `σ * Fin.revPerm`, together with evaluation, identity, and involutivity lemmas.
2. **Right-inversion and prefix-union sets**: `Papers.arxiv_2111_03951.lehmerRightSet`
  ($C(\sigma)_i$) and
   `Papers.arxiv_2111_03951.lehmerPrefixUnion` ($A(\sigma)_i$), with membership and cardinality
   identities.
3. **Basic Lehmer code properties**: upper bound on $\sigma(i)$, subadditivity under composition,
   the bijection $\sigma^{-1} : A(\sigma^{-1})_{\sigma(i)} \simeq A(\sigma)_i$, the cardinality
   identity $i + c_i(\sigma) = \sigma(i) + c_{\sigma(i)}(\sigma^{-1})$, and the inverse Lehmer
   code formulas in `ℕ` and `ℤ`.
4. **Adjacent transpositions**: Lehmer code of `TauCeti.BraidGroup.transposition s`, non-descent and
   descent update rules for $\sigma \sigma_s$, positivity guard in the descent case, and the
   comparison inequalities between $c_s(\sigma)$ and $c_{s+1}(\sigma)$.
5. **Reversed Lehmer code and lexicographic rank**: `Papers.arxiv_2111_03951.lehmerRevCode`
   ($k_i(\sigma) = c_{n - 1 - i}(\sigma)$) and `Papers.arxiv_2111_03951.permLexRank`
   ($\mathrm{n}_{\mathrm{lex}}$), its mixed-radix factorial expansions in `lehmerRevCode` and
   `lehmerCode`, strict monotonicity, and the order isomorphism
   `Papers.arxiv_2111_03951.permLexRankOrderIso`
   onto `Fin n.factorial`.

## Main declarations

- `Papers.arxiv_2111_03951.lehmerRev`, `Papers.arxiv_2111_03951.lehmerRev_def`,
  `Papers.arxiv_2111_03951.lehmerRev_apply`,
  `Papers.arxiv_2111_03951.lehmerRev_one`, `Papers.arxiv_2111_03951.lehmerRev_lehmerRev`,
  `Papers.arxiv_2111_03951.lehmerRev_revPerm`,
  `Papers.arxiv_2111_03951.lehmerRev_injective`, `Papers.arxiv_2111_03951.lehmerRev_eq_iff`:
  reverse permutation API.
- `Papers.arxiv_2111_03951.lehmerRightSet`, `Papers.arxiv_2111_03951.lehmerRightSet_def`,
  `Papers.arxiv_2111_03951.mem_lehmerRightSet_iff`,
  `Papers.arxiv_2111_03951.card_lehmerRightSet`, `Papers.arxiv_2111_03951.lehmerPrefixUnion`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnion_def`,
  `Papers.arxiv_2111_03951.mem_lehmerPrefixUnion_iff`,
  `Papers.arxiv_2111_03951.mem_lehmerPrefixUnion_iff_le_or`,
  `Papers.arxiv_2111_03951.disjoint_Iic_lehmerRightSet`,
  `Papers.arxiv_2111_03951.card_lehmerPrefixUnion`: right-inversion and prefix-union sets.
- `Papers.arxiv_2111_03951.val_apply_le_add_lehmerCode`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_le`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnion_image_inv`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnionEquiv`,
  `Papers.arxiv_2111_03951.coe_lehmerPrefixUnionEquiv_apply`,
  `Papers.arxiv_2111_03951.coe_lehmerPrefixUnionEquiv_symm_apply`,
  `Papers.arxiv_2111_03951.add_lehmerCode_eq_apply_add_lehmerCode_inv`,
  `Papers.arxiv_2111_03951.val_le_val_inv_add_lehmerCode`,
  `Papers.arxiv_2111_03951.lehmerCode_inv`,
  `Papers.arxiv_2111_03951.lehmerCode_inv_int`: Lehmer code value, composition, and inverse laws.
- `Papers.arxiv_2111_03951.lehmerCode_transposition`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition_of_lt`,
  `Papers.arxiv_2111_03951.one_le_lehmerCode_strand_of_gt`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition_of_gt`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition`,
  `Papers.arxiv_2111_03951.lehmerCode_strand_le_strandSucc_of_lt`,
  `Papers.arxiv_2111_03951.lehmerCode_strandSucc_lt_strand_of_gt`: adjacent-transposition formulas
  and
  comparison inequalities.
- `Papers.arxiv_2111_03951.lehmerRevCode`, `Papers.arxiv_2111_03951.lehmerRevCode_def`,
  `Papers.arxiv_2111_03951.lehmerRevCode_le`,
  `Papers.arxiv_2111_03951.lehmerRevCode_zero`, `Papers.arxiv_2111_03951.lehmerRevCode_one`,
  `Papers.arxiv_2111_03951.lehmerCode_revPerm`,
  `Papers.arxiv_2111_03951.lehmerRevCode_revPerm`,
  `Papers.arxiv_2111_03951.lehmerRevCode_injective`,
  `Papers.arxiv_2111_03951.lehmerRevCode_eq_self_iff_eq_revPerm`,
  `Papers.arxiv_2111_03951.permLexRank`,
  `Papers.arxiv_2111_03951.permLexRank_def`, `Papers.arxiv_2111_03951.permLexRank_one`,
  `Papers.arxiv_2111_03951.permLexRank_lt_factorial`,
  `Papers.arxiv_2111_03951.lexLT_iff_lehmerCode_lexLT`,
  `Papers.arxiv_2111_03951.permLexRank_eq_sum_lehmerRevCode_mul_factorial`,
  `Papers.arxiv_2111_03951.permLexRank_eq_sum_lehmerCode_mul_factorial`,
  `Papers.arxiv_2111_03951.lexLT_iff_permLexRank_lt`,
  `Papers.arxiv_2111_03951.lexLE_iff_permLexRank_le`,
  `Papers.arxiv_2111_03951.permLexRank_strictMono`,
  `Papers.arxiv_2111_03951.permLexRank_injective`, `Papers.arxiv_2111_03951.permLexRankEquiv`,
  `Papers.arxiv_2111_03951.val_permLexRankEquiv_apply`,
  `Papers.arxiv_2111_03951.permLexRank_permLexRankEquiv_symm`,
  `Papers.arxiv_2111_03951.permLexRankOrderIso`,
  `Papers.arxiv_2111_03951.val_permLexRankOrderIso_apply`,
  `Papers.arxiv_2111_03951.permLexRank_permLexRankOrderIso_symm`,
  `Papers.arxiv_2111_03951.permLexRank_revPerm`: reversed
  Lehmer code and lexicographic rank isomorphism.
- `Papers.arxiv_2111_03951.lehmerCode_table_three`: concrete verification of the $S_3$ entries.

## Source correspondence

`arXiv:2111.03951v1`:

- Section 2 (reverse permutation $\bar{\sigma}$): `Papers.arxiv_2111_03951.lehmerRev`.
- Section 2 & Remark 3.5 (lexicographic rank $\mathrm{n}_{\mathrm{lex}}$ in the
  factorial number system): `Papers.arxiv_2111_03951.permLexRank`,
  `Papers.arxiv_2111_03951.permLexRank_eq_sum_lehmerRevCode_mul_factorial`,
  `Papers.arxiv_2111_03951.permLexRank_eq_sum_lehmerCode_mul_factorial`,
  `Papers.arxiv_2111_03951.permLexRankOrderIso`.
- Section 3 ($C(\sigma)_i$ and $A(\sigma)_i$): `Papers.arxiv_2111_03951.lehmerRightSet`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnion`.
- Lemma 3.1 (parts (i), (ii), (iii)):
  `Papers.arxiv_2111_03951.val_apply_le_add_lehmerCode`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_le`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnion_image_inv`,
  `Papers.arxiv_2111_03951.lehmerPrefixUnionEquiv`,
  `Papers.arxiv_2111_03951.add_lehmerCode_eq_apply_add_lehmerCode_inv`.
- Corollary 3.2: `Papers.arxiv_2111_03951.lehmerCode_inv`,
  `Papers.arxiv_2111_03951.lehmerCode_inv_int`.
- Lemma 3.3 (parts (i), (ii)):
  `Papers.arxiv_2111_03951.lehmerCode_transposition`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition_of_lt`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition_of_gt`,
  `Papers.arxiv_2111_03951.lehmerCode_mul_transposition`.
- Definition 3.4 ($k_i(\sigma) = c_{n-i}(\sigma)$):
  `Papers.arxiv_2111_03951.lehmerRevCode`.
- Proof of Theorem 3.6(vii) (comparison of $c_s(\sigma)$ and
  $c_{s+1}(\sigma)$): `Papers.arxiv_2111_03951.lehmerCode_strand_le_strandSucc_of_lt`,
  `Papers.arxiv_2111_03951.lehmerCode_strandSucc_lt_strand_of_gt`.
- Table 1: `Papers.arxiv_2111_03951.lehmerCode_table_three`.
-/

@[expose] public section

namespace Papers.arxiv_2111_03951

open Equiv Equiv.Perm TauCeti TauCeti.BraidGroup

section ReversePermutation

variable {n : ℕ}

/-- The reverse permutation $\bar{\sigma}$ of $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
given by $\bar{\sigma}(i) = \sigma(n - 1 - i)$ (corresponding to $\sigma(n + 1 - i)$ in
1-indexed notation). -/
def lehmerRev (σ : Perm (Fin n)) : Perm (Fin n) :=
  σ * Fin.revPerm

theorem lehmerRev_def (σ : Perm (Fin n)) :
    lehmerRev σ = σ * Fin.revPerm :=
  rfl

@[simp, grind =]
theorem lehmerRev_apply (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRev σ i = σ i.rev :=
  rfl

@[simp, grind =]
theorem lehmerRev_one :
    lehmerRev (1 : Perm (Fin n)) = Fin.revPerm :=
  one_mul Fin.revPerm

@[simp, grind =]
theorem lehmerRev_lehmerRev (σ : Perm (Fin n)) :
    lehmerRev (lehmerRev σ) = σ := by
  ext i
  simp

@[simp, grind =]
theorem lehmerRev_revPerm :
    lehmerRev (Fin.revPerm : Perm (Fin n)) = 1 := by
  ext i
  simp

/-- The reversal map `Papers.arxiv_2111_03951.lehmerRev` is injective on `Perm (Fin n)`. -/
theorem lehmerRev_injective : Function.Injective (lehmerRev (n := n)) := fun σ τ h ↦ by
  have := congrArg lehmerRev h
  simpa only [lehmerRev_lehmerRev] using this

@[simp, grind =]
theorem lehmerRev_eq_iff {σ τ : Perm (Fin n)} : lehmerRev σ = lehmerRev τ ↔ σ = τ :=
  lehmerRev_injective.eq_iff

end ReversePermutation

section RightSetAndPrefixUnion

variable {n : ℕ}

/-- The right-inversion index set
$\{j \in \mathrm{Fin}\,n \mid i < j \wedge \sigma(j) < \sigma(i)\}$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ at position $i$. -/
def lehmerRightSet (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i

theorem lehmerRightSet_def (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRightSet σ i = Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ j < σ i :=
  rfl

@[simp, grind =]
theorem mem_lehmerRightSet_iff (σ : Perm (Fin n)) (i j : Fin n) :
    j ∈ lehmerRightSet σ i ↔ i < j ∧ σ j < σ i := by
  simp [lehmerRightSet_def]

@[simp, grind =]
theorem card_lehmerRightSet (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerRightSet σ i).card = σ.lehmerCode i := by
  rw [lehmerRightSet_def, lehmerCode_def]

/-- The prefix-union set
$\mathrm{Iic}\,i \cup \sigma.\mathrm{lehmerRightSet}\,i \subseteq \mathrm{Fin}\,n$ of a permutation
$\sigma$ at position $i$. -/
def lehmerPrefixUnion (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.Iic i ∪ lehmerRightSet σ i

theorem lehmerPrefixUnion_def (σ : Perm (Fin n)) (i : Fin n) :
    lehmerPrefixUnion σ i = Finset.Iic i ∪ lehmerRightSet σ i :=
  rfl

@[simp, grind =]
theorem mem_lehmerPrefixUnion_iff (σ : Perm (Fin n)) (i j : Fin n) :
    j ∈ lehmerPrefixUnion σ i ↔ j ≤ i ∨ (i < j ∧ σ j < σ i) := by
  simp [lehmerPrefixUnion_def]

/-- Simplified membership characterization of `lehmerPrefixUnion`: $j$ lies in the prefix-union at
$i$ iff $j \le i$ or $\sigma(j) < \sigma(i)$. -/
theorem mem_lehmerPrefixUnion_iff_le_or (σ : Perm (Fin n)) (i j : Fin n) :
    j ∈ lehmerPrefixUnion σ i ↔ j ≤ i ∨ σ j < σ i := by
  rw [mem_lehmerPrefixUnion_iff]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · rcases lt_or_ge i j with hij | hji
      · exact Or.inr ⟨hij, h⟩
      · exact Or.inl hji

/-- The initial segment `Finset.Iic i` and the right-inversion set `lehmerRightSet σ i` are
disjoint. -/
theorem disjoint_Iic_lehmerRightSet (σ : Perm (Fin n)) (i : Fin n) :
    _root_.Disjoint (Finset.Iic i) (lehmerRightSet σ i) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [Finset.mem_Iic] at hj1
  rw [mem_lehmerRightSet_iff] at hj2
  exact absurd hj1 (not_le_of_gt hj2.1)

@[simp, grind =]
theorem card_lehmerPrefixUnion (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerPrefixUnion σ i).card = i.val + 1 + σ.lehmerCode i := by
  rw [lehmerPrefixUnion_def, Finset.card_union_of_disjoint (disjoint_Iic_lehmerRightSet σ i),
    Fin.card_Iic, card_lehmerRightSet]

end RightSetAndPrefixUnion

section LehmerCodeProperties

variable {n : ℕ}

/-- Upper bound on the image $\sigma(i)$ in terms of its index and Lehmer code entry:
$\sigma(i) \le i + c_i(\sigma)$. -/
theorem val_apply_le_add_lehmerCode (σ : Perm (Fin n)) (i : Fin n) :
    (σ i).val ≤ i.val + σ.lehmerCode i := by
  have hsub : (Finset.Iic (σ i)).image ⇑σ⁻¹ ⊆ lehmerPrefixUnion σ i := by
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨x, hx, rfl⟩
    rw [Finset.mem_Iic] at hx
    rw [mem_lehmerPrefixUnion_iff_le_or]
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact Or.inr (by simpa using hlt)
    · exact Or.inl (by simp [heq])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ⁻¹.injective, Fin.card_Iic, card_lehmerPrefixUnion] at hcard
  omega

/-- Subadditivity of the Lehmer code under permutation composition:
$c_i(\sigma \tau) \le c_i(\tau) + c_{\tau(i)}(\sigma)$. -/
theorem lehmerCode_mul_le (σ τ : Perm (Fin n)) (i : Fin n) :
    (σ * τ).lehmerCode i ≤ τ.lehmerCode i + σ.lehmerCode (τ i) := by
  have hsub : lehmerRightSet (σ * τ) i ⊆
      lehmerRightSet τ i ∪ (lehmerRightSet σ (τ i)).image ⇑τ⁻¹ := by
    intro k hk
    rw [mem_lehmerRightSet_iff, Equiv.Perm.mul_apply] at hk
    rcases lt_trichotomy (τ k) (τ i) with hlt | heq | hgt
    · exact Finset.mem_union_left _ ((mem_lehmerRightSet_iff τ i k).mpr ⟨hk.1, hlt⟩)
    · exact absurd (τ.injective heq) hk.1.ne'
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨τ k, ?_, τ.symm_apply_apply k⟩)
      exact (mem_lehmerRightSet_iff σ (τ i) (τ k)).mpr ⟨hgt, hk.2⟩
  calc
    (σ * τ).lehmerCode i = (lehmerRightSet (σ * τ) i).card := (card_lehmerRightSet _ _).symm
    _ ≤ (lehmerRightSet τ i ∪ (lehmerRightSet σ (τ i)).image ⇑τ⁻¹).card :=
        Finset.card_le_card hsub
    _ ≤ (lehmerRightSet τ i).card + ((lehmerRightSet σ (τ i)).image ⇑τ⁻¹).card :=
        Finset.card_union_le _ _
    _ = τ.lehmerCode i + σ.lehmerCode (τ i) := by
        rw [Finset.card_image_of_injective _ τ⁻¹.injective, card_lehmerRightSet,
          card_lehmerRightSet]

/-- The inverse permutation $\sigma^{-1}$ maps the prefix-union set of $\sigma^{-1}$ at
$\sigma(i)$ onto the prefix-union set of $\sigma$ at $i$. -/
theorem lehmerPrefixUnion_image_inv (σ : Perm (Fin n)) (i : Fin n) :
    (lehmerPrefixUnion σ⁻¹ (σ i)).image ⇑σ⁻¹ = lehmerPrefixUnion σ i := by
  ext l
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [mem_lehmerPrefixUnion_iff_le_or] at hk ⊢
    rcases hk with hle | hlt
    · rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (by simp [heq])
      · exact Or.inr (by simpa using hlt')
    · exact Or.inl (by simpa using hlt.le)
  · intro hl
    refine ⟨σ l, ?_, σ.symm_apply_apply l⟩
    rw [mem_lehmerPrefixUnion_iff_le_or] at hl ⊢
    rcases hl with hle | hlt
    · rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact Or.inl le_rfl
      · exact Or.inr (by simpa using hlt')
    · exact Or.inl hlt.le

/-- Bundled bijection between $A(\sigma^{-1})_{\sigma(i)}$ and $A(\sigma)_i$ induced by
$\sigma^{-1}$. -/
def lehmerPrefixUnionEquiv (σ : Perm (Fin n)) (i : Fin n) :
    ↥(lehmerPrefixUnion σ⁻¹ (σ i)) ≃ ↥(lehmerPrefixUnion σ i) where
  toFun x := ⟨σ⁻¹ x.1, lehmerPrefixUnion_image_inv σ i ▸ Finset.mem_image_of_mem _ x.2⟩
  invFun y := ⟨σ y.1, by
    have hy : y.1 ∈ (lehmerPrefixUnion σ⁻¹ (σ i)).image ⇑σ⁻¹ :=
      (lehmerPrefixUnion_image_inv σ i).symm ▸ y.2
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    have hxeq : x = σ y.1 := by rw [← hxy]; exact (σ.apply_symm_apply _).symm
    exact hxeq ▸ hx⟩
  left_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  right_inv y := Subtype.ext (σ.symm_apply_apply y.1)

@[simp, grind =]
theorem coe_lehmerPrefixUnionEquiv_apply (σ : Perm (Fin n)) (i : Fin n)
    (x : ↥(lehmerPrefixUnion σ⁻¹ (σ i))) :
    ((lehmerPrefixUnionEquiv σ i x) : Fin n) = σ⁻¹ x :=
  rfl

@[simp, grind =]
theorem coe_lehmerPrefixUnionEquiv_symm_apply (σ : Perm (Fin n)) (i : Fin n)
    (x : ↥(lehmerPrefixUnion σ i)) :
    (((lehmerPrefixUnionEquiv σ i).symm x) : Fin n) = σ x :=
  rfl

/-- Fundamental inverse-code symmetry identity:
$i + c_i(\sigma) = \sigma(i) + c_{\sigma(i)}(\sigma^{-1})$. -/
theorem add_lehmerCode_eq_apply_add_lehmerCode_inv (σ : Perm (Fin n)) (i : Fin n) :
    i.val + σ.lehmerCode i = (σ i).val + σ⁻¹.lehmerCode (σ i) := by
  have hcard := congrArg Finset.card (lehmerPrefixUnion_image_inv σ i)
  rw [Finset.card_image_of_injective _ σ⁻¹.injective, card_lehmerPrefixUnion,
    card_lehmerPrefixUnion] at hcard
  omega

/-- Guard bound for the natural-number subtraction in `Papers.arxiv_2111_03951.lehmerCode_inv`:
$i \le \sigma^{-1}(i) + c_{\sigma^{-1}(i)}(\sigma)$. -/
theorem val_le_val_inv_add_lehmerCode (σ : Perm (Fin n)) (i : Fin n) :
    i.val ≤ (σ⁻¹ i).val + σ.lehmerCode (σ⁻¹ i) := by
  simpa using val_apply_le_add_lehmerCode σ (σ⁻¹ i)

/-- Lehmer code of the inverse permutation in `ℕ`:
$c_i(\sigma^{-1}) = c_{\sigma^{-1}(i)}(\sigma) + \sigma^{-1}(i) - i$. -/
theorem lehmerCode_inv (σ : Perm (Fin n)) (i : Fin n) :
    σ⁻¹.lehmerCode i = σ.lehmerCode (σ⁻¹ i) + (σ⁻¹ i).val - i.val := by
  have h := add_lehmerCode_eq_apply_add_lehmerCode_inv σ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
  omega

/-- Exact subtraction-free `ℤ` identity for the Lehmer code of the inverse permutation:
$c_i(\sigma^{-1}) = c_{\sigma^{-1}(i)}(\sigma) + \sigma^{-1}(i) - i$. -/
theorem lehmerCode_inv_int (σ : Perm (Fin n)) (i : Fin n) :
    (σ⁻¹.lehmerCode i : ℤ) = (σ.lehmerCode (σ⁻¹ i) : ℤ) + ((σ⁻¹ i).val : ℤ) - (i.val : ℤ) := by
  have h := add_lehmerCode_eq_apply_add_lehmerCode_inv σ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
  omega

end LehmerCodeProperties

section AdjacentTransposition

variable {n : ℕ}

/-- The Lehmer code of the adjacent transposition `transposition s` is the indicator of
`strand s`. -/
theorem lehmerCode_transposition (s : Fin (n - 1)) (i : Fin n) :
    (transposition s).lehmerCode i = if i = strand s then 1 else 0 := by
  have h1 : (1 : Perm (Fin n)) (strand s) < (1 : Perm (Fin n)) (strandSucc s) := by
    simp [Fin.lt_def]
  have h := lehmerCode_mul_simple_of_lt (σ := (1 : Perm (Fin n))) (k := s) h1 i
  rw [one_mul, permCoxeterSystem_simple] at h
  simp only [lehmerCode_one, zero_add] at h
  rw [h]
  split_ifs <;> rfl

/-- Lehmer code update under right multiplication by `transposition s` in the non-descent case
$\sigma(s) < \sigma(s + 1)$. -/
theorem lehmerCode_mul_transposition_of_lt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strand s) < σ (strandSucc s)) (i : Fin n) :
    (σ * transposition s).lehmerCode i =
      if i = strand s then σ.lehmerCode (strandSucc s) + 1
      else if i = strandSucc s then σ.lehmerCode (strand s)
      else σ.lehmerCode i := by
  rw [← permCoxeterSystem_simple]
  exact lehmerCode_mul_simple_of_lt h i

/-- Positivity guard for the descent case of
`Papers.arxiv_2111_03951.lehmerCode_mul_transposition_of_gt`:
if $\sigma(s + 1) < \sigma(s)$, then $1 \le c_s(\sigma)$. -/
theorem one_le_lehmerCode_strand_of_gt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strandSucc s) < σ (strand s)) :
    1 ≤ σ.lehmerCode (strand s) := by
  rw [← card_lehmerRightSet]
  refine Finset.card_pos.mpr ⟨strandSucc s, (mem_lehmerRightSet_iff _ _ _).mpr ⟨?_, h⟩⟩
  simp [Fin.lt_def]

/-- Lehmer code update under right multiplication by `transposition s` in the descent case
$\sigma(s + 1) < \sigma(s)$. -/
theorem lehmerCode_mul_transposition_of_gt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strandSucc s) < σ (strand s)) (i : Fin n) :
    (σ * transposition s).lehmerCode i =
      if i = strand s then σ.lehmerCode (strandSucc s)
      else if i = strandSucc s then σ.lehmerCode (strand s) - 1
      else σ.lehmerCode i := by
  set τ : Perm (Fin n) := σ * transposition s
  have hlt : τ (strand s) < τ (strandSucc s) := by
    simpa [τ] using h
  have hup := lehmerCode_mul_transposition_of_lt hlt
  have hτ : τ * transposition s = σ := mul_transposition_mul_self σ s
  rw [hτ] at hup
  have hne : strand s ≠ strandSucc s := strand_ne_strandSucc s
  have h1 := hup (strand s)
  simp only [↓reduceIte] at h1
  have h2 := hup (strandSucc s)
  simp only [hne.symm, ↓reduceIte] at h2
  split_ifs with his hiss
  · rw [his, h2]
  · rw [hiss, h1]
    omega
  · exact (hup i |>.trans (by simp [his, hiss])).symm

/-- Unified Lehmer code update formula for right multiplication by an adjacent transposition
`transposition s`. -/
theorem lehmerCode_mul_transposition (σ : Perm (Fin n)) (s : Fin (n - 1)) (i : Fin n) :
    (σ * transposition s).lehmerCode i =
      if σ (strand s) < σ (strandSucc s) then
        if i = strand s then σ.lehmerCode (strandSucc s) + 1
        else if i = strandSucc s then σ.lehmerCode (strand s)
        else σ.lehmerCode i
      else
        if i = strand s then σ.lehmerCode (strandSucc s)
        else if i = strandSucc s then σ.lehmerCode (strand s) - 1
        else σ.lehmerCode i := by
  by_cases hlt : σ (strand s) < σ (strandSucc s)
  · rw [ite_eq_left hlt]
    exact lehmerCode_mul_transposition_of_lt hlt i
  · rw [ite_eq_right hlt]
    have hgt : σ (strandSucc s) < σ (strand s) :=
      lt_of_le_of_ne (not_lt.mp hlt) (σ.injective.ne (strand_ne_strandSucc s).symm)
    exact lehmerCode_mul_transposition_of_gt hgt i

/-- If $\sigma(s) < \sigma(s + 1)$, then $c_s(\sigma) \le c_{s+1}(\sigma)$. -/
theorem lehmerCode_strand_le_strandSucc_of_lt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strand s) < σ (strandSucc s)) :
    σ.lehmerCode (strand s) ≤ σ.lehmerCode (strandSucc s) := by
  rw [← card_lehmerRightSet, ← card_lehmerRightSet]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [mem_lehmerRightSet_iff] at hj ⊢
  have hne : j ≠ strandSucc s := fun heq ↦ lt_asymm (heq ▸ hj.2) h
  have h1 : (strand s).val < j.val := hj.1
  have h2 : j.val ≠ (strandSucc s).val := fun hv ↦ hne (Fin.ext hv)
  simp only [val_strand, val_strandSucc] at h1 h2
  exact ⟨Fin.lt_def.mpr (by simp; omega), lt_trans hj.2 h⟩

/-- If $\sigma(s + 1) < \sigma(s)$, then $c_{s+1}(\sigma) < c_s(\sigma)$. -/
theorem lehmerCode_strandSucc_lt_strand_of_gt {σ : Perm (Fin n)} {s : Fin (n - 1)}
    (h : σ (strandSucc s) < σ (strand s)) :
    σ.lehmerCode (strandSucc s) < σ.lehmerCode (strand s) := by
  rw [← card_lehmerRightSet, ← card_lehmerRightSet]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr ?_)
  · rw [mem_lehmerRightSet_iff] at hj ⊢
    exact ⟨lt_trans (Fin.lt_def.mpr (by simp)) hj.1, lt_trans hj.2 h⟩
  · refine ⟨strandSucc s, (mem_lehmerRightSet_iff _ _ _).mpr ⟨Fin.lt_def.mpr (by simp), h⟩, ?_⟩
    rw [mem_lehmerRightSet_iff]
    exact fun hmem ↦ lt_irrefl _ hmem.1

end AdjacentTransposition

section ReversedCodeAndLexRank

variable {n : ℕ}

/-- The reversed Lehmer code entry $k_i(\sigma) = c_{n - 1 - i}(\sigma)$ (corresponding to
$c_{n - i}(\sigma)$ in 1-indexed notation). -/
def lehmerRevCode (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  σ.lehmerCode i.rev

theorem lehmerRevCode_def (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRevCode σ i = σ.lehmerCode i.rev :=
  rfl

/-- Each reversed Lehmer code entry satisfies $k_i(\sigma) \le i$. -/
theorem lehmerRevCode_le (σ : Perm (Fin n)) (i : Fin n) :
    lehmerRevCode σ i ≤ i.val := by
  rw [lehmerRevCode_def]
  have hlt := σ.lehmerCode_lt i.rev
  rw [Fin.val_rev] at hlt
  omega

@[simp, grind =]
theorem lehmerRevCode_zero (σ : Perm (Fin n)) {i : Fin n} (hi : i.val = 0) :
    lehmerRevCode σ i = 0 := by
  have := lehmerRevCode_le σ i
  omega

@[simp, grind =]
theorem lehmerRevCode_one (i : Fin n) :
    lehmerRevCode (1 : Perm (Fin n)) i = 0 := by
  rw [lehmerRevCode_def, lehmerCode_one]

/-- The Lehmer code of the reversal permutation `Fin.revPerm` at $i$ is $n - 1 - i$. -/
theorem lehmerCode_revPerm (i : Fin n) :
    (Fin.revPerm : Perm (Fin n)).lehmerCode i = n - 1 - i.val := by
  rw [← card_lehmerRightSet]
  have heq : lehmerRightSet (Fin.revPerm : Perm (Fin n)) i = Finset.Ioi i := by
    ext j
    simp only [mem_lehmerRightSet_iff, Finset.mem_Ioi, Fin.revPerm_apply, Fin.rev_lt_rev,
      and_self]
  rw [heq, Fin.card_Ioi]

@[simp, grind =]
theorem lehmerRevCode_revPerm (i : Fin n) :
    lehmerRevCode (Fin.revPerm : Perm (Fin n)) i = i.val := by
  rw [lehmerRevCode_def, lehmerCode_revPerm, Fin.val_rev]
  omega

/-- A permutation is uniquely determined by its reversed Lehmer code. -/
theorem lehmerRevCode_injective : Function.Injective (lehmerRevCode (n := n)) := by
  intro σ τ h
  apply lehmerCode_injective
  ext i
  have hi := congrFun h i.rev
  simpa [lehmerRevCode_def] using hi

/-- Every reversed Lehmer code entry of $\sigma$ attains its maximum value $i$ iff
$\sigma = \mathrm{Fin.revPerm}$. -/
theorem lehmerRevCode_eq_self_iff_eq_revPerm {σ : Perm (Fin n)} :
    (∀ i : Fin n, lehmerRevCode σ i = i.val) ↔ σ = Fin.revPerm := by
  constructor
  · intro h
    apply lehmerRevCode_injective
    ext i
    rw [h i, lehmerRevCode_revPerm]
  · rintro rfl i
    exact lehmerRevCode_revPerm i

/-- The 0-based lexicographic rank $\mathrm{n}_{\mathrm{lex}}(\sigma)$ of
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$, counting permutations strictly preceding $\sigma$ in
the lexicographic order `Equiv.Perm.LexLT`. -/
def permLexRank (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun τ : Perm (Fin n) ↦ LexLT τ σ).card

theorem permLexRank_def (σ : Perm (Fin n)) :
    permLexRank σ = (Finset.univ.filter fun τ : Perm (Fin n) ↦ LexLT τ σ).card :=
  rfl

@[simp, grind =]
theorem permLexRank_one :
    permLexRank (1 : Perm (Fin n)) = 0 := by
  rw [permLexRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hlt
  exact absurd (one_lexLE τ) (not_le_of_gt (lexLT_iff.mp hlt))

/-- For all $n \in \mathbb{N}$ and $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$,
$\mathrm{n}_{\mathrm{lex}}(\sigma) < n!$. -/
theorem permLexRank_lt_factorial (σ : Perm (Fin n)) :
    permLexRank σ < n.factorial := by
  rw [permLexRank_def]
  have hss : (Finset.univ.filter fun τ : Perm (Fin n) ↦ LexLT τ σ) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hmem : σ ∈ Finset.univ.filter fun τ : Perm (Fin n) ↦ LexLT τ σ := by
      rw [huniv]
      exact Finset.mem_univ σ
    exact (irrefl (r := @LexLT (Fin n) _) σ) (Finset.mem_filter.mp hmem).2
  have hcard := Finset.card_lt_card hss
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hcard

private lemma mem_remainingVals_iff_forall_lt (ρ : Perm (Fin n)) (m : ℕ) (x : Fin n) :
    x ∈ ρ.remainingVals m ↔ ∀ k : Fin n, k.val < m → ρ k ≠ x := by
  rw [mem_remainingVals_iff]
  constructor
  · intro hm k hk heq
    have hsymm : k = ρ.symm x := by rw [← heq, ρ.symm_apply_apply]
    omega
  · intro h
    by_contra hlt
    exact h (ρ.symm x) (Nat.lt_of_not_ge hlt) (ρ.apply_symm_apply x)

private lemma remainingVals_eq_of_prefix_eq {τ σ : Perm (Fin n)} {m : ℕ}
    (h : ∀ j : Fin n, j.val < m → τ j = σ j) :
    τ.remainingVals m = σ.remainingVals m := by
  ext x
  rw [mem_remainingVals_iff_forall_lt, mem_remainingVals_iff_forall_lt]
  exact forall₂_congr fun k hk ↦ by rw [h k hk]

private lemma lt_iff_card_filter_lt_lt {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) :
    a < b ↔ (S.filter (· < a)).card < (S.filter (· < b)).card := by
  have hfwd : ∀ {x y : α}, x ∈ S → y ∈ S → x < y →
      (S.filter (· < x)).card < (S.filter (· < y)).card := by
    intro x y hx hy hxy
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr ?_)
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hxy⟩
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, by simp⟩
  constructor
  · exact hfwd ha hb
  · intro hcard
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exact absurd hcard (lt_irrefl _)
    · exact absurd (lt_trans hcard (hfwd hb ha hba)) (lt_irrefl _)

/-- The strict lexicographic order on `Perm (Fin n)` coincides with the strict lexicographic order
on Lehmer codes. -/
theorem lexLT_iff_lehmerCode_lexLT (τ σ : Perm (Fin n)) :
    LexLT τ σ ↔
      ∃ i : Fin n, (∀ j : Fin n, j < i → τ.lehmerCode j = σ.lehmerCode j) ∧
        τ.lehmerCode i < σ.lehmerCode i := by
  constructor
  · intro hlt
    rw [lexLT_iff_exists] at hlt
    obtain ⟨i, hpref, hi⟩ := hlt
    refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · have hrem : τ.remainingVals j.val = σ.remainingVals j.val :=
        remainingVals_eq_of_prefix_eq fun k hk ↦ hpref k (lt_trans hk hj)
      rw [lehmerCode_eq_card_lt_remainingVals, lehmerCode_eq_card_lt_remainingVals, hrem,
        hpref j hj]
    · have hrem : τ.remainingVals i.val = σ.remainingVals i.val :=
        remainingVals_eq_of_prefix_eq fun k hk ↦ hpref k hk
      rw [lehmerCode_eq_card_lt_remainingVals, lehmerCode_eq_card_lt_remainingVals, ← hrem]
      exact (lt_iff_card_filter_lt_lt ((apply_mem_remainingVals_iff τ i.val i).mpr le_rfl)
        (hrem ▸ (apply_mem_remainingVals_iff σ i.val i).mpr le_rfl)).mp hi
  · rintro ⟨i, hce, hci⟩
    have hpref : ∀ m : ℕ, ∀ hm : m < n, m < i.val → τ ⟨m, hm⟩ = σ ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm hmi
        have hsub : ∀ k : Fin n, k.val < m → τ k = σ k := fun k hk ↦ by
          have hk' : τ ⟨k.val, k.isLt⟩ = σ ⟨k.val, k.isLt⟩ := ih k.val hk k.isLt (by omega)
          simpa using hk'
        have hrem : τ.remainingVals m = σ.remainingVals m := remainingVals_eq_of_prefix_eq hsub
        have hcard : ((τ.remainingVals m).filter (· < τ ⟨m, hm⟩)).card =
            ((τ.remainingVals m).filter (· < σ ⟨m, hm⟩)).card := by
          rw [← lehmerCode_eq_card_lt_remainingVals τ ⟨m, hm⟩, hrem,
            ← lehmerCode_eq_card_lt_remainingVals σ ⟨m, hm⟩]
          exact hce ⟨m, hm⟩ hmi
        rcases lt_trichotomy (τ ⟨m, hm⟩) (σ ⟨m, hm⟩) with hlt | heq | hgt
        · exact absurd hcard ((lt_iff_card_filter_lt_lt
            ((apply_mem_remainingVals_iff τ m ⟨m, hm⟩).mpr le_rfl)
            (hrem ▸ (apply_mem_remainingVals_iff σ m ⟨m, hm⟩).mpr le_rfl)).mp hlt).ne
        · exact heq
        · exact absurd hcard.symm ((lt_iff_card_filter_lt_lt
            (hrem ▸ (apply_mem_remainingVals_iff σ m ⟨m, hm⟩).mpr le_rfl)
            ((apply_mem_remainingVals_iff τ m ⟨m, hm⟩).mpr le_rfl)).mp hgt).ne
    have hpref' : ∀ j : Fin n, j < i → τ j = σ j := fun j hj ↦ by
      simpa using hpref j.val j.isLt hj
    have hrem : τ.remainingVals i.val = σ.remainingVals i.val :=
      remainingVals_eq_of_prefix_eq hpref'
    rw [lexLT_iff_exists]
    refine ⟨i, hpref', ?_⟩
    rw [lehmerCode_eq_card_lt_remainingVals, lehmerCode_eq_card_lt_remainingVals, ← hrem] at hci
    exact (lt_iff_card_filter_lt_lt ((apply_mem_remainingVals_iff τ i.val i).mpr le_rfl)
      (hrem ▸ (apply_mem_remainingVals_iff σ i.val i).mpr le_rfl)).mpr hci

private def radixVal (c : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, c i * (n - 1 - i.val).factorial

private lemma suffix_radixVal_lt (n m : ℕ) (hm : m ≤ n) (c : Fin n → ℕ)
    (hc : ∀ i : Fin n, c i < n - i.val) :
    (∑ i : Fin n, if m ≤ i.val then c i * (n - 1 - i.val).factorial else 0) <
      (n - m).factorial := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n - m = d := ⟨_, rfl⟩
  induction d generalizing m with
  | zero =>
    have hsum : (∑ i : Fin n, if m ≤ i.val then c i * (n - 1 - i.val).factorial else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ¬ m ≤ i.val := by omega
      simp [hi]
    rw [hsum, hd, Nat.factorial_zero]
    exact Nat.one_pos
  | succ d ih =>
    let i₀ : Fin n := ⟨m, by omega⟩
    have hsplit :
        (∑ i : Fin n, if m ≤ i.val then c i * (n - 1 - i.val).factorial else 0) =
          c i₀ * d.factorial +
            (∑ i : Fin n, if m + 1 ≤ i.val then c i * (n - 1 - i.val).factorial else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₀ : (if m ≤ i₀.val then c i₀ * (n - 1 - i₀.val).factorial else 0) =
          c i₀ * d.factorial := by
        have hsub : n - 1 - m = d := by omega
        simp [i₀, hsub]
      rw [hi₀]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ
        (fun i : Fin n ↦ if m + 1 ≤ i.val then c i * (n - 1 - i.val).factorial else 0)
        (Finset.mem_univ i₀)]
      have h0 : (if m + 1 ≤ i₀.val then c i₀ * (n - 1 - i₀.val).factorial else 0) = 0 := by
        simp [i₀]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ m := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
      by_cases hm1 : m + 1 ≤ i.val
      · have hm0 : m ≤ i.val := by omega
        simp [hm0, hm1]
      · have hm0 : ¬ m ≤ i.val := by omega
        simp [hm0, hm1]
    have htail :
        (∑ i : Fin n, if m + 1 ≤ i.val then c i * (n - 1 - i.val).factorial else 0) <
          d.factorial := by
      have ht := ih (m + 1) (by omega) (by omega)
      rwa [show n - (m + 1) = d by omega] at ht
    have hci₀ : c i₀ ≤ d := by
      have hlt := hc i₀
      have hival : i₀.val = m := rfl
      omega
    rw [hsplit, hd, Nat.factorial_succ]
    have hmul : c i₀ * d.factorial ≤ d * d.factorial := Nat.mul_le_mul_right _ hci₀
    linarith

private lemma radixVal_split (c : Fin n → ℕ) (i : Fin n) :
    radixVal c =
      (∑ j : Fin n, if j < i then c j * (n - 1 - j.val).factorial else 0) +
        c i * (n - 1 - i.val).factorial +
        (∑ j : Fin n, if i.val + 1 ≤ j.val then c j * (n - 1 - j.val).factorial else 0) := by
  rw [radixVal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hpart :
      (∑ j ∈ Finset.univ.erase i, c j * (n - 1 - j.val).factorial) =
        (∑ j : Fin n, if j < i then c j * (n - 1 - j.val).factorial else 0) +
          (∑ j : Fin n, if i.val + 1 ≤ j.val then c j * (n - 1 - j.val).factorial else 0) := by
    rw [← Finset.sum_add_distrib,
      ← Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦
          (if j < i then c j * (n - 1 - j.val).factorial else 0) +
            (if i.val + 1 ≤ j.val then c j * (n - 1 - j.val).factorial else 0))
        (Finset.mem_univ i)]
    have hi0 :
        (if i < i then c i * (n - 1 - i.val).factorial else 0) +
          (if i.val + 1 ≤ i.val then c i * (n - 1 - i.val).factorial else 0) = 0 := by
      simp
    rw [hi0, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ i.val + 1 ≤ j.val := by
        have : j.val < i.val := hlt
        omega
      simp [hlt, hnot]
    · have hnot : ¬ j < i := lt_asymm hgt
      have hge : i.val + 1 ≤ j.val := by
        have : i.val < j.val := hgt
        omega
      simp [hnot, hge]
  rw [hpart]
  omega

private lemma codeLexLT_iff_radixVal_lt {c₁ c₂ : Fin n → ℕ}
    (hc₁ : ∀ i : Fin n, c₁ i < n - i.val) (hc₂ : ∀ i : Fin n, c₂ i < n - i.val) :
    (∃ i : Fin n, (∀ j : Fin n, j < i → c₁ j = c₂ j) ∧ c₁ i < c₂ i) ↔
      radixVal c₁ < radixVal c₂ := by
  have hfwd : ∀ {a b : Fin n → ℕ}, (∀ i : Fin n, a i < n - i.val) →
      (∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ a i < b i) →
      radixVal a < radixVal b := by
    intro a b ha ⟨i, hpref, hlt⟩
    rw [radixVal_split a i, radixVal_split b i]
    have hpeq :
        (∑ j : Fin n, if j < i then a j * (n - 1 - j.val).factorial else 0) =
          ∑ j : Fin n, if j < i then b j * (n - 1 - j.val).factorial else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with hj
        · rw [hpref j hj]
        · rfl
    have htail :
        (∑ j : Fin n, if i.val + 1 ≤ j.val then a j * (n - 1 - j.val).factorial else 0) <
          (n - 1 - i.val).factorial := by
      have hsub := suffix_radixVal_lt n (i.val + 1) i.isLt a ha
      rwa [show n - (i.val + 1) = n - 1 - i.val by omega] at hsub
    have hstep : a i * (n - 1 - i.val).factorial + (n - 1 - i.val).factorial ≤
        b i * (n - 1 - i.val).factorial := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hlt
    omega
  constructor
  · exact hfwd hc₁
  · intro hlt
    by_contra hno
    have hne : c₁ ≠ c₂ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
    have hdiff : (Finset.univ.filter fun j : Fin n ↦ c₁ j ≠ c₂ j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
      exact hne (funext fun j ↦ not_ne_iff.mp (hempty (Finset.mem_univ j)))
    let i := (Finset.univ.filter fun j : Fin n ↦ c₁ j ≠ c₂ j).min' hdiff
    have hi_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff)).2
    have hi_min : ∀ j : Fin n, j < i → c₁ j = c₂ j := fun j hj ↦ by
      by_contra hne'
      have hle : i ≤ j := Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩)
      exact absurd hle (not_le_of_gt hj)
    rcases lt_or_gt_of_ne hi_mem with h12 | h21
    · exact hno ⟨i, hi_min, h12⟩
    · have hgt : radixVal c₂ < radixVal c₁ :=
        hfwd hc₂ ⟨i, fun j hj ↦ (hi_min j hj).symm, h21⟩
      exact lt_asymm hlt hgt

private lemma radixVal_lehmerCode_lt_factorial (σ : Perm (Fin n)) :
    radixVal σ.lehmerCode < n.factorial := by
  have h := suffix_radixVal_lt n 0 (Nat.zero_le n) σ.lehmerCode σ.lehmerCode_lt
  simpa only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, radixVal] using h

private lemma lexLT_iff_radixVal_lt (τ σ : Perm (Fin n)) :
    LexLT τ σ ↔ radixVal τ.lehmerCode < radixVal σ.lehmerCode :=
  (lexLT_iff_lehmerCode_lexLT τ σ).trans (codeLexLT_iff_radixVal_lt τ.lehmerCode_lt σ.lehmerCode_lt)

private noncomputable def radixRankEquiv (n : ℕ) : Perm (Fin n) ≃ Fin n.factorial :=
  Equiv.ofBijective
    (fun σ : Perm (Fin n) ↦ ⟨radixVal σ.lehmerCode, radixVal_lehmerCode_lt_factorial σ⟩) <| by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun τ σ heq ↦ ?_, by
        simp [Fintype.card_perm]⟩
      have hval : radixVal τ.lehmerCode = radixVal σ.lehmerCode := congrArg Fin.val heq
      apply (instTrichotomousLexLT (Fin n)).trichotomous τ σ
      · intro hlt
        exact absurd ((lexLT_iff_radixVal_lt τ σ).mp hlt) (by rw [hval]; exact lt_irrefl _)
      · intro hgt
        exact absurd ((lexLT_iff_radixVal_lt σ τ).mp hgt) (by rw [hval]; exact lt_irrefl _)

/-- Mixed-radix factorial representation of `permLexRank` in terms of `lehmerCode`:
$\mathrm{n}_{\mathrm{lex}}(\sigma) = \sum_{i = 0}^{n - 1} c_i(\sigma) \cdot (n - 1 - i)!$. -/
theorem permLexRank_eq_sum_lehmerCode_mul_factorial (σ : Perm (Fin n)) :
    permLexRank σ = ∑ i : Fin n, σ.lehmerCode i * (n - 1 - i.val).factorial := by
  rw [permLexRank_def]
  have hfilt : (Finset.univ.filter fun τ : Perm (Fin n) ↦ LexLT τ σ) =
      Finset.univ.filter fun τ : Perm (Fin n) ↦ radixRankEquiv n τ < radixRankEquiv n σ := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, radixRankEquiv,
      Equiv.ofBijective_apply]
    exact lexLT_iff_radixVal_lt τ σ
  rw [hfilt]
  have hcard := Finset.card_equiv (radixRankEquiv n)
    (s := Finset.univ.filter fun τ : Perm (Fin n) ↦ radixRankEquiv n τ < radixRankEquiv n σ)
    (t := Finset.univ.filter fun x : Fin n.factorial ↦ x < radixRankEquiv n σ)
    fun τ ↦ by simp
  rw [hcard, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rfl

/-- Mixed-radix factorial representation of `permLexRank` in terms of `lehmerRevCode`:
$\mathrm{n}_{\mathrm{lex}}(\sigma) = \sum_{i = 0}^{n - 1} k_i(\sigma) \cdot i!$. -/
theorem permLexRank_eq_sum_lehmerRevCode_mul_factorial (σ : Perm (Fin n)) :
    permLexRank σ = ∑ i : Fin n, lehmerRevCode σ i * i.val.factorial := by
  rw [permLexRank_eq_sum_lehmerCode_mul_factorial,
    ← Equiv.sum_comp (Fin.revPerm : Perm (Fin n))
      (fun i : Fin n ↦ σ.lehmerCode i * (n - 1 - i.val).factorial)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, ← lehmerRevCode_def, Fin.val_rev]
  have hi : n - 1 - (n - (i.val + 1)) = i.val := by omega
  rw [hi]

/-- `LexLT τ σ` holds if and only if `permLexRank τ < permLexRank σ`. -/
theorem lexLT_iff_permLexRank_lt (τ σ : Perm (Fin n)) :
    LexLT τ σ ↔ permLexRank τ < permLexRank σ := by
  rw [permLexRank_eq_sum_lehmerCode_mul_factorial τ,
    permLexRank_eq_sum_lehmerCode_mul_factorial σ]
  exact lexLT_iff_radixVal_lt τ σ

/-- `LexLE τ σ` holds if and only if `permLexRank τ ≤ permLexRank σ`. -/
theorem lexLE_iff_permLexRank_le (τ σ : Perm (Fin n)) :
    LexLE τ σ ↔ permLexRank τ ≤ permLexRank σ := by
  rw [lexLE_iff_lexLT_or_eq, lexLT_iff_permLexRank_lt]
  constructor
  · rintro (hlt | rfl)
    · exact hlt.le
    · exact le_rfl
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ((instTrichotomousLexLT (Fin n)).trichotomous τ σ ?_ ?_)
      · intro h1
        exact absurd ((lexLT_iff_permLexRank_lt τ σ).mp h1) (by rw [heq]; exact lt_irrefl _)
      · intro h3
        exact absurd ((lexLT_iff_permLexRank_lt σ τ).mp h3) (by rw [heq]; exact lt_irrefl _)

/-- `permLexRank` is strictly monotone with respect to `lexLinearOrder (Fin n)`. -/
theorem permLexRank_strictMono (n : ℕ) :
    @StrictMono (Perm (Fin n)) ℕ (lexLinearOrder (Fin n)).toPartialOrder.toPreorder inferInstance
      permLexRank :=
  fun τ σ h ↦ (lexLT_iff_permLexRank_lt τ σ).mp h

/-- `permLexRank` is injective on `Perm (Fin n)`. -/
theorem permLexRank_injective : Function.Injective (permLexRank (n := n)) := by
  let _ : LinearOrder (Perm (Fin n)) := lexLinearOrder (Fin n)
  exact (permLexRank_strictMono n).injective

/-- Canonical bijection `Perm (Fin n) ≃ Fin n.factorial` given by lexicographic rank. -/
noncomputable def permLexRankEquiv (n : ℕ) : Perm (Fin n) ≃ Fin n.factorial :=
  Equiv.ofBijective (fun σ : Perm (Fin n) ↦ ⟨permLexRank σ, permLexRank_lt_factorial σ⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ permLexRank_injective (congrArg Fin.val h), by simp [Fintype.card_perm]⟩

@[simp, grind =]
theorem val_permLexRankEquiv_apply (σ : Perm (Fin n)) :
    (permLexRankEquiv n σ).val = permLexRank σ :=
  rfl

/-- Canonical order isomorphism from `(Perm (Fin n), lexLinearOrder (Fin n))` onto
`Fin n.factorial`. -/
noncomputable def permLexRankOrderIso (n : ℕ) :
    @OrderIso (Perm (Fin n)) (Fin n.factorial) (lexLinearOrder (Fin n)).toLE inferInstance where
  toEquiv := permLexRankEquiv n
  map_rel_iff' := fun {τ σ} ↦ by
    change (permLexRankEquiv n τ).val ≤ (permLexRankEquiv n σ).val ↔ LexLE τ σ
    rw [val_permLexRankEquiv_apply, val_permLexRankEquiv_apply]
    exact (lexLE_iff_permLexRank_le τ σ).symm

@[simp, grind =]
theorem val_permLexRankOrderIso_apply (σ : Perm (Fin n)) :
    (permLexRankOrderIso n σ).val = permLexRank σ :=
  rfl

@[simp, grind =]
theorem permLexRank_permLexRankEquiv_symm (k : Fin n.factorial) :
    permLexRank ((permLexRankEquiv n).symm k) = k.val := by
  rw [← val_permLexRankEquiv_apply, (permLexRankEquiv n).apply_symm_apply]

/-- Evaluating the inverse of `permLexRankOrderIso n` at `k : Fin n.factorial` recovers rank
`k.val`. -/
theorem permLexRank_permLexRankOrderIso_symm (k : Fin n.factorial) :
    permLexRank ((@OrderIso.symm _ _ (lexLinearOrder (Fin n)).toLE inferInstance
      (permLexRankOrderIso n)) k) = k.val := by
  let _ : LE (Perm (Fin n)) := (lexLinearOrder (Fin n)).toLE
  rw [← val_permLexRankOrderIso_apply]
  exact congrArg Fin.val ((permLexRankOrderIso n).apply_symm_apply k)

/-- The reversal permutation `Fin.revPerm` has maximal lexicographic rank `n! - 1`. -/
theorem permLexRank_revPerm :
    permLexRank (Fin.revPerm : Perm (Fin n)) = n.factorial - 1 := by
  rw [permLexRank_eq_sum_lehmerRevCode_mul_factorial]
  simp only [lehmerRevCode_revPerm]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Nat.factorial_succ, add_mul, one_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ m.factorial := Nat.factorial_pos m
    omega

end ReversedCodeAndLexRank

section Witnesses

/-- Concrete verification of the $S_3$ lexicographic rank, Lehmer code, reversed
Lehmer code, and reverse permutation entries. -/
theorem lehmerCode_table_three :
    let σ₁ : Perm (Fin 3) := 1
    let σ₂ : Perm (Fin 3) := transposition 1
    let σ₃ : Perm (Fin 3) := transposition 0
    let σ₄ : Perm (Fin 3) := finRotate 3
    let σ₅ : Perm (Fin 3) := (finRotate 3)⁻¹
    let σ₆ : Perm (Fin 3) := Fin.revPerm
    (permLexRank σ₁ = 0 ∧ permLexRank σ₂ = 1 ∧ permLexRank σ₃ = 2 ∧
      permLexRank σ₄ = 3 ∧ permLexRank σ₅ = 4 ∧ permLexRank σ₆ = 5) ∧
    (σ₄.lehmerCode 0 = 1 ∧ σ₄.lehmerCode 1 = 1 ∧ σ₄.lehmerCode 2 = 0) ∧
    (lehmerRevCode σ₄ 0 = 0 ∧ lehmerRevCode σ₄ 1 = 1 ∧ lehmerRevCode σ₄ 2 = 1) ∧
    lehmerRev σ₃ = σ₅ := by
  dsimp only
  rw [transposition_eq_swap_castSucc_succ (m := 2) 1,
    transposition_eq_swap_castSucc_succ (m := 2) 0]
  decide

end Witnesses

end Papers.arxiv_2111_03951
