module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Substitutions, Incidence Matrices, and Arnoux–Rauzy Words

This module formalizes the combinatorial preliminaries, substitutions, incidence matrices,
ultrametric convergence of finite words to right-infinite words, Arnoux–Rauzy and strict
episturmian word classes, and letter frequency vectors from Mélodie Andrieu, *"A Rauzy fractal
unbounded in all directions of the plane"*
(`arXiv:2102.02497v2`, `Arxiv_Rauzy_fractalv2.tex`,
under standard Lean axioms, Sections 1–4).

## Main declarations

- **Finite-to-infinite concatenation and ultrametric convergence**:
  - `prependWord`: concatenation `u · v : ℕ → α` of `u : List α` and `v : ℕ → α`, with
    `prependWord_lt`, `prependWord_ge`, `prependWord_nil`, `prependWord_cons`,
    `prependWord_append`, `infPrefix_prependWord_of_le`, and `infPrefix_prependWord_self`.
  - `TendstoFiniteWords`: convergence of `u : ℕ → List α` to `w : ℕ → α` requiring
    `PiNat.dist.dist (prependWord (u n) (v n)) w → 0` for every `v : ℕ → (ℕ → α)`, with
    `tendstoFiniteWords_of_forall_infPrefix_isPrefix`,
    `tendstoFiniteWords_iff_forall_infPrefix_isPrefix`, and `TendstoFiniteWords.unique`.
- **Abelianization, substitutions, and incidence matrices**:
  - `abelianize`: integer Parikh vector `u ↦ (a ↦ (u.count a : ℤ))`, bridged to
    `List.abelianVector` via `abelianize_eq_abelianVector_cast` with `sum_abelianize_eq_length`.
  - `evalSub`, `evalSubList`, `evalSubInf`: action of single
    substitutions and finite substitution words on finite and right-infinite words, with
    `infPrefix_evalSubInf_length_evalSub`, `tendstoFiniteWords_evalSub_infPrefix`, and
    `mem_oneSidedWordFactors_evalSubInf_iff`.
  - `incidenceMatrix`, `incidenceMatrixList`: substitution incidence
    matrices satisfying `abelianize_evalSub`, `abelianize_evalSubList`, and
    `incidenceMatrixList_append`.
- **Arnoux–Rauzy substitutions, invertible incidence matrices, and standard words**:
  - `arSub`, `arTwinSub`, `arSet`: Arnoux–Rauzy substitutions
    `σ_i` on `Fin d`, reversal/palindrome identities, and `arSub_injective`.
  - `arIncidenceInv`, `arIncidenceGL`,
    `exists_mul_eq_one_of_forall_mem_arSet`: explicit inverses in `GL_d(ℤ)`.
  - `IsArDirectiveSeq`, `standardWordOfDirective`,
    `existsUnique_standardWord_of_isArDirectiveSeq`: directive sequences, unique
    standard limit word independent of the starting letter, factor characterizations, and the
    shift/desubstitution identity `standardWordOfDirective_eq_evalSubInf_shift`.
- **Word classes, letter frequencies, and intended-domain witnesses**:
  - `IsStandardEpisturmianWord`, `IsEpisturmianArWord`,
    `IsStandardArnouxRauzyWord`, `IsArnouxRauzyWord`,
    `IsRightSpecialFactor`, `IsLeftSpecialFactor`,
    `IsStrictEpisturmianWord` (with complexity `(d - 1) * n + 1` in
    `IsStrictEpisturmianWord.oneSidedComplexity_eq`).
  - `HasLetterFrequency`, `HasLetterFrequencies`,
    `AdmitsLetterFrequencies`, `letterFreqVec`.
  - `cyclicArDirective`, `isArDirectiveSeq_cyclicArDirective`,
    `isStandardEpisturmianWord_cyclic`, `isArnouxRauzyWord_cyclic`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 1 & Section 2 (``, lines 180, 225):
  `IsRightSpecialFactor`, `IsLeftSpecialFactor`, `IsStrictEpisturmianWord`.
- Section 3 (``, lines 263–325):
  `prependWord`, `TendstoFiniteWords`, `abelianize`, `evalSub`, `evalSubInf`, `incidenceMatrix`,
  `arSub`, `arSet`, `arIncidenceGL`, `IsArDirectiveSeq`, `standardWordOfDirective`,
  `IsStandardEpisturmianWord`, `IsEpisturmianArWord`, `IsStandardArnouxRauzyWord`,
  `IsArnouxRauzyWord`, `HasLetterFrequency`, `HasLetterFrequencies`, `AdmitsLetterFrequencies`,
  `letterFreqVec`.
- Section 4, Remark 1 (``, line 348): `evalSubList`, `incidenceMatrixList`,
  `abelianize_evalSubList`, `incidenceMatrixList_append`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497

/-! ### 1. Bridges to `List` and `InfiniteWord` factor APIs -/

section FactorBridges

variable {α : Type*}

/-- Compatibility between `InfiniteWord.infSlice` and `List.infSlice`. -/
theorem infSlice_eq_list_infSlice (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice w i n = List.infSlice w i n :=
  (InfiniteWord.infSlice_def w i n).trans (List.infSlice_eq_ofFn w i n).symm

/-- Membership in `InfiniteWord.oneSidedWordFactors w` coincides with `List.IsFactorOfInf`. -/
theorem mem_oneSidedWordFactors_iff_isFactorOfInf {w : ℕ → α} {u : List α} :
    u ∈ InfiniteWord.oneSidedWordFactors w ↔ List.IsFactorOfInf u w := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff, List.isFactorOfInf_iff]
  simp only [infSlice_eq_list_infSlice]

/-- A finite word `u` lies in `InfiniteWord.oneSidedWordFactors w` iff `u` is an infix of
`List.infPrefix w n` for some `n : ℕ`. -/
theorem mem_oneSidedWordFactors_iff_exists_infix_infPrefix {w : ℕ → α} {u : List α} :
    u ∈ InfiniteWord.oneSidedWordFactors w ↔ ∃ n : ℕ, u <:+: List.infPrefix w n := by
  rw [mem_oneSidedWordFactors_iff_isFactorOfInf, List.isFactorOfInf_iff_exists_infix_infPrefix]

/-- Every finite prefix `List.infPrefix w n` belongs to `InfiniteWord.oneSidedWordFactors w`. -/
theorem infPrefix_mem_oneSidedWordFactors (w : ℕ → α) (n : ℕ) :
    List.infPrefix w n ∈ InfiniteWord.oneSidedWordFactors w :=
  mem_oneSidedWordFactors_iff_isFactorOfInf.mpr (List.isFactorOfInf_infPrefix w n)

/-- Factors of `w : ℕ → α` are closed under taking contiguous infixes. -/
theorem mem_oneSidedWordFactors_of_infix {w : ℕ → α} {u v : List α}
    (huv : u <:+: v) (hv : v ∈ InfiniteWord.oneSidedWordFactors w) :
    u ∈ InfiniteWord.oneSidedWordFactors w :=
  mem_oneSidedWordFactors_iff_isFactorOfInf.mpr
    ((mem_oneSidedWordFactors_iff_isFactorOfInf.mp hv).of_infix huv)

private lemma isPrefix_getElem {l₁ l₂ : List α} (h : l₁ <+: l₂) {k : ℕ} (hk : k < l₁.length) :
    l₁[k] = l₂[k]'(Nat.lt_of_lt_of_le hk h.length_le) := by
  rcases h with ⟨t, rfl⟩
  exact (List.getElem_append_left hk).symm

end FactorBridges

/-! ### 2. Finite-to-Infinite Concatenation and Ultrametric Convergence -/

section PrependAndConvergence

variable {α : Type*}

/-- Concatenation `u · v` of a finite word `u : List α` and a right-infinite word `v : ℕ → α`. -/
def prependWord (u : List α) (v : ℕ → α) : ℕ → α :=
  fun k ↦ if hk : k < u.length then u[k] else v (k - u.length)

theorem prependWord_def (u : List α) (v : ℕ → α) :
    prependWord u v = fun k ↦ if hk : k < u.length then u[k] else v (k - u.length) := rfl

@[simp, grind =]
theorem prependWord_lt {u : List α} {v : ℕ → α} {k : ℕ} (hk : k < u.length) :
    prependWord u v k = u[k] := by simp [prependWord_def, hk]

@[simp, grind =]
theorem prependWord_ge {u : List α} {v : ℕ → α} {k : ℕ} (hk : u.length ≤ k) :
    prependWord u v k = v (k - u.length) := by simp [prependWord_def, Nat.not_lt.mpr hk]

@[simp, grind =]
theorem prependWord_nil (v : ℕ → α) : prependWord [] v = v := by ext k; simp

/-- Prepending `a :: u` decomposes as prepending `[a]` after prepending `u`. -/
theorem prependWord_cons (a : α) (u : List α) (v : ℕ → α) :
    prependWord (a :: u) v = prependWord [a] (prependWord u v) := by
  ext (_ | k)
  · simp [prependWord_def]
  · by_cases hk : k < u.length
    · rw [prependWord_lt (by simp [hk]), List.getElem_cons_succ,
        prependWord_ge (by simp), show k + 1 - ([a] : List α).length = k by simp,
        prependWord_lt hk]
    · have hge : u.length ≤ k := Nat.le_of_not_lt hk
      rw [prependWord_ge (by simp [hge]), prependWord_ge (by simp),
        show k + 1 - ([a] : List α).length = k by simp, prependWord_ge hge]
      congr 1; simp

/-- Associativity of `prependWord` with finite-word concatenation `u₁ ++ u₂`. -/
theorem prependWord_append (u₁ u₂ : List α) (v : ℕ → α) :
    prependWord (u₁ ++ u₂) v = prependWord u₁ (prependWord u₂ v) := by
  induction u₁ with
  | nil => simp
  | cons a tl ih => rw [List.cons_append, prependWord_cons, ih, ← prependWord_cons]

/-- Taking the length-`k` prefix of `prependWord u v` for `k ≤ u.length` yields `u.take k`. -/
theorem infPrefix_prependWord_of_le (u : List α) (v : ℕ → α) {k : ℕ} (hk : k ≤ u.length) :
    List.infPrefix (prependWord u v) k = u.take k := by
  refine List.ext_getElem (by rw [List.length_infPrefix, List.length_take_of_le hk]) fun j hj _ ↦ ?_
  rw [List.length_infPrefix] at hj
  rw [List.getElem_infPrefix, prependWord_lt (Nat.lt_of_lt_of_le hj hk), List.getElem_take]

/-- The prefix of `prependWord u v` of length `u.length` recovers `u`. -/
@[simp, grind =]
theorem infPrefix_prependWord_self (u : List α) (v : ℕ → α) :
    List.infPrefix (prependWord u v) u.length = u := by
  simpa using infPrefix_prependWord_of_le u v le_rfl

/-- If `List.infPrefix w k <+: u` and `prependWord u v ≠ w`, then their first difference index
`PiNat.firstDiff (prependWord u v) w` is at least `k`. -/
theorem le_firstDiff_prependWord_of_infPrefix_isPrefix {u : List α} {v w : ℕ → α} {k : ℕ}
    (hpref : List.infPrefix w k <+: u) (hne : prependWord u v ≠ w) :
    k ≤ PiNat.firstDiff (prependWord u v) w := by
  rw [← PiNat.mem_cylinder_iff_le_firstDiff hne k, PiNat.mem_cylinder_iff]
  intro i hi
  have hi_len : i < (List.infPrefix w k).length := by simpa using hi
  have hi_u : i < u.length := Nat.lt_of_lt_of_le hi_len hpref.length_le
  rw [prependWord_lt hi_u, ← isPrefix_getElem hpref hi_len, List.getElem_infPrefix]

/-- A sequence of finite words `u : ℕ → List α` converges to an infinite word `w : ℕ → α` if for
every sequence of infinite words `v : ℕ → (ℕ → α)`, the concatenated infinite words
`prependWord (u n) (v n)` converge to `w` under the dyadic ultrametric `PiNat.dist`. -/
def TendstoFiniteWords (u : ℕ → List α) (w : ℕ → α) : Prop :=
  ∀ v : ℕ → (ℕ → α),
    Filter.Tendsto (fun n ↦ PiNat.dist.dist (prependWord (u n) (v n)) w) Filter.atTop (nhds 0)

theorem tendstoFiniteWords_def (u : ℕ → List α) (w : ℕ → α) :
    TendstoFiniteWords u w = ∀ v : ℕ → (ℕ → α),
      Filter.Tendsto (fun n ↦ PiNat.dist.dist (prependWord (u n) (v n)) w)
        Filter.atTop (nhds 0) := rfl

@[simp, grind =]
theorem tendstoFiniteWords_iff {u : ℕ → List α} {w : ℕ → α} :
    TendstoFiniteWords u w ↔ ∀ v : ℕ → (ℕ → α),
      Filter.Tendsto (fun n ↦ PiNat.dist.dist (prependWord (u n) (v n)) w)
        Filter.atTop (nhds 0) := Iff.rfl

/-- Eventual stabilisation of every prefix `List.infPrefix w k` as a prefix of `u n` implies
`TendstoFiniteWords u w`. -/
theorem tendstoFiniteWords_of_forall_infPrefix_isPrefix {u : ℕ → List α} {w : ℕ → α}
    (h : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, List.infPrefix w k <+: u n) :
    TendstoFiniteWords u w := by
  intro v
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  refine (h k).mono fun n hn ↦ ?_
  have hcyl : prependWord (u n) (v n) ∈ PiNat.cylinder w k := by
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    have hi_len : i < (List.infPrefix w k).length := by simpa using hi
    have hi_u : i < (u n).length := Nat.lt_of_lt_of_le hi_len hn.length_le
    rw [prependWord_lt hi_u, ← isPrefix_getElem hn hi_len, List.getElem_infPrefix]
  have hle : PiNat.dist.dist (prependWord (u n) (v n)) w ≤ (1 / 2 : ℝ) ^ k :=
    PiNat.mem_cylinder_iff_dist_le.mp hcyl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (PiNat.dist_nonneg _ _)]
  exact hle.trans_lt hk

/-- Over a nontrivial alphabet, `TendstoFiniteWords u w` holds if and only if every finite prefix
`List.infPrefix w k` is eventually a prefix of `u n`. -/
theorem tendstoFiniteWords_iff_forall_infPrefix_isPrefix [Nontrivial α]
    {u : ℕ → List α} {w : ℕ → α} :
    TendstoFiniteWords u w ↔ ∀ k : ℕ, ∀ᶠ n in Filter.atTop, List.infPrefix w k <+: u n := by
  refine ⟨fun ht k ↦ ?_, tendstoFiniteWords_of_forall_infPrefix_isPrefix⟩
  classical
  have hne_w : ∀ m : ℕ, ∃ b : α, b ≠ w m := fun m ↦ exists_ne (w m)
  let alt : ℕ → α := fun m ↦ Classical.choose (hne_w m)
  have halt : ∀ m : ℕ, alt m ≠ w m := fun m ↦ Classical.choose_spec (hne_w m)
  let v : ℕ → (ℕ → α) := fun n j ↦ alt ((u n).length + j)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  refine ((ht v).eventually (gt_mem_nhds hpos)).mono fun n hn ↦ ?_
  have heq : ∀ i ≤ k, prependWord (u n) (v n) i = w i := fun i hi ↦
    PiNat.apply_eq_of_dist_lt hn hi
  have hlen : k ≤ (u n).length := by
    by_contra hlt
    have hval := heq (u n).length (by omega)
    rw [prependWord_ge le_rfl, Nat.sub_self] at hval
    exact halt (u n).length (by simpa [v] using hval)
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by rw [List.length_infPrefix, List.length_take_of_le hlen])
    fun i hi₁ _ ↦ ?_
  rw [List.length_infPrefix] at hi₁
  rw [List.getElem_infPrefix, List.getElem_take,
    ← prependWord_lt (v := v n) (Nat.lt_of_lt_of_le hi₁ hlen), heq i (Nat.le_of_lt hi₁)]

/-- Uniqueness of limits for `TendstoFiniteWords`. -/
theorem TendstoFiniteWords.unique {u : ℕ → List α} {w₁ w₂ : ℕ → α}
    (h₁ : TendstoFiniteWords u w₁) (h₂ : TendstoFiniteWords u w₂) : w₁ = w₂ := by
  let v : ℕ → (ℕ → α) := fun _ ↦ w₁
  have ht : Filter.Tendsto
      (fun n ↦ PiNat.dist.dist (prependWord (u n) (v n)) w₁ +
        PiNat.dist.dist (prependWord (u n) (v n)) w₂) Filter.atTop (nhds 0) := by
    simpa using (h₁ v).add (h₂ v)
  have hle : PiNat.dist.dist w₁ w₂ ≤ 0 :=
    ge_of_tendsto' ht fun n ↦ by
      have htri := PiNat.dist_triangle w₁ (prependWord (u n) (v n)) w₂
      rw [PiNat.dist_comm w₁ (prependWord (u n) (v n))] at htri
      exact htri
  exact PiNat.eq_of_dist_eq_zero w₁ w₂ (le_antisymm hle (PiNat.dist_nonneg w₁ w₂))

end PrependAndConvergence

/-! ### 3. Abelianization, Substitutions, and Incidence Matrices -/

section Abelianize

variable {α : Type*} [DecidableEq α]

/-- The integer abelianized (Parikh) vector of `u : List α`, mapping `a ↦ (u.count a : ℤ)`. -/
def abelianize (u : List α) (a : α) : ℤ := (u.count a : ℤ)

theorem abelianize_def (u : List α) (a : α) : abelianize u a = (u.count a : ℤ) := rfl

@[simp, grind =]
theorem abelianize_apply (u : List α) (a : α) : abelianize u a = (u.count a : ℤ) := rfl

@[simp, grind =]
theorem abelianize_nil : abelianize ([] : List α) = 0 := by ext a; simp

@[simp, grind =]
theorem abelianize_append (u v : List α) :
    abelianize (u ++ v) = abelianize u + abelianize v := by ext a; simp [List.count_append]

/-- Abelianization of `[a]` is the standard basis vector `Pi.single a 1`. -/
theorem abelianize_singleton (a : α) : abelianize [a] = Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Abelianization of `a :: u` adds `Pi.single a 1` to `abelianize u`. -/
theorem abelianize_cons (a : α) (u : List α) :
    abelianize (a :: u) = Pi.single a 1 + abelianize u := by
  rw [← List.singleton_append, abelianize_append, abelianize_singleton]

@[simp, grind =]
theorem abelianize_reverse (u : List α) : abelianize u.reverse = abelianize u := by ext a; simp

/-- Every entry of `abelianize u` is nonnegative. -/
theorem abelianize_nonneg (u : List α) (a : α) : 0 ≤ abelianize u a := Nat.cast_nonneg (u.count a)

/-- Bridge from `abelianize` to `List.abelianVector` from `Standardization`. -/
theorem abelianize_eq_abelianVector_cast (u : List α) (a : α) :
    abelianize u a = (u.abelianVector a : ℤ) := by
  rw [abelianize_apply, List.abelianVector_apply]

/-- Over a finite alphabet, the sum of the entries of `abelianize u` equals `(u.length : ℤ)`. -/
theorem sum_abelianize_eq_length [Fintype α] (u : List α) :
    ∑ a : α, abelianize u a = (u.length : ℤ) := by
  have hsum : (∑ a : α, u.abelianVector a) = u.length := by
    rw [← Finsupp.sum_fintype u.abelianVector (fun _ c ↦ c) (fun _ ↦ rfl)]
    exact List.sum_abelianVector_eq_length u
  calc
    ∑ a : α, abelianize u a = ∑ a : α, (u.abelianVector a : ℤ) := by
      simp_rw [abelianize_eq_abelianVector_cast]
    _ = ↑(∑ a : α, u.abelianVector a) := (Nat.cast_sum _ _).symm
    _ = (u.length : ℤ) := congrArg Nat.cast hsum

end Abelianize

section Substitutions

variable {α : Type*}

/-- Extension of a substitution `s : α → List α` to a free-monoid endomorphism on `List α`. -/
def evalSub (s : α → List α) (u : List α) : List α := u.flatMap s

theorem evalSub_def (s : α → List α) (u : List α) : evalSub s u = u.flatMap s := rfl

/-- Iterated substitution action of `p = [s₀, ..., s_{n-1}]` on `u : List α`, evaluating
`(s₀ ∘ ... ∘ s_{n-1})(u)`. -/
def evalSubList (p : List (α → List α)) (u : List α) : List α :=
  p.foldr (fun s acc ↦ evalSub s acc) u

theorem evalSubList_def (p : List (α → List α)) (u : List α) :
    evalSubList p u = p.foldr (fun s acc ↦ evalSub s acc) u := rfl

@[simp, grind =] theorem evalSub_nil (s : α → List α) : evalSub s [] = [] := rfl

@[grind =]
theorem evalSub_singleton (s : α → List α) (a : α) : evalSub s [a] = s a := by simp [evalSub_def]

@[simp, grind =]
theorem evalSub_cons (s : α → List α) (a : α) (u : List α) :
    evalSub s (a :: u) = s a ++ evalSub s u := rfl

@[simp, grind =]
theorem evalSub_append (s : α → List α) (u v : List α) :
    evalSub s (u ++ v) = evalSub s u ++ evalSub s v := List.flatMap_append

@[simp, grind =]
theorem evalSubList_nil (u : List α) : evalSubList ([] : List (α → List α)) u = u := rfl

@[simp, grind =]
theorem evalSubList_cons (s : α → List α) (p : List (α → List α)) (u : List α) :
    evalSubList (s :: p) u = evalSub s (evalSubList p u) := rfl

@[simp, grind =]
theorem evalSubList_append (p q : List (α → List α)) (u : List α) :
    evalSubList (p ++ q) u = evalSubList p (evalSubList q u) := List.foldr_append

/-- Every substitution sequence maps the empty word to the empty word. -/
theorem evalSubList_word_nil (p : List (α → List α)) : evalSubList p [] = [] := by
  induction p with
  | nil => rfl
  | cons s tl ih => simp [ih]

/-- `evalSubList p` distributes over finite-word concatenation `u ++ v`. -/
theorem evalSubList_word_append (p : List (α → List α)) (u v : List α) :
    evalSubList p (u ++ v) = evalSubList p u ++ evalSubList p v := by
  induction p with
  | nil => rfl
  | cons s tl ih => simp [ih]

/-- Substitutions preserve the prefix relation `<+:`. -/
theorem IsPrefix.evalSub {u v : List α} (h : u <+: v) (s : α → List α) :
    evalSub s u <+: evalSub s v := h.flatMap s

/-- Finite substitution sequences preserve the prefix relation `<+:`. -/
theorem IsPrefix.evalSubList {u v : List α} (h : u <+: v) (p : List (α → List α)) :
    evalSubList p u <+: evalSubList p v := by
  induction p with
  | nil => exact h
  | cons s tl ih => exact IsPrefix.evalSub ih s

/-- Substitutions preserve the contiguous factor (infix) relation `<:+:`. -/
theorem IsInfix.evalSub {u v : List α} (h : u <:+: v) (s : α → List α) :
    evalSub s u <:+: evalSub s v := h.flatMap s

/-- Finite substitution sequences preserve the contiguous factor (infix) relation `<:+:`. -/
theorem IsInfix.evalSubList {u v : List α} (h : u <:+: v) (p : List (α → List α)) :
    evalSubList p u <:+: evalSubList p v := by
  induction p with
  | nil => exact h
  | cons s tl ih => exact IsInfix.evalSub ih s

/-- A non-erasing substitution (`∀ a, s a ≠ []`) never decreases word length. -/
theorem length_le_length_evalSub_of_ne_nil {s : α → List α} (hs : ∀ a : α, s a ≠ [])
    (u : List α) : u.length ≤ (evalSub s u).length := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, evalSub_cons, List.length_append]
    have hpos : 0 < (s a).length := List.length_pos_of_ne_nil (hs a)
    omega

/-- Action of a substitution `s : α → List α` on a right-infinite word `w : ℕ → α`. -/
def evalSubInf (s : α → List α) (w : ℕ → α) : ℕ → α :=
  fun k ↦ (evalSub s (List.infPrefix w (k + 1)))[k]?.getD (w 0)

theorem evalSubInf_def (s : α → List α) (w : ℕ → α) :
    evalSubInf s w = fun k ↦ (evalSub s (List.infPrefix w (k + 1)))[k]?.getD (w 0) := rfl

/-- For a non-erasing substitution `s`, `evalSubInf s w k` agrees with index `k` of
`evalSub s (List.infPrefix w n)` whenever `k < (evalSub s (List.infPrefix w n)).length`. -/
theorem evalSubInf_eq_getElem_of_lt {s : α → List α} (hs : ∀ a : α, s a ≠ [])
    (w : ℕ → α) {n k : ℕ} (hk : k < (evalSub s (List.infPrefix w n)).length) :
    evalSubInf s w k = (evalSub s (List.infPrefix w n))[k] := by
  have hk1 : k < (evalSub s (List.infPrefix w (k + 1))).length := by
    have hle := length_le_length_evalSub_of_ne_nil hs (List.infPrefix w (k + 1))
    rw [List.length_infPrefix] at hle; omega
  rw [evalSubInf_def]; dsimp only
  rw [List.getElem?_eq_getElem hk1, Option.getD_some]
  let M := max n (k + 1)
  have hp₁ : evalSub s (List.infPrefix w (k + 1)) <+: evalSub s (List.infPrefix w M) :=
    IsPrefix.evalSub (List.infPrefix_prefix_of_le (Nat.le_max_right n (k + 1))) s
  have hp₂ : evalSub s (List.infPrefix w n) <+: evalSub s (List.infPrefix w M) :=
    IsPrefix.evalSub (List.infPrefix_prefix_of_le (Nat.le_max_left n (k + 1))) s
  exact (isPrefix_getElem hp₁ hk1).trans (isPrefix_getElem hp₂ hk).symm

/-- Under a non-erasing substitution `s`, the prefix of `evalSubInf s w` of length
`(evalSub s (List.infPrefix w m)).length` equals `evalSub s (List.infPrefix w m)`. -/
theorem infPrefix_evalSubInf_length_evalSub {s : α → List α} (hs : ∀ a : α, s a ≠ [])
    (w : ℕ → α) (m : ℕ) :
    List.infPrefix (evalSubInf s w) (evalSub s (List.infPrefix w m)).length =
      evalSub s (List.infPrefix w m) := by
  refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
  rw [List.getElem_infPrefix]
  exact evalSubInf_eq_getElem_of_lt hs w hk₂

/-- Under a non-erasing substitution `s`, the finite words `evalSub s (List.infPrefix w m)`
converge to `evalSubInf s w`. -/
theorem tendstoFiniteWords_evalSub_infPrefix {s : α → List α} (hs : ∀ a : α, s a ≠ [])
    (w : ℕ → α) :
    TendstoFiniteWords (fun m ↦ evalSub s (List.infPrefix w m)) (evalSubInf s w) := by
  refine tendstoFiniteWords_of_forall_infPrefix_isPrefix fun k ↦ ?_
  refine (Filter.eventually_ge_atTop k).mono fun m hm ↦ ?_
  have hlen : k ≤ (evalSub s (List.infPrefix w m)).length := by
    have hle := length_le_length_evalSub_of_ne_nil hs (List.infPrefix w m)
    rw [List.length_infPrefix] at hle; omega
  rw [← infPrefix_evalSubInf_length_evalSub hs w m]
  exact List.infPrefix_prefix_of_le hlen

/-- Under a non-erasing substitution `s`, the factors of `evalSubInf s w` are precisely the
infixes of `evalSub s y` as `y` ranges over the factors of `w`. -/
theorem mem_oneSidedWordFactors_evalSubInf_iff {s : α → List α} (hs : ∀ a : α, s a ≠ [])
    (w : ℕ → α) (u : List α) :
    u ∈ InfiniteWord.oneSidedWordFactors (evalSubInf s w) ↔
      ∃ y ∈ InfiniteWord.oneSidedWordFactors w, u <:+: evalSub s y := by
  constructor
  · intro hu
    obtain ⟨k, hk⟩ := mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mp hu
    have hlen : k ≤ (evalSub s (List.infPrefix w k)).length := by
      have hle := length_le_length_evalSub_of_ne_nil hs (List.infPrefix w k)
      rw [List.length_infPrefix] at hle; omega
    have hpref : List.infPrefix (evalSubInf s w) k <+: evalSub s (List.infPrefix w k) := by
      rw [← infPrefix_evalSubInf_length_evalSub hs w k]
      exact List.infPrefix_prefix_of_le hlen
    exact ⟨List.infPrefix w k, infPrefix_mem_oneSidedWordFactors w k, hk.trans hpref.isInfix⟩
  · rintro ⟨y, hy, huy⟩
    obtain ⟨m, hm⟩ := mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mp hy
    have hinfix : u <:+: evalSub s (List.infPrefix w m) := huy.trans (IsInfix.evalSub hm s)
    rw [← infPrefix_evalSubInf_length_evalSub hs w m] at hinfix
    exact mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mpr ⟨_, hinfix⟩

end Substitutions

section IncidenceMatrices

/-- Incidence matrix `M_s` of a substitution `s : α → List α`, with `(M_s)_{i,j} = (s i).count j`.
-/
def incidenceMatrix {α : Type*} [DecidableEq α] (s : α → List α) : Matrix α α ℤ :=
  Matrix.of fun i j ↦ abelianize (s i) j

theorem incidenceMatrix_def {α : Type*} [DecidableEq α] (s : α → List α) :
    incidenceMatrix s = Matrix.of fun i j ↦ abelianize (s i) j := rfl

@[simp, grind =]
theorem incidenceMatrix_apply {α : Type*} [DecidableEq α] (s : α → List α) (i j : α) :
    incidenceMatrix s i j = abelianize (s i) j := rfl

/-- Incidence matrix `M_p` of a finite substitution sequence `p : List (α → List α)` under
left-to-right composition `s₀ ∘ ... ∘ s_{n-1}`, equal to `M_{s_{n-1}} * ... * M_{s_0}`. -/
def incidenceMatrixList {α : Type*} [Fintype α] [DecidableEq α]
    (p : List (α → List α)) : Matrix α α ℤ :=
  p.foldr (fun s acc ↦ acc * incidenceMatrix s) 1

theorem incidenceMatrixList_def {α : Type*} [Fintype α] [DecidableEq α]
    (p : List (α → List α)) :
    incidenceMatrixList p = p.foldr (fun s acc ↦ acc * incidenceMatrix s) 1 := rfl

@[simp, grind =]
theorem incidenceMatrixList_nil {α : Type*} [Fintype α] [DecidableEq α] :
    incidenceMatrixList ([] : List (α → List α)) = 1 := rfl

@[simp, grind =]
theorem incidenceMatrixList_cons {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → List α) (p : List (α → List α)) :
    incidenceMatrixList (s :: p) = incidenceMatrixList p * incidenceMatrix s := rfl

@[grind =]
theorem incidenceMatrixList_singleton {α : Type*} [Fintype α] [DecidableEq α] (s : α → List α) :
    incidenceMatrixList [s] = incidenceMatrix s := by simp

/-- Anti-homomorphism law `M_{p ++ q} = M_q * M_p` for row-vector incidence matrices. -/
theorem incidenceMatrixList_append {α : Type*} [Fintype α] [DecidableEq α]
    (p q : List (α → List α)) :
    incidenceMatrixList (p ++ q) = incidenceMatrixList q * incidenceMatrixList p := by
  induction p with
  | nil => simp
  | cons s tl ih =>
    rw [List.cons_append, incidenceMatrixList_cons, ih, mul_assoc, ← incidenceMatrixList_cons]

/-- Fundamental row-vector abelianization identity `ab(s(u)) = ab(u) M_s`. -/
theorem abelianize_evalSub {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → List α) (u : List α) :
    abelianize (evalSub s u) = Matrix.vecMul (abelianize u) (incidenceMatrix s) := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [evalSub_cons, abelianize_append, abelianize_cons, Matrix.add_vecMul, ← ih]
    congr 1; ext j
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Iterated row-vector abelianization identity `ab(p(u)) = ab(u) M_p`. -/
theorem abelianize_evalSubList {α : Type*} [Fintype α] [DecidableEq α]
    (p : List (α → List α)) (u : List α) :
    abelianize (evalSubList p u) = Matrix.vecMul (abelianize u) (incidenceMatrixList p) := by
  induction p with
  | nil => simp
  | cons s tl ih =>
    rw [evalSubList_cons, abelianize_evalSub, ih, incidenceMatrixList_cons, Matrix.vecMul_vecMul]

end IncidenceMatrices

/-! ### 4. Arnoux–Rauzy Substitutions, Invertible Incidence Matrices, and Standard Words -/

section ArnouxRauzySubstitutions

/-- The `i`-th Arnoux–Rauzy (episturmian) substitution `σ_i` on `Fin d`, mapping `i ↦ [i]` and
`a ↦ [i, a]` for `a ≠ i`. -/
def arSub {d : ℕ} (i : Fin d) (a : Fin d) : List (Fin d) := if a = i then [i] else [i, a]

theorem arSub_def {d : ℕ} (i a : Fin d) : arSub i a = if a = i then [i] else [i, a] := rfl

/-- The mirror-conjugate (twin) Arnoux–Rauzy substitution `σ̄_i` on `Fin d`, mapping `i ↦ [i]` and
`a ↦ [a, i]` for `a ≠ i`. -/
def arTwinSub {d : ℕ} (i : Fin d) (a : Fin d) : List (Fin d) := if a = i then [i] else [a, i]

theorem arTwinSub_def {d : ℕ} (i a : Fin d) : arTwinSub i a = if a = i then [i] else [a, i] := rfl

/-- The set `AR_d = {σ_i | i : Fin d}` of Arnoux–Rauzy substitutions on `Fin d`. -/
def arSet (d : ℕ) : Set (Fin d → List (Fin d)) := Set.range (arSub (d := d))

theorem arSet_def (d : ℕ) : arSet d = Set.range (arSub (d := d)) := rfl

@[simp, grind =]
theorem mem_arSet_iff {d : ℕ} {s : Fin d → List (Fin d)} :
    s ∈ arSet d ↔ ∃ i : Fin d, arSub i = s := Iff.rfl

@[simp, grind =]
theorem arSub_same {d : ℕ} (i : Fin d) : arSub i i = [i] := by simp [arSub_def]

@[simp, grind =]
theorem arSub_of_ne {d : ℕ} {i a : Fin d} (h : a ≠ i) : arSub i a = [i, a] := by
  simp [arSub_def, h]

@[simp, grind =]
theorem arTwinSub_same {d : ℕ} (i : Fin d) : arTwinSub i i = [i] := by simp [arTwinSub_def]

@[simp, grind =]
theorem arTwinSub_of_ne {d : ℕ} {i a : Fin d} (h : a ≠ i) : arTwinSub i a = [a, i] := by
  simp [arTwinSub_def, h]

/-- Every Arnoux–Rauzy substitution is non-erasing. -/
theorem arSub_ne_nil {d : ℕ} (i a : Fin d) : arSub i a ≠ [] := by
  rw [arSub_def]; split_ifs <;> simp

/-- Every letter `a` appears in its image `arSub i a`. -/
theorem mem_arSub_self {d : ℕ} (i a : Fin d) : a ∈ arSub i a := by
  rw [arSub_def]; split_ifs with h <;> simp [h]

/-- The image of any nonempty word `u` under `arSub i` starts with the letter `i`. -/
theorem head_evalSub_arSub {d : ℕ} (i : Fin d) {u : List (Fin d)} (hu : u ≠ []) :
    ∃ t : List (Fin d), evalSub (arSub i) u = i :: t := by
  rcases u with _ | ⟨a, tl⟩
  · exact absurd rfl hu
  · rw [evalSub_cons, arSub_def]; split_ifs <;> exact ⟨_, rfl⟩

/-- Injectivity of `i ↦ arSub i` on `Fin d`. -/
theorem arSub_injective {d : ℕ} : Function.Injective (arSub (d := d)) := by
  intro i j hij
  by_contra hne
  have happ := congrFun hij j
  rw [arSub_of_ne (Ne.symm hne), arSub_same] at happ
  have hlen := congrArg List.length happ
  simp at hlen

/-- Reversing `evalSub (arSub i) u` yields `evalSub (arTwinSub i) u.reverse`. -/
theorem reverse_evalSub_arSub {d : ℕ} (i : Fin d) (u : List (Fin d)) :
    (evalSub (arSub i) u).reverse = evalSub (arTwinSub i) u.reverse := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    have hrev : (arSub i a).reverse = arTwinSub i a := by by_cases h : a = i <;> simp [h]
    rw [evalSub_cons, List.reverse_append, ih, hrev, List.reverse_cons, evalSub_append,
      evalSub_singleton]

/-- Conjugacy identity `σ_i(u) · i = i · σ̄_i(u)` between `arSub i` and `arTwinSub i`. -/
theorem evalSub_arSub_append_singleton {d : ℕ} (i : Fin d) (u : List (Fin d)) :
    evalSub (arSub i) u ++ [i] = i :: evalSub (arTwinSub i) u := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [evalSub_cons, List.append_assoc, ih, evalSub_cons]
    by_cases h : a = i <;> simp [h]

/-- If `u` is a palindrome, then `evalSub (arSub i) u ++ [i]` is also a palindrome. -/
theorem palindrome_evalSub_arSub_append_singleton {d : ℕ} (i : Fin d) {u : List (Fin d)}
    (hu : u.Palindrome) : (evalSub (arSub i) u ++ [i]).Palindrome := by
  rw [List.Palindrome.iff_reverse_eq] at hu ⊢
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, reverse_evalSub_arSub,
    hu, ← evalSub_arSub_append_singleton]

/-- Explicit integer inverse of `incidenceMatrix (arSub i)`. -/
def arIncidenceInv {d : ℕ} (i : Fin d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ if r = c then 1 else if c = i then -1 else 0

theorem arIncidenceInv_def {d : ℕ} (i : Fin d) :
    arIncidenceInv i = Matrix.of fun r c ↦ if r = c then 1 else if c = i then -1 else 0 := rfl

@[simp, grind =]
theorem arIncidenceInv_apply {d : ℕ} (i r c : Fin d) :
    arIncidenceInv i r c = if r = c then 1 else if c = i then -1 else 0 := rfl

private def arNilpotent {d : ℕ} (i : Fin d) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun r c ↦ if r ≠ i ∧ c = i then 1 else 0

private lemma arNilpotent_sq {d : ℕ} (i : Fin d) : arNilpotent i * arNilpotent i = 0 := by
  ext r c
  simp only [arNilpotent, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = i <;> simp [hk]

private lemma incidenceMatrix_arSub_eq_one_add {d : ℕ} (i : Fin d) :
    incidenceMatrix (arSub i) = 1 + arNilpotent i := by
  ext r c
  rw [incidenceMatrix_apply, abelianize_apply, arSub_def, Matrix.add_apply, Matrix.one_apply,
    arNilpotent, Matrix.of_apply]
  by_cases hri : r = i
  · subst hri
    by_cases hci : r = c
    · subst hci; simp
    · simp [hci, Ne.symm hci]
  · by_cases hrc : r = c
    · subst hrc; simp [hri, Ne.symm hri]
    · by_cases hci : c = i
      · subst hci; simp [hri]
      · simp [hri, hrc, hci, Ne.symm hci]

private lemma arIncidenceInv_eq_one_sub {d : ℕ} (i : Fin d) :
    arIncidenceInv i = 1 - arNilpotent i := by
  ext r c
  rw [arIncidenceInv_apply, Matrix.sub_apply, Matrix.one_apply, arNilpotent, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · by_cases hci : c = i
    · subst hci; simp [hrc]
    · simp [hrc, hci]

/-- Right-inverse identity `M_{σ_i} * M_{σ_i}⁻¹ = 1` in `Matrix (Fin d) (Fin d) ℤ`. -/
theorem incidenceMatrix_arSub_mul_inv {d : ℕ} (i : Fin d) :
    incidenceMatrix (arSub i) * arIncidenceInv i = 1 := by
  rw [incidenceMatrix_arSub_eq_one_add, arIncidenceInv_eq_one_sub, add_mul, one_mul,
    mul_sub, mul_one, arNilpotent_sq, sub_zero, sub_add_cancel]

/-- Left-inverse identity `M_{σ_i}⁻¹ * M_{σ_i} = 1` in `Matrix (Fin d) (Fin d) ℤ`. -/
theorem inv_mul_incidenceMatrix_arSub {d : ℕ} (i : Fin d) :
    arIncidenceInv i * incidenceMatrix (arSub i) = 1 := by
  rw [incidenceMatrix_arSub_eq_one_add, arIncidenceInv_eq_one_sub, sub_mul, one_mul,
    mul_add, mul_one, arNilpotent_sq, add_zero, add_sub_cancel_right]

/-- Bundled element of `GL_d(ℤ)` corresponding to the incidence matrix of `arSub i`. -/
def arIncidenceGL {d : ℕ} (i : Fin d) : Matrix.GeneralLinearGroup (Fin d) ℤ where
  val := incidenceMatrix (arSub i)
  inv := arIncidenceInv i
  val_inv := incidenceMatrix_arSub_mul_inv i
  inv_val := inv_mul_incidenceMatrix_arSub i

@[simp, grind =]
theorem val_arIncidenceGL {d : ℕ} (i : Fin d) :
    (arIncidenceGL i : Matrix (Fin d) (Fin d) ℤ) = incidenceMatrix (arSub i) := rfl

@[simp, grind =]
theorem val_arIncidenceGL_inv {d : ℕ} (i : Fin d) :
    (↑(arIncidenceGL i)⁻¹ : Matrix (Fin d) (Fin d) ℤ) = arIncidenceInv i := rfl

/-- For every finite sequence `p` of Arnoux–Rauzy substitutions, `incidenceMatrixList p` is
invertible over `ℤ`. -/
theorem exists_mul_eq_one_of_forall_mem_arSet {d : ℕ} {p : List (Fin d → List (Fin d))}
    (hp : ∀ s ∈ p, s ∈ arSet d) :
    ∃ M : Matrix (Fin d) (Fin d) ℤ,
      incidenceMatrixList p * M = 1 ∧ M * incidenceMatrixList p = 1 := by
  induction p with
  | nil => exact ⟨1, mul_one 1, one_mul 1⟩
  | cons s tl ih =>
    obtain ⟨M_tl, hR, hL⟩ := ih fun q hq ↦ hp q (List.mem_cons_of_mem s hq)
    obtain ⟨i, rfl⟩ := hp s List.mem_cons_self
    refine ⟨arIncidenceInv i * M_tl, ?_, ?_⟩
    · rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc (incidenceMatrix (arSub i)),
        incidenceMatrix_arSub_mul_inv, one_mul, hR]
    · rw [incidenceMatrixList_cons, mul_assoc, ← mul_assoc M_tl, hL, one_mul,
        inv_mul_incidenceMatrix_arSub]

end ArnouxRauzySubstitutions

/-! ### 5. Directive Sequences and Standard Episturmian / Arnoux–Rauzy Words -/

section DirectiveSequences

/-- An infinite sequence `s : ℕ → (Fin d → List (Fin d))` is an Arnoux–Rauzy directive sequence if
every `s n` belongs to `arSet d` and each substitution `arSub i` (`i : Fin d`) occurs infinitely
often. -/
def IsArDirectiveSeq {d : ℕ} (s : ℕ → (Fin d → List (Fin d))) : Prop :=
  (∀ n : ℕ, s n ∈ arSet d) ∧ ∀ i : Fin d, Set.Infinite {n : ℕ | s n = arSub i}

theorem isArDirectiveSeq_def {d : ℕ} (s : ℕ → (Fin d → List (Fin d))) :
    IsArDirectiveSeq s =
      ((∀ n : ℕ, s n ∈ arSet d) ∧ ∀ i : Fin d, Set.Infinite {n : ℕ | s n = arSub i}) := rfl

@[simp, grind =]
theorem isArDirectiveSeq_iff {d : ℕ} {s : ℕ → (Fin d → List (Fin d))} :
    IsArDirectiveSeq s ↔
      (∀ n : ℕ, s n ∈ arSet d) ∧ ∀ i : Fin d, Set.Infinite {n : ℕ | s n = arSub i} := Iff.rfl

/-- Shifting an Arnoux–Rauzy directive sequence by one step preserves `IsArDirectiveSeq`. -/
theorem IsArDirectiveSeq.shift {d : ℕ} {s : ℕ → (Fin d → List (Fin d))}
    (hs : IsArDirectiveSeq s) : IsArDirectiveSeq (fun n ↦ s (n + 1)) := by
  refine ⟨fun n ↦ hs.1 (n + 1), fun i hfin ↦ ?_⟩
  have hsub : {m : ℕ | s m = arSub i} ⊆
      (fun n : ℕ ↦ n + 1) '' {n : ℕ | s (n + 1) = arSub i} ∪ {0} := by
    rintro (_ | n) hn
    · exact Or.inr rfl
    · exact Or.inl ⟨n, hn, rfl⟩
  exact hs.2 i (((hfin.image (fun n : ℕ ↦ n + 1)).union (Set.finite_singleton 0)).subset hsub)

private lemma mem_evalSubList_singleton_of_forall_mem_arSet {d : ℕ}
    {p : List (Fin d → List (Fin d))} (hp : ∀ σ ∈ p, σ ∈ arSet d) (a : Fin d) :
    a ∈ evalSubList p [a] := by
  induction p with
  | nil => simp
  | cons σ tl ih =>
    obtain ⟨i, rfl⟩ := hp σ List.mem_cons_self
    rw [evalSubList_cons, evalSub_def, List.mem_flatMap]
    exact ⟨a, ih fun τ hτ ↦ hp τ (List.mem_cons_of_mem _ hτ), mem_arSub_self i a⟩

private lemma evalSubList_singleton_ne_nil_of_forall_mem_arSet {d : ℕ}
    {p : List (Fin d → List (Fin d))} (hp : ∀ σ ∈ p, σ ∈ arSet d) (a : Fin d) :
    evalSubList p [a] ≠ [] :=
  List.ne_nil_of_mem (mem_evalSubList_singleton_of_forall_mem_arSet hp a)

/-- If every `s k` lies in `arSet d`, then whenever `m < n` and `s m = arSub i_m`, the word
`evalSubList (List.infPrefix s m) [i_m]` is a prefix of `evalSubList (List.infPrefix s n) [a]` for
every letter `a : Fin d`. -/
theorem evalSubList_infPrefix_isPrefix_of_lt {d : ℕ} {s : ℕ → (Fin d → List (Fin d))}
    (hs : ∀ k : ℕ, s k ∈ arSet d) {m n : ℕ} (hmn : m < n) {i_m : Fin d}
    (hm : s m = arSub i_m) (a : Fin d) :
    evalSubList (List.infPrefix s m) [i_m] <+: evalSubList (List.infPrefix s n) [a] := by
  have hsplit : n = (m + 1) + (n - m - 1) := by omega
  rw [hsplit, List.infPrefix_add, List.infPrefix_succ, List.append_assoc, evalSubList_append,
    evalSubList_append, evalSubList_cons, evalSubList_nil, hm]
  have hmem_slice : ∀ σ ∈ List.infSlice s (m + 1) (n - m - 1), σ ∈ arSet d := by
    intro σ hσ; obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs _
  obtain ⟨t, ht⟩ := head_evalSub_arSub i_m
    (evalSubList_singleton_ne_nil_of_forall_mem_arSet hmem_slice a)
  rw [ht]
  exact IsPrefix.evalSubList ⟨t, rfl⟩ (List.infPrefix s m)

private lemma exists_ne_fin {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : ∃ j : Fin d, j ≠ i := by
  by_cases hi : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; simp [hi] at hv⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

private lemma exists_arSub_length_ge_of_isArDirectiveSeq {d : ℕ} (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (k : ℕ) :
    ∃ (m : ℕ) (i : Fin d), s m = arSub i ∧ k ≤ (evalSubList (List.infPrefix s m) [i]).length := by
  induction k with
  | zero =>
    let i₀ : Fin d := ⟨0, by omega⟩
    obtain ⟨m, hm⟩ := (hs.2 i₀).nonempty
    exact ⟨m, i₀, hm, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, i, hm, hk⟩ := ih
    obtain ⟨j, hji⟩ := exists_ne_fin hd i
    obtain ⟨m', hm'_mem, hm'_gt⟩ := (hs.2 j).exists_gt m
    have hsplit : m' = (m + 1) + (m' - m - 1) := by omega
    have hmem_slice : ∀ σ ∈ List.infSlice s (m + 1) (m' - m - 1), σ ∈ arSet d := by
      intro σ hσ; obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs.1 _
    obtain ⟨u₁, u₂, hu_eq⟩ :=
      List.append_of_mem (mem_evalSubList_singleton_of_forall_mem_arSet hmem_slice j)
    have himg : evalSubList (List.infPrefix s m') [j] =
        evalSubList (List.infPrefix s m) (evalSub (arSub i) u₁) ++
          (evalSubList (List.infPrefix s m) [i] ++
            (evalSubList (List.infPrefix s m) [j] ++
              evalSubList (List.infPrefix s m) (evalSub (arSub i) u₂))) := by
      conv_lhs => rw [hsplit]
      rw [List.infPrefix_add, List.infPrefix_succ, List.append_assoc, evalSubList_append,
        evalSubList_append, evalSubList_cons, evalSubList_nil, hm, hu_eq, evalSub_append,
        evalSub_cons, arSub_of_ne hji,
        show [i, j] ++ evalSub (arSub i) u₂ = [i] ++ ([j] ++ evalSub (arSub i) u₂) from rfl]
      simp only [evalSubList_word_append]
    have hmem_pref : ∀ σ ∈ List.infPrefix s m, σ ∈ arSet d := by
      intro σ hσ; obtain ⟨_, _, rfl⟩ := List.mem_infPrefix.mp hσ; exact hs.1 _
    have hjpos : 0 < (evalSubList (List.infPrefix s m) [j]).length :=
      List.length_pos_of_ne_nil (evalSubList_singleton_ne_nil_of_forall_mem_arSet hmem_pref j)
    refine ⟨m', j, hm'_mem, ?_⟩
    rw [himg]; simp only [List.length_append]; omega

/-- For `2 ≤ d` and any Arnoux–Rauzy directive sequence `s`, the lengths of
`evalSubList (List.infPrefix s n) [a]` tend to `Filter.atTop` for every letter `a : Fin d`. -/
theorem tendsto_length_evalSubList_atTop {d : ℕ} (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (a : Fin d) :
    Filter.Tendsto (fun n ↦ (evalSubList (List.infPrefix s n) [a]).length)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  obtain ⟨m, i, hm, hk⟩ := exists_arSub_length_ge_of_isArDirectiveSeq hd hs k
  refine ⟨m + 1, fun n hn ↦ ?_⟩
  exact hk.trans
    (evalSubList_infPrefix_isPrefix_of_lt hs.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn) hm
      a).length_le

private lemma exists_standardWord_with_prefixes {d : ℕ} (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    ∃ w₀ : ℕ → Fin d,
      (∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀) ∧
      ∀ (m : ℕ) (i_m : Fin d), s m = arSub i_m →
        List.infPrefix w₀ (evalSubList (List.infPrefix s m) [i_m]).length =
          evalSubList (List.infPrefix s m) [i_m] := by
  classical
  let idxOf : ℕ → Fin d := fun m ↦ Classical.choose (hs.1 m)
  have hidx : ∀ m : ℕ, s m = arSub (idxOf m) := fun m ↦ (Classical.choose_spec (hs.1 m)).symm
  let P : ℕ → List (Fin d) := fun m ↦ evalSubList (List.infPrefix s m) [idxOf m]
  have hchain : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → P m₁ <+: P m₂ := by
    intro m₁ m₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact List.prefix_rfl
    · exact evalSubList_infPrefix_isPrefix_of_lt hs.1 hlt (hidx m₁) (idxOf m₂)
  have hex_gt : ∀ k : ℕ, ∃ m : ℕ, k < (P m).length := by
    intro k
    obtain ⟨m, i, hm, hk⟩ := exists_arSub_length_ge_of_isArDirectiveSeq hd hs (k + 1)
    have hi : idxOf m = i := arSub_injective ((hidx m).symm.trans hm)
    exact ⟨m, Nat.lt_of_succ_le (by simpa only [P, hi] using hk)⟩
  let w₀ : ℕ → Fin d :=
    fun k ↦ (P (Classical.choose (hex_gt k)))[k]'(Classical.choose_spec (hex_gt k))
  have hw₀_pref : ∀ m : ℕ, List.infPrefix w₀ (P m).length = P m := by
    intro m
    refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
    rw [List.getElem_infPrefix]
    have hmk : k < (P (Classical.choose (hex_gt k))).length := Classical.choose_spec (hex_gt k)
    rcases le_total m (Classical.choose (hex_gt k)) with hle | hle
    · exact (isPrefix_getElem (hchain hle) hk₂).symm
    · exact isPrefix_getElem (hchain hle) hmk
  refine ⟨w₀, fun a ↦ tendstoFiniteWords_of_forall_infPrefix_isPrefix fun k ↦ ?_,
    fun m i_m hm ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hex_gt k
    refine (Filter.eventually_ge_atTop (m + 1)).mono fun n hn ↦ ?_
    have h₁ : List.infPrefix w₀ k <+: P m := by
      rw [← hw₀_pref m]; exact List.infPrefix_prefix_of_le (Nat.le_of_lt hm)
    exact h₁.trans (evalSubList_infPrefix_isPrefix_of_lt hs.1
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn) (hidx m) a)
  · have hi : idxOf m = i_m := arSub_injective ((hidx m).symm.trans hm)
    simpa only [P, hi] using hw₀_pref m

/-- For `2 ≤ d` and any Arnoux–Rauzy directive sequence `s`, there exists a unique infinite word
`w₀ : ℕ → Fin d` such that for every letter `a : Fin d`, the finite words
`evalSubList (List.infPrefix s n) [a]` converge to `w₀`. -/
theorem existsUnique_standardWord_of_isArDirectiveSeq {d : ℕ} (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    ∃! w₀ : ℕ → Fin d,
      ∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := by
  obtain ⟨w₀, hw₀, _⟩ := exists_standardWord_with_prefixes hd hs
  exact ⟨w₀, hw₀, fun w' hw' ↦ (hw' ⟨0, by omega⟩).unique (hw₀ ⟨0, by omega⟩)⟩

/-- The standard right-infinite word `w₀ : ℕ → Fin d` directed by `s : ℕ → (Fin d → List (Fin d))`.
-/
noncomputable def standardWordOfDirective {d : ℕ} [NeZero d]
    (s : ℕ → (Fin d → List (Fin d))) : ℕ → Fin d := by
  classical
  exact if h : ∃ w₀ : ℕ → Fin d,
      ∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀
    then Classical.choose h else fun _ ↦ 0

/-- For `2 ≤ d` and `IsArDirectiveSeq s`, `evalSubList (List.infPrefix s n) [a]` converges to
`standardWordOfDirective s` for every letter `a : Fin d`. -/
theorem tendstoFiniteWords_standardWordOfDirective {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (a : Fin d) :
    TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a])
      (standardWordOfDirective s) := by
  classical
  obtain ⟨w₀, hw₀, _⟩ := existsUnique_standardWord_of_isArDirectiveSeq hd hs
  have hex : ∃ w : ℕ → Fin d,
      ∀ b : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [b]) w :=
    ⟨w₀, hw₀⟩
  unfold standardWordOfDirective
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex a

/-- Uniqueness characterization of `standardWordOfDirective s`: if the images of even a single
letter `a : Fin d` converge to `w`, then `w = standardWordOfDirective s`. -/
theorem eq_standardWordOfDirective_of_tendstoFiniteWords {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) {a : Fin d} {w : ℕ → Fin d}
    (hw : TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w) :
    w = standardWordOfDirective s :=
  hw.unique (tendstoFiniteWords_standardWordOfDirective hd hs a)

/-- For every `m : ℕ` and `i_m : Fin d` with `s m = arSub i_m`, the finite word
`evalSubList (List.infPrefix s m) [i_m]` is a prefix of `standardWordOfDirective s`. -/
theorem infPrefix_standardWordOfDirective_of_eq_arSub {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) {m : ℕ} {i_m : Fin d}
    (hm : s m = arSub i_m) :
    List.infPrefix (standardWordOfDirective s)
        (evalSubList (List.infPrefix s m) [i_m]).length =
      evalSubList (List.infPrefix s m) [i_m] := by
  obtain ⟨w₀, hw₀_tendsto, hw₀_pref⟩ := exists_standardWord_with_prefixes hd hs
  have heq : w₀ = standardWordOfDirective s :=
    eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (hw₀_tendsto ⟨0, by omega⟩)
  rw [← heq]
  exact hw₀_pref m i_m hm

/-- For every `m : ℕ` and every letter `a : Fin d`, `evalSubList (List.infPrefix s m) [a]` occurs
as a factor of `standardWordOfDirective s`. -/
theorem evalSubList_singleton_mem_oneSidedWordFactors_standardWordOfDirective {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s)
    (m : ℕ) (a : Fin d) :
    evalSubList (List.infPrefix s m) [a] ∈
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  obtain ⟨m', hm'_eq, hm'_gt⟩ := (hs.2 a).exists_gt m
  have hsplit : m' = m + (m' - m) := by omega
  have hmem_slice : ∀ σ ∈ List.infSlice s m (m' - m), σ ∈ arSet d := by
    intro σ hσ; obtain ⟨_, _, rfl⟩ := List.mem_infSlice.mp hσ; exact hs.1 _
  obtain ⟨u₁, u₂, hu⟩ :=
    List.append_of_mem (mem_evalSubList_singleton_of_forall_mem_arSet hmem_slice a)
  have hinfix : evalSubList (List.infPrefix s m) [a] <:+:
      evalSubList (List.infPrefix s m') [a] := by
    conv_rhs => rw [hsplit, List.infPrefix_add, evalSubList_append]
    exact IsInfix.evalSubList ⟨u₁, u₂, by simp [hu]⟩ (List.infPrefix s m)
  have hfac : evalSubList (List.infPrefix s m') [a] ∈
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
    rw [← infPrefix_standardWordOfDirective_of_eq_arSub hd hs hm'_eq]
    exact infPrefix_mem_oneSidedWordFactors (standardWordOfDirective s) _
  exact mem_oneSidedWordFactors_of_infix hinfix hfac

/-- Factor characterization of `standardWordOfDirective s` in terms of any starting letter `a`. -/
theorem mem_oneSidedWordFactors_standardWordOfDirective_iff_letter {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (a : Fin d) (u : List (Fin d)) :
    u ∈ InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) ↔
      ∃ m : ℕ, u <:+: evalSubList (List.infPrefix s m) [a] := by
  constructor
  · intro hu
    have hnt : Nontrivial (Fin d) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    obtain ⟨k, hk⟩ := mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mp hu
    obtain ⟨m, hm⟩ := ((tendstoFiniteWords_iff_forall_infPrefix_isPrefix.mp
      (tendstoFiniteWords_standardWordOfDirective hd hs a)) k).exists
    exact ⟨m, hk.trans hm.isInfix⟩
  · rintro ⟨m, hm⟩
    exact mem_oneSidedWordFactors_of_infix hm
      (evalSubList_singleton_mem_oneSidedWordFactors_standardWordOfDirective hd hs m a)

/-- Factor characterization of `standardWordOfDirective s` via `[⟨0, by omega⟩]`. -/
theorem mem_oneSidedWordFactors_standardWordOfDirective_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (u : List (Fin d)) :
    u ∈ InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) ↔
      ∃ m : ℕ, u <:+: evalSubList (List.infPrefix s m) [⟨0, by omega⟩] :=
  mem_oneSidedWordFactors_standardWordOfDirective_iff_letter hd hs ⟨0, by omega⟩ u

/-- Desubstitution (shift) equation `standardWordOfDirective s =
evalSubInf (s 0) (standardWordOfDirective (fun n ↦ s (n + 1)))`. -/
theorem standardWordOfDirective_eq_evalSubInf_shift {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    standardWordOfDirective s =
      evalSubInf (s 0) (standardWordOfDirective (fun n ↦ s (n + 1))) := by
  symm
  let s' : ℕ → (Fin d → List (Fin d)) := fun n ↦ s (n + 1)
  have hs' : IsArDirectiveSeq s' := hs.shift
  let w' := standardWordOfDirective s'
  let a₀ : Fin d := ⟨0, by omega⟩
  have hs0_ne : ∀ b : Fin d, s 0 b ≠ [] := by
    obtain ⟨i, hi⟩ := hs.1 0; rw [← hi]; exact arSub_ne_nil i
  have hnt : Nontrivial (Fin d) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  refine eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (a := a₀) ?_
  refine tendstoFiniteWords_of_forall_infPrefix_isPrefix fun k ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendstoFiniteWords_iff_forall_infPrefix_isPrefix.mp
      (tendstoFiniteWords_standardWordOfDirective hd hs' a₀)) k)
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hpref_inf : List.infPrefix (evalSubInf (s 0) w') k <+:
      evalSub (s 0) (List.infPrefix w' k) := by
    have hlen : k ≤ (evalSub (s 0) (List.infPrefix w' k)).length := by
      have hle := length_le_length_evalSub_of_ne_nil hs0_ne (List.infPrefix w' k)
      rw [List.length_infPrefix] at hle; omega
    rw [← infPrefix_evalSubInf_length_evalSub hs0_ne w' k]
    exact List.infPrefix_prefix_of_le hlen
  have hstep : List.infPrefix s (m + 1) = s 0 :: List.infPrefix s' m := by
    rw [List.infPrefix_def, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, ← List.infPrefix_def]
  rw [hstep, evalSubList_cons]
  exact hpref_inf.trans (IsPrefix.evalSub (hN m (by omega)) (s 0))

end DirectiveSequences

/-! ### 6. Word Classes, Special Factors, and Subword Complexity -/

section WordClasses

/-- A right-infinite word `w₀ : ℕ → Fin d` is a standard episturmian word if there exists an
Arnoux–Rauzy directive sequence `s` such that `evalSubList (List.infPrefix s n) [a]` converges to
`w₀` for every letter `a : Fin d`. -/
def IsStandardEpisturmianWord {d : ℕ} (w₀ : ℕ → Fin d) : Prop :=
  ∃ s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
    ∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀

theorem isStandardEpisturmianWord_def {d : ℕ} (w₀ : ℕ → Fin d) :
    IsStandardEpisturmianWord w₀ = ∃ s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
      ∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := rfl

@[simp, grind =]
theorem isStandardEpisturmianWord_iff {d : ℕ} {w₀ : ℕ → Fin d} :
    IsStandardEpisturmianWord w₀ ↔ ∃ s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
      ∀ a : Fin d, TendstoFiniteWords (fun n ↦ evalSubList (List.infPrefix s n) [a]) w₀ := Iff.rfl

/-- For `2 ≤ d`, `standardWordOfDirective s` is a standard episturmian word whenever
`IsArDirectiveSeq s`. -/
theorem isStandardEpisturmianWord_standardWordOfDirective {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    IsStandardEpisturmianWord (standardWordOfDirective s) :=
  ⟨s, hs, tendstoFiniteWords_standardWordOfDirective hd hs⟩

/-- A right-infinite word `w : ℕ → Fin d` is an Arnoux–Rauzy episturmian word if it has the same
set of finite factors as some standard episturmian word `w₀`. -/
def IsEpisturmianArWord {d : ℕ} (w : ℕ → Fin d) : Prop :=
  ∃ w₀ : ℕ → Fin d, IsStandardEpisturmianWord w₀ ∧
    InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀

theorem isEpisturmianArWord_def {d : ℕ} (w : ℕ → Fin d) :
    IsEpisturmianArWord w = ∃ w₀ : ℕ → Fin d, IsStandardEpisturmianWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := rfl

@[simp, grind =]
theorem isEpisturmianArWord_iff {d : ℕ} {w : ℕ → Fin d} :
    IsEpisturmianArWord w ↔ ∃ w₀ : ℕ → Fin d, IsStandardEpisturmianWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := Iff.rfl

/-- Every standard episturmian word is an episturmian Arnoux–Rauzy word. -/
theorem IsStandardEpisturmianWord.isEpisturmianArWord {d : ℕ} {w₀ : ℕ → Fin d}
    (hw₀ : IsStandardEpisturmianWord w₀) : IsEpisturmianArWord w₀ := ⟨w₀, hw₀, rfl⟩

/-- A ternary infinite word `w₀ : ℕ → Fin 3` is a standard Arnoux–Rauzy word if it is directed by
an Arnoux–Rauzy directive sequence over `Fin 3`. -/
def IsStandardArnouxRauzyWord (w₀ : ℕ → Fin 3) : Prop := IsStandardEpisturmianWord w₀

theorem isStandardArnouxRauzyWord_def (w₀ : ℕ → Fin 3) :
    IsStandardArnouxRauzyWord w₀ = IsStandardEpisturmianWord w₀ := rfl

@[simp, grind =]
theorem isStandardArnouxRauzyWord_iff {w₀ : ℕ → Fin 3} :
    IsStandardArnouxRauzyWord w₀ ↔ IsStandardEpisturmianWord w₀ := Iff.rfl

/-- A ternary infinite word `w : ℕ → Fin 3` is an Arnoux–Rauzy word if it has the same set of
finite factors as a standard Arnoux–Rauzy word `w₀`. -/
def IsArnouxRauzyWord (w : ℕ → Fin 3) : Prop :=
  ∃ w₀ : ℕ → Fin 3, IsStandardArnouxRauzyWord w₀ ∧
    InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀

theorem isArnouxRauzyWord_def (w : ℕ → Fin 3) :
    IsArnouxRauzyWord w = ∃ w₀ : ℕ → Fin 3, IsStandardArnouxRauzyWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := rfl

@[simp, grind =]
theorem isArnouxRauzyWord_iff {w : ℕ → Fin 3} :
    IsArnouxRauzyWord w ↔ ∃ w₀ : ℕ → Fin 3, IsStandardArnouxRauzyWord w₀ ∧
      InfiniteWord.oneSidedWordFactors w = InfiniteWord.oneSidedWordFactors w₀ := Iff.rfl

/-- Every standard Arnoux–Rauzy word is an Arnoux–Rauzy word. -/
theorem IsStandardArnouxRauzyWord.isArnouxRauzyWord {w₀ : ℕ → Fin 3}
    (hw₀ : IsStandardArnouxRauzyWord w₀) : IsArnouxRauzyWord w₀ := ⟨w₀, hw₀, rfl⟩

/-- A finite word `u` is a right-special factor of `w : ℕ → α` if `u` is a factor of `w` admitting
at least two distinct right single-letter extensions `u ++ [a]` and `u ++ [b]` in `w`. -/
def IsRightSpecialFactor {α : Type*} (w : ℕ → α) (u : List α) : Prop :=
  u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
    u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w ∧
    u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w

theorem isRightSpecialFactor_def {α : Type*} (w : ℕ → α) (u : List α) :
    IsRightSpecialFactor w u = (u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
      u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w ∧
      u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w) := rfl

@[simp, grind =]
theorem isRightSpecialFactor_iff {α : Type*} {w : ℕ → α} {u : List α} :
    IsRightSpecialFactor w u ↔ u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
      u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w ∧
      u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

/-- A finite word `u` is a left-special factor of `w : ℕ → α` if `u` is a factor of `w` admitting
at least two distinct left single-letter extensions `a :: u` and `b :: u` in `w`. -/
def IsLeftSpecialFactor {α : Type*} (w : ℕ → α) (u : List α) : Prop :=
  u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
    (a :: u) ∈ InfiniteWord.oneSidedWordFactors w ∧
    (b :: u) ∈ InfiniteWord.oneSidedWordFactors w

theorem isLeftSpecialFactor_def {α : Type*} (w : ℕ → α) (u : List α) :
    IsLeftSpecialFactor w u = (u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
      (a :: u) ∈ InfiniteWord.oneSidedWordFactors w ∧
      (b :: u) ∈ InfiniteWord.oneSidedWordFactors w) := rfl

@[simp, grind =]
theorem isLeftSpecialFactor_iff {α : Type*} {w : ℕ → α} {u : List α} :
    IsLeftSpecialFactor w u ↔ u ∈ InfiniteWord.oneSidedWordFactors w ∧ ∃ a b : α, a ≠ b ∧
      (a :: u) ∈ InfiniteWord.oneSidedWordFactors w ∧
      (b :: u) ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

/-- When the factor set of `w` is closed under reversal, `u` is right-special in `w` iff
`u.reverse` is left-special in `w`. -/
theorem isRightSpecialFactor_iff_isLeftSpecialFactor_reverse {α : Type*} {w : ℕ → α}
    (hrev : ∀ v ∈ InfiniteWord.oneSidedWordFactors w,
      v.reverse ∈ InfiniteWord.oneSidedWordFactors w) (u : List α) :
    IsRightSpecialFactor w u ↔ IsLeftSpecialFactor w u.reverse := by
  have hmem_rev : ∀ v : List α,
      v ∈ InfiniteWord.oneSidedWordFactors w ↔ v.reverse ∈ InfiniteWord.oneSidedWordFactors w :=
    fun v ↦ ⟨hrev v, fun hv ↦ by simpa only [List.reverse_reverse] using hrev v.reverse hv⟩
  refine ⟨fun ⟨hu, a, b, hab, ha, hb⟩ ↦ ⟨hrev u hu, a, b, hab, ?_, ?_⟩,
    fun ⟨hu_rev, a, b, hab, ha, hb⟩ ↦ ⟨(hmem_rev u).mpr hu_rev, a, b, hab, ?_, ?_⟩⟩
  · simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
      hrev (u ++ [a]) ha
  · simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using
      hrev (u ++ [b]) hb
  · simpa only [List.reverse_cons, List.reverse_reverse] using hrev (a :: u.reverse) ha
  · simpa only [List.reverse_cons, List.reverse_reverse] using hrev (b :: u.reverse) hb

/-- A right-infinite word `w : ℕ → Fin d` is strict episturmian if its language is closed under
word reversal and for every length `n : ℕ` there exists a unique right-special factor of length `n`
which moreover extends on the right by every letter `a : Fin d`. -/
def IsStrictEpisturmianWord {d : ℕ} (w : ℕ → Fin d) : Prop :=
  (∀ u ∈ InfiniteWord.oneSidedWordFactors w, u.reverse ∈ InfiniteWord.oneSidedWordFactors w) ∧
  ∀ n : ℕ, (∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u) ∧
    ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
      IsRightSpecialFactor w u → ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w

theorem isStrictEpisturmianWord_def {d : ℕ} (w : ℕ → Fin d) :
    IsStrictEpisturmianWord w =
      ((∀ u ∈ InfiniteWord.oneSidedWordFactors w, u.reverse ∈ InfiniteWord.oneSidedWordFactors w) ∧
        ∀ n : ℕ, (∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u) ∧
          ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
            IsRightSpecialFactor w u →
              ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w) := rfl

@[simp, grind =]
theorem isStrictEpisturmianWord_iff {d : ℕ} {w : ℕ → Fin d} :
    IsStrictEpisturmianWord w ↔
      (∀ u ∈ InfiniteWord.oneSidedWordFactors w, u.reverse ∈ InfiniteWord.oneSidedWordFactors w) ∧
      ∀ n : ℕ, (∃! u, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ∧ IsRightSpecialFactor w u) ∧
        ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
          IsRightSpecialFactor w u →
            ∀ a : Fin d, u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

private lemma mem_oneSidedLanguageOfLength_iff_factors_and_length {α : Type*} {w : ℕ → α}
    {n : ℕ} {u : List α} :
    u ∈ InfiniteWord.oneSidedLanguageOfLength w n ↔
      u ∈ InfiniteWord.oneSidedWordFactors w ∧ u.length = n := by
  rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, by rw [← hi, InfiniteWord.length_infSlice, hi]⟩,
      by rw [← hi, InfiniteWord.length_infSlice]⟩,
    fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩⟩

/-- Subword complexity step for a strict episturmian word over `Fin d` (`1 ≤ d`):
`oneSidedComplexity w (n + 1) = oneSidedComplexity w n + (d - 1)`. -/
theorem IsStrictEpisturmianWord.oneSidedComplexity_succ {d : ℕ} (hd : 1 ≤ d)
    {w : ℕ → Fin d} (hw : IsStrictEpisturmianWord w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w (n + 1) =
      InfiniteWord.oneSidedComplexity w n + (d - 1) := by
  classical
  have hfin_n := InfiniteWord.oneSidedLanguageOfLength_finite w n
  have hfin_s := InfiniteWord.oneSidedLanguageOfLength_finite w (n + 1)
  set Ln := hfin_n.toFinset
  set Ls := hfin_s.toFinset
  have hmaps : ∀ v ∈ Ls, v.take n ∈ Ln := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]
    exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, rfl⟩
  have hfib_eq : ∀ u ∈ Ln, (Ls.filter (fun v ↦ v.take n = u)).card =
      (Finset.univ.filter
        (fun a : Fin d ↦ u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)).card := by
    intro u hu
    have hu_len : u.length = n :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength (hfin_n.mem_toFinset.mp hu)
    have himg : Ls.filter (fun v ↦ v.take n = u) =
        (Finset.univ.filter
          (fun a : Fin d ↦ u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)).image
          (fun a ↦ u ++ [a]) := by
      ext v
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun ⟨hvLs, htake⟩ ↦ ?_, fun ⟨a, ha, hv_eq⟩ ↦ ?_⟩
      · obtain ⟨hv_fac, hv_len⟩ :=
          mem_oneSidedLanguageOfLength_iff_factors_and_length.mp (hfin_s.mem_toFinset.mp hvLs)
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (v.drop n).length = 1 by simp [hv_len])
        have hv_eq : u ++ [a] = v := by rw [← htake, ← ha, List.take_append_drop]
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hv_eq.symm ▸ hv_fac⟩, hv_eq⟩
      · subst hv_eq
        have ha_fac := (Finset.mem_filter.mp ha).2
        refine ⟨hfin_s.mem_toFinset.mpr (mem_oneSidedLanguageOfLength_iff_factors_and_length.mpr
          ⟨ha_fac, by simp [hu_len]⟩), ?_⟩
        rw [← hu_len, List.take_left]
    rw [himg, Finset.card_image_of_injective]
    intro a b hab
    exact List.singleton_injective (List.append_cancel_left hab)
  obtain ⟨u₀, ⟨hu₀_lang, hu₀_rs⟩, hu₀_uniq⟩ := (hw.2 n).1
  have hu₀_Ln : u₀ ∈ Ln := hfin_n.mem_toFinset.mpr hu₀_lang
  have hu₀_card : (Ls.filter (fun v ↦ v.take n = u₀)).card = d := by
    rw [hfib_eq u₀ hu₀_Ln,
      Finset.filter_true_of_mem (fun a _ ↦ (hw.2 n).2 u₀ hu₀_lang hu₀_rs a),
      Finset.card_univ, Fintype.card_fin]
  have hother_card : ∀ u ∈ Ln.erase u₀, (Ls.filter (fun v ↦ v.take n = u)).card = 1 := by
    intro u hu_er
    obtain ⟨hu_ne, hu_Ln⟩ := Finset.mem_erase.mp hu_er
    rw [hfib_eq u hu_Ln]
    have hu_lang : u ∈ InfiniteWord.oneSidedLanguageOfLength w n := hfin_n.mem_toFinset.mp hu_Ln
    obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hu_lang
    set extSet :=
      Finset.univ.filter (fun a : Fin d ↦ u ++ [a] ∈ InfiniteWord.oneSidedWordFactors w)
    have hpos : 0 < extSet.card := by
      refine Finset.card_pos.mpr ⟨w (i + n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hslice : InfiniteWord.infSlice w i (n + 1) = u ++ [w (i + n)] := by
        rw [InfiniteWord.infSlice_add w i n 1, hi, InfiniteWord.infSlice_one]
      exact (mem_oneSidedLanguageOfLength_iff_factors_and_length.mp
        (InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hslice⟩)).1
    have hle_one : extSet.card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
      have hrs : IsRightSpecialFactor w u :=
        ⟨(mem_oneSidedLanguageOfLength_iff_factors_and_length.mp hu_lang).1,
          a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      exact hu_ne (hu₀_uniq u ⟨hu_lang, hrs⟩)
    omega
  rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def,
    Set.ncard_eq_toFinset_card _ hfin_s, Set.ncard_eq_toFinset_card _ hfin_n]
  change Ls.card = Ln.card + (d - 1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Finset.add_sum_erase _ _ hu₀_Ln, hu₀_card,
    Finset.sum_congr rfl hother_card, Finset.sum_const, Finset.card_erase_of_mem hu₀_Ln,
    smul_eq_mul, mul_one]
  have hLn_pos : 1 ≤ Ln.card := Finset.card_pos.mpr ⟨u₀, hu₀_Ln⟩
  omega

/-- Subword complexity of any strict episturmian word over `Fin d` (`1 ≤ d`) equals
`(d - 1) * n + 1` for every `n : ℕ` (in particular `2 * n + 1` when `d = 3`). -/
theorem IsStrictEpisturmianWord.oneSidedComplexity_eq {d : ℕ} (hd : 1 ≤ d)
    {w : ℕ → Fin d} (hw : IsStrictEpisturmianWord w) (n : ℕ) :
    InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [hw.oneSidedComplexity_succ hd n, ih, Nat.mul_succ]; omega

end WordClasses

/-! ### 7. Letter Frequencies and Concrete Intended-Domain Witnesses -/

section LetterFrequencies

/-- A right-infinite word `w : ℕ → α` has frequency `f : ℝ` for the letter `a : α` if the
empirical proportions `((List.infPrefix w n).count a : ℝ) / (n : ℝ)` converge to `f`. -/
def HasLetterFrequency {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (f : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ)) Filter.atTop (nhds f)

theorem hasLetterFrequency_def {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) (f : ℝ) :
    HasLetterFrequency w a f =
      Filter.Tendsto (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ))
        Filter.atTop (nhds f) := rfl

@[simp, grind =]
theorem hasLetterFrequency_iff {α : Type*} [DecidableEq α] {w : ℕ → α} {a : α} {f : ℝ} :
    HasLetterFrequency w a f ↔
      Filter.Tendsto (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ))
        Filter.atTop (nhds f) := Iff.rfl

/-- A right-infinite word `w : ℕ → α` has letter frequency vector `f : α → ℝ` if every letter `a`
has frequency `f a` in `w`. -/
def HasLetterFrequencies {α : Type*} [DecidableEq α] (w : ℕ → α) (f : α → ℝ) : Prop :=
  ∀ a : α, HasLetterFrequency w a (f a)

theorem hasLetterFrequencies_def {α : Type*} [DecidableEq α] (w : ℕ → α) (f : α → ℝ) :
    HasLetterFrequencies w f = ∀ a : α, HasLetterFrequency w a (f a) := rfl

@[simp, grind =]
theorem hasLetterFrequencies_iff {α : Type*} [DecidableEq α] {w : ℕ → α} {f : α → ℝ} :
    HasLetterFrequencies w f ↔ ∀ a : α, HasLetterFrequency w a (f a) := Iff.rfl

/-- A right-infinite word `w : ℕ → α` admits letter frequencies if it possesses a letter frequency
vector `f : α → ℝ`. -/
def AdmitsLetterFrequencies {α : Type*} [DecidableEq α] (w : ℕ → α) : Prop :=
  ∃ f : α → ℝ, HasLetterFrequencies w f

theorem admitsLetterFrequencies_def {α : Type*} [DecidableEq α] (w : ℕ → α) :
    AdmitsLetterFrequencies w = ∃ f : α → ℝ, HasLetterFrequencies w f := rfl

@[simp, grind =]
theorem admitsLetterFrequencies_iff {α : Type*} [DecidableEq α] {w : ℕ → α} :
    AdmitsLetterFrequencies w ↔ ∃ f : α → ℝ, HasLetterFrequencies w f := Iff.rfl

/-- The vector of letter frequencies `f_w : α → ℝ` of `w : ℕ → α`, defined via `Filter.limUnder`
along `Filter.atTop`. -/
noncomputable def letterFreqVec {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ))

theorem letterFreqVec_def {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) :
    letterFreqVec w a =
      Filter.limUnder Filter.atTop (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ)) := rfl

@[simp, grind =]
theorem letterFreqVec_apply {α : Type*} [DecidableEq α] (w : ℕ → α) (a : α) :
    letterFreqVec w a =
      Filter.limUnder Filter.atTop (fun n : ℕ ↦ ((List.infPrefix w n).count a : ℝ) / (n : ℝ)) := rfl

/-- Uniqueness of the letter frequency vector: `HasLetterFrequencies w f` forces
`f = letterFreqVec w`. -/
theorem HasLetterFrequencies.eq_letterFreqVec {α : Type*} [DecidableEq α]
    {w : ℕ → α} {f : α → ℝ} (hf : HasLetterFrequencies w f) : f = letterFreqVec w := by
  funext a; exact (hf a).limUnder_eq.symm

/-- Whenever `w` admits letter frequencies, `letterFreqVec w` satisfies
`HasLetterFrequencies w (letterFreqVec w)`. -/
theorem AdmitsLetterFrequencies.hasLetterFrequencies_letterFreqVec {α : Type*} [DecidableEq α]
    {w : ℕ → α} (hw : AdmitsLetterFrequencies w) : HasLetterFrequencies w (letterFreqVec w) := by
  rcases hw with ⟨f, hf⟩; rwa [← hf.eq_letterFreqVec]

/-- Every letter frequency is nonnegative. -/
theorem HasLetterFrequency.nonneg {α : Type*} [DecidableEq α]
    {w : ℕ → α} {a : α} {f : ℝ} (hf : HasLetterFrequency w a f) : 0 ≤ f :=
  ge_of_tendsto' hf fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every letter frequency is at most `1`. -/
theorem HasLetterFrequency.le_one {α : Type*} [DecidableEq α]
    {w : ℕ → α} {a : α} {f : ℝ} (hf : HasLetterFrequency w a f) : f ≤ 1 := by
  refine le_of_tendsto' hf fun n ↦ ?_
  have hcnt : (List.infPrefix w n).count a ≤ n := by
    simpa only [List.length_infPrefix] using @List.count_le_length _ _ a (List.infPrefix w n)
  exact div_le_one_of_le₀ (by exact_mod_cast hcnt) (Nat.cast_nonneg n)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {g : ι → ℕ → ℝ} {c : ι → ℝ}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, g i n) Filter.atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Over a finite alphabet, the entries of any letter frequency vector sum to `1`. -/
theorem HasLetterFrequencies.sum_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ → α} {f : α → ℝ} (hf : HasLetterFrequencies w f) : ∑ a : α, f a = 1 := by
  have hsum_tendsto := tendsto_finset_sum_real Finset.univ (fun a _ ↦ hf a)
  have hcongr : (fun n : ℕ ↦ ∑ a : α, ((List.infPrefix w n).count a : ℝ) / (n : ℝ))
      =ᶠ[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    dsimp only
    rw [← Finset.sum_div]
    have hab := sum_abelianize_eq_length (List.infPrefix w n)
    rw [List.length_infPrefix] at hab
    have hcast : (∑ a : α, ((List.infPrefix w n).count a : ℝ)) = (n : ℝ) := by
      have hab_real : ((∑ a : α, abelianize (List.infPrefix w n) a : ℤ) : ℝ) = ((n : ℤ) : ℝ) :=
        congrArg Int.cast hab
      simpa only [abelianize_apply, Int.cast_sum, Int.cast_natCast] using hab_real
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast, div_self hn0]
  exact tendsto_nhds_unique hsum_tendsto (tendsto_const_nhds.congr' hcongr.symm)

end LetterFrequencies

section CyclicWitness

/-- Periodic directive sequence `n ↦ arSub (n mod d)` cycling through all `d` Arnoux–Rauzy
substitutions (generating the Tribonacci-type standard episturmian word for `d = 3`). -/
def cyclicArDirective (d : ℕ) [NeZero d] (n : ℕ) : Fin d → List (Fin d) :=
  arSub ⟨n % d, Nat.mod_lt n (NeZero.pos d)⟩

theorem cyclicArDirective_def (d : ℕ) [NeZero d] (n : ℕ) :
    cyclicArDirective d n = arSub ⟨n % d, Nat.mod_lt n (NeZero.pos d)⟩ := rfl

/-- `cyclicArDirective d` is a valid Arnoux–Rauzy directive sequence for every nonzero `d`. -/
theorem isArDirectiveSeq_cyclicArDirective (d : ℕ) [NeZero d] :
    IsArDirectiveSeq (cyclicArDirective d) := by
  have hd_pos : 0 < d := NeZero.pos d
  refine ⟨fun n ↦ ⟨⟨n % d, Nat.mod_lt n hd_pos⟩, rfl⟩, fun i ↦ ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ i.val + k * d) ?_ ?_
  · intro k₁ k₂ heq
    exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel heq)
  · intro k
    change cyclicArDirective d (i.val + k * d) = arSub i
    rw [cyclicArDirective_def]
    congr 1; ext
    simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Non-vacuity witness: for `2 ≤ d`, `standardWordOfDirective (cyclicArDirective d)` is a
standard episturmian word. -/
theorem isStandardEpisturmianWord_cyclic {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    IsStandardEpisturmianWord (standardWordOfDirective (cyclicArDirective d)) :=
  isStandardEpisturmianWord_standardWordOfDirective hd (isArDirectiveSeq_cyclicArDirective d)

/-- Non-vacuity witness: `standardWordOfDirective (cyclicArDirective 3)` is an Arnoux–Rauzy word. -/
theorem isArnouxRauzyWord_cyclic :
    IsArnouxRauzyWord (standardWordOfDirective (cyclicArDirective 3)) :=
  IsStandardArnouxRauzyWord.isArnouxRauzyWord
    (isStandardEpisturmianWord_cyclic (d := 3) (by decide))

end CyclicWitness

end Papers.arxiv_2102_02497
end
