module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.Uniqueness

/-!
# Classification Algorithm Definitions and Basic API

Computable implementation and structural API lemmas for the §7 table-ideal classification
algorithm (`arXiv:2109.11417v1`) over arbitrary `[DecidableEq σ]` and `[CommSemiring K]` under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».expFunToFinsupp`, `Papers.«arxiv-2109.11417».expIdeal`,
  `Papers.«arxiv-2109.11417».minimalizeOn`: exponent restriction, ideal span, and minimalization.
- `Papers.«arxiv-2109.11417».reachComp`, `Papers.«arxiv-2109.11417».splitComps`: computable
  connected components of `S(I)`.
- `Papers.«arxiv-2109.11417».findConstrainedOrder`,
  `Papers.«arxiv-2109.11417».buildAndValidateTable`,
  `Papers.«arxiv-2109.11417».classifyCompOn`, `Papers.«arxiv-2109.11417».classifyProperComps`,
  `Papers.«arxiv-2109.11417».isTableIdealOn`:
  Step 1 inductive constrained-variable ordering, Step 2–3 matrix construction & validation,
  and componentwise classification.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §5.1 Claim 5.1 (L1209–1211) and §7 Algorithm (L1263–1272).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Computable exponent functions, minimalization, and ideals -/

section ExpOrder
variable {σ : Type*}

/-- Boolean coordinatewise `≤` on variables in `V`. -/
@[expose] def expLeOn (V : List σ) (α β : σ → ℕ) : Bool :=
  V.all (fun v ↦ decide (α v ≤ β v))

lemma expLeOn_eq_true_iff {V : List σ} {α β : σ → ℕ} :
    expLeOn V α β = true ↔ ∀ v ∈ V, α v ≤ β v := by
  simp [expLeOn]

/-- Boolean coordinatewise equality on variables in `V`. -/
@[expose] def expEqOn (V : List σ) (α β : σ → ℕ) : Bool :=
  expLeOn V α β && expLeOn V β α

lemma expEqOn_eq_true_iff {V : List σ} {α β : σ → ℕ} :
    expEqOn V α β = true ↔ ∀ v ∈ V, α v = β v := by
  simp only [expEqOn, Bool.and_eq_true, expLeOn_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ v hv ↦ le_antisymm (h1 v hv) (h2 v hv),
    fun h ↦ ⟨fun v hv ↦ (h v hv).le, fun v hv ↦ (h v hv).ge⟩⟩

lemma expEqOn_self (V : List σ) (α : σ → ℕ) : expEqOn V α α = true :=
  expEqOn_eq_true_iff.mpr fun _ _ ↦ rfl

lemma expEqOn_symm {V : List σ} {α β : σ → ℕ} (h : expEqOn V α β = true) :
    expEqOn V β α = true :=
  expEqOn_eq_true_iff.mpr fun v hv ↦ (expEqOn_eq_true_iff.mp h v hv).symm

lemma expEqOn_trans {V : List σ} {α β γ : σ → ℕ} (h1 : expEqOn V α β = true)
    (h2 : expEqOn V β γ = true) : expEqOn V α γ = true :=
  expEqOn_eq_true_iff.mpr fun v hv ↦
    (expEqOn_eq_true_iff.mp h1 v hv).trans (expEqOn_eq_true_iff.mp h2 v hv)

/-- Deduplicate `xs : List (σ → ℕ)` up to coordinatewise equality on `V`. -/
@[expose] def dedupExpOn (V : List σ) : List (σ → ℕ) → List (σ → ℕ)
  | [] => []
  | a :: xs =>
    let rest := dedupExpOn V xs
    if rest.any (expEqOn V a) then rest else a :: rest

lemma mem_dedupExpOn_imp_mem {V : List σ} {xs : List (σ → ℕ)} {α : σ → ℕ}
    (h : α ∈ dedupExpOn V xs) : α ∈ xs := by
  induction xs with
  | nil => exact absurd h (by simp [dedupExpOn])
  | cons a xs' ih =>
    dsimp only [dedupExpOn] at h
    split_ifs at h
    · exact List.mem_cons_of_mem a (ih h)
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

lemma exists_expEqOn_dedupExpOn {V : List σ} {xs : List (σ → ℕ)} {α : σ → ℕ} (h : α ∈ xs) :
    ∃ β ∈ dedupExpOn V xs, expEqOn V β α = true := by
  induction xs with
  | nil => cases h
  | cons a xs' ih =>
    dsimp only [dedupExpOn]
    rcases List.mem_cons.mp h with rfl | h'
    · by_cases hany : (dedupExpOn V xs').any (expEqOn V α) = true
      · rw [ite_eq_left hany]; obtain ⟨β, hβ, heq⟩ := List.any_eq_true.mp hany
        exact ⟨β, hβ, expEqOn_symm heq⟩
      · rw [ite_eq_right hany]; exact ⟨α, List.mem_cons_self, expEqOn_self V α⟩
    · obtain ⟨β, hβ, heq⟩ := ih h'
      split_ifs
      · exact ⟨β, hβ, heq⟩
      · exact ⟨β, List.mem_cons_of_mem a hβ, heq⟩

lemma dedupExpOn_pairwise {V : List σ} (xs : List (σ → ℕ)) :
    (dedupExpOn V xs).Pairwise (fun α β ↦ expEqOn V α β = false) := by
  induction xs with
  | nil => simp [dedupExpOn]
  | cons a xs' ih =>
    dsimp only [dedupExpOn]
    split_ifs with hany
    · exact ih
    · rw [List.pairwise_cons]
      exact ⟨fun b hb ↦ Bool.eq_false_iff.mpr fun heq ↦ hany (List.any_eq_true.mpr ⟨b, hb, heq⟩),
        ih⟩

private lemma list_exists_min_nat {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α), xs ≠ [] → ∃ a ∈ xs, ∀ b ∈ xs, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun b hb ↦ (List.mem_singleton.mp hb ▸ le_rfl)⟩
  | a :: x :: xs, _ => by
    obtain ⟨m, hm, hmin⟩ := list_exists_min_nat f (x :: xs) (List.cons_ne_nil _ _)
    by_cases ham : f a ≤ f m
    · exact ⟨a, List.mem_cons_self, fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ le_rfl)
        fun hb' ↦ ham.trans (hmin b hb')⟩
    · exact ⟨m, List.mem_cons_of_mem a hm, fun b hb ↦ (List.mem_cons.mp hb).elim
        (fun heq ↦ heq ▸ Nat.le_of_not_ge ham) fun hb' ↦ hmin b hb'⟩

end ExpOrder

section ExponentsAndMinimalization
variable {σ : Type*} [DecidableEq σ]

/-- Restrict an exponent function `α : σ → ℕ` to variables in `V : List σ`. -/
@[expose] def restrictOn (V : List σ) (α : σ → ℕ) : σ → ℕ :=
  fun v ↦ if v ∈ V then α v else 0

lemma restrictOn_apply (V : List σ) (α : σ → ℕ) (v : σ) :
    restrictOn V α v = if v ∈ V then α v else 0 := by rfl

lemma restrictOn_eq_zero_of_notMem {V : List σ} {α : σ → ℕ} {v : σ} (hv : v ∉ V) :
    restrictOn V α v = 0 := ite_eq_right hv

/-- Computable minimalization of exponent list `B` restricted to variables in `V`. -/
@[expose] def minimalizeOn (V : List σ) (B : List (σ → ℕ)) : List (σ → ℕ) :=
  let D := dedupExpOn V (B.map (restrictOn V))
  D.filter (fun α ↦ !(D.any (fun β ↦ expLeOn V β α && !(expEqOn V β α))))

lemma minimalizeOn_restrict {V : List σ} {B : List (σ → ℕ)} {α : σ → ℕ}
    (h : α ∈ minimalizeOn V B) : ∃ α₀ ∈ B, α = restrictOn V α₀ := by
  dsimp only [minimalizeOn] at h
  have hmem := mem_dedupExpOn_imp_mem (List.mem_filter.mp h).1
  obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hmem
  exact ⟨α₀, hα₀, rfl⟩

lemma minimalizeOn_not_mem_zero {V : List σ} {B : List (σ → ℕ)} {α : σ → ℕ}
    (h : α ∈ minimalizeOn V B) {v : σ} (hv : v ∉ V) : α v = 0 := by
  obtain ⟨_, _, rfl⟩ := minimalizeOn_restrict h
  exact restrictOn_eq_zero_of_notMem hv

lemma minimalizeOn_nodup_expEqOn {V : List σ} {B : List (σ → ℕ)} :
    (minimalizeOn V B).Pairwise (fun α β ↦ expEqOn V α β = false) :=
  (dedupExpOn_pairwise (B.map (restrictOn V))).filter _

lemma minimalizeOn_not_le_of_ne {V : List σ} {B : List (σ → ℕ)} {α β : σ → ℕ}
    (hα : α ∈ minimalizeOn V B) (hβ : β ∈ minimalizeOn V B) (hne : α ≠ β) :
    ¬ (expLeOn V β α = true) := by
  intro hle
  have heqf : expEqOn V β α = false := by
    have _ : Std.Symm (fun x y : σ → ℕ ↦ expEqOn V x y = false) :=
      ⟨fun x y h ↦ Bool.eq_false_iff.mpr fun h' ↦ Bool.eq_false_iff.mp h (expEqOn_symm h')⟩
    exact minimalizeOn_nodup_expEqOn.forall hβ hα hne.symm
  have hαn := (List.mem_filter.mp hα).2
  have hβD := (List.mem_filter.mp hβ).1
  simp only [Bool.not_eq_true'] at hαn
  have hany : (dedupExpOn V (B.map (restrictOn V))).any
      (fun γ ↦ expLeOn V γ α && !(expEqOn V γ α)) = true :=
    List.any_eq_true.mpr ⟨β, hβD, by simp [hle, heqf]⟩
  rw [hany] at hαn; exact Bool.false_ne_true hαn.symm

/-- Noncomputable conversion of an exponent function `α : σ → ℕ` (supported on `V`) to `σ →₀ ℕ`.
-/
noncomputable def expFunToFinsupp (V : List σ) (α : σ → ℕ) : σ →₀ ℕ :=
  Finsupp.onFinset V.toFinset (restrictOn V α) fun v hv ↦
    List.mem_toFinset.mpr (by by_contra hnot; exact hv (restrictOn_eq_zero_of_notMem hnot))

@[simp, grind =] lemma expFunToFinsupp_apply (V : List σ) (α : σ → ℕ) (v : σ) :
    expFunToFinsupp V α v = if v ∈ V then α v else 0 := by rfl

lemma expFunToFinsupp_apply_of_mem {V : List σ} (α : σ → ℕ) {v : σ} (hv : v ∈ V) :
    expFunToFinsupp V α v = α v := by simp [hv]

lemma expFunToFinsupp_apply_of_notMem {V : List σ} (α : σ → ℕ) {v : σ} (hv : v ∉ V) :
    expFunToFinsupp V α v = 0 := by simp [hv]

lemma expFunToFinsupp_restrictOn (V : List σ) (α : σ → ℕ) :
    expFunToFinsupp V (restrictOn V α) = expFunToFinsupp V α :=
  Finsupp.ext fun v ↦ by by_cases hv : v ∈ V <;> simp [restrictOn, hv]

lemma expFunToFinsupp_le_iff {V : List σ} {α β : σ → ℕ} :
    expFunToFinsupp V α ≤ expFunToFinsupp V β ↔ expLeOn V α β = true := by
  rw [expLeOn_eq_true_iff]
  refine ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ V <;> simp [hv, h]

lemma expFunToFinsupp_eq_iff {V : List σ} {α β : σ → ℕ} :
    expFunToFinsupp V α = expFunToFinsupp V β ↔ expEqOn V α β = true := by
  rw [expEqOn_eq_true_iff, Finsupp.ext_iff]
  refine ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ V <;> simp [hv, h]

lemma support_expFunToFinsupp_subset (V : List σ) (α : σ → ℕ) :
    (expFunToFinsupp V α).support ⊆ V.toFinset :=
  fun _ hv ↦ List.mem_toFinset.mpr (by
    by_contra hnot; exact Finsupp.mem_support_iff.mp hv (expFunToFinsupp_apply_of_notMem α hnot))

lemma mem_support_expFunToFinsupp_iff {V : List σ} {α : σ → ℕ} {v : σ} :
    v ∈ (expFunToFinsupp V α).support ↔ v ∈ V ∧ 0 < α v := by
  rw [Finsupp.mem_support_iff, expFunToFinsupp_apply]
  by_cases hv : v ∈ V
  · simp [hv, Nat.pos_iff_ne_zero]
  · simp [hv]

/-- Monomial ideal in `MvPolynomial σ K` generated by exponent list `B` restricted to `V`. -/
noncomputable def expIdeal (V : List σ) (K : Type*) [CommSemiring K] (B : List (σ → ℕ)) :
    Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : K)) ''
    (expFunToFinsupp V '' {α : σ → ℕ | α ∈ B}))

lemma expIdeal_def (V : List σ) (K : Type*) [CommSemiring K] (B : List (σ → ℕ)) :
    expIdeal V K B = Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : K)) ''
      (expFunToFinsupp V '' {α : σ → ℕ | α ∈ B})) := by rfl

theorem isMonomialIdeal_expIdeal (V : List σ) (K : Type*) [CommSemiring K] (B : List (σ → ℕ)) :
    IsMonomialIdeal (expIdeal V K B) :=
  isMonomialIdeal_span_monomial_image _

lemma mem_monomialUpperSet_expIdeal_iff {V : List σ} {K : Type*} [CommSemiring K] [Nontrivial K]
    {B : List (σ → ℕ)} {γ : σ →₀ ℕ} :
    γ ∈ monomialUpperSet (expIdeal V K B) ↔ ∃ α ∈ B, expFunToFinsupp V α ≤ γ := by
  classical
  rw [mem_monomialUpperSet_iff, expIdeal_def, mem_ideal_span_monomial_image,
    support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨α, hα, rfl⟩, hle⟩ ↦ ⟨α, hα, hle⟩, fun ⟨α, hα, hle⟩ ↦ ⟨_, ⟨α, hα, rfl⟩, hle⟩⟩

lemma expIdeal_minimalizeOn_eq (V : List σ) (K : Type*) [CommSemiring K] (B : List (σ → ℕ)) :
    expIdeal V K (minimalizeOn V B) = expIdeal V K B := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    obtain ⟨α₀, hα₀, rfl⟩ := minimalizeOn_restrict hα
    rw [expFunToFinsupp_restrictOn]
    exact Ideal.subset_span ⟨_, ⟨α₀, hα₀, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨α₀, hα₀, rfl⟩, rfl⟩
    let D := dedupExpOn V (B.map (restrictOn V))
    let S := D.filter (fun β ↦ expLeOn V β α₀)
    have hSne : S ≠ [] := by
      obtain ⟨β, hβD, heq⟩ := exists_expEqOn_dedupExpOn (V := V)
        (List.mem_map.mpr ⟨α₀, hα₀, rfl⟩)
      have hβS : β ∈ S := List.mem_filter.mpr ⟨hβD, expLeOn_eq_true_iff.mpr fun v hv ↦ by
        simpa [restrictOn, hv] using (expEqOn_eq_true_iff.mp heq v hv).le⟩
      exact List.ne_nil_of_mem hβS
    obtain ⟨β, hβS, hβmin⟩ := list_exists_min_nat (fun β ↦ (V.map β).sum) S hSne
    obtain ⟨hβD, hβle⟩ := List.mem_filter.mp hβS
    have hmin_mem : β ∈ minimalizeOn V B := by
      refine List.mem_filter.mpr ⟨hβD, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hany
      obtain ⟨γ, hγD, hγand⟩ := List.any_eq_true.mp hany
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hγand
      obtain ⟨hγle, hγne⟩ := hγand
      have hγle' : expLeOn V γ α₀ = true := expLeOn_eq_true_iff.mpr fun v hv ↦
        (expLeOn_eq_true_iff.mp hγle v hv).trans (expLeOn_eq_true_iff.mp hβle v hv)
      have hsum_le : (V.map β).sum ≤ (V.map γ).sum :=
        hβmin γ (List.mem_filter.mpr ⟨hγD, hγle'⟩)
      have hadd : (V.map fun v ↦ β v - γ v).sum + (V.map γ).sum = (V.map β).sum := by
        have hW : ∀ (W : List σ), (∀ w ∈ W, γ w ≤ β w) →
            (W.map fun v ↦ β v - γ v).sum + (W.map γ).sum = (W.map β).sum := fun W hleW ↦ by
          induction W with
          | nil => simp
          | cons v vs ih =>
            have hv := hleW v List.mem_cons_self
            have ih' := ih fun w hw ↦ hleW w (List.mem_cons_of_mem v hw)
            simp only [List.map_cons, List.sum_cons]; omega
        exact hW V (expLeOn_eq_true_iff.mp hγle)
      have hsum_eq : (V.map fun v ↦ β v - γ v).sum = 0 := by omega
      have hge : expLeOn V β γ = true := expLeOn_eq_true_iff.mpr fun v hv ↦ by
        have hzero : β v - γ v = 0 := Nat.eq_zero_of_le_zero
          (hsum_eq ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩))
        omega
      have heq : expEqOn V γ β = true := by simp [expEqOn, hγle, hge]
      rw [heq] at hγne; exact Bool.false_ne_true hγne.symm
    exact monomial_one_mem_of_le (expFunToFinsupp_le_iff.mpr hβle)
      (Ideal.subset_span ⟨_, ⟨β, hmin_mem, rfl⟩, rfl⟩)

lemma minimalMonomialExponents_expIdeal_minimalizeOn {V : List σ} {K : Type*} [CommSemiring K]
    [Nontrivial K] {B : List (σ → ℕ)} :
    minimalMonomialExponents (expIdeal V K B) =
      expFunToFinsupp V '' {α : σ → ℕ | α ∈ minimalizeOn V B} := by
  rw [← expIdeal_minimalizeOn_eq V K B]
  ext δ; simp only [mem_minimalMonomialExponents_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hδmem, hδmin⟩
    obtain ⟨α, hα, hαle⟩ := mem_monomialUpperSet_expIdeal_iff.mp hδmem
    exact ⟨α, hα, le_antisymm hαle (hδmin (mem_monomialUpperSet_expIdeal_iff.mpr
      ⟨α, hα, le_rfl⟩) hαle)⟩
  · rintro ⟨α, hα, rfl⟩
    refine ⟨mem_monomialUpperSet_expIdeal_iff.mpr ⟨α, hα, le_rfl⟩, fun γ hγ hγα ↦ ?_⟩
    obtain ⟨β, hβ, hβle⟩ := mem_monomialUpperSet_expIdeal_iff.mp hγ
    by_cases hβα : β = α
    · subst hβα; exact hβle
    · exact absurd (expFunToFinsupp_le_iff.mp (hβle.trans hγα))
        (minimalizeOn_not_le_of_ne hα hβ (Ne.symm hβα))

end ExponentsAndMinimalization

/-! ### 2. Computable §7 algorithm (connected components, Steps 1–3) -/

section ComputableAlgorithm
variable {σ : Type*} [DecidableEq σ]

/-- Sum of `f i` over `Fin k` computed via `List.finRange`. -/
@[expose] def sumFin (k : ℕ) (f : Fin k → ℕ) : ℕ :=
  ((List.finRange k).map f).sum

lemma sumFin_eq (k : ℕ) (f : Fin k → ℕ) : sumFin k f = ∑ i : Fin k, f i := by
  rw [sumFin, Finset.sum_eq_multiset_sum]; rfl

/-- Sum of `f i` over `{i : Fin k | p i}` computed via `List.finRange`. -/
@[expose] def sumFinFilter (k : ℕ) (p : Fin k → Bool) (f : Fin k → ℕ) : ℕ :=
  (((List.finRange k).filter p).map f).sum

lemma sumFinFilter_eq (k : ℕ) (p : Fin k → Bool) (f : Fin k → ℕ) :
    sumFinFilter k p f = ∑ i : Fin k with p i = true, f i := by
  rw [sumFinFilter, Finset.sum_eq_multiset_sum]
  congr 1

/-- Universal Boolean check over `Fin k`. -/
@[expose] def allFin (k : ℕ) (p : Fin k → Bool) : Bool :=
  (List.finRange k).all p

lemma allFin_eq_true_iff {k : ℕ} {p : Fin k → Bool} :
    allFin k p = true ↔ ∀ i : Fin k, p i = true := by
  simp [allFin, List.mem_finRange]

/-- Existential Boolean check over `Fin k`. -/
@[expose] def anyFin (k : ℕ) (p : Fin k → Bool) : Bool :=
  (List.finRange k).any p

lemma anyFin_eq_true_iff {k : ℕ} {p : Fin k → Bool} :
    anyFin k p = true ↔ ∃ i : Fin k, p i = true := by
  simp [anyFin, List.mem_finRange]

/-- Support cardinality of `α` restricted to `C : List σ`. -/
@[expose] def suppCardOn (C : List σ) (α : σ → ℕ) : ℕ :=
  (C.filter (fun v ↦ decide (0 < α v))).length

/-- Check whether `B` contains a unit generator (all exponents zero on `V`). -/
@[expose] def hasUnitGen (V : List σ) (B : List (σ → ℕ)) : Bool :=
  B.any (fun α ↦ V.all (fun v ↦ decide (α v = 0)))

/-- Check whether `α` is a pure power of `v` among variables `V`. -/
@[expose] def isPurePowerOfOn (V : List σ) (v : σ) (α : σ → ℕ) : Bool :=
  decide (0 < α v) && V.all (fun w ↦ decide (w = v ∨ α w = 0))

/-- Check whether `B` contains a pure power for every variable in `V`. -/
@[expose] def hasAllPurePowers (V : List σ) (B : List (σ → ℕ)) : Bool :=
  V.all (fun v ↦ B.any (isPurePowerOfOn V v))

/-- Minimum pure-power exponent of `v` in `B` (`0` if none exists). -/
@[expose] def purePowerDegOn (V : List σ) (B : List (σ → ℕ)) (v : σ) : ℕ :=
  match B.filter (isPurePowerOfOn V v) with
  | [] => 0
  | a :: rest => rest.foldl (fun m α ↦ min m (α v)) (a v)

/-- Adjacency predicate in the 1-skeleton of `S(I)` from exponent list `B`. -/
@[expose] def adjOn (B : List (σ → ℕ)) (u v : σ) : Bool :=
  decide (u ≠ v) && B.any (fun α ↦ decide (0 < α u ∧ 0 < α v))

/-- One BFS expansion step on `V` along `adjOn B`. -/
@[expose] def bfsStep (V : List σ) (B : List (σ → ℕ)) (S : List σ) : List σ :=
  V.filter (fun w ↦ decide (w ∈ S) || S.any (fun u ↦ adjOn B u w))

/-- Connected component of `v₀` in `V` computed by `V.length` BFS steps. -/
@[expose] def reachComp (V : List σ) (B : List (σ → ℕ)) (v₀ : σ) : List σ :=
  (bfsStep V B)^[V.length] [v₀]

/-- Partition `rest ⊆ V` into connected components of `adjOn B` on `V` bounded by `fuel`. -/
@[expose] def splitCompsAux (V : List σ) (B : List (σ → ℕ)) : ℕ → List σ → List (List σ)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, v :: rest =>
    let C := reachComp V B v
    let rem := rest.filter (fun w ↦ !(decide (w ∈ C)))
    C :: splitCompsAux V B fuel rem

/-- Connected components of `V` under `adjOn B`. -/
@[expose] def splitComps (V : List σ) (B : List (σ → ℕ)) : List (List σ) :=
  splitCompsAux V B V.length V

/-- Possible first variables `F(B)` on variable set `C`. -/
@[expose] def possibleFirstVarsOn (C : List σ) (B : List (σ → ℕ)) : List σ :=
  let nonPure := B.filter (fun α ↦ decide (1 < suppCardOn C α))
  match nonPure with
  | [] => []
  | a :: rest => C.filter (fun v ↦ rest.all (fun α ↦ decide (α v = a v)))

/-- Unique strict minimizer of `purePowerDegOn C B` on `F`. -/
@[expose] def uniqueMinPurePowerOn (C : List σ) (B : List (σ → ℕ)) (F : List σ) : Option σ :=
  match F with
  | [] => none
  | v₀ :: vs =>
    let dmin := vs.foldl (fun m v ↦ min m (purePowerDegOn C B v)) (purePowerDegOn C B v₀)
    match F.filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) with
    | [xstar] => some xstar
    | _ => none

/-- Single-step constrained variable selection: pick unique `x* ∈ F(B)` minimizing `d_v`, and
verify that its common exponent `c` in non-pure-power generators satisfies `0 < c < d_{x*}`. -/
@[expose] def chooseFirstVar (C : List σ) (B : List (σ → ℕ)) : Option (σ × ℕ) :=
  if !(hasAllPurePowers C B) then none else
  let nonPure := B.filter (fun α ↦ decide (1 < suppCardOn C α))
  match nonPure with
  | [] => none
  | a :: _ =>
    match uniqueMinPurePowerOn C B (possibleFirstVarsOn C B) with
    | none => none
    | some xstar =>
      let c := a xstar
      let d := purePowerDegOn C B xstar
      if 0 < c ∧ c < d then some (xstar, c) else none

/-- Divide an exponent function `α` by `X x ^ c`. -/
@[expose] def subVar (x : σ) (c : ℕ) (α : σ → ℕ) : σ → ℕ :=
  fun v ↦ if v = x then α v - c else α v

/-- Inductive recovery of the `rem` constrained variables in order. -/
@[expose] def findConstrainedOrder : ℕ → List σ → List (σ → ℕ) → Option (List σ)
  | 0, _, _ => some []
  | 1, C, B => (chooseFirstVar C B).map (fun p ↦ [p.1])
  | rem + 2, C, B =>
    match chooseFirstVar C B with
    | none => none
    | some (xstar, c) =>
      let Bcol := minimalizeOn C (B.map (subVar xstar c))
      let Cnext := C.filter (fun v ↦ Bcol.any (fun α ↦ decide (1 < suppCardOn C α ∧ 0 < α v)))
      let Bnext := Bcol.filter (fun α ↦ C.all (fun w ↦ decide (0 < α w → w ∈ Cnext)))
      (findConstrainedOrder (rem + 1) Cnext Bnext).map (xstar :: ·)

/-- Check if `α` has support on `varsFun` equal to `{t | t.1 ≤ r} ∪ {j}`. -/
@[expose] def hasSupportPrefixAdd {m : ℕ} (varsFun : Fin m → σ) (r : ℕ) (j : Fin m)
    (α : σ → ℕ) : Bool :=
  allFin m (fun t ↦ decide ((0 < α (varsFun t)) ↔ (t.1 ≤ r ∨ t = j)))

/-- Recursive superdiagonal matrix builder for rows `0, ..., k - 1`. -/
@[expose] def superdiagLoop {s m : ℕ} (B : List (σ → ℕ)) (varsFun : Fin m → σ)
    (d : Fin m → ℕ) : ℕ → (Fin s → Fin m → ℕ) → Fin s → Fin m → ℕ
  | 0, mat => mat
  | r + 1, mat =>
    let prev := superdiagLoop B varsFun d r mat
    fun i j ↦
      if i.1 = r ∧ i.1 < j.1 then
        match B.find? (hasSupportPrefixAdd varsFun r j) with
        | none => 0
        | some α => (d j - sumFinFilter s (fun u ↦ decide (u.1 < r)) (fun u ↦ prev u j)) -
            α (varsFun j)
      else prev i j

/-- Computable generating exponent function `genExpFun T varsFun r j : σ → ℕ`. -/
@[expose] def genExpFun {s m : ℕ} (T : Table s m) (varsFun : Fin m → σ) (r : Fin (s + 1))
    (j : Fin m) : σ → ℕ :=
  fun v ↦ match (List.finRange m).find? (fun t ↦ decide (varsFun t = v)) with
    | none => 0
    | some t =>
      if t.1 < r.1 ∨ t = j then
        T.entry 0 t - sumFinFilter s (fun u ↦ decide (u.1 < r.1)) (fun u ↦ T.entry u.succ t)
      else 0

/-- Build `Fin m ↪ σ` from a duplicate-free list `ord : List σ`. -/
@[expose] def listToEmb (ord : List σ) (hord : ord.Nodup) : Fin ord.length ↪ σ :=
  ⟨fun i ↦ ord[i.1], fun _ _ h ↦ Fin.ext (hord.getElem_inj_iff.mp h)⟩

/-- Candidate entry matrix built from ordered variable list `ord`. -/
@[expose] def candidateEntry (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ) :
    Matrix (Fin (s + 1)) (Fin ord.length) ℕ :=
  let m := ord.length
  let vars : Fin m ↪ σ := listToEmb ord hord
  let d : Fin m → ℕ := fun j ↦ purePowerDegOn C B (vars j)
  let superdiag : Fin s → Fin m → ℕ := superdiagLoop B vars d s (fun _ _ ↦ 0)
  let diag : Fin s → ℕ := fun i ↦
    (d ⟨i.1, i.2.trans hs⟩ - sumFinFilter s (fun u ↦ decide (u.1 < i.1))
      (fun u ↦ superdiag u ⟨i.1, i.2.trans hs⟩)) - αlast (vars ⟨i.1, i.2.trans hs⟩)
  Matrix.of fun r j ↦ Fin.cases (d j) (fun i ↦
    if j.1 < i.1 then 0 else if j.1 = i.1 then diag i else superdiag i j) r

/-- Check whether `candidateEntry` satisfies all table column-sum and color-sum conditions. -/
@[expose] def checkTableConds (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ) : Bool :=
  let entry := candidateEntry C B s ord hord hs αlast
  allFin ord.length (fun j ↦ decide (sumFin s (fun i ↦ entry i.succ j) ≤ entry 0 j)) &&
  allFin s (fun k ↦ decide (entry 0 ⟨k.1, k.2.trans hs⟩ =
    sumFinFilter s (fun i ↦ decide (i.1 < k.1))
      (fun i ↦ entry i.succ ⟨k.1, k.2.trans hs⟩) +
    sumFinFilter ord.length (fun j ↦ decide (k.1 < j.1)) (fun j ↦ entry k.succ j) +
    (if h : k.1 + 1 < s then entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ ⟨k.1 + 1, h.trans hs⟩
    else 0)))

/-- Construct the validated `Table s ord.length` from `candidateEntry` when `checkTableConds` holds.
-/
@[expose] def candidateTable (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ)
    (hcond : checkTableConds C B s ord hord hs αlast = true) : Table s ord.length :=
  let entry := candidateEntry C B s ord hord hs αlast
  { lt_cols := hs
    entry := entry
    entry_eq_zero_of_gt := fun i j hij ↦ by simp [entry, candidateEntry, hij]
    col_sum_le := fun j ↦ by
      have hcol := (Bool.and_eq_true _ _ ▸ hcond).1
      have h := of_decide_eq_true (allFin_eq_true_iff.mp hcol j)
      rwa [← sumFin_eq]
    color_sum_eq := fun k ↦ by
      have hcsum := (Bool.and_eq_true _ _ ▸ hcond).2
      have h := of_decide_eq_true (allFin_eq_true_iff.mp hcsum k)
      rw [sumFinFilter_eq, sumFinFilter_eq] at h
      simp only [decide_eq_true_eq] at h
      exact h }

/-- Computable normal-form check for a `Table s m`. -/
@[expose] def checkTableNF {s m : ℕ} (T : Table s m) : Bool :=
  if _ : 0 < s then
    allFin s (fun i ↦ decide (T.diagAlpha i ≠ 0)) &&
    allFin m (fun j ↦ decide (j.1 < s) || anyFin s (fun i ↦ decide (T.alpha i j ≠ 0))) &&
    allFin m (fun j ↦ decide (sumFin s (fun i ↦ T.alpha i j) < T.entry 0 j))
  else
    allFin m (fun j ↦ decide (0 < T.entry 0 j))

/-- Generator exponents extracted from `T` on `vars` (`r.1 ≤ j.1`, `T.entry r j ≠ 0`). -/
@[expose] def tableGenExps {s m : ℕ} (T : Table s m) (vars : Fin m ↪ σ) : List (σ → ℕ) :=
  (List.finRange (s + 1)).flatMap fun r ↦
    ((List.finRange m).filter fun j ↦ decide (r.1 ≤ j.1 ∧ T.entry r j ≠ 0)).map
      fun j ↦ genExpFun T vars r j

/-- Check whether `tableGenExps T vars` and `B` agree up to `expEqOn C`. -/
@[expose] def checkTExpsMatch (C : List σ) (B : List (σ → ℕ)) {s m : ℕ} (T : Table s m)
    (vars : Fin m ↪ σ) : Bool :=
  let TExps := tableGenExps T vars
  TExps.all (fun α ↦ B.any (expEqOn C α)) && B.all (fun β ↦ TExps.any (expEqOn C β))

/-- Construct candidate `(s, ord.length)`-table from `ord` and `B`, and verify `Table`,
`IsNormalForm`, and minimal-generator equality on `C`. -/
@[expose] def buildAndValidateTable (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) : Option (LabeledTable σ) :=
  if hs : s < ord.length then
    match B.find? (fun α ↦ decide (suppCardOn C α = s + 1)) with
    | none => none
    | some αlast =>
      if hcond : checkTableConds C B s ord hord hs αlast = true then
        let vars : Fin ord.length ↪ σ := listToEmb ord hord
        let T := candidateTable C B s ord hord hs αlast hcond
        if checkTableNF T && checkTExpsMatch C B T vars then
          some { s := s, m := ord.length, table := T, vars := vars }
        else none
      else none
  else none

/-- Maximum `suppCardOn C α - 1` over `α ∈ B`. -/
@[expose] def maxSuppMinusOneOn (C : List σ) (B : List (σ → ℕ)) : ℕ :=
  B.foldl (fun acc α ↦ max acc (suppCardOn C α - 1)) 0

/-- Classify a single connected component `C` (`C.Nodup`) with minimal generators `B_C`. -/
@[expose] def classifyCompOn (C : List σ) (hC : C.Nodup) (B_C : List (σ → ℕ)) :
    Option (LabeledTable σ) :=
  if h0 : C.length = 0 then none
  else if h1 : C.length = 1 then
    let v := C[0]'(by omega)
    let d := purePowerDegOn [v] B_C v
    if 0 < d && !B_C.isEmpty && B_C.all (expEqOn [v] (fun w ↦ if w = v then d else 0)) then
      some (LabeledTable.singleton v d)
    else none
  else
    let s := maxSuppMinusOneOn C B_C
    if hs : 0 < s ∧ s < C.length then
      match findConstrainedOrder s C B_C with
      | none => none
      | some conVars =>
        if hcon : conVars.Nodup ∧ conVars.length = s ∧ ∀ v ∈ conVars, v ∈ C then
          let unconVars := C.filter (fun v ↦ !(decide (v ∈ conVars)))
          let ord := conVars ++ unconVars
          have hord : ord.Nodup := List.nodup_append.mpr ⟨hcon.1, List.Nodup.filter _ hC,
            fun v hv₁ w hw hvw ↦ by
              subst hvw; have hw' := (List.mem_filter.mp hw).2; simp [hv₁] at hw'⟩
          buildAndValidateTable C B_C s ord hord
        else none
    else none

/-- Classify all components of `V` for minimalized `Bmin`. -/
@[expose] def classifyProperComps (V : List σ) (B : List (σ → ℕ)) :
    Option (List (LabeledTable σ)) :=
  let Bmin := minimalizeOn V B
  if hasUnitGen V Bmin || !(hasAllPurePowers V Bmin) then none
  else
    let comps := splitComps V Bmin
    comps.mapM fun C ↦
      if hC : C.Nodup then
        let B_C := Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))
        classifyCompOn C hC B_C
      else none

/-- Computable decision predicate testing whether `expIdeal V K B` is a table ideal (proper or
`⊤` when `V ≠ []`). -/
@[expose] def isTableIdealOn (V : List σ) (B : List (σ → ℕ)) : Bool :=
  let Bmin := minimalizeOn V B
  if hasUnitGen V Bmin then !V.isEmpty
  else
    if !(hasAllPurePowers V Bmin) then false
    else
      let comps := splitComps V Bmin
      comps.all fun C ↦
        if hC : C.Nodup then
          let B_C := Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))
          (classifyCompOn C hC B_C).isSome
        else false

end ComputableAlgorithm

/-! ### 3. Structural API and equation lemmas -/

section AlgorithmAPI
variable {σ : Type*} [DecidableEq σ]

omit [DecidableEq σ] in
lemma suppCardOn_def (C : List σ) (α : σ → ℕ) :
    suppCardOn C α = (C.filter (fun v ↦ decide (0 < α v))).length := rfl

omit [DecidableEq σ] in
lemma hasUnitGen_eq_true_iff {V : List σ} {B : List (σ → ℕ)} :
    hasUnitGen V B = true ↔ ∃ α ∈ B, ∀ v ∈ V, α v = 0 := by
  simp [hasUnitGen]

lemma isPurePowerOfOn_eq_true_iff {V : List σ} {v : σ} {α : σ → ℕ} :
    isPurePowerOfOn V v α = true ↔ 0 < α v ∧ ∀ w ∈ V, w = v ∨ α w = 0 := by
  simp [isPurePowerOfOn]

lemma hasAllPurePowers_eq_true_iff {V : List σ} {B : List (σ → ℕ)} :
    hasAllPurePowers V B = true ↔ ∀ v ∈ V, ∃ α ∈ B, isPurePowerOfOn V v α = true := by
  simp [hasAllPurePowers]

lemma purePowerDegOn_def (V : List σ) (B : List (σ → ℕ)) (v : σ) :
    purePowerDegOn V B v =
      match B.filter (isPurePowerOfOn V v) with
      | [] => 0
      | a :: rest => rest.foldl (fun m α ↦ min m (α v)) (a v) := rfl

lemma adjOn_eq_true_iff {B : List (σ → ℕ)} {u v : σ} :
    adjOn B u v = true ↔ u ≠ v ∧ ∃ α ∈ B, 0 < α u ∧ 0 < α v := by
  simp [adjOn]

lemma mem_bfsStep_iff {V : List σ} {B : List (σ → ℕ)} {S : List σ} {w : σ} :
    w ∈ bfsStep V B S ↔ w ∈ V ∧ (w ∈ S ∨ ∃ u ∈ S, adjOn B u w = true) := by
  simp [bfsStep]

lemma reachComp_def (V : List σ) (B : List (σ → ℕ)) (v₀ : σ) :
    reachComp V B v₀ = (bfsStep V B)^[V.length] [v₀] := rfl

lemma splitCompsAux_zero (V : List σ) (B : List (σ → ℕ)) (rest : List σ) :
    splitCompsAux V B 0 rest = [] := rfl

lemma splitCompsAux_nil (V : List σ) (B : List (σ → ℕ)) (fuel : ℕ) :
    splitCompsAux V B (fuel + 1) [] = [] := rfl

lemma splitCompsAux_cons (V : List σ) (B : List (σ → ℕ)) (fuel : ℕ) (v : σ)
    (rest : List σ) :
    splitCompsAux V B (fuel + 1) (v :: rest) =
      let C := reachComp V B v
      let rem := rest.filter (fun w ↦ !(decide (w ∈ C)))
      C :: splitCompsAux V B fuel rem := rfl

lemma splitComps_def (V : List σ) (B : List (σ → ℕ)) :
    splitComps V B = splitCompsAux V B V.length V := rfl

omit [DecidableEq σ] in
lemma possibleFirstVarsOn_def (C : List σ) (B : List (σ → ℕ)) :
    possibleFirstVarsOn C B =
      match B.filter (fun α ↦ decide (1 < suppCardOn C α)) with
      | [] => []
      | a :: rest => C.filter (fun v ↦ rest.all (fun α ↦ decide (α v = a v))) := rfl

lemma uniqueMinPurePowerOn_def (C : List σ) (B : List (σ → ℕ)) (F : List σ) :
    uniqueMinPurePowerOn C B F =
      match F with
      | [] => none
      | v₀ :: vs =>
        let dmin := vs.foldl (fun m v ↦ min m (purePowerDegOn C B v)) (purePowerDegOn C B v₀)
        match F.filter (fun v ↦ decide (purePowerDegOn C B v = dmin)) with
        | [xstar] => some xstar
        | _ => none := rfl

lemma chooseFirstVar_def (C : List σ) (B : List (σ → ℕ)) :
    chooseFirstVar C B =
      if !(hasAllPurePowers C B) then none else
      match B.filter (fun α ↦ decide (1 < suppCardOn C α)) with
      | [] => none
      | a :: _ =>
        match uniqueMinPurePowerOn C B (possibleFirstVarsOn C B) with
        | none => none
        | some xstar =>
          if 0 < a xstar ∧ a xstar < purePowerDegOn C B xstar then
            some (xstar, a xstar)
          else none := rfl

@[simp] lemma subVar_apply (x : σ) (c : ℕ) (α : σ → ℕ) (v : σ) :
    subVar x c α v = if v = x then α v - c else α v := rfl

lemma findConstrainedOrder_zero (C : List σ) (B : List (σ → ℕ)) :
    findConstrainedOrder 0 C B = some [] := rfl

lemma findConstrainedOrder_one (C : List σ) (B : List (σ → ℕ)) :
    findConstrainedOrder 1 C B = (chooseFirstVar C B).map (fun p ↦ [p.1]) := rfl

lemma findConstrainedOrder_succ_succ (rem : ℕ) (C : List σ) (B : List (σ → ℕ)) :
    findConstrainedOrder (rem + 2) C B =
      match chooseFirstVar C B with
      | none => none
      | some (xstar, c) =>
        let Bcol := minimalizeOn C (B.map (subVar xstar c))
        let Cnext :=
          C.filter (fun v ↦ Bcol.any (fun α ↦ decide (1 < suppCardOn C α ∧ 0 < α v)))
        let Bnext := Bcol.filter (fun α ↦ C.all (fun w ↦ decide (0 < α w → w ∈ Cnext)))
        (findConstrainedOrder (rem + 1) Cnext Bnext).map (xstar :: ·) := rfl

omit [DecidableEq σ] in
lemma hasSupportPrefixAdd_eq_true_iff {m : ℕ} (varsFun : Fin m → σ) (r : ℕ) (j : Fin m)
    (α : σ → ℕ) :
    hasSupportPrefixAdd varsFun r j α = true ↔
      ∀ t : Fin m, (0 < α (varsFun t) ↔ t.1 ≤ r ∨ t = j) := by
  dsimp only [hasSupportPrefixAdd]
  rw [allFin_eq_true_iff]
  simp only [decide_eq_true_eq]

omit [DecidableEq σ] in
lemma superdiagLoop_zero {s m : ℕ} (B : List (σ → ℕ)) (varsFun : Fin m → σ)
    (d : Fin m → ℕ) (mat : Fin s → Fin m → ℕ) :
    superdiagLoop B varsFun d 0 mat = mat := rfl

omit [DecidableEq σ] in
lemma superdiagLoop_succ {s m : ℕ} (B : List (σ → ℕ)) (varsFun : Fin m → σ)
    (d : Fin m → ℕ) (r : ℕ) (mat : Fin s → Fin m → ℕ) (i : Fin s) (j : Fin m) :
    superdiagLoop B varsFun d (r + 1) mat i j =
      if i.1 = r ∧ i.1 < j.1 then
        match B.find? (hasSupportPrefixAdd varsFun r j) with
        | none => 0
        | some α => (d j - sumFinFilter s (fun u ↦ decide (u.1 < r))
            (fun u ↦ superdiagLoop B varsFun d r mat u j)) - α (varsFun j)
      else superdiagLoop B varsFun d r mat i j := rfl

lemma genExpFun_apply {s m : ℕ} (T : Table s m) (varsFun : Fin m → σ) (r : Fin (s + 1))
    (j : Fin m) (v : σ) :
    genExpFun T varsFun r j v =
      match (List.finRange m).find? (fun t ↦ decide (varsFun t = v)) with
      | none => 0
      | some t =>
        if t.1 < r.1 ∨ t = j then
          T.entry 0 t - sumFinFilter s (fun u ↦ decide (u.1 < r.1)) (fun u ↦ T.entry u.succ t)
        else 0 := rfl

lemma find?_finRange_emb {m : ℕ} (f : Fin m ↪ σ) (t : Fin m) :
    (List.finRange m).find? (fun t' ↦ decide (f t' = f t)) = some t := by
  have hsome : ((List.finRange m).find? (fun t' ↦ decide (f t' = f t))).isSome :=
    List.find?_isSome.mpr ⟨t, List.mem_finRange t, by simp⟩
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hsome
  have heq : t' = t := f.injective (of_decide_eq_true
    (List.find?_some (p := fun t' ↦ decide (f t' = f t)) ht'))
  exact heq ▸ ht'

lemma genExpFun_apply_of_notMem_range {s m : ℕ} (T : Table s m) (vars : Fin m ↪ σ)
    (r : Fin (s + 1)) (j : Fin m) {v : σ} (hv : v ∉ Set.range vars) :
    genExpFun T vars r j v = 0 := by
  dsimp only [genExpFun]
  rcases hfind : (List.finRange m).find? (fun t ↦ decide (vars t = v)) with _ | t
  · rfl
  · exact absurd ⟨t, of_decide_eq_true
      (List.find?_some (p := fun t ↦ decide (vars t = v)) hfind)⟩ hv

lemma expFunToFinsupp_genExpFun {C : List σ} {s m : ℕ} (T : Table s m) (vars : Fin m ↪ σ)
    (hset : ∀ v : σ, v ∈ Set.range vars ↔ v ∈ C) (r : Fin (s + 1)) (j : Fin m) :
    expFunToFinsupp C (genExpFun T vars r j) = (T.genExp r j).embDomain vars := by
  ext v
  by_cases hv : v ∈ Set.range vars
  · obtain ⟨t, rfl⟩ := hv
    have htC : vars t ∈ C := (hset (vars t)).mp ⟨t, rfl⟩
    rw [expFunToFinsupp_apply_of_mem _ htC, Finsupp.embDomain_apply_self, genExpFun,
      find?_finRange_emb vars t]
    simp [Table.genExp_apply, sumFinFilter_eq]
  · have hvC : v ∉ C := fun h ↦ hv ((hset v).mpr h)
    rw [expFunToFinsupp_apply_of_notMem _ hvC, Finsupp.embDomain_of_notMem_range _ _ _ hv]

lemma candidateEntry_zero (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ) (j : Fin ord.length) :
    candidateEntry C B s ord hord hs αlast 0 j =
      purePowerDegOn C B (listToEmb ord hord j) := by rfl

lemma candidateEntry_succ (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ) (i : Fin s)
    (j : Fin ord.length) :
    candidateEntry C B s ord hord hs αlast i.succ j =
      if j.1 < i.1 then 0
      else if j.1 = i.1 then
        (purePowerDegOn C B (listToEmb ord hord ⟨i.1, i.2.trans hs⟩) -
          sumFinFilter s (fun u ↦ decide (u.1 < i.1))
            (fun u ↦ superdiagLoop B (listToEmb ord hord)
              (fun k ↦ purePowerDegOn C B (listToEmb ord hord k)) s (fun _ _ ↦ 0)
              u ⟨i.1, i.2.trans hs⟩)) -
          αlast (listToEmb ord hord ⟨i.1, i.2.trans hs⟩)
      else
        superdiagLoop B (listToEmb ord hord)
          (fun k ↦ purePowerDegOn C B (listToEmb ord hord k)) s (fun _ _ ↦ 0) i j := by rfl

lemma checkTableConds_def (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ) :
    checkTableConds C B s ord hord hs αlast =
      let entry := candidateEntry C B s ord hord hs αlast
      allFin ord.length (fun j ↦ decide (sumFin s (fun i ↦ entry i.succ j) ≤ entry 0 j)) &&
      allFin s (fun k ↦ decide (entry 0 ⟨k.1, k.2.trans hs⟩ =
        sumFinFilter s (fun i ↦ decide (i.1 < k.1))
          (fun i ↦ entry i.succ ⟨k.1, k.2.trans hs⟩) +
        sumFinFilter ord.length (fun j ↦ decide (k.1 < j.1)) (fun j ↦ entry k.succ j) +
        (if h : k.1 + 1 < s then entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ ⟨k.1 + 1, h.trans hs⟩
        else 0))) := rfl

@[simp] lemma candidateTable_entry (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) (hs : s < ord.length) (αlast : σ → ℕ)
    (hcond : checkTableConds C B s ord hord hs αlast = true) :
    (candidateTable C B s ord hord hs αlast hcond).entry =
      candidateEntry C B s ord hord hs αlast := rfl

omit [DecidableEq σ] in
lemma checkTableNF_def {s m : ℕ} (T : Table s m) :
    checkTableNF T =
      if _ : 0 < s then
        allFin s (fun i ↦ decide (T.diagAlpha i ≠ 0)) &&
        allFin m (fun j ↦ decide (j.1 < s) || anyFin s (fun i ↦ decide (T.alpha i j ≠ 0))) &&
        allFin m (fun j ↦ decide (sumFin s (fun i ↦ T.alpha i j) < T.entry 0 j))
      else
        allFin m (fun j ↦ decide (0 < T.entry 0 j)) := rfl

lemma mem_tableGenExps_iff {s m : ℕ} (T : Table s m) (vars : Fin m ↪ σ) (α : σ → ℕ) :
    α ∈ tableGenExps T vars ↔
      ∃ (r : Fin (s + 1)) (j : Fin m), r.1 ≤ j.1 ∧ T.entry r j ≠ 0 ∧
        α = genExpFun T vars r j := by
  simp only [tableGenExps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨r, j, hrj, h⟩ ↦ ⟨r, j, hrj.1, hrj.2, h.symm⟩,
    fun ⟨r, j, hrj, hne, h⟩ ↦ ⟨r, j, ⟨hrj, hne⟩, h.symm⟩⟩

lemma checkTExpsMatch_eq_true_iff (C : List σ) (B : List (σ → ℕ)) {s m : ℕ}
    (T : Table s m) (vars : Fin m ↪ σ) :
    checkTExpsMatch C B T vars = true ↔
      (∀ α ∈ tableGenExps T vars, ∃ β ∈ B, expEqOn C α β = true) ∧
      (∀ β ∈ B, ∃ α ∈ tableGenExps T vars, expEqOn C β α = true) := by
  simp [checkTExpsMatch]

lemma buildAndValidateTable_def (C : List σ) (B : List (σ → ℕ)) (s : ℕ) (ord : List σ)
    (hord : ord.Nodup) :
    buildAndValidateTable C B s ord hord =
      if hs : s < ord.length then
        match B.find? (fun α ↦ decide (suppCardOn C α = s + 1)) with
        | none => none
        | some αlast =>
          if hcond : checkTableConds C B s ord hord hs αlast = true then
            let vars : Fin ord.length ↪ σ := listToEmb ord hord
            let T := candidateTable C B s ord hord hs αlast hcond
            if checkTableNF T && checkTExpsMatch C B T vars then
              some { s := s, m := ord.length, table := T, vars := vars }
            else none
          else none
      else none := rfl

omit [DecidableEq σ] in
lemma maxSuppMinusOneOn_def (C : List σ) (B : List (σ → ℕ)) :
    maxSuppMinusOneOn C B = B.foldl (fun acc α ↦ max acc (suppCardOn C α - 1)) 0 := rfl

lemma classifyCompOn_def (C : List σ) (hC : C.Nodup) (B_C : List (σ → ℕ)) :
    classifyCompOn C hC B_C =
      if _ : C.length = 0 then none
      else if _ : C.length = 1 then
        let v := C[0]'(by omega)
        let d := purePowerDegOn [v] B_C v
        if 0 < d && !B_C.isEmpty && B_C.all (expEqOn [v] (fun w ↦ if w = v then d else 0))
        then some (LabeledTable.singleton v d)
        else none
      else
        let s := maxSuppMinusOneOn C B_C
        if _ : 0 < s ∧ s < C.length then
          match findConstrainedOrder s C B_C with
          | none => none
          | some conVars =>
            if hcon : conVars.Nodup ∧ conVars.length = s ∧ ∀ v ∈ conVars, v ∈ C then
              let unconVars := C.filter (fun v ↦ !(decide (v ∈ conVars)))
              let ord := conVars ++ unconVars
              have hord : ord.Nodup := List.nodup_append.mpr ⟨hcon.1, List.Nodup.filter _ hC,
                fun v hv₁ w hw hvw ↦ by
                  subst hvw; have hw' := (List.mem_filter.mp hw).2; simp [hv₁] at hw'⟩
              buildAndValidateTable C B_C s ord hord
            else none
        else none := rfl

lemma classifyProperComps_def (V : List σ) (B : List (σ → ℕ)) :
    classifyProperComps V B =
      let Bmin := minimalizeOn V B
      if hasUnitGen V Bmin || !(hasAllPurePowers V Bmin) then none
      else
        let comps := splitComps V Bmin
        comps.mapM fun C ↦
          if hC : C.Nodup then
            let B_C := Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))
            classifyCompOn C hC B_C
          else none := rfl

lemma isTableIdealOn_def (V : List σ) (B : List (σ → ℕ)) :
    isTableIdealOn V B =
      let Bmin := minimalizeOn V B
      if hasUnitGen V Bmin then !V.isEmpty
      else
        if !(hasAllPurePowers V Bmin) then false
        else
          let comps := splitComps V Bmin
          comps.all fun C ↦
            if hC : C.Nodup then
              let B_C := Bmin.filter (fun α ↦ V.all (fun w ↦ decide (0 < α w → w ∈ C)))
              (classifyCompOn C hC B_C).isSome
            else false := rfl

end AlgorithmAPI

end Papers.arxiv_2109_11417
