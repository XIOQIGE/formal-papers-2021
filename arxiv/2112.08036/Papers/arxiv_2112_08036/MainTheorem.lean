module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08036.Combinatorics
public import Papers.arxiv_2112_08036.SemistableLocus
public import Papers.arxiv_2112_08036.SchubertRegularity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE

/-!
# Main Smoothness Theorems, Counterexamples, and Examples in `Gr(4, 9)`

This module assembles the main results of Sarjick Bakshi, *Smooth torus quotients of Richardson
varieties in the Grassmannian* (`arXiv:2112.08036`), combining the torus-quotient smoothness
criterion (`SemistableLocus.lean`), the explicit singular locus of Schubert, opposite Schubert, and
Richardson varieties (`SchubertRegularity.lean`), and the combinatorial equivalences
(`Combinatorics.lean`).

## Main results
- `smooth_schubertTorusQuotient_tfae` & `smooth_schubertTorusQuotient_tfae_complex`:
  Theorem 5.2 (Bakshi–Kannan–Subrahmanyam) characterizing smooth torus GIT quotients of Schubert
  varieties `X(w)` in `Gr(k, n)` over any infinite perfect field `K` and over `ℂ`.
- `smooth_richardsonTorusQuotient_tfae` & `smooth_richardsonTorusQuotient_tfae_complex`:
  Main Theorem 1.1 / 5.3 (with the sharp repaired conditions `(2)` and `(3)`) characterizing smooth
  torus GIT quotients of Richardson varieties `X^v_w` in `Gr(k, n)` over any infinite perfect field
  `K` and over `ℂ`.
- `smooth_minimalRichardsonTorusQuotient`: smoothness of the minimal semistable Richardson quotient
  `X^{v_{k,n}}_{w_{k,n}}`.
- Geometric counterexamples over `ℂ` refuting the literal unedited statements of condition `(3)`
  (both directions), the unedited conjunction in condition `(2)`, and the concluding typo in
  Example 6.3, plus combinatorial checks for the typos in Examples 3.2 and 6.2.
- All Section 3, Section 4, and Section 6 examples in `Gr(4, 9)`.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry

universe u

/-! ### 1. Singular-Locus Components and Helper Lemmas -/

section SingularComponents

/-- Every Lakshmibai–Weyman singular component of `X(w)` satisfies `w' ≤ w`. -/
theorem bruhatLE_of_mem_schubertSingSet {k n : ℕ} {w w' : Set.powersetCard (Fin n) k}
    (hw' : w' ∈ schubertSingSet w) : bruhatLE w' w := by
  obtain ⟨j, hj, rfl⟩ := (mem_schubertSingSet_iff w w').mp hw'
  exact lwHookComponent_bruhatLE w j hj

/-- Every Lakshmibai–Weyman singular component of `X(w)` is distinct from `w`. -/
theorem ne_of_mem_schubertSingSet {k n : ℕ} {w w' : Set.powersetCard (Fin n) k}
    (hw' : w' ∈ schubertSingSet w) : w' ≠ w := by
  obtain ⟨j, hj, rfl⟩ := (mem_schubertSingSet_iff w w').mp hw'
  exact lwHookComponent_ne w j hj

/-- Every opposite Schubert singular component of `X^v` satisfies `v ≤ v'`. -/
theorem bruhatLE_of_mem_oppSchubertSingSet {k n : ℕ} {v v' : Set.powersetCard (Fin n) k}
    (hv' : v' ∈ oppSchubertSingSet v) : bruhatLE v v' :=
  (bruhatLE_dualIdx_iff v v').mp
    (bruhatLE_of_mem_schubertSingSet ((mem_oppSchubertSingSet_iff v v').mp hv'))

/-- Every opposite Schubert singular component of `X^v` is distinct from `v`. -/
theorem ne_of_mem_oppSchubertSingSet {k n : ℕ} {v v' : Set.powersetCard (Fin n) k}
    (hv' : v' ∈ oppSchubertSingSet v) : v' ≠ v := fun h ↦ by
  subst h
  exact ne_of_mem_schubertSingSet ((mem_oppSchubertSingSet_iff v' v').mp hv') rfl

/-- All formal Richardson singular-locus component pairs `(v_i, w_i)` coming from
`(X(w)_{sing} ∩ X^v) ∪ (X^v_{sing} ∩ X(w))`. -/
noncomputable def richardsonSingComponents {k n : ℕ} (v w : Set.powersetCard (Fin n) k) :
    Finset (Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k) :=
  (schubertSingSet w).image (fun w' ↦ (v, w')) ∪ (oppSchubertSingSet v).image (fun v' ↦ (v', w))

theorem richardsonSingComponents_def {k n : ℕ} (v w : Set.powersetCard (Fin n) k) :
    richardsonSingComponents v w =
      (schubertSingSet w).image (fun w' ↦ (v, w')) ∪
        (oppSchubertSingSet v).image (fun v' ↦ (v', w)) := by
  rw [richardsonSingComponents]

@[simp, grind =]
theorem mem_richardsonSingComponents_iff {k n : ℕ} (v w : Set.powersetCard (Fin n) k)
    (p : Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k) :
    p ∈ richardsonSingComponents v w ↔
      (p.1 = v ∧ p.2 ∈ schubertSingSet w) ∨ (p.1 ∈ oppSchubertSingSet v ∧ p.2 = w) := by
  rw [richardsonSingComponents_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨w', hw', hp⟩ | ⟨v', hv', hp⟩)
    · left; cases hp; exact ⟨rfl, hw'⟩
    · right; cases hp; exact ⟨hv', rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · right; exact ⟨p.1, h1, Prod.ext rfl h2.symm⟩

/-- The nonempty Richardson singular-locus components `(v_i, w_i)` satisfying `v_i ≤ w_i`. -/
noncomputable def richardsonNonemptySingComponents {k n : ℕ} (v w : Set.powersetCard (Fin n) k) :
    Finset (Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k) :=
  (richardsonSingComponents v w).filter fun p ↦ bruhatLE p.1 p.2

theorem richardsonNonemptySingComponents_def {k n : ℕ} (v w : Set.powersetCard (Fin n) k) :
    richardsonNonemptySingComponents v w =
      (richardsonSingComponents v w).filter fun p ↦ bruhatLE p.1 p.2 := by
  rw [richardsonNonemptySingComponents]

@[simp, grind =]
theorem mem_richardsonNonemptySingComponents_iff {k n : ℕ} (v w : Set.powersetCard (Fin n) k)
    (p : Set.powersetCard (Fin n) k × Set.powersetCard (Fin n) k) :
    p ∈ richardsonNonemptySingComponents v w ↔
      p ∈ richardsonSingComponents v w ∧ bruhatLE p.1 p.2 := by
  rw [richardsonNonemptySingComponents_def, Finset.mem_filter]

/-- Under `v ≤ v_{k,n}` and `w_{k,n} ≤ w`, avoiding semistable points on all nonempty singular
components is equivalent to avoiding them on all formal components, and to the split condition on
`schubertSingSet w` and `oppSchubertSingSet v`. -/
theorem forall_nonemptySingComponents_iff_split {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n hk hkn))
    (hw : bruhatLE (minSemistableUpper k n hk hkn) w) :
    (∀ p ∈ richardsonNonemptySingComponents v w,
        ¬ (bruhatLE p.1 (minSemistableLower k n hk hkn) ∧
          bruhatLE (minSemistableUpper k n hk hkn) p.2)) ↔
      (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n hk hkn) w') ∧
        (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n hk hkn)) := by
  constructor
  · intro hall
    refine ⟨fun w' hw' hle ↦ ?_, fun v' hv' hle ↦ ?_⟩
    · have hvw' : bruhatLE v w' :=
        bruhatLE_trans hv (bruhatLE_trans (bruhatLE_minSemistableLower_upper k n hk hkn) hle)
      exact hall (v, w')
        ((mem_richardsonNonemptySingComponents_iff v w (v, w')).mpr
          ⟨(mem_richardsonSingComponents_iff v w (v, w')).mpr (Or.inl ⟨rfl, hw'⟩), hvw'⟩)
        ⟨hv, hle⟩
    · have hv'w : bruhatLE v' w :=
        bruhatLE_trans hle (bruhatLE_trans (bruhatLE_minSemistableLower_upper k n hk hkn) hw)
      exact hall (v', w)
        ((mem_richardsonNonemptySingComponents_iff v w (v', w)).mpr
          ⟨(mem_richardsonSingComponents_iff v w (v', w)).mpr (Or.inr ⟨hv', rfl⟩), hv'w⟩)
        ⟨hle, hw⟩
  · rintro ⟨hsch, hopp⟩ p hp ⟨hp1, hp2⟩
    have hmem := ((mem_richardsonNonemptySingComponents_iff v w p).mp hp).1
    rcases (mem_richardsonSingComponents_iff v w p).mp hmem with ⟨_, hw'⟩ | ⟨hv', _⟩
    · exact hsch p.2 hw' hp2
    · exact hopp p.1 hv' hp1

/-- Same equivalence over all formal pairs in `richardsonSingComponents v w`. -/
theorem forall_singComponents_iff_split {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n hk hkn))
    (hw : bruhatLE (minSemistableUpper k n hk hkn) w) :
    (∀ p ∈ richardsonSingComponents v w,
        ¬ (bruhatLE p.1 (minSemistableLower k n hk hkn) ∧
          bruhatLE (minSemistableUpper k n hk hkn) p.2)) ↔
      (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n hk hkn) w') ∧
        (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n hk hkn)) := by
  constructor
  · intro hall
    refine ⟨fun w' hw' hle ↦ hall (v, w')
        ((mem_richardsonSingComponents_iff v w (v, w')).mpr (Or.inl ⟨rfl, hw'⟩)) ⟨hv, hle⟩,
      fun v' hv' hle ↦ hall (v', w)
        ((mem_richardsonSingComponents_iff v w (v', w)).mpr (Or.inr ⟨hv', rfl⟩)) ⟨hle, hw⟩⟩
  · rintro ⟨hsch, hopp⟩ p hp ⟨hp1, hp2⟩
    rcases (mem_richardsonSingComponents_iff v w p).mp hp with ⟨_, hw'⟩ | ⟨hv', _⟩
    · exact hsch p.2 hw' hp2
    · exact hopp p.1 hv' hp1

end SingularComponents

/-! ### 2. Theorem 5.2 (Bakshi–Kannan–Subrahmanyam) for Schubert Varieties -/

section SchubertMainTheorem

/-- **Theorem 5.2 (1) ↔ (2)**: Over an infinite perfect field `K`, for coprime `0 < k < n`, the
torus GIT quotient of a Schubert variety `X(w)` is smooth iff no Lakshmibai–Weyman singular
component `X(w')` satisfies `w_{k,n} ≤ w'`. -/
theorem smooth_schubertTorusQuotient_iff_singSet
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal K w)) ↔
      ∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w' := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  have hsm := smooth_schubertTorusQuotient_iff_semistable_subset_regularLocus (K := K) hk hkn hcop w
  dsimp only at hsm
  rw [hsm]
  constructor
  · intro hsub w' hw' hle
    have hex := (exists_schubert_semistable_with_subvariety_iff (K := K) hk hkn hcop
      (bruhatLE_of_mem_schubertSingSet hw')).mpr hle
    obtain ⟨x, hx_ss, hx_van⟩ := hex
    have hx_reg : x ∈ (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus :=
      hsub hx_ss
    exact (not_mem_schubert_regularLocus_iff hk w x).mpr ⟨w', hw', hx_van⟩ hx_reg
  · intro hno x hx_ss
    by_contra hx_sing
    obtain ⟨w', hw', hx_van⟩ := (not_mem_schubert_regularLocus_iff hk w x).mp hx_sing
    have hle := (exists_schubert_semistable_with_subvariety_iff (K := K) hk hkn hcop
      (bruhatLE_of_mem_schubertSingSet hw')).mp ⟨x, hx_ss, hx_van⟩
    exact hno w' hw' hle

/-- **Theorem 5.2 (Bakshi–Kannan–Subrahmanyam)** over any infinite perfect field `K`:
for coprime `0 < k < n` and `w_{k,n} ≤ w`, the following are equivalent:
1. The torus GIT quotient of `X(w)` is smooth over `Spec K`.
2. No Lakshmibai–Weyman singular component `X(w')` satisfies `w_{k,n} ≤ w'`.
3. Whenever `b_j ≥ b_{j-1} + 2`, we have `a_j ≥ b_{j-1} + 1` (`schubertSmoothCombCond`). -/
theorem smooth_schubertTorusQuotient_tfae
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {w : Set.powersetCard (Fin n) k}
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    List.TFAE
      [ Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal K w)),
        ∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w',
        schubertSmoothCombCond k n (by omega) hkn w ] := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  have h12 := smooth_schubertTorusQuotient_iff_singSet (K := K) hk hkn hcop w
  have h23 := forall_not_bruhatLE_schubertSingSet_iff (by omega) hkn hw
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Complex specialization of Theorem 5.2 (Bakshi–Kannan–Subrahmanyam). -/
theorem smooth_schubertTorusQuotient_tfae_complex
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {w : Set.powersetCard (Fin n) k}
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal ℂ w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal ℂ w)
    List.TFAE
      [ Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal ℂ w)),
        ∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w',
        schubertSmoothCombCond k n (by omega) hkn w ] :=
  smooth_schubertTorusQuotient_tfae (K := ℂ) hk hkn hcop hw

end SchubertMainTheorem

/-! ### 3. Main Theorem (Theorems 1.1 & 5.3) for Richardson Varieties -/

section RichardsonMainTheorem

/-- **Main Theorem (1) ↔ (2, split form)**: Over an infinite perfect field `K`, for coprime
`0 < k < n` and `v ≤ v_{k,n}`, `w_{k,n} ≤ w`, the torus GIT quotient of `X^v_w` is smooth iff
no Schubert singular component `w' ∈ schubertSingSet w` satisfies `w_{k,n} ≤ w'` and no opposite
Schubert singular component `v' ∈ oppSchubertSingSet v` satisfies `v' ≤ v_{k,n}`. -/
theorem smooth_richardsonTorusQuotient_iff_splitSingSet
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n (by omega) hkn))
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v w)) ↔
      (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w') ∧
        (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n (by omega) hkn)) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  have hsm := smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus (K := K) hk hkn
    hcop v w
  dsimp only at hsm
  rw [hsm]
  constructor
  · intro hsub
    refine ⟨fun w' hw' hle ↦ ?_, fun v' hv' hle ↦ ?_⟩
    · have hex := (exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop
        (bruhatLE_refl v) (bruhatLE_of_mem_schubertSingSet hw')).mpr ⟨hv, hle⟩
      obtain ⟨x, hx_ss, hx_van⟩ := hex
      exact (not_mem_richardson_regularLocus_iff_singSet hk v w x).mpr
        (Or.inl ⟨w', hw', hx_van⟩) (hsub hx_ss)
    · have hex := (exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop
        (bruhatLE_of_mem_oppSchubertSingSet hv') (bruhatLE_refl w)).mpr ⟨hle, hw⟩
      obtain ⟨x, hx_ss, hx_van⟩ := hex
      exact (not_mem_richardson_regularLocus_iff_singSet hk v w x).mpr
        (Or.inr ⟨v', hv', hx_van⟩) (hsub hx_ss)
  · rintro ⟨hsch, hopp⟩ x hx_ss
    by_contra hx_sing
    rcases (not_mem_richardson_regularLocus_iff_singSet hk v w x).mp hx_sing with
      ⟨w', hw', hx_van⟩ | ⟨v', hv', hx_van⟩
    · have hle := (exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop
        (bruhatLE_refl v) (bruhatLE_of_mem_schubertSingSet hw')).mp ⟨x, hx_ss, hx_van⟩
      exact hsch w' hw' hle.2
    · have hle := (exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop
        (bruhatLE_of_mem_oppSchubertSingSet hv') (bruhatLE_refl w)).mp ⟨x, hx_ss, hx_van⟩
      exact hopp v' hv' hle.1

/-- **Main Theorem (Theorems 1.1 & 5.3, sharp repaired)** over any infinite perfect field `K`:
for coprime `0 < k < n`, `v ≤ v_{k,n}`, and `w_{k,n} ≤ w`, the following are equivalent:
1. The torus GIT quotient of the Richardson variety `X^v_w` is smooth over `Spec K`.
2. No nonempty singular-locus component `X^{v_i}_{w_i}` satisfies both `v_i ≤ v_{k,n}` and
   `w_{k,n} ≤ w_i` (equivalently, `v_i ≰ v_{k,n} ∨ w_{k,n} ≰ w_i`).
3. No formal singular-locus component `(v_i, w_i)` satisfies both `v_i ≤ v_{k,n}` and
   `w_{k,n} ≤ w_i`.
4. Every `w' ∈ schubertSingSet w` satisfies `¬ (w_{k,n} ≤ w')` and every `v' ∈ oppSchubertSingSet v`
   satisfies `¬ (v' ≤ v_{k,n})`.
5. `schubertSmoothCombCond k n _ hkn w ∧ oppSchubertSmoothCombCond k n _ hkn v`:
   whenever `b_j ≥ b_{j-1} + 2`, we have `a_j ≥ b_{j-1} + 1`; and whenever `c_j ≥ c_{j-1} + 2`,
   we have `(v_{k,n})_{j-1} + 1 ≤ c_j`. -/
theorem smooth_richardsonTorusQuotient_tfae
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n (by omega) hkn))
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    List.TFAE
      [ Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v w)),
        ∀ p ∈ richardsonNonemptySingComponents v w,
          ¬ (bruhatLE p.1 (minSemistableLower k n (by omega) hkn) ∧
            bruhatLE (minSemistableUpper k n (by omega) hkn) p.2),
        ∀ p ∈ richardsonSingComponents v w,
          ¬ (bruhatLE p.1 (minSemistableLower k n (by omega) hkn) ∧
            bruhatLE (minSemistableUpper k n (by omega) hkn) p.2),
        (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w') ∧
          (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n (by omega) hkn)),
        schubertSmoothCombCond k n (by omega) hkn w ∧
          oppSchubertSmoothCombCond k n (by omega) hkn v ] := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  have h14 := smooth_richardsonTorusQuotient_iff_splitSingSet (K := K) hk hkn hcop hv hw
  have h24 := forall_nonemptySingComponents_iff_split (by omega) hkn hv hw
  have h34 := forall_singComponents_iff_split (by omega) hkn hv hw
  have h45 := and_congr (forall_not_bruhatLE_schubertSingSet_iff (by omega) hkn hw)
    (forall_not_bruhatLE_oppSchubertSingSet_iff (by omega) hkn hv)
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 ↔ 5 := h45
  tfae_finish

/-- Direct combinatorial equivalence `(1) ↔ (5)` of the Main Theorem over any infinite perfect
field `K`. -/
theorem smooth_richardsonTorusQuotient_iff_combCond
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n (by omega) hkn))
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v w)) ↔
      schubertSmoothCombCond k n (by omega) hkn w ∧
        oppSchubertSmoothCombCond k n (by omega) hkn v := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  have htfae := smooth_richardsonTorusQuotient_tfae (K := K) hk hkn hcop hv hw
  exact htfae.out 1 5

/-- Complex specialization of the Main Theorem (Theorems 1.1 & 5.3, sharp repaired). -/
theorem smooth_richardsonTorusQuotient_tfae_complex
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n (by omega) hkn))
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
    List.TFAE
      [ Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w)),
        ∀ p ∈ richardsonNonemptySingComponents v w,
          ¬ (bruhatLE p.1 (minSemistableLower k n (by omega) hkn) ∧
            bruhatLE (minSemistableUpper k n (by omega) hkn) p.2),
        ∀ p ∈ richardsonSingComponents v w,
          ¬ (bruhatLE p.1 (minSemistableLower k n (by omega) hkn) ∧
            bruhatLE (minSemistableUpper k n (by omega) hkn) p.2),
        (∀ w' ∈ schubertSingSet w, ¬ bruhatLE (minSemistableUpper k n (by omega) hkn) w') ∧
          (∀ v' ∈ oppSchubertSingSet v, ¬ bruhatLE v' (minSemistableLower k n (by omega) hkn)),
        schubertSmoothCombCond k n (by omega) hkn w ∧
          oppSchubertSmoothCombCond k n (by omega) hkn v ] :=
  smooth_richardsonTorusQuotient_tfae (K := ℂ) hk hkn hcop hv hw

/-- The torus GIT quotient of the minimal semistable Richardson variety `X^{v_{k,n}}_{w_{k,n}}`
is always smooth over any infinite perfect field `K` (in particular over `ℂ`). -/
theorem smooth_minimalRichardsonTorusQuotient
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let v₀ := minSemistableLower k n (by omega) hkn
    let w₀ := minSemistableUpper k n (by omega) hkn
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v₀ w₀)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v₀ w₀)
    Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v₀ w₀)) := by
  dsimp only
  let v₀ := minSemistableLower k n (by omega) hkn
  let w₀ := minSemistableUpper k n (by omega) hkn
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v₀ w₀)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v₀ w₀)
  have hiff := smooth_richardsonTorusQuotient_iff_splitSingSet (K := K) hk hkn hcop
    (bruhatLE_refl v₀) (bruhatLE_refl w₀)
  exact hiff.mpr ⟨fun w' hw' hle ↦ ne_of_mem_schubertSingSet hw'
      (bruhatLE_antisymm (bruhatLE_of_mem_schubertSingSet hw') hle),
    fun v' hv' hle ↦ ne_of_mem_oppSchubertSingSet hv'
      (bruhatLE_antisymm hle (bruhatLE_of_mem_oppSchubertSingSet hv'))⟩

/-- The torus GIT quotient of the minimal semistable Schubert variety `X(w_{k,n})` is always
smooth over any infinite perfect field `K` (Bakshi–Kannan–Subrahmanyam). -/
theorem smooth_minimalSchubertTorusQuotient
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n) :
    let w₀ := minSemistableUpper k n (by omega) hkn
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w₀)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w₀)
    Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal K w₀)) := by
  dsimp only
  let w₀ := minSemistableUpper k n (by omega) hkn
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w₀)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w₀)
  have hiff := smooth_schubertTorusQuotient_iff_singSet (K := K) hk hkn hcop w₀
  exact hiff.mpr fun w' hw' hle ↦ ne_of_mem_schubertSingSet hw'
    (bruhatLE_antisymm (bruhatLE_of_mem_schubertSingSet hw') hle)

end RichardsonMainTheorem

/-! ### 4. Geometric Counterexamples to Unedited Source Statements over `ℂ` -/

section GeometricCounterexamples

/-- **Geometric counterexample 1 (`Gr(3, 8)`, over `ℂ`)**: refutes the forward implication
`(1) ⇒ unedited (3)` of Theorems 1.1 / 5.3 in `arXiv:2112.08036`.
For `v = (1, 2, 4)` and `w = w_{3,8} = (3, 6, 8)`, all standing hypotheses hold and the complex
torus GIT quotient of `X^v_w` is smooth, yet `paperUneditedOppCond` fails. -/
theorem counterexample_unedited_cond3_fwd_complex :
    ∃ (hk : 0 < 3) (hkn : 3 < 8) (v w : Set.powersetCard (Fin 8) 3),
      Nat.Coprime 3 8 ∧
      bruhatLE v (minSemistableLower 3 8 (by omega) hkn) ∧
      bruhatLE (minSemistableUpper 3 8 (by omega) hkn) w ∧
      (let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
       let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
       Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w))) ∧
      ¬ paperUneditedOppCond 3 8 (by omega) hkn v := by
  let f : Fin 3 → Fin 8 := ![0, 1, 3]
  let v : Set.powersetCard (Fin 8) 3 := ofStrictMono (show StrictMono f by decide)
  let w : Set.powersetCard (Fin 8) 3 := minSemistableUpper 3 8 (by omega) (by omega)
  have hk : 0 < 3 := by omega
  have hkn : 3 < 8 := by omega
  have hcop : Nat.Coprime 3 8 := by decide
  have hv : bruhatLE v (minSemistableLower 3 8 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, f, aSeq_def]
  have hw : bruhatLE (minSemistableUpper 3 8 (by omega) hkn) w := bruhatLE_refl w
  have hw_comb : schubertSmoothCombCond 3 8 (by omega) hkn w := by
    rw [← forall_not_bruhatLE_schubertSingSet_iff (by omega) hkn hw]
    exact fun w' hw' hle ↦ ne_of_mem_schubertSingSet hw'
      (bruhatLE_antisymm (bruhatLE_of_mem_schubertSingSet hw') hle)
  have hv_comb : oppSchubertSmoothCombCond 3 8 (by omega) hkn v :=
    (oppSchubertSmoothCombCond_def 3 8 (by omega) hkn v).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [v, f, aSeq_def] at hj hgap ⊢
  have hsm :
      let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
      let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
      Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w)) :=
    (smooth_richardsonTorusQuotient_iff_combCond (K := ℂ) hk hkn hcop hv hw).mpr ⟨hw_comb, hv_comb⟩
  refine ⟨hk, hkn, v, w, hcop, hv, hw, hsm, fun hbad ↦ ?_⟩
  have h := (paperUneditedOppCond_def 3 8 (by omega) hkn v).mp hbad ⟨2, by omega⟩ (by decide)
    (by simp [v, f])
  simp [v, f, aSeq_def] at h

/-- **Geometric counterexample 2 (`Gr(7, 10)`, over `ℂ`)**: refutes the backward implication
`unedited (3) ⇒ (1)` of Theorems 1.1 / 5.3 in `arXiv:2112.08036`.
For `v = (1, 2, 3, 4, 5, 6, 8)` and `w = w_{7,10} = (2, 3, 5, 6, 8, 9, 10)`, all standing
hypotheses and both parts of the unedited condition `(3)` hold, yet the complex torus GIT quotient
of `X^v_w` is NOT smooth. -/
theorem counterexample_unedited_cond3_bwd_complex :
    ∃ (hk : 0 < 7) (hkn : 7 < 10) (v w : Set.powersetCard (Fin 10) 7),
      Nat.Coprime 7 10 ∧
      bruhatLE v (minSemistableLower 7 10 (by omega) hkn) ∧
      bruhatLE (minSemistableUpper 7 10 (by omega) hkn) w ∧
      schubertSmoothCombCond 7 10 (by omega) hkn w ∧
      paperUneditedOppCond 7 10 (by omega) hkn v ∧
      ¬ (let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
         let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
         Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w))) := by
  let f : Fin 7 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7]
  let v : Set.powersetCard (Fin 10) 7 := ofStrictMono (show StrictMono f by decide)
  let w : Set.powersetCard (Fin 10) 7 := minSemistableUpper 7 10 (by omega) (by omega)
  have hk : 0 < 7 := by omega
  have hkn : 7 < 10 := by omega
  have hcop : Nat.Coprime 7 10 := by decide
  have hv : bruhatLE v (minSemistableLower 7 10 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, f, aSeq_def]
  have hw : bruhatLE (minSemistableUpper 7 10 (by omega) hkn) w := bruhatLE_refl w
  have hw_comb : schubertSmoothCombCond 7 10 (by omega) hkn w := by
    rw [← forall_not_bruhatLE_schubertSingSet_iff (by omega) hkn hw]
    exact fun w' hw' hle ↦ ne_of_mem_schubertSingSet hw'
      (bruhatLE_antisymm (bruhatLE_of_mem_schubertSingSet hw') hle)
  have hpaper : paperUneditedOppCond 7 10 (by omega) hkn v :=
    (paperUneditedOppCond_def 7 10 (by omega) hkn v).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [v, f, aSeq_def] at hj hgap ⊢
  have hnot : ¬ oppSchubertSmoothCombCond 7 10 (by omega) hkn v := fun hcomb ↦ by
    have h := (oppSchubertSmoothCombCond_def 7 10 (by omega) hkn v).mp hcomb ⟨6, by omega⟩
      (by decide) (by simp [v, f])
    simp [v, f, aSeq_def] at h
  refine ⟨hk, hkn, v, w, hcop, hv, hw, hw_comb, hpaper, fun hsm ↦ hnot ?_⟩
  exact ((smooth_richardsonTorusQuotient_iff_combCond (K := ℂ) hk hkn hcop hv hw).mp hsm).2

/-- **Geometric counterexample 3 (`Gr(4, 9)`, over `ℂ`)**: refutes the literal conjunction
`w_i ≱ w_{k,n} ∧ v_i ≰ v_{k,n}` in condition `(2)` of Theorems 1.1 / 5.3 in `arXiv:2112.08036`.
On the minimal semistable Richardson variety `X^{(1,3,5,7)}_{(3,5,7,9)}` (Example 6.1), the
complex torus GIT quotient is smooth, yet the nonempty singular component
`X^{(1,3,5,7)}_{(3,4,5,9)}` satisfies `v_i = v_{4,9} ≤ v_{4,9}` (only `w_{4,9} ≰ w_i` holds). -/
theorem counterexample_unedited_cond2_conjunction_complex :
    ∃ (hk : 0 < 4) (hkn : 4 < 9) (v w : Set.powersetCard (Fin 9) 4),
      Nat.Coprime 4 9 ∧
      bruhatLE v (minSemistableLower 4 9 (by omega) hkn) ∧
      bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w ∧
      (let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
       let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
       Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w))) ∧
      ¬ (∀ p ∈ richardsonNonemptySingComponents v w,
        ¬ bruhatLE (minSemistableUpper 4 9 (by omega) hkn) p.2 ∧
          ¬ bruhatLE p.1 (minSemistableLower 4 9 (by omega) hkn)) := by
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  let v := minSemistableLower 4 9 (by omega) hkn
  let w := minSemistableUpper 4 9 (by omega) hkn
  have hsm :
      let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal ℂ v w)
      let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal ℂ v w)
      Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal ℂ v w)) :=
    smooth_minimalRichardsonTorusQuotient (K := ℂ) hk hkn hcop
  refine ⟨hk, hkn, v, w, hcop, bruhatLE_refl v, bruhatLE_refl w, hsm, fun hconj ↦ ?_⟩
  have hw_val : ∀ t : Fin 4, (idxFin w t).val + 1 = aSeq 4 9 (t.val + 1) := fun t ↦ by
    rw [← idxVal_def]; exact idxVal_minSemistableUpper 4 9 (by omega) hkn t
  have hv_val : ∀ t : Fin 4, (idxFin v t).val + 1 = if t.val = 0 then 1 else aSeq 4 9 t.val :=
    fun t ↦ by rw [← idxVal_def]; exact idxVal_minSemistableLower 4 9 (by omega) hkn t
  have hj : IsSchubertJump w ⟨2, by omega⟩ := (isSchubertJump_iff w ⟨2, by omega⟩).mpr <| by
    refine ⟨by decide, ?_, ?_⟩
    · have h1 := hw_val ⟨1, by omega⟩; rw [boldSeq_def]; simp [aSeq_def] at h1 ⊢; omega
    · have h1 := hw_val ⟨1, by omega⟩; have h2 := hw_val ⟨2, by omega⟩
      rw [boldSeq_def, boldSeq_def]; simp [aSeq_def] at h1 h2 ⊢; omega
  let w' := lwHookComponent w ⟨2, by omega⟩ hj
  have hw'_mem : w' ∈ schubertSingSet w :=
    (mem_schubertSingSet_iff w w').mpr ⟨⟨2, by omega⟩, hj, rfl⟩
  have hvw' : bruhatLE v w' := (bruhatLE_iff_idxVal _ _).mpr fun t ↦ by
    have hbold := boldSeq_lwHookComponent w ⟨2, by omega⟩ hj t
    have hadd := boldSeq_add_val w' t
    have hvt := hv_val t
    have hwt := hw_val t
    have hw1 := hw_val ⟨1, by omega⟩
    rw [idxVal_def, idxVal_def]
    fin_cases t <;> simp [w', boldSeq_def, aSeq_def] at hbold hadd hvt hwt hw1 ⊢ <;> omega
  have hp_mem : (v, w') ∈ richardsonNonemptySingComponents v w :=
    (mem_richardsonNonemptySingComponents_iff v w (v, w')).mpr
      ⟨(mem_richardsonSingComponents_iff v w (v, w')).mpr (Or.inl ⟨rfl, hw'_mem⟩), hvw'⟩
  exact (hconj (v, w') hp_mem).2 (bruhatLE_refl v)

/-- **Geometric counterexample 4 (`Gr(4, 9)`, over `ℂ`)**: refutes the concluding sentence of
Example 6.3 in `arXiv:2112.08036`, which writes `X^{(1,2,4,6)}_{(3,5,7,9)}` instead of
`X^{(1,2,3,5)}_{(3,5,7,9)}`: the torus GIT quotient of `X^{(1,2,4,6)}_{(3,5,7,9)}` over `ℂ` is in
fact smooth. -/
theorem counterexample_example_6_3_typo_complex :
    let f : Fin 4 → Fin 9 := ![0, 1, 3, 5]
    let v : Set.powersetCard (Fin 9) 4 := ofStrictMono (show StrictMono f by decide)
    let g : Fin 4 → Fin 9 := ![2, 4, 6, 8]
    let w : Set.powersetCard (Fin 9) 4 := ofStrictMono (show StrictMono g by decide)
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4)
      (isHomogeneous_richardsonIdeal ℂ v w)
    let _ := gradedAlgebraTorusInvariants (by omega : 0 < 4)
      (isHomogeneous_richardsonIdeal ℂ v w)
    Smooth (torusQuotientToSpec (by omega : 0 < 4) (isHomogeneous_richardsonIdeal ℂ v w)) := by
  dsimp only
  let f : Fin 4 → Fin 9 := ![0, 1, 3, 5]
  let v : Set.powersetCard (Fin 9) 4 := ofStrictMono (show StrictMono f by decide)
  let g : Fin 4 → Fin 9 := ![2, 4, 6, 8]
  let w : Set.powersetCard (Fin 9) 4 := ofStrictMono (show StrictMono g by decide)
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  have hv : bruhatLE v (minSemistableLower 4 9 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, f, aSeq_def]
  have hw : bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w, g, aSeq_def]
  have hw_comb : schubertSmoothCombCond 4 9 (by omega) hkn w :=
    (schubertSmoothCombCond_def 4 9 (by omega) hkn w).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [w, g, aSeq_def] at hj hgap ⊢
  have hv_comb : oppSchubertSmoothCombCond 4 9 (by omega) hkn v :=
    (oppSchubertSmoothCombCond_def 4 9 (by omega) hkn v).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [v, f, aSeq_def] at hj hgap ⊢
  exact (smooth_richardsonTorusQuotient_iff_combCond (K := ℂ) hk hkn hcop hv hw).mpr
    ⟨hw_comb, hv_comb⟩

end GeometricCounterexamples

/-! ### 5. Running Examples in `Gr(4, 9)` (Sections 3, 4, and 6) -/

section ExamplesGr49

/-- Helper constructor for 4-element indices in `Gr(4, 9)` given 0-indexed entries `a < b < c < d`
in `Fin 9` (corresponding to 1-indexed `(a + 1, b + 1, c + 1, d + 1)`). -/
noncomputable def gr49Idx (a b c d : Fin 9) (h : StrictMono ![a, b, c, d]) :
    Set.powersetCard (Fin 9) 4 :=
  ofStrictMono h

theorem gr49Idx_def (a b c d : Fin 9) (h : StrictMono ![a, b, c, d]) :
    gr49Idx a b c d h = ofStrictMono h := by rw [gr49Idx]

@[simp]
theorem idxFin_gr49Idx (a b c d : Fin 9) (h : StrictMono ![a, b, c, d]) (j : Fin 4) :
    idxFin (gr49Idx a b c d h) j = ![a, b, c, d] j := by
  rw [gr49Idx_def, idxFin_ofStrictMono]

@[simp]
theorem idxVal_gr49Idx (a b c d : Fin 9) (h : StrictMono ![a, b, c, d]) (j : Fin 4) :
    idxVal (gr49Idx a b c d h) j = (![a, b, c, d] j).val + 1 := by
  rw [gr49Idx_def, idxVal_ofStrictMono]

private theorem boldSeq_gr49Idx (a b c d : Fin 9) (h : StrictMono ![a, b, c, d]) (j : Fin 4) :
    boldSeq (gr49Idx a b c d h) j = (![a, b, c, d] j).val - j.val := by
  rw [boldSeq_def, idxFin_gr49Idx]

private theorem idxVal_lwHookComponent {k n : ℕ} (w : Set.powersetCard (Fin n) k) (j : Fin k)
    (hj : IsSchubertJump w j) (t : Fin k) :
    idxVal (lwHookComponent w j hj) t =
      (if t ≤ j then
        min (boldSeq w t)
          (boldSeq w ⟨j.val - 1, by have := ((isSchubertJump_iff w j).mp hj).1; omega⟩ - 1)
       else boldSeq w t) + t.val + 1 := by
  have hadd := boldSeq_add_val (lwHookComponent w j hj) t
  rw [idxVal_def, ← hadd, boldSeq_lwHookComponent]

/-- **Example 4.3 (`Gr(4, 9)`)**: `w_{4,9} = (3, 5, 7, 9)` and `v_{4,9} = (1, 3, 5, 7)`. -/
theorem example_4_3_minSemistable_gr49 :
    minSemistableUpper 4 9 (by omega) (by omega) = gr49Idx 2 4 6 8 (by decide) ∧
      minSemistableLower 4 9 (by omega) (by omega) = gr49Idx 0 2 4 6 (by decide) := by
  constructor <;> refine ext_idxVal fun j ↦ ?_ <;>
    fin_cases j <;> simp [aSeq_def]

/-- **Example 3.2 (`Gr(4, 9)`)**: the singular locus of `X((3, 5, 7, 9))` consists of the three
Schubert varieties `X((2, 3, 7, 9))`, `X((3, 4, 5, 9))` (note the typo `(3, 4, 5, 7)` in
`arXiv:2112.08036`), and `X((3, 5, 6, 7))`. -/
theorem example_3_2_schubertSingSet :
    let w := gr49Idx 2 4 6 8 (by decide)
    let w₁ := gr49Idx 1 2 6 8 (by decide)
    let w₂ := gr49Idx 2 3 4 8 (by decide)
    let w₃ := gr49Idx 2 4 5 6 (by decide)
    let wTypo := gr49Idx 2 3 4 6 (by decide)
    schubertSingSet w = {w₁, w₂, w₃} ∧ wTypo ∉ schubertSingSet w := by
  dsimp only
  let w := gr49Idx 2 4 6 8 (by decide)
  let w₁ := gr49Idx 1 2 6 8 (by decide)
  let w₂ := gr49Idx 2 3 4 8 (by decide)
  let w₃ := gr49Idx 2 4 5 6 (by decide)
  let wTypo := gr49Idx 2 3 4 6 (by decide)
  have hEq : schubertSingSet w = {w₁, w₂, w₃} := by
    ext u
    simp only [mem_schubertSingSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hjlt⟩, hj, rfl⟩
      have hj' := (isSchubertJump_iff w ⟨j, hjlt⟩).mp hj
      interval_cases j
      · exfalso; exact absurd hj'.1 (Nat.lt_irrefl 0)
      · left; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [w, w₁, idxVal_lwHookComponent, boldSeq_gr49Idx]
      · right; left; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [w, w₂, idxVal_lwHookComponent, boldSeq_gr49Idx]
      · right; right; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [w, w₃, idxVal_lwHookComponent, boldSeq_gr49Idx]
    · rintro (rfl | rfl | rfl)
      · have hj : IsSchubertJump w ⟨1, by omega⟩ := (isSchubertJump_iff w ⟨1, by omega⟩).mpr
          ⟨by decide, by simp [w, boldSeq_gr49Idx], by simp [w, boldSeq_gr49Idx]⟩
        refine ⟨⟨1, by omega⟩, hj, ext_idxVal fun t ↦ ?_⟩
        fin_cases t <;> simp [w, w₁, idxVal_lwHookComponent, boldSeq_gr49Idx]
      · have hj : IsSchubertJump w ⟨2, by omega⟩ := (isSchubertJump_iff w ⟨2, by omega⟩).mpr
          ⟨by decide, by simp [w, boldSeq_gr49Idx], by simp [w, boldSeq_gr49Idx]⟩
        refine ⟨⟨2, by omega⟩, hj, ext_idxVal fun t ↦ ?_⟩
        fin_cases t <;> simp [w, w₂, idxVal_lwHookComponent, boldSeq_gr49Idx]
      · have hj : IsSchubertJump w ⟨3, by omega⟩ := (isSchubertJump_iff w ⟨3, by omega⟩).mpr
          ⟨by decide, by simp [w, boldSeq_gr49Idx], by simp [w, boldSeq_gr49Idx]⟩
        refine ⟨⟨3, by omega⟩, hj, ext_idxVal fun t ↦ ?_⟩
        fin_cases t <;> simp [w, w₃, idxVal_lwHookComponent, boldSeq_gr49Idx]
  refine ⟨hEq, fun hmem ↦ ?_⟩
  rw [hEq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · have := congrArg (fun u ↦ idxVal u ⟨1, by omega⟩) h; simp [w₁] at this
  · have := congrArg (fun u ↦ idxVal u ⟨3, by omega⟩) h; simp [w₂] at this
  · have := congrArg (fun u ↦ idxVal u ⟨1, by omega⟩) h; simp [w₃] at this

/-- **Example 3.3 (`Gr(4, 9)`)**: the singular locus of the opposite Schubert variety
`X^{(2, 4, 5, 7)}` consists of `X^{(4, 5, 6, 7)}` and `X^{(2, 4, 7, 8)}`. -/
theorem example_3_3_oppSchubertSingSet :
    let v := gr49Idx 1 3 4 6 (by decide)
    let v₁ := gr49Idx 3 4 5 6 (by decide)
    let v₂ := gr49Idx 1 3 6 7 (by decide)
    oppSchubertSingSet v = {v₁, v₂} := by
  dsimp only
  let v := gr49Idx 1 3 4 6 (by decide)
  let v₁ := gr49Idx 3 4 5 6 (by decide)
  let v₂ := gr49Idx 1 3 6 7 (by decide)
  have hdv : dualIdx v = gr49Idx 2 4 5 7 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v, idxVal_dualIdx]
  have hdv₁ : dualIdx v₁ = gr49Idx 2 3 4 5 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v₁, idxVal_dualIdx]
  have hdv₂ : dualIdx v₂ = gr49Idx 1 2 5 7 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v₂, idxVal_dualIdx]
  ext u
  rw [mem_oppSchubertSingSet_iff, hdv, mem_schubertSingSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, hjlt⟩, hj, hu⟩
    have hj' := (isSchubertJump_iff _ ⟨j, hjlt⟩).mp hj
    interval_cases j
    · exfalso; exact absurd hj'.1 (Nat.lt_irrefl 0)
    · right
      have hdu : dualIdx u = dualIdx v₂ := by
        rw [hu, hdv₂]; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
      simpa only [dualIdx_dualIdx] using congrArg dualIdx hdu
    · exfalso; have hlt := hj'.2.2; simp [boldSeq_gr49Idx] at hlt
    · left
      have hdu : dualIdx u = dualIdx v₁ := by
        rw [hu, hdv₁]; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
      simpa only [dualIdx_dualIdx] using congrArg dualIdx hdu
  · rintro (rfl | rfl)
    · have hj : IsSchubertJump (gr49Idx 2 4 5 7 (by decide)) ⟨3, by omega⟩ :=
        (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [boldSeq_gr49Idx],
          by simp [boldSeq_gr49Idx]⟩
      refine ⟨⟨3, by omega⟩, hj, ?_⟩
      rw [hdv₁]; refine ext_idxVal fun t ↦ ?_
      fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
    · have hj : IsSchubertJump (gr49Idx 2 4 5 7 (by decide)) ⟨1, by omega⟩ :=
        (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [boldSeq_gr49Idx],
          by simp [boldSeq_gr49Idx]⟩
      refine ⟨⟨1, by omega⟩, hj, ?_⟩
      rw [hdv₂]; refine ext_idxVal fun t ↦ ?_
      fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]

/-- **Example 3.5 (`Gr(4, 9)`)**: for `v = (2, 4, 5, 7)` and `w = (3, 5, 7, 9)`, the nonempty
singular-locus components of `X^v_w` are `X^{(2,4,5,7)}_{(3,4,5,9)}`,
`X^{(2,4,5,7)}_{(3,5,6,7)}`, and `X^{(2,4,7,8)}_{(3,5,7,9)}` (while `X^{(2,4,5,7)}_{(2,3,7,9)}`
and `X^{(4,5,6,7)}_{(3,5,7,9)}` are empty). -/
theorem example_3_5_richardsonSingComponents :
    let v := gr49Idx 1 3 4 6 (by decide)
    let w := gr49Idx 2 4 6 8 (by decide)
    let w₂ := gr49Idx 2 3 4 8 (by decide)
    let w₃ := gr49Idx 2 4 5 6 (by decide)
    let v₂ := gr49Idx 1 3 6 7 (by decide)
    richardsonNonemptySingComponents v w = {(v, w₂), (v, w₃), (v₂, w)} := by
  dsimp only
  let v := gr49Idx 1 3 4 6 (by decide)
  let w := gr49Idx 2 4 6 8 (by decide)
  let w₁ := gr49Idx 1 2 6 8 (by decide)
  let w₂ := gr49Idx 2 3 4 8 (by decide)
  let w₃ := gr49Idx 2 4 5 6 (by decide)
  let v₁ := gr49Idx 3 4 5 6 (by decide)
  let v₂ := gr49Idx 1 3 6 7 (by decide)
  have hsch : schubertSingSet w = {w₁, w₂, w₃} := example_3_2_schubertSingSet.1
  have hopp : oppSchubertSingSet v = {v₁, v₂} := example_3_3_oppSchubertSingSet
  have h1 : ¬ bruhatLE v w₁ := fun h ↦ by
    have := (bruhatLE_iff_idxVal v w₁).mp h ⟨1, by omega⟩
    simp [v, w₁] at this
  have h2 : bruhatLE v w₂ := (bruhatLE_iff_idxVal v w₂).mpr fun j ↦ by
    fin_cases j <;> simp [v, w₂]
  have h3 : bruhatLE v w₃ := (bruhatLE_iff_idxVal v w₃).mpr fun j ↦ by
    fin_cases j <;> simp [v, w₃]
  have h4 : ¬ bruhatLE v₁ w := fun h ↦ by
    have := (bruhatLE_iff_idxVal v₁ w).mp h ⟨0, by omega⟩
    simp [v₁, w] at this
  have h5 : bruhatLE v₂ w := (bruhatLE_iff_idxVal v₂ w).mpr fun j ↦ by
    fin_cases j <;> simp [v₂, w]
  ext ⟨a, b⟩
  rw [mem_richardsonNonemptySingComponents_iff, mem_richardsonSingComponents_iff, hsch, hopp]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩), hle⟩
    · exact absurd hle h1
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · exact absurd hle h4
    · right; right; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩, h2⟩
    · exact ⟨Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩, h3⟩
    · exact ⟨Or.inr ⟨Or.inr rfl, rfl⟩, h5⟩

/-- **Remark 4.4 (`Gr(4, 9)`, over `ℂ`)**: `X^{(1,2,4,7)}_{(3,6,7,9)}` has a nonempty semistable
locus, whereas `X^{(1,2,6,7)}_{(3,6,7,9)}` has an empty semistable locus. -/
theorem remark_4_4_examples_complex :
    let v₁ := gr49Idx 0 1 3 6 (by decide)
    let v₂ := gr49Idx 0 1 5 6 (by decide)
    let w := gr49Idx 2 5 6 8 (by decide)
    (let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4)
        (isHomogeneous_richardsonIdeal ℂ v₁ w)
     let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal ℂ v₁ w)
     let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal ℂ v₁ w)
     let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal ℂ v₁ w)
     (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus ℂ 9)
        (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v₁ w)) :
        Set (Proj (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v₁ w)))).Nonempty) ∧
    (let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4)
        (isHomogeneous_richardsonIdeal ℂ v₂ w)
     let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal ℂ v₂ w)
     let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal ℂ v₂ w)
     let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal ℂ v₂ w)
     ¬ (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus ℂ 9)
        (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v₂ w)) :
        Set (Proj (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v₂ w)))).Nonempty) := by
  dsimp only
  let v₁ := gr49Idx 0 1 3 6 (by decide)
  let v₂ := gr49Idx 0 1 5 6 (by decide)
  let w := gr49Idx 2 5 6 8 (by decide)
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  constructor
  · have hiff := nonempty_richardson_gitSemistableOpens_iff (K := ℂ) hk hkn hcop v₁ w
    exact hiff.mpr
      ⟨(bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v₁, aSeq_def],
       (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w, aSeq_def]⟩
  · have hiff := nonempty_richardson_gitSemistableOpens_iff (K := ℂ) hk hkn hcop v₂ w
    intro hne
    have hv₂ := (hiff.mp hne).1
    have := (bruhatLE_iff_idxVal _ _).mp hv₂ ⟨2, by omega⟩
    simp [v₂, aSeq_def] at this

/-- **Example 6.1 (`Gr(4, 9)`, over `ℂ`)**: the minimal semistable Richardson variety
`X^{(1,3,5,7)}_{(3,5,7,9)}` has a smooth torus GIT quotient. -/
theorem example_6_1_smooth_complex :
    let v := gr49Idx 0 2 4 6 (by decide)
    let w := gr49Idx 2 4 6 8 (by decide)
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4)
      (isHomogeneous_richardsonIdeal ℂ v w)
    let _ := gradedAlgebraTorusInvariants (by omega : 0 < 4)
      (isHomogeneous_richardsonIdeal ℂ v w)
    Smooth (torusQuotientToSpec (by omega : 0 < 4) (isHomogeneous_richardsonIdeal ℂ v w)) := by
  dsimp only
  have h43 := example_4_3_minSemistable_gr49
  have hmin := smooth_minimalRichardsonTorusQuotient (K := ℂ) (k := 4) (n := 9)
    (by omega) (by omega) (by decide)
  dsimp only at hmin
  rwa [h43.1, h43.2] at hmin

/-- **Example 6.2 (`Gr(4, 9)`, over `ℂ`)**: `oppSchubertSingSet (1, 3, 4, 6)` consists of
`(1, 3, 6, 7)` (note the typo `(1, 3, 7, 9)` in `arXiv:2112.08036`) and `(3, 4, 5, 6)`, and the
torus GIT quotient of `X^{(1,3,4,6)}_{(3,5,7,9)}` is smooth. -/
theorem example_6_2_smooth_complex :
    let v := gr49Idx 0 2 3 5 (by decide)
    let w := gr49Idx 2 4 6 8 (by decide)
    let v₁ := gr49Idx 0 2 5 6 (by decide)
    let v₂ := gr49Idx 2 3 4 5 (by decide)
    let vTypo := gr49Idx 0 2 6 8 (by decide)
    let hJ := isHomogeneous_richardsonIdeal ℂ v w
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4) hJ
    let _ := gradedAlgebraTorusInvariants (by omega : 0 < 4) hJ
    oppSchubertSingSet v = {v₁, v₂} ∧ vTypo ∉ oppSchubertSingSet v ∧
      Smooth (torusQuotientToSpec (by omega : 0 < 4) hJ) := by
  dsimp only
  let v := gr49Idx 0 2 3 5 (by decide)
  let w := gr49Idx 2 4 6 8 (by decide)
  let v₁ := gr49Idx 0 2 5 6 (by decide)
  let v₂ := gr49Idx 2 3 4 5 (by decide)
  let vTypo := gr49Idx 0 2 6 8 (by decide)
  have hdv : dualIdx v = gr49Idx 3 5 6 8 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v, idxVal_dualIdx]
  have hdv₁ : dualIdx v₁ = gr49Idx 2 3 6 8 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v₁, idxVal_dualIdx]
  have hdv₂ : dualIdx v₂ = gr49Idx 3 4 5 6 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v₂, idxVal_dualIdx]
  have hopp : oppSchubertSingSet v = {v₁, v₂} := by
    ext u
    rw [mem_oppSchubertSingSet_iff, hdv, mem_schubertSingSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hjlt⟩, hj, hu⟩
      have hj' := (isSchubertJump_iff _ ⟨j, hjlt⟩).mp hj
      interval_cases j
      · exfalso; exact absurd hj'.1 (Nat.lt_irrefl 0)
      · left
        have hdu : dualIdx u = dualIdx v₁ := by
          rw [hu, hdv₁]; refine ext_idxVal fun t ↦ ?_
          fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
        simpa only [dualIdx_dualIdx] using congrArg dualIdx hdu
      · exfalso; have hlt := hj'.2.2; simp [boldSeq_gr49Idx] at hlt
      · right
        have hdu : dualIdx u = dualIdx v₂ := by
          rw [hu, hdv₂]; refine ext_idxVal fun t ↦ ?_
          fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
        simpa only [dualIdx_dualIdx] using congrArg dualIdx hdu
    · rintro (rfl | rfl)
      · have hj : IsSchubertJump (gr49Idx 3 5 6 8 (by decide)) ⟨1, by omega⟩ :=
          (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [boldSeq_gr49Idx],
            by simp [boldSeq_gr49Idx]⟩
        refine ⟨⟨1, by omega⟩, hj, ?_⟩
        rw [hdv₁]; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
      · have hj : IsSchubertJump (gr49Idx 3 5 6 8 (by decide)) ⟨3, by omega⟩ :=
          (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [boldSeq_gr49Idx],
            by simp [boldSeq_gr49Idx]⟩
        refine ⟨⟨3, by omega⟩, hj, ?_⟩
        rw [hdv₂]; refine ext_idxVal fun t ↦ ?_
        fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
  have hnotTypo : vTypo ∉ oppSchubertSingSet v := fun hmem ↦ by
    rw [hopp] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have := congrArg (fun u ↦ idxVal u ⟨3, by omega⟩) h; simp [vTypo, v₁] at this
    · have := congrArg (fun u ↦ idxVal u ⟨0, by omega⟩) h; simp [vTypo, v₂] at this
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  have hv : bruhatLE v (minSemistableLower 4 9 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, aSeq_def]
  have hw : bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w, aSeq_def]
  have hw_comb : schubertSmoothCombCond 4 9 (by omega) hkn w :=
    (schubertSmoothCombCond_def 4 9 (by omega) hkn w).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [w, aSeq_def] at hj hgap ⊢
  have hv_comb : oppSchubertSmoothCombCond 4 9 (by omega) hkn v :=
    (oppSchubertSmoothCombCond_def 4 9 (by omega) hkn v).mpr fun j hj hgap ↦ by
      fin_cases j <;> simp [v, aSeq_def] at hj hgap ⊢
  exact ⟨hopp, hnotTypo,
    (smooth_richardsonTorusQuotient_iff_combCond (K := ℂ) hk hkn hcop hv hw).mpr
      ⟨hw_comb, hv_comb⟩⟩

/-- **Example 6.3 (`Gr(4, 9)`, over `ℂ`)**: for `X^{(1,2,3,5)}_{(3,5,7,9)}`, the singular component
`X^{(1,2,5,6)}_{(3,5,7,9)}` lies in the singular locus and admits semistable points, so the torus
GIT quotient of `X^{(1,2,3,5)}_{(3,5,7,9)}` is NOT smooth. -/
theorem example_6_3_nonSmooth_complex :
    let v := gr49Idx 0 1 2 4 (by decide)
    let w := gr49Idx 2 4 6 8 (by decide)
    let v' := gr49Idx 0 1 4 5 (by decide)
    let hJ' := isHomogeneous_richardsonIdeal ℂ v' w
    let hJ := isHomogeneous_richardsonIdeal ℂ v w
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4) hJ'
    let _ := mulSemiringActionSLDiagTorusQuotient hJ'
    let _ := smulCommClassSLDiagTorusQuotient hJ'
    let _ := isGradedMulSemiringAction_quotient_totalDegree hJ'
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4) hJ
    let _ := gradedAlgebraTorusInvariants (by omega : 0 < 4) hJ
    v' ∈ oppSchubertSingSet v ∧
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus ℂ 9)
        (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v' w)) :
        Set (Proj (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v' w)))).Nonempty ∧
      ¬ Smooth (torusQuotientToSpec (by omega : 0 < 4) hJ) := by
  dsimp only
  let v := gr49Idx 0 1 2 4 (by decide)
  let w := gr49Idx 2 4 6 8 (by decide)
  let v' := gr49Idx 0 1 4 5 (by decide)
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  have hdv : dualIdx v = gr49Idx 4 6 7 8 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v, idxVal_dualIdx]
  have hdv' : dualIdx v' = gr49Idx 3 4 7 8 (by decide) :=
    ext_idxVal fun j ↦ by fin_cases j <;> simp [v', idxVal_dualIdx]
  have hv'_mem : v' ∈ oppSchubertSingSet v := by
    rw [mem_oppSchubertSingSet_iff, hdv, mem_schubertSingSet_iff]
    have hj : IsSchubertJump (gr49Idx 4 6 7 8 (by decide)) ⟨1, by omega⟩ :=
      (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [boldSeq_gr49Idx],
        by simp [boldSeq_gr49Idx]⟩
    refine ⟨⟨1, by omega⟩, hj, ?_⟩
    rw [hdv']; refine ext_idxVal fun t ↦ ?_
    fin_cases t <;> simp [idxVal_lwHookComponent, boldSeq_gr49Idx]
  have hv : bruhatLE v (minSemistableLower 4 9 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, aSeq_def]
  have hv' : bruhatLE v' (minSemistableLower 4 9 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v', aSeq_def]
  have hw : bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w, aSeq_def]
  refine ⟨hv'_mem, ?_, ?_⟩
  · have hiff := nonempty_richardson_gitSemistableOpens_iff (K := ℂ) hk hkn hcop v' w
    exact hiff.mpr ⟨hv', hw⟩
  · intro hsm
    have hsplit := (smooth_richardsonTorusQuotient_iff_splitSingSet (K := ℂ) hk hkn hcop hv hw).mp
      hsm
    exact hsplit.2 v' hv'_mem hv'

/-- **Example 6.4 (`Gr(4, 9)`, over `ℂ`)**: for `X^{(1,3,4,6)}_{(5,7,8,9)}`, the singular component
`X^{(1,3,4,6)}_{(4,5,8,9)}` lies in the singular locus and admits semistable points, so the torus
GIT quotient of `X^{(1,3,4,6)}_{(5,7,8,9)}` is NOT smooth. -/
theorem example_6_4_nonSmooth_complex :
    let v := gr49Idx 0 2 3 5 (by decide)
    let w := gr49Idx 4 6 7 8 (by decide)
    let w' := gr49Idx 3 4 7 8 (by decide)
    let hJ' := isHomogeneous_richardsonIdeal ℂ v w'
    let hJ := isHomogeneous_richardsonIdeal ℂ v w
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4) hJ'
    let _ := mulSemiringActionSLDiagTorusQuotient hJ'
    let _ := smulCommClassSLDiagTorusQuotient hJ'
    let _ := isGradedMulSemiringAction_quotient_totalDegree hJ'
    let _ := gradedAlgebraPluckerTotalGrading (by omega : 0 < 4) hJ
    let _ := gradedAlgebraTorusInvariants (by omega : 0 < 4) hJ
    w' ∈ schubertSingSet w ∧
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus ℂ 9)
        (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v w')) :
        Set (Proj (pluckerTotalGrading ℂ 4 9 (richardsonIdeal ℂ v w')))).Nonempty ∧
      ¬ Smooth (torusQuotientToSpec (by omega : 0 < 4) hJ) := by
  dsimp only
  let v := gr49Idx 0 2 3 5 (by decide)
  let w := gr49Idx 4 6 7 8 (by decide)
  let w' := gr49Idx 3 4 7 8 (by decide)
  have hk : 0 < 4 := by omega
  have hkn : 4 < 9 := by omega
  have hcop : Nat.Coprime 4 9 := by decide
  have hw'_mem : w' ∈ schubertSingSet w := by
    rw [mem_schubertSingSet_iff]
    have hj : IsSchubertJump w ⟨1, by omega⟩ :=
      (isSchubertJump_iff _ _).mpr ⟨by decide, by simp [w, boldSeq_gr49Idx],
        by simp [w, boldSeq_gr49Idx]⟩
    refine ⟨⟨1, by omega⟩, hj, ext_idxVal fun t ↦ ?_⟩
    fin_cases t <;> simp [w, w', idxVal_lwHookComponent, boldSeq_gr49Idx]
  have hv : bruhatLE v (minSemistableLower 4 9 (by omega) hkn) :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [v, aSeq_def]
  have hw : bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w, aSeq_def]
  have hw' : bruhatLE (minSemistableUpper 4 9 (by omega) hkn) w' :=
    (bruhatLE_iff_idxVal _ _).mpr fun j ↦ by fin_cases j <;> simp [w', aSeq_def]
  refine ⟨hw'_mem, ?_, ?_⟩
  · have hiff := nonempty_richardson_gitSemistableOpens_iff (K := ℂ) hk hkn hcop v w'
    exact hiff.mpr ⟨hv, hw'⟩
  · intro hsm
    have hsplit := (smooth_richardsonTorusQuotient_iff_splitSingSet (K := ℂ) hk hkn hcop hv hw).mp
      hsm
    exact hsplit.1 w' hw'_mem hw'

end ExamplesGr49

end Papers.arxiv_2112_08036
