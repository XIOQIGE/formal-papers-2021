module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07464.RightNilpotent

/-!
# $\mathbb{Z}_n$-Graded Novikov Algebras and the Quotient $B = A^{\{1\}}/A^{\{2\}}$

Formalization of Section 3 of Umirbaev–Zhelyabin (`arXiv:2103.07464`):

## Main declarations

- `Papers.arxiv_2103_07464.rightNormedProd_mem_subRightPower_zero`: Lemma 3 (``,
  `A^{[r]} N_{i_1} ... N_{i_k} ⊆ A^{[r]}` when `i_1 + ... + i_k = 0`).
- `Papers.arxiv_2103_07464.subalgRightIdeal_inf_graded_eq`,
  `Papers.arxiv_2103_07464.subalgRightIdeal_inf_graded_eq_length_lt`,
  `Papers.arxiv_2103_07464.subalgRightIdeal_inf_zero_eq`: Corollary 2 (``,
  `A^{\{r\}}_i` decomposition, sharp length bound `k < n`, and `A^{\{r\}}_0 = A^{[r]}`).
- `Papers.arxiv_2103_07464.quotientStepOneTwo`,
  `Papers.arxiv_2103_07464.QuotientStepOneTwo.grading`,
  `Papers.arxiv_2103_07464.QuotientStepOneTwo.zeroEquiv`,
  `Papers.arxiv_2103_07464.QuotientStepOneTwo.mul_zero_component_eq_bot`,
  `Papers.arxiv_2103_07464.QuotientStepOneTwo.jordanProd_eq_zero`:
  the quotient algebra `B = A^{\{1\}} / A^{\{2\}}` (``) and Lemma 4 (``,
  `(i)`, `(ii)`, `(iii)`).

## Source correspondence

- `main.tex`:
  - Section 3 (`main.tex:416-494`): ``, ``, ``, ``.

## Formalization Notes

- In Corollary 2 (``, `main.tex:452-456`), the printed integer-sum bound
  `i_1 + ... + i_k < n` does not hold in general (refuted in
  `Papers.arxiv_2103_07464.Corollary2Counterexample`), whereas the pigeonhole length bound
  `k < n` implied by Lemma 3 holds and is proved in
  `Papers.arxiv_2103_07464.subalgRightIdeal_inf_graded_eq_length_lt`.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra NonAssocAlgebra.Ideal LeftNovikovRing
open scoped DirectSum NonUnitalAlgEquiv

/-! ### Section 3: Lemma 3, Corollary 2, Quotient $B = A^{\{1\}}/A^{\{2\}}$, and Lemma 4 -/

section GradedHelpers
variable {K G N : Type*} [Field K] [AddCommGroup G] [LeftNovikovRing N]
  [LeftNovikovAlgebra K N] (𝒩 : G → Submodule K N) [SetLike.GradedMul 𝒩]

/-- A right-normed product starting in `𝒩 g₀` along factors of degrees `degs` lies in
`𝒩 (g₀ + degs.sum)`. -/
theorem rightNormedProd_mem_graded {g₀ : G} {a : N} (ha : a ∈ 𝒩 g₀)
    {xs : List N} {degs : List G} (hxs : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs) :
    rightNormedProd a xs ∈ 𝒩 (g₀ + degs.sum) := by
  induction hxs generalizing g₀ a with
  | nil => simpa using ha
  | @cons x d xs degs hx _ ih =>
    simp only [rightNormedProd_cons, List.sum_cons, ← add_assoc]
    exact ih (SetLike.GradedMul.mul_mem ha hx)

/-- Right powers of `𝒩 g` lie in `𝒩 (r • g)`. -/
theorem subRightPower_component_le (g : G) {r : ℕ} (hr : 1 ≤ r) :
    subRightPower K (𝒩 g) r ≤ 𝒩 (r • g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction m with
  | zero => simp
  | succ m ih =>
    rw [subRightPower_succ K (𝒩 g) (by omega), mulSubmodule_le_iff]
    intro u hu v hv
    have hmul := SetLike.GradedMul.mul_mem (ih hu) hv
    rwa [← succ_nsmul g (m + 1)] at hmul

/-- **Lemma 3** (``, `main.tex:432-436`): for `A = 𝒩 0`, `r ≥ 1`, and homogeneous
elements `x_1, ..., x_k` whose degrees sum to `0`, `A^{[r]} N_{i_1} ... N_{i_k} ≤ A^{[r]}`. -/
theorem rightNormedProd_mem_subRightPower_zero {r : ℕ} (hr : 1 ≤ r)
    {a : N} (ha : a ∈ subRightPower K (𝒩 0) r)
    {xs : List N} {degs : List G} (hxs : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs)
    (hsum : degs.sum = 0) :
    rightNormedProd a xs ∈ subRightPower K (𝒩 0) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction m generalizing a with
  | zero =>
    rw [subRightPower_one] at ha ⊢
    have hmem := rightNormedProd_mem_graded 𝒩 ha hxs
    rwa [zero_add, hsum] at hmem
  | succ m ih =>
    rw [subRightPower_succ K (𝒩 0) (by omega)] at ha ⊢
    induction ha using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, b, hb, rfl⟩
      rw [← rightNormedProd_mul_right]
      exact mul_mem_mulSubmodule (ih hu) hb
    | zero =>
      have hz : ∀ l : List N, rightNormedProd (0 : N) l = 0 := fun l ↦ by
        induction l with
        | nil => rfl
        | cons x l ihl => simp only [rightNormedProd_cons, zero_mul]; exact ihl
      rw [hz]; exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      have hadd : ∀ (p q : N) (l : List N),
          rightNormedProd (p + q) l = rightNormedProd p l + rightNormedProd q l := fun p q l ↦ by
        induction l generalizing p q with
        | nil => rfl
        | cons x l ihl => simp only [rightNormedProd_cons, add_mul]; exact ihl (p * x) (q * x)
      rw [hadd]; exact (subRightPower K (𝒩 0) (m + 2)).add_mem hu hv
    | smul c u _ hu =>
      have hsmul : ∀ (p : N) (l : List N),
          rightNormedProd (c • p) l = c • rightNormedProd p l := fun p l ↦ by
        induction l generalizing p with
        | nil => rfl
        | cons x l ihl =>
          simp only [rightNormedProd_cons, smul_mul_assoc]; exact ihl (p * x)
      rw [hsmul]; exact (subRightPower K (𝒩 0) (m + 2)).smul_mem c hu

end GradedHelpers

section ZModGradedStructure
variable {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
  {n : ℕ} [NeZero n] (𝒩 : ZMod n → Submodule K N)
  [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]

private def gradedRightPiece (r : ℕ) (i : ZMod n) : Submodule K N :=
  Submodule.span K {y : N | ∃ a ∈ subRightPower K (𝒩 0) r,
    ∃ (xs : List N) (degs : List (ZMod n)),
      List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs ∧
      degs.sum = i ∧ y = rightNormedProd a xs}

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
private theorem gradedRightPiece_le_component {r : ℕ} (hr : 1 ≤ r) (i : ZMod n) :
    gradedRightPiece 𝒩 r i ≤ 𝒩 i := by
  rw [gradedRightPiece, Submodule.span_le]
  rintro _ ⟨a, ha, xs, degs, hxs, hsum, rfl⟩
  have ha0 : a ∈ 𝒩 0 := by
    have hle := subRightPower_component_le 𝒩 (0 : ZMod n) hr
    rw [nsmul_zero] at hle; exact hle ha
  have hmem := rightNormedProd_mem_graded 𝒩 ha0 hxs
  rwa [zero_add, hsum] at hmem

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- The supremum of all homogeneous components `𝒩 d` (`d : ZMod n`) is `⊤`. -/
theorem iSup_graded_eq_top {n : ℕ} (𝒩 : ZMod n → Submodule K N)
    [DirectSum.Decomposition 𝒩] : (⨆ d : ZMod n, 𝒩 d) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro b _
  rw [← DirectSum.sum_support_decompose 𝒩 b]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ((DirectSum.decompose 𝒩 b d).2)

/-- Concatenation preserves `List.Forall₂`. -/
theorem forall₂_append {α β : Type*} {P : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ P xs₁ ys₁) (h₂ : List.Forall₂ P xs₂ ys₂) :
    List.Forall₂ P (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hx _ ih => exact List.Forall₂.cons hx ih

private theorem directSum_finset_sum_coe {ι : Type*}
    (M : ι → Submodule K N) (s : Finset ι) (g : ι → ⨁ j : ι, M j) (i : ι) :
    ((∑ j ∈ s, g j) i : N) = ∑ j ∈ s, ((g j) i : N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, Submodule.coe_add, ih]

omit [NeZero n] in
private theorem subalgRightIdeal_le_iSup_gradedRightPiece {r : ℕ} (hr : 1 ≤ r) :
    subalgRightIdeal K (zeroSubalgebra K 𝒩) r ≤ ⨆ i : ZMod n, gradedRightPiece 𝒩 r i := by
  let M := ⨆ i : ZMod n, gradedRightPiece 𝒩 r i
  have hM : IsRightIdealSubmodule K M := by
    intro z hz b
    have hb : b ∈ ⨆ d : ZMod n, 𝒩 d := by
      rw [iSup_graded_eq_top 𝒩]; exact Submodule.mem_top
    induction hb using Submodule.iSup_induction' with
    | mem d y hy =>
      induction hz using Submodule.iSup_induction' with
      | mem i u hu =>
        induction hu using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨a, ha, xs, degs, hxs, hsum, rfl⟩
          refine Submodule.mem_iSup_of_mem (i + d) (Submodule.subset_span ?_)
          refine ⟨a, ha, xs ++ [y], degs ++ [d],
            forall₂_append hxs (List.Forall₂.cons hy .nil), ?_, ?_⟩
          · simp [hsum]
          · rw [rightNormedProd_append, rightNormedProd_singleton]
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
        | smul c u _ hu => rw [smul_mul_assoc]; exact M.smul_mem c hu
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [add_mul]; exact M.add_mem hu hv
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact M.add_mem hu hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  refine (rightIdealGen_le_iff (R := K) hM).mpr fun a ha ↦ ?_
  refine Submodule.mem_iSup_of_mem (0 : ZMod n) (Submodule.subset_span ?_)
  exact ⟨a, ha, [], [], List.Forall₂.nil, rfl, rfl⟩

private theorem decompose_mem_gradedRightPiece {r : ℕ} (hr : 1 ≤ r) {z : N}
    (hz : z ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) r) (i : ZMod n) :
    ((DirectSum.decompose 𝒩 z) i : N) ∈ gradedRightPiece 𝒩 r i := by
  have hmem := subalgRightIdeal_le_iSup_gradedRightPiece 𝒩 hr hz
  clear hz
  have hdecomp : ∃ f : ZMod n → N, (∀ j, f j ∈ gradedRightPiece 𝒩 r j) ∧ ∑ j, f j = z := by
    induction hmem using Submodule.iSup_induction' with
    | mem j u hu =>
      classical
      refine ⟨fun k ↦ if k = j then u else 0, fun k ↦ ?_, by simp⟩
      dsimp only
      split_ifs with h
      · subst h; exact hu
      · exact Submodule.zero_mem _
    | zero => exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨f, hf, hsumf⟩
      rcases ihv with ⟨g, hg, hsumg⟩
      exact ⟨fun j ↦ f j + g j, fun j ↦ (gradedRightPiece 𝒩 r j).add_mem (hf j) (hg j),
        by rw [Finset.sum_add_distrib, hsumf, hsumg]⟩
  rcases hdecomp with ⟨f, hf, hsumf⟩
  let d : ⨁ j : ZMod n, 𝒩 j :=
    ∑ j : ZMod n, DirectSum.of (fun k ↦ 𝒩 k) j ⟨f j, gradedRightPiece_le_component 𝒩 hr j (hf j)⟩
  have hsymm_d : (DirectSum.decompose 𝒩).symm d = z := by
    simp only [d, DirectSum.decompose_symm_sum, DirectSum.decompose_symm_of]; exact hsumf
  have hd_eq : DirectSum.decompose 𝒩 z = d :=
    (DirectSum.decompose 𝒩).symm.injective
      ((hsymm_d.trans ((DirectSum.decompose 𝒩).symm_apply_apply z).symm).symm)
  have hdi : ((DirectSum.decompose 𝒩 z) i : N) = f i := by
    rw [hd_eq, directSum_finset_sum_coe 𝒩]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans ?_
    · simp [DirectSum.of_eq_of_ne _ _ _ hji.symm]
    · simp
  rw [hdi]; exact hf i

/-- **Corollary 2 (homogeneous piece decomposition)** (``, `main.tex:452-456`):
for `A = zeroSubalgebra K 𝒩` and `r ≥ 1`, `A^{\{r\}} ⊓ 𝒩 i` is spanned by right-normed products
`a x_1 ... x_k` with `a ∈ A^{[r]}` and `x_1, ..., x_k` homogeneous of total degree `i`. -/
theorem subalgRightIdeal_inf_graded_eq {r : ℕ} (hr : 1 ≤ r) (i : ZMod n) :
    subalgRightIdeal K (zeroSubalgebra K 𝒩) r ⊓ 𝒩 i =
      Submodule.span K {y : N | ∃ a ∈ subRightPower K (𝒩 0) r,
        ∃ (xs : List N) (degs : List (ZMod n)),
          List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs ∧
          degs.sum = i ∧ y = rightNormedProd a xs} := by
  let A := zeroSubalgebra K 𝒩
  refine le_antisymm ?_ ?_
  · intro z ⟨hzr, hzi⟩
    have hmem := decompose_mem_gradedRightPiece 𝒩 hr hzr i
    have hsame := DirectSum.decompose_of_mem_same 𝒩 hzi
    rw [← hsame]; exact hmem
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, xs, degs, hxs, hsum, rfl⟩
    refine ⟨?_, gradedRightPiece_le_component 𝒩 hr i
      (Submodule.subset_span ⟨a, ha, xs, degs, hxs, hsum, rfl⟩)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    clear hxs hsum
    induction xs using List.reverseRecOn with
    | nil => exact le_rightIdealGen _ ha
    | append_singleton xs x ih =>
      rw [rightNormedProd_append, rightNormedProd_singleton]
      exact isRightIdealSubmodule_subalgRightIdeal A (m + 1) _ ih x

private theorem forall₂_take {α β : Type*} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) (k : ℕ) :
    List.Forall₂ P (xs.take k) (ys.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hx _ ih =>
    cases k with
    | zero => simp
    | succ k => exact List.Forall₂.cons hx (ih k)

private theorem forall₂_drop {α β : Type*} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) (k : ℕ) :
    List.Forall₂ P (xs.drop k) (ys.drop k) := by
  induction h generalizing k with
  | nil => simp
  | cons hx htail ih =>
    cases k with
    | zero => exact List.Forall₂.cons hx htail
    | succ k => exact ih k

/-- **Corollary 2 (repaired homogeneous piece decomposition with sharp length bound)**
(``, `main.tex:452-456`): for `A = zeroSubalgebra K 𝒩` and `r ≥ 1`,
`A^{\{r\}} ⊓ 𝒩 i` is spanned by right-normed products `a x_1 ... x_k` with `a ∈ A^{[r]}`
and `x_1, ..., x_k` homogeneous of total degree `i` and length `k < n`. -/
theorem subalgRightIdeal_inf_graded_eq_length_lt {r : ℕ} (hr : 1 ≤ r) (i : ZMod n) :
    subalgRightIdeal K (zeroSubalgebra K 𝒩) r ⊓ 𝒩 i =
      Submodule.span K {y : N | ∃ a ∈ subRightPower K (𝒩 0) r,
        ∃ (xs : List N) (degs : List (ZMod n)),
          xs.length < n ∧
          List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs ∧
          degs.sum = i ∧ y = rightNormedProd a xs} := by
  refine le_antisymm ?_ ?_
  · rw [subalgRightIdeal_inf_graded_eq 𝒩 hr i, Submodule.span_le]
    suffices h : ∀ m : ℕ, ∀ (a : N), a ∈ subRightPower K (𝒩 0) r →
        ∀ (xs : List N) (degs : List (ZMod n)), xs.length = m →
          List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs → degs.sum = i →
            rightNormedProd a xs ∈
              Submodule.span K {y : N | ∃ a ∈ subRightPower K (𝒩 0) r,
                ∃ (xs : List N) (degs : List (ZMod n)),
                  xs.length < n ∧
                  List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs ∧
                  degs.sum = i ∧ y = rightNormedProd a xs} by
      rintro _ ⟨a, ha, xs, degs, hxs, hsum, rfl⟩
      exact h xs.length a ha xs degs rfl hxs hsum
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a ha xs degs hlen hxs hsum
      by_cases hlt : xs.length < n
      · exact Submodule.subset_span ⟨a, ha, xs, degs, hlt, hxs, hsum, rfl⟩
      · have hn_le : n ≤ xs.length := Nat.not_lt.mp hlt
        have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
          rw [ZMod.card, Fintype.card_fin]
          omega
        obtain ⟨p, q, hpq, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin (n + 1) ↦ (degs.take k.val).sum) hcard
        have huv : ∃ u v : ℕ, u < v ∧ v ≤ n ∧
            (degs.take u).sum = (degs.take v).sum := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt' | hlt'
          · exact ⟨p.val, q.val, hlt', Nat.le_of_lt_succ q.isLt, hpeq⟩
          · exact ⟨q.val, p.val, hlt', Nat.le_of_lt_succ p.isLt, hpeq.symm⟩
        rcases huv with ⟨u, v, huv, hvn, hsum_eq⟩
        let x₁ := xs.take u
        let x₂ := (xs.take v).drop u
        let x₃ := xs.drop v
        let d₁ := degs.take u
        let d₂ := (degs.take v).drop u
        let d₃ := degs.drop v
        have hx12 : x₁ ++ x₂ = xs.take v := by
          have hu_eq : (xs.take v).take u = x₁ := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt huv)]
          rw [← hu_eq, List.take_append_drop]
        have hx_split : (x₁ ++ x₂) ++ x₃ = xs := by
          rw [hx12, List.take_append_drop]
        have hd12 : d₁ ++ d₂ = degs.take v := by
          have hu_eq : (degs.take v).take u = d₁ := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt huv)]
          rw [← hu_eq, List.take_append_drop]
        have hd_split : (d₁ ++ d₂) ++ d₃ = degs := by
          rw [hd12, List.take_append_drop]
        have hd₂_sum : d₂.sum = 0 := by
          have hsum12 : d₁.sum + d₂.sum = (degs.take v).sum := by
            rw [← List.sum_append, hd12]
          rw [← hsum_eq] at hsum12
          exact add_left_cancel (hsum12.trans (add_zero d₁.sum).symm)
        have hx₁ : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) x₁ d₁ := forall₂_take hxs u
        have hx₂ : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) x₂ d₂ :=
          forall₂_drop (forall₂_take hxs v) u
        have hx₃ : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) x₃ d₃ := forall₂_drop hxs v
        have ha' : rightNormedProd a x₂ ∈ subRightPower K (𝒩 0) r :=
          rightNormedProd_mem_subRightPower_zero 𝒩 hr ha hx₂ hd₂_sum
        have hperm : xs.Perm (x₂ ++ (x₁ ++ x₃)) := by
          rw [← hx_split, ← List.append_assoc]
          exact (List.perm_append_comm (l₁ := x₁) (l₂ := x₂)).append_right x₃
        have hprod : rightNormedProd a xs =
            rightNormedProd (rightNormedProd a x₂) (x₁ ++ x₃) := by
          rw [rightNormedProd_perm a hperm, rightNormedProd_append]
        have hlen_lt : (x₁ ++ x₃).length < m := by
          have hx₂_pos : 0 < x₂.length := by
            simp only [x₂, List.length_drop, List.length_take]
            omega
          have hsum_len : (x₁ ++ x₃).length + x₂.length = xs.length := by
            have htot : ((x₁ ++ x₂) ++ x₃).length = xs.length := congrArg List.length hx_split
            simp only [List.length_append] at htot ⊢
            omega
          omega
        have hd₁₃_sum : (d₁ ++ d₃).sum = i := by
          have htot : ((d₁ ++ d₂) ++ d₃).sum = degs.sum := congrArg List.sum hd_split
          simp only [List.sum_append, hd₂_sum, add_zero] at htot ⊢
          exact htot.trans hsum
        rw [hprod]
        exact ih (x₁ ++ x₃).length hlen_lt (rightNormedProd a x₂) ha'
          (x₁ ++ x₃) (d₁ ++ d₃) rfl (forall₂_append hx₁ hx₃) hd₁₃_sum
  · rw [subalgRightIdeal_inf_graded_eq 𝒩 hr i]
    exact Submodule.span_mono fun y ⟨a, ha, xs, degs, _, hxs, hsum, hy⟩ ↦
      ⟨a, ha, xs, degs, hxs, hsum, hy⟩

/-- **Corollary 2 (zero component)** (``, `main.tex:458`):
`A^{\{r\}}_0 = A^{[r]}` for all `r ≥ 1`. -/
theorem subalgRightIdeal_inf_zero_eq {r : ℕ} (hr : 1 ≤ r) :
    subalgRightIdeal K (zeroSubalgebra K 𝒩) r ⊓ 𝒩 0 = subRightPower K (𝒩 0) r := by
  refine le_antisymm ?_ ?_
  · rw [subalgRightIdeal_inf_graded_eq 𝒩 hr 0, Submodule.span_le]
    rintro _ ⟨a, ha, xs, degs, hxs, hsum, rfl⟩
    exact rightNormedProd_mem_subRightPower_zero 𝒩 hr ha hxs hsum
  · refine le_inf ?_ ?_
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
      exact le_rightIdealGen _
    · have hle := subRightPower_component_le 𝒩 (0 : ZMod n) hr
      rwa [nsmul_zero] at hle

/-- Each `A^{\{r\}}` (`r ≥ 1`) is closed under projection onto homogeneous components `𝒩 i`. -/
theorem subalgRightIdeal_decompose_mem {r : ℕ} (hr : 1 ≤ r) {z : N}
    (hz : z ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) r) (i : ZMod n) :
    ((DirectSum.decompose 𝒩 z) i : N) ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) r := by
  have hmem_i : ((DirectSum.decompose 𝒩 z) i : N) ∈
      subalgRightIdeal K (zeroSubalgebra K 𝒩) r ⊓ 𝒩 i := by
    rw [subalgRightIdeal_inf_graded_eq 𝒩 hr i]
    exact decompose_mem_gradedRightPiece 𝒩 hr hz i
  exact hmem_i.1

/-- The two-sided ideal `A^{\{2\}}` inside the subalgebra `A^{\{1\}}`. -/
def stepOneTwoIdeal :
    NonAssocAlgebra.Ideal K
      (rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)) :=
  ⟨_, isTwoSidedIdealSubmodule_subalgRightIdeal_in_one (zeroSubalgebra K 𝒩) (by omega : 2 ≤ 2)⟩

/-- The `ZMod n`-graded quotient Novikov algebra `B = A^{\{1\}} / A^{\{2\}}` (``,
`main.tex:465-468`). -/
abbrev quotientStepOneTwo : Type _ :=
  rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1) ⧸
    stepOneTwoIdeal 𝒩

namespace QuotientStepOneTwo

/-- Surjective quotient projection `A^{\{1\}} →ₙₐ[K] B` (`B = A^{\{1\}} / A^{\{2\}}`). -/
def mk :
    rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1) →ₙₐ[K]
      quotientStepOneTwo 𝒩 :=
  (stepOneTwoIdeal 𝒩).mkQ

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- `QuotientStepOneTwo.mk 𝒩` is surjective. -/
theorem mk_surjective : Function.Surjective (mk 𝒩) :=
  (stepOneTwoIdeal 𝒩).mkQ_surjective

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- `QuotientStepOneTwo.mk 𝒩 x = 0 ↔ (x : N) ∈ A^{\{2\}}`. -/
theorem mk_eq_zero_iff
    {x : rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)} :
    mk 𝒩 x = 0 ↔ (x : N) ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) 2 :=
  NonAssocAlgebra.Ideal.mkQ_eq_zero_iff

/-- Homogeneous components `B_i` of `B = A^{\{1\}} / A^{\{2\}}` (`i : ZMod n`). -/
def grading (i : ZMod n) : Submodule K (quotientStepOneTwo 𝒩) :=
  (Submodule.comap
    (rightIdealSubalgebra
      (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)).toSubmodule.subtype
    (subalgRightIdeal K (zeroSubalgebra K 𝒩) 1 ⊓ 𝒩 i)).map
    (NonUnitalAlgHom.toLinearMap' K (mk 𝒩))

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- Membership characterization for `grading 𝒩 i`. -/
theorem mem_grading_iff {i : ZMod n} {y : quotientStepOneTwo 𝒩} :
    y ∈ grading 𝒩 i ↔
      ∃ x : rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1),
        (x : N) ∈ 𝒩 i ∧ mk 𝒩 x = y := by
  simp only [grading, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
    NonUnitalAlgHom.toLinearMap'_apply]
  exact ⟨fun ⟨x, ⟨_, hxi⟩, hmk⟩ ↦ ⟨x, hxi, hmk⟩, fun ⟨x, hxi, hmk⟩ ↦ ⟨x, ⟨x.2, hxi⟩, hmk⟩⟩

instance instGradedMul : SetLike.GradedMul (grading 𝒩) where
  mul_mem {i j a b} ha hb := by
    rcases (mem_grading_iff 𝒩).mp ha with ⟨x, hxi, rfl⟩
    rcases (mem_grading_iff 𝒩).mp hb with ⟨y, hyj, rfl⟩
    rw [← map_mul, mem_grading_iff]
    exact ⟨x * y, SetLike.GradedMul.mul_mem hxi hyj, rfl⟩

private def gradedProj
    (x : rightIdealSubalgebra (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1))
    (i : ZMod n) : grading 𝒩 i :=
  ⟨mk 𝒩 ⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
      subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩,
    (mem_grading_iff 𝒩).mpr
      ⟨⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
          subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩,
        ((DirectSum.decompose 𝒩 (x : N)) i).2, rfl⟩⟩

/-- Linear decomposition map `A^{\{1\}} / A^{\{2\}} →ₗ[K] ⨁ i : ZMod n, B_i`. -/
def decompLinear : quotientStepOneTwo 𝒩 →ₗ[K] ⨁ i : ZMod n, grading 𝒩 i :=
  Submodule.liftQ _
    { toFun := fun x ↦
        ∑ i : ZMod n, DirectSum.lof K (ZMod n) (fun j ↦ grading 𝒩 j) i (gradedProj 𝒩 x i)
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_add]; congr 1; ext
        have hdec : ((DirectSum.decompose 𝒩 ((x + y : _) : N)) i : N) =
            ((DirectSum.decompose 𝒩 (x : N)) i : N) + ((DirectSum.decompose 𝒩 (y : N)) i : N) := by
          simp only [NonUnitalSubalgebra.coe_add, DirectSum.decompose_add, DirectSum.add_apply,
            Submodule.coe_add]
        have hsub :
            (⟨((DirectSum.decompose 𝒩 ((x + y : _) : N)) i : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl (x + y).2 i⟩ :
              rightIdealSubalgebra
                (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)) =
            ⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩ +
            ⟨((DirectSum.decompose 𝒩 (y : N)) i : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl y.2 i⟩ :=
          Subtype.ext hdec
        change mk 𝒩 _ = mk 𝒩 _ + mk 𝒩 _
        rw [hsub, map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← map_smul]; congr 1; ext
        have hdec : ((DirectSum.decompose 𝒩 ((c • x : _) : N)) i : N) =
            c • ((DirectSum.decompose 𝒩 (x : N)) i : N) := by
          have hsm : DirectSum.decompose 𝒩 (c • (x : N)) = c • DirectSum.decompose 𝒩 (x : N) :=
            map_smul (DirectSum.decomposeLinearEquiv 𝒩) c (x : N)
          rw [NonUnitalSubalgebra.coe_smul, hsm, DirectSum.smul_apply, Submodule.coe_smul]
        have hsub :
            (⟨((DirectSum.decompose 𝒩 ((c • x : _) : N)) i : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl (c • x).2 i⟩ :
              rightIdealSubalgebra
                (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)) =
            c • ⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩ :=
          Subtype.ext hdec
        change mk 𝒩 _ = c • mk 𝒩 _
        rw [hsub, map_smul] }
    (by
      intro x hx
      change (x : N) ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) 2 at hx
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : mk 𝒩 ⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
          subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩ = 0 := by
        rw [mk_eq_zero_iff]
        exact subalgRightIdeal_decompose_mem 𝒩 (by omega : 1 ≤ 2) hx i
      have hsub : gradedProj 𝒩 x i = 0 := Subtype.ext h0
      rw [hsub, map_zero])

instance instDecomposition : DirectSum.Decomposition (grading 𝒩) :=
  DirectSum.Decomposition.ofLinearMap (ℳ := grading 𝒩) (decompLinear 𝒩)
    (by
      classical
      refine LinearMap.ext fun y ↦ ?_
      rcases mk_surjective 𝒩 y with ⟨x, rfl⟩
      change DirectSum.coeLinearMap (grading 𝒩) (decompLinear 𝒩 (mk 𝒩 x)) = mk 𝒩 x
      have hd : decompLinear 𝒩 (mk 𝒩 x) =
          ∑ i : ZMod n, DirectSum.lof K (ZMod n) (fun j ↦ grading 𝒩 j) i (gradedProj 𝒩 x i) := rfl
      rw [hd, map_sum]
      simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      change ∑ i : ZMod n, mk 𝒩 ⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
        subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩ = mk 𝒩 x
      rw [← map_sum]
      congr 1; apply Subtype.ext
      have hcoe_sum : ∀ s : Finset (ZMod n),
          Subtype.val (∑ i ∈ s, (⟨((DirectSum.decompose 𝒩 (x : N)) i : N),
            subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 i⟩ :
            rightIdealSubalgebra
              (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1))) =
          ∑ i ∈ s, ((DirectSum.decompose 𝒩 (x : N)) i : N) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (_ + ·) ih
      change Subtype.val (∑ i ∈ Finset.univ, _) = (x : N)
      rw [hcoe_sum, ← Finset.sum_subset (Finset.subset_univ (DirectSum.decompose 𝒩 (x : N)).support)
        (fun i _ hi ↦ by rw [DFinsupp.notMem_support_iff] at hi; simp [hi])]
      exact DirectSum.sum_support_decompose 𝒩 (x : N))
    (by
      refine DirectSum.linearMap_ext (R := K) fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      rcases (mem_grading_iff 𝒩).mp hy with ⟨x, hxi, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      change decompLinear 𝒩 (mk 𝒩 x) =
        DirectSum.lof K (ZMod n) (fun j ↦ grading 𝒩 j) i ⟨mk 𝒩 x, hy⟩
      have hd : decompLinear 𝒩 (mk 𝒩 x) =
          ∑ j : ZMod n, DirectSum.lof K (ZMod n) (fun k ↦ grading 𝒩 k) j (gradedProj 𝒩 x j) := rfl
      rw [hd]
      have hdec : DirectSum.decompose 𝒩 (x : N) = DirectSum.of (fun j ↦ 𝒩 j) i ⟨(x : N), hxi⟩ := by
        rw [← DirectSum.lof_eq_of K]
        exact DirectSum.decompose_of_mem 𝒩 hxi
      rw [Finset.sum_eq_single i]
      · apply congrArg (DirectSum.lof K (ZMod n) (fun j ↦ grading 𝒩 j) i)
        apply Subtype.ext; apply congrArg (mk 𝒩); apply Subtype.ext
        exact DirectSum.decompose_of_mem_same 𝒩 hxi
      · intro j _ hji
        have h0 : ((DirectSum.decompose 𝒩 (x : N)) j : N) = 0 := by
          rw [hdec]
          change ((DirectSum.of (fun k ↦ ↥(𝒩 k)) i ⟨(x : N), hxi⟩) j : N) = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hji]; rfl
        have hmk0 : mk 𝒩 ⟨((DirectSum.decompose 𝒩 (x : N)) j : N),
            subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 j⟩ = 0 := by
          have : (⟨((DirectSum.decompose 𝒩 (x : N)) j : N),
              subalgRightIdeal_decompose_mem 𝒩 le_rfl x.2 j⟩ :
              rightIdealSubalgebra
                (isRightIdealSubmodule_subalgRightIdeal (zeroSubalgebra K 𝒩) 1)) = 0 :=
            Subtype.ext h0
          rw [this, map_zero]
        have hsub0 : gradedProj 𝒩 x j = 0 := Subtype.ext hmk0
        rw [hsub0, map_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i)))

/-- The two-sided ideal `A^2` inside the `0`-component subalgebra `A = N_0`. -/
def zeroSquareIdeal : NonAssocAlgebra.Ideal K (zeroSubalgebra K 𝒩) :=
  ⟨rightPower K (zeroSubalgebra K 𝒩) 2,
    LeftNovikovAlgebra.isTwoSidedIdealSubmodule_rightPower
      (R := K) (A := zeroSubalgebra K 𝒩) 2⟩

/-- **Lemma 4 (i)** (``, `main.tex:474`): `B_0` is canonically isomorphic as a
non-unital `K`-algebra to `A / A^2`. -/
noncomputable def zeroEquiv :
    (zeroSubalgebra K 𝒩 ⧸ zeroSquareIdeal 𝒩) ≃ₙₐ[K] zeroSubalgebra K (grading 𝒩) := by
  let A := zeroSubalgebra K 𝒩
  let I₂ := zeroSquareIdeal 𝒩
  let f : A →ₙₐ[K] zeroSubalgebra K (grading 𝒩) :=
    { toFun := fun a ↦ ⟨mk 𝒩 ⟨(a : N), le_rightIdealGen _ a.2⟩,
        (mem_grading_iff 𝒩).mpr ⟨⟨(a : N), le_rightIdealGen _ a.2⟩, a.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (mk 𝒩))
      map_add' := fun a b ↦ Subtype.ext (map_add (mk 𝒩)
        ⟨(a : N), le_rightIdealGen _ a.2⟩ ⟨(b : N), le_rightIdealGen _ b.2⟩)
      map_mul' := fun a b ↦ Subtype.ext (map_mul (mk 𝒩)
        ⟨(a : N), le_rightIdealGen _ a.2⟩ ⟨(b : N), le_rightIdealGen _ b.2⟩)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (mk 𝒩) r
        ⟨(a : N), le_rightIdealGen _ a.2⟩) }
  have hker : ∀ a : A, f a = 0 ↔ a ∈ I₂ := by
    intro a
    rw [Subtype.ext_iff]
    change mk 𝒩 ⟨(a : N), le_rightIdealGen _ a.2⟩ = 0 ↔ a ∈ rightPower K A 2
    rw [mk_eq_zero_iff]
    have h1 : (a : N) ∈ subalgRightIdeal K A 2 ↔
        (a : N) ∈ subalgRightIdeal K A 2 ⊓ 𝒩 0 :=
      ⟨fun h ↦ ⟨h, a.2⟩, fun h ↦ h.1⟩
    rw [h1, subalgRightIdeal_inf_zero_eq 𝒩 (by omega)]
    have hmap : (a : N) ∈ Submodule.map A.toSubmodule.subtype (rightPower K A 2) ↔
        a ∈ rightPower K A 2 :=
      ⟨fun ⟨b, hb, hba⟩ ↦ Subtype.ext hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
    rw [rightPower_map_subtype K A (by omega : 1 ≤ 2)] at hmap
    exact hmap
  let φ := I₂.liftQ f fun a ha ↦ NonAssocAlgebra.Ideal.mem_ker.mpr ((hker a).mpr ha)
  refine
    { toFun := φ
      invFun := fun y ↦
        I₂.mkQ ⟨(((mem_grading_iff 𝒩).mp
            ((mem_zeroSubalgebra_iff K).mp y.2)).choose : N),
          ((mem_grading_iff 𝒩).mp
            ((mem_zeroSubalgebra_iff K).mp y.2)).choose_spec.1⟩
      left_inv := fun q ↦ by
        rcases I₂.mkQ_surjective q with ⟨a, rfl⟩
        have hφ : φ (I₂.mkQ a) = f a := NonAssocAlgebra.Ideal.liftQ_mkQ I₂ f _ a
        have hmk := ((mem_grading_iff 𝒩).mp
          ((mem_zeroSubalgebra_iff K).mp (φ (I₂.mkQ a)).2)).choose_spec.2
        rw [hφ] at hmk
        have heq_sub : ((mem_grading_iff 𝒩).mp
            ((mem_zeroSubalgebra_iff K).mp (φ (I₂.mkQ a)).2)).choose -
            ⟨(a : N), le_rightIdealGen _ a.2⟩ ∈
            Submodule.comap
              (rightIdealSubalgebra
                (isRightIdealSubmodule_subalgRightIdeal A 1)).toSubmodule.subtype
              (subalgRightIdeal K A 2) := by
          rw [Submodule.mem_comap, Submodule.coe_subtype, ← mk_eq_zero_iff, map_sub, sub_eq_zero]
          exact hmk
        apply Quotient.sound
        change Submodule.quotientRel I₂.toSubmodule _ _
        rw [Submodule.quotientRel_def]
        exact (hker _).mp (Subtype.ext (by
          change mk 𝒩 _ = 0
          rw [mk_eq_zero_iff]; exact heq_sub))
      right_inv := fun y ↦ by
        dsimp only [φ]
        rw [NonAssocAlgebra.Ideal.liftQ_mkQ]
        ext
        exact ((mem_grading_iff 𝒩).mp ((mem_zeroSubalgebra_iff K).mp y.2)).choose_spec.2
      map_mul' := φ.map_mul'
      map_add' := φ.map_add'
      map_smul' := φ.map_smul' }

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- **Lemma 4 (ii)** (``, `main.tex:476`): `B * B_0 = 0`. -/
theorem mul_zero_component_eq_bot :
    mulSubmodule K (⊤ : Submodule K (quotientStepOneTwo 𝒩)) (grading 𝒩 0) = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff]
  intro y _ z hz
  rcases mk_surjective 𝒩 y with ⟨u, rfl⟩
  rcases (mem_grading_iff 𝒩).mp hz with ⟨v, hv0, rfl⟩
  rw [← map_mul, Submodule.mem_bot, mk_eq_zero_iff]
  have hmem : (u : N) * (v : N) ∈ mulSubmodule K (subalgRightIdeal K (zeroSubalgebra K 𝒩) 1)
      (zeroSubalgebra K 𝒩).toSubmodule :=
    mul_mem_mulSubmodule u.2 hv0
  rwa [← subalgRightIdeal_succ_eq_mul K (zeroSubalgebra K 𝒩) le_rfl] at hmem

/-- **Lemma 4 (iii)** (``, `main.tex:478`): `x ∘ y = xy + yx = 0` for any `x ∈ B_i`
and `y ∈ B_{-i}`. -/
theorem jordanProd_eq_zero (i : ZMod n) {x y : quotientStepOneTwo 𝒩}
    (hx : x ∈ grading 𝒩 i) (hy : y ∈ grading 𝒩 (-i)) :
    jordanProd x y = 0 := by
  rcases (mem_grading_iff 𝒩).mp hx with ⟨u, hui, rfl⟩
  rcases (mem_grading_iff 𝒩).mp hy with ⟨v, hvi, rfl⟩
  have hu_mem : (u : N) ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) 1 ⊓ 𝒩 i := ⟨u.2, hui⟩
  have hv_mem : (v : N) ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) 1 ⊓ 𝒩 (-i) := ⟨v.2, hvi⟩
  rw [subalgRightIdeal_inf_graded_eq 𝒩 le_rfl i] at hu_mem
  rw [subalgRightIdeal_inf_graded_eq 𝒩 le_rfl (-i)] at hv_mem
  have h1 : ∀ u₀ ∈ Submodule.span K {w : N | ∃ a ∈ subRightPower K (𝒩 0) 1,
      ∃ (xs : List N) (degs : List (ZMod n)),
        List.Forall₂ (fun z d ↦ z ∈ 𝒩 d) xs degs ∧
        degs.sum = i ∧ w = rightNormedProd a xs},
      ∀ v₀ ∈ Submodule.span K {w : N | ∃ b ∈ subRightPower K (𝒩 0) 1,
      ∃ (ys : List N) (degs : List (ZMod n)),
        List.Forall₂ (fun z d ↦ z ∈ 𝒩 d) ys degs ∧
        degs.sum = -i ∧ w = rightNormedProd b ys},
      jordanProd u₀ v₀ ∈ subalgRightIdeal K (zeroSubalgebra K 𝒩) 2 := by
    intro u₀ hu₀ v₀ hv₀
    induction hu₀ using Submodule.span_induction with
    | mem _ hu' =>
      rcases hu' with ⟨a, ha, xs, degsx, hxs, hsumx, rfl⟩
      induction hv₀ using Submodule.span_induction with
      | mem _ hv' =>
        rcases hv' with ⟨b, hb, ys, degsy, hys, hsumy, rfl⟩
        rw [jordanProd_rightNormedProd]
        have hc : rightNormedProd b (xs ++ ys) ∈ 𝒩 0 := by
          have hmem := rightNormedProd_mem_graded 𝒩 hb (forall₂_append hxs hys)
          rw [List.sum_append, hsumx, hsumy, add_neg_cancel, zero_add] at hmem
          exact hmem
        have hac : a * rightNormedProd b (xs ++ ys) ∈ subRightPower K (𝒩 0) 2 := by
          rw [subRightPower_succ K (𝒩 0) le_rfl, subRightPower_one]
          exact mul_mem_mulSubmodule ha hc
        have hca : rightNormedProd b (xs ++ ys) * a ∈ subRightPower K (𝒩 0) 2 := by
          rw [subRightPower_succ K (𝒩 0) le_rfl, subRightPower_one]
          exact mul_mem_mulSubmodule hc ha
        rw [jordanProd_apply]
        exact (subalgRightIdeal K (zeroSubalgebra K 𝒩) 2).add_mem
          (le_rightIdealGen _ hac) (le_rightIdealGen _ hca)
      | zero => simp [jordanProd_apply]
      | add p q _ _ hp hq =>
        have hadd : jordanProd (rightNormedProd a xs) (p + q) =
            jordanProd (rightNormedProd a xs) p + jordanProd (rightNormedProd a xs) q := by
          simp only [jordanProd_apply, mul_add, add_mul]; abel
        rw [hadd]; exact (subalgRightIdeal K (zeroSubalgebra K 𝒩) 2).add_mem hp hq
      | smul r p _ hp =>
        have hsmul : jordanProd (rightNormedProd a xs) (r • p) =
            r • jordanProd (rightNormedProd a xs) p := by
          simp only [jordanProd_apply, mul_smul_comm, smul_mul_assoc]; rw [smul_add]
        rw [hsmul]; exact (subalgRightIdeal K (zeroSubalgebra K 𝒩) 2).smul_mem r hp
    | zero => simp [jordanProd_apply]
    | add p q _ _ hp hq =>
      have hadd : jordanProd (p + q) v₀ = jordanProd p v₀ + jordanProd q v₀ := by
        simp only [jordanProd_apply, add_mul, mul_add]; abel
      rw [hadd]; exact (subalgRightIdeal K (zeroSubalgebra K 𝒩) 2).add_mem hp hq
    | smul r p _ hp =>
      have hsmul : jordanProd (r • p) v₀ = r • jordanProd p v₀ := by
        simp only [jordanProd_apply, smul_mul_assoc, mul_smul_comm]; rw [smul_add]
      rw [hsmul]; exact (subalgRightIdeal K (zeroSubalgebra K 𝒩) 2).smul_mem r hp
  have hj : jordanProd (mk 𝒩 u) (mk 𝒩 v) =
      mk 𝒩 ⟨jordanProd (u : N) (v : N),
        (subalgRightIdeal K (zeroSubalgebra K 𝒩) 1).add_mem
          (isRightIdealSubmodule_subalgRightIdeal _ 1 _ u.2 _)
          (isRightIdealSubmodule_subalgRightIdeal _ 1 _ v.2 _)⟩ := by
    simp only [jordanProd_apply, ← map_mul, ← map_add]; rfl
  rw [hj, mk_eq_zero_iff]
  exact h1 _ hu_mem _ hv_mem

end QuotientStepOneTwo

end ZModGradedStructure

end Papers.arxiv_2103_07464
