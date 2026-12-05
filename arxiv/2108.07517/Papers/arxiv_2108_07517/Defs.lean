module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Strict Interlacing, Stieltjes Interlacing, and Quasi-Orthogonal Polynomials

Foundational definitions and root-counting theorems for strict interlacing of finite real sets and
real polynomials, restricted root interlacing on subsets of `ℝ`, Stieltjes interlacing, and
quasi-orthogonal polynomials and sequences with respect to positive weights.

## Main declarations

- `StrictInterlacesSets`, `strictInterlacesSets_of_strictMono_succ`,
  `strictInterlacesSets_of_strictMono_eq`,
  `strictInterlacesSets_iff_existsUnique_of_card_succ`,
  `strictInterlacesSets_iff_existsUnique_of_card_eq`
- `rootsIn`, `StrictInterlaces`, `StrictInterlacesOn`,
  `strictInterlaces_iff_hasInterlacingRoots`, `strictInterlacesOn_univ_iff`
- `exists_root_mem_Ioo_of_eval_mul_neg`, `splits_nodup_of_exists_root_mem_Ioo`,
  `splits_nodup_of_eval_mul_neg`, `strictInterlaces_of_eval_mul_neg`,
  `eval_eq_prod_of_monic_splits_nodup`, `eval_sign_of_monic_splits_nodup`,
  `eval_pos_of_monic_splits_nodup`, `eval_sign_of_monic_splits_nodup_of_forall_lt`,
  `eval_sign_of_monic_splits_nodup_of_interlaces`, `StieltjesInterlaces`,
  `not_stieltjesInterlaces_of_root_notMem_Ioo`
- `IsQuasiOrthogonalPolyOn`, `IsQuasiOrthogonalSeqOn`,
  `IsQuasiOrthogonalPolyOn.integral_eval_mul_eq_zero`,
  `IsQuasiOrthogonalSeqOn.integral_eval_mul_eval_eq_zero`,
  `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn`,
  `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioo`,
  `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioi`,
  `IsQuasiOrthogonalPolyOn.splits_nodup_roots_subset_of_order_zero`,
  `IsQuasiOrthogonalPolyOn.splits_nodup_mem_Ioo_of_order_zero`,
  `IsQuasiOrthogonalPolyOn.splits_nodup_pos_of_order_zero`

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - `main.tex:43-44, 77`:
    `IsQuasiOrthogonalPolyOn.splits_nodup_roots_subset_of_order_zero`,
    `IsQuasiOrthogonalPolyOn.splits_nodup_mem_Ioo_of_order_zero`,
    `IsQuasiOrthogonalPolyOn.splits_nodup_pos_of_order_zero`.
  - `main.tex:45-49`: `StrictInterlacesSets`,
    `strictInterlacesSets_iff_existsUnique_of_card_succ`,
    `strictInterlacesSets_iff_existsUnique_of_card_eq`, `StrictInterlaces`,
    `strictInterlaces_iff_hasInterlacingRoots`, `StrictInterlacesOn`.
  - `main.tex:50-59`: `StieltjesInterlaces`, `not_stieltjesInterlaces_of_root_notMem_Ioo`.
  - ``, `\eqref{s1e1}`, `main.tex:63-77`:
    `IsQuasiOrthogonalPolyOn`, `IsQuasiOrthogonalSeqOn`,
    `IsQuasiOrthogonalSeqOn.integral_eval_mul_eval_eq_zero`,
    `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn`,
    `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioo`,
    `IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07517

open Finset Polynomial

/-! ### Strict interlacing of finite real sets -/

/-- Two finite sets `A, B : Finset ℝ` strictly interlace (`StrictInterlacesSets A B`) if they are
disjoint and their ascending sorted enumerations `a = A.sort (· ≤ ·)` and `b = B.sort (· ≤ ·)`
alternate strictly, with lengths differing by at most `1`. -/
def StrictInterlacesSets (A B : Finset ℝ) : Prop :=
  let a := A.sort (· ≤ ·)
  let b := B.sort (· ≤ ·)
  Disjoint A B ∧
    ((b.length = a.length + 1 ∧
        ∀ (i : ℕ) (hi : i < a.length) (hb0 : i < b.length) (hb1 : i + 1 < b.length),
          b[i] < a[i] ∧ a[i] < b[i + 1]) ∨
      (a.length = b.length + 1 ∧
        ∀ (i : ℕ) (hi : i < b.length) (ha0 : i < a.length) (ha1 : i + 1 < a.length),
          a[i] < b[i] ∧ b[i] < a[i + 1]) ∨
      (a.length = b.length ∧
        (((∀ (i : ℕ) (ha : i < a.length) (hb : i < b.length), a[i] < b[i]) ∧
            ∀ (i : ℕ) (hb : i < b.length) (ha : i + 1 < a.length), b[i] < a[i + 1]) ∨
          ((∀ (i : ℕ) (hb : i < b.length) (ha : i < a.length), b[i] < a[i]) ∧
            ∀ (i : ℕ) (ha : i < a.length) (hb : i + 1 < b.length), a[i] < b[i + 1]))))

lemma strictInterlacesSets_def (A B : Finset ℝ) :
    StrictInterlacesSets A B =
      (let a := A.sort (· ≤ ·)
      let b := B.sort (· ≤ ·)
      Disjoint A B ∧
        ((b.length = a.length + 1 ∧
            ∀ (i : ℕ) (hi : i < a.length) (hb0 : i < b.length) (hb1 : i + 1 < b.length),
              b[i] < a[i] ∧ a[i] < b[i + 1]) ∨
          (a.length = b.length + 1 ∧
            ∀ (i : ℕ) (hi : i < b.length) (ha0 : i < a.length) (ha1 : i + 1 < a.length),
              a[i] < b[i] ∧ b[i] < a[i + 1]) ∨
          (a.length = b.length ∧
            (((∀ (i : ℕ) (ha : i < a.length) (hb : i < b.length), a[i] < b[i]) ∧
                ∀ (i : ℕ) (hb : i < b.length) (ha : i + 1 < a.length), b[i] < a[i + 1]) ∨
              ((∀ (i : ℕ) (hb : i < b.length) (ha : i < a.length), b[i] < a[i]) ∧
                ∀ (i : ℕ) (ha : i < a.length) (hb : i + 1 < b.length), a[i] < b[i + 1]))))) := rfl

@[simp, grind =] lemma strictInterlacesSets_iff (A B : Finset ℝ) :
    StrictInterlacesSets A B ↔
      Disjoint A B ∧
        (((B.sort (· ≤ ·)).length = (A.sort (· ≤ ·)).length + 1 ∧
            ∀ (i : ℕ) (hi : i < (A.sort (· ≤ ·)).length) (hb0 : i < (B.sort (· ≤ ·)).length)
              (hb1 : i + 1 < (B.sort (· ≤ ·)).length),
              (B.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[i] ∧
                (A.sort (· ≤ ·))[i] < (B.sort (· ≤ ·))[i + 1]) ∨
          ((A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length + 1 ∧
            ∀ (i : ℕ) (hi : i < (B.sort (· ≤ ·)).length) (ha0 : i < (A.sort (· ≤ ·)).length)
              (ha1 : i + 1 < (A.sort (· ≤ ·)).length),
              (A.sort (· ≤ ·))[i] < (B.sort (· ≤ ·))[i] ∧
                (B.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[i + 1]) ∨
          ((A.sort (· ≤ ·)).length = (B.sort (· ≤ ·)).length ∧
            (((∀ (i : ℕ) (ha : i < (A.sort (· ≤ ·)).length) (hb : i < (B.sort (· ≤ ·)).length),
                  (A.sort (· ≤ ·))[i] < (B.sort (· ≤ ·))[i]) ∧
                ∀ (i : ℕ) (hb : i < (B.sort (· ≤ ·)).length)
                  (ha : i + 1 < (A.sort (· ≤ ·)).length),
                  (B.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[i + 1]) ∨
              ((∀ (i : ℕ) (hb : i < (B.sort (· ≤ ·)).length) (ha : i < (A.sort (· ≤ ·)).length),
                  (B.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[i]) ∧
                ∀ (i : ℕ) (ha : i < (A.sort (· ≤ ·)).length)
                  (hb : i + 1 < (B.sort (· ≤ ·)).length),
                  (A.sort (· ≤ ·))[i] < (B.sort (· ≤ ·))[i + 1])))) := Iff.rfl

/-- Strictly interlacing finite real sets are disjoint. -/
lemma StrictInterlacesSets.disjoint {A B : Finset ℝ} (h : StrictInterlacesSets A B) :
    Disjoint A B := h.1

/-- Strict interlacing of finite real sets is symmetric. -/
lemma StrictInterlacesSets.symm {A B : Finset ℝ} (h : StrictInterlacesSets A B) :
    StrictInterlacesSets B A := by
  rcases h with ⟨hdisj, h1 | h2 | ⟨hlen, h3a | h3b⟩⟩
  · exact ⟨hdisj.symm, Or.inr (Or.inl h1)⟩
  · exact ⟨hdisj.symm, Or.inl h2⟩
  · exact ⟨hdisj.symm, Or.inr (Or.inr ⟨hlen.symm, Or.inr h3a⟩)⟩
  · exact ⟨hdisj.symm, Or.inr (Or.inr ⟨hlen.symm, Or.inl h3b⟩)⟩

/-- Commutativity equivalence for strict interlacing of finite real sets. -/
lemma strictInterlacesSets_comm {A B : Finset ℝ} :
    StrictInterlacesSets A B ↔ StrictInterlacesSets B A :=
  ⟨StrictInterlacesSets.symm, StrictInterlacesSets.symm⟩

private lemma getElem_sort_le (A : Finset ℝ) {i j : ℕ}
    (hi : i < (A.sort (· ≤ ·)).length) (hj : j < (A.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (A.sort (· ≤ ·))[i] ≤ (A.sort (· ≤ ·))[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (A.pairwise_sort (· ≤ ·)) i j hi hj)

private lemma getElem_sort_strictMono (A : Finset ℝ) {i j : ℕ}
    (hi : i < (A.sort (· ≤ ·)).length) (hj : j < (A.sort (· ≤ ·)).length) (hij : i < j) :
    (A.sort (· ≤ ·))[i] < (A.sort (· ≤ ·))[j] := by
  refine lt_of_le_of_ne (getElem_sort_le A hi hj hij.le) fun heq ↦ ?_
  have := (List.Nodup.getElem_inj_iff (A.sort_nodup (· ≤ ·))).mp heq
  omega

private lemma sort_eq_ofFn_of_strictMono {n : ℕ} {A : Finset ℝ} {f : Fin n → ℝ}
    (hf : StrictMono f) (hA : ∀ x, x ∈ A ↔ ∃ i, f i = x) :
    A.sort (· ≤ ·) = List.ofFn f := by
  have hpw : (List.ofFn f).Pairwise (· ≤ ·) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.getElem_ofFn]
    exact (hf (show (⟨i, by simpa using hi⟩ : Fin n) < ⟨j, by simpa using hj⟩ from hij)).le
  have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf.injective
  have hperm : (A.sort (· ≤ ·)).Perm (List.ofFn f) := by
    refine (List.perm_ext_iff_of_nodup (A.sort_nodup (· ≤ ·)) hnd).mpr fun x ↦ ?_
    rw [Finset.mem_sort, hA, List.mem_ofFn]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (A.pairwise_sort (· ≤ ·)) hpw

/-- Constructs `StrictInterlacesSets A B` from strictly monotone enumerations `a : Fin n → ℝ` of
`A` and `b : Fin (n + 1) → ℝ` of `B` satisfying `b i.castSucc < a i < b i.succ`. -/
theorem strictInterlacesSets_of_strictMono_succ {n : ℕ} {A B : Finset ℝ}
    {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (ha : StrictMono a) (hb : StrictMono b)
    (hA : ∀ x, x ∈ A ↔ ∃ i, a i = x) (hB : ∀ x, x ∈ B ↔ ∃ j, b j = x)
    (hinter : ∀ i : Fin n, b i.castSucc < a i ∧ a i < b i.succ) :
    StrictInterlacesSets A B := by
  have hAsort := sort_eq_ofFn_of_strictMono ha hA
  have hBsort := sort_eq_ofFn_of_strictMono hb hB
  refine ⟨Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_,
    Or.inl ⟨by simp [hAsort, hBsort], fun i hi hb0 hb1 ↦ ?_⟩⟩
  · rcases (hA x).mp hxA with ⟨i, rfl⟩
    rcases (hB (a i)).mp hxB with ⟨j, hj⟩
    by_cases hji : j.val ≤ i.val
    · have hle : b j ≤ b i.castSucc := hb.monotone (Fin.le_def.mpr (by simpa using hji))
      linarith [(hinter i).1]
    · have hle : b i.succ ≤ b j := hb.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega))
      linarith [(hinter i).2]
  · have hi' : i < n := by simpa [hAsort] using hi
    simp only [hAsort, hBsort, List.getElem_ofFn]
    exact hinter ⟨i, hi'⟩

/-- Constructs `StrictInterlacesSets A B` from equal-length strictly monotone enumerations
`a b : Fin n → ℝ` of `A` and `B` satisfying `a i < b i` and `b i < a (i + 1)`. -/
theorem strictInterlacesSets_of_strictMono_eq {n : ℕ} {A B : Finset ℝ} {a b : Fin n → ℝ}
    (ha : StrictMono a) (hb : StrictMono b)
    (hA : ∀ x, x ∈ A ↔ ∃ i, a i = x) (hB : ∀ x, x ∈ B ↔ ∃ j, b j = x)
    (hinter : (∀ i : Fin n, a i < b i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n), b i < a ⟨i.val + 1, hi⟩) :
    StrictInterlacesSets A B := by
  have hAsort := sort_eq_ofFn_of_strictMono ha hA
  have hBsort := sort_eq_ofFn_of_strictMono hb hB
  refine ⟨Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_,
    Or.inr (Or.inr ⟨by simp [hAsort, hBsort], Or.inl ⟨?_, ?_⟩⟩)⟩
  · rcases (hA x).mp hxA with ⟨i, rfl⟩
    rcases (hB (a i)).mp hxB with ⟨j, hj⟩
    by_cases hij : i.val ≤ j.val
    · have hle : b i ≤ b j := hb.monotone hij
      linarith [hinter.1 i]
    · have hj1 : j.val + 1 < n := by omega
      have hle : a ⟨j.val + 1, hj1⟩ ≤ a i :=
        ha.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hij)))
      linarith [hinter.2 j hj1]
  · intro i hiA hiB
    have hi' : i < n := by simpa [hAsort] using hiA
    simp only [hAsort, hBsort, List.getElem_ofFn]
    exact hinter.1 ⟨i, hi'⟩
  · intro i hiB hiA1
    have hi1 : i + 1 < n := by simpa [hAsort] using hiA1
    have hi' : i < n := by omega
    simp only [hAsort, hBsort, List.getElem_ofFn]
    exact hinter.2 ⟨i, hi'⟩ hi1

/-- When `B.card = A.card + 1`, `A` and `B` strictly interlace if and only if between any two
consecutive sorted elements of `B` there lies a unique element of `A`. -/
theorem strictInterlacesSets_iff_existsUnique_of_card_succ {A B : Finset ℝ}
    (hcard : B.card = A.card + 1) :
    StrictInterlacesSets A B ↔
      ∀ (i : ℕ) (hi : i + 1 < (B.sort (· ≤ ·)).length),
        ∃! x, x ∈ A ∧ (B.sort (· ≤ ·))[i] < x ∧ x < (B.sort (· ≤ ·))[i + 1] := by
  have ha_len : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have hb_len : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  refine ⟨fun h i hi ↦ ?_, fun huniq ↦ ?_⟩
  · rcases h with ⟨_, ⟨_, hlt⟩ | ⟨hlen, _⟩ | ⟨hlen, _⟩⟩
    · have hiA : i < (A.sort (· ≤ ·)).length := by omega
      have hb0 : i < (B.sort (· ≤ ·)).length := by omega
      refine ⟨(A.sort (· ≤ ·))[i],
        ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiA),
          (hlt i hiA hb0 hi).1, (hlt i hiA hb0 hi).2⟩,
        fun x ⟨hxA, hbx, hxb⟩ ↦ ?_⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxA) with ⟨j, hj, rfl⟩
      by_cases hji : j < i
      · have h1 := (hlt j hj (by omega) (by omega)).2
        have h2 := getElem_sort_le B (by omega) hb0 (by omega : j + 1 ≤ i)
        linarith
      · by_cases hij : i < j
        · have h1 := (hlt j hj (by omega) (by omega)).1
          have h2 := getElem_sort_le B hi (by omega) (by omega : i + 1 ≤ j)
          linarith
        · have hjeq : j = i := by omega
          simp [hjeq]
    · omega
    · omega
  · classical
    let f : Fin A.card → ℝ := fun i ↦ (huniq i.val (by omega)).choose
    have hf_spec : ∀ i : Fin A.card,
        f i ∈ A ∧ (B.sort (· ≤ ·))[i.val]'(by omega) < f i ∧
          f i < (B.sort (· ≤ ·))[i.val + 1]'(by omega) :=
      fun i ↦ (huniq i.val (by omega)).choose_spec.1
    have hf_strict : StrictMono f := fun i j hij ↦ by
      have h1 := (hf_spec i).2.2
      have h2 := (hf_spec j).2.1
      have h3 := getElem_sort_le B (by omega) (by omega) (by omega : i.val + 1 ≤ j.val)
      linarith
    have hA_eq : Finset.univ.image f = A := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun i _ ↦ (hf_spec i).1) ?_
      rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_fin]
    let g : Fin (A.card + 1) → ℝ := fun j ↦ (B.sort (· ≤ ·))[j.val]'(by omega)
    have hg_strict : StrictMono g := fun i j hij ↦
      getElem_sort_strictMono B (by omega) (by omega) hij
    refine strictInterlacesSets_of_strictMono_succ hf_strict hg_strict
      (fun x ↦ by have hx := Finset.ext_iff.mp hA_eq x; simpa using hx.symm)
      (fun x ↦ ?_)
      (fun i ↦ ⟨(hf_spec i).2.1, (hf_spec i).2.2⟩)
    rw [← Finset.mem_sort (r := (· ≤ ·)), List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨⟨j, by omega⟩, hxj⟩,
      fun ⟨j, hxj⟩ ↦ ⟨j.val, by omega, hxj⟩⟩

private lemma exists_mem_Ioo_sort_of_mem_Ioo {A : Finset ℝ} {x : ℝ} (hxA : x ∉ A)
    {k : ℕ} (hk : k < (A.sort (· ≤ ·)).length) (h0 : 0 < (A.sort (· ≤ ·)).length)
    (hlo : (A.sort (· ≤ ·))[0] < x) (hhi : x < (A.sort (· ≤ ·))[k]) :
    ∃ (i : ℕ) (hi : i + 1 < (A.sort (· ≤ ·)).length),
      (A.sort (· ≤ ·))[i] < x ∧ x < (A.sort (· ≤ ·))[i + 1] := by
  induction k with
  | zero => linarith
  | succ k ih =>
    have hk' : k < (A.sort (· ≤ ·)).length := by omega
    have hx_ne : x ≠ (A.sort (· ≤ ·))[k] := fun h ↦
      hxA ((Finset.mem_sort (· ≤ ·)).mp (h ▸ List.getElem_mem hk'))
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · exact ih hk' hlt
    · exact ⟨k, hk, hgt, hhi⟩

/-- When `A.card = B.card`, `A` and `B` strictly interlace if and only if they are disjoint and
between any two consecutive sorted elements of `A` there lies a unique element of `B`. -/
theorem strictInterlacesSets_iff_existsUnique_of_card_eq {A B : Finset ℝ}
    (hcard : A.card = B.card) :
    StrictInterlacesSets A B ↔
      Disjoint A B ∧
        ∀ (i : ℕ) (hi : i + 1 < (A.sort (· ≤ ·)).length),
          ∃! y, y ∈ B ∧ (A.sort (· ≤ ·))[i] < y ∧ y < (A.sort (· ≤ ·))[i + 1] := by
  have ha_len : (A.sort (· ≤ ·)).length = A.card := Finset.length_sort _
  have hb_len : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  refine ⟨fun h ↦ ⟨h.1, fun i hi ↦ ?_⟩, fun ⟨hdisj, huniq⟩ ↦ ?_⟩
  · rcases h with ⟨_, ⟨hlen, _⟩ | ⟨hlen, _⟩ | ⟨hlen, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · omega
    · omega
    · have hiA : i < (A.sort (· ≤ ·)).length := by omega
      have hiB : i < (B.sort (· ≤ ·)).length := by omega
      refine ⟨(B.sort (· ≤ ·))[i],
        ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiB), h1 i hiA hiB, h2 i hiB hi⟩,
        fun y ⟨hyB, hay, hya⟩ ↦ ?_⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hyB) with ⟨j, hj, rfl⟩
      by_cases hji : j < i
      · linarith [h2 j hj (by omega), getElem_sort_le A (by omega) hiA (by omega : j + 1 ≤ i)]
      · by_cases hij : i < j
        · linarith [h1 j (by omega) hj, getElem_sort_le A hi (by omega) (by omega : i + 1 ≤ j)]
        · have hjeq : j = i := by omega
          simp [hjeq]
    · have hi1B : i + 1 < (B.sort (· ≤ ·)).length := by omega
      refine ⟨(B.sort (· ≤ ·))[i + 1],
        ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi1B),
          h2 i (by omega) hi1B, h1 (i + 1) hi1B hi⟩,
        fun y ⟨hyB, hay, hya⟩ ↦ ?_⟩
      rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hyB) with ⟨j, hj, rfl⟩
      by_cases hji : j < i + 1
      · linarith [h1 j hj (by omega), getElem_sort_le A (by omega) (by omega) (by omega : j ≤ i)]
      · by_cases hij : i + 1 < j
        · have u1 := h2 (j - 1) (by omega) (by omega)
          have hj_sub : j - 1 + 1 = j := by omega
          simp only [hj_sub] at u1
          linarith [u1, getElem_sort_le A hi (by omega) (by omega : i + 1 ≤ j - 1)]
        · have hjeq : j = i + 1 := by omega
          simp [hjeq]
  · classical
    rcases eq_zero_or_pos A.card with h0 | hpos
    · exact ⟨hdisj, Or.inr (Or.inr ⟨by omega, Or.inl ⟨fun _ _ _ ↦ by omega, fun _ _ _ ↦ by omega⟩⟩)⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      let y : Fin m → ℝ := fun i ↦ (huniq i.val (by omega)).choose
      have hy_spec : ∀ i : Fin m,
          y i ∈ B ∧ (A.sort (· ≤ ·))[i.val]'(by omega) < y i ∧
            y i < (A.sort (· ≤ ·))[i.val + 1]'(by omega) :=
        fun i ↦ (huniq i.val (by omega)).choose_spec.1
      have hy_strict : StrictMono y := fun i j hij ↦ by
        linarith [(hy_spec i).2.2, (hy_spec j).2.1,
          getElem_sort_le A (by omega) (by omega) (by omega : i.val + 1 ≤ j.val)]
      let B₀ : Finset ℝ := Finset.univ.image y
      have hB₀_sub : B₀ ⊆ B := Finset.image_subset_iff.mpr fun i _ ↦ (hy_spec i).1
      have hB₀_card : B₀.card = m := by
        rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_fin]
      have hsdiff_card : (B \ B₀).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀_sub, ← hcard, hm, hB₀_card]; omega
      rcases Finset.card_eq_one.mp hsdiff_card with ⟨yStar, hyStar_eq⟩
      have hyStar_mem : yStar ∈ B \ B₀ := hyStar_eq ▸ Finset.mem_singleton_self yStar
      have hyStarB : yStar ∈ B := (Finset.mem_sdiff.mp hyStar_mem).1
      have hyStar_notB₀ : yStar ∉ B₀ := (Finset.mem_sdiff.mp hyStar_mem).2
      have hyStar_notA : yStar ∉ A := Finset.disjoint_right.mp hdisj hyStarB
      have hB_union : B = insert yStar B₀ := by
        ext z; rw [Finset.mem_insert]
        refine ⟨fun hz ↦ ?_, fun hz ↦ hz.elim (fun h ↦ h ▸ hyStarB) (fun h ↦ hB₀_sub h)⟩
        by_cases hz₀ : z ∈ B₀
        · exact Or.inr hz₀
        · exact Or.inl (Finset.mem_singleton.mp (hyStar_eq ▸ Finset.mem_sdiff.mpr ⟨hz, hz₀⟩))
      have ha_enum : ∀ x, x ∈ A ↔ ∃ i : Fin (m + 1),
          (A.sort (· ≤ ·))[i.val]'(by omega) = x := by
        intro x; rw [← Finset.mem_sort (r := (· ≤ ·)), List.mem_iff_getElem]
        exact ⟨fun ⟨j, hj, hxj⟩ ↦ ⟨⟨j, by omega⟩, hxj⟩,
          fun ⟨j, hxj⟩ ↦ ⟨j.val, by omega, hxj⟩⟩
      let aFn : Fin (m + 1) → ℝ := fun i ↦ (A.sort (· ≤ ·))[i.val]'(by omega)
      have ha_strict : StrictMono aFn := fun i j hij ↦
        getElem_sort_strictMono A (by omega) (by omega) hij
      have hout : yStar < aFn 0 ∨ aFn ⟨m, by omega⟩ < yStar := by
        by_contra hmid; push Not at hmid
        have hne0 : yStar ≠ aFn 0 := fun h ↦ hyStar_notA ((ha_enum yStar).mpr ⟨0, h.symm⟩)
        have hnem : yStar ≠ aFn ⟨m, by omega⟩ := fun h ↦
          hyStar_notA ((ha_enum yStar).mpr ⟨⟨m, by omega⟩, h.symm⟩)
        rcases exists_mem_Ioo_sort_of_mem_Ioo hyStar_notA (k := m) (by omega) (by omega)
          (lt_of_le_of_ne hmid.1 hne0.symm) (lt_of_le_of_ne hmid.2 hnem) with ⟨i, hi, h1, h2⟩
        have him : i < m := by omega
        have heq := (huniq i hi).unique ⟨hyStarB, h1, h2⟩
          ⟨(hy_spec ⟨i, him⟩).1, (hy_spec ⟨i, him⟩).2.1, (hy_spec ⟨i, him⟩).2.2⟩
        exact hyStar_notB₀ (Finset.mem_image.mpr ⟨⟨i, him⟩, Finset.mem_univ _, heq.symm⟩)
      rcases hout with hlt0 | hgtm
      · let bFn : Fin (m + 1) → ℝ := fun j ↦
          if hj : j.val = 0 then yStar else y ⟨j.val - 1, by omega⟩
        have hb_strict : StrictMono bFn := by
          refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
          have hm_pos : 0 < m := Nat.zero_lt_of_lt i.isLt
          by_cases hi0 : i.val = 0
          · simp only [bFn, Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ, zero_add,
              Nat.one_ne_zero, Nat.sub_self]
            exact hlt0.trans (hy_spec ⟨0, hm_pos⟩).2.1
          · simp only [bFn, Fin.val_castSucc, hi0, ↓reduceDIte, Fin.val_succ,
              Nat.succ_ne_zero, Nat.add_sub_cancel]
            exact hy_strict (Fin.lt_def.mpr (by dsimp; omega))
        have hb_enum : ∀ x, x ∈ B ↔ ∃ j : Fin (m + 1), bFn j = x := by
          intro x; rw [hB_union, Finset.mem_insert]
          simp only [B₀, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨0, by simp [bFn]⟩
            · exact ⟨i.succ, by simp [bFn]⟩
          · rintro ⟨j, rfl⟩
            by_cases hj0 : j.val = 0
            · exact Or.inl (by simp only [bFn, hj0, ↓reduceDIte])
            · exact Or.inr ⟨⟨j.val - 1, by omega⟩, by simp only [bFn, hj0, ↓reduceDIte]⟩
        refine (strictInterlacesSets_of_strictMono_eq hb_strict ha_strict hb_enum ha_enum
          ⟨?_, ?_⟩).symm
        · intro j
          by_cases hj0 : j.val = 0
          · have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq; simpa [bFn] using hlt0
          · simp only [bFn, hj0, ↓reduceDIte]
            have hu := (hy_spec ⟨j.val - 1, by omega⟩).2.2
            have hidx : j.val - 1 + 1 = j.val := by omega
            simpa [aFn, hidx] using hu
        · intro j hj
          exact (hy_spec ⟨j.val, by omega⟩).2.1
      · let bFn : Fin (m + 1) → ℝ := fun j ↦
          if hj : j.val < m then y ⟨j.val, hj⟩ else yStar
        have hb_strict : StrictMono bFn := by
          refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
          have hi_lt : i.val < m := i.isLt
          by_cases him : i.val + 1 < m
          · simp only [bFn, Fin.val_castSucc, hi_lt, ↓reduceDIte, Fin.val_succ, him]
            exact hy_strict (Fin.lt_def.mpr (by dsimp; omega))
          · have hnot : ¬ i.val + 1 < m := him
            simp only [bFn, Fin.val_castSucc, hi_lt, ↓reduceDIte, Fin.val_succ, hnot]
            have hu := (hy_spec ⟨i.val, hi_lt⟩).2.2
            have hidx : i.val + 1 = m := by omega
            have ha_eq : (A.sort (· ≤ ·))[i.val + 1]'(by omega) = aFn ⟨m, by omega⟩ := by
              simp [aFn, hidx]
            linarith
        have hb_enum : ∀ x, x ∈ B ↔ ∃ j : Fin (m + 1), bFn j = x := by
          intro x; rw [hB_union, Finset.mem_insert]
          simp only [B₀, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨⟨m, by omega⟩, by simp [bFn]⟩
            · exact ⟨i.castSucc, by simp [bFn, i.isLt]⟩
          · rintro ⟨j, rfl⟩
            by_cases hjm : j.val < m
            · exact Or.inr ⟨⟨j.val, hjm⟩, by simp [bFn, hjm]⟩
            · exact Or.inl (by simp [bFn, hjm])
        refine strictInterlacesSets_of_strictMono_eq ha_strict hb_strict ha_enum hb_enum ⟨?_, ?_⟩
        · intro j
          by_cases hjm : j.val < m
          · simp only [bFn, hjm, ↓reduceDIte]
            exact (hy_spec ⟨j.val, hjm⟩).2.1
          · have hj_val : j.val = m := by have := j.isLt; omega
            have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_val
            rw [hj_eq]
            simpa [bFn] using hgtm
        · intro j hj
          have hjm : j.val < m := by omega
          simp only [bFn, hjm, ↓reduceDIte]
          exact (hy_spec ⟨j.val, hjm⟩).2.2

/-! ### Restricted root sets, polynomial strict interlacing, and Stieltjes interlacing -/

/-- The finite set of real roots of `f` that lie in `s`. -/
noncomputable def rootsIn (s : Set ℝ) (f : ℝ[X]) : Finset ℝ := by
  classical exact f.roots.toFinset.filter (· ∈ s)

lemma rootsIn_def (s : Set ℝ) (f : ℝ[X]) :
    rootsIn s f = (by classical exact f.roots.toFinset.filter (· ∈ s)) := rfl

@[simp, grind =] lemma mem_rootsIn_iff {s : Set ℝ} {f : ℝ[X]} {x : ℝ} :
    x ∈ rootsIn s f ↔ x ∈ f.roots ∧ x ∈ s := by
  classical simp [rootsIn_def]

@[simp] lemma rootsIn_univ (f : ℝ[X]) : rootsIn Set.univ f = f.roots.toFinset := by
  ext x; simp

@[simp] lemma rootsIn_empty (f : ℝ[X]) : rootsIn ∅ f = ∅ := by
  ext x; simp

@[simp] lemma rootsIn_zero (s : Set ℝ) : rootsIn s (0 : ℝ[X]) = ∅ := by
  ext x; simp

/-- The real roots of a product `f * g` of nonzero polynomials inside `s` form the union of their
respective root sets in `s`. -/
lemma rootsIn_mul {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) (s : Set ℝ) :
    rootsIn s (f * g) = rootsIn s f ∪ rootsIn s g := by
  ext x
  simp only [mem_rootsIn_iff, Finset.mem_union, roots_mul (mul_ne_zero hf hg), Multiset.mem_add]
  tauto

/-- Two real polynomials `f` and `g` strictly interlace (`StrictInterlaces f g`) if both are
nonzero, split over `ℝ`, have simple roots, and their finite sets of distinct real roots strictly
interlace. -/
def StrictInterlaces (f g : ℝ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
    StrictInterlacesSets f.roots.toFinset g.roots.toFinset

lemma strictInterlaces_def (f g : ℝ[X]) :
    StrictInterlaces f g =
      (f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        StrictInterlacesSets f.roots.toFinset g.roots.toFinset) := rfl

@[simp, grind =] lemma strictInterlaces_iff (f g : ℝ[X]) :
    StrictInterlaces f g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        StrictInterlacesSets f.roots.toFinset g.roots.toFinset := Iff.rfl

/-- Polynomial strict interlacing is symmetric. -/
lemma StrictInterlaces.symm {f g : ℝ[X]} (h : StrictInterlaces f g) : StrictInterlaces g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.symm⟩

/-- Commutativity equivalence for polynomial strict interlacing. -/
lemma strictInterlaces_comm {f g : ℝ[X]} : StrictInterlaces f g ↔ StrictInterlaces g f :=
  ⟨StrictInterlaces.symm, StrictInterlaces.symm⟩

private lemma isCoprime_of_splits_of_disjoint_roots {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.Splits)
    (hdisj : Disjoint f.roots.toFinset g.roots.toFinset) : IsCoprime f g := by
  classical
  by_contra hnot
  let d := EuclideanDomain.gcd f g
  have hd0 : d ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
  have hd_not_unit : ¬ IsUnit d := fun hu ↦
    hnot (EuclideanDomain.isCoprime_of_dvd (fun ⟨hfz, _⟩ ↦ hf0 hfz)
      fun p hp _ hpf hpg ↦ hp (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hpf hpg) hu))
  have hd_splits : d.Splits := hf.of_dvd hf0 (EuclideanDomain.gcd_dvd_left f g)
  have hd_deg_pos : 0 < d.natDegree :=
    Nat.pos_of_ne_zero fun hdeg0 ↦
      hd_not_unit (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hd0, hdeg0]; rfl))
  have hd_card : 0 < d.roots.card := by rw [← hd_splits.natDegree_eq_card_roots]; exact hd_deg_pos
  rcases Multiset.card_pos_iff_exists_mem.mp hd_card with ⟨r, hr⟩
  have hrf : r ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hf0]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left f g)
      ((mem_roots hd0).mp hr)
  have hrg : r ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hg0]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right f g)
      ((mem_roots hd0).mp hr)
  exact Finset.disjoint_left.mp hdisj hrf hrg

/-- Strictly interlacing real polynomials are coprime. -/
theorem StrictInterlaces.isCoprime {f g : ℝ[X]} (h : StrictInterlaces f g) : IsCoprime f g :=
  isCoprime_of_splits_of_disjoint_roots h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.disjoint

private lemma sort_toFinset_roots_eq_reverse_sortedRootsDesc {f : ℝ[X]} (hnd : f.roots.Nodup) :
    f.roots.toFinset.sort (· ≤ ·) = f.sortedRootsDesc.reverse := by
  have hperm : (f.roots.toFinset.sort (· ≤ ·)).Perm f.sortedRootsDesc.reverse := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnd, Multiset.coe_reverse, coe_sortedRootsDesc]
  have hpw_rev : f.sortedRootsDesc.reverse.Pairwise (· ≤ ·) :=
    List.pairwise_reverse.mpr (pairwise_ge_sortedRootsDesc f)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (f.roots.toFinset.pairwise_sort (· ≤ ·)) hpw_rev

private lemma finset_strictInterlaces_of_hasInterlacingRoots {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hcop : IsCoprime f g) (h : f.HasInterlacingRoots g) :
    f.roots.Nodup ∧ g.roots.Nodup ∧ StrictInterlacesSets f.roots.toFinset g.roots.toFinset := by
  have hndf := h.nodup_left_of_isCoprime hf0 hg0 hcop
  have hndg := h.nodup_right_of_isCoprime hf0 hg0 hcop
  have hstrict := h.strict_lt_of_isCoprime hf0 hg0 hcop
  have hdisj : Disjoint f.roots.toFinset g.roots.toFinset := by
    refine Finset.disjoint_left.mpr fun r hrf hrg ↦ ?_
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (fun p : ℝ[X] ↦ p.eval r) huv
    simp [((mem_roots hf0).mp (Multiset.mem_toFinset.mp hrf)).eq_zero,
      ((mem_roots hg0).mp (Multiset.mem_toFinset.mp hrg)).eq_zero] at h1
  have haf := sort_toFinset_roots_eq_reverse_sortedRootsDesc hndf
  have hbg := sort_toFinset_roots_eq_reverse_sortedRootsDesc hndg
  refine ⟨hndf, hndg, hdisj, ?_⟩
  rcases h.1 with hlen_eq | hlen_succ
  · refine Or.inr (Or.inr ⟨by simp [haf, hbg, hlen_eq], Or.inl ⟨?_, ?_⟩⟩)
    · intro i hiA _
      have hi_f : i < f.sortedRootsDesc.length := by simpa [haf] using hiA
      simp only [haf, hbg, List.getElem_reverse, hlen_eq]
      exact hstrict.1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
    · intro i _ hiA1
      have hi1_f : i + 1 < f.sortedRootsDesc.length := by simpa [haf] using hiA1
      simp only [haf, hbg, List.getElem_reverse, hlen_eq]
      have hidx : f.sortedRootsDesc.length - 1 - i =
          (f.sortedRootsDesc.length - 1 - (i + 1)) + 1 := by omega
      simp only [hidx]
      exact hstrict.2 (f.sortedRootsDesc.length - 1 - (i + 1)) (by omega) (by omega)
  · refine Or.inl ⟨by simp [haf, hbg, hlen_succ], fun i hiA _ _ ↦ ?_⟩
    have hi_f : i < f.sortedRootsDesc.length := by simpa [haf] using hiA
    simp only [haf, hbg, List.getElem_reverse, hlen_succ]
    have hidx1 : f.sortedRootsDesc.length + 1 - 1 - i =
        (f.sortedRootsDesc.length - 1 - i) + 1 := by omega
    have hidx2 : f.sortedRootsDesc.length + 1 - 1 - (i + 1) =
        f.sortedRootsDesc.length - 1 - i := by omega
    simp only [hidx1, hidx2]
    exact ⟨hstrict.2 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega),
      hstrict.1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)⟩

private lemma hasInterlacingRoots_of_asc {f g : ℝ[X]}
    (hndf : f.roots.Nodup) (hndg : g.roots.Nodup)
    (h : ((g.roots.toFinset.sort (· ≤ ·)).length = (f.roots.toFinset.sort (· ≤ ·)).length + 1 ∧
        ∀ (i : ℕ) (hi : i < (f.roots.toFinset.sort (· ≤ ·)).length)
          (hb0 : i < (g.roots.toFinset.sort (· ≤ ·)).length)
          (hb1 : i + 1 < (g.roots.toFinset.sort (· ≤ ·)).length),
          (g.roots.toFinset.sort (· ≤ ·))[i] < (f.roots.toFinset.sort (· ≤ ·))[i] ∧
            (f.roots.toFinset.sort (· ≤ ·))[i] < (g.roots.toFinset.sort (· ≤ ·))[i + 1]) ∨
      ((f.roots.toFinset.sort (· ≤ ·)).length = (g.roots.toFinset.sort (· ≤ ·)).length ∧
        (∀ (i : ℕ) (ha : i < (f.roots.toFinset.sort (· ≤ ·)).length)
          (hb : i < (g.roots.toFinset.sort (· ≤ ·)).length),
          (f.roots.toFinset.sort (· ≤ ·))[i] < (g.roots.toFinset.sort (· ≤ ·))[i]) ∧
        ∀ (i : ℕ) (hb : i < (g.roots.toFinset.sort (· ≤ ·)).length)
          (ha : i + 1 < (f.roots.toFinset.sort (· ≤ ·)).length),
          (g.roots.toFinset.sort (· ≤ ·))[i] < (f.roots.toFinset.sort (· ≤ ·))[i + 1])) :
    f.HasInterlacingRoots g := by
  have haf := sort_toFinset_roots_eq_reverse_sortedRootsDesc hndf
  have hbg := sort_toFinset_roots_eq_reverse_sortedRootsDesc hndg
  have haf_len : (f.roots.toFinset.sort (· ≤ ·)).length = f.sortedRootsDesc.length := by
    rw [haf, List.length_reverse]
  have hbg_len : (g.roots.toFinset.sort (· ≤ ·)).length = g.sortedRootsDesc.length := by
    rw [hbg, List.length_reverse]
  rcases h with ⟨hlen, hlt⟩ | ⟨hlen, h1, h2⟩
  · have hlen' : g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1 := by omega
    refine ⟨Or.inr hlen', fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
    · have hk := (hlt (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega) (by omega)).2
      simp only [haf, hbg, List.getElem_reverse] at hk
      have u1 : f.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i := by omega
      have u2 : g.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i + 1) = i := by
        omega
      simp only [u1, u2] at hk; exact hk.le
    · have hk := (hlt (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega) (by omega)).1
      simp only [haf, hbg, List.getElem_reverse] at hk
      have u1 : f.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i := by omega
      have u2 : g.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i + 1 := by
        omega
      simp only [u1, u2] at hk; exact hk.le
  · have hlen' : g.sortedRootsDesc.length = f.sortedRootsDesc.length := by omega
    refine ⟨Or.inl hlen', fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
    · have hk := h1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
      simp only [haf, hbg, List.getElem_reverse, hlen'] at hk
      have u1 : f.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i := by omega
      simp only [u1] at hk; exact hk.le
    · have hk := h2 (g.sortedRootsDesc.length - 1 - (i + 1)) (by omega) (by omega)
      simp only [haf, hbg, List.getElem_reverse, hlen'] at hk
      have u1 : f.sortedRootsDesc.length - 1 -
          (f.sortedRootsDesc.length - 1 - (i + 1)) = i + 1 := by omega
      have u2 : f.sortedRootsDesc.length - 1 -
          (f.sortedRootsDesc.length - 1 - (i + 1) + 1) = i := by omega
      simp only [u1, u2] at hk; exact hk.le

/-- Exact equivalence between `StrictInterlaces` and coprime `HasInterlacingRoots` from
`PaperLib.Analysis.Interlacing.Basic`. -/
theorem strictInterlaces_iff_hasInterlacingRoots (f g : ℝ[X]) :
    StrictInterlaces f g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ IsCoprime f g ∧
        (f.HasInterlacingRoots g ∨ g.HasInterlacingRoots f) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.isCoprime, ?_⟩,
    fun ⟨hf0, hg0, hf, hg, hcop, hinter⟩ ↦ ?_⟩
  · have hndf := h.2.2.2.2.1
    have hndg := h.2.2.2.2.2.1
    rcases h.2.2.2.2.2.2.2 with h1 | h2 | ⟨hlen, h3a | h3b⟩
    · exact Or.inl (hasInterlacingRoots_of_asc hndf hndg (Or.inl h1))
    · exact Or.inr (hasInterlacingRoots_of_asc hndg hndf (Or.inl h2))
    · exact Or.inl (hasInterlacingRoots_of_asc hndf hndg (Or.inr ⟨hlen, h3a⟩))
    · exact Or.inr (hasInterlacingRoots_of_asc hndg hndf (Or.inr ⟨hlen.symm, h3b⟩))
  · rcases hinter with hfg | hgf
    · rcases finset_strictInterlaces_of_hasInterlacingRoots hf0 hg0 hcop hfg with ⟨h1, h2, h3⟩
      exact ⟨hf0, hg0, hf, hg, h1, h2, h3⟩
    · rcases finset_strictInterlaces_of_hasInterlacingRoots hg0 hf0 hcop.symm hgf with ⟨h1, h2, h3⟩
      exact ⟨hf0, hg0, hf, hg, h2, h1, h3.symm⟩

/-- Two real polynomials `f` and `g` strictly interlace on `s : Set ℝ` (`StrictInterlacesOn s f g`)
if both are nonzero, split over `ℝ`, have simple roots, and their root subsets in `s` strictly
interlace. -/
def StrictInterlacesOn (s : Set ℝ) (f g : ℝ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
    StrictInterlacesSets (rootsIn s f) (rootsIn s g)

lemma strictInterlacesOn_def (s : Set ℝ) (f g : ℝ[X]) :
    StrictInterlacesOn s f g =
      (f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        StrictInterlacesSets (rootsIn s f) (rootsIn s g)) := rfl

@[simp, grind =] lemma strictInterlacesOn_iff (s : Set ℝ) (f g : ℝ[X]) :
    StrictInterlacesOn s f g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        StrictInterlacesSets (rootsIn s f) (rootsIn s g) := Iff.rfl

/-- Restricted polynomial strict interlacing on `s` is symmetric. -/
lemma StrictInterlacesOn.symm {s : Set ℝ} {f g : ℝ[X]}
    (h : StrictInterlacesOn s f g) : StrictInterlacesOn s g f :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.symm⟩

/-- Commutativity equivalence for restricted polynomial strict interlacing on `s`. -/
lemma strictInterlacesOn_comm {s : Set ℝ} {f g : ℝ[X]} :
    StrictInterlacesOn s f g ↔ StrictInterlacesOn s g f :=
  ⟨StrictInterlacesOn.symm, StrictInterlacesOn.symm⟩

/-- Restricted polynomial strict interlacing on `Set.univ` coincides with global strict
interlacing. -/
lemma strictInterlacesOn_univ_iff {f g : ℝ[X]} :
    StrictInterlacesOn Set.univ f g ↔ StrictInterlaces f g := by
  simp [strictInterlacesOn_iff, strictInterlaces_iff]

/-! ### Cauchy / Intermediate Value sign-change root-counting and interlacing helpers -/

/-- If `a < b` and `f.eval a * f.eval b < 0`, then `f` has a real root strictly between `a` and
`b`. -/
theorem exists_root_mem_Ioo_of_eval_mul_neg {f : ℝ[X]} {a b : ℝ}
    (hab : a < b) (hsign : f.eval a * f.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, r ∈ f.roots := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hsign
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · rcases intermediate_value_Ioo hab.le f.continuous.continuousOn ⟨ha, by nlinarith⟩ with
      ⟨r, hr, hfr⟩
    exact ⟨r, hr, (mem_roots hf0).mpr hfr⟩
  · rcases intermediate_value_Ioo' hab.le f.continuous.continuousOn ⟨by nlinarith, ha⟩ with
      ⟨r, hr, hfr⟩
    exact ⟨r, hr, (mem_roots hf0).mpr hfr⟩

/-- Pigeonhole real-splitting and root-isolation theorem: if `f` has degree `m` and vanishes inside
each of `m` pairwise separated open intervals `(a i, b i)` (`i < j → b i ≤ a j`), then `f` splits
over `ℝ` with `m` simple roots, each `(a i, b i)` contains a unique root of `f`, and these exhaust
all roots of `f`. -/
theorem splits_nodup_of_exists_root_mem_Ioo {m : ℕ} {f : ℝ[X]} {a b : Fin m → ℝ}
    (hdeg : f.degree = (m : WithBot ℕ))
    (hsep : ∀ ⦃i j : Fin m⦄, i < j → b i ≤ a j)
    (hroot : ∀ i, ∃ r ∈ Set.Ioo (a i) (b i), f.eval r = 0) :
    f.Splits ∧ f.roots.Nodup ∧ f.roots.toFinset.card = m ∧
      (∀ i, ∃! r, r ∈ f.roots ∧ r ∈ Set.Ioo (a i) (b i)) ∧
      ∀ r ∈ f.roots, ∃ i, r ∈ Set.Ioo (a i) (b i) := by
  classical
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by simp [hdeg])
  have hndeg : f.natDegree = m := natDegree_eq_of_degree_eq_some hdeg
  let rFn : Fin m → ℝ := fun i ↦ (hroot i).choose
  have hr_spec : ∀ i, rFn i ∈ Set.Ioo (a i) (b i) ∧ f.eval (rFn i) = 0 :=
    fun i ↦ (hroot i).choose_spec
  have hr_strict : StrictMono rFn := fun i j hij ↦
    ((hr_spec i).1.2.trans_le (hsep hij)).trans (hr_spec j).1.1
  let S : Finset ℝ := Finset.univ.image rFn
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
  have hS_le : S.val ≤ f.roots := by
    refine Multiset.le_iff_count.mpr fun x ↦ ?_
    by_cases hx : x ∈ S
    · have hc1 : Multiset.count x S.val = 1 := Multiset.count_eq_one_of_mem S.nodup hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hc2 : 1 ≤ Multiset.count (rFn i) f.roots :=
        Multiset.one_le_count_iff_mem.mpr ((mem_roots hf0).mpr (hr_spec i).2)
      omega
    · have hc0 : Multiset.count x S.val = 0 := Multiset.count_eq_zero.mpr hx
      omega
  have hval_eq : S.val = f.roots :=
    Multiset.eq_of_le_of_card_le hS_le (by
      have := card_roots' f
      rw [Finset.card_def] at hS_card
      omega)
  have hcard_roots : f.roots.card = f.natDegree := by
    rw [← hval_eq, ← Finset.card_def, hS_card, hndeg]
  have hnd : f.roots.Nodup := hval_eq ▸ S.nodup
  have htoFin : f.roots.toFinset = S := by
    ext x; simp [← hval_eq]
  refine ⟨splits_iff_card_roots.mpr hcard_roots, hnd, htoFin ▸ hS_card, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨rFn i, ⟨(mem_roots hf0).mpr (hr_spec i).2, (hr_spec i).1⟩, fun x ⟨hxr, hxI⟩ ↦ ?_⟩
    have hxS : x ∈ S := by rwa [← htoFin, Multiset.mem_toFinset]
    rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · linarith [(hr_spec j).1.2, hsep hji, hxI.1]
    · rfl
    · linarith [hxI.2, hsep hij, (hr_spec j).1.1]
  · have hxS : x ∈ S := by rwa [← htoFin, Multiset.mem_toFinset]
    rcases Finset.mem_image.mp hxS with ⟨i, _, rfl⟩
    exact ⟨i, (hr_spec i).1⟩

/-- Sign-change real-splitting and root-isolation theorem: if `f` has degree `m` and satisfies
`f.eval (a i) * f.eval (b i) < 0` on `m` pairwise separated open intervals `(a i, b i)`
(`i < j → b i ≤ a j`), then `f` splits over `ℝ` with `m` simple roots, each `(a i, b i)` contains
a unique root of `f`, and these exhaust all roots of `f`. -/
theorem splits_nodup_of_eval_mul_neg {m : ℕ} {f : ℝ[X]} {a b : Fin m → ℝ}
    (hdeg : f.degree = (m : WithBot ℕ))
    (hab : ∀ i, a i < b i)
    (hsep : ∀ ⦃i j : Fin m⦄, i < j → b i ≤ a j)
    (hsign : ∀ i, f.eval (a i) * f.eval (b i) < 0) :
    f.Splits ∧ f.roots.Nodup ∧ f.roots.toFinset.card = m ∧
      (∀ i, ∃! r, r ∈ f.roots ∧ r ∈ Set.Ioo (a i) (b i)) ∧
      ∀ r ∈ f.roots, ∃ i, r ∈ Set.Ioo (a i) (b i) := by
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by simp [hdeg])
  refine splits_nodup_of_exists_root_mem_Ioo hdeg hsep fun i ↦ ?_
  rcases exists_root_mem_Ioo_of_eval_mul_neg (hab i) (hsign i) with ⟨r, hrI, hrr⟩
  exact ⟨r, hrI, (mem_roots hf0).mp hrr⟩

/-- If `g` splits with simple roots of degree `m + 1`, `f` has degree `m`, and `f` changes sign
between every pair of consecutive sorted roots of `g`, then `f` and `g` strictly interlace. -/
theorem strictInterlaces_of_eval_mul_neg {m : ℕ} {f g : ℝ[X]}
    (hf_deg : f.degree = (m : WithBot ℕ))
    (hg_deg : g.degree = ((m + 1 : ℕ) : WithBot ℕ))
    (hg_splits : g.Splits) (hg_nd : g.roots.Nodup)
    (hsign : ∀ (i : ℕ) (hi : i + 1 < (g.roots.toFinset.sort (· ≤ ·)).length),
      f.eval ((g.roots.toFinset.sort (· ≤ ·))[i]) *
        f.eval ((g.roots.toFinset.sort (· ≤ ·))[i + 1]) < 0) :
    StrictInterlaces f g := by
  have hf0 : f ≠ 0 := degree_ne_bot.mp (by simp [hf_deg])
  have hg0 : g ≠ 0 := degree_ne_bot.mp (by simp [hg_deg])
  have hg_card : g.roots.toFinset.card = m + 1 := by
    rw [Multiset.toFinset_card_of_nodup hg_nd, ← hg_splits.natDegree_eq_card_roots,
      natDegree_eq_of_degree_eq_some hg_deg]
  have hb_len : (g.roots.toFinset.sort (· ≤ ·)).length = m + 1 := by
    rw [Finset.length_sort, hg_card]
  let a : Fin m → ℝ := fun i ↦ (g.roots.toFinset.sort (· ≤ ·))[i.val]'(by omega)
  let b : Fin m → ℝ := fun i ↦ (g.roots.toFinset.sort (· ≤ ·))[i.val + 1]'(by omega)
  have hab : ∀ i : Fin m, a i < b i := fun i ↦ by
    have hnd := g.roots.toFinset.sort_nodup (· ≤ ·)
    have hle := List.pairwise_iff_getElem.mp
      (g.roots.toFinset.pairwise_sort (· ≤ ·)) i.val (i.val + 1) (by omega) (by omega) (by omega)
    exact lt_of_le_of_ne hle fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hsep : ∀ ⦃i j : Fin m⦄, i < j → b i ≤ a j := fun i j hij ↦ by
    by_cases heq : i.val + 1 = j.val
    · simp [a, b, heq]
    · exact List.pairwise_iff_getElem.mp (g.roots.toFinset.pairwise_sort (· ≤ ·))
        (i.val + 1) j.val (by omega) (by omega) (by omega)
  rcases splits_nodup_of_eval_mul_neg hf_deg hab hsep
    (fun i ↦ hsign i.val (by omega)) with ⟨hf_sp, hf_nd, hf_card, huniq, _⟩
  refine ⟨hf0, hg0, hf_sp, hg_splits, hf_nd, hg_nd, ?_⟩
  rw [strictInterlacesSets_iff_existsUnique_of_card_succ (by omega)]
  intro i hi
  have him : i < m := by omega
  simpa [a, b, Multiset.mem_toFinset, Set.mem_Ioo] using huniq ⟨i, him⟩

/-- Factored evaluation of a monic real-splitting polynomial `f` with simple roots enumerated in
strictly increasing order by `r : Fin n → ℝ`. -/
theorem eval_eq_prod_of_monic_splits_nodup {n : ℕ} {f : ℝ[X]} {r : Fin n → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x) (x : ℝ) :
    f.eval x = ∏ i : Fin n, (x - r i) := by
  have hroots : f.roots = Finset.univ.val.map r :=
    (Multiset.Nodup.ext hf_nd (Finset.univ.nodup.map hr_mono.injective)).mpr fun a ↦ by
      simp [hr_roots]
  rw [hf_splits.eval_eq_prod_roots x, hf_monic.leadingCoeff, one_mul, hroots, Multiset.map_map]
  rfl

/-- Sign of `f.eval x` at a non-root `x` for a monic real-splitting polynomial `f` with simple
roots `r : Fin n → ℝ`: `0 < (-1) ^ k * f.eval x` where `k` counts roots strictly above `x`. -/
theorem eval_sign_of_monic_splits_nodup {n : ℕ} {f : ℝ[X]} {r : Fin n → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x)
    {x : ℝ} (hx : ∀ i, x ≠ r i) :
    0 < (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n ↦ x < r i).card * f.eval x := by
  rw [eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd hr_mono hr_roots x,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x < r i), ← mul_assoc,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun i hi ↦ by linarith [(Finset.mem_filter.mp hi).2])
    (Finset.prod_pos fun i hi ↦ ?_)
  exact sub_pos.mpr (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hi).2) (hx i).symm)

/-- A monic real-splitting polynomial `f` with simple roots `r : Fin n → ℝ` is strictly positive to
the right of all its roots (`∀ i, r i < x`). -/
theorem eval_pos_of_monic_splits_nodup {n : ℕ} {f : ℝ[X]} {r : Fin n → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x)
    {x : ℝ} (hx : ∀ i, r i < x) :
    0 < f.eval x := by
  rw [eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd hr_mono hr_roots x]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hx i)

/-- Sign of `f.eval x` strictly to the left of all roots (`∀ i, x < r i`) for a monic
real-splitting polynomial `f` with `n` simple roots: `0 < (-1) ^ n * f.eval x`. -/
theorem eval_sign_of_monic_splits_nodup_of_forall_lt {n : ℕ} {f : ℝ[X]} {r : Fin n → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x)
    {x : ℝ} (hx : ∀ i, x < r i) :
    0 < (-1 : ℝ) ^ n * f.eval x := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ x < r i).card = n := by
    rw [Finset.filter_true_of_mem fun i _ ↦ hx i, Finset.card_fin]
  exact hcard ▸ eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd hr_mono hr_roots
    fun i ↦ (hx i).ne

/-- Alternating sign of `f.eval (s j)` when the roots `r : Fin n → ℝ` of a monic real-splitting
polynomial `f` with simple roots strictly interlace `s : Fin (n + 1) → ℝ`. -/
theorem eval_sign_of_monic_splits_nodup_of_interlaces {n : ℕ} {f : ℝ[X]}
    {r : Fin n → ℝ} {s : Fin (n + 1) → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x)
    (hs_mono : StrictMono s) (hinter : ∀ i : Fin n, s i.castSucc < r i ∧ r i < s i.succ)
    (j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - j.val) * f.eval (s j) := by
  have hlt_iff : ∀ i : Fin n, (s j < r i ↔ j.val ≤ i.val) ∧ s j ≠ r i := fun i ↦ by
    by_cases hji : j.val ≤ i.val
    · have hlt : s j < r i :=
        (hs_mono.monotone (Fin.le_def.mpr (by simpa using hji))).trans_lt (hinter i).1
      exact ⟨⟨fun _ ↦ hji, fun _ ↦ hlt⟩, hlt.ne⟩
    · have hgt : r i < s j := (hinter i).2.trans_le
        (hs_mono.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega)))
      exact ⟨⟨fun h ↦ by linarith, fun h ↦ absurd h hji⟩, hgt.ne'⟩
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ s j < r i) =
      Finset.univ.filter fun i : Fin n ↦ j.val ≤ i.val := by ext i; simp [(hlt_iff i).1]
  have hcomp : (Finset.univ.filter fun i : Fin n ↦ ¬ j.val ≤ i.val).card = j.val := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, show (Finset.univ.filter
        fun i : Fin n ↦ ¬ j.val ≤ i.val).image Fin.val = Finset.range j.val by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, not_le]
      exact ⟨fun ⟨_, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩, Finset.card_range]
  have hsum : (Finset.univ.filter fun i : Fin n ↦ j.val ≤ i.val).card +
      (Finset.univ.filter fun i : Fin n ↦ ¬ j.val ≤ i.val).card = n :=
    (Finset.card_filter_add_card_filter_not _).trans (Finset.card_fin n)
  have hcard : (Finset.univ.filter fun i : Fin n ↦ s j < r i).card = n - j.val := by
    rw [hfilt]; omega
  exact hcard ▸ eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd hr_mono hr_roots
    fun i ↦ (hlt_iff i).2

/-! ### Stieltjes interlacing -/

/-- Stieltjes interlacing between real polynomials `u` and `t`: both are nonzero splitting real
polynomials with simple roots, `(u.roots.toFinset.sort (· ≤ ·)).length + 1 <
(t.roots.toFinset.sort (· ≤ ·)).length`, and there is a strictly monotone choice of consecutive
open root intervals of `t` each containing one root of `u`. -/
def StieltjesInterlaces (u t : ℝ[X]) : Prop :=
  let a := u.roots.toFinset.sort (· ≤ ·)
  let b := t.roots.toFinset.sort (· ≤ ·)
  u ≠ 0 ∧ t ≠ 0 ∧ u.Splits ∧ t.Splits ∧ u.roots.Nodup ∧ t.roots.Nodup ∧
    a.length + 1 < b.length ∧
    ∃ σ : Fin a.length → Fin (b.length - 1),
      StrictMono σ ∧
        ∀ k : Fin a.length,
          b[(σ k).val] < a[k.val] ∧ a[k.val] < b[(σ k).val + 1]

lemma stieltjesInterlaces_def (u t : ℝ[X]) :
    StieltjesInterlaces u t =
      (let a := u.roots.toFinset.sort (· ≤ ·)
      let b := t.roots.toFinset.sort (· ≤ ·)
      u ≠ 0 ∧ t ≠ 0 ∧ u.Splits ∧ t.Splits ∧ u.roots.Nodup ∧ t.roots.Nodup ∧
        a.length + 1 < b.length ∧
        ∃ σ : Fin a.length → Fin (b.length - 1),
          StrictMono σ ∧
            ∀ k : Fin a.length,
              b[(σ k).val] < a[k.val] ∧ a[k.val] < b[(σ k).val + 1]) := rfl

@[simp, grind =] lemma stieltjesInterlaces_iff (u t : ℝ[X]) :
    StieltjesInterlaces u t ↔
      u ≠ 0 ∧ t ≠ 0 ∧ u.Splits ∧ t.Splits ∧ u.roots.Nodup ∧ t.roots.Nodup ∧
        (u.roots.toFinset.sort (· ≤ ·)).length + 1 <
          (t.roots.toFinset.sort (· ≤ ·)).length ∧
        ∃ σ : Fin (u.roots.toFinset.sort (· ≤ ·)).length →
            Fin ((t.roots.toFinset.sort (· ≤ ·)).length - 1),
          StrictMono σ ∧
            ∀ k : Fin (u.roots.toFinset.sort (· ≤ ·)).length,
              (t.roots.toFinset.sort (· ≤ ·))[(σ k).val] <
                (u.roots.toFinset.sort (· ≤ ·))[k.val] ∧
              (u.roots.toFinset.sort (· ≤ ·))[k.val] <
                (t.roots.toFinset.sort (· ≤ ·))[(σ k).val + 1] := Iff.rfl

/-- If every root of `t` lies in `[b_min, b_max]` and `u` has a root `r` outside the open interval
`(b_min, b_max)`, then `u` does not Stieltjes-interlace `t`. -/
theorem not_stieltjesInterlaces_of_root_notMem_Ioo {u t : ℝ[X]} {r b_min b_max : ℝ}
    (hr : r ∈ u.roots) (hbounds : ∀ x ∈ t.roots, b_min ≤ x ∧ x ≤ b_max)
    (hout : r ∉ Set.Ioo b_min b_max) :
    ¬ StieltjesInterlaces u t := by
  rintro ⟨_, _, _, _, _, _, _, σ, _, hσ⟩
  have hr_sort : r ∈ u.roots.toFinset.sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr hr)
  rcases List.mem_iff_getElem.mp hr_sort with ⟨k, hk, rfl⟩
  have h1 := hσ ⟨k, hk⟩
  have hb_lo : (t.roots.toFinset.sort (· ≤ ·))[(σ ⟨k, hk⟩).val] ∈ t.roots :=
    Multiset.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
  have hb_hi : (t.roots.toFinset.sort (· ≤ ·))[(σ ⟨k, hk⟩).val + 1] ∈ t.roots :=
    Multiset.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
  exact hout ⟨(hbounds _ hb_lo).1.trans_lt h1.1, h1.2.trans_le (hbounds _ hb_hi).2⟩

private lemma cubic_witness_splits_roots :
    ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]) ≠ 0 ∧
      ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).Splits ∧
      ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).roots = {1, 3, 4} ∧
      ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).roots.Nodup := by
  have h13 : (X - 1 : ℝ[X]) * (X - C 3) ≠ 0 :=
    mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ)) (X_sub_C_ne_zero 3)
  have h134 : (X - 1 : ℝ[X]) * (X - C 3) * (X - C 4) ≠ 0 := mul_ne_zero h13 (X_sub_C_ne_zero 4)
  have hsp : ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).Splits :=
    ((by simpa using Splits.X_sub_C (1 : ℝ) : (X - 1 : ℝ[X]).Splits).mul
      (Splits.X_sub_C 3)).mul (Splits.X_sub_C 4)
  have hroots : ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).roots = {1, 3, 4} := by
    have hr1 : (X - 1 : ℝ[X]).roots = {1} := by simpa using roots_X_sub_C (1 : ℝ)
    rw [roots_mul h134, roots_mul h13, hr1, roots_X_sub_C, roots_X_sub_C]
    ext x; simp [Multiset.count_cons]
  exact ⟨h134, hsp, hroots, by rw [hroots]; norm_num⟩

/-- Positive Stieltjes interlacing witness: `X - 2` Stieltjes-interlaces
`(X - 1) * (X - 3) * (X - 4)` because `1 < 2 < 3`. -/
theorem stieltjesInterlaces_X_sub_two_cubic :
    StieltjesInterlaces (X - C 2 : ℝ[X]) ((X - 1) * (X - C 3) * (X - C 4)) := by
  rcases cubic_witness_splits_roots with ⟨ht0, ht_sp, ht_roots, ht_nd⟩
  have hu0 : (X - C 2 : ℝ[X]) ≠ 0 := X_sub_C_ne_zero 2
  have hu_sp : (X - C 2 : ℝ[X]).Splits := Splits.X_sub_C 2
  have hu_nd : (X - C 2 : ℝ[X]).roots.Nodup := by simp [roots_X_sub_C]
  have ha_sort : (X - C 2 : ℝ[X]).roots.toFinset.sort (· ≤ ·) = [2] := by
    rw [sort_eq_ofFn_of_strictMono (n := 1) (A := (X - C 2 : ℝ[X]).roots.toFinset)
      (f := ![2]) (fun i j hij ↦ by fin_cases i; fin_cases j; omega)
      (fun x ↦ by simp [roots_X_sub_C, eq_comm])]; rfl
  let bFn : Fin 3 → ℝ := ![1, 3, 4]
  have hb_strict : StrictMono bFn := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [bFn] at hij ⊢; norm_num
  have hb_sort : ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).roots.toFinset.sort (· ≤ ·) =
      [1, 3, 4] := by
    have h := sort_eq_ofFn_of_strictMono hb_strict
      (A := ((X - 1) * (X - C 3) * (X - C 4) : ℝ[X]).roots.toFinset) fun x ↦ by
        rw [Multiset.mem_toFinset, ht_roots]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, bFn, Matrix.cons_val_zero,
          Matrix.cons_val_succ]
        exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> tauto,
          fun h ↦ by rcases h with rfl | rfl | rfl <;> tauto⟩
    simpa [bFn] using h
  have hlen_a : ((X - C 2 : ℝ[X]).roots.toFinset.sort (· ≤ ·)).length = 1 := by rw [ha_sort]; rfl
  rw [stieltjesInterlaces_iff]
  refine ⟨hu0, ht0, hu_sp, ht_sp, hu_nd, ht_nd, by rw [ha_sort, hb_sort]; decide,
    fun _ ↦ ⟨0, by rw [hb_sort]; decide⟩, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · have := i.isLt; have := j.isLt; omega
  · have hk : k.val = 0 := by have := k.isLt; omega
    simp only [ha_sort, hb_sort, hk]; norm_num

/-- Negative Stieltjes interlacing witness: `X` does not Stieltjes-interlace
`(X - 1) * (X - 3) * (X - 4)` because its root `0` lies outside `(1, 4)`. -/
theorem not_stieltjesInterlaces_X_cubic :
    ¬ StieltjesInterlaces (X : ℝ[X]) ((X - 1) * (X - C 3) * (X - C 4)) := by
  rcases cubic_witness_splits_roots with ⟨_, _, ht_roots, _⟩
  refine not_stieltjesInterlaces_of_root_notMem_Ioo (r := 0) (b_min := 1) (b_max := 4)
    (by simp [roots_X]) (fun x hx ↦ ?_) (by simp)
  rw [ht_roots] at hx
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num

/-! ### Quasi-orthogonal polynomials, sequences, and minimum-zeros theorem -/

/-- A polynomial `p : ℝ[X]` is quasi-orthogonal of order `r` and degree `n` on `s : Set ℝ` with
respect to a weight `w : ℝ → ℝ` if `p` has degree `n`, `r < n`, the weighted monomial products
`z ↦ z ^ i * p.eval z * w z` are integrable on `s` for `i ≤ n - r`, vanish in integral for
`i < n - r`, and have nonzero integral at `i = n - r`. -/
def IsQuasiOrthogonalPolyOn (s : Set ℝ) (w : ℝ → ℝ) (r n : ℕ) (p : ℝ[X]) : Prop :=
  p.degree = (n : WithBot ℕ) ∧
    r < n ∧
    (∀ i ≤ n - r, MeasureTheory.IntegrableOn (fun z ↦ z ^ i * p.eval z * w z) s) ∧
    (∀ i < n - r, ∫ z in s, z ^ i * p.eval z * w z = 0) ∧
    ∫ z in s, z ^ (n - r) * p.eval z * w z ≠ 0

lemma isQuasiOrthogonalPolyOn_def (s : Set ℝ) (w : ℝ → ℝ) (r n : ℕ) (p : ℝ[X]) :
    IsQuasiOrthogonalPolyOn s w r n p =
      (p.degree = (n : WithBot ℕ) ∧
        r < n ∧
        (∀ i ≤ n - r, MeasureTheory.IntegrableOn (fun z ↦ z ^ i * p.eval z * w z) s) ∧
        (∀ i < n - r, ∫ z in s, z ^ i * p.eval z * w z = 0) ∧
        ∫ z in s, z ^ (n - r) * p.eval z * w z ≠ 0) := rfl

@[simp, grind =] lemma isQuasiOrthogonalPolyOn_iff (s : Set ℝ) (w : ℝ → ℝ) (r n : ℕ) (p : ℝ[X]) :
    IsQuasiOrthogonalPolyOn s w r n p ↔
      p.degree = (n : WithBot ℕ) ∧
        r < n ∧
        (∀ i ≤ n - r, MeasureTheory.IntegrableOn (fun z ↦ z ^ i * p.eval z * w z) s) ∧
        (∀ i < n - r, ∫ z in s, z ^ i * p.eval z * w z = 0) ∧
        ∫ z in s, z ^ (n - r) * p.eval z * w z ≠ 0 := Iff.rfl

/-- A polynomial sequence `t : ℕ → ℝ[X]` is a quasi-orthogonal sequence of order `r` on `s` with
respect to `w` if `deg (t n) = n` for all `n` and `t n` is quasi-orthogonal of order `r` whenever
`r < n`. -/
def IsQuasiOrthogonalSeqOn (s : Set ℝ) (w : ℝ → ℝ) (r : ℕ) (t : ℕ → ℝ[X]) : Prop :=
  (∀ n, (t n).degree = (n : WithBot ℕ)) ∧
    ∀ n, r < n → IsQuasiOrthogonalPolyOn s w r n (t n)

lemma isQuasiOrthogonalSeqOn_def (s : Set ℝ) (w : ℝ → ℝ) (r : ℕ) (t : ℕ → ℝ[X]) :
    IsQuasiOrthogonalSeqOn s w r t =
      ((∀ n, (t n).degree = (n : WithBot ℕ)) ∧
        ∀ n, r < n → IsQuasiOrthogonalPolyOn s w r n (t n)) := rfl

@[simp, grind =] lemma isQuasiOrthogonalSeqOn_iff (s : Set ℝ) (w : ℝ → ℝ) (r : ℕ)
    (t : ℕ → ℝ[X]) :
    IsQuasiOrthogonalSeqOn s w r t ↔
      (∀ n, (t n).degree = (n : WithBot ℕ)) ∧
        ∀ n, r < n → IsQuasiOrthogonalPolyOn s w r n (t n) := Iff.rfl

private lemma integrableOn_finset_sum_mem {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, MeasureTheory.IntegrableOn (f i) s) :
    MeasureTheory.IntegrableOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a S')
    have hS'_int := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : MeasureTheory.IntegrableOn (fun x ↦ f a x + ∑ i ∈ S', f i x) s :=
      ha_int.add hS'_int
    simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_mem {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i ∈ S, MeasureTheory.IntegrableOn (f i) s) :
    ∫ x in s, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in s, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a S')
    have hfS' : ∀ i ∈ S', MeasureTheory.IntegrableOn (f i) s :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hS'_int := integrableOn_finset_sum_mem S' hfS'
    have hadd := MeasureTheory.integral_add ha_int hS'_int
    simpa [Finset.sum_insert ha] using hadd.trans (congrArg _ (ih hfS'))

/-- Weighted orthogonality against lower-degree polynomials: if `p` is quasi-orthogonal of order `r`
and degree `n` on `s` with respect to `w`, then `∫ z in s, q.eval z * p.eval z * w z = 0` for every
polynomial `q` of degree `< n - r`. -/
theorem IsQuasiOrthogonalPolyOn.integral_eval_mul_eq_zero
    {s : Set ℝ} {w : ℝ → ℝ} {r n : ℕ} {p q : ℝ[X]}
    (hp : IsQuasiOrthogonalPolyOn s w r n p)
    (hq : q.degree < ((n - r : ℕ) : WithBot ℕ)) :
    ∫ z in s, q.eval z * p.eval z * w z = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hq_ndeg : q.natDegree < n - r := by
      rw [degree_eq_natDegree hq0] at hq
      exact WithBot.coe_lt_coe.mp hq
    have hfun : (fun z ↦ q.eval z * p.eval z * w z) =
        fun z ↦ ∑ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i * (z ^ i * p.eval z * w z) := by
      ext z
      rw [eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfun, integral_finset_sum_mem _ fun i hi ↦
      (hp.2.2.1 i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hq_ndeg).le).const_mul _]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < n - r := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hq_ndeg
    rw [MeasureTheory.integral_const_mul, hp.2.2.2.1 i hi_lt, mul_zero]

/-- Order-`0` specialization: a quasi-orthogonal polynomial sequence of order `0` on `s` with
respect to `w` is an orthogonal polynomial sequence, satisfying
`∫ z in s, (t m).eval z * (t n).eval z * w z = 0` for all `m < n`. -/
theorem IsQuasiOrthogonalSeqOn.integral_eval_mul_eval_eq_zero
    {s : Set ℝ} {w : ℝ → ℝ} {t : ℕ → ℝ[X]}
    (ht : IsQuasiOrthogonalSeqOn s w 0 t) {m n : ℕ} (hmn : m < n) :
    ∫ z in s, (t m).eval z * (t n).eval z * w z = 0 := by
  have hp : IsQuasiOrthogonalPolyOn s w 0 n (t n) := ht.2 n (Nat.zero_lt_of_lt hmn)
  refine hp.integral_eval_mul_eq_zero ?_
  rw [ht.1 m, Nat.sub_zero]
  exact WithBot.coe_lt_coe.mpr hmn

private lemma roots_prod_map_X_sub_C (M : Multiset ℝ) :
    ((M.map fun a ↦ X - C a).prod).roots = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hprod_ne : (M.map fun b ↦ X - C b).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      rcases Multiset.mem_map.mp h0 with ⟨b, _, hb⟩
      exact X_sub_C_ne_zero b hb
    rw [Multiset.map_cons, Multiset.prod_cons,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero a) hprod_ne), roots_X_sub_C, ih,
      Multiset.singleton_add]

private lemma exists_unrooted_factor {p : ℝ[X]} (hp0 : p ≠ 0) :
    ∃ g : ℝ[X], g ≠ 0 ∧ (∀ x : ℝ, g.eval x ≠ 0) ∧
      p = (∏ a ∈ p.roots.toFinset, (X - C a) ^ p.roots.count a) * g := by
  rcases prod_multiset_X_sub_C_dvd p with ⟨g, hpg⟩
  have hf_ne : (p.roots.map fun a ↦ X - C a).prod ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hpg; exact hp0 hpg
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpg; exact hp0 hpg
  have hg_roots : g.roots = 0 := by
    have hr := congrArg (fun q ↦ q.roots.card) hpg
    simp only [roots_mul (mul_ne_zero hf_ne hg_ne), roots_prod_map_X_sub_C,
      Multiset.card_add] at hr
    exact Multiset.card_eq_zero.mp (by omega)
  refine ⟨g, hg_ne, fun x hx ↦ ?_, ?_⟩
  · have : x ∈ g.roots := (mem_roots hg_ne).mpr hx
    simp [hg_roots] at this
  · rw [← Finset.prod_multiset_map_count]
    exact hpg

private lemma const_sign_of_continuousOn_ne_zero {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (hne : ∀ z ∈ s, f z ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ s, 0 < ε * f z := by
  by_cases hpos : ∃ z₁ ∈ s, 0 < f z₁
  · rcases hpos with ⟨z₁, hz₁, hfz₁⟩
    refine ⟨1, Or.inl rfl, fun z₂ hz₂ ↦ ?_⟩
    rw [one_mul]
    by_contra hle; push Not at hle
    have hlt : f z₂ < 0 := lt_of_le_of_ne hle (hne z₂ hz₂)
    rcases hs.intermediate_value hz₂ hz₁ hf ⟨hlt.le, hfz₁.le⟩ with ⟨z, hz, hfz⟩
    exact hne z hz hfz
  · push Not at hpos
    refine ⟨-1, Or.inr rfl, fun z hz ↦ ?_⟩
    have hlt : f z < 0 := lt_of_le_of_ne (hpos z hz) (hne z hz)
    linarith

private lemma setIntegral_pos_of_continuousOn_open {s : Set ℝ} (hs_open : IsOpen s)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F s) (hF_int : MeasureTheory.IntegrableOn F s)
    (hF_nonneg : ∀ z ∈ s, 0 ≤ F z) {z₀ : ℝ} (hz₀ : z₀ ∈ s) (hFz₀ : 0 < F z₀) :
    0 < ∫ z in s, F z := by
  rcases Metric.isOpen_iff.mp hs_open z₀ hz₀ with ⟨r₁, hr₁, hball₁⟩
  rcases Metric.continuousWithinAt_iff.mp (hF_cont z₀ hz₀) (F z₀ / 2) (half_pos hFz₀) with
    ⟨r₂, hr₂, hball₂⟩
  let δ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  let B := Metric.ball z₀ δ
  have hBs : B ⊆ s := fun z hz ↦
    hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))
  have hFB : ∀ z ∈ B, F z₀ / 2 ≤ F z := fun z hz ↦ by
    have hdist : dist (F z) (F z₀) < F z₀ / 2 :=
      hball₂ (hBs hz) ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hvol : MeasureTheory.volume B = ENNReal.ofReal (2 * δ) := by
    dsimp only [B]
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    congr 1; ring
  have hvol_lt_top : MeasureTheory.volume B < ⊤ := hvol ▸ ENNReal.ofReal_lt_top
  have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ F z₀ / 2) B :=
    MeasureTheory.integrableOn_const hvol_lt_top.ne
  have hmono₁ : ∫ z in B, (F z₀ / 2) ≤ ∫ z in B, F z :=
    MeasureTheory.setIntegral_mono_on hconst_int (hF_int.mono_set hBs) measurableSet_ball hFB
  have hmono₂ : ∫ z in B, F z ≤ ∫ z in s, F z :=
    MeasureTheory.setIntegral_mono_set hF_int
      ((MeasureTheory.ae_restrict_mem hs_open.measurableSet).mono hF_nonneg)
      (Filter.Eventually.of_forall hBs)
  have hconst_val : 0 < ∫ z in B, (F z₀ / 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, hvol,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (by positivity) (half_pos hFz₀)
  exact hconst_val.trans_le (hmono₁.trans hmono₂)

/-- Classical minimum-zeros theorem for quasi-orthogonal polynomials: on any nonempty open
preconnected subset `s ⊆ ℝ` with a continuous strictly positive weight `w` having integrable
moments up to order `2 * n`, every quasi-orthogonal polynomial `p` of degree `n` and order `r` has
at least `n - r` distinct real zeros in `s`. -/
theorem IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn
    {s : Set ℝ} {w : ℝ → ℝ} {r n : ℕ} {p : ℝ[X]}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hs_ne : s.Nonempty)
    (hw_cont : ContinuousOn w s) (hw_pos : ∀ z ∈ s, 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) s)
    (hp : IsQuasiOrthogonalPolyOn s w r n p) :
    n - r ≤ (rootsIn s p).card := by
  classical
  by_contra hlt; push Not at hlt
  have hp0 : p ≠ 0 := degree_ne_bot.mp (by simp [hp.1])
  have hp_ndeg : p.natDegree = n := natDegree_eq_of_degree_eq_some hp.1
  let R_in : Finset ℝ := rootsIn s p
  let OddRoots : Finset ℝ := R_in.filter fun a ↦ Odd (p.roots.count a)
  have hOdd_sub : OddRoots ⊆ R_in := Finset.filter_subset _ _
  have hOdd_lt : OddRoots.card < n - r := (Finset.card_le_card hOdd_sub).trans_lt hlt
  let q : ℝ[X] := ∏ a ∈ OddRoots, (X - C a)
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hq_deg : q.degree = (OddRoots.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hq_monic.ne_zero,
      natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]; simp
  have hint_zero : ∫ z in s, q.eval z * p.eval z * w z = 0 :=
    hp.integral_eval_mul_eq_zero (by rw [hq_deg]; exact WithBot.coe_lt_coe.mpr hOdd_lt)
  have hqp_int : MeasureTheory.IntegrableOn (fun z ↦ q.eval z * p.eval z * w z) s := by
    have hqp_ndeg : (q * p).natDegree ≤ 2 * n := by
      have hq_ndeg : q.natDegree = OddRoots.card := natDegree_eq_of_degree_eq_some hq_deg
      have := natDegree_mul_le (p := q) (q := p); omega
    have hfun : (fun z ↦ q.eval z * p.eval z * w z) =
        fun z ↦ ∑ k ∈ Finset.range ((q * p).natDegree + 1),
          (q * p).coeff k * (z ^ k * w z) := by
      ext z; rw [← eval_mul, eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]; exact integrableOn_finset_sum_mem _ fun k hk ↦
      (hint k (by have := Finset.mem_range.mp hk; omega)).const_mul _
  rcases exists_unrooted_factor hp0 with ⟨g, _, hg_nz, hp_fac⟩
  let R_out : Finset ℝ := p.roots.toFinset \ R_in
  have hR_in_sub : R_in ⊆ p.roots.toFinset :=
    fun a ha ↦ Multiset.mem_toFinset.mpr (mem_rootsIn_iff.mp ha).1
  have hR_union : p.roots.toFinset = R_in ∪ R_out := (Finset.union_sdiff_of_subset hR_in_sub).symm
  have hR_disj : Disjoint R_in R_out := Finset.disjoint_sdiff
  let h_out : ℝ[X] := (∏ a ∈ R_out, (X - C a) ^ p.roots.count a) * g
  have hh_out_nz : ∀ z ∈ s, h_out.eval z ≠ 0 := by
    intro z hz; rw [eval_mul, eval_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_) (hg_nz z)
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun hza ↦ ?_)
    subst hza; rcases Finset.mem_sdiff.mp ha with ⟨ha_rt, ha_nin⟩
    exact ha_nin (mem_rootsIn_iff.mpr ⟨Multiset.mem_toFinset.mp ha_rt, hz⟩)
  rcases const_sign_of_continuousOn_ne_zero hs_conn h_out.continuous.continuousOn hh_out_nz with
    ⟨ε, _, hε_pos⟩
  have hqp_eq : ∀ z : ℝ, q.eval z * p.eval z =
      (∏ a ∈ R_in, (z - a) ^ (p.roots.count a + if a ∈ OddRoots then 1 else 0)) *
        h_out.eval z := by
    intro z
    have hq_ite : q.eval z = ∏ a ∈ R_in, (z - a) ^ (if a ∈ OddRoots then 1 else 0) := by
      simp only [q, eval_prod, eval_sub, eval_X, eval_C]
      rw [← Finset.prod_filter_mul_prod_filter_not R_in (fun a ↦ a ∈ OddRoots)]
      have hf1 : R_in.filter (fun a ↦ a ∈ OddRoots) = OddRoots := by
        ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hOdd_sub h
      have hp1 : (∏ a ∈ OddRoots, (z - a) ^ (if a ∈ OddRoots then 1 else 0)) =
          ∏ a ∈ OddRoots, (z - a) := Finset.prod_congr rfl fun a ha ↦ by simp [ha]
      have hp2 : (∏ a ∈ R_in.filter (fun a ↦ a ∉ OddRoots),
          (z - a) ^ (if a ∈ OddRoots then 1 else 0)) = 1 :=
        Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
      rw [hf1, hp1, hp2, mul_one]
    have hp_split : p.eval z = (∏ a ∈ R_in, (z - a) ^ p.roots.count a) * h_out.eval z := by
      conv_lhs => rw [hp_fac, hR_union]
      simp only [h_out, eval_mul, Finset.prod_union hR_disj, eval_prod, eval_pow, eval_sub,
        eval_X, eval_C, mul_assoc]
    rw [hq_ite, hp_split, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun a _ ↦ by rw [← pow_add, add_comm]
  have heven : ∀ a ∈ R_in, Even (p.roots.count a + if a ∈ OddRoots then 1 else 0) := fun a ha ↦ by
    by_cases hodd : Odd (p.roots.count a)
    · have haO : a ∈ OddRoots := Finset.mem_filter.mpr ⟨ha, hodd⟩
      simp only [haO, ↓reduceIte]; exact hodd.add_one
    · have haO : a ∉ OddRoots := fun h ↦ hodd (Finset.mem_filter.mp h).2
      simp only [haO, ↓reduceIte, add_zero]; exact Nat.not_odd_iff_even.mp hodd
  let F : ℝ → ℝ := fun z ↦ ε * (q.eval z * p.eval z * w z)
  have hF_nonneg : ∀ z ∈ s, 0 ≤ F z := fun z hz ↦ by
    dsimp only [F]
    rw [hqp_eq z, show ε * ((∏ a ∈ R_in,
          (z - a) ^ (p.roots.count a + if a ∈ OddRoots then 1 else 0)) *
          h_out.eval z * w z) =
        (∏ a ∈ R_in, (z - a) ^ (p.roots.count a + if a ∈ OddRoots then 1 else 0)) *
          (ε * h_out.eval z) * w z by ring]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun a ha ↦ (heven a ha).pow_nonneg _)
      (hε_pos z hz).le) (hw_pos z hz).le
  rcases hs_ne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hs_open x₀ hx₀ with ⟨r₀, hr₀, hball₀⟩
  have hinf : (Metric.ball x₀ r₀ \ (R_in : Set ℝ)).Infinite := by
    rw [Real.ball_eq_Ioo]; exact (Set.Ioo_infinite (by linarith)).sdiff R_in.finite_toSet
  rcases hinf.nonempty with ⟨z₀, hz₀_ball, hz₀_nR⟩
  have hz₀_s : z₀ ∈ s := hball₀ hz₀_ball
  have hFz₀_pos : 0 < F z₀ := by
    dsimp only [F]
    rw [hqp_eq z₀, show ε * ((∏ a ∈ R_in,
          (z₀ - a) ^ (p.roots.count a + if a ∈ OddRoots then 1 else 0)) *
          h_out.eval z₀ * w z₀) =
        (∏ a ∈ R_in, (z₀ - a) ^ (p.roots.count a + if a ∈ OddRoots then 1 else 0)) *
          (ε * h_out.eval z₀) * w z₀ by ring]
    refine mul_pos (mul_pos (Finset.prod_pos fun a ha ↦ ?_) (hε_pos z₀ hz₀_s)) (hw_pos z₀ hz₀_s)
    have hne_a : z₀ - a ≠ 0 := sub_ne_zero.mpr fun hza ↦ hz₀_nR (hza ▸ ha)
    exact lt_of_le_of_ne ((heven a ha).pow_nonneg _) (pow_ne_zero _ hne_a).symm
  have hF_cont : ContinuousOn F s :=
    continuousOn_const.mul ((q.continuous.continuousOn.mul p.continuous.continuousOn).mul hw_cont)
  have hF_int_pos : 0 < ∫ z in s, F z :=
    setIntegral_pos_of_continuousOn_open hs_open hF_cont (hqp_int.const_mul ε)
      hF_nonneg hz₀_s hFz₀_pos
  have hF_int_zero : ∫ z in s, F z = 0 := by
    change ∫ z in s, ε * (q.eval z * p.eval z * w z) = 0
    rw [MeasureTheory.integral_const_mul, hint_zero, mul_zero]
  linarith

/-- Minimum-zeros theorem on a bounded open interval `(c, d)` (`c < d`). -/
theorem IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioo
    {c d : ℝ} (hcd : c < d) {w : ℝ → ℝ} {r n : ℕ} {p : ℝ[X]}
    (hw_cont : ContinuousOn w (Set.Ioo c d)) (hw_pos : ∀ z ∈ Set.Ioo c d, 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) (Set.Ioo c d))
    (hp : IsQuasiOrthogonalPolyOn (Set.Ioo c d) w r n p) :
    n - r ≤ (rootsIn (Set.Ioo c d) p).card :=
  hp.sub_le_card_rootsIn isOpen_Ioo isPreconnected_Ioo (Set.nonempty_Ioo.mpr hcd)
    hw_cont hw_pos hint

/-- Minimum-zeros theorem on the positive half-line `(0, ∞)`. -/
theorem IsQuasiOrthogonalPolyOn.sub_le_card_rootsIn_Ioi
    {w : ℝ → ℝ} {r n : ℕ} {p : ℝ[X]}
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) (Set.Ioi 0))
    (hp : IsQuasiOrthogonalPolyOn (Set.Ioi 0) w r n p) :
    n - r ≤ (rootsIn (Set.Ioi 0) p).card :=
  hp.sub_le_card_rootsIn isOpen_Ioi isPreconnected_Ioi Set.nonempty_Ioi hw_cont hw_pos hint

/-- Classical orthogonal-polynomial zeros theorem (quasi-orthogonality of order `0`): on any
nonempty open preconnected subset `s ⊆ ℝ` with a continuous strictly positive weight `w` having
integrable moments up to order `2 * n`, every order-`0` quasi-orthogonal polynomial `p` of degree
`n` splits over `ℝ` with `n` simple real zeros, all lying in `s`. -/
theorem IsQuasiOrthogonalPolyOn.splits_nodup_roots_subset_of_order_zero
    {s : Set ℝ} {w : ℝ → ℝ} {n : ℕ} {p : ℝ[X]}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hs_ne : s.Nonempty)
    (hw_cont : ContinuousOn w s) (hw_pos : ∀ z ∈ s, 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) s)
    (hp : IsQuasiOrthogonalPolyOn s w 0 n p) :
    p.Splits ∧ p.roots.Nodup ∧ p.roots.toFinset.card = n ∧ ∀ z ∈ p.roots, z ∈ s := by
  have hcard_le : n ≤ (rootsIn s p).card := by
    simpa using hp.sub_le_card_rootsIn hs_open hs_conn hs_ne hw_cont hw_pos hint
  have hp_ndeg : p.natDegree = n := natDegree_eq_of_degree_eq_some hp.1
  have hroots_le : p.roots.card ≤ n := hp_ndeg ▸ card_roots' p
  have hval_eq : (rootsIn s p).val = p.roots := Multiset.eq_of_le_of_card_le
    (Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ rootsIn s p
      · have := Multiset.count_eq_one_of_mem (rootsIn s p).nodup hx
        have := Multiset.one_le_count_iff_mem.mpr (mem_rootsIn_iff.mp hx).1; omega
      · simp [Multiset.count_eq_zero.mpr hx])
    (by rw [← Finset.card_def]; exact hroots_le.trans hcard_le)
  have hcard_roots : p.roots.card = n :=
    le_antisymm hroots_le (by rw [← hval_eq, ← Finset.card_def]; exact hcard_le)
  have htoFin : p.roots.toFinset = rootsIn s p := by
    ext z; rw [Multiset.mem_toFinset, ← hval_eq, Finset.mem_val]
  exact ⟨splits_iff_card_roots.mpr (hp_ndeg.symm ▸ hcard_roots), hval_eq ▸ (rootsIn s p).nodup,
    by rw [htoFin, Finset.card_def, hval_eq, hcard_roots],
    fun z hz ↦ (mem_rootsIn_iff.mp (htoFin ▸ Multiset.mem_toFinset.mpr hz)).2⟩

/-- Orthogonal-polynomial zeros theorem on a bounded open interval `(c, d)` (`c < d`): every
order-`0` quasi-orthogonal polynomial `p` of degree `n` splits over `ℝ` with `n` simple roots, all
lying in `(c, d)`. -/
theorem IsQuasiOrthogonalPolyOn.splits_nodup_mem_Ioo_of_order_zero
    {c d : ℝ} (hcd : c < d) {w : ℝ → ℝ} {n : ℕ} {p : ℝ[X]}
    (hw_cont : ContinuousOn w (Set.Ioo c d)) (hw_pos : ∀ z ∈ Set.Ioo c d, 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) (Set.Ioo c d))
    (hp : IsQuasiOrthogonalPolyOn (Set.Ioo c d) w 0 n p) :
    p.Splits ∧ p.roots.Nodup ∧ p.roots.toFinset.card = n ∧ ∀ z ∈ p.roots, z ∈ Set.Ioo c d :=
  hp.splits_nodup_roots_subset_of_order_zero isOpen_Ioo isPreconnected_Ioo
    (Set.nonempty_Ioo.mpr hcd) hw_cont hw_pos hint

/-- Orthogonal-polynomial zeros theorem on the positive half-line `(0, ∞)`: every order-`0`
quasi-orthogonal polynomial `p` of degree `n` splits over `ℝ` with `n` simple strictly positive
roots. -/
theorem IsQuasiOrthogonalPolyOn.splits_nodup_pos_of_order_zero
    {w : ℝ → ℝ} {n : ℕ} {p : ℝ[X]}
    (hw_cont : ContinuousOn w (Set.Ioi 0)) (hw_pos : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < w z)
    (hint : ∀ k ≤ 2 * n, MeasureTheory.IntegrableOn (fun z ↦ z ^ k * w z) (Set.Ioi 0))
    (hp : IsQuasiOrthogonalPolyOn (Set.Ioi 0) w 0 n p) :
    p.Splits ∧ p.roots.Nodup ∧ p.roots.toFinset.card = n ∧ ∀ z ∈ p.roots, 0 < z :=
  hp.splits_nodup_roots_subset_of_order_zero isOpen_Ioi isPreconnected_Ioi Set.nonempty_Ioi
    hw_cont hw_pos hint

/-- Non-vacuity witness: `X ^ 2 + X - 1 / 3` is a quasi-orthogonal polynomial of order `1` and
degree `2` on `(-1, 1)` with respect to the unit weight `w = 1`. -/
theorem isQuasiOrthogonalPolyOn_Ioo_neg_one_one :
    IsQuasiOrthogonalPolyOn (Set.Ioo (-1 : ℝ) 1) (fun _ ↦ 1) 1 2
      (X ^ 2 + X - C (1 / 3 : ℝ) : ℝ[X]) := by
  let p : ℝ[X] := X ^ 2 + X - C (1 / 3 : ℝ)
  have hdeg : p.degree = (2 : WithBot ℕ) := by
    have h1 : p = X ^ 2 + (X - C (1 / 3 : ℝ)) := by simp [p, add_sub_assoc]
    rw [h1, degree_add_eq_left_of_degree_lt (by rw [degree_X_sub_C]; simp)]; simp
  refine ⟨hdeg, by omega, fun i _ ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hcont : Continuous fun z : ℝ ↦ z ^ i * p.eval z * 1 :=
      ((continuous_pow i).mul p.continuous).mul continuous_const
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
      (hcont.intervalIntegrable (-1) 1)).mono_set Set.Ioo_subset_Ioc_self
  · obtain rfl : i = 0 := by omega
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let Q₀ : ℝ[X] := C (1 / 3 : ℝ) * X ^ 3 + C (1 / 2 : ℝ) * X ^ 2 - C (1 / 3 : ℝ) * X
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ Q₀.eval z) (x ^ 0 * p.eval x * 1) x := fun x _ ↦
      (Q₀.hasDerivAt x).congr_deriv (by simp [Q₀, p]; ring)
    have hcont : Continuous fun z : ℝ ↦ z ^ 0 * p.eval z * 1 :=
      ((continuous_pow 0).mul p.continuous).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-1) 1)]
    simp [Q₀]; norm_num
  · simp only [show 2 - 1 = 1 by rfl, pow_one, mul_one]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let Q₁ : ℝ[X] := C (1 / 4 : ℝ) * X ^ 4 + C (1 / 3 : ℝ) * X ^ 3 - C (1 / 6 : ℝ) * X ^ 2
    have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ Q₁.eval z) (x * p.eval x) x := fun x _ ↦
      (Q₁.hasDerivAt x).congr_deriv (by simp [Q₁, p]; ring)
    have hcont : Continuous fun z : ℝ ↦ z * p.eval z := continuous_id.mul p.continuous
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-1) 1)]
    simp [Q₁]; norm_num

end Papers.arxiv_2108_07517
