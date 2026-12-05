module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Bielas, "A separate continuous
   function not feebly continuous", arXiv:2107.03790, https://arxiv.org/abs/2107.03790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.FeeblyContinuous
public import PaperLib.Topology.DomainTopology.DirectedSpace
public import Papers.arxiv_2107_03790.CrossExtension

import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Rat

/-!
# Separately Continuous Function on `ℚ × ℚ` Not Feebly Continuous

This module formalizes the inductive construction, main theorem, and main corollary from
Section 2 of Wojciech Bielas, *A separate continuous function not feebly continuous*
(`arXiv:2107.03790`):

1. Given a subset `A = {(x_n, y_n) | n ∈ ℕ} ⊆ ℚ × ℚ` whose vertical and horizontal sections
   `A_{x_n}` and `A^{y_n}` are singletons and satisfying `{x_n | n ∈ ℕ} = {y_n | n ∈ ℕ} = ℚ`,
   we construct inductively a compatible family of continuous functions
   `f_n : ({x_n} × ℚ) ∪ (ℚ × {y_n}) → [0, 1]` and glue them into a separately continuous map
   `f : ℚ × ℚ → [0, 1]` (`TopologicalSpace.SeparatelyContinuous f`) such that `f '' A = {1}` is a
   singleton and `f '' univ` is dense in `[0, 1]`
   (`exists_separatelyContinuous_of_singleton_sections`,
   `exists_separatelyContinuous_singleton_section_image`, Theorem 2).
2. Using a back-and-forth enumeration, we construct a dense subset `A = {(x_n, y_n) | n ∈ ℕ}`
   of `ℚ × ℚ` with bijective coordinate sequences such that the crosses cover `ℚ × ℚ`
   (`exists_dense_bijective_cross_seq`).
3. Combining both results with `Topology.not_feeblyContinuous_of_dense_not_dense_image`, we obtain
   a separately continuous function `f : ℚ × ℚ → [0, 1]` that is not feebly continuous, neither
   into `[0, 1]` nor onto its image `f '' univ`
   (`exists_separatelyContinuous_not_feeblyContinuous`,
   `exists_separatelyContinuous_rangeFactorization_not_feeblyContinuous`, Corollary 3).

## Main declarations

- `Papers.arxiv_2107_03790.bijective_of_section_singletons`,
  `Papers.arxiv_2107_03790.section_singletons_of_bijective`: equivalence between the paper's
  section-singleton / full-projection conditions and bijectivity of `x, y : ℕ → ℚ`.
- `Papers.arxiv_2107_03790.exists_separatelyContinuous_of_bijective`,
  `Papers.arxiv_2107_03790.exists_separatelyContinuous_of_singleton_sections`,
  `Papers.arxiv_2107_03790.exists_separatelyContinuous_singleton_section_image`: Theorem 2
  (``) constructing a separately continuous map `f : ℚ × ℚ → [0, 1]` sending `A` to
  a singleton with dense image in `[0, 1]`.
- `Papers.arxiv_2107_03790.exists_dense_bijective_cross_seq`: existence of a dense subset
  `A = {(x_n, y_n) | n ∈ ℕ} ⊆ ℚ × ℚ` with bijective coordinate enumerations `x, y : ℕ → ℚ` whose
  crosses cover `ℚ × ℚ`.
- `Papers.arxiv_2107_03790.exists_separatelyContinuous_dense_witness`,
  `Papers.arxiv_2107_03790.exists_separatelyContinuous_not_feeblyContinuous`,
  `Papers.arxiv_2107_03790.exists_separatelyContinuous_rangeFactorization_not_feeblyContinuous`:
  Corollary 3, exhibiting a separately continuous function `f : ℚ × ℚ → [0, 1]` and dense set
  `D ⊆ ℚ × ℚ` such that `f '' D` is not dense in `f '' univ` (or `[0, 1]`), hence `f` is not
  feebly continuous.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2107.03790`).
- Abstract and Section 1 outline (`main.tex`, lines 41–43, 60–71):
  `exists_dense_bijective_cross_seq`, `exists_separatelyContinuous_dense_witness`.
- Section 2, Theorem 2 (``, `main.tex`, lines 97–125):
  `bijective_of_section_singletons`, `section_singletons_of_bijective`,
  `exists_separatelyContinuous_of_bijective`,
  `exists_separatelyContinuous_of_singleton_sections`,
  `exists_separatelyContinuous_singleton_section_image`.
- Section 2, Corollary 3 (`main.tex`, lines 127–133):
  `exists_separatelyContinuous_not_feeblyContinuous`,
  `exists_separatelyContinuous_rangeFactorization_not_feeblyContinuous`.

## Formalization Notes

None in Section 2 Theorem 2 or Corollary 3 (see `CrossExtension.lean` and
`README.md#formalization-notes` for
Lemma 1 ``).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2107_03790

section SectionCharacterizations

/-- If `n ↦ (x n, y n)` enumerates `A ⊆ ℚ × ℚ` without repetition, all vertical sections
`A_{x_n}` and horizontal sections `A^{y_n}` are singletons, and `{x_n} = {y_n} = ℚ`, then `x` and
`y` are bijections `ℕ → ℚ`. -/
theorem bijective_of_section_singletons {x y : ℕ → ℚ}
    (hinj : Injective fun n : ℕ ↦ (x n, y n))
    (hvert : ∀ n : ℕ, (verticalSection (range fun k ↦ (x k, y k)) (x n)).Subsingleton)
    (hhoriz : ∀ n : ℕ, (horizontalSection (range fun k ↦ (x k, y k)) (y n)).Subsingleton)
    (hx_surj : Surjective x) (hy_surj : Surjective y) :
    Bijective x ∧ Bijective y := by
  have hx_inj : Injective x := by
    intro i j hij
    have hyi : y i ∈ verticalSection (range fun k ↦ (x k, y k)) (x i) :=
      (mem_verticalSection _ _ _).mpr ⟨i, rfl⟩
    have hyj : y j ∈ verticalSection (range fun k ↦ (x k, y k)) (x i) :=
      (mem_verticalSection _ _ _).mpr ⟨j, by simp [hij]⟩
    exact hinj (Prod.ext hij (hvert i hyi hyj))
  have hy_inj : Injective y := by
    intro i j hij
    have hxi : x i ∈ horizontalSection (range fun k ↦ (x k, y k)) (y i) :=
      (mem_horizontalSection _ _ _).mpr ⟨i, rfl⟩
    have hxj : x j ∈ horizontalSection (range fun k ↦ (x k, y k)) (y i) :=
      (mem_horizontalSection _ _ _).mpr ⟨j, by simp [hij]⟩
    exact hinj (Prod.ext (hhoriz i hxi hxj) hij)
  exact ⟨⟨hx_inj, hx_surj⟩, ⟨hy_inj, hy_surj⟩⟩

/-- Conversely, if `x, y : ℕ → ℚ` are bijections, then `n ↦ (x n, y n)` is injective, all
vertical and horizontal sections of `A = range (fun n ↦ (x n, y n))` are singletons, and
`range x = range y = univ`. -/
theorem section_singletons_of_bijective {x y : ℕ → ℚ}
    (hx_bij : Bijective x) (hy_bij : Bijective y) :
    Injective (fun n : ℕ ↦ (x n, y n)) ∧
    (∀ q : ℚ, (verticalSection (range fun k ↦ (x k, y k)) q).Subsingleton ∧
      (verticalSection (range fun k ↦ (x k, y k)) q).Nonempty) ∧
    (∀ q : ℚ, (horizontalSection (range fun k ↦ (x k, y k)) q).Subsingleton ∧
      (horizontalSection (range fun k ↦ (x k, y k)) q).Nonempty) ∧
    range x = univ ∧ range y = univ := by
  refine ⟨fun i j hij ↦ hx_bij.1 (Prod.mk.inj hij).1, ?_, ?_, hx_bij.2.range_eq,
    hy_bij.2.range_eq⟩
  · intro q
    obtain ⟨n, rfl⟩ := hx_bij.2 q
    refine ⟨?_, ⟨y n, (mem_verticalSection _ _ _).mpr ⟨n, rfl⟩⟩⟩
    intro a ha b hb
    rcases (mem_verticalSection _ _ _).mp ha with ⟨i, hi⟩
    rcases (mem_verticalSection _ _ _).mp hb with ⟨j, hj⟩
    have hin : i = n := hx_bij.1 (Prod.mk.inj hi).1
    have hjn : j = n := hx_bij.1 (Prod.mk.inj hj).1
    subst hin hjn
    exact (Prod.mk.inj hi).2.symm.trans (Prod.mk.inj hj).2
  · intro q
    obtain ⟨n, rfl⟩ := hy_bij.2 q
    refine ⟨?_, ⟨x n, (mem_horizontalSection _ _ _).mpr ⟨n, rfl⟩⟩⟩
    intro a ha b hb
    rcases (mem_horizontalSection _ _ _).mp ha with ⟨i, hi⟩
    rcases (mem_horizontalSection _ _ _).mp hb with ⟨j, hj⟩
    have hin : i = n := hy_bij.1 (Prod.mk.inj hi).2
    have hjn : j = n := hy_bij.1 (Prod.mk.inj hj).2
    subst hin hjn
    exact (Prod.mk.inj hi).1.symm.trans (Prod.mk.inj hj).1

end SectionCharacterizations

section InductiveGluing

private def snocCrossFn {x y : ℕ → ℚ} {n : ℕ}
    (prev : (k : Fin (n + 1)) → crossSet (x k.1) (y k.1) → Set.Icc (0 : ℝ) 1)
    (lastFn : crossSet (x (n + 1)) (y (n + 1)) → Set.Icc (0 : ℝ) 1)
    (k : Fin (n + 2)) : crossSet (x k.1) (y k.1) → Set.Icc (0 : ℝ) 1 :=
  if hk : k.1 < n + 1 then
    prev ⟨k.1, hk⟩
  else by
    have heq : k.1 = n + 1 := by omega
    rw [heq]
    exact lastFn

private lemma snocCrossFn_castSucc {x y : ℕ → ℚ} {n : ℕ}
    (prev : (k : Fin (n + 1)) → crossSet (x k.1) (y k.1) → Set.Icc (0 : ℝ) 1)
    (lastFn : crossSet (x (n + 1)) (y (n + 1)) → Set.Icc (0 : ℝ) 1)
    (k : Fin (n + 1)) :
    snocCrossFn prev lastFn k.castSucc = prev k := by
  unfold snocCrossFn
  split_ifs with h
  · rfl
  · exact absurd k.2 h

private lemma snocCrossFn_last {x y : ℕ → ℚ} {n : ℕ}
    (prev : (k : Fin (n + 1)) → crossSet (x k.1) (y k.1) → Set.Icc (0 : ℝ) 1)
    (lastFn : crossSet (x (n + 1)) (y (n + 1)) → Set.Icc (0 : ℝ) 1) :
    snocCrossFn prev lastFn (Fin.last (n + 1)) = lastFn := by
  simp [snocCrossFn]

private structure CrossExtensionPrefix (x y : ℕ → ℚ) (n : ℕ) where
  fn : (k : Fin (n + 1)) → crossSet (x k.1) (y k.1) → Set.Icc (0 : ℝ) 1
  cont : ∀ k : Fin (n + 1), Continuous (fn k)
  diag : ∀ k : Fin (n + 1),
    fn k ⟨(x k.1, y k.1), left_mem_crossSet _ _ _⟩ = ⟨1, zero_le_one, le_rfl⟩
  compat : ∀ (i k : Fin (n + 1)), i < k →
    fn k ⟨(x k.1, y i.1), left_mem_crossSet _ _ _⟩ =
      fn i ⟨(x k.1, y i.1), right_mem_crossSet _ _ _⟩ ∧
    fn k ⟨(x i.1, y k.1), right_mem_crossSet _ _ _⟩ =
      fn i ⟨(x i.1, y k.1), left_mem_crossSet _ _ _⟩
  dense0 : DenseRange (fun q : ℚ ↦ fn 0 ⟨(x 0, q), left_mem_crossSet _ _ _⟩)

private noncomputable def crossPrefixBase {x y : ℕ → ℚ} : CrossExtensionPrefix x y 0 :=
  let h := exists_continuous_crossExtension (n := 0)
    (x := fun _ : Fin 1 ↦ x 0) (y := fun _ : Fin 1 ↦ y 0)
    (fun i j _ ↦ Fin.ext (by omega)) (fun i j _ ↦ Fin.ext (by omega))
    Fin.elim0 Fin.elim0
  { fn := fun k ↦ by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      exact h.choose
    cont := fun k ↦ by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      exact h.choose_spec.1
    diag := fun k ↦ by
      have hk : k = 0 := Fin.ext (by omega)
      subst hk
      exact h.choose_spec.2.1
    compat := fun i k hik ↦ absurd hik (by omega)
    dense0 := h.choose_spec.2.2.2 }

private noncomputable def crossPrefixStep {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) {n : ℕ} (prev : CrossExtensionPrefix x y n) :
    CrossExtensionPrefix x y (n + 1) :=
  let h := exists_continuous_crossExtension (n := n + 1)
    (x := fun i : Fin (n + 2) ↦ x i.1) (y := fun i : Fin (n + 2) ↦ y i.1)
    (fun i j hij ↦ Fin.ext (hx hij)) (fun i j hij ↦ Fin.ext (hy hij))
    (fun i : Fin (n + 1) ↦ prev.fn i ⟨(x (n + 1), y i.1), right_mem_crossSet _ _ _⟩)
    (fun i : Fin (n + 1) ↦ prev.fn i ⟨(x i.1, y (n + 1)), left_mem_crossSet _ _ _⟩)
  { fn := snocCrossFn prev.fn h.choose
    cont := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [snocCrossFn_last]
        exact h.choose_spec.1
      · intro k'
        rw [snocCrossFn_castSucc]
        exact prev.cont k'
    diag := by
      intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [snocCrossFn_last]
        exact h.choose_spec.2.1
      · intro k'
        rw [snocCrossFn_castSucc]
        exact prev.diag k'
    compat := by
      intro i k
      refine Fin.lastCases ?_ ?_ k
      · intro hik
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hik)
        rw [snocCrossFn_last, snocCrossFn_castSucc]
        exact h.choose_spec.2.2.1 i'
      · intro k' hik
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (lt_trans hik (Fin.castSucc_lt_last k')))
        rw [snocCrossFn_castSucc, snocCrossFn_castSucc]
        exact prev.compat i' k' (Fin.castSucc_lt_castSucc_iff.mp hik)
    dense0 := by
      change DenseRange (fun q : ℚ ↦
        snocCrossFn prev.fn h.choose (0 : Fin (n + 1)).castSucc
          ⟨(x 0, q), left_mem_crossSet _ _ _⟩)
      simp only [snocCrossFn_castSucc]
      exact prev.dense0 }

private noncomputable def crossPrefixRec {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) : (n : ℕ) → CrossExtensionPrefix x y n
  | 0 => crossPrefixBase
  | n + 1 => crossPrefixStep hx hy (crossPrefixRec hx hy n)

private lemma crossPrefixRec_castLE {x y : ℕ → ℚ} (hx : Injective x) (hy : Injective y) :
    ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin (m + 1)),
      (crossPrefixRec hx hy n).fn (Fin.castLE (Nat.succ_le_succ hmn) k) =
        (crossPrefixRec hx hy m).fn k
  | m, 0, hmn, k => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0
    rfl
  | m, n + 1, hmn, k => by
    by_cases heq : m = n + 1
    · subst heq
      rfl
    · have hlt : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn heq)
      exact (snocCrossFn_castSucc (crossPrefixRec hx hy n).fn _
        (Fin.castLE (Nat.succ_le_succ hlt) k)).trans (crossPrefixRec_castLE hx hy hlt k)

private noncomputable def crossSeqFn {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) (n : ℕ) :
    crossSet (x n) (y n) → Set.Icc (0 : ℝ) 1 :=
  (crossPrefixRec hx hy n).fn (Fin.last n)

private lemma continuous_crossSeqFn {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) (n : ℕ) :
    Continuous (crossSeqFn hx hy n) :=
  (crossPrefixRec hx hy n).cont (Fin.last n)

private lemma crossSeqFn_diag {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) (n : ℕ) :
    crossSeqFn hx hy n ⟨(x n, y n), left_mem_crossSet _ _ _⟩ = ⟨1, zero_le_one, le_rfl⟩ :=
  (crossPrefixRec hx hy n).diag (Fin.last n)

private lemma crossSeqFn_compat {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) {i k : ℕ} (hik : i < k) :
    crossSeqFn hx hy k ⟨(x k, y i), left_mem_crossSet _ _ _⟩ =
      crossSeqFn hx hy i ⟨(x k, y i), right_mem_crossSet _ _ _⟩ ∧
    crossSeqFn hx hy k ⟨(x i, y k), right_mem_crossSet _ _ _⟩ =
      crossSeqFn hx hy i ⟨(x i, y k), left_mem_crossSet _ _ _⟩ := by
  let i' : Fin (k + 1) := Fin.castLE (Nat.succ_le_succ hik.le) (Fin.last i)
  have hcomp := (crossPrefixRec hx hy k).compat i' (Fin.last k) (Fin.mk_lt_mk.mpr hik)
  have hcast : (crossPrefixRec hx hy k).fn i' = crossSeqFn hx hy i :=
    crossPrefixRec_castLE hx hy hik.le (Fin.last i)
  rw [hcast] at hcomp
  exact hcomp

private lemma crossSeqFn_dense0 {x y : ℕ → ℚ}
    (hx : Injective x) (hy : Injective y) :
    DenseRange (fun q : ℚ ↦ crossSeqFn hx hy 0 ⟨(x 0, q), left_mem_crossSet _ _ _⟩) :=
  (crossPrefixRec hx hy 0).dense0

/-- Theorem 2 (`` in `arXiv:2107.03790`), parameterized directly by bijections
`x, y : ℕ → ℚ`: there exists a separately continuous function `f : ℚ × ℚ → [0, 1]` sending
`A = {(x_n, y_n) | n ∈ ℕ}` to `{1}` whose image `f '' univ` is dense in `[0, 1]`. -/
theorem exists_separatelyContinuous_of_bijective {x y : ℕ → ℚ}
    (hx_bij : Bijective x) (hy_bij : Bijective y) :
    ∃ f : ℚ × ℚ → Set.Icc (0 : ℝ) 1,
      TopologicalSpace.SeparatelyContinuous f ∧
      f '' (range fun n : ℕ ↦ (x n, y n)) = {⟨1, zero_le_one, le_rfl⟩} ∧
      DenseRange f := by
  let ex : ℕ ≃ ℚ := Equiv.ofBijective x hx_bij
  let ey : ℕ ≃ ℚ := Equiv.ofBijective y hy_bij
  let fSeq := crossSeqFn hx_bij.1 hy_bij.1
  let f : ℚ × ℚ → Set.Icc (0 : ℝ) 1 :=
    fun p ↦ fSeq (ex.symm p.1) ⟨(x (ex.symm p.1), p.2), left_mem_crossSet _ _ _⟩
  have hf_vert : ∀ m : ℕ, ∀ q : ℚ,
      f (x m, q) = fSeq m ⟨(x m, q), left_mem_crossSet _ _ _⟩ := by
    intro m q
    have hm : ex.symm (x m) = m := ex.symm_apply_apply m
    change fSeq (ex.symm (x m)) ⟨(x (ex.symm (x m)), q), left_mem_crossSet _ _ _⟩ = _
    revert hm
    generalize ex.symm (x m) = k
    rintro rfl
    rfl
  have hf_horiz : ∀ n : ℕ, ∀ p : ℚ,
      f (p, y n) = fSeq n ⟨(p, y n), right_mem_crossSet _ _ _⟩ := by
    intro n p
    obtain ⟨m, rfl⟩ := hx_bij.2 p
    rw [hf_vert m (y n)]
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact ((crossSeqFn_compat hx_bij.1 hy_bij.1 hmn).2).symm
    · rfl
    · exact (crossSeqFn_compat hx_bij.1 hy_bij.1 hnm).1
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q
    obtain ⟨n, rfl⟩ := hy_bij.2 q
    have heq : (fun p : ℚ ↦ f (p, y n)) =
        (fSeq n) ∘ fun p : ℚ ↦ ⟨(p, y n), right_mem_crossSet _ _ _⟩ := by
      funext p
      exact hf_horiz n p
    rw [heq]
    exact (continuous_crossSeqFn hx_bij.1 hy_bij.1 n).comp (Continuous.subtype_mk (by fun_prop) _)
  · intro p
    obtain ⟨m, rfl⟩ := hx_bij.2 p
    have heq : (fun q : ℚ ↦ f (x m, q)) =
        (fSeq m) ∘ fun q : ℚ ↦ ⟨(x m, q), left_mem_crossSet _ _ _⟩ := by
      funext q
      exact hf_vert m q
    rw [heq]
    exact (continuous_crossSeqFn hx_bij.1 hy_bij.1 m).comp (Continuous.subtype_mk (by fun_prop) _)
  · ext v
    simp only [mem_image, mem_range, exists_exists_eq_and, mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rw [hf_vert n (y n)]
      exact crossSeqFn_diag hx_bij.1 hy_bij.1 n
    · rintro rfl
      refine ⟨0, ?_⟩
      rw [hf_vert 0 (y 0)]
      exact crossSeqFn_diag hx_bij.1 hy_bij.1 0
  · refine (crossSeqFn_dense0 hx_bij.1 hy_bij.1).mono ?_
    rintro v ⟨q, rfl⟩
    refine ⟨(x 0, q), ?_⟩
    exact hf_vert 0 q

/-- Theorem 2 (`` in `arXiv:2107.03790`), pure subset formulation: if `A ⊆ ℚ × ℚ`
has singleton vertical sections `A_x` for all `x ∈ ℚ` and singleton horizontal sections `A^y` for
all `y ∈ ℚ`, then there exists a separately continuous function `f : ℚ × ℚ → [0, 1]` such that
`f '' A` is a singleton and `f '' univ` is dense in `[0, 1]`. -/
theorem exists_separatelyContinuous_of_singleton_sections {A : Set (ℚ × ℚ)}
    (hvert : ∀ x : ℚ, (verticalSection A x).Subsingleton ∧ (verticalSection A x).Nonempty)
    (hhoriz : ∀ y : ℚ, (horizontalSection A y).Subsingleton ∧ (horizontalSection A y).Nonempty) :
    ∃ f : ℚ × ℚ → Set.Icc (0 : ℝ) 1,
      TopologicalSpace.SeparatelyContinuous f ∧
      (∃ c : Set.Icc (0 : ℝ) 1, f '' A = {c}) ∧
      Dense (f '' univ) := by
  classical
  let φ : ℚ → ℚ := fun q ↦ (hvert q).2.choose
  have hφ_mem : ∀ q : ℚ, (q, φ q) ∈ A := fun q ↦
    (mem_verticalSection A q (φ q)).mp (hvert q).2.choose_spec
  have hφ_eq : ∀ {q r : ℚ}, (q, r) ∈ A → φ q = r := fun {q r} hqr ↦
    (hvert q).1 ((mem_verticalSection A q (φ q)).mpr (hφ_mem q))
      ((mem_verticalSection A q r).mpr hqr)
  have hφ_inj : Injective φ := fun q₁ q₂ hq ↦
    (hhoriz (φ q₁)).1 ((mem_horizontalSection A (φ q₁) q₁).mpr (hφ_mem q₁))
      ((mem_horizontalSection A (φ q₁) q₂).mpr (hq ▸ hφ_mem q₂))
  have hφ_surj : Surjective φ := fun r ↦ by
    obtain ⟨q, hq⟩ := (hhoriz r).2
    exact ⟨q, hφ_eq ((mem_horizontalSection A r q).mp hq)⟩
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  let eQ : ℕ ≃ ℚ := (nonempty_denumerable ℚ).some.eqv.symm
  let x : ℕ → ℚ := fun n ↦ eQ n
  let y : ℕ → ℚ := fun n ↦ φ (eQ n)
  have hx_bij : Bijective x := eQ.bijective
  have hy_bij : Bijective y := ⟨hφ_inj.comp eQ.injective, hφ_surj.comp eQ.surjective⟩
  have hA_eq : (range fun n : ℕ ↦ (x n, y n)) = A := by
    ext ⟨q, r⟩
    simp only [mem_range, Prod.mk.injEq, x, y]
    constructor
    · rintro ⟨n, rfl, rfl⟩
      exact hφ_mem (eQ n)
    · intro hqr
      refine ⟨eQ.symm q, eQ.apply_symm_apply q, ?_⟩
      rw [eQ.apply_symm_apply q]
      exact hφ_eq hqr
  obtain ⟨f, hsep, himg, hdense⟩ := exists_separatelyContinuous_of_bijective hx_bij hy_bij
  rw [hA_eq] at himg
  rw [denseRange_iff_closure_range, ← image_univ] at hdense
  exact ⟨f, hsep, ⟨⟨1, zero_le_one, le_rfl⟩, himg⟩, dense_iff_closure_eq.mpr hdense⟩

/-- Theorem 2 (`` in `arXiv:2107.03790`): if `A = {(x_n, y_n) | n ∈ ℕ} ⊆ ℚ × ℚ`
has singleton vertical and horizontal sections `A_{x_n}` and `A^{y_n}` and satisfies
`{x_n | n ∈ ℕ} = {y_n | n ∈ ℕ} = ℚ`, then there exists a separately continuous function
`f : ℚ × ℚ → [0, 1]` such that `f '' A` is a singleton and `f '' univ` is dense in `[0, 1]`. -/
theorem exists_separatelyContinuous_singleton_section_image {x y : ℕ → ℚ}
    (hvert : ∀ n : ℕ, (verticalSection (range fun k ↦ (x k, y k)) (x n)).Subsingleton)
    (hhoriz : ∀ n : ℕ, (horizontalSection (range fun k ↦ (x k, y k)) (y n)).Subsingleton)
    (hx_surj : Surjective x) (hy_surj : Surjective y) :
    ∃ f : ℚ × ℚ → Set.Icc (0 : ℝ) 1,
      TopologicalSpace.SeparatelyContinuous f ∧
      (∃ c : Set.Icc (0 : ℝ) 1, f '' (range fun n : ℕ ↦ (x n, y n)) = {c}) ∧
      Dense (f '' univ) := by
  let A : Set (ℚ × ℚ) := range fun k ↦ (x k, y k)
  refine exists_separatelyContinuous_of_singleton_sections (A := A) ?_ ?_
  · intro q
    obtain ⟨n, rfl⟩ := hx_surj q
    exact ⟨hvert n, ⟨y n, (mem_verticalSection A (x n) (y n)).mpr ⟨n, rfl⟩⟩⟩
  · intro q
    obtain ⟨n, rfl⟩ := hy_surj q
    exact ⟨hhoriz n, ⟨x n, (mem_horizontalSection A (y n) (x n)).mpr ⟨n, rfl⟩⟩⟩

end InductiveGluing

section DenseSequenceAndCorollary

private lemma exists_rat_notMem_finset (S : Finset ℚ) : ∃ q : ℚ, q ∉ S := by
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  exact Infinite.exists_notMem_finset S

private lemma exists_rat_notMem_finset_near (S : Finset ℚ) (c : ℚ) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, q ∉ S ∧ dist (q : ℝ) (c : ℝ) < r := by
  let seq : ℕ → ℚ := fun m ↦ c + 1 / ((m : ℚ) + 1)
  have hseq_inj : Injective seq := by
    intro a b hab
    have h1 : (1 : ℚ) / ((a : ℚ) + 1) = 1 / ((b : ℚ) + 1) := add_left_cancel hab
    have ha0 : ((a : ℚ) + 1) ≠ 0 := by positivity
    have hb0 : ((b : ℚ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff ha0 hb0, one_mul, one_mul] at h1
    exact Nat.cast_injective (add_right_cancel h1.symm)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hnot_all : ¬ ∀ j : ℕ, seq (N + j) ∈ S := by
    intro hall
    have hle := Finset.card_le_card_of_injOn (s := Finset.range (S.card + 1)) (t := S)
      (f := fun j ↦ seq (N + j))
      (fun j _ ↦ hall j)
      (fun a _ b _ hab ↦ Nat.add_left_cancel (hseq_inj hab))
    simp at hle
  push Not at hnot_all
  obtain ⟨j, hj⟩ := hnot_all
  let k := N + j
  refine ⟨seq k, hj, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist_eq : dist ((seq k : ℚ) : ℝ) (c : ℝ) = 1 / ((k : ℝ) + 1) := by
    simp only [seq, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Real.dist_eq,
      add_sub_cancel_left]
    exact abs_of_pos (one_div_pos.mpr hk_pos)
  rw [hdist_eq, div_lt_iff₀ hk_pos]
  have h1 : 1 < r * (N : ℝ) := by
    rw [div_lt_iff₀ hr] at hN
    linarith
  have h2 : r * (N : ℝ) ≤ r * ((k : ℝ) + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    exact_mod_cast (Nat.le_add_right N j |>.trans (Nat.le_succ k))
  linarith

private noncomputable def nextCrossX (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) : ℚ :=
  if n % 3 = 0 then
    if eQ (n / 3) ∉ Finset.univ.image (fun i : Fin n ↦ (prev i).1) then
      eQ (n / 3)
    else
      (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).1)).choose
  else if n % 3 = 1 then
    (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).1)).choose
  else
    (exists_rat_notMem_finset_near
      (Finset.univ.image fun i : Fin n ↦ (prev i).1)
      (eQ2 (Nat.unpair (n / 3)).1).1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose

private noncomputable def nextCrossY (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) : ℚ :=
  if n % 3 = 0 then
    (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).2)).choose
  else if n % 3 = 1 then
    if eQ (n / 3) ∉ Finset.univ.image (fun i : Fin n ↦ (prev i).2) then
      eQ (n / 3)
    else
      (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).2)).choose
  else
    (exists_rat_notMem_finset_near
      (Finset.univ.image fun i : Fin n ↦ (prev i).2)
      (eQ2 (Nat.unpair (n / 3)).1).2 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose

private noncomputable def nextCrossPair (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) : ℚ × ℚ :=
  (nextCrossX eQ eQ2 prev, nextCrossY eQ eQ2 prev)

private lemma nextCrossX_of_mod_zero (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : n % 3 = 0) :
    nextCrossX eQ eQ2 prev =
      if eQ (n / 3) ∉ Finset.univ.image (fun i : Fin n ↦ (prev i).1) then
        eQ (n / 3)
      else
        (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).1)).choose := by
  unfold nextCrossX
  simp only [h0, ↓reduceIte]

private lemma nextCrossX_of_mod_one (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : ¬ n % 3 = 0) (h1 : n % 3 = 1) :
    nextCrossX eQ eQ2 prev =
      (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).1)).choose := by
  unfold nextCrossX
  simp only [h0, ↓reduceIte]
  simp only [h1, ↓reduceIte]

private lemma nextCrossX_of_mod_two (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : ¬ n % 3 = 0) (h1 : ¬ n % 3 = 1) :
    nextCrossX eQ eQ2 prev =
      (exists_rat_notMem_finset_near
        (Finset.univ.image fun i : Fin n ↦ (prev i).1)
        (eQ2 (Nat.unpair (n / 3)).1).1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose := by
  unfold nextCrossX
  simp only [h0, h1, ↓reduceIte]

private lemma nextCrossY_of_mod_zero (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : n % 3 = 0) :
    nextCrossY eQ eQ2 prev =
      (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).2)).choose := by
  unfold nextCrossY
  simp only [h0, ↓reduceIte]

private lemma nextCrossY_of_mod_one (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : ¬ n % 3 = 0) (h1 : n % 3 = 1) :
    nextCrossY eQ eQ2 prev =
      if eQ (n / 3) ∉ Finset.univ.image (fun i : Fin n ↦ (prev i).2) then
        eQ (n / 3)
      else
        (exists_rat_notMem_finset (Finset.univ.image fun i : Fin n ↦ (prev i).2)).choose := by
  unfold nextCrossY
  simp only [h0, ↓reduceIte]
  simp only [h1, ↓reduceIte]

private lemma nextCrossY_of_mod_two (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (h0 : ¬ n % 3 = 0) (h1 : ¬ n % 3 = 1) :
    nextCrossY eQ eQ2 prev =
      (exists_rat_notMem_finset_near
        (Finset.univ.image fun i : Fin n ↦ (prev i).2)
        (eQ2 (Nat.unpair (n / 3)).1).2 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose := by
  unfold nextCrossY
  simp only [h0, h1, ↓reduceIte]

private lemma nextCrossX_notMem (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (i : Fin n) :
    nextCrossX eQ eQ2 prev ≠ (prev i).1 := by
  intro heq
  have hmem : (prev i).1 ∈ Finset.univ.image (fun j : Fin n ↦ (prev j).1) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hnotMem : nextCrossX eQ eQ2 prev ∉ Finset.univ.image (fun j : Fin n ↦ (prev j).1) := by
    by_cases h0 : n % 3 = 0
    · rw [nextCrossX_of_mod_zero eQ eQ2 prev h0]
      by_cases hq0 : eQ (n / 3) ∉ Finset.univ.image (fun j : Fin n ↦ (prev j).1)
      · simp only [hq0, not_false_eq_true, ↓reduceIte]
      · simp only [hq0, ↓reduceIte]
        exact (exists_rat_notMem_finset _).choose_spec
    · by_cases h1 : n % 3 = 1
      · rw [nextCrossX_of_mod_one eQ eQ2 prev h0 h1]
        exact (exists_rat_notMem_finset _).choose_spec
      · rw [nextCrossX_of_mod_two eQ eQ2 prev h0 h1]
        exact (exists_rat_notMem_finset_near _ _ (by positivity)).choose_spec.1
  exact hnotMem (heq ▸ hmem)

private lemma nextCrossY_notMem (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ)
    {n : ℕ} (prev : Fin n → ℚ × ℚ) (i : Fin n) :
    nextCrossY eQ eQ2 prev ≠ (prev i).2 := by
  intro heq
  have hmem : (prev i).2 ∈ Finset.univ.image (fun j : Fin n ↦ (prev j).2) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hnotMem : nextCrossY eQ eQ2 prev ∉ Finset.univ.image (fun j : Fin n ↦ (prev j).2) := by
    by_cases h0 : n % 3 = 0
    · rw [nextCrossY_of_mod_zero eQ eQ2 prev h0]
      exact (exists_rat_notMem_finset _).choose_spec
    · by_cases h1 : n % 3 = 1
      · rw [nextCrossY_of_mod_one eQ eQ2 prev h0 h1]
        by_cases hq1 : eQ (n / 3) ∉ Finset.univ.image (fun j : Fin n ↦ (prev j).2)
        · simp only [hq1, not_false_eq_true, ↓reduceIte]
        · simp only [hq1, ↓reduceIte]
          exact (exists_rat_notMem_finset _).choose_spec
      · rw [nextCrossY_of_mod_two eQ eQ2 prev h0 h1]
        exact (exists_rat_notMem_finset_near _ _ (by positivity)).choose_spec.1
  exact hnotMem (heq ▸ hmem)

private noncomputable def prefixCrossPairs (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ) :
    (n : ℕ) → (Fin n → ℚ × ℚ)
  | 0 => Fin.elim0
  | n + 1 =>
    Fin.snoc (α := fun _ ↦ ℚ × ℚ)
      (prefixCrossPairs eQ eQ2 n) (nextCrossPair eQ eQ2 (prefixCrossPairs eQ eQ2 n))

private noncomputable def seqCrossPair (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ) (n : ℕ) : ℚ × ℚ :=
  prefixCrossPairs eQ eQ2 (n + 1) (Fin.last n)

private lemma prefixCrossPairs_eq_seqCrossPair (eQ : ℕ ≃ ℚ) (eQ2 : ℕ ≃ ℚ × ℚ) :
    ∀ {m i : ℕ} (him : i < m),
      prefixCrossPairs eQ eQ2 m ⟨i, him⟩ = seqCrossPair eQ eQ2 i
  | 0, _, him => absurd him (Nat.not_lt_zero _)
  | m + 1, i, him => by
    by_cases heq : i = m
    · subst heq
      rfl
    · have him' : i < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp him) heq
      have hidx : (⟨i, him⟩ : Fin (m + 1)) = (⟨i, him'⟩ : Fin m).castSucc := rfl
      rw [hidx]
      change Fin.snoc (α := fun _ ↦ ℚ × ℚ) (prefixCrossPairs eQ eQ2 m) _
        (⟨i, him'⟩ : Fin m).castSucc = _
      rw [Fin.snoc_castSucc]
      exact prefixCrossPairs_eq_seqCrossPair eQ eQ2 him'

/-- Existence of a dense subset `A = {(x_n, y_n) | n ∈ ℕ} ⊆ ℚ × ℚ` such that `x, y : ℕ → ℚ`
are bijections and the crosses `({x_n} × ℚ) ∪ (ℚ × {y_n})` cover `ℚ × ℚ`. -/
theorem exists_dense_bijective_cross_seq :
    ∃ x y : ℕ → ℚ,
      Bijective x ∧
      Bijective y ∧
      Dense (range fun n : ℕ ↦ (x n, y n)) ∧
      (⋃ n : ℕ, crossSet (x n) (y n)) = univ := by
  have : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  let eQ : ℕ ≃ ℚ := (nonempty_denumerable ℚ).some.eqv.symm
  let eQ2 : ℕ ≃ ℚ × ℚ := (nonempty_denumerable (ℚ × ℚ)).some.eqv.symm
  let x : ℕ → ℚ := fun n ↦ (seqCrossPair eQ eQ2 n).1
  let y : ℕ → ℚ := fun n ↦ (seqCrossPair eQ eQ2 n).2
  have hx_lt_ne : ∀ {i n : ℕ}, i < n → x n ≠ x i := by
    intro i n hin
    have hxn : x n = nextCrossX eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
      dsimp only [x, seqCrossPair, prefixCrossPairs]
      rw [Fin.snoc_last]
      rfl
    have hxi : x i = (prefixCrossPairs eQ eQ2 n ⟨i, hin⟩).1 :=
      congrArg Prod.fst (prefixCrossPairs_eq_seqCrossPair eQ eQ2 hin).symm
    rw [hxn, hxi]
    exact nextCrossX_notMem eQ eQ2 (prefixCrossPairs eQ eQ2 n) ⟨i, hin⟩
  have hy_lt_ne : ∀ {i n : ℕ}, i < n → y n ≠ y i := by
    intro i n hin
    have hyn : y n = nextCrossY eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
      dsimp only [y, seqCrossPair, prefixCrossPairs]
      rw [Fin.snoc_last]
      rfl
    have hyi : y i = (prefixCrossPairs eQ eQ2 n ⟨i, hin⟩).2 :=
      congrArg Prod.snd (prefixCrossPairs_eq_seqCrossPair eQ eQ2 hin).symm
    rw [hyn, hyi]
    exact nextCrossY_notMem eQ eQ2 (prefixCrossPairs eQ eQ2 n) ⟨i, hin⟩
  have hx_inj : Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (hx_lt_ne hlt)
    · rfl
    · exact absurd hij (hx_lt_ne hgt)
  have hy_inj : Injective y := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm (hy_lt_ne hlt)
    · rfl
    · exact absurd hij (hy_lt_ne hgt)
  have hx_surj : Surjective x := by
    intro q
    let k := eQ.symm q
    let n := 3 * k
    let sx : Finset ℚ := Finset.univ.image fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).1
    by_cases hmem : q ∈ sx
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      refine ⟨i.1, ?_⟩
      dsimp only [x]
      rw [← prefixCrossPairs_eq_seqCrossPair eQ eQ2 i.2]
      exact hi
    · refine ⟨n, ?_⟩
      have hxn : x n = nextCrossX eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
        dsimp only [x, seqCrossPair, prefixCrossPairs]
        rw [Fin.snoc_last]
        rfl
      have hmod : n % 3 = 0 := by omega
      have hdiv : eQ (n / 3) = q := by
        have : n / 3 = k := by omega
        rw [this]
        exact eQ.apply_symm_apply q
      have hnot : q ∉ Finset.univ.image (fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).1) := hmem
      rw [hxn, nextCrossX_of_mod_zero eQ eQ2 _ hmod, hdiv]
      simp only [hnot, not_false_eq_true, ↓reduceIte]
  have hy_surj : Surjective y := by
    intro q
    let k := eQ.symm q
    let n := 3 * k + 1
    let sy : Finset ℚ := Finset.univ.image fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).2
    by_cases hmem : q ∈ sy
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      refine ⟨i.1, ?_⟩
      dsimp only [y]
      rw [← prefixCrossPairs_eq_seqCrossPair eQ eQ2 i.2]
      exact hi
    · refine ⟨n, ?_⟩
      have hyn : y n = nextCrossY eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
        dsimp only [y, seqCrossPair, prefixCrossPairs]
        rw [Fin.snoc_last]
        rfl
      have hmod0 : ¬ n % 3 = 0 := by omega
      have hmod1 : n % 3 = 1 := by omega
      have hdiv : eQ (n / 3) = q := by
        have : n / 3 = k := by omega
        rw [this]
        exact eQ.apply_symm_apply q
      have hnot : q ∉ Finset.univ.image (fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).2) := hmem
      rw [hyn, nextCrossY_of_mod_one eQ eQ2 _ hmod0 hmod1, hdiv]
      simp only [hnot, not_false_eq_true, ↓reduceIte]
  refine ⟨x, y, ⟨hx_inj, hx_surj⟩, ⟨hy_inj, hy_surj⟩, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro U hU ⟨⟨u₀, v₀⟩, huv⟩
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU (u₀, v₀) huv
    let k := eQ2.symm (u₀, v₀)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    let n := 3 * Nat.pair k m + 2
    have hn_ge : m ≤ n := by
      have hkm : k + m ≤ Nat.pair k m := Nat.add_le_pair k m
      omega
    have hmod0 : ¬ n % 3 = 0 := by omega
    have hmod1 : ¬ n % 3 = 1 := by omega
    have htarget : eQ2 (Nat.unpair (n / 3)).1 = (u₀, v₀) := by
      have hdiv : n / 3 = Nat.pair k m := by omega
      rw [hdiv, Nat.unpair_pair]
      exact eQ2.apply_symm_apply (u₀, v₀)
    have hdx : dist ((x n : ℚ) : ℝ) (u₀ : ℝ) < 1 / ((n : ℝ) + 1) := by
      have hxn : x n = nextCrossX eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
        dsimp only [x, seqCrossPair, prefixCrossPairs]
        rw [Fin.snoc_last]
        rfl
      rw [hxn, nextCrossX_of_mod_two eQ eQ2 _ hmod0 hmod1]
      have hspec :=
        (exists_rat_notMem_finset_near
          (Finset.univ.image fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).1)
          (eQ2 (Nat.unpair (n / 3)).1).1
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec.2
      simpa only [htarget] using hspec
    have hdy : dist ((y n : ℚ) : ℝ) (v₀ : ℝ) < 1 / ((n : ℝ) + 1) := by
      have hyn : y n = nextCrossY eQ eQ2 (prefixCrossPairs eQ eQ2 n) := by
        dsimp only [y, seqCrossPair, prefixCrossPairs]
        rw [Fin.snoc_last]
        rfl
      rw [hyn, nextCrossY_of_mod_two eQ eQ2 _ hmod0 hmod1]
      have hspec :=
        (exists_rat_notMem_finset_near
          (Finset.univ.image fun i : Fin n ↦ (prefixCrossPairs eQ eQ2 n i).2)
          (eQ2 (Nat.unpair (n / 3)).1).2
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).choose_spec.2
      simpa only [htarget] using hspec
    have hsmall : 1 / ((n : ℝ) + 1) < ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 < ε * (m : ℝ) := by
        rw [div_lt_iff₀ hε] at hm
        linarith
      have h2 : ε * (m : ℝ) ≤ ε * ((n : ℝ) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        exact_mod_cast (hn_ge.trans (Nat.le_succ n))
      linarith
    have hmem_ball : (x n, y n) ∈ Metric.ball (u₀, v₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hdx.trans hsmall) (hdy.trans hsmall)
    exact ⟨(x n, y n), hball hmem_ball, ⟨n, rfl⟩⟩
  · ext ⟨p, q⟩
    simp only [mem_iUnion, mem_crossSet, mem_univ, iff_true]
    obtain ⟨n, rfl⟩ := hx_surj p
    exact ⟨n, Or.inl rfl⟩

/-- Abstract and Section 1 main result (`arXiv:2107.03790`, lines 41–43 and 60–61): there exist
a separately continuous function `f : ℚ × ℚ → [0, 1]` and a dense subset `D ⊆ ℚ × ℚ` such that
`f '' D` is a singleton (hence not dense in `f '' univ` or in `[0, 1]`), while `f '' univ` is
dense in `[0, 1]`. -/
theorem exists_separatelyContinuous_dense_witness :
    ∃ (f : ℚ × ℚ → Set.Icc (0 : ℝ) 1) (D : Set (ℚ × ℚ)),
      Dense D ∧
      TopologicalSpace.SeparatelyContinuous f ∧
      (∃ c : Set.Icc (0 : ℝ) 1, f '' D = {c}) ∧
      ¬ Dense (f '' D) ∧
      ¬ Dense (Set.rangeFactorization f '' D) ∧
      Dense (f '' univ) := by
  obtain ⟨x, y, hx_bij, hy_bij, hD_dense, _⟩ := exists_dense_bijective_cross_seq
  obtain ⟨_, hvert, hhoriz, hx_range, hy_range⟩ :=
    section_singletons_of_bijective hx_bij hy_bij
  obtain ⟨f, hsep, ⟨c, hc⟩, hdense_univ⟩ :=
    exists_separatelyContinuous_singleton_section_image
      (fun n ↦ (hvert (x n)).1) (fun n ↦ (hhoriz (y n)).1)
      (range_eq_univ.mp hx_range) (range_eq_univ.mp hy_range)
  let U0 : Set (Set.Icc (0 : ℝ) 1) := {t | (t : ℝ) ≠ (c : ℝ)}
  have hU0_open : IsOpen U0 := isOpen_ne.preimage continuous_subtype_val
  let alt : Set.Icc (0 : ℝ) 1 :=
    if (c : ℝ) = 0 then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩
  have halt_mem : alt ∈ U0 := by
    dsimp only [U0, alt, mem_ofPred_eq]
    split_ifs with hc0
    · simp [hc0]
    · simp [Ne.symm hc0]
  have hnot_dense : ¬ Dense (f '' range fun n : ℕ ↦ (x n, y n)) := by
    rw [hc, dense_iff_inter_open]
    push Not
    refine ⟨U0, hU0_open, ⟨alt, halt_mem⟩, ?_⟩
    ext t
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ht rfl
    exact ht rfl
  have hnot_dense_range : ¬ Dense (Set.rangeFactorization f '' range fun n : ℕ ↦ (x n, y n)) := by
    obtain ⟨t, htU0, ⟨p, _, rfl⟩⟩ := hdense_univ.inter_open_nonempty U0 hU0_open ⟨alt, halt_mem⟩
    intro hdense_range
    let U : Set (Set.range f) := {z | ((z : Set.Icc (0 : ℝ) 1) : ℝ) ≠ (c : ℝ)}
    have hU_open : IsOpen U :=
      isOpen_ne.preimage (continuous_subtype_val.comp continuous_subtype_val)
    obtain ⟨z, hzU, ⟨_, ⟨n, rfl⟩, hzn⟩⟩ :=
      hdense_range.inter_open_nonempty U hU_open ⟨⟨f p, mem_range_self p⟩, htU0⟩
    have hfn_mem : f (x n, y n) ∈ f '' range fun k : ℕ ↦ (x k, y k) :=
      ⟨(x n, y n), ⟨n, rfl⟩, rfl⟩
    rw [hc, mem_singleton_iff] at hfn_mem
    have hzc : ((z : Set.Icc (0 : ℝ) 1) : ℝ) = (c : ℝ) := by
      rw [← hzn]
      exact congrArg Subtype.val hfn_mem
    exact hzU hzc
  exact ⟨f, range fun n : ℕ ↦ (x n, y n), hD_dense, hsep, ⟨c, hc⟩, hnot_dense,
    hnot_dense_range, hdense_univ⟩

/-- Corollary 3 (`arXiv:2107.03790`, lines 127–133): there exists a separately continuous function
`f : ℚ × ℚ → [0, 1]` which is not feebly continuous. -/
theorem exists_separatelyContinuous_not_feeblyContinuous :
    ∃ f : ℚ × ℚ → Set.Icc (0 : ℝ) 1,
      TopologicalSpace.SeparatelyContinuous f ∧ ¬ Topology.FeeblyContinuous f := by
  obtain ⟨f, D, hD_dense, hsep, _, hnot_dense, _, _⟩ := exists_separatelyContinuous_dense_witness
  exact ⟨f, hsep, Topology.not_feeblyContinuous_of_dense_not_dense_image hD_dense hnot_dense⟩

/-- Corollary 3 (`arXiv:2107.03790`, lines 41–43 and 127–133): there exists a separately
continuous function `f : ℚ × ℚ → [0, 1]` such that neither `f` nor its surjective corestriction
`Set.rangeFactorization f : ℚ × ℚ → Set.range f` is feebly continuous. -/
theorem exists_separatelyContinuous_rangeFactorization_not_feeblyContinuous :
    ∃ f : ℚ × ℚ → Set.Icc (0 : ℝ) 1,
      TopologicalSpace.SeparatelyContinuous f ∧
      ¬ Topology.FeeblyContinuous f ∧
      ¬ Topology.FeeblyContinuous (Set.rangeFactorization f) := by
  obtain ⟨f, D, hD_dense, hsep, _, hnot_dense, hnot_dense_range, _⟩ :=
    exists_separatelyContinuous_dense_witness
  exact ⟨f, hsep,
    Topology.not_feeblyContinuous_of_dense_not_dense_image hD_dense hnot_dense,
    Topology.not_feeblyContinuous_of_dense_not_dense_image hD_dense hnot_dense_range⟩

end DenseSequenceAndCorollary

end Papers.arxiv_2107_03790
