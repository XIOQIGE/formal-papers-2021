module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Mathlib.Computability.RE
public import Papers.arxiv_2111_15420.FiniteTransducer
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import CslibFrontier.Foundations.Data.List.UnaryCode
import Mathlib.Computability.Reduce

/-!
# Undecidability of inclusion and equality of rational relations

This module formalizes Lisovik's reduction from the Post Correspondence Problem to inclusion
and equality of rational relations with unary output alphabet from Section 2 of Vesa Halava,
*Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`, `main.tex:194-412`):

- Theorem 2.1 (`\label{lause}`, `main.tex:214-398`): inclusion `A ⊆ B` and equality `A = B`
  are undecidable for rational relations in `Rat(Σ* × c*)`.
- Corollary 2.2 (`\label{cor:lis}`, `main.tex:400-412`): inclusion and equality remain
  undecidable for binary input alphabet `Rat({0, 1}* × c*)`.

## Main definitions

- `Papers.arxiv_2111_15420.langOfWords`, `Papers.arxiv_2111_15420.langL0`: Lisovik's
  rational relations `L_u`, `L_v`, and `L_0`.
- `Papers.arxiv_2111_15420.pcpToFTInclusion`: computable many-one reduction from PCP to
  inclusion of finite transducers.

## Main results

- `Papers.arxiv_2111_15420.not_computablePred_ft_subset` and
  `Papers.arxiv_2111_15420.not_computablePred_ft_eq`: Theorem 2.1.
- `Papers.arxiv_2111_15420.not_computablePred_binary_ft_subset` and
  `Papers.arxiv_2111_15420.not_computablePred_binary_ft_eq`: Corollary 2.2.
-/

public section

namespace Papers.arxiv_2111_15420

open Cslib.PostCorrespondence

/-! ### Lisovik's PCP reduction (`main.tex:223-398`) -/

/-- Encode a binary letter into `ℕ` (`false ↦ 0` for `a`, `true ↦ 1` for `b`). -/
def encodeBit (b : Bool) : ℕ :=
  if b then 1 else 0

/-- Encode a binary word into `List ℕ` using `{0, 1}`. -/
def encodeWord (w : List Bool) : List ℕ :=
  w.map encodeBit

/-- Encode a PCP index `α < n` as symbol `i_α = 2 + α ∈ ℕ`. -/
def idxSym (α : ℕ) : ℕ :=
  2 + α

/-- Unary word `c^m` over `Unit`. -/
def cPow (m : ℕ) : List Unit :=
  List.replicate m ()

/-- `encodeBit false = 0`. -/
@[simp]
theorem encodeBit_false : encodeBit false = 0 := by rfl

/-- `encodeBit true = 1`. -/
@[simp]
theorem encodeBit_true : encodeBit true = 1 := by rfl

/-- `encodeWord [] = []`. -/
@[simp]
theorem encodeWord_nil : encodeWord [] = [] := by rfl

/-- `encodeWord (b :: w) = encodeBit b :: encodeWord w`. -/
@[simp]
theorem encodeWord_cons (b : Bool) (w : List Bool) :
    encodeWord (b :: w) = encodeBit b :: encodeWord w := by rfl

/-- `encodeWord (u ++ v) = encodeWord u ++ encodeWord v`. -/
@[simp]
theorem encodeWord_append (u v : List Bool) :
    encodeWord (u ++ v) = encodeWord u ++ encodeWord v :=
  List.map_append

/-- `idxSym α = 2 + α`. -/
theorem idxSym_eq (α : ℕ) : idxSym α = 2 + α := by rfl

/-- Length of `cPow m`. -/
@[simp]
theorem length_cPow (m : ℕ) : (cPow m).length = m :=
  List.length_replicate

/-- `cPow 0 = []`. -/
@[simp]
theorem cPow_zero : cPow 0 = [] := by rfl

/-- Every word over `Unit` equals `cPow` of its length. -/
theorem eq_cPow_length_public (y : List Unit) : y = cPow y.length := by
  induction y with
  | nil => rfl
  | cons u us ih =>
    cases u
    simp only [cPow, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-- `encodeBit` is injective. -/
theorem encodeBit_injective : Function.Injective encodeBit := by
  intro a b h
  cases a <;> cases b <;> simp [encodeBit] at h ⊢

/-- `encodeWord` is injective. -/
theorem encodeWord_injective : Function.Injective encodeWord :=
  List.map_injective_iff.mpr encodeBit_injective

/-- Every symbol of `encodeWord w` is strictly less than `2`. -/
theorem encodeWord_lt_two (w : List Bool) : ∀ x ∈ encodeWord w, x < 2 := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
  cases b <;> simp [encodeBit]

/-- Every symbol `idxSym α` is at least `2`. -/
theorem two_le_idxSym (α : ℕ) : 2 ≤ idxSym α := by
  simp [idxSym]

/-- Unique splitting of `idxs.map idxSym ++ encodeWord w` into index prefix and binary suffix. -/
theorem split_idx_encodeWord {idxs₁ idxs₂ : List ℕ} {w₁ w₂ : List Bool}
    (h : idxs₁.map idxSym ++ encodeWord w₁ = idxs₂.map idxSym ++ encodeWord w₂) :
    idxs₁ = idxs₂ ∧ w₁ = w₂ := by
  have hlen : idxs₁.length = idxs₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hx : (idxs₁.map idxSym ++ encodeWord w₁)[idxs₁.length]? =
          (idxs₂.map idxSym ++ encodeWord w₂)[idxs₁.length]? := congrArg (·[idxs₁.length]?) h
      have h1 : idxs₁.length < (idxs₂.map idxSym).length := by simpa using hlt
      rw [List.getElem?_append_right (by simp), List.getElem?_append_left h1] at hx
      simp only [List.length_map, Nat.sub_self, List.getElem?_map,
        List.getElem?_eq_getElem hlt] at hx
      cases hw1 : w₁ with
      | nil => simp [encodeWord, hw1] at hx
      | cons b bs =>
        simp only [encodeWord, hw1, List.map_cons, List.getElem?_cons_zero] at hx
        cases b <;> simp [encodeBit, idxSym] at hx <;> omega
    · have hx : (idxs₁.map idxSym ++ encodeWord w₁)[idxs₂.length]? =
          (idxs₂.map idxSym ++ encodeWord w₂)[idxs₂.length]? := congrArg (·[idxs₂.length]?) h
      have h1 : idxs₂.length < (idxs₁.map idxSym).length := by simpa using hgt
      rw [List.getElem?_append_left h1, List.getElem?_append_right (by simp)] at hx
      simp only [List.length_map, Nat.sub_self, List.getElem?_map,
        List.getElem?_eq_getElem hgt] at hx
      cases hw2 : w₂ with
      | nil => simp [encodeWord, hw2] at hx
      | cons b bs =>
        simp only [encodeWord, hw2, List.map_cons, List.getElem?_cons_zero] at hx
        cases b <;> simp [encodeBit, idxSym] at hx; omega
  have hlen' : (idxs₁.map idxSym).length = (idxs₂.map idxSym).length := by simpa using hlen
  obtain ⟨hidx, hw⟩ := List.append_inj h hlen'
  have hidx' : idxs₁ = idxs₂ :=
    List.map_injective_iff.mpr (fun a b hab => by unfold idxSym at hab; omega) hidx
  exact ⟨hidx', encodeWord_injective hw⟩

/-- List of all binary words of a given length `k`. -/
def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolWords k).flatMap fun w => [false :: w, true :: w]

/-- `w ∈ allBoolWords k` iff `w.length = k`. -/
theorem mem_allBoolWords_iff (k : ℕ) (w : List Bool) :
    w ∈ allBoolWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [allBoolWords]
  | succ k ih =>
    simp only [allBoolWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩ <;> simp [(ih v).mp hv]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b v =>
        refine ⟨v, (ih v).mpr (by simpa using hlen), ?_⟩
        cases b <;> simp

/-- `allBoolWords` is primitive recursive. -/
theorem primrec_allBoolWords : Primrec allBoolWords := by
  have hstep : Primrec fun l : List (List Bool) =>
      l.flatMap fun w => [false :: w, true :: w] :=
    Primrec.list_flatMap Primrec.id
      ((Primrec.list_cons.comp
        (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
        (Primrec.list_cons.comp
          (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
          (Primrec.const []))).to₂)
  exact (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
    (hstep.comp Primrec.snd).to₂).of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [id_eq] at ih ⊢
      rw [Function.iterate_succ_apply', ih]; rfl

/-- Generator pairs for `L₁`: `{(i_α, c^{|u_α| + 1}) | α < n}`. -/
def pairsL1 (U : List (List Bool)) : List (List ℕ × List Unit) :=
  (List.range U.length).map fun α => ([idxSym α], cPow ((U.getD α []).length + 1))

/-- Generator pairs `{(i_α, c) | α < n}`. -/
def pairsIdxC1 (n : ℕ) : List (List ℕ × List Unit) :=
  (List.range n).map fun α => ([idxSym α], cPow 1)

/-- Generator pairs `{(a, c), (b, c)}`. -/
def pairsBitC1 : List (List ℕ × List Unit) :=
  [([0], cPow 1), ([1], cPow 1)]

/-- Generator pairs `{(a, c^2), (b, c^2)}`. -/
def pairsBitC2 : List (List ℕ × List Unit) :=
  [([0], cPow 2), ([1], cPow 2)]

/-- `S_β(U) = { μ ∈ {0,1}^* | |μ| = |u_β|, μ ≠ u_β }` (`main.tex:241`). -/
def mismatchWords (u : List Bool) : List (List Bool) :=
  (allBoolWords u.length).filter (· != u)

/-- Characterization of membership in `mismatchWords u`. -/
theorem mem_mismatchWords_iff (u μ : List Bool) :
    μ ∈ mismatchWords u ↔ μ.length = u.length ∧ μ ≠ u := by
  simp only [mismatchWords, List.mem_filter, bne_iff_ne, ne_eq, mem_allBoolWords_iff]

/-- Finite transducer for `L₁(U)` (`main.tex:231`). -/
def ftL1 (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  (FiniteTransducer.ofPairs (pairsL1 U)).star

/-- Finite transducer for `L_{β j}(U)` (`main.tex:234`), with `j` ranging over `1 .. |u_β|`. -/
def ftLbj (U : List (List Bool)) (β j : ℕ) : FiniteTransducer ℕ Unit :=
  ((ftL1 U).concat (FiniteTransducer.ofPairs [([idxSym β], cPow j)])).concat
    (FiniteTransducer.ofPairs (pairsIdxC1 U.length)).star

/-- Finite transducer for `L₂(U)` (`main.tex:232`). -/
def ftL2 (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  FiniteTransducer.unionList <|
    (List.range U.length).flatMap fun β =>
      (List.range (U.getD β []).length).map fun j0 => ftLbj U β (j0 + 1)

/-- Finite transducer for `L₃(U)` (`main.tex:235`). -/
def ftL3 (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  (ftL2 U).concat (FiniteTransducer.ofPairs pairsBitC1).star

/-- Finite transducer for `L₄(U)` (`main.tex:236-237`). -/
def ftL4 (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  ((ftL1 U).concat (FiniteTransducer.ofPairs pairsBitC1).star).concat
    (FiniteTransducer.ofPairs pairsBitC2).plus

/-- Finite transducer for `M_{β μ}(U)` (`main.tex:245-246`). -/
def ftMbm (U : List (List Bool)) (β : ℕ) (μ : List Bool) : FiniteTransducer ℕ Unit :=
  (((((ftL1 U).concat (FiniteTransducer.ofPairs [([idxSym β], cPow 1)])).concat
    (FiniteTransducer.ofPairs (pairsIdxC1 U.length)).star).concat
      (FiniteTransducer.ofPairs pairsBitC1).star).concat
        (FiniteTransducer.ofPairs [(encodeWord μ, cPow (2 * (U.getD β []).length))])).concat
          (FiniteTransducer.ofPairs pairsBitC2).star

/-- Finite transducer for `L₅(U)` (`main.tex:243`). -/
def ftL5 (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  FiniteTransducer.unionList <|
    (List.range U.length).flatMap fun β =>
      (mismatchWords (U.getD β [])).map fun μ => ftMbm U β μ

/-- Finite transducer for `L_u = L₃ ∪ L₄ ∪ L₅` (`main.tex:250`). -/
def ftOfWords (U : List (List Bool)) : FiniteTransducer ℕ Unit :=
  ((ftL3 U).union (ftL4 U)).union (ftL5 U)

/-- Finite transducer for `L₀` (`main.tex:258`). -/
def ftL0 (n : ℕ) : FiniteTransducer ℕ Unit :=
  (FiniteTransducer.ofPairs (pairsIdxC1 n)).plus.concat
    (FiniteTransducer.ofPairs pairsBitC2).plus

/-- Mathematical relation `L_u = L₃ ∪ L₄ ∪ L₅` for a list of words `U`. -/
def langOfWords (U : List (List Bool)) : Set (List ℕ × List Unit) :=
  (ftOfWords U).relation

/-- Decomposition of `langOfWords U` as the union of `L₃`, `L₄`, and `L₅`. -/
theorem langOfWords_eq_union (U : List (List Bool)) :
    langOfWords U = (ftL3 U).relation ∪ (ftL4 U).relation ∪ (ftL5 U).relation := by
  rw [langOfWords, ftOfWords, FiniteTransducer.relation_union, FiniteTransducer.relation_union]

/-- Mathematical relation `L₀` for `n` dominoes. -/
def langL0 (n : ℕ) : Set (List ℕ × List Unit) :=
  (ftL0 n).relation

/-! ### Exact membership characterizations of `L₀, L₁, L₂, L₃, L₄, L₅` -/

/-- Sum of lengths `∑_{α ∈ idxs} |u_α|`. -/
def sumWordLen (U : List (List Bool)) (idxs : List ℕ) : ℕ :=
  (idxs.map fun α => (U.getD α []).length).sum

/-- Concatenation `u_{α_1} ⋯ u_{α_s}` of indexed words. -/
def concatWords (U : List (List Bool)) (idxs : List ℕ) : List Bool :=
  idxs.flatMap fun α => U.getD α []

/-- `sumWordLen U [] = 0`. -/
@[simp]
theorem sumWordLen_nil (U : List (List Bool)) : sumWordLen U [] = 0 := by rfl

/-- `sumWordLen U (α :: idxs) = (U.getD α []).length + sumWordLen U idxs`. -/
@[simp]
theorem sumWordLen_cons (U : List (List Bool)) (α : ℕ) (idxs : List ℕ) :
    sumWordLen U (α :: idxs) = (U.getD α []).length + sumWordLen U idxs := by rfl

/-- `sumWordLen` distributes over append. -/
@[simp]
theorem sumWordLen_append (U : List (List Bool)) (l₁ l₂ : List ℕ) :
    sumWordLen U (l₁ ++ l₂) = sumWordLen U l₁ + sumWordLen U l₂ := by
  simp [sumWordLen]

@[simp]
private theorem length_concatWords (U : List (List Bool)) (idxs : List ℕ) :
    (concatWords U idxs).length = sumWordLen U idxs := by
  simp [concatWords, sumWordLen, List.length_flatMap]

/-- Concatenation of `cPow` words. -/
@[simp]
theorem cPow_append (m₁ m₂ : ℕ) : cPow m₁ ++ cPow m₂ = cPow (m₁ + m₂) := by
  simp [cPow, List.replicate_append_replicate]

private theorem eq_cPow_length (y : List Unit) : y = cPow y.length := by
  induction y with
  | nil => rfl
  | cons u us ih =>
    cases u
    simp only [cPow, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

private theorem cPow_injective : Function.Injective cPow := by
  intro m₁ m₂ h
  have := congrArg List.length h
  simpa [cPow] using this

private theorem mem_star_pairsL1_iff (U : List (List Bool)) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (ftL1 U).relation ↔
      ∃ idxs : List ℕ, (∀ α ∈ idxs, α < U.length) ∧
        w = idxs.map idxSym ∧ y = cPow (sumWordLen U idxs + idxs.length) := by
  rw [ftL1, FiniteTransducer.relation_star, FiniteTransducer.relation_ofPairs,
    mem_relStar_iff_exists_list]
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons p ps ih =>
      have hp : p ∈ pairsL1 U := hps p List.mem_cons_self
      rcases List.mem_map.mp hp with ⟨α, hα, rfl⟩
      have hαlt : α < U.length := List.mem_range.mp hα
      rcases ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) with
        ⟨idxs, hlt, hw, hy⟩
      refine ⟨α :: idxs, ?_, ?_, ?_⟩
      · intro β hβ
        rcases List.mem_cons.mp hβ with rfl | hβ'
        · exact hαlt
        · exact hlt β hβ'
      · simp [hw]
      · simp only [List.map_cons, List.flatten_cons, hy, cPow_append, sumWordLen, List.sum_cons,
          List.length_cons]
        congr 1; omega
  · rintro ⟨idxs, hlt, rfl, rfl⟩
    induction idxs with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons α idxs ih =>
      rcases ih (fun β hβ => hlt β (List.mem_cons_of_mem _ hβ)) with ⟨ps, hps, hw, hy⟩
      refine ⟨([idxSym α], cPow ((U.getD α []).length + 1)) :: ps, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_map.mpr ⟨α, List.mem_range.mpr (hlt α List.mem_cons_self), rfl⟩
        · exact hps p hp'
      · simp [hw]
      · simp only [List.map_cons, List.flatten_cons, ← hy, cPow_append, sumWordLen, List.sum_cons,
          List.length_cons]
        congr 1; omega

private theorem mem_star_pairsIdxC1_iff (n : ℕ) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (FiniteTransducer.ofPairs (pairsIdxC1 n)).star.relation ↔
      ∃ idxs : List ℕ, (∀ α ∈ idxs, α < n) ∧ w = idxs.map idxSym ∧ y = cPow idxs.length := by
  rw [FiniteTransducer.relation_star, FiniteTransducer.relation_ofPairs,
    mem_relStar_iff_exists_list]
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons p ps ih =>
      rcases List.mem_map.mp (hps p List.mem_cons_self) with ⟨α, hα, rfl⟩
      rcases ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) with ⟨idxs, hlt, hw, hy⟩
      refine ⟨α :: idxs, ?_, by simp [hw], ?_⟩
      · intro β hβ
        rcases List.mem_cons.mp hβ with rfl | hβ'
        · exact List.mem_range.mp hα
        · exact hlt β hβ'
      · simp [hy, cPow_append, Nat.add_comm]
  · rintro ⟨idxs, hlt, rfl, rfl⟩
    induction idxs with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons α idxs ih =>
      rcases ih (fun β hβ => hlt β (List.mem_cons_of_mem _ hβ)) with ⟨ps, hps, hw, hy⟩
      refine ⟨([idxSym α], cPow 1) :: ps, ?_, by simp [hw], ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.mem_map.mpr ⟨α, List.mem_range.mpr (hlt α List.mem_cons_self), rfl⟩
        · exact hps p hp'
      · simp [← hy, cPow_append, Nat.add_comm]

private theorem mem_plus_pairsIdxC1_iff (n : ℕ) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (FiniteTransducer.ofPairs (pairsIdxC1 n)).plus.relation ↔
      ∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ α ∈ idxs, α < n) ∧
        w = idxs.map idxSym ∧ y = cPow idxs.length := by
  rw [FiniteTransducer.relation_plus, mem_relPlus_iff, ← FiniteTransducer.relation_star,
    mem_relMul_iff]
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rw [FiniteTransducer.relation_ofPairs] at h₁
    rcases List.mem_map.mp h₁ with ⟨α, hα, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rcases (mem_star_pairsIdxC1_iff n w₂ y₂).mp h₂ with ⟨idxs, hlt, rfl, rfl⟩
    refine ⟨α :: idxs, List.cons_ne_nil _ _, ?_, by simp, by simp [cPow_append, Nat.add_comm]⟩
    intro β hβ
    rcases List.mem_cons.mp hβ with rfl | hβ'
    · exact List.mem_range.mp hα
    · exact hlt β hβ'
  · rintro ⟨idxs, hne, hlt, rfl, rfl⟩
    rcases List.exists_cons_of_ne_nil hne with ⟨α, idxs', rfl⟩
    refine ⟨[idxSym α], idxs'.map idxSym, cPow 1, cPow idxs'.length, ?_, ?_, by simp, ?_⟩
    · rw [FiniteTransducer.relation_ofPairs]
      exact List.mem_map.mpr ⟨α, List.mem_range.mpr (hlt α List.mem_cons_self), rfl⟩
    · exact (mem_star_pairsIdxC1_iff n _ _).mpr
        ⟨idxs', fun β hβ => hlt β (List.mem_cons_of_mem _ hβ), rfl, rfl⟩
    · simp [cPow_append, Nat.add_comm]

private theorem mem_star_pairsBitC1_iff (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (FiniteTransducer.ofPairs pairsBitC1).star.relation ↔
      ∃ v : List Bool, w = encodeWord v ∧ y = cPow v.length := by
  rw [FiniteTransducer.relation_star, FiniteTransducer.relation_ofPairs,
    mem_relStar_iff_exists_list]
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons p ps ih =>
      have hp : p ∈ pairsBitC1 := hps p List.mem_cons_self
      rcases ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) with ⟨v, hw, hy⟩
      simp only [pairsBitC1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨false :: v, by simp [encodeWord, encodeBit, hw],
          by simp [hy, cPow_append, Nat.add_comm]⟩
      · exact ⟨true :: v, by simp [encodeWord, encodeBit, hw],
          by simp [hy, cPow_append, Nat.add_comm]⟩
  · rintro ⟨v, rfl, rfl⟩
    induction v with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons b v ih =>
      rcases ih with ⟨ps, hps, hw, hy⟩
      refine ⟨([encodeBit b], cPow 1) :: ps, ?_, by simp only [List.map_cons, List.flatten_cons,
          ← hw, encodeWord, List.singleton_append],
        by simp [← hy, cPow_append, Nat.add_comm]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · cases b <;> simp [pairsBitC1, encodeBit]
      · exact hps p hp'

private theorem mem_star_pairsBitC2_iff (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (FiniteTransducer.ofPairs pairsBitC2).star.relation ↔
      ∃ v : List Bool, w = encodeWord v ∧ y = cPow (2 * v.length) := by
  rw [FiniteTransducer.relation_star, FiniteTransducer.relation_ofPairs,
    mem_relStar_iff_exists_list]
  constructor
  · rintro ⟨ps, hps, rfl, rfl⟩
    induction ps with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons p ps ih =>
      have hp : p ∈ pairsBitC2 := hps p List.mem_cons_self
      rcases ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) with ⟨v, hw, hy⟩
      simp only [pairsBitC2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨false :: v, by simp [encodeWord, encodeBit, hw], ?_⟩
        simp only [List.map_cons, List.flatten_cons, hy, cPow_append, List.length_cons]
        congr 1; omega
      · refine ⟨true :: v, by simp [encodeWord, encodeBit, hw], ?_⟩
        simp only [List.map_cons, List.flatten_cons, hy, cPow_append, List.length_cons]
        congr 1; omega
  · rintro ⟨v, rfl, rfl⟩
    induction v with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons b v ih =>
      rcases ih with ⟨ps, hps, hw, hy⟩
      refine ⟨([encodeBit b], cPow 2) :: ps, ?_, by simp only [List.map_cons, List.flatten_cons,
          ← hw, encodeWord, List.singleton_append], ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · cases b <;> simp [pairsBitC2, encodeBit]
        · exact hps p hp'
      · simp only [List.map_cons, List.flatten_cons, ← hy, cPow_append, List.length_cons]
        congr 1; omega

private theorem mem_plus_pairsBitC2_iff (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (FiniteTransducer.ofPairs pairsBitC2).plus.relation ↔
      ∃ v : List Bool, v ≠ [] ∧ w = encodeWord v ∧ y = cPow (2 * v.length) := by
  rw [FiniteTransducer.relation_plus, mem_relPlus_iff, ← FiniteTransducer.relation_star,
    mem_relMul_iff]
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rw [FiniteTransducer.relation_ofPairs] at h₁
    rcases (mem_star_pairsBitC2_iff w₂ y₂).mp h₂ with ⟨v, rfl, rfl⟩
    simp only [Set.mem_ofPred_eq, pairsBitC2, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨false :: v, List.cons_ne_nil _ _, by simp [encodeWord, encodeBit], ?_⟩
      simp only [cPow_append, List.length_cons]; congr 1; omega
    · refine ⟨true :: v, List.cons_ne_nil _ _, by simp [encodeWord, encodeBit], ?_⟩
      simp only [cPow_append, List.length_cons]; congr 1; omega
  · rintro ⟨v, hne, rfl, rfl⟩
    rcases List.exists_cons_of_ne_nil hne with ⟨b, v', rfl⟩
    refine ⟨[encodeBit b], encodeWord v', cPow 2, cPow (2 * v'.length), ?_, ?_,
      by simp [encodeWord], ?_⟩
    · rw [FiniteTransducer.relation_ofPairs]
      cases b <;> simp [pairsBitC2, encodeBit]
    · exact (mem_star_pairsBitC2_iff _ _).mpr ⟨v', rfl, rfl⟩
    · simp only [cPow_append, List.length_cons]; congr 1; omega

/-- Exact membership characterization of `L₀` (`main.tex:258`). -/
theorem mem_langL0_iff (n : ℕ) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ langL0 n ↔
      ∃ (idxs : List ℕ) (v : List Bool),
        idxs ≠ [] ∧ (∀ α ∈ idxs, α < n) ∧ v ≠ [] ∧
        w = idxs.map idxSym ++ encodeWord v ∧ y = cPow (idxs.length + 2 * v.length) := by
  rw [langL0, ftL0, FiniteTransducer.relation_concat, mem_relMul_iff]
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rcases (mem_plus_pairsIdxC1_iff n w₁ y₁).mp h₁ with ⟨idxs, hne, hlt, rfl, rfl⟩
    rcases (mem_plus_pairsBitC2_iff w₂ y₂).mp h₂ with ⟨v, hv, rfl, rfl⟩
    exact ⟨idxs, v, hne, hlt, hv, rfl, by simp [cPow_append]⟩
  · rintro ⟨idxs, v, hne, hlt, hv, rfl, rfl⟩
    exact ⟨idxs.map idxSym, encodeWord v, cPow idxs.length, cPow (2 * v.length),
      (mem_plus_pairsIdxC1_iff n _ _).mpr ⟨idxs, hne, hlt, rfl, rfl⟩,
      (mem_plus_pairsBitC2_iff _ _).mpr ⟨v, hv, rfl, rfl⟩, rfl, by simp [cPow_append]⟩

/-- Exact membership characterization of `L₃(U)` (`main.tex:235`). -/
theorem mem_ftL3_iff (U : List (List Bool)) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (ftL3 U).relation ↔
      ∃ (pre suf : List ℕ) (β j : ℕ) (v : List Bool),
        (∀ α ∈ pre, α < U.length) ∧ β < U.length ∧ 1 ≤ j ∧ j ≤ (U.getD β []).length ∧
        (∀ α ∈ suf, α < U.length) ∧
        w = (pre ++ β :: suf).map idxSym ++ encodeWord v ∧
        y = cPow (sumWordLen U pre + pre.length + j + suf.length + v.length) := by
  rw [ftL3, FiniteTransducer.relation_concat, mem_relMul_iff]
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rcases (mem_star_pairsBitC1_iff w₂ y₂).mp h₂ with ⟨v, rfl, rfl⟩
    rw [ftL2, FiniteTransducer.relation_unionList] at h₁
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range, List.mem_map] at h₁
    rcases h₁ with ⟨_, ⟨β, hβ, j0, hj0, rfl⟩, hbj⟩
    rw [ftLbj, FiniteTransducer.relation_concat, mem_relMul_iff] at hbj
    rcases hbj with ⟨wa, wb, ya, yb, ha, hb, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at ha
    rcases ha with ⟨wa1, wa2, ya1, ya2, ha1, ha2, rfl, rfl⟩
    rcases (mem_star_pairsL1_iff U wa1 ya1).mp ha1 with ⟨pre, hpre, rfl, rfl⟩
    rw [FiniteTransducer.relation_ofPairs] at ha2
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Prod.mk.injEq] at ha2
    rcases ha2 with ⟨rfl, rfl⟩
    rcases (mem_star_pairsIdxC1_iff U.length wb yb).mp hb with ⟨suf, hsuf, rfl, rfl⟩
    refine ⟨pre, suf, β, j0 + 1, v, hpre, hβ, by omega, by omega, hsuf, ?_, ?_⟩
    · simp [List.append_assoc]
    · simp only [cPow_append]
  · rintro ⟨pre, suf, β, j, v, hpre, hβ, hj1, hj2, hsuf, rfl, rfl⟩
    refine ⟨(pre ++ β :: suf).map idxSym, encodeWord v,
      cPow (sumWordLen U pre + pre.length + j + suf.length), cPow v.length, ?_,
      (mem_star_pairsBitC1_iff _ _).mpr ⟨v, rfl, rfl⟩, rfl, by simp [cPow_append]⟩
    rw [ftL2, FiniteTransducer.relation_unionList]
    simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨ftLbj U β j, ⟨β, hβ, j - 1, by omega, by congr 1; omega⟩, ?_⟩
    rw [ftLbj, FiniteTransducer.relation_concat, mem_relMul_iff]
    refine ⟨pre.map idxSym ++ [idxSym β], suf.map idxSym,
      cPow (sumWordLen U pre + pre.length + j), cPow suf.length, ?_,
      (mem_star_pairsIdxC1_iff U.length _ _).mpr ⟨suf, hsuf, rfl, rfl⟩,
      by simp [List.append_assoc], by simp [cPow_append]⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff]
    refine ⟨pre.map idxSym, [idxSym β], cPow (sumWordLen U pre + pre.length), cPow j,
      (mem_star_pairsL1_iff U _ _).mpr ⟨pre, hpre, rfl, rfl⟩, ?_, rfl, by simp [cPow_append]⟩
    rw [FiniteTransducer.relation_ofPairs]
    simp

/-- Exact membership characterization of `L₄(U)` (`main.tex:236-237`). -/
theorem mem_ftL4_iff (U : List (List Bool)) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (ftL4 U).relation ↔
      ∃ (idxs : List ℕ) (x z : List Bool),
        (∀ α ∈ idxs, α < U.length) ∧ z ≠ [] ∧
        w = idxs.map idxSym ++ encodeWord (x ++ z) ∧
        y = cPow (sumWordLen U idxs + idxs.length + x.length + 2 * z.length) := by
  rw [ftL4, FiniteTransducer.relation_concat, mem_relMul_iff]
  constructor
  · rintro ⟨w₁, w₂, y₁, y₂, h₁, h₂, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at h₁
    rcases h₁ with ⟨wa, wb, ya, yb, ha, hb, rfl, rfl⟩
    rcases (mem_star_pairsL1_iff U wa ya).mp ha with ⟨idxs, hlt, rfl, rfl⟩
    rcases (mem_star_pairsBitC1_iff wb yb).mp hb with ⟨x, rfl, rfl⟩
    rcases (mem_plus_pairsBitC2_iff w₂ y₂).mp h₂ with ⟨z, hz, rfl, rfl⟩
    refine ⟨idxs, x, z, hlt, hz, ?_, ?_⟩
    · simp [encodeWord, List.append_assoc]
    · simp only [cPow_append]
  · rintro ⟨idxs, x, z, hlt, hz, rfl, rfl⟩
    refine ⟨idxs.map idxSym ++ encodeWord x, encodeWord z,
      cPow (sumWordLen U idxs + idxs.length + x.length), cPow (2 * z.length), ?_,
      (mem_plus_pairsBitC2_iff _ _).mpr ⟨z, hz, rfl, rfl⟩,
      by simp [encodeWord, List.append_assoc], by simp [cPow_append]⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff]
    exact ⟨idxs.map idxSym, encodeWord x, cPow (sumWordLen U idxs + idxs.length), cPow x.length,
      (mem_star_pairsL1_iff U _ _).mpr ⟨idxs, hlt, rfl, rfl⟩,
      (mem_star_pairsBitC1_iff _ _).mpr ⟨x, rfl, rfl⟩, rfl, by simp [cPow_append]⟩

/-- Exact membership characterization of `L₅(U)` (`main.tex:243`). -/
theorem mem_ftL5_iff (U : List (List Bool)) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ (ftL5 U).relation ↔
      ∃ (pre suf : List ℕ) (β : ℕ) (γ₁ μ γ₂ : List Bool),
        (∀ α ∈ pre, α < U.length) ∧ β < U.length ∧ (∀ α ∈ suf, α < U.length) ∧
        μ.length = (U.getD β []).length ∧ μ ≠ U.getD β [] ∧
        w = (pre ++ β :: suf).map idxSym ++ encodeWord (γ₁ ++ μ ++ γ₂) ∧
        y = cPow (sumWordLen U pre + pre.length + 1 + suf.length + γ₁.length +
          2 * μ.length + 2 * γ₂.length) := by
  rw [ftL5, FiniteTransducer.relation_unionList]
  simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨_, ⟨β, hβ, μ, hμ, rfl⟩, hm⟩
    simp only [mismatchWords, List.mem_filter, bne_iff_ne, ne_eq, mem_allBoolWords_iff] at hμ
    rcases hμ with ⟨hμlen, hμne⟩
    rw [ftMbm, FiniteTransducer.relation_concat, mem_relMul_iff] at hm
    rcases hm with ⟨w5, w6, y5, y6, h5, h6, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at h5
    rcases h5 with ⟨w4, wμ, y4, yμ, h4, hμp, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at h4
    rcases h4 with ⟨w3, wg1, y3, yg1, h3, hg1, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at h3
    rcases h3 with ⟨w2, wsuf, y2, ysuf, h2, hsuf, rfl, rfl⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff] at h2
    rcases h2 with ⟨w1, wβ, y1, yβ, h1, hβp, rfl, rfl⟩
    rcases (mem_star_pairsL1_iff U w1 y1).mp h1 with ⟨pre, hpre, rfl, rfl⟩
    rw [FiniteTransducer.relation_ofPairs] at hβp hμp
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Prod.mk.injEq] at hβp hμp
    rcases hβp with ⟨rfl, rfl⟩
    rcases hμp with ⟨rfl, rfl⟩
    rcases (mem_star_pairsIdxC1_iff U.length wsuf ysuf).mp hsuf with ⟨suf, hsuf', rfl, rfl⟩
    rcases (mem_star_pairsBitC1_iff wg1 yg1).mp hg1 with ⟨γ₁, rfl, rfl⟩
    rcases (mem_star_pairsBitC2_iff w6 y6).mp h6 with ⟨γ₂, rfl, rfl⟩
    refine ⟨pre, suf, β, γ₁, μ, γ₂, hpre, hβ, hsuf', hμlen, hμne, ?_, ?_⟩
    · simp [encodeWord, List.append_assoc]
    · simp only [cPow_append, hμlen]
  · rintro ⟨pre, suf, β, γ₁, μ, γ₂, hpre, hβ, hsuf, hμlen, hμne, rfl, rfl⟩
    have hμmem : μ ∈ mismatchWords (U.getD β []) := by
      simp only [mismatchWords, List.mem_filter, bne_iff_ne, ne_eq, mem_allBoolWords_iff]
      exact ⟨hμlen, hμne⟩
    refine ⟨ftMbm U β μ, ⟨β, hβ, μ, hμmem, rfl⟩, ?_⟩
    rw [ftMbm, FiniteTransducer.relation_concat, mem_relMul_iff]
    refine ⟨(pre ++ β :: suf).map idxSym ++ encodeWord (γ₁ ++ μ), encodeWord γ₂,
      cPow (sumWordLen U pre + pre.length + 1 + suf.length + γ₁.length + 2 * μ.length),
      cPow (2 * γ₂.length), ?_, (mem_star_pairsBitC2_iff _ _).mpr ⟨γ₂, rfl, rfl⟩,
      by simp [encodeWord, List.append_assoc], by simp [cPow_append]⟩
    rw [FiniteTransducer.relation_concat, mem_relMul_iff]
    refine ⟨(pre ++ β :: suf).map idxSym ++ encodeWord γ₁, encodeWord μ,
      cPow (sumWordLen U pre + pre.length + 1 + suf.length + γ₁.length),
      cPow (2 * (U.getD β []).length), ?_, ?_,
      by simp [encodeWord, List.append_assoc], by simp [cPow_append, hμlen]⟩
    · rw [FiniteTransducer.relation_concat, mem_relMul_iff]
      refine ⟨(pre ++ β :: suf).map idxSym, encodeWord γ₁,
        cPow (sumWordLen U pre + pre.length + 1 + suf.length), cPow γ₁.length, ?_,
        (mem_star_pairsBitC1_iff _ _).mpr ⟨γ₁, rfl, rfl⟩, rfl, by simp [cPow_append]⟩
      rw [FiniteTransducer.relation_concat, mem_relMul_iff]
      refine ⟨pre.map idxSym ++ [idxSym β], suf.map idxSym,
        cPow (sumWordLen U pre + pre.length + 1), cPow suf.length, ?_,
        (mem_star_pairsIdxC1_iff U.length _ _).mpr ⟨suf, hsuf, rfl, rfl⟩,
        by simp [List.append_assoc], by simp [cPow_append]⟩
      rw [FiniteTransducer.relation_concat, mem_relMul_iff]
      refine ⟨pre.map idxSym, [idxSym β], cPow (sumWordLen U pre + pre.length), cPow 1,
        (mem_star_pairsL1_iff U _ _).mpr ⟨pre, hpre, rfl, rfl⟩, ?_, rfl, by simp [cPow_append]⟩
      rw [FiniteTransducer.relation_ofPairs]; simp
    · rw [FiniteTransducer.relation_ofPairs]; simp

/-! ### Core combinatorial lemma (`main.tex:268-391`) -/

private theorem exists_split_of_lt_sumWordLen (U : List (List Bool)) :
    ∀ (idxs : List ℕ) (m : ℕ), m < sumWordLen U idxs →
      ∃ pre suf β, idxs = pre ++ β :: suf ∧
        sumWordLen U pre ≤ m ∧ m < sumWordLen U pre + (U.getD β []).length
  | [], m, hm => by simp [sumWordLen] at hm
  | α :: idxs, m, hm => by
    by_cases h : m < (U.getD α []).length
    · exact ⟨[], idxs, α, rfl, by simp, by simpa using h⟩
    · have hm' : m - (U.getD α []).length < sumWordLen U idxs := by
        simp only [sumWordLen_cons] at hm
        omega
      rcases exists_split_of_lt_sumWordLen U idxs (m - (U.getD α []).length) hm' with
        ⟨pre, suf, β, rfl, h1, h2⟩
      refine ⟨α :: pre, suf, β, rfl, ?_, ?_⟩
      · simp only [sumWordLen_cons]; omega
      · simp only [sumWordLen_cons]; omega

private theorem exists_mismatch_of_eq_len (U : List (List Bool)) :
    ∀ (idxs : List ℕ) (w : List Bool),
      w.length = sumWordLen U idxs → w ≠ concatWords U idxs →
      ∃ pre suf β γ₁ μ γ₂,
        idxs = pre ++ β :: suf ∧ w = γ₁ ++ μ ++ γ₂ ∧
        γ₁.length = sumWordLen U pre ∧ μ.length = (U.getD β []).length ∧ μ ≠ U.getD β []
  | [], w, hlen, hne => by
    simp only [sumWordLen_nil, List.length_eq_zero_iff] at hlen
    exact absurd hlen (by simpa [concatWords] using hne)
  | α :: idxs, w, hlen, hne => by
    have hα : (U.getD α []).length ≤ w.length := by
      simp only [sumWordLen_cons] at hlen; omega
    let μ := w.take (U.getD α []).length
    let rest := w.drop (U.getD α []).length
    have hw : w = μ ++ rest := (List.take_append_drop _ _).symm
    have hμlen : μ.length = (U.getD α []).length := List.length_take_of_le hα
    by_cases hμ : μ = U.getD α []
    · have hrest_len : rest.length = sumWordLen U idxs := by
        have := congrArg List.length hw
        simp only [List.length_append, hμlen, sumWordLen_cons] at this hlen
        omega
      have hrest_ne : rest ≠ concatWords U idxs := by
        intro heq
        apply hne
        rw [hw, hμ, heq]; rfl
      rcases exists_mismatch_of_eq_len U idxs rest hrest_len hrest_ne with
        ⟨pre, suf, β, γ₁, μ', γ₂, rfl, hrest_eq, hγ1, hμ'len, hμ'ne⟩
      refine ⟨α :: pre, suf, β, μ ++ γ₁, μ', γ₂, rfl, ?_, ?_, hμ'len, hμ'ne⟩
      · rw [hw, hrest_eq]; simp [List.append_assoc]
      · simp [sumWordLen_cons, hμlen, hγ1]
    · exact ⟨[], idxs, α, [], μ, rest, rfl, by simpa using hw, by simp, hμlen, hμ⟩

/-- **Core characterization of `L_u`** (`main.tex:268-391`): for any nonempty index sequence
`idxs` in `{0, ..., |U|-1}` and nonempty binary word `w₁`, the `L₀`-pair
`(i_{α_1}⋯i_{α_s} w₁, c^{s + 2|w₁|})` lies in `L_u = L₃ ∪ L₄ ∪ L₅` if and only if
`w₁ ≠ u_{α_1} ⋯ u_{α_s}`. -/
theorem mem_langOfWords_iff (U : List (List Bool)) {idxs : List ℕ} {w₁ : List Bool}
    (hlt : ∀ α ∈ idxs, α < U.length) :
    (idxs.map idxSym ++ encodeWord w₁, cPow (idxs.length + 2 * w₁.length)) ∈ langOfWords U ↔
      w₁ ≠ concatWords U idxs := by
  rw [langOfWords, ftOfWords, FiniteTransducer.relation_union, FiniteTransducer.relation_union]
  simp only [Set.mem_union]
  constructor
  · -- Forward: if w₁ = concatWords U idxs, then the pair lies in none of L₃, L₄, L₅.
    intro hmem heq
    subst heq
    rcases hmem with (h3 | h4) | h5
    · -- (i) Not in L₃ (`main.tex:275-286`)
      rcases (mem_ftL3_iff U _ _).mp h3 with
        ⟨pre, suf, β, j, v, -, -, hj1, hj2, -, hw, hy⟩
      obtain ⟨hidxs, hv⟩ := split_idx_encodeWord hw
      have hylen := cPow_injective hy
      rw [← hv, hidxs] at hylen
      simp only [length_concatWords, sumWordLen_append, sumWordLen_cons,
        List.length_append, List.length_cons] at hylen
      omega
    · -- (ii) Not in L₄ (`main.tex:288-300`)
      rcases (mem_ftL4_iff U _ _).mp h4 with ⟨idxs', x, z, -, hz, hw, hy⟩
      obtain ⟨hidxs, hv⟩ := split_idx_encodeWord hw
      have hylen := cPow_injective hy
      have hvlen := congrArg List.length hv
      have hzpos : 0 < z.length := List.length_pos_iff.mpr hz
      rw [hidxs] at hylen hvlen
      simp only [length_concatWords, List.length_append] at hylen hvlen
      omega
    · -- (iii) Not in L₅ (`main.tex:302-328`)
      rcases (mem_ftL5_iff U _ _).mp h5 with
        ⟨pre, suf, β, γ₁, μ, γ₂, -, -, -, hμlen, hμne, hw, hy⟩
      obtain ⟨hidxs, hv⟩ := split_idx_encodeWord hw
      have hylen := cPow_injective hy
      have hvlen := congrArg List.length hv
      rw [hidxs] at hylen hvlen hv
      simp only [length_concatWords, sumWordLen_append, sumWordLen_cons,
        List.length_append, List.length_cons] at hylen hvlen
      have hγ1 : γ₁.length = sumWordLen U pre := by omega
      have hcat : concatWords U (pre ++ β :: suf) =
          concatWords U pre ++ U.getD β [] ++ concatWords U suf := by
        simp [concatWords, List.append_assoc]
      rw [hcat] at hv
      have h1 : (concatWords U pre).length = γ₁.length := by
        rw [length_concatWords, hγ1]
      have hpre_eq : concatWords U pre ++ (U.getD β [] ++ concatWords U suf) =
          γ₁ ++ (μ ++ γ₂) := by
        simpa [List.append_assoc] using hv
      obtain ⟨-, htail⟩ := List.append_inj hpre_eq h1
      obtain ⟨hμeq, -⟩ := List.append_inj htail hμlen.symm
      exact hμne hμeq.symm
  · -- Backward: if w₁ ≠ concatWords U idxs, place it in L₄, L₃, or L₅ (`main.tex:347-391`).
    intro hne
    rcases lt_trichotomy w₁.length (sumWordLen U idxs) with hltlen | heqlen | hgtlen
    · -- Case (ii): |w₁| < ∑ k_{α_i} → L₃
      left; left
      rcases exists_split_of_lt_sumWordLen U idxs w₁.length hltlen with
        ⟨pre, suf, β, rfl, h1, h2⟩
      refine (mem_ftL3_iff U _ _).mpr
        ⟨pre, suf, β, w₁.length - sumWordLen U pre + 1, w₁,
          fun α hα => hlt α (List.mem_append_left _ hα),
          hlt β (List.mem_append_right _ List.mem_cons_self),
          by omega, by omega,
          fun α hα => hlt α (List.mem_append_right _ (List.mem_cons_of_mem _ hα)),
          rfl, ?_⟩
      congr 1
      simp only [List.length_append, List.length_cons]
      omega
    · -- Case (iii): |w₁| = ∑ k_{α_i} and w₁ ≠ u_{α_1}...u_{α_s} → L₅
      right
      rcases exists_mismatch_of_eq_len U idxs w₁ heqlen hne with
        ⟨pre, suf, β, γ₁, μ, γ₂, rfl, hw1, hγ1, hμlen, hμne⟩
      refine (mem_ftL5_iff U _ _).mpr
        ⟨pre, suf, β, γ₁, μ, γ₂,
          fun α hα => hlt α (List.mem_append_left _ hα),
          hlt β (List.mem_append_right _ List.mem_cons_self),
          fun α hα => hlt α (List.mem_append_right _ (List.mem_cons_of_mem _ hα)),
          hμlen, hμne, by rw [hw1], ?_⟩
      congr 1
      have hw1len := congrArg List.length hw1
      simp only [List.length_append, List.length_cons] at hw1len ⊢
      omega
    · -- Case (i): |w₁| > ∑ k_{α_i} → L₄
      left; right
      let x := w₁.take (sumWordLen U idxs)
      let z := w₁.drop (sumWordLen U idxs)
      have hw1 : w₁ = x ++ z := (List.take_append_drop _ _).symm
      have hxlen : x.length = sumWordLen U idxs := by simp [x, le_of_lt hgtlen]
      have hzlen : z.length = w₁.length - sumWordLen U idxs := by simp [z]
      have hzne : z ≠ [] := by
        intro hz
        have : z.length = 0 := by simp [hz]
        omega
      refine (mem_ftL4_iff U _ _).mpr ⟨idxs, x, z, hlt, hzne, by rw [hw1], ?_⟩
      congr 1; omega

/-! ### Reduction from PCP to `FiniteTransducer` inclusion and equality -/

/-- Replace any PCP instance containing the trivial empty domino `⟨[], []⟩` by a fixed
solvable non-empty instance, ensuring every domino has a non-empty top or bottom. -/
def sanitizePCP (P : List (Domino Bool)) : List (Domino Bool) :=
  if ⟨[], []⟩ ∈ P then [⟨[false], [false]⟩] else P

/-- `sanitizePCP` preserves PCP solvability. -/
theorem solvable_sanitizePCP_iff (P : List (Domino Bool)) :
    Solvable (sanitizePCP P) ↔ Solvable P := by
  unfold sanitizePCP
  split_ifs with h
  · constructor
    · intro _
      exact ⟨[⟨[], []⟩], List.cons_ne_nil _ _, by simpa using h, rfl⟩
    · intro _
      exact ⟨[⟨[false], [false]⟩], List.cons_ne_nil _ _, by simp, rfl⟩
  · rfl

/-- Every domino in `sanitizePCP P` has a non-empty top or bottom word. -/
theorem sanitizePCP_nonBothEmpty (P : List (Domino Bool)) :
    ∀ d ∈ sanitizePCP P, d.top ≠ [] ∨ d.bottom ≠ [] := by
  unfold sanitizePCP
  split_ifs with h
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact Or.inl (List.cons_ne_nil _ _)
  · intro d hd
    by_contra hboth
    push Not at hboth
    rcases d with ⟨t, b⟩
    simp only at hboth
    rw [hboth.1, hboth.2] at hd
    exact h hd

/-- Lisovik's Claim (`main.tex:262-265`): for any PCP instance `P` with no `(ε, ε)` domino,
`L₀ ⊆ L_u ∪ L_v` holds if and only if `P` has no solution. -/
theorem langL0_subset_union_iff_not_solvable {P : List (Domino Bool)}
    (hP : ∀ d ∈ P, d.top ≠ [] ∨ d.bottom ≠ []) :
    langL0 P.length ⊆ langOfWords (P.map Domino.top) ∪ langOfWords (P.map Domino.bottom) ↔
      ¬ Solvable P := by
  set U := P.map Domino.top
  set V := P.map Domino.bottom
  have hUlen : U.length = P.length := List.length_map _
  have hVlen : V.length = P.length := List.length_map _
  have htop_eq : ∀ idxs : List (Fin P.length),
      concatWords U (idxs.map Fin.val) = tops (idxs.map P.get) := by
    intro idxs
    induction idxs with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, concatWords, List.flatMap_cons, tops_cons]
      have hget : U.getD i.val [] = (P.get i).top := by
        simp [U, List.getD_eq_getElem?_getD, i.isLt]
      rw [hget]
      exact congrArg ((P.get i).top ++ ·) ih
  have hbot_eq : ∀ idxs : List (Fin P.length),
      concatWords V (idxs.map Fin.val) = bottoms (idxs.map P.get) := by
    intro idxs
    induction idxs with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, concatWords, List.flatMap_cons, bottoms_cons]
      have hget : V.getD i.val [] = (P.get i).bottom := by
        simp [V, List.getD_eq_getElem?_getD, i.isLt]
      rw [hget]
      exact congrArg ((P.get i).bottom ++ ·) ih
  constructor
  · intro hsub hsol
    rcases (solvable_iff_exists_indices P).mp hsol with ⟨is, hne, heq⟩
    have hidx_ne : is.map Fin.val ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
    have hidx_lt : ∀ α ∈ is.map Fin.val, α < P.length := by
      intro α hα
      rcases List.mem_map.mp hα with ⟨i, _, rfl⟩
      exact i.isLt
    have hw1_ne : tops (is.map P.get) ≠ [] := by
      rcases List.exists_cons_of_ne_nil hne with ⟨i, is', rfl⟩
      rcases hP (P.get i) (List.get_mem P i) with ht | hb
      · simp only [List.map_cons, tops_cons, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun h => absurd h ht
      · rw [heq]
        simp only [List.map_cons, bottoms_cons, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun h => absurd h hb
    have hmem0 : ((is.map Fin.val).map idxSym ++ encodeWord (tops (is.map P.get)),
        cPow ((is.map Fin.val).length + 2 * (tops (is.map P.get)).length)) ∈ langL0 P.length :=
      (mem_langL0_iff P.length _ _).mpr ⟨is.map Fin.val, tops (is.map P.get),
        hidx_ne, hidx_lt, hw1_ne, rfl, rfl⟩
    have hmemUV := hsub hmem0
    rcases hmemUV with hu | hv
    · have := (mem_langOfWords_iff U (by simp [hUlen])).mp hu
      exact this (htop_eq is).symm
    · have := (mem_langOfWords_iff V (by simp [hVlen])).mp hv
      exact this (heq.trans (hbot_eq is).symm)
  · intro hnsol ⟨w, y⟩ hmem0
    rcases (mem_langL0_iff P.length w y).mp hmem0 with
      ⟨idxs, w₁, hne, hlt, hw₁, rfl, rfl⟩
    have hnotboth : w₁ ≠ concatWords U idxs ∨ w₁ ≠ concatWords V idxs := by
      by_contra hboth
      push Not at hboth
      let is : List (Fin P.length) := idxs.attach.map fun ⟨α, hα⟩ => ⟨α, hlt α hα⟩
      have hmap : is.map Fin.val = idxs := by
        simp [is]
      have his_ne : is ≠ [] := fun h => hne (by rw [← hmap, h, List.map_nil])
      have hsol : Solvable P := (solvable_iff_exists_indices P).mpr ⟨is, his_ne, by
        rw [← htop_eq is, ← hbot_eq is, hmap, ← hboth.1, ← hboth.2]⟩
      exact hnsol hsol
    rcases hnotboth with hu | hv
    · exact Or.inl ((mem_langOfWords_iff U (by rw [hUlen]; exact hlt)).mpr hu)
    · exact Or.inr ((mem_langOfWords_iff V (by rw [hVlen]; exact hlt)).mpr hv)

/-! ### Primitive recursiveness of Lisovik's transducer reduction -/

private theorem primrec_cPow : Primrec cPow := by
  have h : Primrec fun n : ℕ => (List.range n).map fun _ => () :=
    Primrec.list_map Primrec.list_range (Primrec.const ()).to₂
  exact h.of_eq fun n => by
    rw [cPow, List.map_const', List.length_range]

private theorem primrec_encodeBit : Primrec encodeBit :=
  Primrec.dom_finite _

private theorem primrec_encodeWord : Primrec encodeWord :=
  Primrec.list_map Primrec.id (primrec_encodeBit.comp Primrec.snd).to₂

private theorem primrec_idxSym : Primrec idxSym :=
  Primrec.nat_add.comp (Primrec.const 2) Primrec.id

private theorem primrec_pairsL1 : Primrec pairsL1 := by
  refine Primrec.list_map (Primrec.list_range.comp Primrec.list_length) ?_
  have h1 : Primrec fun p : List (List Bool) × ℕ => [idxSym p.2] :=
    Primrec.list_cons.comp (primrec_idxSym.comp Primrec.snd) (Primrec.const [])
  have h2 : Primrec fun p : List (List Bool) × ℕ => cPow ((p.1.getD p.2 []).length + 1) :=
    primrec_cPow.comp (Primrec.succ.comp
      (Primrec.list_length.comp
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd)))
  exact (h1.pair h2).to₂

private theorem primrec_pairsIdxC1 : Primrec pairsIdxC1 := by
  refine Primrec.list_map Primrec.list_range ?_
  have h1 : Primrec fun p : ℕ × ℕ => [idxSym p.2] :=
    Primrec.list_cons.comp (primrec_idxSym.comp Primrec.snd) (Primrec.const [])
  exact (h1.pair (Primrec.const (cPow 1))).to₂

private theorem primrec_ftL1 : Primrec ftL1 :=
  primrec_star.comp (primrec_ofPairs.comp primrec_pairsL1)

private theorem primrec_ftLbj :
    Primrec fun p : List (List Bool) × ℕ × ℕ => ftLbj p.1 p.2.1 p.2.2 := by
  have hmid : Primrec fun p : List (List Bool) × ℕ × ℕ =>
      FiniteTransducer.ofPairs [([idxSym p.2.1], cPow p.2.2)] :=
    primrec_ofPairs.comp (Primrec.list_cons.comp
      ((Primrec.list_cons.comp (primrec_idxSym.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const [])).pair (primrec_cPow.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const []))
  have h1 : Primrec fun p : List (List Bool) × ℕ × ℕ =>
      (ftL1 p.1).concat (FiniteTransducer.ofPairs [([idxSym p.2.1], cPow p.2.2)]) :=
    primrec₂_concat.comp (primrec_ftL1.comp Primrec.fst) hmid
  have h2 : Primrec fun p : List (List Bool) × ℕ × ℕ =>
      (FiniteTransducer.ofPairs (pairsIdxC1 p.1.length)).star :=
    primrec_star.comp (primrec_ofPairs.comp
      (primrec_pairsIdxC1.comp (Primrec.list_length.comp Primrec.fst)))
  exact primrec₂_concat.comp h1 h2

private theorem primrec_ftL2 : Primrec ftL2 := by
  refine primrec_unionList.comp ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have hinner : Primrec fun p : List (List Bool) × ℕ =>
      (List.range (p.1.getD p.2 []).length).map fun j0 => ftLbj p.1 p.2 (j0 + 1) := by
    refine Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd))) ?_
    exact (primrec_ftLbj.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂
  exact hinner.to₂

private theorem primrec_ftL3 : Primrec ftL3 :=
  primrec₂_concat.comp primrec_ftL2
    (Primrec.const (FiniteTransducer.ofPairs pairsBitC1).star)

private theorem primrec_ftL4 : Primrec ftL4 :=
  primrec₂_concat.comp
    (primrec₂_concat.comp primrec_ftL1
      (Primrec.const (FiniteTransducer.ofPairs pairsBitC1).star))
    (Primrec.const (FiniteTransducer.ofPairs pairsBitC2).plus)

/-- `mismatchWords` is primitive recursive. -/
theorem primrec_mismatchWords : Primrec mismatchWords := by
  have hfilt : Primrec fun u : List Bool =>
      (allBoolWords u.length).filter (fun μ => decide (μ ≠ u)) :=
    (PrimrecRel.listFilter (R := fun μ u => μ ≠ u)
      (PrimrecRel.not Primrec.eq)).comp (primrec_allBoolWords.comp Primrec.list_length) Primrec.id
  exact hfilt.of_eq fun u => by
    simp only [mismatchWords]
    congr 1
    funext x
    cases h : (x == u) <;> simp_all [bne]

private theorem primrec_ftMbm :
    Primrec fun p : List (List Bool) × ℕ × List Bool => ftMbm p.1 p.2.1 p.2.2 := by
  have h1 : Primrec fun p : List (List Bool) × ℕ × List Bool => ftL1 p.1 :=
    primrec_ftL1.comp Primrec.fst
  have h2 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      FiniteTransducer.ofPairs [([idxSym p.2.1], cPow 1)] :=
    primrec_ofPairs.comp (Primrec.list_cons.comp
      ((Primrec.list_cons.comp (primrec_idxSym.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const [])).pair (Primrec.const (cPow 1)))
      (Primrec.const []))
  have h3 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      (FiniteTransducer.ofPairs (pairsIdxC1 p.1.length)).star :=
    primrec_star.comp (primrec_ofPairs.comp
      (primrec_pairsIdxC1.comp (Primrec.list_length.comp Primrec.fst)))
  have h4 : Primrec fun _ : List (List Bool) × ℕ × List Bool =>
      (FiniteTransducer.ofPairs pairsBitC1).star := Primrec.const _
  have h5 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      FiniteTransducer.ofPairs [(encodeWord p.2.2, cPow (2 * (p.1.getD p.2.1 []).length))] :=
    primrec_ofPairs.comp (Primrec.list_cons.comp
      ((primrec_encodeWord.comp (Primrec.snd.comp Primrec.snd)).pair
        (primrec_cPow.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.list_length.comp
            ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst
              (Primrec.fst.comp Primrec.snd))))))
      (Primrec.const []))
  have h6 : Primrec fun _ : List (List Bool) × ℕ × List Bool =>
      (FiniteTransducer.ofPairs pairsBitC2).star := Primrec.const _
  exact primrec₂_concat.comp
    (primrec₂_concat.comp
      (primrec₂_concat.comp
        (primrec₂_concat.comp (primrec₂_concat.comp h1 h2) h3) h4) h5) h6

private theorem primrec_ftL5 : Primrec ftL5 := by
  refine primrec_unionList.comp ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have hinner : Primrec fun p : List (List Bool) × ℕ =>
      (mismatchWords (p.1.getD p.2 [])).map fun μ => ftMbm p.1 p.2 μ := by
    refine Primrec.list_map
      (primrec_mismatchWords.comp
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd)) ?_
    exact (primrec_ftMbm.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact hinner.to₂

/-- `ftOfWords` is primitive recursive. -/
theorem primrec_ftOfWords : Primrec ftOfWords :=
  primrec₂_union.comp (primrec₂_union.comp primrec_ftL3 primrec_ftL4) primrec_ftL5

/-- `ftL0` is primitive recursive. -/
theorem primrec_ftL0 : Primrec ftL0 :=
  primrec₂_concat.comp
    (primrec_plus.comp (primrec_ofPairs.comp primrec_pairsIdxC1))
    (Primrec.const (FiniteTransducer.ofPairs pairsBitC2).plus)

/-- `sanitizePCP` is primitive recursive. -/
theorem primrec_sanitizePCP : Primrec sanitizePCP := by
  have hmem : PrimrecPred fun P : List (Domino Bool) => (⟨[], []⟩ : Domino Bool) ∈ P := by
    have h := (PrimrecRel.exists_mem_list (R := fun (d : Domino Bool) (_ : Unit) =>
      d = (⟨[], []⟩ : Domino Bool))
      (Primrec.eq.comp Primrec.fst (Primrec.const (⟨[], []⟩ : Domino Bool)))).comp
      Primrec.id (Primrec.const ())
    exact h.of_eq fun P => by simp
  exact Primrec.ite hmem (Primrec.const ([⟨[false], [false]⟩] : List (Domino Bool))) Primrec.id

/-- The reduction from PCP over `Bool` to inclusion of finite transducers over `ℕ × Unit`. -/
def pcpToFTInclusion (P : List (Domino Bool)) :
    FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit :=
  let P' := sanitizePCP P
  (ftL0 P'.length, (ftOfWords (P'.map Domino.top)).union (ftOfWords (P'.map Domino.bottom)))

/-- `pcpToFTInclusion` is primitive recursive. -/
theorem primrec_pcpToFTInclusion : Primrec pcpToFTInclusion := by
  have htop : Primrec fun P : List (Domino Bool) => (sanitizePCP P).map Domino.top :=
    Primrec.list_map primrec_sanitizePCP (Domino.primrec_top.comp Primrec.snd).to₂
  have hbot : Primrec fun P : List (Domino Bool) => (sanitizePCP P).map Domino.bottom :=
    Primrec.list_map primrec_sanitizePCP (Domino.primrec_bottom.comp Primrec.snd).to₂
  exact (primrec_ftL0.comp (Primrec.list_length.comp primrec_sanitizePCP)).pair
    (primrec₂_union.comp (primrec_ftOfWords.comp htop) (primrec_ftOfWords.comp hbot))

/-- Correctness of `pcpToFTInclusion`: inclusion holds iff the PCP instance is unsolvable. -/
theorem pcpToFTInclusion_iff (P : List (Domino Bool)) :
    (pcpToFTInclusion P).1.relation ⊆ (pcpToFTInclusion P).2.relation ↔ ¬ Solvable P := by
  dsimp only [pcpToFTInclusion]
  rw [FiniteTransducer.relation_union]
  change langL0 (sanitizePCP P).length ⊆
    langOfWords ((sanitizePCP P).map Domino.top) ∪
    langOfWords ((sanitizePCP P).map Domino.bottom) ↔ ¬ Solvable P
  rw [langL0_subset_union_iff_not_solvable (sanitizePCP_nonBothEmpty P),
    solvable_sanitizePCP_iff]

/-! ### Theorem 2.1 and Corollary 2.2 -/

/-- **Theorem 2.1 (1)** (`main.tex:214-221`): inclusion `A ⊆ B` of two rational
relations in `Rat(Σ* × c*)` (here `Σ = ℕ`, `c = Unit`) is undecidable. -/
theorem not_computablePred_ft_subset :
    ¬ ComputablePred (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation ⊆ p.2.relation) := by
  intro h
  have hnot : ComputablePred (fun P : List (Domino Bool) => ¬ Solvable P) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨pcpToFTInclusion, primrec_pcpToFTInclusion.to_comp,
        fun P => (pcpToFTInclusion_iff P).symm⟩ h
  exact not_computablePred_solvable_bool
    (hnot.not.of_eq fun P => not_not)

/-- **Theorem 2.1 (2)** (`main.tex:214-221`): equality `A = B` of two rational
relations in `Rat(Σ* × c*)` is undecidable. -/
theorem not_computablePred_ft_eq :
    ¬ ComputablePred (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation = p.2.relation) := by
  intro h
  have hred : (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation ⊆ p.2.relation) ≤₀
      (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation = p.2.relation) := by
    refine ⟨fun p => (p.1.union p.2, p.2),
      ((primrec₂_union.comp Primrec.fst Primrec.snd).pair Primrec.snd).to_comp,
      fun p => ?_⟩
    dsimp only
    rw [FiniteTransducer.relation_union, Set.union_eq_right]
  exact not_computablePred_ft_subset (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Corollary 2.2 (1)** (`main.tex:400-406`): inclusion `A ⊆ B` of two
rational relations in `Rat({0, 1}* × c*)` is undecidable. -/
theorem not_computablePred_binary_ft_subset :
    ¬ ComputablePred (fun p : FiniteTransducer Bool Unit × FiniteTransducer Bool Unit =>
      p.1.relation ⊆ p.2.relation) := by
  intro h
  have hmap : Primrec (FiniteTransducer.mapInput List.unaryCode :
      FiniteTransducer ℕ Unit → FiniteTransducer Bool Unit) :=
    primrec_mapInput List.primrec_unaryCode
  have hred : (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation ⊆ p.2.relation) ≤₀
      (fun p : FiniteTransducer Bool Unit × FiniteTransducer Bool Unit =>
      p.1.relation ⊆ p.2.relation) :=
    ⟨fun p => (p.1.mapInput List.unaryCode, p.2.mapInput List.unaryCode),
      ((hmap.comp Primrec.fst).pair (hmap.comp Primrec.snd)).to_comp,
      fun p => (FiniteTransducer.relation_mapInput_subset_iff
        List.flatMap_unaryCode_injective p.1 p.2).symm⟩
  exact not_computablePred_ft_subset (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Corollary 2.2 (2)** (`main.tex:400-406`): equality `A = B` of two
rational relations in `Rat({0, 1}* × c*)` is undecidable. -/
theorem not_computablePred_binary_ft_eq :
    ¬ ComputablePred (fun p : FiniteTransducer Bool Unit × FiniteTransducer Bool Unit =>
      p.1.relation = p.2.relation) := by
  intro h
  have hmap : Primrec (FiniteTransducer.mapInput List.unaryCode :
      FiniteTransducer ℕ Unit → FiniteTransducer Bool Unit) :=
    primrec_mapInput List.primrec_unaryCode
  have hred : (fun p : FiniteTransducer ℕ Unit × FiniteTransducer ℕ Unit =>
      p.1.relation = p.2.relation) ≤₀
      (fun p : FiniteTransducer Bool Unit × FiniteTransducer Bool Unit =>
      p.1.relation = p.2.relation) :=
    ⟨fun p => (p.1.mapInput List.unaryCode, p.2.mapInput List.unaryCode),
      ((hmap.comp Primrec.fst).pair (hmap.comp Primrec.snd)).to_comp,
      fun p => (FiniteTransducer.relation_mapInput_eq_iff
        List.flatMap_unaryCode_injective p.1 p.2).symm⟩
  exact not_computablePred_ft_eq (ComputablePred.computable_of_manyOneReducible hred h)

/-! ### Non-vacuity witness for finite transducers -/

/-- Non-degenerate witness: two finite transducers over `Bool × Unit` with strict inclusion
`O(T₁) ⊊ O(T₂)`. -/
theorem exists_ft_strict_subset_witness :
    ∃ T₁ T₂ : FiniteTransducer Bool Unit,
      T₁.relation ⊆ T₂.relation ∧ T₁.relation ≠ T₂.relation := by
  let T₁ := FiniteTransducer.ofPairs [([false], [()])]
  let T₂ := FiniteTransducer.ofPairs [([false], [()]), ([true], [(), ()])]
  refine ⟨T₁, T₂, ?_, ?_⟩
  · intro p hp
    rw [FiniteTransducer.relation_ofPairs] at hp ⊢
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    exact Or.inl hp
  · intro heq
    have hmem : ([true], [(), ()]) ∈ T₂.relation := by
      rw [FiniteTransducer.relation_ofPairs]; simp
    rw [← heq, FiniteTransducer.relation_ofPairs] at hmem
    simp at hmem

end Papers.arxiv_2111_15420
