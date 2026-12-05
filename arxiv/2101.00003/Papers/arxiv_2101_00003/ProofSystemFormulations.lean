module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Hermann Haeusler, "Yet another
   argument in favour of NP=CoNP", arXiv:2101.00003, https://arxiv.org/abs/2101.00003. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00003.Defs
public import Papers.arxiv_2101_00003.FiniteInvariance
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Problems.Tautology
import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.ProofSystem.Exhaustive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Order.Lattice.Nat

/-!
# Proof-System Formulations of `NP ≠ coNP` (`For:First` and `For:NPneqCoNP`)

Formalizes the Cook–Reckhow characterization of `NP = coNP` on classical propositional
tautologies (`Cslib.Complexity.TAUTOLOGY`) and formally analyzes **Formulation 1**
(`\label{For:First}`, `Dez14-MainNPcoNP.tex:384-386`) and **Formulation 2**
(`\label{For:NPneqCoNP}`, `Dez14-MainNPcoNP.tex:395-396`) of Edward Hermann Haeusler,
*Yet another argument in favour of NP=CoNP* (`arXiv:2101.00003`).

## Main definitions

* `Papers.«arxiv-2101.00003».qbfDecoder`: total polynomial-time decoder for `encQBF`.
* `Papers.«arxiv-2101.00003».minProofSize`: the paper's minimal proof-size function
  `F_P(n) = min { |π| : |enc (P π)| = n }` (`Dez14-MainNPcoNP.tex:390`).
* `Papers.«arxiv-2101.00003».Formulation1RHS`, `Formulation2RHS_eventually`,
  `Formulation2RHS_notPolyBounded`: the right-hand sides of Formulations 1 and 2.
* `Papers.«arxiv-2101.00003».easyTautProofSystem`, `easyUnsatProofSystem`: explicit sound and
  complete polynomial-time proof systems for `TAUTOLOGY` and `UNSAT` whose easy-tautology
  families hit every sufficiently large encoding length with linear-sized proofs.

## Main results

* `Papers.«arxiv-2101.00003».NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY`: the true
  Cook–Reckhow theorem for `TAUTOLOGY` (Krajíček, Theorem 4.1.2).
* `Papers.«arxiv-2101.00003».NP_neq_coNP_iff_forall_infinite_hard_TAUTOLOGY`: cofinite
  refinement via Fact 1 (`Fact:InvFinito`) showing `NP ≠ coNP` holds iff every proof system for
  `TAUTOLOGY` has infinitely many hard tautologies for every polynomial bound.
* `Papers.«arxiv-2101.00003».not_formulation1_rhs_TAUTOLOGY`: unconditional refutation of the RHS
  of **Formulation 1**.
* `Papers.«arxiv-2101.00003».not_formulation2_rhs_eventually_TAUTOLOGY`,
  `not_formulation2_rhs_notPolyBounded_TAUTOLOGY`,
  `not_formulation2_rhs_notPolyBounded_UNSAT`: unconditional refutations of the RHS of
  **Formulation 2** under both super-polynomiality notions.
* `Papers.«arxiv-2101.00003».formulation1_iff_NP_eq_coNP`,
  `formulation2_iff_NP_eq_coNP`: the literal statements of Formulations 1 and 2 are each
  logically equivalent to `NP = coNP`.
-/

public section

namespace Papers.arxiv_2101_00003

open Cslib.Complexity Cslib.Logic.PL
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Total Decoder for `encQBF` and Cook–Reckhow for `TAUTOLOGY` -/

/-- Total polynomial-time decoder for `encQBF`, built from `Cslib.Complexity.TQBF.decodeQBF`. -/
noncomputable def qbfDecoder : Decoder encQBF where
  decode := TQBF.decodeQBF
  decode_enc := TQBF.decodeQBF_encQBF
  computable := TQBF.decodeQBF_pt.exists_degree

/-- `QBF.top` is a classical tautology. -/
theorem top_mem_TAUTOLOGY : (QBF.top : QBF ℕ) ∈ TAUTOLOGY :=
  mem_TAUTOLOGY.mpr ⟨QBF.quantifierFree_top, fun _ => rfl⟩

/-- Every nonempty `coNP` set with a decodable encoding admits a `ProofSystem`; hence `TAUTOLOGY`
has at least one Cook–Reckhow proof system. -/
theorem exists_proofSystem_TAUTOLOGY : Nonempty (ProofSystem encQBF TAUTOLOGY) :=
  ProofSystem.nonempty_of_mem_coNP qbfDecoder TAUTOLOGY_mem_coNP ⟨.top, top_mem_TAUTOLOGY⟩

/-- **Cook–Reckhow theorem for `TAUTOLOGY`** (Krajíček, Theorem 4.1.2): `NP = coNP` across all
encodings iff some proof system for `TAUTOLOGY` is polynomially bounded. -/
theorem NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY :
    (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∃ P : ProofSystem encQBF TAUTOLOGY, P.PolynomiallyBounded := by
  rw [NP_eq_coNP_iff_coNP_subset_NP]
  exact ProofSystem.coNP_subset_NP_iff_exists_polynomiallyBounded
    TAUTOLOGY_coNPComplete qbfDecoder ⟨.top, top_mem_TAUTOLOGY⟩

/-- Correct negation of Cook–Reckhow: `NP ≠ coNP` iff no proof system for `TAUTOLOGY` is
polynomially bounded. -/
theorem NP_neq_coNP_iff_forall_not_polynomiallyBounded_TAUTOLOGY :
    ¬(∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∀ P : ProofSystem encQBF TAUTOLOGY, ¬P.PolynomiallyBounded := by
  rw [NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY]
  exact not_exists

/-- Cofinite Cook–Reckhow equivalence using **Fact 1** (`Fact:InvFinito`): a proof system for a
decodable nonempty language `L` is polynomially bounded iff for some polynomial `p`, only finitely
many members of `L` lack a proof of length `≤ p(|enc a|)`. -/
theorem exists_polynomiallyBounded_iff_cofinite_short_proofs {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (D : Decoder enc) (hne : L.Nonempty) :
    (∃ P : ProofSystem enc L, P.PolynomiallyBounded) ↔
      ∃ (P : ProofSystem enc L) (p : Polynomial ℕ),
        {a ∈ L | ∀ π, P π = a → p.eval (enc a).length < π.length}.Finite := by
  constructor
  · rintro ⟨P, p, hp⟩
    refine ⟨P, p, ?_⟩
    have hempty : {a ∈ L | ∀ π, P π = a → p.eval (enc a).length < π.length} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
        not_lt]
      intro ha
      obtain ⟨π, h1, h2⟩ := hp a ha
      exact ⟨π, h1, h2⟩
    rw [hempty]
    exact Set.finite_empty
  · rintro ⟨P, p, hfin⟩
    rw [ProofSystem.exists_polynomiallyBounded_iff_mem_NP D hne]
    let L' : Set α := {a | ∃ π : List Bool, P π = a ∧ π.length ≤ p.eval (enc a).length}
    have hL'_NP : L' ∈ NP enc := by
      classical
      have hlenCheck : ComputableInPolyTime
          (fun x : α × List Bool => decide (x.2.length ≤ p.eval (enc x.1).length))
          (encPair enc encBits) encBool :=
        unary_le' (length_bits.comp (snd enc encBits))
          ((unary_eval p).comp ((encoding_length enc).comp (fst enc encBits)))
      have hcheck : ComputableInPolyTime
          (fun x : α × List Bool =>
            decide (x.2.length ≤ p.eval (enc x.1).length) && decide (P x.2 = x.1))
          (encPair enc encBits) encBool :=
        bool_and' hlenCheck (decide_eq' (P.computable.comp (snd enc encBits)) (fst enc encBits))
      refine mem_NP_of_check (p := p) Decoder.bits hcheck ?_ ?_
      · rintro a π h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨π, h.2, h.1⟩
      · rintro a ⟨π, hπ, hlen⟩
        exact ⟨π, by simp [hπ, hlen], hlen⟩
    have hsub : L' ⊆ L := by
      rintro a ⟨π, rfl, _⟩
      exact P.mem π
    have hdiff_eq : (L \ L') ∪ (L' \ L) =
        {a ∈ L | ∀ π, P π = a → p.eval (enc a).length < π.length} := by
      ext a
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, L', not_exists, not_and, not_le]
      constructor
      · rintro (⟨ha, hno⟩ | ⟨ha', ha⟩)
        · exact ⟨ha, hno⟩
        · exact absurd (hsub ha') ha
      · rintro ⟨ha, hno⟩
        exact Or.inl ⟨ha, hno⟩
    rw [← hdiff_eq] at hfin
    exact (fact_invFinito_NP hfin).mpr hL'_NP

/-- **Cofinite Cook–Reckhow for `TAUTOLOGY`**: `NP ≠ coNP` iff in every proof system for
`TAUTOLOGY` and for every polynomial `p`, infinitely many tautologies lack a proof of length
`≤ p(|enc α|)` (contrast with the reversed quantifiers of Formulation 1, `For:First`). -/
theorem NP_neq_coNP_iff_forall_infinite_hard_TAUTOLOGY :
    ¬(∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∀ (P : ProofSystem encQBF TAUTOLOGY) (p : Polynomial ℕ),
        {a ∈ TAUTOLOGY | ∀ π, P π = a → p.eval (encQBF a).length < π.length}.Infinite := by
  rw [NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY,
    exists_polynomiallyBounded_iff_cofinite_short_proofs qbfDecoder ⟨.top, top_mem_TAUTOLOGY⟩]
  simp only [not_exists, Set.Infinite]

/-! ### Minimal Proof-Size Function $F_{\mathcal{P}}$ and Formulations 1 & 2 -/

/-- The paper's minimal proof-size function (`Dez14-MainNPcoNP.tex:390`):
`F_P(n) = min { |π| : |enc (P π)| = n }` (totalized to `0` via `sInf` when no member of `L` has
encoding length `n`). -/
noncomputable def minProofSize {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (P : ProofSystem enc L) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ π : List Bool, (enc (P π)).length = n ∧ π.length = k}

/-- If `π` proves a member of encoding length `n`, then `minProofSize P n ≤ π.length`. -/
theorem minProofSize_le {α : Type} {enc : α ↪ List Bool} {L : Set α} (P : ProofSystem enc L)
    {n : ℕ} {π : List Bool} (h : (enc (P π)).length = n) :
    minProofSize P n ≤ π.length :=
  Nat.sInf_le ⟨π, h, rfl⟩

/-- The right-hand side of **Formulation 1** (`\label{For:First}`, `Dez14-MainNPcoNP.tex:384-386`):
for every proof system `P` for Classical Logic and every polynomial `p`, only finitely many
proofs `π` satisfy `|π| ≤ p(|enc (P π)|)`. -/
def Formulation1RHS : Prop :=
  ∀ (P : ProofSystem encQBF TAUTOLOGY) (p : Polynomial ℕ),
    {π : List Bool | π.length ≤ p.eval (encQBF (P π)).length}.Finite

/-- The right-hand side of **Formulation 2** (`\label{For:NPneqCoNP}`,
`Dez14-MainNPcoNP.tex:395-396`) under eventual super-polynomiality. -/
def Formulation2RHS_eventually : Prop :=
  ∀ P : ProofSystem encQBF TAUTOLOGY, IsEventuallySuperpoly (minProofSize P)

/-- The right-hand side of **Formulation 2** (`\label{For:NPneqCoNP}`,
`Dez14-MainNPcoNP.tex:395-396`) under non-polynomial boundedness. -/
def Formulation2RHS_notPolyBounded : Prop :=
  ∀ P : ProofSystem encQBF TAUTOLOGY, IsNotPolyBounded (minProofSize P)

/-! ### Explicit Linear-Bounded Easy-Tautology Proof Systems -/

/-- Binary encoding of `2 ^ k`: `List.replicate k false ++ [true]`. -/
private theorem encNat_two_pow (k : ℕ) :
    encNat (2 ^ k) = List.replicate k false ++ [true] := by
  rw [encNat_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Nat.bit0_bits _ (by positivity), ih, List.replicate_succ, List.cons_append]

private theorem length_encNat_two_pow (k : ℕ) : (encNat (2 ^ k)).length = k + 1 := by
  rw [encNat_two_pow]
  simp

/-- Computing `2 ^ w.length` in binary (`encNat`) from a bit string `w` (`encBits`) runs in
polynomial time. -/
private theorem computableInPolyTime_two_pow_length :
    ComputableInPolyTime (fun w : List Bool => 2 ^ w.length) encBits encNat := by
  have hrep : ComputableInPolyTime (fun w : List Bool => List.replicate w.length false ++ [true])
      encBits encBits :=
    bitsAppend ((bitsReplicate false).comp length_bits) (const [true])
  exact hrep.of_enc_eq fun w => encNat_two_pow w.length

/-- Odd-length family of trivial classical tautologies: `⊤ ∨ x_{2^j}` has `encQBF` length
`2 * j + 35`, covering every odd integer `≥ 35`. -/
def tautOdd (j : ℕ) : QBF ℕ :=
  .or .top (.var (2 ^ j))

/-- Even-length family of trivial classical tautologies: `(¬⊥) ∨ x_{2^j}` has `encQBF` length
`2 * j + 54`, covering every even integer `≥ 54`. -/
def tautEven (j : ℕ) : QBF ℕ :=
  .or (.not .bot) (.var (2 ^ j))

/-- Every `tautOdd j` is a classical propositional tautology. -/
theorem tautOdd_mem_TAUTOLOGY (j : ℕ) : tautOdd j ∈ TAUTOLOGY := by
  rw [mem_TAUTOLOGY]
  refine ⟨?_, fun σ => by simp [tautOdd, QBF.eval]⟩
  simp [tautOdd, QBF.quantifierFree_or, QBF.quantifierFree_top, QBF.quantifierFree_var]

/-- Every `tautEven j` is a classical propositional tautology. -/
theorem tautEven_mem_TAUTOLOGY (j : ℕ) : tautEven j ∈ TAUTOLOGY := by
  rw [mem_TAUTOLOGY]
  refine ⟨?_, fun σ => by simp [tautEven, QBF.eval]⟩
  simp [tautEven, QBF.quantifierFree_or, QBF.quantifierFree_not, QBF.quantifierFree_bot,
    QBF.quantifierFree_var]

/-- Helper computing the exact length contribution of one `QBF` token. -/
private theorem length_encToken_frame (k : QBF.Kind) (v : ℕ) :
    2 * (TQBF.encToken (k, v)).length + 1 =
      4 * TQBF.kindIndex k + 2 * (encNat v).length + 3 := by
  have hkind : (TQBF.encKind k).length = TQBF.kindIndex k := by
    simp [TQBF.encKind, encUnary_apply]
  simp only [TQBF.encToken, length_encPair, hkind]
  omega

private theorem length_encNat_zero : (encNat 0).length = 0 := rfl

/-- Exact `encQBF` bit length of `tautOdd j`. -/
theorem length_encQBF_tautOdd (j : ℕ) : (encQBF (tautOdd j)).length = 2 * j + 35 := by
  rw [encQBF_apply, length_encList]
  simp only [tautOdd, QBF.tokens, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, length_encToken_frame, TQBF.kindIndex, length_encNat_zero,
    length_encNat_two_pow]
  omega

/-- Exact `encQBF` bit length of `tautEven j`. -/
theorem length_encQBF_tautEven (j : ℕ) : (encQBF (tautEven j)).length = 2 * j + 54 := by
  rw [encQBF_apply, length_encList]
  simp only [tautEven, QBF.tokens, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, length_encToken_frame, TQBF.kindIndex, length_encNat_zero,
    length_encNat_two_pow]
  omega

/-- Auxiliary evaluation of `easyTautFun` as a clean `if`-chain for polynomial-time
certification. -/
private def easyTautFun (P : ProofSystem encQBF TAUTOLOGY) (π : List Bool) : QBF ℕ :=
  if π.isEmpty then .top
  else if !π.headD false then P π.tail
  else if π.tail.isEmpty then .top
  else if !π.tail.headD false then tautOdd π.tail.tail.length
  else tautEven π.tail.tail.length

private theorem computableInPolyTime_easyTautFun (P : ProofSystem encQBF TAUTOLOGY) :
    ComputableInPolyTime (easyTautFun P) encBits encQBF := by
  have hhead : ComputableInPolyTime (fun π : List Bool => π.headD false) encBits encBool :=
    bitsHeadDWithInput .id' (const false)
  have htail : ComputableInPolyTime (fun π : List Bool => π.tail) encBits encBits :=
    bitsTail
  have htail2 : ComputableInPolyTime (fun π : List Bool => π.tail.tail) encBits encBits :=
    bitsTail.comp bitsTail
  have hpow : ComputableInPolyTime (fun π : List Bool => 2 ^ π.tail.tail.length) encBits encNat :=
    computableInPolyTime_two_pow_length.comp htail2
  have hodd : ComputableInPolyTime (fun π : List Bool => tautOdd π.tail.tail.length)
      encBits encQBF := by
    unfold tautOdd
    exact TQBF.computableInPolyTime_or (const QBF.top) (TQBF.computableInPolyTime_var hpow)
  have heven : ComputableInPolyTime (fun π : List Bool => tautEven π.tail.tail.length)
      encBits encQBF := by
    unfold tautEven
    exact TQBF.computableInPolyTime_or (const (QBF.not QBF.bot))
      (TQBF.computableInPolyTime_var hpow)
  unfold easyTautFun
  exact ite' bitsIsEmpty (const QBF.top)
    (ite' (bool_not.comp hhead) (P.computable.comp htail)
      (ite' (bitsIsEmpty.comp htail) (const QBF.top)
        (ite' (bool_not.comp (hhead.comp htail)) hodd heven)))

/-- **Explicit sound and complete proof system for `TAUTOLOGY` with linear-sized proofs at every
length `n ≥ 54`**: augments any proof system `P` with linear-sized proofs of `tautOdd` and
`tautEven`. -/
def easyTautProofSystem (P : ProofSystem encQBF TAUTOLOGY) : ProofSystem encQBF TAUTOLOGY where
  toFun := easyTautFun P
  computable := computableInPolyTime_easyTautFun P
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      unfold easyTautFun
      split_ifs
      · exact top_mem_TAUTOLOGY
      · exact P.mem _
      · exact top_mem_TAUTOLOGY
      · exact tautOdd_mem_TAUTOLOGY _
      · exact tautEven_mem_TAUTOLOGY _
    · obtain ⟨π, rfl⟩ := P.exists_eq ha
      exact ⟨false :: π, by simp [easyTautFun]⟩

/-- For every encoding length `n ≥ 54`, `easyTautProofSystem P` has a proof of a tautology of
encoding length `n` whose proof length is at most `n`. -/
theorem exists_short_proof_easyTautProofSystem (P : ProofSystem encQBF TAUTOLOGY) (n : ℕ)
    (hn : 54 ≤ n) :
    ∃ π : List Bool, (encQBF (easyTautProofSystem P π)).length = n ∧ π.length ≤ n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · let j := k - 27
    refine ⟨true :: true :: List.replicate j false, ?_, ?_⟩
    · change (encQBF (easyTautFun P (true :: true :: List.replicate j false))).length = n
      simp only [easyTautFun, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, Bool.not_true, List.tail_cons, List.length_replicate,
        length_encQBF_tautEven]
      omega
    · simp only [List.length_cons, List.length_replicate]
      omega
  · let j := k - 17
    refine ⟨true :: false :: List.replicate j false, ?_, ?_⟩
    · change (encQBF (easyTautFun P (true :: false :: List.replicate j false))).length = n
      simp only [easyTautFun, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, Bool.not_true, List.tail_cons, Bool.not_false,
        List.length_replicate, length_encQBF_tautOdd]
      omega
    · simp only [List.length_cons, List.length_replicate]
      omega

/-- `minProofSize (easyTautProofSystem P)` is bounded linearly across all `n : ℕ`. -/
theorem minProofSize_easyTautProofSystem_le_linear (P : ProofSystem encQBF TAUTOLOGY) :
    ∃ C : ℕ, ∀ n : ℕ, minProofSize (easyTautProofSystem P) n ≤ n + C := by
  let C : ℕ := (Finset.range 54).sup (minProofSize (easyTautProofSystem P))
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n < 54
  · have hle : minProofSize (easyTautProofSystem P) n ≤ C :=
      Finset.le_sup (f := minProofSize (easyTautProofSystem P)) (Finset.mem_range.mpr hn)
    omega
  · obtain ⟨π, hlen, hπ⟩ := exists_short_proof_easyTautProofSystem P n (by omega)
    exact (minProofSize_le (easyTautProofSystem P) hlen).trans (by omega)

/-! ### Unconditional Refutations of Formulations 1 and 2 (`For:First`, `For:NPneqCoNP`) -/

/-- **Refutation of the RHS of Formulation 1 (`\label{For:First}`,
`Dez14-MainNPcoNP.tex:384-386`)**: it is FALSE that in every proof system for Classical Logic,
all but finitely many proofs are super-polynomial in their conclusion length. -/
theorem not_formulation1_rhs_TAUTOLOGY : ¬Formulation1RHS := by
  intro h
  obtain ⟨P⟩ := exists_proofSystem_TAUTOLOGY
  have hfin := h (easyTautProofSystem P) Polynomial.X
  have hinj :
      Function.Injective (fun n : ℕ => (true :: true :: List.replicate n false : List Bool)) :=
    fun m n hmn => by
      have hlen := congrArg List.length hmn
      simp only [List.length_cons, List.length_replicate] at hlen
      omega
  have hinf :
      (Set.range (fun n : ℕ => (true :: true :: List.replicate n false : List Bool))).Infinite :=
    Set.infinite_range_of_injective hinj
  refine hinf (hfin.subset ?_)
  rintro _ ⟨j, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_X]
  change (true :: true :: List.replicate j false).length ≤
    (encQBF (easyTautFun P (true :: true :: List.replicate j false))).length
  simp only [easyTautFun, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, Bool.not_true, List.tail_cons, List.length_replicate, List.length_cons,
    length_encQBF_tautEven]
  omega

/-- **Refutation of the RHS of Formulation 2 (`\label{For:NPneqCoNP}`,
`Dez14-MainNPcoNP.tex:395-396`) under non-polynomial boundedness**: there exists a sound and
complete polynomial-time proof system for `TAUTOLOGY` whose minimal proof-size function
`minProofSize` is bounded linearly on all of `ℕ`, hence not super-polynomial. -/
theorem not_formulation2_rhs_notPolyBounded_TAUTOLOGY : ¬Formulation2RHS_notPolyBounded := by
  intro h
  obtain ⟨P⟩ := exists_proofSystem_TAUTOLOGY
  obtain ⟨C, hC⟩ := minProofSize_easyTautProofSystem_le_linear P
  exact not_isNotPolyBounded_of_le_linear (a := 1) (b := C)
    (fun n => by simpa only [one_mul] using hC n) (h (easyTautProofSystem P))

/-- **Refutation of the RHS of Formulation 2 (`\label{For:NPneqCoNP}`) under eventual
super-polynomiality**: immediate corollary of `not_formulation2_rhs_notPolyBounded_TAUTOLOGY`. -/
theorem not_formulation2_rhs_eventually_TAUTOLOGY : ¬Formulation2RHS_eventually :=
  fun h => not_formulation2_rhs_notPolyBounded_TAUTOLOGY
    fun P => (h P).isNotPolyBounded

/-- **Logical status of Formulation 1 (`\label{For:First}`)**: because its right-hand side is
unconditionally false, the literal equivalence `NP ≠ coNP ↔ Formulation1RHS` is provably
equivalent to `NP = coNP`. -/
theorem formulation1_iff_NP_eq_coNP :
    ((¬∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔ Formulation1RHS) ↔
      ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC := by
  simp [not_formulation1_rhs_TAUTOLOGY]

/-- **Logical status of Formulation 2 (`\label{For:NPneqCoNP}`)**: because its right-hand side is
unconditionally false under both growth notions, the literal equivalence
`NP ≠ coNP ↔ Formulation2RHS` is provably equivalent to `NP = coNP`. -/
theorem formulation2_iff_NP_eq_coNP :
    ((¬∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔ Formulation2RHS_eventually) ↔
      ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC := by
  simp [not_formulation2_rhs_eventually_TAUTOLOGY]

/-- Parallel `UNSAT` refutation: `List.replicate n []` has exact `encCNF` length `n` for every
`n ≥ 1`, giving an explicit `ProofSystem encCNF UNSAT` with `minProofSize P₁ n ≤ n + 1` for every
`n : ℕ`. -/
private def easyUnsatFun (P : ProofSystem encCNF UNSAT) (π : List Bool) : CNF ℕ :=
  if π.isEmpty then [[]]
  else if !π.headD false then P π.tail
  else if π.tail.isEmpty then [[]]
  else List.replicate π.tail.length []

private theorem encCNF_replicate_empty (k : ℕ) :
    encCNF (List.replicate k ([] : Clause ℕ)) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change frame (encList (encPair encNat encBool) []) ++
      encCNF (List.replicate k ([] : Clause ℕ)) = List.replicate (k + 1) false
    rw [ih]
    rfl

private theorem computableInPolyTime_easyUnsatFun (P : ProofSystem encCNF UNSAT) :
    ComputableInPolyTime (easyUnsatFun P) encBits encCNF := by
  have hhead : ComputableInPolyTime (fun π : List Bool => π.headD false) encBits encBool :=
    bitsHeadDWithInput .id' (const false)
  have htail : ComputableInPolyTime (fun π : List Bool => π.tail) encBits encBits :=
    bitsTail
  have hrep :
      ComputableInPolyTime (fun π : List Bool => List.replicate π.tail.length ([] : Clause ℕ))
        encBits encCNF :=
    ((bitsReplicate false).comp (length_bits.comp htail)).of_enc_eq fun π =>
      encCNF_replicate_empty π.tail.length
  unfold easyUnsatFun
  exact ite' bitsIsEmpty (const [[]])
    (ite' (bool_not.comp hhead) (P.computable.comp htail)
      (ite' (bitsIsEmpty.comp htail) (const [[]]) hrep))

/-- Explicit `ProofSystem encCNF UNSAT` with `minProofSize P n ≤ n + 1` for all `n : ℕ`. -/
def easyUnsatProofSystem (P : ProofSystem encCNF UNSAT) : ProofSystem encCNF UNSAT where
  toFun := easyUnsatFun P
  computable := computableInPolyTime_easyUnsatFun P
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨π, rfl⟩
      unfold easyUnsatFun
      split_ifs with h1 _ h3
      · exact fun ⟨_, h⟩ => by simp at h
      · exact P.mem _
      · exact fun ⟨_, h⟩ => by simp at h
      · rintro ⟨σ, hσ⟩
        have hlen_ne : π.tail.length ≠ 0 := by
          intro h0
          exact h3 (by simp [List.length_eq_zero_iff.mp h0])
        have hnil : ([] : Clause ℕ) ∈ List.replicate π.tail.length ([] : Clause ℕ) :=
          List.mem_replicate.mpr ⟨hlen_ne, rfl⟩
        have := (CNF.eval_eq_true_iff σ _).mp hσ [] hnil
        simp at this
    · obtain ⟨π, rfl⟩ := P.exists_eq ha
      exact ⟨false :: π, by simp [easyUnsatFun]⟩

/-- **Non-vacuity of the proof-system setting**: `TAUTOLOGY` is infinite, non-universal
(`QBF.bot ∉ TAUTOLOGY`), and admits a concrete proof system whose easy-tautology proofs cover
every encoding length `n ≥ 54`. -/
theorem proofSystem_TAUTOLOGY_nonvacuous :
    TAUTOLOGY.Infinite ∧ QBF.bot ∉ TAUTOLOGY ∧
      ∃ P : ProofSystem encQBF TAUTOLOGY,
        ∀ n ≥ 54, ∃ π : List Bool, (encQBF (P π)).length = n ∧ π.length ≤ n := by
  obtain ⟨P⟩ := exists_proofSystem_TAUTOLOGY
  have hinj : Function.Injective tautEven := fun i j hij => by
    have hlen := congrArg (fun φ => (encQBF φ).length) hij
    simp only [length_encQBF_tautEven] at hlen
    omega
  refine ⟨(Set.infinite_range_of_injective hinj).mono ?_, ?_,
    easyTautProofSystem P, exists_short_proof_easyTautProofSystem P⟩
  · rintro _ ⟨j, rfl⟩
    exact tautEven_mem_TAUTOLOGY j
  · intro hbot
    have := (mem_TAUTOLOGY.mp hbot).2 (fun _ => false)
    simp [QBF.eval] at this

/-- Unconditional `UNSAT` refutation of the RHS of Formulation 1 (`\label{For:First}`). -/
theorem not_formulation1_rhs_UNSAT :
    ¬(∀ (P : ProofSystem encCNF UNSAT) (p : Polynomial ℕ),
        {π : List Bool | π.length ≤ p.eval (encCNF (P π)).length}.Finite) := by
  intro h
  obtain ⟨P⟩ := ProofSystem.nonempty_of_mem_coNP cnfDecoder CookLevin.UNSAT_coNPComplete.1
    ⟨[[]], fun ⟨_, h⟩ => by simp at h⟩
  have hfin := h (easyUnsatProofSystem P) (Polynomial.X + 1)
  have hinj :
      Function.Injective (fun n : ℕ => (true :: List.replicate (n + 1) false : List Bool)) :=
    fun m n hmn => by
      have hlen := congrArg List.length hmn
      simp only [List.length_cons, List.length_replicate] at hlen
      omega
  have hinf :
      (Set.range (fun n : ℕ => (true :: List.replicate (n + 1) false : List Bool))).Infinite :=
    Set.infinite_range_of_injective hinj
  refine hinf (hfin.subset ?_)
  rintro _ ⟨j, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  change (true :: List.replicate (j + 1) false).length ≤
    (encCNF (easyUnsatFun P (true :: List.replicate (j + 1) false))).length + 1
  simp [easyUnsatFun, encCNF_replicate_empty]

/-- Unconditional `UNSAT` refutation of the RHS of Formulation 2: `easyUnsatProofSystem P`
satisfies `minProofSize ≤ n + 1` for all `n : ℕ`, refuting `IsNotPolyBounded`. -/
theorem not_formulation2_rhs_notPolyBounded_UNSAT :
    ¬(∀ P : ProofSystem encCNF UNSAT, IsNotPolyBounded (minProofSize P)) := by
  intro h
  obtain ⟨P⟩ := ProofSystem.nonempty_of_mem_coNP cnfDecoder CookLevin.UNSAT_coNPComplete.1
    ⟨[[]], fun ⟨_, h⟩ => by simp at h⟩
  have hle : ∀ n : ℕ, minProofSize (easyUnsatProofSystem P) n ≤ n + 1 := by
    intro n
    cases n with
    | zero =>
      have hempty : {k : ℕ | ∃ π : List Bool,
          (encCNF (easyUnsatProofSystem P π)).length = 0 ∧ π.length = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro π hlen
        have hmem := (easyUnsatProofSystem P).mem π
        have hnil : easyUnsatProofSystem P π = [] := by
          apply encCNF.injective
          exact List.eq_nil_of_length_eq_zero hlen
        rw [hnil] at hmem
        exact absurd ⟨fun _ => false, by simp⟩ hmem
      unfold minProofSize
      rw [hempty]
      simp
    | succ m =>
      refine (minProofSize_le (easyUnsatProofSystem P)
        (π := true :: List.replicate (m + 1) false) ?_).trans (by simp)
      change (encCNF (easyUnsatFun P (true :: List.replicate (m + 1) false))).length = m + 1
      simp [easyUnsatFun, encCNF_replicate_empty]
  exact not_isNotPolyBounded_of_le_linear (a := 1) (b := 1)
    (fun n => by simpa only [one_mul] using hle n) (h (easyUnsatProofSystem P))

end Papers.arxiv_2101_00003
