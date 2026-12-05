module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.Interpretations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import TauCeti.NumberTheory.PrimeCounting

/-!
# Standard Minimal Natural Recursive Prime Factorizations

Formalization of Sections 2.3–2.5 from Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`).

## Main declarations

* `rpfNatSpellWord`, `rpfNatTranscribe`, `rpfNatSpell`, `stdMinNatRPFLang`, `dyckNaturals`,
  `stdMinimalNatInterp`: standard natural RPF transcription/spelling, minimal language
  `𝒟_{r_min}`, and minimal interpretation `RPF_{ℕ_{r_min}}`.
* `dyckChunks`, `dyckDim`, `IsChunk`, `chunkContent`: decomposition of Dyck words into chunks,
  dimensionality, and chunk content with `|d| = |w| - 2`.
* `rpfNatEval`, `NatEvalRel`, `domain_natEvalRel_eq_dyckLanguage`,
  `rpfNatEval_recursionChain_finite`: standard RPF natural evaluation `α_{ℕ_r}` on `𝒟` and
  its recursion tree domain theorem.
* `rpfNatEvalMin`, `rpfNatEquiv`, `rpfNatSpell_bijective`, `rpfNatEvalMin_bijective`:
  mutual inverse theorem between `α_{ℕ_{r_min}}` and `γ_{ℕ_r}`.

## Source correspondence

* `RPFs.tex` Section 2.3 (`def:NonsurjectiveTranscriptionFunction`–
  `def:StdMinimalRPFNaturalInterpretation`, `def:SpellFn_no_parens`, `eqn:Spell2646`,
  `tbl:SpellingsOfNaturals`), Section 2.4 (`def:DyckNaturals`), and Section 2.5
  (`def:DimensionalityOfADyckWord`–`thm:StdNatEvalAndSpellingAreInverses`).

## Source notes

None for these sections.
-/

public section

namespace Papers.arxiv_2102_02777

/-! ### Helper lemmas on DyckWord sums and lists -/

private lemma dyckWord_toList_zero : ((0 : DyckWord) : List DyckStep) = [] := rfl

private lemma dyckWord_toList_add (p q : DyckWord) :
    ((p + q : DyckWord) : List DyckStep) = (p : List DyckStep) ++ (q : List DyckStep) := rfl

private lemma dyckWord_toList_nest (p : DyckWord) :
    (p.nest : List DyckStep) = [DyckStep.U] ++ (p : List DyckStep) ++ [DyckStep.D] := rfl

private lemma prod_fin_eq_len_eq_helper {n m : ℕ} (h : n = m) (f : Fin n → ℕ) (g : Fin m → ℕ)
    (hf : ∀ i (hi : i < n), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    (∏ i : Fin n, f i) = ∏ i : Fin m, g i := by
  subst h
  congr 1
  funext i
  exact hf i.1 i.2

private lemma prod_fin_eq_prod_range (n : ℕ) (f : ℕ → ℕ) :
    (∏ i : Fin n, f i.1) = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.prod_univ_castSucc, Finset.prod_range_succ, ih]

private lemma prime_dvd_fin_prod {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (f : ι → ℕ) (hdvd : p ∣ ∏ i, f i) : ∃ i, p ∣ f i := by
  classical
  have h : ∀ s : Finset ι, p ∣ ∏ i ∈ s, f i → ∃ i ∈ s, p ∣ f i := by
    intro s hs
    induction s using Finset.induction with
    | empty => rw [Finset.prod_empty] at hs; exact absurd hs hp.not_dvd_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hs
      rcases hp.dvd_mul.mp hs with ha' | hs'
      · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
      · obtain ⟨i, hi, hpi⟩ := ih hs'
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
  obtain ⟨i, _, hi⟩ := h Finset.univ hdvd
  exact ⟨i, hi⟩

private lemma nth_prime_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

/-- The underlying list of a sum of `DyckWord`s is the flattened list of their underlying lists. -/
theorem dyckWord_toList_sum (cs : List DyckWord) :
    cs.sum.toList = (cs.map DyckWord.toList).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c + cs.sum).toList = c.toList ++ (cs.map DyckWord.toList).flatten
    change c.toList ++ cs.sum.toList = _
    rw [ih]

/-- For every `n > 1` and `p : ℕ`, `n.factorization p` is strictly less than `n`. -/
theorem factorization_lt_self {n p : ℕ} (hn : 1 < n) : n.factorization p < n := by
  by_cases hp : p.Prime
  · have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) hdvd
    have h2pow : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    exact lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2)) (le_trans h2pow hle)
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    omega

/-! ### Natural spelling function and minimal natural RPF language -/

/-- The standard RPF natural spelling of `n : ℕ` as a `DyckWord`. -/
noncomputable def rpfNatSpellWord (n : ℕ) : DyckWord :=
  if _ : n = 0 then 0
  else if _ : n = 1 then (0 : DyckWord).nest
  else
    ((List.range (maxPrimeCount n)).map fun i ↦
      (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest).sum
termination_by n
decreasing_by
  exact factorization_lt_self (by omega)

@[simp]
theorem rpfNatSpellWord_zero : rpfNatSpellWord 0 = 0 := by
  rw [rpfNatSpellWord]; simp

@[simp]
theorem rpfNatSpellWord_one : rpfNatSpellWord 1 = (0 : DyckWord).nest := by
  rw [rpfNatSpellWord]; simp

/-- Recursive unfolding of `rpfNatSpellWord n` for `n > 1`. -/
theorem rpfNatSpellWord_of_one_lt {n : ℕ} (hn : 1 < n) :
    rpfNatSpellWord n =
      ((List.range (maxPrimeCount n)).map fun i ↦
        (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest).sum := by
  conv_lhs => rw [rpfNatSpellWord]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

/-- Indexed `bigOPlus` concatenation formula for `(rpfNatSpellWord n).toList` when `n > 1`. -/
theorem rpfNatSpellWord_toList_of_one_lt {n : ℕ} (hn : 1 < n) :
    (rpfNatSpellWord n).toList =
      bigOPlus 1 (maxPrimeCount n) fun k ↦
        [DyckStep.U] ++ (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime (k - 1)))).toList ++
          [DyckStep.D] := by
  rw [rpfNatSpellWord_of_one_lt hn, dyckWord_toList_sum, List.map_map, bigOPlus_def]
  have hm : 1 ≤ maxPrimeCount n := maxPrimeCount_pos_of_one_lt hn
  simp only [hm, ↓reduceIte, Nat.add_sub_cancel_left]
  rfl

@[simp]
theorem rpfNatSpellWord_eq_zero_iff (n : ℕ) : rpfNatSpellWord n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rpfNatSpellWord_zero⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · omega
  · simp at h
  · rw [rpfNatSpellWord_of_one_lt hn1] at h
    have hm : 0 < maxPrimeCount n := maxPrimeCount_pos_of_one_lt hn1
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have h0 : (List.range (maxPrimeCount n)).map (fun i ↦
        (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest) ≠ [] := by
      simp [hm']
    rw [hm', List.range_succ_eq_map, List.map_cons, List.sum_cons, add_eq_zero] at h
    exact absurd h.1 DyckWord.nest_ne_zero

/-- The standard nonsurjective RPF natural transcription function `γ'_{ℕ_r} : ℕ → List DyckStep`. -/
noncomputable def rpfNatTranscribe (n : ℕ) : List DyckStep :=
  (rpfNatSpellWord n).toList

theorem rpfNatTranscribe_def (n : ℕ) : rpfNatTranscribe n = (rpfNatSpellWord n).toList := by rfl

@[simp] theorem rpfNatTranscribe_zero : rpfNatTranscribe 0 = [] := by
  simp [rpfNatTranscribe_def, dyckWord_toList_zero]

@[simp] theorem rpfNatTranscribe_one : rpfNatTranscribe 1 = [DyckStep.U, DyckStep.D] := by
  simp [rpfNatTranscribe_def, dyckWord_toList_nest, dyckWord_toList_zero]

/-- `rpfNatTranscribe` is not surjective onto `List DyckStep` (for instance `[D]` is unbalanced). -/
theorem rpfNatTranscribe_not_surjective : ¬ Function.Surjective rpfNatTranscribe := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj [DyckStep.D]
  have hmem : [DyckStep.D] ∈ dyckLanguage := hn ▸ toList_mem_dyckLanguage (rpfNatSpellWord n)
  have htot := ((mem_dyckLanguage_iff [DyckStep.D]).mp hmem).2
  simp at htot

/-- The standard minimal RPF language `𝒟_{r_min}`, defined as the image of `rpfNatTranscribe`. -/
def stdMinNatRPFLang : Language DyckStep :=
  { w : List DyckStep | ∃ n : ℕ, (rpfNatSpellWord n).toList = w }

theorem stdMinNatRPFLang_def :
    stdMinNatRPFLang = { w : List DyckStep | ∃ n : ℕ, (rpfNatSpellWord n).toList = w } := by
  rfl

@[simp]
theorem mem_stdMinNatRPFLang_iff (w : List DyckStep) :
    w ∈ stdMinNatRPFLang ↔ ∃ n : ℕ, (rpfNatSpellWord n).toList = w := by
  rfl

/-- Every word `rpfNatSpellWord n` belongs to `stdMinNatRPFLang`. -/
theorem rpfNatSpellWord_mem_stdMinNatRPFLang (n : ℕ) :
    (rpfNatSpellWord n).toList ∈ stdMinNatRPFLang :=
  ⟨n, rfl⟩

/-- The set of Dyck natural numbers, equal to `stdMinNatRPFLang`. -/
def dyckNaturals : Language DyckStep := stdMinNatRPFLang

theorem dyckNaturals_def : dyckNaturals = stdMinNatRPFLang := by rfl

@[simp]
theorem mem_dyckNaturals_iff (w : List DyckStep) :
    w ∈ dyckNaturals ↔ w ∈ stdMinNatRPFLang := by
  rfl

/-- The standard RPF natural spelling function `γ_{ℕ_r} : ℕ → 𝒟_{r_min}`. -/
noncomputable def rpfNatSpell (n : ℕ) : { w : List DyckStep // w ∈ stdMinNatRPFLang } :=
  ⟨(rpfNatSpellWord n).toList, rpfNatSpellWord_mem_stdMinNatRPFLang n⟩

theorem rpfNatSpell_def (n : ℕ) :
    rpfNatSpell n = ⟨(rpfNatSpellWord n).toList, rpfNatSpellWord_mem_stdMinNatRPFLang n⟩ := by
  rfl

@[simp]
theorem rpfNatSpell_coe (n : ℕ) : (rpfNatSpell n : List DyckStep) = (rpfNatSpellWord n).toList := by
  rfl

/-- `rpfNatSpell` is surjective onto `stdMinNatRPFLang` by construction. -/
theorem rpfNatSpell_surjective : Function.Surjective rpfNatSpell := by
  rintro ⟨w, ⟨n, rfl⟩⟩
  exact ⟨n, rfl⟩

/-- Children invoked during recursive computation of `rpfNatSpellWord n`. -/
noncomputable def rpfNatSpellChildren (n : ℕ) : List ℕ :=
  if n ≤ 1 then []
  else (List.range (maxPrimeCount n)).map fun i ↦ n.factorization (Nat.nth Nat.Prime i)

theorem rpfNatSpellChildren_def (n : ℕ) :
    rpfNatSpellChildren n =
      if n ≤ 1 then []
      else (List.range (maxPrimeCount n)).map fun i ↦ n.factorization (Nat.nth Nat.Prime i) := by
  rfl

/-- Well-foundedness of the child invocation relation for `rpfNatSpellWord`. -/
theorem rpfNatSpellChildren_wf : WellFounded (fun y x ↦ y ∈ rpfNatSpellChildren x) := by
  refine Subrelation.wf (r := (· < ·)) ?_ Nat.lt_wfRel.wf
  intro y x hy
  rw [rpfNatSpellChildren_def] at hy
  split_ifs at hy with hx
  · simp at hy
  · simp only [List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact factorization_lt_self (by omega)

/-- The ordered recursion tree for `rpfNatSpellWord` rooted at `n`. -/
noncomputable def rpfNatSpellTree (n : ℕ) : OrderedTree ℕ :=
  buildRecursionTree rpfNatSpellChildren rpfNatSpellChildren_wf n

theorem rpfNatSpellTree_def (n : ℕ) :
    rpfNatSpellTree n = buildRecursionTree rpfNatSpellChildren rpfNatSpellChildren_wf n := by
  rfl

/-! ### Chunks, dimensionality, and content of Dyck words -/

/-- Decomposition of a Dyck word into its left-to-right list of outermost matched chunks. -/
def dyckChunks (w : DyckWord) : List DyckWord :=
  if _ : w = 0 then []
  else w.insidePart.nest :: dyckChunks w.outsidePart
termination_by w.semilength
decreasing_by
  exact DyckWord.semilength_outsidePart_lt ‹_›

@[simp]
theorem dyckChunks_zero : dyckChunks 0 = [] := by
  rw [dyckChunks]; simp

/-- Recursive decomposition of `dyckChunks w` for nonzero `w`. -/
theorem dyckChunks_of_ne_zero {w : DyckWord} (hw : w ≠ 0) :
    dyckChunks w = w.insidePart.nest :: dyckChunks w.outsidePart := by
  conv_lhs => rw [dyckChunks]
  simp [hw]

@[simp]
theorem dyckChunks_nest (d : DyckWord) : dyckChunks d.nest = [d.nest] := by
  rw [dyckChunks_of_ne_zero DyckWord.nest_ne_zero, DyckWord.insidePart_nest,
    DyckWord.outsidePart_nest, dyckChunks_zero]

@[simp]
theorem dyckChunks_add (p q : DyckWord) : dyckChunks (p + q) = dyckChunks p ++ dyckChunks q := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpq : p + q ≠ 0 := by simp [hp]
    rw [dyckChunks_of_ne_zero hpq, DyckWord.insidePart_add hp, DyckWord.outsidePart_add hp,
      dyckChunks_of_ne_zero hp, dyckChunks_add p.outsidePart q, List.cons_append]
termination_by p.semilength
decreasing_by
  exact DyckWord.semilength_outsidePart_lt hp

@[simp]
theorem dyckChunks_sum (w : DyckWord) : (dyckChunks w).sum = w := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [dyckChunks_of_ne_zero hw, List.sum_cons, dyckChunks_sum w.outsidePart,
      DyckWord.nest_insidePart_add_outsidePart hw]
termination_by w.semilength
decreasing_by
  exact DyckWord.semilength_outsidePart_lt hw

/-- Every element of `dyckChunks w` is a nested `DyckWord`. -/
theorem mem_dyckChunks_isNested {w c : DyckWord} (hc : c ∈ dyckChunks w) : c.IsNested := by
  by_cases hw : w = 0
  · subst hw; simp at hc
  · rw [dyckChunks_of_ne_zero hw, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · exact DyckWord.IsNested.nest
    · exact mem_dyckChunks_isNested hrest
termination_by w.semilength
decreasing_by
  exact DyckWord.semilength_outsidePart_lt hw

/-- Every element of `dyckChunks w` is nonzero. -/
theorem mem_dyckChunks_ne_zero {w c : DyckWord} (hc : c ∈ dyckChunks w) : c ≠ 0 :=
  (mem_dyckChunks_isNested hc).1

@[simp]
theorem dyckChunks_eq_nil_iff {w : DyckWord} : dyckChunks w = [] ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dyckChunks_zero⟩
  have hs := dyckChunks_sum w
  rw [h, List.sum_nil] at hs
  exact hs.symm

/-- Uniqueness of chunk decomposition: if all `c ∈ cs` are nested, `dyckChunks cs.sum = cs`. -/
theorem dyckChunks_sum_of_forall_isNested :
    ∀ {cs : List DyckWord}, (∀ c ∈ cs, c.IsNested) → dyckChunks cs.sum = cs
  | [], _ => by simp
  | c :: cs, h => by
    have hc : c.IsNested := h c List.mem_cons_self
    have hcs : ∀ d ∈ cs, d.IsNested := fun d hd ↦ h d (List.mem_cons_of_mem c hd)
    have hc_chunks : dyckChunks c = [c] := by
      rw [← DyckWord.nest_denest c hc, dyckChunks_nest, DyckWord.nest_denest c hc]
    rw [List.sum_cons, dyckChunks_add, hc_chunks, dyckChunks_sum_of_forall_isNested hcs]
    rfl

@[simp]
theorem dyckChunks_sum_nest {α : Type*} (xs : List α) (f : α → DyckWord) :
    dyckChunks (xs.map fun a ↦ (f a).nest).sum = xs.map fun a ↦ (f a).nest :=
  dyckChunks_sum_of_forall_isNested fun c hc ↦ by
    simp only [List.mem_map] at hc
    rcases hc with ⟨a, _, rfl⟩
    exact DyckWord.IsNested.nest

/-- The dimensionality `dim(w)` of a Dyck word, i.e., its number of outermost chunks. -/
def dyckDim (w : DyckWord) : ℕ := (dyckChunks w).length

theorem dyckDim_def (w : DyckWord) : dyckDim w = (dyckChunks w).length := by rfl

@[simp] theorem dyckDim_zero : dyckDim 0 = 0 := by simp [dyckDim_def]
@[simp] theorem dyckDim_nest (d : DyckWord) : dyckDim d.nest = 1 := by simp [dyckDim_def]
@[simp] theorem dyckDim_add (p q : DyckWord) : dyckDim (p + q) = dyckDim p + dyckDim q := by
  simp [dyckDim_def]

@[simp]
theorem dyckDim_eq_zero_iff (w : DyckWord) : dyckDim w = 0 ↔ w = 0 := by
  rw [dyckDim_def, List.length_eq_zero_iff, dyckChunks_eq_nil_iff]

/-- A Dyck word `w` is a chunk when its dimensionality equals `1`. -/
def IsChunk (w : DyckWord) : Prop := dyckDim w = 1

theorem isChunk_def (w : DyckWord) : IsChunk w = (dyckDim w = 1) := by rfl

@[simp]
theorem isChunk_iff (w : DyckWord) : IsChunk w ↔ dyckDim w = 1 := by rfl

/-- A `DyckWord` is a chunk iff it is nested. -/
theorem isChunk_iff_isNested (w : DyckWord) : IsChunk w ↔ w.IsNested := by
  rw [isChunk_iff, dyckDim_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hne : w ≠ 0 := by
      intro h0
      subst h0
      simp at h
    rw [dyckChunks_of_ne_zero hne, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff,
      dyckChunks_eq_nil_iff] at h
    have hw : w = w.insidePart.nest := by
      simpa [h] using (DyckWord.nest_insidePart_add_outsidePart hne).symm
    rw [hw]
    exact DyckWord.IsNested.nest
  · rw [← DyckWord.nest_denest w h, dyckChunks_nest, List.length_singleton]

/-- Every chunk `w` has the form `d.nest` (`[U] ++ d ++ [D]`) with `|d| = |w| - 2`. -/
theorem chunk_eq_nest_content {w : DyckWord} (hw : IsChunk w) :
    ∃ d : DyckWord, w = d.nest ∧ d.toList.length = w.toList.length - 2 := by
  have hnest := (isChunk_iff_isNested w).mp hw
  refine ⟨w.denest hnest, (DyckWord.nest_denest w hnest).symm, ?_⟩
  have hlen : w.toList.length = (w.denest hnest).toList.length + 2 := by
    conv_lhs => rw [← DyckWord.nest_denest w hnest]
    simp [DyckWord.nest]
  omega

/-- The content of a chunk `w` (equal to `w.insidePart`; returns `0` for `()`). -/
def chunkContent (w : DyckWord) : DyckWord := w.insidePart

theorem chunkContent_def (w : DyckWord) : chunkContent w = w.insidePart := by rfl

@[simp]
theorem chunkContent_nest (d : DyckWord) : chunkContent d.nest = d :=
  DyckWord.insidePart_nest

/-- The content of an empty pair `()` is the empty `DyckWord` `0`. -/
theorem chunkContent_emptyPair : chunkContent (0 : DyckWord).nest = 0 :=
  DyckWord.insidePart_nest

/-- For every chunk `w`, the length of `chunkContent w` equals `w.length - 2`. -/
theorem chunkContent_length_eq {w : DyckWord} (hw : IsChunk w) :
    (chunkContent w).toList.length = w.toList.length - 2 := by
  obtain ⟨d, rfl, hlen⟩ := chunk_eq_nest_content hw
  simpa [chunkContent_nest] using hlen

/-! ### Standard natural RPF evaluation and domain theorem -/

private lemma semilength_mem_sum_le :
    ∀ {cs : List DyckWord} {c : DyckWord}, c ∈ cs → c.semilength ≤ cs.sum.semilength
  | [], _, hc => by simp at hc
  | a :: as, c, hc => by
    rw [List.sum_cons, DyckWord.semilength_add]
    rcases List.mem_cons.mp hc with rfl | has
    · exact Nat.le_add_right _ _
    · exact le_trans (semilength_mem_sum_le has) (Nat.le_add_left _ _)

private lemma semilength_mem_dyckChunks_le (w c : DyckWord) (hc : c ∈ dyckChunks w) :
    c.semilength ≤ w.semilength := by
  simpa [dyckChunks_sum w] using semilength_mem_sum_le hc

/-- The standard RPF natural evaluation function `α_{ℕ_r} : DyckWord → ℕ`. -/
noncomputable def rpfNatEval (w : DyckWord) : ℕ :=
  if _ : w = 0 then 0
  else ∏ i : Fin (dyckChunks w).length,
    (Nat.nth Nat.Prime i.1) ^ rpfNatEval ((dyckChunks w)[i].insidePart)
termination_by w.semilength
decreasing_by
  have hmem : (dyckChunks w)[i] ∈ dyckChunks w := List.getElem_mem _
  have hne : (dyckChunks w)[i] ≠ 0 := mem_dyckChunks_ne_zero hmem
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt hne)
    (semilength_mem_dyckChunks_le w _ hmem)

@[simp]
theorem rpfNatEval_zero : rpfNatEval 0 = 0 := by
  rw [rpfNatEval]; simp

/-- Recursive product formula for `rpfNatEval w` on nonzero `DyckWord`s. -/
theorem rpfNatEval_of_ne_zero {w : DyckWord} (hw : w ≠ 0) :
    rpfNatEval w = ∏ i : Fin (dyckChunks w).length,
      (Nat.nth Nat.Prime i.1) ^ rpfNatEval ((dyckChunks w)[i].insidePart) := by
  conv_lhs => rw [rpfNatEval]
  simp [hw]

@[simp]
theorem rpfNatEval_nest (d : DyckWord) : rpfNatEval d.nest = 2 ^ rpfNatEval d := by
  rw [rpfNatEval_of_ne_zero DyckWord.nest_ne_zero]
  have hlen : (dyckChunks d.nest).length = 1 := by simp
  have h := prod_fin_eq_len_eq_helper hlen
    (fun i ↦ (Nat.nth Nat.Prime i.1) ^ rpfNatEval ((dyckChunks d.nest)[i].insidePart))
    (fun _ : Fin 1 ↦ 2 ^ rpfNatEval d)
    fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0
      simp [Nat.nth_prime_zero_eq_two]
  rw [h, Fin.prod_univ_one]

/-- An empty pair `()` evaluates to `1` under `rpfNatEval`. -/
theorem rpfNatEval_emptyPair : rpfNatEval (0 : DyckWord).nest = 1 := by
  simp

/-- Evaluation of a nonempty sum of nested chunks `(f a).nest` as an indexed prime-power product. -/
theorem rpfNatEval_sum_nest {α : Type*} (xs : List α) (f : α → DyckWord) (hne : xs ≠ []) :
    rpfNatEval (xs.map fun a ↦ (f a).nest).sum =
      ∏ i : Fin xs.length, (Nat.nth Nat.Prime i.1) ^ rpfNatEval (f xs[i]) := by
  have hsum_ne : (xs.map fun a ↦ (f a).nest).sum ≠ 0 := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a as =>
      rw [List.map_cons, List.sum_cons]
      simp [DyckWord.nest_ne_zero]
  rw [rpfNatEval_of_ne_zero hsum_ne]
  have hchunks : dyckChunks (xs.map fun a ↦ (f a).nest).sum = xs.map fun a ↦ (f a).nest :=
    dyckChunks_sum_nest xs f
  refine prod_fin_eq_len_eq_helper (by simp [hchunks]) _ _ fun i hi ↦ ?_
  congr 2
  simp [hchunks]

/-- Appending a trailing empty pair `()` to a nonzero `DyckWord` leaves `rpfNatEval` unchanged. -/
theorem rpfNatEval_append_emptyPair {w : DyckWord} (hw : w ≠ 0) :
    rpfNatEval (w + (0 : DyckWord).nest) = rpfNatEval w := by
  have hsum_ne : w + (0 : DyckWord).nest ≠ 0 := by simp [DyckWord.nest_ne_zero]
  rw [rpfNatEval_of_ne_zero hsum_ne, rpfNatEval_of_ne_zero hw]
  have hc : dyckChunks (w + (0 : DyckWord).nest) = dyckChunks w ++ [(0 : DyckWord).nest] := by
    rw [dyckChunks_add, dyckChunks_nest]
  have hlen : (dyckChunks (w + (0 : DyckWord).nest)).length = (dyckChunks w).length + 1 := by
    simp [hc]
  have hprod :
      (∏ i : Fin (dyckChunks (w + (0 : DyckWord).nest)).length,
        (Nat.nth Nat.Prime i.1) ^ rpfNatEval (dyckChunks (w + (0 : DyckWord).nest))[i].insidePart) =
      ∏ i : Fin ((dyckChunks w).length + 1),
        if hi : i.1 < (dyckChunks w).length then
          (Nat.nth Nat.Prime i.1) ^ rpfNatEval (dyckChunks w)[i.1].insidePart
        else 1 := by
    refine prod_fin_eq_len_eq_helper hlen _ _ fun i hi ↦ ?_
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hi)) with hlt | heq
    · simp only [hlt, ↓reduceDIte]
      congr 3
      change (dyckChunks (w + (0 : DyckWord).nest))[i]'hi = (dyckChunks w)[i]
      simp [hc, List.getElem_append_left hlt]
    · have hnot : ¬ i < (dyckChunks w).length := by omega
      simp only [hnot, ↓reduceDIte]
      have hget : (dyckChunks (w + (0 : DyckWord).nest))[(⟨i, hi⟩ : Fin _)] =
          (0 : DyckWord).nest := by
        change (dyckChunks (w + (0 : DyckWord).nest))[i]'hi = (0 : DyckWord).nest
        simp [hc, heq]
      rw [hget, DyckWord.insidePart_nest, rpfNatEval_zero, pow_zero]
  rw [hprod, Fin.prod_univ_castSucc]
  simp

/-- Every nonzero `DyckWord` evaluates to a strictly positive natural number under `rpfNatEval`. -/
theorem rpfNatEval_pos {w : DyckWord} (hw : w ≠ 0) : 0 < rpfNatEval w := by
  rw [rpfNatEval_of_ne_zero hw]
  exact Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i.1).pos _

/-- If `w ≠ 0` and its last chunk is not `()`, then `1 < rpfNatEval w`. -/
theorem rpfNatEval_one_lt_of_last_ne {w : DyckWord} (hw : w ≠ 0)
    (hlast : (dyckChunks w).getLast (by simpa using hw) ≠ (0 : DyckWord).nest) :
    1 < rpfNatEval w := by
  set cs := dyckChunks w
  have hcs_ne : cs ≠ [] := by simpa [cs] using hw
  have hpos := rpfNatEval_pos hw
  have hlast_ne : (cs.getLast hcs_ne).insidePart ≠ 0 := by
    intro h0
    have hmem : cs.getLast hcs_ne ∈ cs := List.getLast_mem hcs_ne
    have hnest : (cs.getLast hcs_ne).IsNested := mem_dyckChunks_isNested hmem
    have hcons : cs.getLast hcs_ne = (cs.getLast hcs_ne).insidePart.nest := by
      have h1 := DyckWord.nest_insidePart_add_outsidePart hnest.1
      have h2 : (cs.getLast hcs_ne).outsidePart = 0 := by
        rw [← DyckWord.nest_denest _ hnest, DyckWord.outsidePart_nest]
      simpa [h2] using h1.symm
    rw [h0] at hcons
    exact hlast hcons
  have hexp_pos : 0 < rpfNatEval (cs.getLast hcs_ne).insidePart := rpfNatEval_pos hlast_ne
  let idx : Fin cs.length :=
    ⟨cs.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hcs_ne) one_pos⟩
  have hget : cs[idx.1] = cs.getLast hcs_ne := by
    simp [idx, List.getLast_eq_getElem]
  have hdvd : (Nat.nth Nat.Prime idx.1) ^ rpfNatEval cs[idx.1].insidePart ∣ rpfNatEval w := by
    rw [rpfNatEval_of_ne_zero hw]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
  have hge2 : 2 ≤ (Nat.nth Nat.Prime idx.1) ^ rpfNatEval cs[idx.1].insidePart := by
    have h1 : 1 ≤ rpfNatEval cs[idx.1].insidePart := by rw [hget]; exact hexp_pos
    exact le_trans (Nat.prime_nth_prime idx.1).two_le (Nat.le_self_pow (by omega) _)
  exact lt_of_lt_of_le (by omega : 1 < 2) (le_trans hge2 (Nat.le_of_dvd hpos hdvd))

/-- Inductive relational specification of standard RPF natural evaluation on raw lists over
`DyckStep`. -/
inductive NatEvalRel : List DyckStep → ℕ → Prop
  | nil : NatEvalRel [] 0
  | cons {cs : List DyckWord} {exps : List ℕ} (hne : cs ≠ [])
      (hchunks : ∀ c ∈ cs, IsChunk c)
      (hexps : List.Forall₂ (fun c e ↦ NatEvalRel c.insidePart.toList e) cs exps) :
      NatEvalRel cs.sum.toList (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i])

theorem natEvalRel_iff_rpfNatEval :
    ∀ {d : DyckWord} {n : ℕ}, NatEvalRel d.toList n ↔ n = rpfNatEval d := by
  have main : ∀ k : ℕ, ∀ d : DyckWord, d.semilength = k → ∀ n : ℕ,
      NatEvalRel d.toList n ↔ n = rpfNatEval d := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hlen n
      refine ⟨fun hrel ↦ ?_, fun hn ↦ ?_⟩
      · generalize hw : d.toList = w at hrel
        cases hrel with
        | nil =>
          have hd0 : d = 0 := DyckWord.toList_eq_nil.mp hw
          subst hd0; simp
        | cons hne hchunks hexps =>
          rename_i cs exps
          have hsum_eq : d = cs.sum := DyckWord.ext hw
          subst hsum_eq
          have hnest : ∀ c ∈ cs, c.IsNested := fun c hc ↦ (isChunk_iff_isNested c).mp (hchunks c hc)
          have hcs : dyckChunks cs.sum = cs := dyckChunks_sum_of_forall_isNested hnest
          have hsum_ne : cs.sum ≠ 0 := by
            intro h0
            have := congrArg dyckChunks h0
            rw [hcs, dyckChunks_zero] at this
            exact hne this
          rw [rpfNatEval_of_ne_zero hsum_ne]
          have hlen_exps : exps.length = cs.length := hexps.length_eq.symm
          have heq_exps : ∀ (i : ℕ) (hi : i < cs.length),
              exps[i]'(hlen_exps ▸ hi) = rpfNatEval cs[i].insidePart := by
            intro i hi
            have hrel_i : NatEvalRel cs[i].insidePart.toList (exps[i]'(hlen_exps ▸ hi)) :=
              (List.forall₂_iff_get.mp hexps).2 i hi (hlen_exps ▸ hi)
            have hc_nest : cs[i].IsNested := hnest cs[i] (List.getElem_mem _)
            have hc_sem : cs[i].insidePart.semilength < cs.sum.semilength :=
              lt_of_lt_of_le (DyckWord.semilength_insidePart_lt hc_nest.1)
                (semilength_mem_sum_le (List.getElem_mem hi))
            exact (ih cs[i].insidePart.semilength (hlen ▸ hc_sem) cs[i].insidePart rfl
              (exps[i]'(hlen_exps ▸ hi))).mp hrel_i
          refine prod_fin_eq_len_eq_helper (by simp [hlen_exps, hcs]) _ _ fun i hi ↦ ?_
          have hi' : i < cs.length := by simpa [hlen_exps] using hi
          congr 2
          simpa [hcs] using heq_exps i hi'
      · subst hn
        by_cases hd0 : d = 0
        · subst hd0
          rw [dyckWord_toList_zero, rpfNatEval_zero]
          exact NatEvalRel.nil
        · set cs := dyckChunks d
          have hcs_ne : cs ≠ [] := by simpa [cs] using hd0
          have hchunks : ∀ c ∈ cs, IsChunk c := fun c hc ↦
            (isChunk_iff_isNested c).mpr (mem_dyckChunks_isNested hc)
          have hrel_each : ∀ i : ℕ, (hi : i < cs.length) →
              NatEvalRel cs[i].insidePart.toList (rpfNatEval cs[i].insidePart) := by
            intro i hi
            have hmem : cs[i] ∈ cs := List.getElem_mem hi
            have hne_i : cs[i] ≠ 0 := mem_dyckChunks_ne_zero hmem
            have hle_i : cs[i].semilength ≤ d.semilength := semilength_mem_dyckChunks_le d _ hmem
            have hlt_i : cs[i].insidePart.semilength < k :=
              hlen ▸ lt_of_lt_of_le (DyckWord.semilength_insidePart_lt hne_i) hle_i
            exact (ih cs[i].insidePart.semilength hlt_i cs[i].insidePart rfl
              (rpfNatEval cs[i].insidePart)).mpr rfl
          have hforall₂ : List.Forall₂ (fun c e ↦ NatEvalRel c.insidePart.toList e) cs
              (cs.map fun c ↦ rpfNatEval c.insidePart) := by
            rw [List.forall₂_iff_get]
            refine ⟨by simp, fun i hi _ ↦ ?_⟩
            simpa using hrel_each i hi
          have heval := NatEvalRel.cons hcs_ne hchunks hforall₂
          have hd_sum : cs.sum.toList = d.toList := by simp [cs]
          rw [hd_sum] at heval
          have hprod : (∏ i : Fin (cs.map fun c ↦ rpfNatEval c.insidePart).length,
              (Nat.nth Nat.Prime i.1) ^ (cs.map fun c ↦ rpfNatEval c.insidePart)[i]) =
              rpfNatEval d := by
            rw [rpfNatEval_of_ne_zero hd0]
            refine prod_fin_eq_len_eq_helper (by simp [cs]) _ _ fun i hi ↦ ?_
            simp [cs]
          rwa [hprod] at heval
  exact fun {d n} ↦ main d.semilength d rfl n

/-- Children invoked during recursive computation of `rpfNatEval d`. -/
def rpfNatEvalChildren (d : DyckWord) : List DyckWord :=
  (dyckChunks d).map DyckWord.insidePart

theorem rpfNatEvalChildren_def (d : DyckWord) :
    rpfNatEvalChildren d = (dyckChunks d).map DyckWord.insidePart := by rfl

/-- Well-foundedness of the child invocation relation for `rpfNatEval`. -/
theorem rpfNatEvalChildren_wf : WellFounded (fun y x ↦ y ∈ rpfNatEvalChildren x) := by
  refine Subrelation.wf (r := fun y x : DyckWord ↦ y.semilength < x.semilength) ?_
    (InvImage.wf DyckWord.semilength Nat.lt_wfRel.wf)
  intro y x hy
  rw [rpfNatEvalChildren_def, List.mem_map] at hy
  rcases hy with ⟨c, hc, rfl⟩
  have hne : c ≠ 0 := mem_dyckChunks_ne_zero hc
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt hne) (semilength_mem_dyckChunks_le x c hc)

/-- Every recursion chain in the evaluation tree of `rpfNatEval` on `d : DyckWord` has bounded
finite length. -/
theorem rpfNatEval_recursionChain_finite (d : DyckWord) {p : List DyckWord}
    (hp : RecursionChain rpfNatEvalChildren rpfNatEvalChildren_wf d p) :
    1 ≤ p.length ∧
      p.length ≤ treeHeight (buildRecursionTree rpfNatEvalChildren rpfNatEvalChildren_wf d) :=
  recursionChain_finite_length rpfNatEvalChildren rpfNatEvalChildren_wf d hp

/-- The domain of the relational RPF natural evaluation `NatEvalRel` equals `dyckLanguage`. -/
theorem domain_natEvalRel_eq_dyckLanguage :
    { w : List DyckStep | ∃ n : ℕ, NatEvalRel w n } = dyckLanguage := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    cases hn with
    | nil => exact toList_mem_dyckLanguage 0
    | cons _ _ _ => exact toList_mem_dyckLanguage _
  · rw [dyckLanguage_def]
    rintro ⟨d, rfl⟩
    exact ⟨rpfNatEval d, (natEvalRel_iff_rpfNatEval).mpr rfl⟩

/-- The standard minimal RPF natural evaluation function `α_{ℕ_{r_min}}` restricted to
`𝒟_{r_min}`. -/
noncomputable def rpfNatEvalMin (w : { w : List DyckStep // w ∈ stdMinNatRPFLang }) : ℕ :=
  rpfNatEval ⟨w.1, (mem_dyckLanguage_iff w.1).mp
    (by
      obtain ⟨n, hn⟩ := w.2
      rw [← hn]
      exact toList_mem_dyckLanguage _) |>.2,
    (mem_dyckLanguage_iff w.1).mp
      (by
        obtain ⟨n, hn⟩ := w.2
        rw [← hn]
        exact toList_mem_dyckLanguage _) |>.1⟩

theorem rpfNatEvalMin_def (w : { w : List DyckStep // w ∈ stdMinNatRPFLang }) :
    rpfNatEvalMin w = rpfNatEval ⟨w.1,
      ((mem_dyckLanguage_iff w.1).mp (by
        obtain ⟨n, hn⟩ := w.2
        rw [← hn]
        exact toList_mem_dyckLanguage _)).2,
      ((mem_dyckLanguage_iff w.1).mp (by
        obtain ⟨n, hn⟩ := w.2
        rw [← hn]
        exact toList_mem_dyckLanguage _)).1⟩ := by
  rfl

@[simp]
theorem rpfNatEvalMin_apply (d : DyckWord) (hd : d.toList ∈ stdMinNatRPFLang) :
    rpfNatEvalMin ⟨d.toList, hd⟩ = rpfNatEval d := by
  rw [rpfNatEvalMin_def]

/-! ### Mutual inverse theorem between spelling and evaluation -/

/-- For every `n > 1`, the dimensionality of `rpfNatSpellWord n` equals `maxPrimeCount n`. -/
theorem dyckDim_rpfNatSpellWord_of_one_lt {n : ℕ} (hn : 1 < n) :
    dyckDim (rpfNatSpellWord n) = maxPrimeCount n := by
  rw [rpfNatSpellWord_of_one_lt hn, dyckDim_def, dyckChunks_sum_nest, List.length_map,
    List.length_range]

private lemma factorization_prod_nthPrime_eq {exps : List ℕ} {j : ℕ} :
    (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]).factorization
        (Nat.nth Nat.Prime j) =
      if h : j < exps.length then exps[j] else 0 := by
  have hnz : ∀ i ∈ (Finset.univ : Finset (Fin exps.length)),
      (Nat.nth Nat.Prime i.1) ^ exps[i] ≠ 0 := fun i _ ↦
    pow_ne_zero _ (Nat.prime_nth_prime i.1).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin exps.length,
      exps[i] * ((Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j)) =
        if i.1 = j then exps[i] else 0 := by
    intro i
    by_cases hij : i.1 = j
    · simp only [hij, ↓reduceIte, (Nat.prime_nth_prime j).factorization_self, mul_one]
    · simp only [hij, ↓reduceIte]
      have hne : Nat.nth Nat.Prime i.1 ≠ Nat.nth Nat.Prime j :=
        fun heq ↦ hij ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq)
      have hfz : (Nat.nth Nat.Prime i.1).factorization (Nat.nth Nat.Prime j) = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime j)
          (Nat.prime_nth_prime i.1)).mp hdvd).symm
      rw [hfz, mul_zero]
  simp_rw [hterm]
  by_cases hj : j < exps.length
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ j := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · simp
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro i _
    have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
    simp [hne]

private lemma maxPrimeCount_prod_nthPrime {exps : List ℕ} (hne : exps ≠ [])
    (hlast : exps.getLast hne ≠ 0) :
    maxPrimeCount (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]) = exps.length := by
  set n := ∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]
  have hpos : 0 < n := Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i.1).pos _
  have hlen_pos : 0 < exps.length := List.length_pos_iff.mpr hne
  let idx : Fin exps.length := ⟨exps.length - 1, Nat.sub_lt hlen_pos one_pos⟩
  have hexp_pos : 0 < exps[idx.1] := by
    have hget : exps[idx.1] = exps.getLast hne := by simp [idx, List.getLast_eq_getElem]
    rw [hget]
    exact Nat.pos_of_ne_zero hlast
  have hdvd : Nat.nth Nat.Prime idx.1 ∣ n := by
    have hp_dvd : Nat.nth Nat.Prime idx.1 ∣ (Nat.nth Nat.Prime idx.1) ^ exps[idx.1] :=
      dvd_pow_self _ hexp_pos.ne'
    exact dvd_trans hp_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ idx))
  have hmem : Nat.nth Nat.Prime idx.1 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime idx.1, hdvd, hpos.ne'⟩
  have hle_sup : exps.length ≤ maxPrimeCount n := by
    have h1 := Finset.le_sup (f := Nat.primeCounting) hmem
    rw [Nat.primeCounting_nth_prime] at h1
    have h2 : idx.1 + 1 = exps.length := Nat.sub_add_cancel hlen_pos
    rw [h2] at h1
    rwa [maxPrimeCount_def]
  have hsup_le : maxPrimeCount n ≤ exps.length := by
    rw [maxPrimeCount_def]
    refine Finset.sup_le fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd_p : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, hi⟩ := prime_dvd_fin_prod hpp _ hdvd_p
    have hp_eq : p = Nat.nth Nat.Prime i.1 :=
      ((Nat.prime_nth_prime i.1).eq_one_or_self_of_dvd p (hpp.dvd_of_dvd_pow hi)).resolve_left
        hpp.ne_one
    rw [hp_eq, Nat.primeCounting_nth_prime]
    exact i.2
  exact le_antisymm hsup_le hle_sup

/-- Spelling of a prime-power product `∏ p_i^{exps[i]}` with nonzero final exponent as the sum of
nested spellings of `exps`. -/
theorem rpfNatSpellWord_prod_nthPrime {exps : List ℕ} (hne : exps ≠ [])
    (hlast : exps.getLast hne ≠ 0) :
    rpfNatSpellWord (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]) =
      (exps.map fun e ↦ (rpfNatSpellWord e).nest).sum := by
  set n := ∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]
  have hpos : 0 < n := Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime i.1).pos _
  have hlen_pos : 0 < exps.length := List.length_pos_iff.mpr hne
  let idx : Fin exps.length := ⟨exps.length - 1, Nat.sub_lt hlen_pos one_pos⟩
  have hexp_pos : 0 < exps[idx.1] := by
    have hget : exps[idx.1] = exps.getLast hne := by simp [idx, List.getLast_eq_getElem]
    rw [hget]
    exact Nat.pos_of_ne_zero hlast
  have hn1 : 1 < n := by
    have hdvd : (Nat.nth Nat.Prime idx.1) ^ exps[idx.1] ∣ n :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
    have hge2 : 2 ≤ (Nat.nth Nat.Prime idx.1) ^ exps[idx.1] :=
      le_trans (Nat.prime_nth_prime idx.1).two_le (Nat.le_self_pow hexp_pos.ne' _)
    exact lt_of_lt_of_le (by omega : 1 < 2) (le_trans hge2 (Nat.le_of_dvd hpos hdvd))
  rw [rpfNatSpellWord_of_one_lt hn1, maxPrimeCount_prod_nthPrime hne hlast]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i < exps.length := by simpa using hi2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, factorization_prod_nthPrime_eq]
  simp only [hi, ↓reduceDIte]

/-- Evaluating the RPF natural spelling of the `(k + 1)`-th prime recovers that prime. -/
theorem rpfNatEval_rpfNatSpellWord_nthPrime (k : ℕ) :
    rpfNatEval (rpfNatSpellWord (Nat.nth Nat.Prime k)) = Nat.nth Nat.Prime k := by
  have hp := Nat.prime_nth_prime k
  rw [rpfNatSpellWord_of_one_lt hp.one_lt]
  have hmax : maxPrimeCount (Nat.nth Nat.Prime k) = k + 1 := by
    rw [maxPrimeCount_def, hp.primeFactors]
    simp [Nat.primeCounting_nth_prime]
  rw [hmax]
  have hne : List.range (k + 1) ≠ [] := by simp
  rw [rpfNatEval_sum_nest (List.range (k + 1))
    (fun i ↦ rpfNatSpellWord ((Nat.nth Nat.Prime k).factorization (Nat.nth Nat.Prime i))) hne]
  have hcongr : ∀ i : Fin (List.range (k + 1)).length,
      (Nat.nth Nat.Prime i.1) ^ rpfNatEval (rpfNatSpellWord
        ((Nat.nth Nat.Prime k).factorization (Nat.nth Nat.Prime (List.range (k + 1))[i]))) =
      if i.1 = k then Nat.nth Nat.Prime k else 1 := by
    intro i
    have hget : (List.range (k + 1))[i] = i.1 := List.getElem_range _
    rw [hget]
    by_cases hik : i.1 = k
    · simp only [hik, ↓reduceIte, hp.factorization_self, rpfNatSpellWord_one, rpfNatEval_emptyPair,
        pow_one]
    · simp only [hik, ↓reduceIte]
      have hne_p : Nat.nth Nat.Prime k ≠ Nat.nth Nat.Prime i.1 :=
        fun heq ↦ hik ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq).symm
      have hfz : (Nat.nth Nat.Prime k).factorization (Nat.nth Nat.Prime i.1) = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hne_p ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime i.1) hp).mp hdvd).symm
      rw [hfz, rpfNatSpellWord_zero, rpfNatEval_zero, pow_zero]
  simp_rw [hcongr]
  rw [Finset.prod_eq_single ⟨k, by simp⟩]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · simp

/-- Evaluating `rpfNatSpellWord n` under `rpfNatEval` recovers `n` for every `n : ℕ`. -/
theorem rpfNatEval_rpfNatSpellWord (n : ℕ) : rpfNatEval (rpfNatSpellWord n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · have : n = 0 := by omega
      subst this; simp
    · simp
    · rw [rpfNatSpellWord_of_one_lt hn1]
      have hmax : 0 < maxPrimeCount n := maxPrimeCount_pos_of_one_lt hn1
      have hne : List.range (maxPrimeCount n) ≠ [] := by
        simp [hmax.ne']
      rw [rpfNatEval_sum_nest (List.range (maxPrimeCount n))
        (fun i ↦ rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))) hne]
      have hterm : ∀ i : Fin (List.range (maxPrimeCount n)).length,
          (Nat.nth Nat.Prime i.1) ^ rpfNatEval (rpfNatSpellWord
            (n.factorization (Nat.nth Nat.Prime (List.range (maxPrimeCount n))[i]))) =
          (Nat.nth Nat.Prime i.1) ^ (n.factorization (Nat.nth Nat.Prime i.1)) := by
        intro i
        have hget : (List.range (maxPrimeCount n))[i] = i.1 := List.getElem_range _
        rw [hget, ih _ (factorization_lt_self hn1)]
      simp_rw [hterm]
      have hfin :
          (∏ i : Fin (List.range (maxPrimeCount n)).length,
            (Nat.nth Nat.Prime i.1) ^ (n.factorization (Nat.nth Nat.Prime i.1))) =
          ∏ i : Fin (maxPrimeCount n),
            (Nat.nth Nat.Prime i.1) ^ (n.factorization (Nat.nth Nat.Prime i.1)) :=
        prod_fin_eq_len_eq_helper (List.length_range) _ _ (fun _ _ ↦ rfl)
      have hpr := prod_fin_eq_prod_range (maxPrimeCount n)
        (fun i ↦ (Nat.nth Nat.Prime i) ^ (n.factorization (Nat.nth Nat.Prime i)))
      rw [hfin, hpr]
      exact prod_nthPrime_pow_factorization (by omega)

/-- `rpfNatSpellWord` is injective on `ℕ`. -/
theorem rpfNatSpellWord_injective : Function.Injective rpfNatSpellWord := by
  intro a b hab
  have h := congrArg rpfNatEval hab
  rwa [rpfNatEval_rpfNatSpellWord, rpfNatEval_rpfNatSpellWord] at h

/-- `rpfNatSpell` is injective on `ℕ`. -/
theorem rpfNatSpell_injective : Function.Injective rpfNatSpell := by
  intro a b hab
  exact rpfNatSpellWord_injective (DyckWord.ext (congrArg Subtype.val hab))

/-- `rpfNatSpell` is a bijection between `ℕ` and `stdMinNatRPFLang`. -/
theorem rpfNatSpell_bijective : Function.Bijective rpfNatSpell :=
  ⟨rpfNatSpell_injective, rpfNatSpell_surjective⟩

@[simp]
theorem rpfNatEvalMin_rpfNatSpell (n : ℕ) : rpfNatEvalMin (rpfNatSpell n) = n := by
  rw [rpfNatSpell_def, rpfNatEvalMin_apply, rpfNatEval_rpfNatSpellWord]

/-- For every `w` in `stdMinNatRPFLang`, spelling `rpfNatEval w` recovers `w`. -/
theorem rpfNatSpellWord_rpfNatEval {w : DyckWord} (hw : w.toList ∈ stdMinNatRPFLang) :
    rpfNatSpellWord (rpfNatEval w) = w := by
  obtain ⟨n, hn⟩ := hw
  have hwn : rpfNatSpellWord n = w := DyckWord.ext hn
  rw [← hwn, rpfNatEval_rpfNatSpellWord]

@[simp]
theorem rpfNatSpell_rpfNatEvalMin (w : { w : List DyckStep // w ∈ stdMinNatRPFLang }) :
    rpfNatSpell (rpfNatEvalMin w) = w := by
  rcases w with ⟨l, ⟨n, rfl⟩⟩
  change rpfNatSpell (rpfNatEvalMin (rpfNatSpell n)) = rpfNatSpell n
  rw [rpfNatEvalMin_rpfNatSpell]

/-- `rpfNatEvalMin` is a bijection from `stdMinNatRPFLang` onto `ℕ`. -/
theorem rpfNatEvalMin_bijective : Function.Bijective rpfNatEvalMin := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have := congrArg rpfNatSpell hab
    simpa using this
  · intro n
    exact ⟨rpfNatSpell n, rpfNatEvalMin_rpfNatSpell n⟩

/-- Mutual-inverse equivalence `ℕ ≃ 𝒟_{r_min}` pairing `rpfNatSpell` and `rpfNatEvalMin`. -/
noncomputable def rpfNatEquiv : ℕ ≃ { w : List DyckStep // w ∈ stdMinNatRPFLang } where
  toFun := rpfNatSpell
  invFun := rpfNatEvalMin
  left_inv := rpfNatEvalMin_rpfNatSpell
  right_inv := rpfNatSpell_rpfNatEvalMin

@[simp] theorem rpfNatEquiv_apply (n : ℕ) : rpfNatEquiv n = rpfNatSpell n := by rfl
@[simp] theorem rpfNatEquiv_symm_apply (w : { w : List DyckStep // w ∈ stdMinNatRPFLang }) :
    rpfNatEquiv.symm w = rpfNatEvalMin w := by rfl

/-- The standard minimal RPF natural interpretation `RPF_{ℕ_{r_min}}`. -/
noncomputable def stdMinimalNatInterp : Interpretation DyckStep ℕ where
  lang := stdMinNatRPFLang
  eval := rpfNatEvalMin
  surjective := rpfNatEvalMin_bijective.2

@[simp] theorem stdMinimalNatInterp_lang : stdMinimalNatInterp.lang = stdMinNatRPFLang := by rfl

@[simp]
theorem stdMinimalNatInterp_eval_apply
    (w : { w : List DyckStep // w ∈ stdMinimalNatInterp.lang }) :
    stdMinimalNatInterp.eval w = rpfNatEvalMin ⟨w.1, stdMinimalNatInterp_lang ▸ w.2⟩ := by
  rfl

/-- `stdMinimalNatInterp` is a minimal interpretation (its evaluation map is bijective). -/
theorem stdMinimalNatInterp_isMinimal : stdMinimalNatInterp.IsMinimal := by
  rw [Interpretation.isMinimal_iff]
  exact rpfNatEvalMin_bijective

/-- `stdMinimalNatInterp` is a numeral system. -/
theorem stdMinimalNatInterp_isNumeralSystem : stdMinimalNatInterp.IsNumeralSystem :=
  stdMinimalNatInterp.isNumeralSystem_of_charZero

/-- Every word in `stdMinNatRPFLang` belongs to `dyckLanguage`. -/
theorem stdMinNatRPFLang_le_dyckLanguage : stdMinNatRPFLang ≤ dyckLanguage := by
  intro w hw
  change w ∈ stdMinNatRPFLang at hw
  rw [mem_stdMinNatRPFLang_iff] at hw
  obtain ⟨n, rfl⟩ := hw
  exact toList_mem_dyckLanguage _

/-! ### Paper numerical examples (Table 1 and Equations for 27, 520, 2646, 3^81) -/

/-- Standard RPF natural spelling of `2` is `(())`. -/
theorem rpfNatSpellWord_two : rpfNatSpellWord 2 = (0 : DyckWord).nest.nest := by
  have h := rpfNatSpellWord_prod_nthPrime (exps := [1]) (by simp) (by simp)
  simpa [Fin.prod_univ_one, Nat.nth_prime_zero_eq_two] using h

/-- Standard RPF natural spelling of `3` is `()(())`. -/
theorem rpfNatSpellWord_three :
    rpfNatSpellWord 3 = (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have h := rpfNatSpellWord_prod_nthPrime (exps := [0, 1]) (by simp) (by simp)
  simpa [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two, hp1] using h

/-- Standard RPF natural spelling of `27` is `()(()(()))`. -/
theorem rpfNatSpellWord_27 :
    (rpfNatSpellWord 27).toList =
      [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U,
       DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D] := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have h := rpfNatSpellWord_prod_nthPrime (exps := [0, 3]) (by simp) (by simp)
  have h27 : (∏ i : Fin ([0, 3] : List ℕ).length,
      (Nat.nth Nat.Prime i.1) ^ ([0, 3] : List ℕ)[i]) = 27 := by
    simp [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two, hp1]
  rw [h27] at h
  have hr := congrArg DyckWord.toList h
  simpa [rpfNatSpellWord_three, dyckWord_toList_add, dyckWord_toList_nest,
    dyckWord_toList_zero] using hr

/-- Standard RPF natural spelling of `520` is `(()(()))()(())()()(())`. -/
theorem rpfNatSpellWord_520 :
    (rpfNatSpellWord 520).toList =
      [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D,
       DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D,
       DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D,
       DyckStep.D] := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq_of_count (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq_of_count (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq_of_count (by decide) (by decide)
  have hp5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_eq_of_count (by decide) (by decide)
  have h := rpfNatSpellWord_prod_nthPrime (exps := [3, 0, 1, 0, 0, 1]) (by simp) (by simp)
  have h520 : (∏ i : Fin ([3, 0, 1, 0, 0, 1] : List ℕ).length,
      (Nat.nth Nat.Prime i.1) ^ ([3, 0, 1, 0, 0, 1] : List ℕ)[i]) = 520 := by
    simp [Fin.prod_univ_six, Nat.nth_prime_zero_eq_two, hp1, hp2, hp3, hp4, hp5]
  rw [h520] at h
  have hr := congrArg DyckWord.toList h
  simpa [rpfNatSpellWord_three, dyckWord_toList_add, dyckWord_toList_nest,
    dyckWord_toList_zero] using hr

/-- Standard RPF natural spelling of `2646` is `(())(()(()))()((()))`. -/
theorem rpfNatSpellWord_2646 :
    (rpfNatSpellWord 2646).toList =
      [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D,
       DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.D,
       DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D] := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq_of_count (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq_of_count (by decide) (by decide)
  have h := rpfNatSpellWord_prod_nthPrime (exps := [1, 3, 0, 2]) (by simp) (by simp)
  have h2646 : (∏ i : Fin ([1, 3, 0, 2] : List ℕ).length,
      (Nat.nth Nat.Prime i.1) ^ ([1, 3, 0, 2] : List ℕ)[i]) = 2646 := by
    simp [Fin.prod_univ_four, Nat.nth_prime_zero_eq_two, hp1, hp2, hp3]
  rw [h2646] at h
  have hr := congrArg DyckWord.toList h
  simpa [rpfNatSpellWord_two, rpfNatSpellWord_three, dyckWord_toList_add, dyckWord_toList_nest,
    dyckWord_toList_zero] using hr

/-- Standard RPF natural spelling of `3 ^ 81` (`443426488243037769948249630619149892803`) is
`()(()(((()))))` (length `14`, strictly shorter than its 39-digit decimal representation). -/
theorem rpfNatSpellWord_three_pow_81 :
    (rpfNatSpellWord (3 ^ 81)).toList =
      [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U,
       DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D,
       DyckStep.D, DyckStep.D] := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have h4 : rpfNatSpellWord 4 = (0 : DyckWord).nest.nest.nest := by
    have h := rpfNatSpellWord_prod_nthPrime (exps := [2]) (by simp) (by simp)
    simpa [Fin.prod_univ_one, Nat.nth_prime_zero_eq_two, rpfNatSpellWord_two] using h
  have h81 : rpfNatSpellWord 81 = (0 : DyckWord).nest + (0 : DyckWord).nest.nest.nest.nest := by
    have h := rpfNatSpellWord_prod_nthPrime (exps := [0, 4]) (by simp) (by simp)
    simpa [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two, hp1, h4] using h
  have h := rpfNatSpellWord_prod_nthPrime (exps := [0, 81]) (by simp) (by simp)
  have hpow : (∏ i : Fin ([0, 81] : List ℕ).length,
      (Nat.nth Nat.Prime i.1) ^ ([0, 81] : List ℕ)[i]) = 3 ^ 81 := by
    simp [Fin.prod_univ_two, Nat.nth_prime_zero_eq_two, hp1]
  rw [hpow] at h
  have hr := congrArg DyckWord.toList h
  simpa [h81, dyckWord_toList_add, dyckWord_toList_nest, dyckWord_toList_zero] using hr

end Papers.arxiv_2102_02777
