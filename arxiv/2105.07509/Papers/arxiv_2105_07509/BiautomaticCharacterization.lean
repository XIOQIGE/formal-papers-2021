module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aischa Amrhein, "Characterizing Biautomatic
   Groups", arXiv:2105.07509 (v1), https://arxiv.org/abs/2105.07509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Papers.arxiv_2105_07509.BoundedLengthDiff

/-!
# Characterization of Finite-to-One Biautomatic Structures

This module formalizes the main characterization theorem (`thm: characterizing finite-to-one
biautomatic`, lines 127-135 of `Characterizing_Biautomatic.tex`) for finite-to-one biautomatic
structures in terms of the two-sided fellow-traveler property, together with a concrete
non-vacuity witness on `Multiplicative ℤ`.

## Main declarations

- `characterizing_biautomatic`: Theorem `thm: characterizing finite-to-one biautomatic` (L127-135).
- `intGeodesicLang`, `characterizing_biautomatic_int_witness`: Concrete non-vacuity witness over
  `Multiplicative ℤ` satisfying all hypotheses of `characterizing_biautomatic` together with
  `IsBiautomaticStructure`.

## Source correspondence

- Paper: Aischa Amrhein, *Characterizing Biautomatic Groups*, `arXiv:2105.07509v1`,
  `Characterizing_Biautomatic.tex`:
  - `` (L127-135) —
    `characterizing_biautomatic`.

## Formalization notes

None (proven under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2105_07509

open SimpleGraph

section Characterization

private lemma uniformPathDist_wordInv_le {G : Type*} [Group G] {A : Set G}
    (hA : Subsemigroup.closure A = ⊤) (hinv : ∀ a ∈ A, a⁻¹ ∈ A) {u₁ u₂ : List A}
    {k : ℝ} {N : ℕ} (heval : wordEval A u₁ = wordEval A u₂)
    (hdist : uniformPathDist A u₁ u₂ ≤ k)
    (hlen : u₁.length ≤ u₂.length + N ∧ u₂.length ≤ u₁.length + N) :
    uniformPathDist A (wordInv hinv u₁) (wordInv hinv u₂) ≤ (N : ℝ) + k := by
  have hconn : (mulCayley A).Connected := connected_mulCayley_of_subsemigroup_closure_eq_top hA
  refine uniformPathDist_le A (wordInv hinv u₁) (wordInv hinv u₂) fun t ↦ ?_
  rw [cayleyPath_wordInv A hinv u₁ t, cayleyPath_wordInv A hinv u₂ t, heval,
    Iso.oneComplexDist_mapOneComplex]
  have htri := oneComplexDist_triangle (mulCayley A) hconn
    (cayleyPath A u₁ ((u₁.length : ℝ) - t))
    (cayleyPath A u₁ ((u₂.length : ℝ) - t))
    (cayleyPath A u₂ ((u₂.length : ℝ) - t))
  have hlip := cayleyPath_lipschitz hA u₁ ((u₁.length : ℝ) - t) ((u₂.length : ℝ) - t)
  have habs_diff : |((u₁.length : ℝ) - t) - ((u₂.length : ℝ) - t)| =
      |(u₁.length : ℝ) - (u₂.length : ℝ)| := by
    congr 1; ring
  have hlenR : |(u₁.length : ℝ) - (u₂.length : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]
    have h1 : (u₁.length : ℝ) ≤ (u₂.length : ℝ) + (N : ℝ) := by exact_mod_cast hlen.1
    have h2 : (u₂.length : ℝ) ≤ (u₁.length : ℝ) + (N : ℝ) := by exact_mod_cast hlen.2
    constructor <;> linarith
  have hstep : oneComplexDist (mulCayley A)
      (cayleyPath A u₁ ((u₂.length : ℝ) - t))
      (cayleyPath A u₂ ((u₂.length : ℝ) - t)) ≤ k :=
    (oneComplexDist_cayleyPath_le_uniformPathDist A u₁ u₂ ((u₂.length : ℝ) - t)).trans hdist
  linarith

/-- If `A` is a finite inversion-closed semigroup generating set of `G` and `L` is a regular,
surjective, finite-to-one language over `A`, then `(A, L)` is a biautomatic structure if and
only if `(A, L)` satisfies the two-sided fellow-traveler condition. -/
theorem characterizing_biautomatic {G : Type*} [Group G] {A : Set G}
    (hAFin : A.Finite) (hA : Subsemigroup.closure A = ⊤) (hinv : ∀ a ∈ A, a⁻¹ ∈ A)
    {L : Language A} (hL : L.IsRegular) (hfin : FiniteToOne A L)
    (honto : ∀ g : G, ∃ w ∈ L, wordEval A w = g) :
    IsBiautomaticStructure A L ↔ TwoSidedFellowTraveler A L := by
  have hconn : (mulCayley A).Connected := connected_mulCayley_of_subsemigroup_closure_eq_top hA
  constructor
  · intro hbi
    rw [isBiautomaticStructure_iff hinv] at hbi
    rcases hbi with ⟨hautoL, hautoLinv⟩
    rw [isAutomaticStructure_def] at hautoL hautoLinv
    rcases hautoL with ⟨_, _, _, _, k₁, hk₁⟩
    rcases hautoLinv with ⟨_, _, hregInv, _, k₂, hk₂⟩
    let k : ℝ := max k₁ k₂
    have hfinInv : FiniteToOne A (langInv hinv L) :=
      (finiteToOne_langInv_iff hinv L).mpr hfin
    obtain ⟨N, hN⟩ := bounded_length_difference_right hAFin hA hregInv hfinInv k
    rw [twoSidedFellowTraveler_def]
    refine ⟨(N : ℝ) + 2 * k + 2, fun w₁ hw₁ w₂ hw₂ a b heq ↦ ?_⟩
    obtain ⟨u, huL, hueval⟩ := honto (wordEval A (a.toList ++ w₁))
    have hub_eval : wordEval A (u ++ b.toList) = wordEval A w₂ := by
      rw [wordEval_append, hueval, ← wordEval_append]
      exact heq
    have hd_ub : uniformPathDist A (u ++ b.toList) w₂ ≤ k :=
      (hk₁ u huL w₂ hw₂ b hub_eval).trans (le_max_left k₁ k₂)
    let u' : List A := wordInv hinv u
    let w₁' : List A := wordInv hinv w₁
    let a' : Option A := a.map (invLetter hinv)
    have hu' : u' ∈ langInv hinv L := by simpa [u'] using huL
    have hw₁' : w₁' ∈ langInv hinv L := by simpa [w₁'] using hw₁
    have ha'_eval : wordEval A (w₁' ++ a'.toList) = wordEval A u' := by
      have ha'inv : a'.toList = wordInv hinv a.toList := (wordInv_option_toList hinv a).symm
      rw [ha'inv, wordEval_append, wordEval_wordInv, wordEval_wordInv, ← mul_inv_rev,
        ← wordEval_append, ← hueval]
      simp [u']
    have hd_inv : uniformPathDist A (w₁' ++ a'.toList) u' ≤ k :=
      (hk₂ w₁' hw₁' u' hu' a' ha'_eval).trans (le_max_right k₁ k₂)
    have hlen := hN a' w₁' hw₁' u' hu' hd_inv
    have hinv_back : wordInv hinv (w₁' ++ a'.toList) = a.toList ++ w₁ := by
      rw [wordInv_append, show wordInv hinv a'.toList = a.toList from by cases a <;> simp [a']]
      simp [w₁']
    have hu_back : wordInv hinv u' = u := by simp [u']
    have hd_au : uniformPathDist A (a.toList ++ w₁) u ≤ (N : ℝ) + k := by
      rw [← hinv_back, ← hu_back]
      exact uniformPathDist_wordInv_le hA hinv ha'_eval hd_inv hlen
    refine uniformPathDist_le A (a.toList ++ w₁ ++ b.toList) w₂ fun t ↦ ?_
    have h1 : oneComplexDist (mulCayley A)
        (cayleyPath A (a.toList ++ w₁ ++ b.toList) t)
        (cayleyPath A (a.toList ++ w₁) t) ≤ 1 := by
      rw [oneComplexDist_comm]
      exact oneComplexDist_cayleyPath_append_option_le_one A (a.toList ++ w₁) b t
    have h2 : oneComplexDist (mulCayley A)
        (cayleyPath A (a.toList ++ w₁) t) (cayleyPath A u t) ≤ (N : ℝ) + k :=
      (oneComplexDist_cayleyPath_le_uniformPathDist A (a.toList ++ w₁) u t).trans hd_au
    have h3 : oneComplexDist (mulCayley A)
        (cayleyPath A u t) (cayleyPath A (u ++ b.toList) t) ≤ 1 :=
      oneComplexDist_cayleyPath_append_option_le_one A u b t
    have h4 : oneComplexDist (mulCayley A)
        (cayleyPath A (u ++ b.toList) t) (cayleyPath A w₂ t) ≤ k :=
      (oneComplexDist_cayleyPath_le_uniformPathDist A (u ++ b.toList) w₂ t).trans hd_ub
    have htri1 := oneComplexDist_triangle (mulCayley A) hconn
      (cayleyPath A (a.toList ++ w₁ ++ b.toList) t)
      (cayleyPath A (a.toList ++ w₁) t)
      (cayleyPath A w₂ t)
    have htri2 := oneComplexDist_triangle (mulCayley A) hconn
      (cayleyPath A (a.toList ++ w₁) t)
      (cayleyPath A u t)
      (cayleyPath A w₂ t)
    have htri3 := oneComplexDist_triangle (mulCayley A) hconn
      (cayleyPath A u t)
      (cayleyPath A (u ++ b.toList) t)
      (cayleyPath A w₂ t)
    linarith
  · intro htwo
    rw [twoSidedFellowTraveler_def] at htwo
    rcases htwo with ⟨k, hk⟩
    rw [isBiautomaticStructure_iff hinv]
    refine ⟨?_, ?_⟩
    · rw [isAutomaticStructure_def]
      refine ⟨hAFin, hA, hL, honto, k, fun w₁ hw₁ w₂ hw₂ b heq ↦ ?_⟩
      simpa using hk w₁ hw₁ w₂ hw₂ none b (by simpa using heq)
    · obtain ⟨N, hN⟩ := bounded_length_difference_concat hAFin hA hL hfin k
      rw [isAutomaticStructure_def]
      refine ⟨hAFin, hA, isRegular_langInv hinv hL, ?_, (N : ℝ) + k,
        fun u₁ hu₁ u₂ hu₂ a heq ↦ ?_⟩
      · intro g
        obtain ⟨w, hwL, hweval⟩ := honto g⁻¹
        refine ⟨wordInv hinv w, ?_, ?_⟩
        · simpa using hwL
        · simp [hweval]
      · let w₁ : List A := wordInv hinv u₁
        let w₂ : List A := wordInv hinv u₂
        let a' : Option A := a.map (invLetter hinv)
        have hw₁ : w₁ ∈ L := by simpa [w₁] using (mem_langInv_iff hinv L u₁).mp hu₁
        have hw₂ : w₂ ∈ L := by simpa [w₂] using (mem_langInv_iff hinv L u₂).mp hu₂
        have ha'eval : wordEval A (a'.toList ++ w₁) = wordEval A w₂ := by
          have ha'inv : a'.toList = wordInv hinv a.toList := (wordInv_option_toList hinv a).symm
          rw [wordEval_append, ha'inv, wordEval_wordInv, wordEval_wordInv, wordEval_wordInv,
            ← mul_inv_rev, ← wordEval_append, heq]
        have hd : uniformPathDist A (a'.toList ++ w₁) w₂ ≤ k := by
          simpa using hk w₁ hw₁ w₂ hw₂ a' none (by simpa using ha'eval)
        have hlen := hN a' w₁ hw₁ w₂ hw₂ hd
        have hinv_left : wordInv hinv (a'.toList ++ w₁) = u₁ ++ a.toList := by
          rw [wordInv_append, show wordInv hinv a'.toList = a.toList from by cases a <;> simp [a']]
          simp [w₁]
        have hinv_right : wordInv hinv w₂ = u₂ := by simp [w₂]
        rw [← hinv_left, ← hinv_right]
        exact uniformPathDist_wordInv_le hA hinv ha'eval hd hlen

end Characterization

section NonVacuityWitness

private abbrev IntG : Type := Multiplicative ℤ

private def intX : IntG := Multiplicative.ofAdd (1 : ℤ)

private def intXInv : IntG := Multiplicative.ofAdd (-1 : ℤ)

private lemma intSymmetricGenSet_inv_closed :
    ∀ a ∈ Group.intSymmetricGenSet, a⁻¹ ∈ Group.intSymmetricGenSet := by
  intro a ha
  rw [Group.mem_intSymmetricGenSet] at ha ⊢
  rcases ha with rfl | rfl
  · right; rfl
  · left; rfl

private lemma subsemigroup_closure_intSymmetricGenSet_eq_top :
    Subsemigroup.closure Group.intSymmetricGenSet = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : (Multiplicative.ofAdd (1 : ℤ) : IntG) ∈ Subsemigroup.closure Group.intSymmetricGenSet :=
    Subsemigroup.subset_closure (Group.mem_intSymmetricGenSet.mpr (Or.inl rfl))
  have hm1 : (Multiplicative.ofAdd (-1 : ℤ) : IntG) ∈
      Subsemigroup.closure Group.intSymmetricGenSet :=
    Subsemigroup.subset_closure (Group.mem_intSymmetricGenSet.mpr (Or.inr rfl))
  have h0 : (1 : IntG) ∈ Subsemigroup.closure Group.intSymmetricGenSet := by
    have hmul := Subsemigroup.mul_mem _ h1 hm1
    simpa [← ofAdd_add] using hmul
  have hpos : ∀ n : ℕ, (Multiplicative.ofAdd (n : ℤ) : IntG) ∈
      Subsemigroup.closure Group.intSymmetricGenSet := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hmul := Subsemigroup.mul_mem _ ih h1
      simpa [← ofAdd_add, Nat.cast_add] using hmul
  have hneg : ∀ n : ℕ, (Multiplicative.ofAdd (-(n : ℤ)) : IntG) ∈
      Subsemigroup.closure Group.intSymmetricGenSet := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hmul := Subsemigroup.mul_mem _ ih hm1
      rw [← ofAdd_add] at hmul
      have heq : (-(n : ℤ)) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hmul
  rcases Int.eq_nat_or_neg (Multiplicative.toAdd g) with ⟨n, hn | hn⟩
  · simpa [← hn] using hpos n
  · simpa [← hn] using hneg n

private def intPosSym : Group.intSymmetricGenSet :=
  ⟨intX, Group.mem_intSymmetricGenSet.mpr (Or.inl rfl)⟩

private def intNegSym : Group.intSymmetricGenSet :=
  ⟨intXInv, Group.mem_intSymmetricGenSet.mpr (Or.inr rfl)⟩

/-- Canonical reduced geodesic word `x^n` over `{x, x⁻¹}` in `Multiplicative ℤ`. -/
def intGeodesicWord (n : ℤ) : List Group.intSymmetricGenSet :=
  if 0 ≤ n then List.replicate n.natAbs intPosSym
  else List.replicate n.natAbs intNegSym

private lemma intGeodesicWord_def (n : ℤ) :
    intGeodesicWord n =
      if 0 ≤ n then List.replicate n.natAbs intPosSym
      else List.replicate n.natAbs intNegSym := by
  unfold intGeodesicWord; rfl

/-- Geodesic regular language `{x^n | n ∈ ℤ}` over `Group.intSymmetricGenSet`. -/
def intGeodesicLang : Language Group.intSymmetricGenSet :=
  {w : List Group.intSymmetricGenSet | ∃ n : ℤ, w = intGeodesicWord n}

private inductive IntGeodState : Type
  | start | pos | neg | dead
  deriving DecidableEq

private instance : Fintype IntGeodState where
  elems := {.start, .pos, .neg, .dead}
  complete x := by cases x <;> simp

private def intGeodDFA : DFA Group.intSymmetricGenSet IntGeodState where
  step s a :=
    match s with
    | .start => if a = intPosSym then .pos else .neg
    | .pos => if a = intPosSym then .pos else .dead
    | .neg => if a = intPosSym then .dead else .neg
    | .dead => .dead
  start := .start
  accept := {.start, .pos, .neg}

private lemma intPosSym_ne_intNegSym : intPosSym ≠ intNegSym := by
  intro h
  have hval := congrArg (fun x : Group.intSymmetricGenSet ↦ Multiplicative.toAdd x.1) h
  simp [intPosSym, intNegSym, intX, intXInv] at hval

private lemma intSym_eq_pos_or_neg (a : Group.intSymmetricGenSet) :
    a = intPosSym ∨ a = intNegSym := by
  rcases Group.mem_intSymmetricGenSet.mp a.2 with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

private lemma evalFrom_dead (w : List Group.intSymmetricGenSet) :
    intGeodDFA.evalFrom .dead w = .dead := by
  induction w with
  | nil => exact DFA.evalFrom_nil _ _
  | cons a w ih =>
      rw [DFA.evalFrom_cons]
      have hstep : intGeodDFA.step .dead a = .dead := rfl
      rw [hstep, ih]

private lemma mem_evalFrom_pos_iff (w : List Group.intSymmetricGenSet) :
    intGeodDFA.evalFrom .pos w ∈ intGeodDFA.accept ↔ ∃ k : ℕ, w = List.replicate k intPosSym := by
  induction w with
  | nil =>
      rw [DFA.evalFrom_nil]
      exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [intGeodDFA]⟩
  | cons a w ih =>
      rcases intSym_eq_pos_or_neg a with rfl | rfl
      · have hstep : intGeodDFA.step .pos intPosSym = .pos := by
          change (if intPosSym = intPosSym then IntGeodState.pos else .dead) = .pos
          simp
        rw [DFA.evalFrom_cons, hstep, ih]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
              simp only [List.replicate_succ, List.cons.injEq, true_and] at hk
              exact ⟨k, hk⟩
      · have hstep : intGeodDFA.step .pos intNegSym = .dead := by
          change (if intNegSym = intPosSym then IntGeodState.pos else .dead) = .dead
          simp [intPosSym_ne_intNegSym.symm]
        rw [DFA.evalFrom_cons, hstep, evalFrom_dead]
        constructor
        · intro h
          simp [intGeodDFA] at h
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
              simp only [List.replicate_succ, List.cons.injEq] at hk
              exact absurd hk.1.symm intPosSym_ne_intNegSym

private lemma mem_evalFrom_neg_iff (w : List Group.intSymmetricGenSet) :
    intGeodDFA.evalFrom .neg w ∈ intGeodDFA.accept ↔ ∃ k : ℕ, w = List.replicate k intNegSym := by
  induction w with
  | nil =>
      rw [DFA.evalFrom_nil]
      exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by simp [intGeodDFA]⟩
  | cons a w ih =>
      rcases intSym_eq_pos_or_neg a with rfl | rfl
      · have hstep : intGeodDFA.step .neg intPosSym = .dead := by
          change (if intPosSym = intPosSym then IntGeodState.dead else .neg) = .dead
          simp
        rw [DFA.evalFrom_cons, hstep, evalFrom_dead]
        constructor
        · intro h
          simp [intGeodDFA] at h
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
              simp only [List.replicate_succ, List.cons.injEq] at hk
              exact absurd hk.1 intPosSym_ne_intNegSym
      · have hstep : intGeodDFA.step .neg intNegSym = .neg := by
          change (if intNegSym = intPosSym then IntGeodState.dead else .neg) = .neg
          simp [intPosSym_ne_intNegSym.symm]
        rw [DFA.evalFrom_cons, hstep, ih]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by simp [List.replicate_succ]⟩
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
              simp only [List.replicate_succ, List.cons.injEq, true_and] at hk
              exact ⟨k, hk⟩

private lemma intGeodDFA_accepts_eq : intGeodDFA.accepts = intGeodesicLang := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change intGeodDFA.evalFrom .start w ∈ intGeodDFA.accept ↔
    ∃ n : ℤ, w = intGeodesicWord n
  cases w with
  | nil =>
      rw [DFA.evalFrom_nil]
      exact ⟨fun _ ↦ ⟨0, by simp [intGeodesicWord_def]⟩, fun _ ↦ by simp [intGeodDFA]⟩
  | cons a w =>
      rcases intSym_eq_pos_or_neg a with rfl | rfl
      · have hstep : intGeodDFA.step .start intPosSym = .pos := by
          change (if intPosSym = intPosSym then IntGeodState.pos else .neg) = .pos
          simp
        rw [DFA.evalFrom_cons, hstep, mem_evalFrom_pos_iff]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
          have h0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
          rw [intGeodesicWord_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
            Int.natAbs_natCast, List.replicate_succ]
        · rintro ⟨n, hn⟩
          rw [intGeodesicWord_def] at hn
          by_cases hn0 : 0 ≤ n
          · simp only [hn0, ↓reduceIte] at hn
            cases hna : n.natAbs with
            | zero => simp [hna] at hn
            | succ k =>
                rw [hna, List.replicate_succ] at hn
                injection hn with _ hw
                exact ⟨k, hw⟩
          · simp only [hn0, ↓reduceIte] at hn
            cases hna : n.natAbs with
            | zero => simp [hna] at hn
            | succ k =>
                rw [hna, List.replicate_succ] at hn
                injection hn with ha _
                exact absurd ha intPosSym_ne_intNegSym
      · have hstep : intGeodDFA.step .start intNegSym = .neg := by
          change (if intNegSym = intPosSym then IntGeodState.pos else .neg) = .neg
          simp [intPosSym_ne_intNegSym.symm]
        rw [DFA.evalFrom_cons, hstep, mem_evalFrom_neg_iff]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨-((k + 1 : ℕ) : ℤ), ?_⟩
          have h0 : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
          rw [intGeodesicWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
            Int.natAbs_neg, Int.natAbs_natCast, List.replicate_succ]
        · rintro ⟨n, hn⟩
          rw [intGeodesicWord_def] at hn
          by_cases hn0 : 0 ≤ n
          · simp only [hn0, ↓reduceIte] at hn
            cases hna : n.natAbs with
            | zero => simp [hna] at hn
            | succ k =>
                rw [hna, List.replicate_succ] at hn
                injection hn with ha _
                exact absurd ha.symm intPosSym_ne_intNegSym
          · simp only [hn0, ↓reduceIte] at hn
            cases hna : n.natAbs with
            | zero => simp [hna] at hn
            | succ k =>
                rw [hna, List.replicate_succ] at hn
                injection hn with _ hw
                exact ⟨k, hw⟩

private lemma wordEval_replicate_pos (k : ℕ) :
    wordEval Group.intSymmetricGenSet (List.replicate k intPosSym) =
      Multiplicative.ofAdd (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, wordEval_cons, ih]
      change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (k : ℤ) = _
      rw [← ofAdd_add]
      congr 1; omega

private lemma wordEval_replicate_neg (k : ℕ) :
    wordEval Group.intSymmetricGenSet (List.replicate k intNegSym) =
      Multiplicative.ofAdd (-(k : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, wordEval_cons, ih]
      change Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (-(k : ℤ)) = _
      rw [← ofAdd_add]
      congr 1; omega

private lemma wordEval_intGeodesicWord (n : ℤ) :
    wordEval Group.intSymmetricGenSet (intGeodesicWord n) = Multiplicative.ofAdd n := by
  by_cases hn : 0 ≤ n
  · simp only [intGeodesicWord_def, hn, ↓reduceIte, wordEval_replicate_pos]
    congr 1; omega
  · simp only [intGeodesicWord_def, hn, ↓reduceIte, wordEval_replicate_neg]
    congr 1; omega

private lemma int_mulCayley_dist_le (p q : ℤ) :
    ((mulCayley Group.intSymmetricGenSet).dist (Multiplicative.ofAdd p)
      (Multiplicative.ofAdd q) : ℝ) ≤ |(p : ℝ) - (q : ℝ)| := by
  have hwalk : ∃ L : List IntG, L.length ≤ (p - q).natAbs ∧
      (∀ g ∈ L, g ∈ Group.intSymmetricGenSet ∨ g⁻¹ ∈ Group.intSymmetricGenSet) ∧
      L.prod = (Multiplicative.ofAdd p)⁻¹ * Multiplicative.ofAdd q := by
    by_cases h : p ≤ q
    · refine ⟨List.replicate (q - p).natAbs intX, ?_, ?_, ?_⟩
      · simp; omega
      · intro g hg
        rw [List.mem_replicate.mp hg |>.2]
        exact Or.inl (Group.mem_intSymmetricGenSet.mpr (Or.inl rfl))
      · have hprod : (List.replicate (q - p).natAbs intX).prod =
            Multiplicative.ofAdd ((q - p).natAbs : ℤ) := by
          clear h
          induction (q - p).natAbs with
          | zero => simp
          | succ m ih =>
              rw [List.replicate_succ, List.prod_cons, ih]
              change Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (m : ℤ) = _
              rw [← ofAdd_add]; congr 1; omega
        rw [hprod]
        change _ = (Multiplicative.ofAdd p)⁻¹ * Multiplicative.ofAdd q
        rw [← ofAdd_neg, ← ofAdd_add]
        congr 1; omega
    · refine ⟨List.replicate (p - q).natAbs intXInv, ?_, ?_, ?_⟩
      · simp
      · intro g hg
        rw [List.mem_replicate.mp hg |>.2]
        exact Or.inl (Group.mem_intSymmetricGenSet.mpr (Or.inr rfl))
      · have hprod : (List.replicate (p - q).natAbs intXInv).prod =
            Multiplicative.ofAdd (-((p - q).natAbs : ℤ)) := by
          clear h
          induction (p - q).natAbs with
          | zero => simp
          | succ m ih =>
              rw [List.replicate_succ, List.prod_cons, ih]
              change Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd (-(m : ℤ)) = _
              rw [← ofAdd_add]; congr 1; omega
        rw [hprod]
        change _ = (Multiplicative.ofAdd p)⁻¹ * Multiplicative.ofAdd q
        rw [← ofAdd_neg, ← ofAdd_add]
        congr 1; omega
  obtain ⟨w, hwlen⟩ :=
    (SimpleGraph.exists_walk_length_le_mulCayley_iff_mem Group.intSymmetricGenSet).mpr hwalk
  have hdist : (mulCayley Group.intSymmetricGenSet).dist (Multiplicative.ofAdd p)
      (Multiplicative.ofAdd q) ≤ (p - q).natAbs :=
    (SimpleGraph.dist_le w).trans hwlen
  have hdistR : ((mulCayley Group.intSymmetricGenSet).dist (Multiplicative.ofAdd p)
      (Multiplicative.ofAdd q) : ℝ) ≤ ((p - q).natAbs : ℝ) := by
    exact_mod_cast hdist
  have hnat : ((p - q).natAbs : ℝ) = |(p : ℝ) - (q : ℝ)| := by
    rw [← Int.cast_natCast (p - q).natAbs, Int.natCast_natAbs (p - q), Int.cast_abs, Int.cast_sub]
  linarith

private lemma int_mulCayley_adj_or_eq_step (sym : Group.intSymmetricGenSet) (δ : ℤ)
    (hsym : sym.1 = Multiplicative.ofAdd δ) (k : ℤ) :
    (mulCayley Group.intSymmetricGenSet).Adj (Multiplicative.ofAdd k)
      (Multiplicative.ofAdd (k + δ)) ∨
    Multiplicative.ofAdd k = Multiplicative.ofAdd (k + δ) := by
  have h : (Multiplicative.ofAdd k : IntG) * sym.1 = Multiplicative.ofAdd (k + δ) := by
    rw [hsym, ← ofAdd_add]
  rw [← h]
  by_cases hx : sym.1 = 1
  · right; simp [hx]
  · left
    rw [mulCayley_adj]
    refine ⟨fun h1 ↦ hx (mul_left_cancel (h1.symm.trans (mul_one _).symm)), Or.inl ?_⟩
    simp [sym.2]

private lemma cayleyPathFrom_replicate_step (sym : Group.intSymmetricGenSet) (δ : ℤ)
    (hsym : sym.1 = Multiplicative.ofAdd δ) (hδ : |(δ : ℝ)| ≤ 1) :
    ∀ (g₀ : ℤ) (m : ℕ) (s : ℝ),
      ∃ p q : ℤ, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
        ((mulCayley Group.intSymmetricGenSet).Adj (Multiplicative.ofAdd p)
          (Multiplicative.ofAdd q) ∨ Multiplicative.ofAdd p = Multiplicative.ofAdd q) ∧
        |(q : ℝ) - (p : ℝ)| ≤ 1 ∧
        cayleyPathFrom Group.intSymmetricGenSet (Multiplicative.ofAdd g₀)
          (List.replicate m sym) s =
          edgeSegment (mulCayley Group.intSymmetricGenSet)
            (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) r ∧
        (p : ℝ) + r * ((q : ℝ) - (p : ℝ)) = (g₀ : ℝ) + (δ : ℝ) * min (max s 0) m := by
  intro g₀ m
  induction m generalizing g₀ with
  | zero =>
    intro s
    refine ⟨g₀, g₀, 0, le_rfl, zero_le_one, Or.inr rfl, ?_, ?_, ?_⟩
    · simp
    · rw [List.replicate_zero, cayleyPathFrom_nil, edgeSegment_zero]
    · simp
  | succ m ih =>
    intro s
    rw [List.replicate_succ]
    have hmul : (Multiplicative.ofAdd g₀ : IntG) * sym.1 = Multiplicative.ofAdd (g₀ + δ) := by
      rw [hsym, ← ofAdd_add]
    by_cases hs0 : s ≤ 0
    · refine ⟨g₀, g₀, 0, le_rfl, zero_le_one, Or.inr rfl, ?_, ?_, ?_⟩
      · simp
      · rw [cayleyPathFrom_le_zero Group.intSymmetricGenSet (Multiplicative.ofAdd g₀) _ hs0,
          edgeSegment_zero]
      · rw [max_eq_right hs0, min_eq_left (Nat.cast_nonneg _)]
        ring
    · have hs0' : 0 ≤ s := (lt_of_not_ge hs0).le
      by_cases hs1 : s ≤ 1
      · refine ⟨g₀, g₀ + δ, s, hs0', hs1,
          int_mulCayley_adj_or_eq_step sym δ hsym g₀, ?_, ?_, ?_⟩
        · push_cast
          simpa [add_sub_cancel_left] using hδ
        · rw [cayleyPathFrom_cons_of_le_one _ _ _ _ hs1, hmul]
        · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [max_eq_left hs0', min_eq_left (hs1.trans hm1)]
          push_cast
          ring
      · obtain ⟨p, q, r, hr0, hr1, hadj, hqp, hseg, hval⟩ := ih (g₀ + δ) (s - 1)
        refine ⟨p, q, r, hr0, hr1, hadj, hqp, ?_, ?_⟩
        · rw [cayleyPathFrom_cons_of_not_le_one _ _ _ _ hs1, hmul]
          exact hseg
        · have hs1' : 1 ≤ s := (lt_of_not_ge hs1).le
          rw [hval, max_eq_left hs0', max_eq_left (sub_nonneg.mpr hs1')]
          push_cast
          have hmin : min (s - 1) (m : ℝ) + 1 = min s ((m : ℝ) + 1) := by
            by_cases h1 : s - 1 ≤ (m : ℝ)
            · have h2 : s ≤ (m : ℝ) + 1 := by linarith
              rw [min_eq_left h1, min_eq_left h2]
              ring
            · have h1' : (m : ℝ) ≤ s - 1 := (lt_of_not_ge h1).le
              have h2 : (m : ℝ) + 1 ≤ s := by linarith
              rw [min_eq_right h1', min_eq_right h2]
          calc
            ((g₀ : ℝ) + (δ : ℝ)) + (δ : ℝ) * min (s - 1) (m : ℝ)
                = (g₀ : ℝ) + (δ : ℝ) * (min (s - 1) (m : ℝ) + 1) := by ring
            _ = (g₀ : ℝ) + (δ : ℝ) * min s ((m : ℝ) + 1) := by rw [hmin]

private noncomputable def intSignedClamp (n : ℤ) (t : ℝ) : ℝ :=
  if 0 ≤ n then min (max t 0) (n : ℝ) else -min (max t 0) (-(n : ℝ))

private lemma cayleyPathFrom_intGeodesicWord (g₀ n : ℤ) (s : ℝ) :
    ∃ p : ℤ,
      oneComplexDist (mulCayley Group.intSymmetricGenSet)
        (cayleyPathFrom Group.intSymmetricGenSet (Multiplicative.ofAdd g₀)
          (intGeodesicWord n) s)
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p)) ≤ 1 ∧
      |(p : ℝ) - ((g₀ : ℝ) + intSignedClamp n s)| ≤ 1 := by
  have extract : ∀ {p q : ℤ} {r : ℝ}, 0 ≤ r → r ≤ 1 →
      ((mulCayley Group.intSymmetricGenSet).Adj (Multiplicative.ofAdd p)
        (Multiplicative.ofAdd q) ∨ Multiplicative.ofAdd p = Multiplicative.ofAdd q) →
      |(q : ℝ) - (p : ℝ)| ≤ 1 →
      (p : ℝ) + r * ((q : ℝ) - (p : ℝ)) = (g₀ : ℝ) + intSignedClamp n s →
      oneComplexDist (mulCayley Group.intSymmetricGenSet)
        (edgeSegment (mulCayley Group.intSymmetricGenSet)
          (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) r)
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p)) ≤ 1 ∧
      |(p : ℝ) - ((g₀ : ℝ) + intSignedClamp n s)| ≤ 1 := by
    intro p q r hr0 hr1 hadj hqp hval
    refine ⟨?_, ?_⟩
    · have hdist := oneComplexDist_edgeSegment_vertexMap_le (mulCayley Group.intSymmetricGenSet)
        hadj (Multiplicative.ofAdd p) hr0 hr1
      refine hdist.trans ((min_le_left _ _).trans ?_)
      simp [hr1]
    · have hdiff : (p : ℝ) - ((g₀ : ℝ) + intSignedClamp n s) = -(r * ((q : ℝ) - (p : ℝ))) := by
        linarith
      rw [hdiff, abs_neg, abs_mul, abs_of_nonneg hr0]
      nlinarith
  by_cases hn : 0 ≤ n
  · have hsym : intPosSym.1 = Multiplicative.ofAdd (1 : ℤ) := rfl
    obtain ⟨p, q, r, hr0, hr1, hadj, hqp, hseg, hval⟩ :=
      cayleyPathFrom_replicate_step intPosSym 1 hsym (by norm_num) g₀ n.natAbs s
    have hnat : (n.natAbs : ℝ) = (n : ℝ) := by
      rw [← Int.cast_natCast n.natAbs, Int.natAbs_of_nonneg hn]
    have hval' : (p : ℝ) + r * ((q : ℝ) - (p : ℝ)) = (g₀ : ℝ) + intSignedClamp n s := by
      rw [hval, intSignedClamp, ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hnat,
        Int.cast_one, one_mul]
    rw [intGeodesicWord_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h), hseg]
    exact ⟨p, extract hr0 hr1 hadj hqp hval'⟩
  · have hsym : intNegSym.1 = Multiplicative.ofAdd (-1 : ℤ) := rfl
    obtain ⟨p, q, r, hr0, hr1, hadj, hqp, hseg, hval⟩ :=
      cayleyPathFrom_replicate_step intNegSym (-1) hsym (by norm_num) g₀ n.natAbs s
    have hn' : n ≤ 0 := (lt_of_not_ge hn).le
    have hnat : (n.natAbs : ℝ) = -(n : ℝ) := by
      rw [← Int.cast_natCast n.natAbs, Int.ofNat_natAbs_of_nonpos hn', Int.cast_neg]
    have hval' : (p : ℝ) + r * ((q : ℝ) - (p : ℝ)) = (g₀ : ℝ) + intSignedClamp n s := by
      rw [hval, intSignedClamp, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), hnat]
      push_cast
      ring
    rw [intGeodesicWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn), hseg]
    exact ⟨p, extract hr0 hr1 hadj hqp hval'⟩

private lemma abs_max_zero_sub_le (t₁ t₂ : ℝ) :
    |max t₁ 0 - max t₂ 0| ≤ |t₁ - t₂| := by
  rcases le_total t₁ 0 with h1 | h1 <;> rcases le_total t₂ 0 with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] <;>
    rw [abs_le] <;> constructor <;> linarith [neg_abs_le (t₁ - t₂), le_abs_self (t₁ - t₂)]

private lemma abs_min_nonneg_sub_le {s₁ s₂ b₁ b₂ : ℝ} :
    |min s₁ b₁ - min s₂ b₂| ≤ |b₁ - b₂| + |s₁ - s₂| := by
  rw [abs_le]
  rcases le_total s₁ b₁ with h1 | h1 <;> rcases le_total s₂ b₂ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    constructor <;> linarith [neg_abs_le (b₁ - b₂), le_abs_self (b₁ - b₂),
      neg_abs_le (s₁ - s₂), le_abs_self (s₁ - s₂)]

private lemma abs_intSignedClamp_sub_le (n₁ n₂ : ℤ) (t₁ t₂ : ℝ) :
    |intSignedClamp n₁ t₁ - intSignedClamp n₂ t₂| ≤ |(n₁ : ℝ) - (n₂ : ℝ)| + |t₁ - t₂| := by
  set s₁ : ℝ := max t₁ 0
  set s₂ : ℝ := max t₂ 0
  have hs1 : 0 ≤ s₁ := le_max_right t₁ 0
  have hs2 : 0 ≤ s₂ := le_max_right t₂ 0
  have hts : |s₁ - s₂| ≤ |t₁ - t₂| := abs_max_zero_sub_le t₁ t₂
  by_cases hn1 : 0 ≤ n₁ <;> by_cases hn2 : 0 ≤ n₂
  · simp only [intSignedClamp, hn1, hn2, ↓reduceIte]
    exact (abs_min_nonneg_sub_le).trans (by linarith)
  · have hn2' : (n₂ : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hn2).le
    have hn1' : (0 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn1
    simp only [intSignedClamp, hn1, hn2, ↓reduceIte, sub_neg_eq_add]
    have h1 : min s₁ (n₁ : ℝ) ≤ (n₁ : ℝ) := min_le_right _ _
    have h2 : min s₂ (-(n₂ : ℝ)) ≤ -(n₂ : ℝ) := min_le_right _ _
    have hnonneg1 : 0 ≤ min s₁ (n₁ : ℝ) := le_min hs1 hn1'
    have hnonneg2 : 0 ≤ min s₂ (-(n₂ : ℝ)) := le_min hs2 (neg_nonneg.mpr hn2')
    rw [abs_of_nonneg (add_nonneg hnonneg1 hnonneg2)]
    have hdiff : (n₁ : ℝ) - (n₂ : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := le_abs_self _
    linarith [abs_nonneg (t₁ - t₂)]
  · have hn1' : (n₁ : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hn1).le
    have hn2' : (0 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn2
    simp only [intSignedClamp, hn1, hn2, ↓reduceIte]
    have h1 : min s₁ (-(n₁ : ℝ)) ≤ -(n₁ : ℝ) := min_le_right _ _
    have h2 : min s₂ (n₂ : ℝ) ≤ (n₂ : ℝ) := min_le_right _ _
    have hnonneg1 : 0 ≤ min s₁ (-(n₁ : ℝ)) := le_min hs1 (neg_nonneg.mpr hn1')
    have hnonneg2 : 0 ≤ min s₂ (n₂ : ℝ) := le_min hs2 hn2'
    rw [show -min s₁ (-(n₁ : ℝ)) - min s₂ (n₂ : ℝ) =
        -(min s₁ (-(n₁ : ℝ)) + min s₂ (n₂ : ℝ)) by ring,
      abs_neg, abs_of_nonneg (add_nonneg hnonneg1 hnonneg2)]
    have hdiff : (n₂ : ℝ) - (n₁ : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith [abs_nonneg (t₁ - t₂)]
  · simp only [intSignedClamp, hn1, hn2, ↓reduceIte, sub_neg_eq_add]
    rw [show -min s₁ (-(n₁ : ℝ)) + min s₂ (-(n₂ : ℝ)) =
        -(min s₁ (-(n₁ : ℝ)) - min s₂ (-(n₂ : ℝ))) by ring, abs_neg]
    have hmin := abs_min_nonneg_sub_le (s₁ := s₁) (s₂ := s₂) (b₁ := -(n₁ : ℝ)) (b₂ := -(n₂ : ℝ))
    have hneg : |-(n₁ : ℝ) - -(n₂ : ℝ)| = |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rw [show -(n₁ : ℝ) - -(n₂ : ℝ) = -((n₁ : ℝ) - (n₂ : ℝ)) by ring, abs_neg]
    linarith

private lemma optInt_eval_cases (a : Option Group.intSymmetricGenSet) :
    ∃ δ : ℤ, |(δ : ℝ)| ≤ 1 ∧
      wordEval Group.intSymmetricGenSet a.toList = Multiplicative.ofAdd δ := by
  cases a with
  | none => exact ⟨0, by norm_num, by simp⟩
  | some x =>
    rcases intSym_eq_pos_or_neg x with rfl | rfl
    · exact ⟨1, by norm_num, by simp [intPosSym, intX]⟩
    · exact ⟨-1, by norm_num, by simp [intNegSym, intXInv]⟩

private lemma intGeodesicLang_twoSidedFellowTraveler :
    TwoSidedFellowTraveler Group.intSymmetricGenSet intGeodesicLang := by
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  rw [twoSidedFellowTraveler_def]
  refine ⟨9, fun w₁ hw₁ w₂ hw₂ a b heval ↦ ?_⟩
  rcases hw₁ with ⟨n₁, rfl⟩
  rcases hw₂ with ⟨n₂, rfl⟩
  obtain ⟨δa, hδa, ha_eval⟩ := optInt_eval_cases a
  obtain ⟨δb, hδb, hb_eval⟩ := optInt_eval_cases b
  have hn_diff : |(n₁ : ℝ) - (n₂ : ℝ)| ≤ 2 := by
    have hev0 : wordEval Group.intSymmetricGenSet a.toList *
        wordEval Group.intSymmetricGenSet (intGeodesicWord n₁) *
        wordEval Group.intSymmetricGenSet b.toList =
        wordEval Group.intSymmetricGenSet (intGeodesicWord n₂) := by
      simpa [wordEval_append, mul_assoc] using heval
    rw [ha_eval, hb_eval, wordEval_intGeodesicWord, wordEval_intGeodesicWord] at hev0
    change Multiplicative.ofAdd δa * Multiplicative.ofAdd n₁ * Multiplicative.ofAdd δb =
      Multiplicative.ofAdd n₂ at hev0
    rw [← ofAdd_add, ← ofAdd_add] at hev0
    have hadd : δa + n₁ + δb = n₂ := Multiplicative.ofAdd.injective hev0
    have hreal : (δa : ℝ) + (n₁ : ℝ) + (δb : ℝ) = (n₂ : ℝ) := by exact_mod_cast hadd
    rw [abs_le]
    have ha' := abs_le.mp hδa
    have hb' := abs_le.mp hδb
    constructor <;> linarith
  refine uniformPathDist_le _ _ _ (fun t ↦ ?_)
  have hb_dist : oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁ ++ b.toList) t)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t) ≤ 1 := by
    rw [oneComplexDist_comm]
    exact oneComplexDist_cayleyPath_append_option_le_one Group.intSymmetricGenSet
      (a.toList ++ intGeodesicWord n₁) b t
  have haw_dist : oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t)
      (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t) ≤ 8 := by
    by_cases ht1 : t ≤ 1
    · by_cases ht0 : t ≤ 0
      · rw [cayleyPath_le_zero _ _ ht0, cayleyPath_le_zero _ _ ht0, oneComplexDist_self]
        norm_num
      · have ht0' : 0 ≤ t := (lt_of_not_ge ht0).le
        have d1 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
            (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t)
            ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ 1 := by
          have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
            (a.toList ++ intGeodesicWord n₁) t 0
          rw [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
          exact hlip.trans ht1
        have d2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
            (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t)
            ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ 1 := by
          have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
            (intGeodesicWord n₂) t 0
          rw [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
          exact hlip.trans ht1
        rw [oneComplexDist_comm (x := cayleyPath _ (intGeodesicWord n₂) t)] at d2
        have htri := oneComplexDist_triangle _ hconn
          (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t)
          ((mulCayley Group.intSymmetricGenSet).vertexMap 1)
          (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t)
        linarith
    · have ht1' : 1 ≤ t := (lt_of_not_ge ht1).le
      let s₁ : ℝ := if a.isSome then t - 1 else t
      let g₀ : ℤ := if a.isSome then δa else 0
      have hcp1 : cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t =
          cayleyPathFrom Group.intSymmetricGenSet (Multiplicative.ofAdd g₀)
            (intGeodesicWord n₁) s₁ := by
        cases a with
        | none => simp [s₁, g₀, cayleyPath_def]
        | some x =>
          have hlen : ([x].length : ℝ) ≤ t := by simpa using ht1'
          rw [Option.toList_some, cayleyPath_append_of_ge _ [x] (intGeodesicWord n₁) hlen]
          have hfx : wordEval Group.intSymmetricGenSet [x] = Multiplicative.ofAdd δa := by
            simpa using ha_eval
          simp [s₁, g₀, hfx]
      have hts : |s₁ - t| ≤ 1 := by
        by_cases ha : a.isSome <;> simp [s₁, ha]
      have hg₀ : |(g₀ : ℝ)| ≤ 1 := by
        by_cases ha : a.isSome <;> simp [g₀, ha, hδa]
      obtain ⟨p₁, hp1_dist, hp1_coord⟩ := cayleyPathFrom_intGeodesicWord g₀ n₁ s₁
      obtain ⟨p₂, hp2_dist, hp2_coord⟩ := cayleyPathFrom_intGeodesicWord 0 n₂ t
      rw [← hcp1] at hp1_dist
      rw [show Multiplicative.ofAdd (0 : ℤ) = (1 : IntG) from rfl, ← cayleyPath_def] at hp2_dist
      have hv_dist : oneComplexDist (mulCayley Group.intSymmetricGenSet)
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p₁))
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p₂)) ≤ 6 := by
        rw [oneComplexDist_vertexMap]
        refine (int_mulCayley_dist_le p₁ p₂).trans ?_
        have hclamp := abs_intSignedClamp_sub_le n₁ n₂ s₁ t
        have htri_real : |(p₁ : ℝ) - (p₂ : ℝ)| ≤
            |(p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)| +
            |(g₀ : ℝ)| +
            |intSignedClamp n₁ s₁ - intSignedClamp n₂ t| +
            |intSignedClamp n₂ t - (p₂ : ℝ)| := by
          have hsub : (p₁ : ℝ) - (p₂ : ℝ) =
              ((p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)) + (g₀ : ℝ) +
              (intSignedClamp n₁ s₁ - intSignedClamp n₂ t) +
              (intSignedClamp n₂ t - (p₂ : ℝ)) := by ring
          calc |(p₁ : ℝ) - (p₂ : ℝ)|
              ≤ |((p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)) + (g₀ : ℝ) +
                  (intSignedClamp n₁ s₁ - intSignedClamp n₂ t)| +
                |intSignedClamp n₂ t - (p₂ : ℝ)| := by rw [hsub]; exact abs_add_le _ _
            _ ≤ |((p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)) + (g₀ : ℝ)| +
                |intSignedClamp n₁ s₁ - intSignedClamp n₂ t| +
                |intSignedClamp n₂ t - (p₂ : ℝ)| := by
                linarith [abs_add_le ((p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁) + (g₀ : ℝ))
                  (intSignedClamp n₁ s₁ - intSignedClamp n₂ t)]
            _ ≤ |(p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)| + |(g₀ : ℝ)| +
                |intSignedClamp n₁ s₁ - intSignedClamp n₂ t| +
                |intSignedClamp n₂ t - (p₂ : ℝ)| := by
                linarith [abs_add_le ((p₁ : ℝ) - ((g₀ : ℝ) + intSignedClamp n₁ s₁)) (g₀ : ℝ)]
        have hp2' : |intSignedClamp n₂ t - (p₂ : ℝ)| ≤ 1 := by
          rw [abs_sub_comm]
          simpa using hp2_coord
        linarith
      rw [oneComplexDist_comm (x := cayleyPath _ (intGeodesicWord n₂) t)] at hp2_dist
      have htri1 := oneComplexDist_triangle _ hconn
        (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t)
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p₁))
        (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t)
      have htri2 := oneComplexDist_triangle _ hconn
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p₁))
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p₂))
        (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t)
      linarith
  have htri := oneComplexDist_triangle _ hconn
    (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁ ++ b.toList) t)
    (cayleyPath Group.intSymmetricGenSet (a.toList ++ intGeodesicWord n₁) t)
    (cayleyPath Group.intSymmetricGenSet (intGeodesicWord n₂) t)
  linarith

/-- Non-vacuity witness: the geodesic language `{x^n | n ∈ ℤ}` over `Group.intSymmetricGenSet`
in `Multiplicative ℤ` satisfies every hypothesis of `characterizing_biautomatic` and forms a
biautomatic structure. -/
theorem characterizing_biautomatic_int_witness :
    Group.intSymmetricGenSet.Finite ∧
    Subsemigroup.closure Group.intSymmetricGenSet = ⊤ ∧
    (∀ a ∈ Group.intSymmetricGenSet, a⁻¹ ∈ Group.intSymmetricGenSet) ∧
    intGeodesicLang.IsRegular ∧
    FiniteToOne Group.intSymmetricGenSet intGeodesicLang ∧
    (∀ g : Multiplicative ℤ, ∃ w ∈ intGeodesicLang, wordEval Group.intSymmetricGenSet w = g) ∧
    IsBiautomaticStructure Group.intSymmetricGenSet intGeodesicLang := by
  have hAFin : Group.intSymmetricGenSet.Finite := Group.intSymmetricGenSet_finite
  have hA : Subsemigroup.closure Group.intSymmetricGenSet = ⊤ :=
    subsemigroup_closure_intSymmetricGenSet_eq_top
  have hinv : ∀ a ∈ Group.intSymmetricGenSet, a⁻¹ ∈ Group.intSymmetricGenSet :=
    intSymmetricGenSet_inv_closed
  have hreg : intGeodesicLang.IsRegular := by
    rw [Language.isRegular_iff]
    exact ⟨IntGeodState, inferInstance, intGeodDFA, intGeodDFA_accepts_eq⟩
  have hfin : FiniteToOne Group.intSymmetricGenSet intGeodesicLang := by
    rw [finiteToOne_def]
    intro g
    refine (Set.finite_singleton (intGeodesicWord (Multiplicative.toAdd g))).subset ?_
    rintro w ⟨⟨n, rfl⟩, heval⟩
    rw [wordEval_intGeodesicWord] at heval
    have hn : n = Multiplicative.toAdd g := by
      have := congrArg Multiplicative.toAdd heval
      simpa using this
    simp [hn]
  have honto : ∀ g : Multiplicative ℤ,
      ∃ w ∈ intGeodesicLang, wordEval Group.intSymmetricGenSet w = g := by
    intro g
    refine ⟨intGeodesicWord (Multiplicative.toAdd g), ⟨_, rfl⟩, ?_⟩
    rw [wordEval_intGeodesicWord, ofAdd_toAdd]
  refine ⟨hAFin, hA, hinv, hreg, hfin, honto, ?_⟩
  exact (characterizing_biautomatic hAFin hA hinv hreg hfin honto).mpr
    intGeodesicLang_twoSidedFellowTraveler

end NonVacuityWitness

end Papers.arxiv_2105_07509

end
