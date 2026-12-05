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

public import Papers.arxiv_2111_15420.BlockAutomaton
public import Papers.arxiv_2111_15420.RationalRelationUndecidable

/-!
# Explicit `BlockAutomaton`s for Lisovik's PCP relations `L₃, L₄, L₅` and `L_u`

This module constructs ε-free single-symbol `BlockAutomaton`s recognizing Lisovik's rational
relations `L₃(U)`, `L₄(U)`, `L₅(U)`, and `L_u = L₃(U) ∪ L₄(U) ∪ L₅(U)` (`main.tex:231-255`),
proving their validity for compilation into `Z`-transducers (`main.tex:479-486`), their exact
relation equality with `langOfWords U`, and their primitive recursiveness.

## Main definitions

- `Papers.arxiv_2111_15420.baL3`, `baL4`, `baMbm`, `baL5`, `baOfWords`: ε-free
  `BlockAutomaton` constructions for `L₃`, `L₄`, `M_{β μ}`, `L₅`, and `L_u`.

## Main results

- `Papers.arxiv_2111_15420.isValid_baOfWords`: validity bound for compiling `baOfWords U`.
- `Papers.arxiv_2111_15420.relation_baOfWords`: `(baOfWords U).relation = langOfWords U`.
- `Papers.arxiv_2111_15420.primrec_baOfWords`: `baOfWords` is primitive recursive.
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Explicit `BlockAutomaton` constructions for `L₃, L₄, L₅` and `L_u` -/

/-- `BlockAutomaton` for `L₃(U)` (`main.tex:235`). -/
def baL3 (U : List (List Bool)) : BlockAutomaton where
  numStates := 3
  init := 0
  accept := [1, 2]
  edges :=
    (List.range U.length).map (fun α => (0, idxSym α, (U.getD α []).length + 1, 0)) ++
    ((List.range U.length).flatMap fun β =>
      (List.range (U.getD β []).length).map fun j0 => (0, idxSym β, j0 + 1, 1)) ++
    (List.range U.length).map (fun α => (1, idxSym α, 1, 1)) ++
    [(1, 0, 1, 2), (1, 1, 1, 2), (2, 0, 1, 2), (2, 1, 1, 2)]

/-- `BlockAutomaton` for `L₄(U)` (`main.tex:236-237`). -/
def baL4 (U : List (List Bool)) : BlockAutomaton where
  numStates := 3
  init := 0
  accept := [2]
  edges :=
    (List.range U.length).map (fun α => (0, idxSym α, (U.getD α []).length + 1, 0)) ++
    [(0, 0, 1, 1), (0, 1, 1, 1), (0, 0, 2, 2), (0, 1, 2, 2),
     (1, 0, 1, 1), (1, 1, 1, 1), (1, 0, 2, 2), (1, 1, 2, 2),
     (2, 0, 2, 2), (2, 1, 2, 2)]

/-- `BlockAutomaton` for `M_{β μ}(U)` with `μ ≠ []` (`main.tex:245-246`). -/
def baMbm (U : List (List Bool)) (β : ℕ) (μ : List Bool) : BlockAutomaton where
  numStates := 3 + μ.length
  init := 0
  accept := [2 + μ.length]
  edges :=
    (List.range U.length).map (fun α => (0, idxSym α, (U.getD α []).length + 1, 0)) ++
    [(0, idxSym β, 1, 1)] ++
    (List.range U.length).map (fun α => (1, idxSym α, 1, 1)) ++
    [(1, 0, 1, 2), (1, 1, 1, 2), (1, encodeBit (μ.getD 0 false), 2, 3),
     (2, 0, 1, 2), (2, 1, 1, 2), (2, encodeBit (μ.getD 0 false), 2, 3)] ++
    (List.range (μ.length - 1)).map (fun t =>
      (3 + t, encodeBit (μ.getD (t + 1) false), 2, 4 + t)) ++
    [(2 + μ.length, 0, 2, 2 + μ.length), (2 + μ.length, 1, 2, 2 + μ.length)]

/-- `BlockAutomaton` for `L₅(U)` (`main.tex:243`). -/
def baL5 (U : List (List Bool)) : BlockAutomaton :=
  BlockAutomaton.unionList <|
    (List.range U.length).flatMap fun β =>
      (mismatchWords (U.getD β [])).map fun μ => baMbm U β μ

/-- `BlockAutomaton` for `L_u = L₃ ∪ L₄ ∪ L₅` (`main.tex:250`). -/
def baOfWords (U : List (List Bool)) : BlockAutomaton :=
  ((baL3 U).union (baL4 U)).union (baL5 U)

/-! ### Validity of `baL3`, `baL4`, `baMbm`, `baL5`, and `baOfWords` -/

private theorem isValid_baL3 {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    (baL3 U).IsValid k stride := by
  rw [BlockAutomaton.isValid_iff]
  dsimp only [baL3]
  refine ⟨by decide, fun q hq => by simp at hq; omega, ?_⟩
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨α, hα, rfl⟩ | ⟨β, hβ, j0, hj0, rfl⟩) | ⟨α, hα, rfl⟩) |
      (rfl | rfl | rfl | rfl)
  · have hlen : (U.getD α []).length < k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα]
      exact hU _ (List.getElem_mem hα)
    dsimp only [baL3]; rw [idxSym_eq]; exact ⟨by decide, by decide, by omega, by omega⟩
  · have hlen : (U.getD β []).length < k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hβ]
      exact hU _ (List.getElem_mem hβ)
    dsimp only [baL3]; rw [idxSym_eq]; exact ⟨by decide, by decide, by omega, by omega⟩
  · dsimp only [baL3]; rw [idxSym_eq]; exact ⟨by decide, by decide, by omega, by omega⟩
  all_goals dsimp only [baL3]; exact ⟨by decide, by decide, by omega, by omega⟩

private theorem isValid_baL4 {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    (baL4 U).IsValid k stride := by
  rw [BlockAutomaton.isValid_iff]
  dsimp only [baL4]
  refine ⟨by decide, fun q hq => by simp at hq; omega, ?_⟩
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨α, hα, rfl⟩ |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · have hlen : (U.getD α []).length < k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα]
      exact hU _ (List.getElem_mem hα)
    dsimp only [baL4]; rw [idxSym_eq]; exact ⟨by decide, by decide, by omega, by omega⟩
  all_goals dsimp only [baL4]; exact ⟨by decide, by decide, by omega, by omega⟩

private theorem isValid_baMbm {k stride β : ℕ} {U : List (List Bool)} {μ : List Bool}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride)
    (hβ : β < U.length) (hμ : 0 < μ.length) :
    (baMbm U β μ).IsValid k stride := by
  rw [BlockAutomaton.isValid_iff]
  dsimp only [baMbm]
  refine ⟨by omega, fun q hq => by simp at hq; omega, ?_⟩
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ((((⟨α, hα, rfl⟩ | rfl) | ⟨α, hα, rfl⟩) |
      (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨t, ht, rfl⟩) | (rfl | rfl)
  · have hlen : (U.getD α []).length < k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα]
      exact hU _ (List.getElem_mem hα)
    dsimp only [baMbm]; rw [idxSym_eq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; rw [idxSym_eq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; rw [idxSym_eq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · have hb : encodeBit (μ.getD 0 false) < 2 := by cases μ.getD 0 false <;> simp
    dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · have hb : encodeBit (μ.getD 0 false) < 2 := by cases μ.getD 0 false <;> simp
    dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · have hb : encodeBit (μ.getD (t + 1) false) < 2 := by cases μ.getD (t + 1) false <;> simp
    dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩
  · dsimp only [baMbm]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem mismatch_length_pos {u μ : List Bool} (h : μ ∈ mismatchWords u) :
    0 < μ.length := by
  rw [mem_mismatchWords_iff] at h
  by_contra h0
  have hlen0 : μ.length = 0 := by omega
  have hμnil : μ = [] := List.eq_nil_of_length_eq_zero hlen0
  have hunil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact h.2 (hμnil.trans hunil.symm)

private theorem isValid_baL5_mem {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    ∀ A ∈ (List.range U.length).flatMap (fun β =>
      (mismatchWords (U.getD β [])).map fun μ => baMbm U β μ), A.IsValid k stride := by
  intro A hA
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hA
  rcases hA with ⟨β, hβ, μ, hμ, rfl⟩
  exact isValid_baMbm hk hU hstride hβ (mismatch_length_pos hμ)

/-- `baOfWords U` is valid for compilation whenever all words of `U` have length `< k` and
`k + U.length + 3 ≤ stride`. -/
theorem isValid_baOfWords {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    (baOfWords U).IsValid k stride :=
  BlockAutomaton.isValid_union
    (BlockAutomaton.isValid_union (isValid_baL3 hk hU hstride) (isValid_baL4 hk hU hstride))
    (BlockAutomaton.isValid_unionList (isValid_baL5_mem hk hU hstride))

/-! ### Shared run-builder helpers -/

private theorem run_loop_pre {A : BlockAutomaton} {U : List (List Bool)} {q : ℕ}
    (hedge : ∀ α < U.length, (q, idxSym α, (U.getD α []).length + 1, q) ∈ A.edges) :
    ∀ pre : List ℕ, (∀ α ∈ pre, α < U.length) →
      A.Run q (pre.map idxSym) (sumWordLen U pre + pre.length) q
  | [], _ => by simpa using BlockAutomaton.Run.nil (A := A) q
  | α :: pre, hpre => by
    have hα : α < U.length := hpre α List.mem_cons_self
    have hrest := run_loop_pre hedge pre (fun γ hγ => hpre γ (List.mem_cons_of_mem _ hγ))
    have hstep := BlockAutomaton.Run.cons (hedge α hα) hrest
    have hlen : (U.getD α []).length + 1 + (sumWordLen U pre + pre.length) =
        sumWordLen U (α :: pre) + (α :: pre).length := by
      simp only [sumWordLen_cons, List.length_cons]; omega
    rw [hlen] at hstep
    exact hstep

private theorem run_loop_idx1 {A : BlockAutomaton} {n q : ℕ}
    (hedge : ∀ α < n, (q, idxSym α, 1, q) ∈ A.edges) :
    ∀ suf : List ℕ, (∀ α ∈ suf, α < n) → A.Run q (suf.map idxSym) suf.length q
  | [], _ => BlockAutomaton.Run.nil q
  | α :: suf, hsuf => by
    have hα : α < n := hsuf α List.mem_cons_self
    have hrest := run_loop_idx1 hedge suf (fun γ hγ => hsuf γ (List.mem_cons_of_mem _ hγ))
    simpa [Nat.add_comm] using BlockAutomaton.Run.cons (hedge α hα) hrest

private theorem run_loop_bits {A : BlockAutomaton} {q c : ℕ}
    (h0 : (q, 0, c, q) ∈ A.edges) (h1 : (q, 1, c, q) ∈ A.edges) :
    ∀ v : List Bool, A.Run q (encodeWord v) (c * v.length) q
  | [] => by simpa using BlockAutomaton.Run.nil (A := A) q
  | b :: v => by
    have he : (q, encodeBit b, c, q) ∈ A.edges := by cases b <;> simpa
    have hstep := BlockAutomaton.Run.cons he (run_loop_bits h0 h1 v)
    have hlen : c + c * v.length = c * (b :: v).length := by
      simp only [List.length_cons, Nat.mul_succ, Nat.add_comm]
    rw [hlen] at hstep
    simpa only [encodeWord_cons] using hstep

/-! ### Exact equivalence of `baL3`, `baL4`, `baMbm`, `baL5`, and `baOfWords` -/

private theorem baL3_run_from_2 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL3 U).Run q₁ w m q₂) (hq : q₁ = 2) :
    q₂ = 2 ∧ ∃ v : List Bool, w = encodeWord v ∧ m = v.length := by
  induction h with
  | nil _ => exact ⟨hq, [], by simp, rfl⟩
  | cons he _ ih =>
    subst hq
    simp only [baL3, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((⟨_, -, h⟩ | ⟨_, -, _, -, h⟩) | ⟨_, -, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ih rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨rfl, false :: v, by simp, by simp [Nat.add_comm]⟩
    · rcases ih rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨rfl, true :: v, by simp, by simp [Nat.add_comm]⟩

private theorem baL3_run_from_1 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL3 U).Run q₁ w m q₂) (hq : q₁ = 1) :
    (q₂ = 1 ∨ q₂ = 2) ∧
    ∃ (suf : List ℕ) (v : List Bool), (∀ α ∈ suf, α < U.length) ∧
      w = suf.map idxSym ++ encodeWord v ∧ m = suf.length + v.length := by
  induction h with
  | nil _ => exact ⟨Or.inl hq, [], [], by simp, by simp, rfl⟩
  | cons he hrest ih =>
    subst hq
    simp only [baL3, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((⟨_, -, h⟩ | ⟨_, -, _, -, h⟩) | ⟨α, hα, -, rfl, rfl, rfl⟩) |
        (⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · rcases ih rfl with ⟨hq2, suf, v, hsuf, rfl, rfl⟩
      refine ⟨hq2, α :: suf, v, ?_, by simp, by simp; omega⟩
      intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'; exacts [hα, hsuf γ hγ']
    · rcases baL3_run_from_2 hrest rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨Or.inr rfl, [], false :: v, by simp, by simp, by simp [Nat.add_comm]⟩
    · rcases baL3_run_from_2 hrest rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨Or.inr rfl, [], true :: v, by simp, by simp, by simp [Nat.add_comm]⟩
    · omega
    · omega

private theorem baL3_run_from_0 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL3 U).Run q₁ w m q₂) (hq : q₁ = 0) (hq2 : q₂ ∈ (baL3 U).accept) :
    ∃ (pre suf : List ℕ) (β j : ℕ) (v : List Bool),
      (∀ α ∈ pre, α < U.length) ∧ β < U.length ∧ 1 ≤ j ∧ j ≤ (U.getD β []).length ∧
      (∀ α ∈ suf, α < U.length) ∧
      w = (pre ++ β :: suf).map idxSym ++ encodeWord v ∧
      m = sumWordLen U pre + pre.length + j + suf.length + v.length := by
  induction h with
  | nil _ => subst hq; simp [baL3] at hq2
  | cons he hrest ih =>
    subst hq
    simp only [baL3, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((⟨α, hα, -, rfl, rfl, rfl⟩ | ⟨β, hβ, j0, hj0, -, rfl, rfl, rfl⟩) | ⟨_, -, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · rcases ih rfl hq2 with ⟨pre, suf, β, j, v, hpre, hβ, hj1, hj2, hsuf, rfl, rfl⟩
      refine ⟨α :: pre, suf, β, j, v, ?_, hβ, hj1, hj2, hsuf, by simp, ?_⟩
      · intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'; exacts [hα, hpre γ hγ']
      · simp only [sumWordLen_cons, List.length_cons]; omega
    · rcases baL3_run_from_1 hrest rfl with ⟨-, suf, v, hsuf, rfl, rfl⟩
      refine ⟨[], suf, β, j0 + 1, v, by simp, hβ, by omega, by omega, hsuf, by simp, ?_⟩
      simp only [sumWordLen_nil, List.length_nil]; omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem relation_baL3 (U : List (List Bool)) :
    (baL3 U).relation = (ftL3 U).relation := by
  ext ⟨w, y⟩
  rw [BlockAutomaton.mem_relation_iff, mem_ftL3_iff]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    rcases baL3_run_from_0 hrun rfl hqf with
      ⟨pre, suf, β, j, v, hpre, hβ, hj1, hj2, hsuf, rfl, hm⟩
    exact ⟨pre, suf, β, j, v, hpre, hβ, hj1, hj2, hsuf, rfl,
      (eq_cPow_length_public y).trans (congrArg cPow hm)⟩
  · rintro ⟨pre, suf, β, j, v, hpre, hβ, hj1, hj2, hsuf, rfl, rfl⟩
    simp only [length_cPow]
    have hPre := run_loop_pre (A := baL3 U) (U := U) (q := 0) (fun α hα => by
      simp only [baL3, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; exact ⟨α, hα, rfl⟩) pre hpre
    have hMid : (baL3 U).Run 0 [idxSym β] j 1 := by
      have he : (0, idxSym β, j, 1) ∈ (baL3 U).edges := by
        simp only [baL3, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        left; left; right
        exact ⟨β, hβ, j - 1, by omega, by simp [show j - 1 + 1 = j by omega]⟩
      simpa using BlockAutomaton.Run.cons he (BlockAutomaton.Run.nil 1)
    have hSuf := run_loop_idx1 (A := baL3 U) (n := U.length) (q := 1) (fun α hα => by
      simp only [baL3, List.mem_append, List.mem_map, List.mem_range]
      left; right; exact ⟨α, hα, rfl⟩) suf hsuf
    have hV : ∃ qf, (qf = 1 ∨ qf = 2) ∧ (baL3 U).Run 1 (encodeWord v) v.length qf := by
      cases v with
      | nil => exact ⟨1, Or.inl rfl, by simpa using BlockAutomaton.Run.nil (A := baL3 U) 1⟩
      | cons b v' =>
        have h0 : (1, encodeBit b, 1, 2) ∈ (baL3 U).edges := by cases b <;> simp [baL3]
        have h2 := run_loop_bits (A := baL3 U) (q := 2) (c := 1)
          (by simp [baL3]) (by simp [baL3]) v'
        refine ⟨2, Or.inr rfl, ?_⟩
        simpa [Nat.add_comm] using BlockAutomaton.Run.cons h0 h2
    rcases hV with ⟨qf, hqf, hrunV⟩
    refine ⟨qf, by simp [baL3, hqf], ?_⟩
    simpa [baL3, List.append_assoc, Nat.add_assoc] using
      ((hPre.append hMid).append hSuf).append hrunV

private theorem baL4_run_from_2 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL4 U).Run q₁ w m q₂) (hq : q₁ = 2) :
    q₂ = 2 ∧ ∃ v : List Bool, w = encodeWord v ∧ m = 2 * v.length := by
  induction h with
  | nil _ => exact ⟨hq, [], by simp, rfl⟩
  | cons he _ ih =>
    subst hq
    simp only [baL4, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨_, -, h⟩ |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ih rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨rfl, false :: v, by simp, by simp; omega⟩
    · rcases ih rfl with ⟨rfl, v, rfl, rfl⟩
      exact ⟨rfl, true :: v, by simp, by simp; omega⟩

private theorem baL4_run_from_1 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL4 U).Run q₁ w m q₂) (hq : q₁ = 1) (hq2 : q₂ = 2) :
    ∃ x z : List Bool, z ≠ [] ∧ w = encodeWord (x ++ z) ∧ m = x.length + 2 * z.length := by
  induction h with
  | nil _ => omega
  | cons he hrest ih =>
    subst hq
    simp only [baL4, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨_, -, h⟩ |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
        ⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ih rfl hq2 with ⟨x, z, hz, rfl, rfl⟩
      exact ⟨false :: x, z, hz, by simp, by simp; omega⟩
    · rcases ih rfl hq2 with ⟨x, z, hz, rfl, rfl⟩
      exact ⟨true :: x, z, hz, by simp, by simp; omega⟩
    · rcases baL4_run_from_2 hrest rfl with ⟨-, z, rfl, rfl⟩
      exact ⟨[], false :: z, List.cons_ne_nil _ _, by simp, by simp; omega⟩
    · rcases baL4_run_from_2 hrest rfl with ⟨-, z, rfl, rfl⟩
      exact ⟨[], true :: z, List.cons_ne_nil _ _, by simp, by simp; omega⟩
    · omega
    · omega

private theorem baL4_run_from_0 {U : List (List Bool)} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baL4 U).Run q₁ w m q₂) (hq : q₁ = 0) (hq2 : q₂ = 2) :
    ∃ (idxs : List ℕ) (x z : List Bool), (∀ α ∈ idxs, α < U.length) ∧ z ≠ [] ∧
      w = idxs.map idxSym ++ encodeWord (x ++ z) ∧
      m = sumWordLen U idxs + idxs.length + x.length + 2 * z.length := by
  induction h with
  | nil _ => omega
  | cons he hrest ih =>
    subst hq
    simp only [baL4, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨α, hα, -, rfl, rfl, rfl⟩ |
        (⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · rcases ih rfl hq2 with ⟨idxs, x, z, hlt, hz, rfl, rfl⟩
      refine ⟨α :: idxs, x, z, ?_, hz, by simp,
        by simp only [sumWordLen_cons, List.length_cons]; omega⟩
      intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'; exacts [hα, hlt γ hγ']
    · rcases baL4_run_from_1 hrest rfl hq2 with ⟨x, z, hz, rfl, rfl⟩
      exact ⟨[], false :: x, z, by simp, hz, by simp, by simp only [sumWordLen_nil]; simp; omega⟩
    · rcases baL4_run_from_1 hrest rfl hq2 with ⟨x, z, hz, rfl, rfl⟩
      exact ⟨[], true :: x, z, by simp, hz, by simp, by simp only [sumWordLen_nil]; simp; omega⟩
    · rcases baL4_run_from_2 hrest rfl with ⟨-, z, rfl, rfl⟩
      exact ⟨[], [], false :: z, by simp, List.cons_ne_nil _ _, by simp,
        by simp only [sumWordLen_nil]; simp; omega⟩
    · rcases baL4_run_from_2 hrest rfl with ⟨-, z, rfl, rfl⟩
      exact ⟨[], [], true :: z, by simp, List.cons_ne_nil _ _, by simp,
        by simp only [sumWordLen_nil]; simp; omega⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem relation_baL4 (U : List (List Bool)) :
    (baL4 U).relation = (ftL4 U).relation := by
  ext ⟨w, y⟩
  rw [BlockAutomaton.mem_relation_iff, mem_ftL4_iff]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    simp only [baL4, List.mem_singleton] at hqf
    rcases baL4_run_from_0 hrun rfl hqf with ⟨idxs, x, z, hlt, hz, rfl, hm⟩
    exact ⟨idxs, x, z, hlt, hz, rfl, (eq_cPow_length_public y).trans (congrArg cPow hm)⟩
  · rintro ⟨idxs, x, z, hlt, hz, rfl, rfl⟩
    simp only [length_cPow]
    have hPre := run_loop_pre (A := baL4 U) (U := U) (q := 0) (fun α hα => by
      simp only [baL4, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨α, hα, rfl⟩) idxs hlt
    have hX : ∃ q, (q = 0 ∨ q = 1) ∧ (baL4 U).Run 0 (encodeWord x) x.length q := by
      cases x with
      | nil => exact ⟨0, Or.inl rfl, by simpa using BlockAutomaton.Run.nil (A := baL4 U) 0⟩
      | cons b x' =>
        have he : (0, encodeBit b, 1, 1) ∈ (baL4 U).edges := by cases b <;> simp [baL4]
        have h1 := run_loop_bits (A := baL4 U) (q := 1) (c := 1)
          (by simp [baL4]) (by simp [baL4]) x'
        refine ⟨1, Or.inr rfl, ?_⟩
        simpa [Nat.add_comm] using BlockAutomaton.Run.cons he h1
    rcases hX with ⟨q, hq, hrunX⟩
    rcases List.exists_cons_of_ne_nil hz with ⟨b, z', rfl⟩
    have heZ : (q, encodeBit b, 2, 2) ∈ (baL4 U).edges := by
      rcases hq with rfl | rfl <;> cases b <;> simp [baL4]
    have hZtail := run_loop_bits (A := baL4 U) (q := 2) (c := 2)
      (by simp [baL4]) (by simp [baL4]) z'
    have hrunZ : (baL4 U).Run q (encodeWord (b :: z')) (2 * (b :: z').length) 2 := by
      have hs := BlockAutomaton.Run.cons heZ hZtail
      have hlen : 2 + 2 * z'.length = 2 * (b :: z').length := by
        simp only [List.length_cons]; omega
      rw [hlen] at hs
      simpa only [encodeWord_cons] using hs
    refine ⟨2, by simp [baL4], ?_⟩
    simpa [baL4, List.append_assoc, Nat.add_assoc] using (hPre.append hrunX).append hrunZ

private theorem baMbm_run_from_end {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baMbm U β μ).Run q₁ w m q₂) (hq : q₁ = 2 + μ.length) :
    q₂ = 2 + μ.length ∧ ∃ γ₂ : List Bool, w = encodeWord γ₂ ∧ m = 2 * γ₂.length := by
  induction h with
  | nil _ => exact ⟨hq, [], by simp, rfl⟩
  | cons he _ ih =>
    subst hq
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((((⟨_, -, h⟩ | ⟨h, -⟩) | ⟨_, -, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)) | ⟨t, ht, h⟩) |
        (⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ih rfl with ⟨rfl, γ₂, rfl, rfl⟩
      exact ⟨rfl, false :: γ₂, by simp, by simp; omega⟩
    · rcases ih rfl with ⟨rfl, γ₂, rfl, rfl⟩
      exact ⟨rfl, true :: γ₂, by simp, by simp; omega⟩

private theorem baMbm_run_chain {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) :
    ∀ (t : ℕ), t ≤ μ.length - 1 → ∀ (w : List ℕ) (m : ℕ),
      (baMbm U β μ).Run (3 + t) w m (2 + μ.length) →
      ∃ γ₂ : List Bool,
        w = encodeWord (μ.drop (t + 1) ++ γ₂) ∧
        m = 2 * (μ.length - (t + 1)) + 2 * γ₂.length := by
  intro t ht w m hrun
  generalize hd : μ.length - 1 - t = d
  induction d generalizing t w m with
  | zero =>
    have hteq : 3 + t = 2 + μ.length := by omega
    rcases baMbm_run_from_end hμ hrun hteq with ⟨-, γ₂, rfl, rfl⟩
    have hdrop : μ.drop (t + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
    exact ⟨γ₂, by simp [hdrop], by omega⟩
  | succ d ih =>
    have htlt : t < μ.length - 1 := by omega
    generalize hq : 3 + t = q0 at hrun
    cases hrun with
    | nil => omega
    | cons he hrest =>
      subst hq
      simp only [baMbm, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, Prod.mk.injEq] at he
      rcases he with ((((⟨_, -, h⟩ | ⟨h, -⟩) | ⟨_, -, h⟩) |
          (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)) | ⟨t', ht', h⟩) |
          (⟨h, -⟩ | ⟨h, -⟩)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h with ⟨hteq, rfl, rfl, rfl⟩
        have hteq' : t = t' := by omega
        subst hteq'
        rw [show 4 + t = 3 + (t + 1) by omega] at hrest
        rcases ih (t + 1) (by omega) _ _ hrest (by omega) with ⟨γ₂, rfl, rfl⟩
        have hdrop : μ.drop (t + 1) = μ.getD (t + 1) false :: μ.drop (t + 2) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [List.getD_eq_getElem?_getD, show t + 1 < μ.length by omega]
        refine ⟨γ₂, ?_, by omega⟩
        simp [hdrop]
      · omega
      · omega

private theorem baMbm_run_from_2 {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baMbm U β μ).Run q₁ w m q₂) (hq : q₁ = 2) (hq2 : q₂ = 2 + μ.length) :
    ∃ γ₁ γ₂ : List Bool,
      w = encodeWord (γ₁ ++ μ ++ γ₂) ∧ m = γ₁.length + 2 * μ.length + 2 * γ₂.length := by
  induction h with
  | nil _ => omega
  | cons he hrest ih =>
    subst hq
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((((⟨_, -, h⟩ | ⟨h, -⟩) | ⟨_, -, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
        ⟨-, rfl, rfl, rfl⟩)) | ⟨t, ht, h⟩) | (⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases ih rfl hq2 with ⟨γ₁, γ₂, rfl, rfl⟩
      exact ⟨false :: γ₁, γ₂, by simp, by simp; omega⟩
    · rcases ih rfl hq2 with ⟨γ₁, γ₂, rfl, rfl⟩
      exact ⟨true :: γ₁, γ₂, by simp, by simp; omega⟩
    · subst hq2
      rcases baMbm_run_chain hμ 0 (Nat.zero_le _) _ _ hrest with ⟨γ₂, rfl, rfl⟩
      have hμcons : μ = μ.getD 0 false :: μ.drop 1 := by
        cases μ with
        | nil => simp at hμ
        | cons b bs => rfl
      refine ⟨[], γ₂, ?_, by simp; omega⟩
      conv_rhs => rw [hμcons]
      simp
    · omega
    · omega
    · omega

private theorem baMbm_run_from_1 {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baMbm U β μ).Run q₁ w m q₂) (hq : q₁ = 1) (hq2 : q₂ = 2 + μ.length) :
    ∃ (suf : List ℕ) (γ₁ γ₂ : List Bool), (∀ α ∈ suf, α < U.length) ∧
      w = suf.map idxSym ++ encodeWord (γ₁ ++ μ ++ γ₂) ∧
      m = suf.length + γ₁.length + 2 * μ.length + 2 * γ₂.length := by
  induction h with
  | nil _ => omega
  | cons he hrest ih =>
    subst hq
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((((⟨_, -, h⟩ | ⟨h, -⟩) | ⟨α, hα, -, rfl, rfl, rfl⟩) |
        (⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
        ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)) | ⟨t, ht, h⟩) | (⟨h, -⟩ | ⟨h, -⟩)
    · omega
    · omega
    · rcases ih rfl hq2 with ⟨suf, γ₁, γ₂, hsuf, rfl, rfl⟩
      refine ⟨α :: suf, γ₁, γ₂, ?_, by simp, by simp; omega⟩
      intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'; exacts [hα, hsuf γ hγ']
    · rcases baMbm_run_from_2 hμ hrest rfl hq2 with ⟨γ₁, γ₂, rfl, rfl⟩
      exact ⟨[], false :: γ₁, γ₂, by simp, by simp, by simp; omega⟩
    · rcases baMbm_run_from_2 hμ hrest rfl hq2 with ⟨γ₁, γ₂, rfl, rfl⟩
      exact ⟨[], true :: γ₁, γ₂, by simp, by simp, by simp; omega⟩
    · subst hq2
      rcases baMbm_run_chain hμ 0 (Nat.zero_le _) _ _ hrest with ⟨γ₂, rfl, rfl⟩
      have hμcons : μ = μ.getD 0 false :: μ.drop 1 := by
        cases μ with
        | nil => simp at hμ
        | cons b bs => rfl
      refine ⟨[], [], γ₂, by simp, ?_, by simp; omega⟩
      conv_rhs => rw [hμcons]
      simp
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem baMbm_run_from_0 {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) {q₁ q₂ m : ℕ} {w : List ℕ}
    (h : (baMbm U β μ).Run q₁ w m q₂) (hq : q₁ = 0) (hq2 : q₂ = 2 + μ.length) :
    ∃ (pre suf : List ℕ) (γ₁ γ₂ : List Bool),
      (∀ α ∈ pre, α < U.length) ∧ (∀ α ∈ suf, α < U.length) ∧
      w = (pre ++ β :: suf).map idxSym ++ encodeWord (γ₁ ++ μ ++ γ₂) ∧
      m = sumWordLen U pre + pre.length + 1 + suf.length + γ₁.length +
        2 * μ.length + 2 * γ₂.length := by
  induction h with
  | nil _ => omega
  | cons he hrest ih =>
    subst hq
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ((((⟨α, hα, -, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩) | ⟨_, -, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)) | ⟨t, ht, h⟩) |
        (⟨h, -⟩ | ⟨h, -⟩)
    · rcases ih rfl hq2 with ⟨pre, suf, γ₁, γ₂, hpre, hsuf, rfl, rfl⟩
      refine ⟨α :: pre, suf, γ₁, γ₂, ?_, hsuf, by simp,
        by simp only [sumWordLen_cons, List.length_cons]; omega⟩
      intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hγ'; exacts [hα, hpre γ hγ']
    · rcases baMbm_run_from_1 hμ hrest rfl hq2 with ⟨suf, γ₁, γ₂, hsuf, rfl, rfl⟩
      exact ⟨[], suf, γ₁, γ₂, by simp, hsuf, by simp, by simp only [sumWordLen_nil]; simp; omega⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem baMbm_build_run {U : List (List Bool)} {β : ℕ} {μ : List Bool}
    (hμ : 0 < μ.length) {pre suf : List ℕ} {γ₁ γ₂ : List Bool}
    (hpre : ∀ α ∈ pre, α < U.length) (hsuf : ∀ α ∈ suf, α < U.length) :
    (baMbm U β μ).Run 0
      ((pre ++ β :: suf).map idxSym ++ encodeWord (γ₁ ++ μ ++ γ₂))
      (sumWordLen U pre + pre.length + 1 + suf.length + γ₁.length +
        2 * μ.length + 2 * γ₂.length)
      (2 + μ.length) := by
  have hPre := run_loop_pre (A := baMbm U β μ) (U := U) (q := 0) (fun α hα => by
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; left; left; exact ⟨α, hα, rfl⟩) pre hpre
  have hβrun : (baMbm U β μ).Run 0 [idxSym β] 1 1 :=
    BlockAutomaton.Run.cons (by simp [baMbm]) (BlockAutomaton.Run.nil 1)
  have hSuf := run_loop_idx1 (A := baMbm U β μ) (n := U.length) (q := 1) (fun α hα => by
    simp only [baMbm, List.mem_append, List.mem_map, List.mem_range]
    left; left; left; right; exact ⟨α, hα, rfl⟩) suf hsuf
  have hG1 : ∃ q, (q = 1 ∨ q = 2) ∧ (baMbm U β μ).Run 1 (encodeWord γ₁) γ₁.length q := by
    cases γ₁ with
    | nil => exact ⟨1, Or.inl rfl, by simpa using BlockAutomaton.Run.nil (A := baMbm U β μ) 1⟩
    | cons b g =>
      have he : (1, encodeBit b, 1, 2) ∈ (baMbm U β μ).edges := by cases b <;> simp [baMbm]
      have h2 := run_loop_bits (A := baMbm U β μ) (q := 2) (c := 1)
        (by simp [baMbm]) (by simp [baMbm]) g
      refine ⟨2, Or.inr rfl, ?_⟩
      simpa [Nat.add_comm] using BlockAutomaton.Run.cons he h2
  rcases hG1 with ⟨q, hq, hrunG1⟩
  have hTailμ : ∀ t, t ≤ μ.length - 1 →
      (baMbm U β μ).Run (3 + t) (encodeWord (μ.drop (t + 1)))
        (2 * (μ.length - (t + 1))) (2 + μ.length) := by
    intro t ht
    generalize hd : μ.length - 1 - t = d
    induction d generalizing t with
    | zero =>
      have hteq : 3 + t = 2 + μ.length := by omega
      have hdrop : μ.drop (t + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hteq, hdrop, show μ.length - (t + 1) = 0 by omega]
      simpa using BlockAutomaton.Run.nil (A := baMbm U β μ) (2 + μ.length)
    | succ d ih =>
      have htlt : t < μ.length - 1 := by omega
      have he : (3 + t, encodeBit (μ.getD (t + 1) false), 2, 4 + t) ∈ (baMbm U β μ).edges := by
        simp only [baMbm, List.mem_append, List.mem_map, List.mem_range]
        left; right; exact ⟨t, htlt, rfl⟩
      have hdrop : μ.drop (t + 1) = μ.getD (t + 1) false :: μ.drop (t + 2) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        simp [List.getD_eq_getElem?_getD, show t + 1 < μ.length by omega]
      have hrest : (baMbm U β μ).Run (4 + t) (encodeWord (μ.drop (t + 2)))
          (2 * (μ.length - (t + 2))) (2 + μ.length) := by
        rw [show 4 + t = 3 + (t + 1) by omega]
        exact ih (t + 1) (by omega) (by omega)
      have hstep := BlockAutomaton.Run.cons he hrest
      rw [hdrop]
      have hlen : 2 + 2 * (μ.length - (t + 2)) = 2 * (μ.length - (t + 1)) := by omega
      rw [hlen] at hstep
      simpa only [encodeWord_cons] using hstep
  have hrunμ : (baMbm U β μ).Run q (encodeWord μ) (2 * μ.length) (2 + μ.length) := by
    have hμcons : μ = μ.getD 0 false :: μ.drop 1 := by
      cases μ with
      | nil => simp at hμ
      | cons b bs => rfl
    have he : (q, encodeBit (μ.getD 0 false), 2, 3) ∈ (baMbm U β μ).edges := by
      rcases hq with rfl | rfl <;> simp [baMbm]
    have hstep := BlockAutomaton.Run.cons he (hTailμ 0 (Nat.zero_le _))
    have hlen : 2 + 2 * (μ.length - 1) = 2 * μ.length := by omega
    rw [hlen] at hstep
    have henc : encodeWord μ = encodeBit (μ.getD 0 false) :: encodeWord (μ.drop 1) := by
      conv_lhs => rw [hμcons]
      simp
    rw [henc]
    exact hstep
  have hrunG2 := run_loop_bits (A := baMbm U β μ) (q := 2 + μ.length) (c := 2)
    (by simp [baMbm]) (by simp [baMbm]) γ₂
  simpa [List.append_assoc, Nat.add_assoc] using
    ((((hPre.append hβrun).append hSuf).append hrunG1).append hrunμ).append hrunG2

private theorem relation_baL5 {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    (baL5 U).relation = (ftL5 U).relation := by
  rw [baL5, BlockAutomaton.relation_unionList (isValid_baL5_mem hk hU hstride)]
  ext ⟨w, y⟩
  rw [mem_ftL5_iff]
  simp only [Set.mem_iUnion, List.mem_flatMap, List.mem_range, List.mem_map,
    BlockAutomaton.mem_relation_iff]
  constructor
  · rintro ⟨_, ⟨β, hβ, μ, hμ, rfl⟩, qf, hqf, hrun⟩
    simp only [baMbm, List.mem_singleton] at hqf
    have hμpos := mismatch_length_pos hμ
    rcases (mem_mismatchWords_iff _ _).mp hμ with ⟨hμlen, hμne⟩
    rcases baMbm_run_from_0 hμpos hrun rfl hqf with ⟨pre, suf, γ₁, γ₂, hpre, hsuf, rfl, hm⟩
    exact ⟨pre, suf, β, γ₁, μ, γ₂, hpre, hβ, hsuf, hμlen, hμne, rfl,
      (eq_cPow_length_public y).trans (congrArg cPow hm)⟩
  · rintro ⟨pre, suf, β, γ₁, μ, γ₂, hpre, hβ, hsuf, hμlen, hμne, rfl, rfl⟩
    have hμ : μ ∈ mismatchWords (U.getD β []) :=
      (mem_mismatchWords_iff _ _).mpr ⟨hμlen, hμne⟩
    refine ⟨baMbm U β μ, ⟨β, hβ, μ, hμ, rfl⟩, 2 + μ.length, by simp [baMbm], ?_⟩
    simp only [length_cPow]
    exact baMbm_build_run (mismatch_length_pos hμ) hpre hsuf

/-- `baOfWords U` recognizes exactly `langOfWords U` (`main.tex:250, 479-486`). -/
theorem relation_baOfWords {k stride : ℕ} {U : List (List Bool)}
    (hk : 1 ≤ k) (hU : ∀ u ∈ U, u.length < k) (hstride : k + U.length + 3 ≤ stride) :
    (baOfWords U).relation = langOfWords U := by
  have h3 := isValid_baL3 hk hU hstride
  have h4 := isValid_baL4 hk hU hstride
  have h5 : (baL5 U).IsValid k stride :=
    BlockAutomaton.isValid_unionList (isValid_baL5_mem hk hU hstride)
  rw [baOfWords, BlockAutomaton.relation_union (BlockAutomaton.isValid_union h3 h4) h5,
    BlockAutomaton.relation_union h3 h4, relation_baL3, relation_baL4,
    relation_baL5 hk hU hstride, langOfWords_eq_union]

/-! ### Primitive recursiveness of `baOfWords` -/

private theorem primrec_idxSym_local : Primrec idxSym :=
  (Primrec.nat_add.comp (Primrec.const 2) Primrec.id).of_eq fun α => (idxSym_eq α).symm

private theorem primrec_baL3 : Primrec baL3 := by
  have hidx : Primrec idxSym := primrec_idxSym_local
  have he1 : Primrec fun U : List (List Bool) =>
      (List.range U.length).map fun α => (0, idxSym α, (U.getD α []).length + 1, 0) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      ((Primrec.const 0).pair
        ((hidx.comp Primrec.snd).pair
          ((Primrec.succ.comp (Primrec.list_length.comp
            ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd))).pair
            (Primrec.const 0)))).to₂
  have he2 : Primrec fun U : List (List Bool) =>
      (List.range U.length).flatMap fun β =>
        (List.range (U.getD β []).length).map fun j0 => (0, idxSym β, j0 + 1, 1) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
    have hinner : Primrec fun p : List (List Bool) × ℕ =>
        (List.range (p.1.getD p.2 []).length).map fun j0 => (0, idxSym p.2, j0 + 1, 1) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
          ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd)))
        ((Primrec.const 0).pair
          ((hidx.comp (Primrec.snd.comp Primrec.fst)).pair
            ((Primrec.succ.comp Primrec.snd).pair (Primrec.const 1)))).to₂
    exact hinner.to₂
  have he3 : Primrec fun U : List (List Bool) =>
      (List.range U.length).map fun α => (1, idxSym α, 1, 1) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      ((Primrec.const 1).pair ((hidx.comp Primrec.snd).pair
        ((Primrec.const 1).pair (Primrec.const 1)))).to₂
  exact BlockAutomaton.primrec_mk (Primrec.const 3) (Primrec.const 0) (Primrec.const [1, 2])
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp he1 he2) he3)
      (Primrec.const [(1, 0, 1, 2), (1, 1, 1, 2), (2, 0, 1, 2), (2, 1, 1, 2)]))

private theorem primrec_baL4 : Primrec baL4 := by
  have hidx : Primrec idxSym := primrec_idxSym_local
  have he1 : Primrec fun U : List (List Bool) =>
      (List.range U.length).map fun α => (0, idxSym α, (U.getD α []).length + 1, 0) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      ((Primrec.const 0).pair
        ((hidx.comp Primrec.snd).pair
          ((Primrec.succ.comp (Primrec.list_length.comp
            ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd))).pair
            (Primrec.const 0)))).to₂
  exact BlockAutomaton.primrec_mk (Primrec.const 3) (Primrec.const 0) (Primrec.const [2])
    (Primrec.list_append.comp he1
      (Primrec.const [(0, 0, 1, 1), (0, 1, 1, 1), (0, 0, 2, 2), (0, 1, 2, 2),
        (1, 0, 1, 1), (1, 1, 1, 1), (1, 0, 2, 2), (1, 1, 2, 2),
        (2, 0, 2, 2), (2, 1, 2, 2)]))

private theorem primrec_baMbm :
    Primrec fun p : List (List Bool) × ℕ × List Bool => baMbm p.1 p.2.1 p.2.2 := by
  have hidx : Primrec idxSym := primrec_idxSym_local
  have hbit : Primrec encodeBit := Primrec.dom_finite _
  have hU : Primrec fun p : List (List Bool) × ℕ × List Bool => p.1 := Primrec.fst
  have hβ : Primrec fun p : List (List Bool) × ℕ × List Bool => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hμ : Primrec fun p : List (List Bool) × ℕ × List Bool => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hlen : Primrec fun p : List (List Bool) × ℕ × List Bool => p.2.2.length :=
    Primrec.list_length.comp hμ
  have he1 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      (List.range p.1.length).map fun α => (0, idxSym α, (p.1.getD α []).length + 1, 0) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hU))
      ((Primrec.const 0).pair
        ((hidx.comp Primrec.snd).pair
          ((Primrec.succ.comp (Primrec.list_length.comp
            ((Primrec.list_getD ([] : List Bool)).comp (hU.comp Primrec.fst) Primrec.snd))).pair
            (Primrec.const 0)))).to₂
  have he2 : Primrec fun p : List (List Bool) × ℕ × List Bool => [(0, idxSym p.2.1, 1, 1)] :=
    Primrec.list_cons.comp
      ((Primrec.const 0).pair ((hidx.comp hβ).pair ((Primrec.const 1).pair (Primrec.const 1))))
      (Primrec.const [])
  have he3 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      (List.range p.1.length).map fun α => (1, idxSym α, 1, 1) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hU))
      ((Primrec.const 1).pair ((hidx.comp Primrec.snd).pair
        ((Primrec.const 1).pair (Primrec.const 1)))).to₂
  have hb0 : Primrec fun p : List (List Bool) × ℕ × List Bool => encodeBit (p.2.2.getD 0 false) :=
    hbit.comp ((Primrec.list_getD false).comp hμ (Primrec.const 0))
  have he4 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      [(1, 0, 1, 2), (1, 1, 1, 2), (1, encodeBit (p.2.2.getD 0 false), 2, 3),
       (2, 0, 1, 2), (2, 1, 1, 2), (2, encodeBit (p.2.2.getD 0 false), 2, 3)] :=
    Primrec.list_cons.comp (Primrec.const (1, 0, 1, 2))
      (Primrec.list_cons.comp (Primrec.const (1, 1, 1, 2))
        (Primrec.list_cons.comp
          ((Primrec.const 1).pair (hb0.pair ((Primrec.const 2).pair (Primrec.const 3))))
          (Primrec.list_cons.comp (Primrec.const (2, 0, 1, 2))
            (Primrec.list_cons.comp (Primrec.const (2, 1, 1, 2))
              (Primrec.list_cons.comp
                ((Primrec.const 2).pair (hb0.pair ((Primrec.const 2).pair (Primrec.const 3))))
                (Primrec.const []))))))
  have he5 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      (List.range (p.2.2.length - 1)).map fun t =>
        (3 + t, encodeBit (p.2.2.getD (t + 1) false), 2, 4 + t) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hlen (Primrec.const 1)))
      ((Primrec.nat_add.comp (Primrec.const 3) Primrec.snd).pair
        ((hbit.comp ((Primrec.list_getD false).comp (hμ.comp Primrec.fst)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).pair
          ((Primrec.const 2).pair (Primrec.nat_add.comp (Primrec.const 4) Primrec.snd)))).to₂
  have hend : Primrec fun p : List (List Bool) × ℕ × List Bool => 2 + p.2.2.length :=
    Primrec.nat_add.comp (Primrec.const 2) hlen
  have he6 : Primrec fun p : List (List Bool) × ℕ × List Bool =>
      [(2 + p.2.2.length, 0, 2, 2 + p.2.2.length), (2 + p.2.2.length, 1, 2, 2 + p.2.2.length)] :=
    Primrec.list_cons.comp
      (hend.pair ((Primrec.const 0).pair ((Primrec.const 2).pair hend)))
      (Primrec.list_cons.comp
        (hend.pair ((Primrec.const 1).pair ((Primrec.const 2).pair hend)))
        (Primrec.const []))
  exact BlockAutomaton.primrec_mk (Primrec.nat_add.comp (Primrec.const 3) hlen) (Primrec.const 0)
    (Primrec.list_cons.comp hend (Primrec.const []))
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.list_append.comp he1 he2) he3) he4) he5) he6)

private theorem primrec_baL5 : Primrec baL5 := by
  refine BlockAutomaton.primrec_unionList.comp ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have hinner : Primrec fun p : List (List Bool) × ℕ =>
      (mismatchWords (p.1.getD p.2 [])).map fun μ => baMbm p.1 p.2 μ :=
    Primrec.list_map
      (primrec_mismatchWords.comp
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.fst Primrec.snd))
      (primrec_baMbm.comp
        ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact hinner.to₂

/-- `baOfWords` is primitive recursive. -/
theorem primrec_baOfWords : Primrec baOfWords :=
  BlockAutomaton.primrec₂_union.comp
    (BlockAutomaton.primrec₂_union.comp primrec_baL3 primrec_baL4) primrec_baL5

end Papers.arxiv_2111_15420
