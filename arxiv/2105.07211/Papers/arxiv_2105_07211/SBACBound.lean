module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.SMAISBound

/-!
# Secure Basic Acyclic Chain Converse Bound and Comparison (`arXiv:2105.07211v1`)

Secure basic acyclic chain (S-BAC) converse bound on achievable symmetric rate and symmetric
secure capacity, exact attainment over finite duplicate-free chains, and comparison with the
S-MAIS bound (`main_results.tex`, Section III; `appendices.tex`, Appendix A) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsSBACChain`, `sbacEdgeHeightSum`, `sbacChainBound`, `cSBAC`, `exists_isSBACChain_eq_cSBAC`.
- `rate_le_sbacChainBound_of_endpoints`, `rate_le_sbacChainBound`,
  `symmetricCapacity_le_sbacChainBound`, `rate_le_cSBAC`, `symmetricCapacity_le_cSBAC`.
- `cSBAC_le_cSMAIS`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section III, and
  `appendices.tex`, Appendix A:
  - Theorem 1 (`\label{thm:sbac}`, equations `\label{eq:thm:sbac:result}` and
    `\label{eq:thm:sbac:result:C}`): `IsSBACChain`, `sbacEdgeHeightSum`, `sbacChainBound`,
    `cSBAC`, `exists_isSBACChain_eq_cSBAC`, `rate_le_sbacChainBound`,
    `symmetricCapacity_le_sbacChainBound`, `rate_le_cSBAC`, `symmetricCapacity_le_cSBAC`.
  - Proposition 3: `cSBAC_le_cSMAIS`.

## Formalization Notes

- In Theorem 1, `cSBAC` takes the infimum over valid chains rather than the
  maximum written in `\label{eq:thm:sbac:result:C}`, and `IsSBACChain` requires every internal
  chain vertex (`i ∈ chain.dropLast.tail`) to be requested by at least one party (`g({i_j}) ≥ R`).
  Proposition 3 (`cSBAC_le_cSMAIS`) likewise requires every message to be requested by at least one
  party. See `README.md#formalization-notes` and `Errata.lean` for compiling counterexamples.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators

section SBACDefinitionsAndTheorem1

variable {n m : ℕ}

/-- A message list `chain` forms a secure basic acyclic chain (S-BAC) on `P` if its vertices are
pairwise distinct (`chain.Nodup`), it has at least two vertices, its endpoints `{a, b}` are
`gRel`-equivalent to a subset `S` with `hMAIS P ∅ S = 2`, and every internal vertex
(`i ∈ chain.dropLast.tail`) is requested by at least one party. -/
def IsSBACChain (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) : Prop :=
  chain.Nodup ∧ 2 ≤ chain.length ∧
    (∃ S : Finset (Fin n), ∃ a b : Fin n,
      chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧ hMAIS P ∅ S = 2) ∧
    (∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r)

/-- Definitional unfolding of `IsSBACChain`. -/
lemma isSBACChain_def (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    IsSBACChain P chain =
      (chain.Nodup ∧ 2 ≤ chain.length ∧
        (∃ S : Finset (Fin n), ∃ a b : Fin n,
          chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧ hMAIS P ∅ S = 2) ∧
        (∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r)) := by rfl

/-- Equivalence characterization of `IsSBACChain`. -/
@[simp] lemma isSBACChain_iff (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    IsSBACChain P chain ↔
      chain.Nodup ∧ 2 ≤ chain.length ∧
        (∃ S : Finset (Fin n), ∃ a b : Fin n,
          chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧ hMAIS P ∅ S = 2) ∧
        (∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r) := by rfl

/-- Equivalent index-based characterization of `IsSBACChain`'s internal-vertex condition. -/
lemma isSBACChain_iff_finIdx (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    IsSBACChain P chain ↔
      chain.Nodup ∧ 2 ≤ chain.length ∧
        (∃ S : Finset (Fin n), ∃ a b : Fin n,
          chain.head? = some a ∧ chain.getLast? = some b ∧ gRel P S {a, b} ∧ hMAIS P ∅ S = 2) ∧
        (∀ k : Fin chain.length, 0 < k.1 → k.1 + 1 < chain.length →
          ∃ r : Fin m, chain[k] ∈ P.req r) := by
  have hmem : (∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r) ↔
      (∀ k : Fin chain.length, 0 < k.1 → k.1 + 1 < chain.length →
        ∃ r : Fin m, chain[k] ∈ P.req r) := by
    cases chain with
    | nil => simp
    | cons x rest =>
        cases rest with
        | nil =>
            simp only [List.dropLast_singleton, List.tail_nil, List.not_mem_nil, false_implies,
              implies_true, true_iff, List.length_singleton]
            intro k hk0 hkl; omega
        | cons y ys =>
            simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y ys), List.tail_cons]
            constructor
            · intro h k hk0 hkl
              rcases k with ⟨_ | k', hk''⟩
              · simp at hk0
              · have hk_dl : k' < (y :: ys).dropLast.length := by
                  simp only [List.length_dropLast, List.length_cons] at hkl ⊢; omega
                have hget : (y :: ys).dropLast[k'] = (x :: y :: ys)[k' + 1] := by
                  rw [List.getElem_dropLast hk_dl]; rfl
                exact h ((x :: y :: ys)[k' + 1]) (by
                  rw [← hget]; exact List.getElem_mem hk_dl)
            · intro h i hi
              obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hi
              have hk'len : k' < (y :: ys).length - 1 := by
                simpa only [List.length_dropLast] using hk'
              have hk_lt : k' + 1 < (x :: y :: ys).length := by
                simp only [List.length_cons] at hk'len ⊢; omega
              have hkl : (k' + 1) + 1 < (x :: y :: ys).length := by
                simp only [List.length_cons] at hk'len ⊢; omega
              have hreq := h ⟨k' + 1, hk_lt⟩ (by simp) hkl
              simpa [List.getElem_dropLast hk'] using hreq
  simp only [isSBACChain_iff, hmem]

/-- Any two-element acyclic set `{a, b}` (`a ≠ b`) induces a two-vertex S-BAC chain `[a, b]`. -/
lemma isSBACChain_pair_of_isAcyclic {P : SecureIndexCodingProblem n m} {a b : Fin n}
    (hab : a ≠ b) (hacyc : IsAcyclic P {a, b}) : IsSBACChain P [a, b] := by
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hge : 2 ≤ hMAIS P ∅ {a, b} := by
    rw [← hcard]
    exact le_hMAIS_of_isAcyclicWrt (by simp) ((isAcyclic_iff P {a, b}).mp hacyc)
  have hle : hMAIS P ∅ {a, b} ≤ 2 := by
    simpa [hcard] using hMAIS_le_card_sdiff P ∅ {a, b}
  have hnodup : ([a, b] : List (Fin n)).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hab], List.nodup_singleton b⟩
  refine (isSBACChain_iff P [a, b]).mpr ⟨hnodup, by simp, ⟨{a, b}, a, b, rfl, rfl, gRel_refl P _,
    le_antisymm hle hge⟩, fun i hi ↦ ?_⟩
  simp at hi

/-- Sum of secure chain heights `hSecure P {i_j, i_{j+1}}` across consecutive edges of `chain`. -/
noncomputable def sbacEdgeHeightSum (P : SecureIndexCodingProblem n m) : List (Fin n) → ℕ
  | [] | [_] => 0
  | a :: b :: rest => hSecure P {a, b} + sbacEdgeHeightSum P (b :: rest)

/-- `sbacEdgeHeightSum` on the empty list is zero. -/
@[simp] lemma sbacEdgeHeightSum_nil (P : SecureIndexCodingProblem n m) :
    sbacEdgeHeightSum P [] = 0 := by rfl

/-- `sbacEdgeHeightSum` on a singleton list is zero. -/
@[simp] lemma sbacEdgeHeightSum_singleton (P : SecureIndexCodingProblem n m) (a : Fin n) :
    sbacEdgeHeightSum P [a] = 0 := by rfl

/-- Cons-cons unfolding of `sbacEdgeHeightSum`. -/
@[simp] lemma sbacEdgeHeightSum_cons_cons (P : SecureIndexCodingProblem n m) (a b : Fin n)
    (rest : List (Fin n)) :
    sbacEdgeHeightSum P (a :: b :: rest) =
      hSecure P {a, b} + sbacEdgeHeightSum P (b :: rest) := by rfl

/-- S-BAC rate bound induced by a single chain `chain`:
`(chain.length - 1) / (1 + (chain.length - 1) + sbacEdgeHeightSum P chain)`. -/
noncomputable def sbacChainBound (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) : ℝ :=
  ((chain.length - 1 : ℕ) : ℝ) /
    (1 + ((chain.length - 1 : ℕ) : ℝ) + (sbacEdgeHeightSum P chain : ℝ))

/-- Definitional unfolding of `sbacChainBound`. -/
lemma sbacChainBound_def (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    sbacChainBound P chain =
      ((chain.length - 1 : ℕ) : ℝ) /
        (1 + ((chain.length - 1 : ℕ) : ℝ) + (sbacEdgeHeightSum P chain : ℝ)) := by rfl

private lemma sbacChainBound_denom_pos (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    0 < 1 + ((chain.length - 1 : ℕ) : ℝ) + (sbacEdgeHeightSum P chain : ℝ) := by
  positivity

/-- `sbacChainBound` is always nonnegative. -/
lemma sbacChainBound_nonneg (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    0 ≤ sbacChainBound P chain := by
  rw [sbacChainBound_def]
  exact div_nonneg (Nat.cast_nonneg _) (sbacChainBound_denom_pos P chain).le

/-- `sbacChainBound` never exceeds `1`. -/
lemma sbacChainBound_le_one (P : SecureIndexCodingProblem n m) (chain : List (Fin n)) :
    sbacChainBound P chain ≤ 1 := by
  rw [sbacChainBound_def, div_le_one (sbacChainBound_denom_pos P chain)]
  have h1 : (0 : ℝ) ≤ (sbacEdgeHeightSum P chain : ℝ) := Nat.cast_nonneg _
  linarith

/-- `sbacChainBound P chain` is strictly positive whenever `2 ≤ chain.length`. -/
lemma sbacChainBound_pos (P : SecureIndexCodingProblem n m) {chain : List (Fin n)}
    (hlen : 2 ≤ chain.length) : 0 < sbacChainBound P chain := by
  rw [sbacChainBound_def]
  have hnum : (0 : ℝ) < ((chain.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hnum (sbacChainBound_denom_pos P chain)

/-- Secure basic acyclic chain bound `C_S-BAC(P)`: the minimum (infimum) of
`sbacChainBound P chain` over all S-BAC chains `chain`, defaulting to `1` when no S-BAC chain
exists. -/
noncomputable def cSBAC (P : SecureIndexCodingProblem n m) : ℝ := by
  classical
  exact if ∃ chain : List (Fin n), IsSBACChain P chain then
    sInf { b : ℝ | ∃ chain : List (Fin n), IsSBACChain P chain ∧ b = sbacChainBound P chain }
  else 1

/-- Definitional unfolding of `cSBAC`. -/
lemma cSBAC_def (P : SecureIndexCodingProblem n m) :
    cSBAC P = by
      classical
      exact if ∃ chain : List (Fin n), IsSBACChain P chain then
        sInf { b : ℝ | ∃ chain : List (Fin n), IsSBACChain P chain ∧ b = sbacChainBound P chain }
      else 1 := by rfl

/-- When no S-BAC chain exists on `P`, `cSBAC P = 1`. -/
lemma cSBAC_of_not_exists (P : SecureIndexCodingProblem n m)
    (h : ¬ ∃ chain : List (Fin n), IsSBACChain P chain) : cSBAC P = 1 := by
  classical
  rw [cSBAC_def]
  exact ite_eq_right_iff.mpr fun hex ↦ absurd hex h

private lemma bddBelow_sbacChainBound_set (P : SecureIndexCodingProblem n m) :
    BddBelow { b : ℝ | ∃ chain : List (Fin n),
      IsSBACChain P chain ∧ b = sbacChainBound P chain } := by
  refine ⟨0, ?_⟩
  rintro b ⟨chain, _, rfl⟩
  exact sbacChainBound_nonneg P chain

private lemma nodup_list_fin_finite (n : ℕ) : { L : List (Fin n) | L.Nodup }.Finite := by
  let enc : { L : List (Fin n) // L.Nodup } → Fin (n + 1) × (Fin n → Option (Fin n)) :=
    fun L ↦ (⟨L.1.length, Nat.lt_succ_of_le ((List.toFinset_card_of_nodup L.2).symm ▸
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩, fun j ↦ L.1[j.1]?)
  have hinj : Function.Injective enc := by
    intro L₁ L₂ heq
    have hlen : L₁.1.length = L₂.1.length := congrArg Fin.val (congrArg Prod.fst heq)
    have hle : L₁.1.length ≤ n := (List.toFinset_card_of_nodup L₁.2).symm ▸
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine Subtype.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
    have hget := congrFun (congrArg Prod.snd heq) ⟨i, lt_of_lt_of_le hi₁ hle⟩
    dsimp only [enc] at hget
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hget
    exact Option.some.inj hget
  have : Finite { L : List (Fin n) // L.Nodup } := Finite.of_injective enc hinj
  exact Set.toFinite { L : List (Fin n) | L.Nodup }

/-- Whenever at least one S-BAC chain exists on `P`, `cSBAC P` is attained as the exact minimum
`sbacChainBound P chain` on some S-BAC chain `chain`. -/
theorem exists_isSBACChain_eq_cSBAC {P : SecureIndexCodingProblem n m}
    (hex : ∃ chain : List (Fin n), IsSBACChain P chain) :
    ∃ chain : List (Fin n), IsSBACChain P chain ∧ sbacChainBound P chain = cSBAC P := by
  classical
  have hfin_chains : { chain : List (Fin n) | IsSBACChain P chain }.Finite :=
    (nodup_list_fin_finite n).subset fun _ h ↦ ((isSBACChain_iff P _).mp h).1
  let B : Set ℝ :=
    { b : ℝ | ∃ chain : List (Fin n), IsSBACChain P chain ∧ b = sbacChainBound P chain }
  have hB_eq : B = (sbacChainBound P) '' { chain : List (Fin n) | IsSBACChain P chain } := by
    ext b; constructor <;> rintro ⟨c, hc, hb⟩ <;> exact ⟨c, hc, hb.symm⟩
  have hfinB : B.Finite := hB_eq ▸ hfin_chains.image (sbacChainBound P)
  obtain ⟨c₀, hc₀⟩ := hex
  have hneF : hfinB.toFinset.Nonempty :=
    ⟨sbacChainBound P c₀, hfinB.mem_toFinset.mpr ⟨c₀, hc₀, rfl⟩⟩
  obtain ⟨bmin, hbmin_mem, hbmin_le⟩ := hfinB.toFinset.exists_min_image id hneF
  obtain ⟨cmin, hcmin, rfl⟩ := hfinB.mem_toFinset.mp hbmin_mem
  refine ⟨cmin, hcmin, ?_⟩
  rw [cSBAC_def, ite_eq_left_iff.mpr fun hne ↦ absurd ⟨c₀, hc₀⟩ hne]
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨sbacChainBound P c₀, c₀, hc₀, rfl⟩ fun b hb ↦
      hbmin_le b (hfinB.mem_toFinset.mpr hb)
  · exact csInf_le (bddBelow_sbacChainBound_set P) ⟨cmin, hcmin, rfl⟩

/-- `cSBAC P` is at most `sbacChainBound P chain` for any S-BAC chain `chain`. -/
lemma cSBAC_le_sbacChainBound {P : SecureIndexCodingProblem n m} {chain : List (Fin n)}
    (hchain : IsSBACChain P chain) : cSBAC P ≤ sbacChainBound P chain := by
  classical
  have hex : ∃ c : List (Fin n), IsSBACChain P c := ⟨chain, hchain⟩
  rw [cSBAC_def, ite_eq_left_iff.mpr fun hne ↦ absurd hex hne]
  exact csInf_le (bddBelow_sbacChainBound_set P) ⟨chain, hchain, rfl⟩

/-- `cSBAC P ≤ 1` for every problem `P`. -/
lemma cSBAC_le_one (P : SecureIndexCodingProblem n m) : cSBAC P ≤ 1 := by
  by_cases hex : ∃ chain : List (Fin n), IsSBACChain P chain
  · obtain ⟨chain, hchain⟩ := hex
    exact (cSBAC_le_sbacChainBound hchain).trans (sbacChainBound_le_one P chain)
  · rw [cSBAC_of_not_exists P hex]

/-- `0 ≤ cSBAC P` for every problem `P`. -/
lemma cSBAC_nonneg (P : SecureIndexCodingProblem n m) : 0 ≤ cSBAC P := by
  classical
  by_cases hex : ∃ chain : List (Fin n), IsSBACChain P chain
  · rw [cSBAC_def, ite_eq_left_iff.mpr fun hne ↦ absurd hex hne]
    obtain ⟨chain, hchain⟩ := hex
    refine le_csInf ⟨sbacChainBound P chain, chain, hchain, rfl⟩ ?_
    rintro b ⟨c, _, rfl⟩
    exact sbacChainBound_nonneg P c
  · rw [cSBAC_of_not_exists P hex]; norm_num

private noncomputable def sbacEdgeGSum (g : Finset (Fin n) → ℝ) : List (Fin n) → ℝ
  | [] | [_] => 0
  | x :: y :: rest => g {x, y} + sbacEdgeGSum g (y :: rest)

private lemma sbacEdgeGSum_telescoping {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ (chain : List (Fin n)) {a b : Fin n},
      2 ≤ chain.length → chain.head? = some a → chain.getLast? = some b →
      (∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r) →
        ((chain.length - 2 : ℕ) : ℝ) * R + g {a, b} ≤ sbacEdgeGSum g chain := by
  intro chain
  induction chain with
  | nil => intro _ _ hlen _ _ _; simp at hlen
  | cons x tail ih =>
      cases tail with
      | nil => intro _ _ hlen _ _ _; simp at hlen
      | cons y tail' =>
          cases tail' with
          | nil =>
              intro a b _ ha hb _
              have hxa : x = a := Option.some.inj ha
              have hyb : y = b := Option.some.inj hb
              subst hxa; subst hyb
              simp [sbacEdgeGSum]
          | cons z rest =>
              intro a b _ ha hb hreq
              have hxa : x = a := Option.some.inj ha
              subst hxa
              have hlast : (y :: z :: rest).getLast? = some b := by
                simpa [List.getLast?_cons_cons] using hb
              have hdrop : (x :: y :: z :: rest).dropLast.tail = y :: (z :: rest).dropLast := rfl
              have hdrop_y : (y :: z :: rest).dropLast.tail = (z :: rest).dropLast := rfl
              have hreq' : ∀ i ∈ (y :: z :: rest).dropLast.tail, ∃ r : Fin m, i ∈ P.req r :=
                fun i hi ↦ hreq i (hdrop.symm ▸ List.mem_cons_of_mem y (hdrop_y ▸ hi))
              have hlen_yz : 2 ≤ (y :: z :: rest).length := by simp
              have ih' := ih hlen_yz rfl hlast hreq'
              obtain ⟨r, hy_req⟩ := hreq y (hdrop.symm ▸ List.mem_cons_self)
              have hgy : g {y} = R := by
                have hval := hg.rate_eq_val (Finset.singleton_subset_iff.mpr hy_req)
                simpa using hval.symm
              have hsub := hg.submodular {x, y} {y, b}
              have hinter : R ≤ g ({x, y} ∩ {y, b}) := by
                rw [← hgy]
                refine hg.mono (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
                · exact Finset.mem_insert_self y {b}
              have hunion : g {x, b} ≤ g ({x, y} ∪ {y, b}) := by
                refine hg.mono (Finset.insert_subset_iff.mpr
                  ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩)
                · exact Finset.mem_union_left _ (Finset.mem_insert_self x {y})
                · exact Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              have hlen_eq : (((x :: y :: z :: rest).length - 2 : ℕ) : ℝ) =
                  (((y :: z :: rest).length - 2 : ℕ) : ℝ) + 1 := by
                have hnat : (x :: y :: z :: rest).length - 2 =
                    (y :: z :: rest).length - 2 + 1 := by
                  simp only [List.length_cons]; omega
                exact_mod_cast hnat
              have heval : sbacEdgeGSum g (x :: y :: z :: rest) =
                  g {x, y} + sbacEdgeGSum g (y :: z :: rest) := rfl
              rw [hlen_eq, heval]
              linarith

private lemma sbacEdgeGSum_add_edgeHeightSum_le {P : SecureIndexCodingProblem n m} {R : ℝ}
    {g : Finset (Fin n) → ℝ} (hg : IsSPMFunction P (fun _ ↦ R) g) :
    ∀ chain : List (Fin n),
      sbacEdgeGSum g chain + R * (sbacEdgeHeightSum P chain : ℝ) ≤
        ((chain.length - 1 : ℕ) : ℝ)
  | [] => by simp [sbacEdgeGSum]
  | [_] => by simp [sbacEdgeGSum]
  | [x, y] => by
      simpa [sbacEdgeGSum] using g_add_mul_hSecure_le_one hg {x, y}
  | x :: y :: z :: rest => by
      have h1 := g_add_mul_hSecure_le_one hg {x, y}
      have ih := sbacEdgeGSum_add_edgeHeightSum_le hg (y :: z :: rest)
      have hlen_eq : (((x :: y :: z :: rest).length - 1 : ℕ) : ℝ) =
          1 + (((y :: z :: rest).length - 1 : ℕ) : ℝ) := by
        have hnat : (x :: y :: z :: rest).length - 1 = 1 + ((y :: z :: rest).length - 1) := by
          simp only [List.length_cons]; omega
        exact_mod_cast hnat
      have heval1 : sbacEdgeGSum g (x :: y :: z :: rest) =
          g {x, y} + sbacEdgeGSum g (y :: z :: rest) := rfl
      have heval2 : (sbacEdgeHeightSum P (x :: y :: z :: rest) : ℝ) =
          (hSecure P {x, y} : ℝ) + (sbacEdgeHeightSum P (y :: z :: rest) : ℝ) := by
        rw [sbacEdgeHeightSum_cons_cons, Nat.cast_add]
      rw [hlen_eq, heval1, heval2]
      linarith

/-- General endpoint-walk S-BAC inequality (without requiring `chain.Nodup`, and requiring
requestedness only on internal vertices `chain.dropLast.tail`). -/
theorem rate_le_sbacChainBound_of_endpoints {P : SecureIndexCodingProblem n m} {R : ℝ}
    (hR : IsSymmAchievable P R) {chain : List (Fin n)} (hlen : 2 ≤ chain.length)
    {S : Finset (Fin n)} {a b : Fin n} (ha : chain.head? = some a)
    (hb : chain.getLast? = some b) (hrel : gRel P S {a, b}) (hS2 : hMAIS P ∅ S = 2)
    (hreq : ∀ i ∈ chain.dropLast.tail, ∃ r : Fin m, i ∈ P.req r) :
    R ≤ sbacChainBound P chain := by
  obtain ⟨g, hg⟩ :=
    exists_isSPMFunction_of_isAchievableRateTuple ((isSymmAchievable_iff P R).mp hR)
  have htel := sbacEdgeGSum_telescoping hg chain hlen ha hb hreq
  have hupp := sbacEdgeGSum_add_edgeHeightSum_le hg chain
  have hgS : g {a, b} = g S := g_eq_of_gRel hg (gRel_symm hrel)
  have h2R : 2 * R ≤ g {a, b} := by
    have hineq := g_ge_add_mul_hMAIS hg (Finset.empty_subset S)
    rw [hg.map_empty, zero_add, hS2, Nat.cast_ofNat, ← hgS] at hineq
    linarith
  have hlen_cast : ((chain.length - 2 : ℕ) : ℝ) + 2 = 1 + ((chain.length - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (chain.length - 2) + 2 = 1 + (chain.length - 1) by omega)
  have hmul : R * (1 + ((chain.length - 1 : ℕ) : ℝ) + (sbacEdgeHeightSum P chain : ℝ)) ≤
      ((chain.length - 1 : ℕ) : ℝ) := by
    nlinarith
  rw [sbacChainBound_def, le_div_iff₀ (sbacChainBound_denom_pos P chain)]
  exact hmul

/-- Secure basic acyclic chain (S-BAC) bound for an individual chain: any securely achievable
symmetric rate `R` satisfies `R ≤ sbacChainBound P chain`. -/
theorem rate_le_sbacChainBound {P : SecureIndexCodingProblem n m} {R : ℝ}
    (hR : IsSymmAchievable P R) {chain : List (Fin n)} (hchain : IsSBACChain P chain) :
    R ≤ sbacChainBound P chain := by
  obtain ⟨_, hlen, ⟨S, a, b, ha, hb, hrel, hS2⟩, hreq⟩ := (isSBACChain_iff P chain).mp hchain
  exact rate_le_sbacChainBound_of_endpoints hR hlen ha hb hrel hS2 hreq

/-- Symmetric secure capacity is upper bounded by `sbacChainBound P chain` for every S-BAC chain
`chain`. -/
theorem symmetricCapacity_le_sbacChainBound (P : SecureIndexCodingProblem n m)
    {chain : List (Fin n)} (hchain : IsSBACChain P chain) :
    symmetricCapacity P ≤ sbacChainBound P chain := by
  rw [symmetricCapacity_def]
  exact csSup_le ⟨0, isSymmAchievable_zero P⟩ fun _ hR ↦ rate_le_sbacChainBound hR hchain

/-- Any securely achievable symmetric rate is upper bounded by `cSBAC P` whenever `P` has a
legitimate receiver. -/
theorem rate_le_cSBAC (P : SecureIndexCodingProblem n m) (hleg : P.HasLegitReceiver) {R : ℝ}
    (hR : IsSymmAchievable P R) : R ≤ cSBAC P := by
  classical
  by_cases hex : ∃ chain : List (Fin n), IsSBACChain P chain
  · rw [cSBAC_def, ite_eq_left_iff.mpr fun hne ↦ absurd hex hne]
    obtain ⟨chain, hchain⟩ := hex
    refine le_csInf ⟨sbacChainBound P chain, chain, hchain, rfl⟩ ?_
    rintro b ⟨c, hc, rfl⟩
    exact rate_le_sbacChainBound hR hc
  · rw [cSBAC_of_not_exists P hex]
    exact isSymmAchievable_le_one_of_hasLegitReceiver P hleg hR

/-- Symmetric secure capacity is upper bounded by `cSBAC P` whenever `P` has a legitimate
receiver. -/
theorem symmetricCapacity_le_cSBAC (P : SecureIndexCodingProblem n m)
    (hleg : P.HasLegitReceiver) : symmetricCapacity P ≤ cSBAC P := by
  rw [symmetricCapacity_def]
  exact csSup_le ⟨0, isSymmAchievable_zero P⟩ fun _ hR ↦ rate_le_cSBAC P hleg hR

end SBACDefinitionsAndTheorem1

section Proposition3

variable {n m : ℕ}

private lemma nonempty_of_mem_gCovered_of_isFeasible {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) (hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r)
    {S : Finset (Fin n)} (hS : S ∈ gCovered P) : S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨i, T, ⟨j₀, hj₀⟩, hT, hmem0⟩ := (mem_gCovered_iff P ∅).mp hS
  have hjB : j₀ ∈ T ∪ P.interf i :=
    Finset.mem_union_right T (P.prohib_subset_interf_set i hj₀)
  have hmemU : T ∪ P.interf i ∈ gBlock P i T := (mem_gBlock_iff P i T _).mpr (Or.inl rfl)
  have hcovU : T ∪ P.interf i ∈ gCovered P :=
    (mem_gCovered_iff P _).mpr ⟨i, T, ⟨j₀, hj₀⟩, hT, hmemU⟩
  have hblk : gBlockRel P ∅ (T ∪ P.interf i) := by
    rw [gBlockRel_def]
    exact ⟨i, T, ⟨j₀, hj₀⟩, hT, hmem0, hmemU⟩
  have hsub : gSubsetRel P ∅ (T ∪ P.interf i) := by
    rw [gSubsetRel_def]
    exact ⟨hS, hcovU, Relation.TransGen.single hblk⟩
  have hrel : gRel P ∅ (T ∪ P.interf i) := gRel_of_gSubsetRel hsub
  have h0 := hMAIS_eq_zero_of_gRel hfeas (Finset.empty_subset _) hrel
  obtain ⟨r, hr⟩ := hreq j₀
  have hacyc : IsAcyclicWrt P {j₀} ∅ :=
    (isAcyclicWrt_singleton_iff P j₀ ∅).mpr
      ⟨Finset.notMem_empty j₀, r, hr, Finset.disjoint_empty_left _⟩
  have h1 : 1 ≤ hMAIS P ∅ (T ∪ P.interf i) := by
    simpa using le_hMAIS_of_isAcyclicWrt (by simpa using hjB) hacyc
  omega

private lemma one_le_smaisIter_of_mem_gSubsets {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) (hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r) :
    ∀ (t : ℕ) {N : Finset (Finset (Fin n))}, N ∈ gSubsets P →
      1 ≤ (smaisStep P)^[t] (smaisInit P) N
  | 0, N, hN => by
      obtain ⟨S, hS⟩ := gSubsets_elem_nonempty P N hN
      have hcov : S ∈ gCovered P := by
        rw [← biUnion_gSubsets]
        exact Finset.mem_biUnion.mpr ⟨N, hN, hS⟩
      obtain ⟨x, hx⟩ := nonempty_of_mem_gCovered_of_isFeasible hfeas hreq hcov
      obtain ⟨r, hr⟩ := hreq x
      have hacyc : IsAcyclicWrt P {x} ∅ :=
        (isAcyclicWrt_singleton_iff P x ∅).mpr
          ⟨Finset.notMem_empty x, r, hr, Finset.disjoint_empty_left _⟩
      have h1 : 1 ≤ hMAIS P ∅ S := by
        simpa using le_hMAIS_of_isAcyclicWrt (by simpa using hx) hacyc
      rw [Function.iterate_zero_apply, smaisInit_apply]
      exact h1.trans (Finset.le_sup hS)
  | t + 1, N, hN => by
      rw [Function.iterate_succ_apply', smaisStep_apply]
      exact (one_le_smaisIter_of_mem_gSubsets hfeas hreq t hN).trans (le_max_left _ _)

private lemma chainHeight_snoc (P : SecureIndexCodingProblem n m) :
    ∀ (L : List (Finset (Fin n))) {X : Finset (Fin n)} (Y : Finset (Fin n)),
      L.getLast? = some X →
      chainHeight P (L ++ [Y]) = chainHeight P L + hStep P X Y
  | [], _, _, hlast => by simp at hlast
  | [A], X, Y, hlast => by
      have hAX : A = X := Option.some.inj hlast
      subst hAX; simp
  | A :: B :: rest, X, Y, hlast => by
      have hlast' : (B :: rest).getLast? = some X := by
        simpa [List.getLast?_cons_cons] using hlast
      have ih := chainHeight_snoc P (B :: rest) Y hlast'
      rw [List.cons_append, List.cons_append, chainHeight_cons_cons,
        chainHeight_cons_cons, ← List.cons_append, ih]
      omega

private lemma exists_pair_of_two_le_hMAIS_empty {P : SecureIndexCodingProblem n m}
    {S : Finset (Fin n)} (h2 : 2 ≤ hMAIS P ∅ S) :
    ∃ a b : Fin n, a ≠ b ∧ IsAcyclic P {a, b} ∧ {a, b} ⊆ S ∧
      hMAIS P ∅ S ≤ hStep P {a, b} S + 2 := by
  obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS P ∅ S
  have hKS : K ⊆ S := by simpa using hKsub
  obtain ⟨a, b, hab, haK, hbK, hpair, hcompl⟩ :=
    exists_pair_acyclic_and_compl ((isAcyclic_iff P K).mpr hKacyc) (by omega)
  have habS : ({a, b} : Finset (Fin n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hKS haK, Finset.singleton_subset_iff.mpr (hKS hbK)⟩
  have habK : ({a, b} : Finset (Fin n)) ⊆ K :=
    Finset.insert_subset_iff.mpr ⟨haK, Finset.singleton_subset_iff.mpr hbK⟩
  have hcompl_sub : K \ {a, b} ⊆ S \ {a, b} :=
    Finset.sdiff_subset_sdiff hKS Finset.Subset.rfl
  have hle_mais : (K \ {a, b}).card ≤ hMAIS P {a, b} S :=
    le_hMAIS_of_isAcyclicWrt hcompl_sub hcompl
  have hsdiff_card : (K \ {a, b}).card = K.card - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr habK, Finset.card_pair hab]
  refine ⟨a, b, hab, hpair, habS, ?_⟩
  rw [hStep_of_subset P habS, ← hKcard]
  omega

private lemma exists_pair_of_pos_hMAIS_step {P : SecureIndexCodingProblem n m}
    (hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r) {S' S : Finset (Fin n)}
    (hsub : S' ⊆ S) (hne : S'.Nonempty) (hd : 1 ≤ hMAIS P S' S) :
    ∃ a b : Fin n, a ≠ b ∧ IsAcyclic P {a, b} ∧ {a, b} ⊆ S ∧
      hMAIS P S' S + 1 ≤ hStep P {a, b} S + 2 := by
  obtain ⟨a, haS'⟩ := hne
  obtain ⟨j₁, hj₁⟩ := hreq a
  obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS P S' S
  obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff P K S').mp hKacyc
  obtain ⟨hinj, _, hseq_req⟩ := (isAcyclicSeqWrt_iff P S' seq).mp hseq
  have hKpos : 0 < K.card := by omega
  let b := seq ⟨0, hKpos⟩
  have hbK : b ∈ K :=
    himg ▸ Finset.mem_image_of_mem seq (Finset.mem_univ (⟨0, hKpos⟩ : Fin K.card))
  have hbS_sdiff : b ∈ S \ S' := hKsub hbK
  have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp hbS_sdiff).2 (h ▸ haS')
  obtain ⟨j₂, hj₂_req, hj₂_disj, _⟩ := hseq_req ⟨0, hKpos⟩
  have ha_ns : a ∉ P.side j₂ := Finset.disjoint_left.mp hj₂_disj haS'
  have hpair : IsAcyclic P {a, b} := isAcyclic_pair_of hab ⟨j₁, hj₁⟩ ⟨j₂, hj₂_req, ha_ns⟩
  have habS : ({a, b} : Finset (Fin n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hsub haS',
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hbS_sdiff).1⟩
  have hKb_card : (K.erase b).card = K.card - 1 := Finset.card_erase_of_mem hbK
  have hKb_sub : K.erase b ⊆ S \ {a, b} := by
    intro x hx
    obtain ⟨hxb, hxK⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxS, hxS'⟩ := Finset.mem_sdiff.mp (hKsub hxK)
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxS, fun hxa ↦ hxS' (hxa ▸ haS'), hxb⟩
  have hKb_acyc : IsAcyclicWrt P (K.erase b) {a, b} := by
    rw [isAcyclicWrt_iff]
    let seq' : Fin (K.erase b).card → Fin n := fun t ↦ seq ⟨1 + t.1, by omega⟩
    have himg' : Finset.univ.image seq' = K.erase b := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨fun h ↦ ?_, himg ▸ Finset.mem_image_of_mem seq
          (Finset.mem_univ (⟨1 + t.1, by omega⟩ : Fin K.card))⟩
        have hval : 1 + t.1 = 0 := congrArg Fin.val (hinj h)
        omega
      · rintro ⟨hxb, hxK⟩
        have hx' : x ∈ Finset.univ.image seq := himg.symm ▸ hxK
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
        have hk0 : k.1 ≠ 0 := fun h ↦ hxb (congrArg seq (Fin.ext h))
        refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
        exact congrArg seq (Fin.ext (by change 1 + (k.1 - 1) = k.1; omega))
    refine ⟨seq', himg', (isAcyclicSeqWrt_iff P {a, b} seq').mpr ⟨?_, ?_, fun ℓ ↦ ?_⟩⟩
    · intro x y hxy
      have hval : 1 + x.1 = 1 + y.1 := congrArg Fin.val (hinj hxy)
      exact Fin.ext (by omega)
    · rw [himg', Finset.disjoint_left]
      intro x hx hmem
      exact (Finset.mem_sdiff.mp (hKb_sub hx)).2 hmem
    · obtain ⟨j, hj1, hj2, hj3⟩ := hseq_req ⟨1 + ℓ.1, by omega⟩
      refine ⟨j, hj1, ?_, fun r hr ↦
        hj3 ⟨1 + r.1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.add_le_add_left hr 1))⟩
      rw [Finset.disjoint_left]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact Finset.disjoint_left.mp hj2 haS'
      · rw [Finset.mem_singleton.mp hxb]
        exact hj3 ⟨0, hKpos⟩ (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hle_mais : (K.erase b).card ≤ hMAIS P {a, b} S :=
    le_hMAIS_of_isAcyclicWrt hKb_sub hKb_acyc
  refine ⟨a, b, hab, hpair, habS, ?_⟩
  rw [hStep_of_subset P habS, ← hKcard]
  omega

private lemma getLast?_append_singleton {α : Type*} (L : List α) (x : α) :
    (L ++ [x]).getLast? = some x := by
  induction L with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b tail' => simpa [List.cons_append, List.getLast?_cons_cons] using ih

private lemma exists_gChain_of_two_le_smaisIter {P : SecureIndexCodingProblem n m}
    (hfeas : IsFeasible P) (hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r) :
    ∀ (t : ℕ) {N : Finset (Finset (Fin n))}, N ∈ gSubsets P →
      2 ≤ (smaisStep P)^[t] (smaisInit P) N →
      ∃ (a b : Fin n) (S : Finset (Fin n)) (rest : List (Finset (Fin n))),
        a ≠ b ∧ IsAcyclic P {a, b} ∧ S ∈ N ∧
          IsGChain P ({a, b} :: rest) ∧ ({a, b} :: rest).getLast? = some S ∧
          (smaisStep P)^[t] (smaisInit P) N ≤ chainHeight P ({a, b} :: rest) + 2
  | 0, N, hN, h2 => by
      obtain ⟨S, hS, hsup⟩ :=
        Finset.exists_mem_eq_sup N (gSubsets_elem_nonempty P N hN) (hMAIS P ∅)
      have hS2 : 2 ≤ hMAIS P ∅ S := by
        rw [Function.iterate_zero_apply, smaisInit_apply, hsup] at h2
        exact h2
      obtain ⟨a, b, hab, hpair, habS, hle⟩ := exists_pair_of_two_le_hMAIS_empty hS2
      have hgc : IsGChain P [{a, b}, S] :=
        (isGChain_cons_cons P {a, b} S []).mpr ⟨Or.inr habS, isGChain_singleton P S⟩
      refine ⟨a, b, S, [S], hab, hpair, hS, hgc, rfl, ?_⟩
      rw [Function.iterate_zero_apply, smaisInit_apply, hsup, chainHeight_cons_cons,
        chainHeight_singleton, add_zero]
      exact hle
  | t + 1, N, hN, h2 => by
      rw [Function.iterate_succ_apply', smaisStep_apply] at h2 ⊢
      let G : Finset (Finset (Fin n)) → ℕ := fun N' ↦
        if N' = N then 0
        else ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦
          hMAIS P p.2 p.1 + (smaisStep P)^[t] (smaisInit P) N'
      change 2 ≤ max ((smaisStep P)^[t] (smaisInit P) N) ((gSubsets P).sup G) at h2
      rcases max_choice ((smaisStep P)^[t] (smaisInit P) N) ((gSubsets P).sup G) with hmax | hmax
      · rw [hmax] at h2 ⊢
        exact exists_gChain_of_two_le_smaisIter hfeas hreq t hN h2
      · rw [hmax] at h2 ⊢
        obtain ⟨N', hN', hsup1⟩ := Finset.exists_mem_eq_sup (gSubsets P) ⟨N, hN⟩ G
        rw [hsup1] at h2 ⊢
        have hne : N' ≠ N := by
          intro hEq
          have h0 : G N' = 0 := by simp [G, hEq]
          omega
        have hGN' : G N' =
            ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).sup fun p ↦
              hMAIS P p.2 p.1 + (smaisStep P)^[t] (smaisInit P) N' :=
          ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne
        rw [hGN'] at h2 ⊢
        have hFne : ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at h2
        obtain ⟨p, hp, hsup2⟩ := Finset.exists_mem_eq_sup
          ((N ×ˢ N').filter fun p ↦ p.2 ⊆ p.1) hFne
          fun p ↦ hMAIS P p.2 p.1 + (smaisStep P)^[t] (smaisInit P) N'
        rw [hsup2] at h2 ⊢
        obtain ⟨hp_prod, hsub⟩ := Finset.mem_filter.mp hp
        obtain ⟨hS, hS'⟩ := Finset.mem_product.mp hp_prod
        by_cases hf2 : 2 ≤ (smaisStep P)^[t] (smaisInit P) N'
        · obtain ⟨a, b, S₁', rest', hab, hpair, hS₁', hchain', hlast', hle'⟩ :=
            exists_gChain_of_two_le_smaisIter hfeas hreq t hN' hf2
          have hrel : gRel P S₁' p.2 :=
            gRel_of_gSubsetRel ((gSubsetRel_iff_exists_mem_gSubsets P S₁' p.2).mpr
              ⟨N', hN', hS₁', hS'⟩)
          have hchain2 : IsGChain P [p.2, p.1] :=
            (isGChain_cons_cons P p.2 p.1 []).mpr ⟨Or.inr hsub, isGChain_singleton P p.1⟩
          have hchain_all : IsGChain P (({a, b} :: rest') ++ [p.2, p.1]) :=
            isGChain_append P hchain' hchain2 fun X Y hX hY ↦ by
              have hXeq : X = S₁' := Option.some.inj (hX.symm.trans hlast')
              have hYeq : p.2 = Y := Option.some.inj hY
              subst hXeq; subst hYeq
              exact Or.inl hrel
          have hlast1 : (({a, b} :: rest') ++ [p.2]).getLast? = some p.2 :=
            getLast?_append_singleton ({a, b} :: rest') p.2
          have hlast2 : ({a, b} :: (rest' ++ [p.2, p.1])).getLast? = some p.1 := by
            have heq : {a, b} :: (rest' ++ [p.2, p.1]) =
                (({a, b} :: rest') ++ [p.2]) ++ [p.1] := by simp
            rw [heq]
            exact getLast?_append_singleton _ p.1
          have hht1 := chainHeight_snoc P ({a, b} :: rest') p.2 hlast'
          have hht2 := chainHeight_snoc P (({a, b} :: rest') ++ [p.2]) p.1 hlast1
          have hht_all : chainHeight P ({a, b} :: (rest' ++ [p.2, p.1])) =
              chainHeight P ({a, b} :: rest') + hStep P S₁' p.2 + hMAIS P p.2 p.1 := by
            have hassoc : {a, b} :: (rest' ++ [p.2, p.1]) =
                (({a, b} :: rest') ++ [p.2]) ++ [p.1] := by simp
            rw [hassoc, hht2, hht1, hStep_of_subset P hsub]
          refine ⟨a, b, p.1, rest' ++ [p.2, p.1], hab, hpair, hS,
            by simpa using hchain_all, hlast2, ?_⟩
          rw [hht_all]
          omega
        · have hf1 : (smaisStep P)^[t] (smaisInit P) N' = 1 := by
            have hge1 := one_le_smaisIter_of_mem_gSubsets hfeas hreq t hN'
            omega
          have hd : 1 ≤ hMAIS P p.2 p.1 := by omega
          have hcov' : p.2 ∈ gCovered P := by
            rw [← biUnion_gSubsets]
            exact Finset.mem_biUnion.mpr ⟨N', hN', hS'⟩
          have hS'ne := nonempty_of_mem_gCovered_of_isFeasible hfeas hreq hcov'
          obtain ⟨a, b, hab, hpair, habS, hle⟩ :=
            exists_pair_of_pos_hMAIS_step hreq hsub hS'ne hd
          have hgc : IsGChain P [{a, b}, p.1] :=
            (isGChain_cons_cons P {a, b} p.1 []).mpr ⟨Or.inr habS, isGChain_singleton P p.1⟩
          refine ⟨a, b, p.1, [p.1], hab, hpair, hS, hgc, rfl, ?_⟩
          rw [hf1, chainHeight_cons_cons, chainHeight_singleton, add_zero]
          exact hle

/-- The S-BAC bound is always at least as tight as the S-MAIS bound (`cSBAC P ≤ cSMAIS P`)
for every feasible secure index coding problem in which every message is requested by at least
one party. -/
theorem cSBAC_le_cSMAIS (P : SecureIndexCodingProblem n m) (hfeas : IsFeasible P)
    (hreq : ∀ i : Fin n, ∃ r : Fin m, i ∈ P.req r) :
    cSBAC P ≤ cSMAIS P := by
  have hn : 0 < n := pos_of_isFeasible hfeas
  obtain ⟨r₀, hr₀⟩ := hreq ⟨0, hn⟩
  have hleg : P.HasLegitReceiver := P.hasLegitReceiver_iff.mpr ⟨r₀, ⟨0, hn⟩, hr₀⟩
  have h1le : 1 ≤ smaisMax P := one_le_smaisMax_of_hasLegitReceiver hleg
  by_cases h2 : 2 ≤ smaisMax P
  · suffices hex : ∃ a b : Fin n, a ≠ b ∧ IsAcyclic P {a, b} ∧
        smaisMax P ≤ hSecure P {a, b} + 2 by
      obtain ⟨a, b, hab, hpair, hsec⟩ := hex
      have hsbac : IsSBACChain P [a, b] := isSBACChain_pair_of_isAcyclic hab hpair
      have hle1 : cSBAC P ≤ sbacChainBound P [a, b] := cSBAC_le_sbacChainBound hsbac
      have hpos : (0 : ℝ) < (smaisMax P : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle2 : sbacChainBound P [a, b] ≤ cSMAIS P := by
        have hlen1 : (([a, b].length - 1 : ℕ) : ℝ) = 1 := by simp
        rw [sbacChainBound_def, cSMAIS_def, hlen1, sbacEdgeHeightSum_cons_cons,
          sbacEdgeHeightSum_singleton, add_zero]
        refine one_div_le_one_div_of_le hpos ?_
        have hcast : (smaisMax P : ℝ) ≤ (hSecure P {a, b} : ℝ) + 2 := by exact_mod_cast hsec
        linarith
      exact hle1.trans hle2
    rw [smaisMax_def] at h2 ⊢
    rcases max_choice ((gPartitionRemainder P).sup (hMAIS P ∅))
        ((gSubsets P).sup (smaisVal P)) with hmax | hmax
    · rw [hmax] at h2 ⊢
      have hrem_ne : (gPartitionRemainder P).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at h2
      obtain ⟨S, _, hsup⟩ :=
        Finset.exists_mem_eq_sup (gPartitionRemainder P) hrem_ne (hMAIS P ∅)
      rw [hsup] at h2 ⊢
      obtain ⟨a, b, hab, hpair, habS, hle⟩ := exists_pair_of_two_le_hMAIS_empty h2
      have hchain : IsGChain P [{a, b}, S] :=
        (isGChain_cons_cons P {a, b} S []).mpr ⟨Or.inr habS, isGChain_singleton P S⟩
      have hsec := chainHeight_le_hSecure_of_isFeasible hfeas hchain
      simp only [chainHeight_cons_cons, chainHeight_singleton, add_zero] at hsec
      exact ⟨a, b, hab, hpair, hle.trans (Nat.add_le_add_right hsec 2)⟩
    · rw [hmax] at h2 ⊢
      have hsub_ne : (gSubsets P).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at h2
      obtain ⟨N, hN, hsup⟩ := Finset.exists_mem_eq_sup (gSubsets P) hsub_ne (smaisVal P)
      rw [hsup] at h2 ⊢
      rw [smaisVal_apply] at h2 ⊢
      obtain ⟨a, b, _, rest, hab, hpair, _, hchain, _, hle⟩ :=
        exists_gChain_of_two_le_smaisIter hfeas hreq (gSubsets P).card hN h2
      have hsec := chainHeight_le_hSecure_of_isFeasible hfeas hchain
      exact ⟨a, b, hab, hpair, hle.trans (Nat.add_le_add_right hsec 2)⟩
  · have heq1 : smaisMax P = 1 := by omega
    rw [cSMAIS_def, heq1, Nat.cast_one, div_one]
    exact cSBAC_le_one P

end Proposition3

end Papers.arxiv_2105_07211

end
