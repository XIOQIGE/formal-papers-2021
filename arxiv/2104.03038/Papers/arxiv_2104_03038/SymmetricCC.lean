module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.CombinatorialComplexity
public import Papers.arxiv_2104_03038.SymmetricSC
public import Papers.arxiv_2104_03038.TopologicalComplexity

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Order.Chain
import TauCeti.Topology.Circle.Degree

/-!
# Symmetric Combinatorial Complexity and Theorem B

Formalizes Section 4.2 (Theorem 4.11), Section 4.3 (Tanaka $n = 2$ comparison, Lemma 4.18(i),
Definition 4.19, Theorem 4.20 / Theorem B), and a nontrivial connected finite-space witness
($\mathsf{CC}^\Sigma_n = \mathsf{SC}^\Sigma_n = \mathsf{TC}^\Sigma_n \ge 2$) for Amit Kumar Paul
and Debasis Sen, *Simplicial and combinatorial versions of higher symmetric topological complexity*
(`arXiv:2104.03038`, v1), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03038».pathConnectedSpace_alexandrovSpace_of_connectedSpace`: connected
  Alexandrov preorders are path-connected (Section 4.1).
- `Papers.«arxiv-2104.03038».starFenceTwoOrderIso` and
  `Papers.«arxiv-2104.03038».symmetricCCLevelStage_two_eq_tanaka`: Tanaka's $n = 2$ fence-reversal
  characterization $\mathsf{CC}^{\Sigma,r}_{2,m}(P)$ for even $m$.
- `Papers.«arxiv-2104.03038».combinatorialComplexity_eq_simplicialComplexity` and
  `Papers.«arxiv-2104.03038».combinatorialComplexity_eq_topologicalComplexity`: non-symmetric
  equality $\mathsf{CC}_n(P) = \mathsf{SC}_n(\mathcal{K}(P)) = \mathsf{TC}_n(|\mathcal{K}(P)|)$
  (Theorem 4.11).
- `Papers.«arxiv-2104.03038».symmetricSCStage_le_symmetricCCStage`:
  $\mathsf{SC}^\Sigma_n(\mathcal{K}(P)) \le \mathsf{SC}^{\Sigma,r}_n(\mathcal{K}(P)) \le
  \mathsf{CC}^{\Sigma,r}_n(P)$ (Lemma 4.18(i)).
- `Papers.«arxiv-2104.03038».symmetricCC`,
  `Papers.«arxiv-2104.03038».symmetricCC_eq_symmetricSC`,
  `Papers.«arxiv-2104.03038».symmetricCC_eq_symmetricTC`: stabilized symmetric combinatorial
  complexity $\mathsf{CC}^\Sigma_n(P)$ and Theorem B (Definition 4.19, Theorem 4.20).
- `Papers.«arxiv-2104.03038».CrownPoset` and
  `Papers.«arxiv-2104.03038».two_le_symmetricCC_crownPoset`: connected finite $4$-element crown
  poset with non-contractible realization $|\mathcal{K}(P)| \simeq S^1$, jointly verifying all
  hypotheses of Theorem B with invariants $\ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`), Section 4.1 (line 597),
  Section 4.2 (Theorem 4.11, lines 732–734), and Section 4.3 (lines 740–742, Lemma
  `\label{cc geq sc}` (i), Definition lines 830–833, Theorem `\label{thm sym cc sym tc equal}`).
-/

public section

open Set Finset Topology Filter
open TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
  (orderComplex mem_orderComplex_iff orderComplexMap orderComplexMap_apply)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (faceOrderHom coe_faceOrderHom_apply)

namespace Papers.arxiv_2104_03038

open AlexandrovSpace OrderedSimplicialComplex

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### 1. Connected Alexandrov Spaces and Non-Vacuous Combinatorial Complexity Bounds -/

section ConnectedPosets

private noncomputable def stepPath {P : Type*} [Preorder P] {a b : AlexandrovSpace P}
    (h : a ≤ b) : Path a b where
  toFun t := if (t : ℝ) < 1 then a else b
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    by_cases hb : b ∈ U
    · have ha : a ∈ U := (isOpen_alexandrovSpace_iff_forall.mp hU) b a hb h
      rw [show (fun t : unitInterval ↦ if (t : ℝ) < 1 then a else b) ⁻¹' U = Set.univ by
        ext t; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs <;> assumption]
      exact isOpen_univ
    · by_cases ha : a ∈ U
      · rw [show (fun t : unitInterval ↦ if (t : ℝ) < 1 then a else b) ⁻¹' U =
            {t : unitInterval | (t : ℝ) < 1} by
          ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          split_ifs with hlt <;> simp [ha, hb, hlt]]
        exact isOpen_lt continuous_subtype_val continuous_const
      · rw [show (fun t : unitInterval ↦ if (t : ℝ) < 1 then a else b) ⁻¹' U = ∅ by
          ext t; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> assumption]
        exact isOpen_empty
  source' := ite_eq_left_iff.mpr fun h0 ↦ absurd (by norm_num) h0
  target' := ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (lt_irrefl 1)

private theorem joined_of_le_alexandrovSpace {P : Type*} [Preorder P]
    {a b : AlexandrovSpace P} (h : a ≤ b) : Joined a b :=
  ⟨stepPath h⟩

/-- Every connected Alexandrov preordered space is path-connected. -/
theorem pathConnectedSpace_alexandrovSpace_of_connectedSpace {P : Type*} [Preorder P]
    [ConnectedSpace (AlexandrovSpace P)] : PathConnectedSpace (AlexandrovSpace P) := by
  let x₀ : AlexandrovSpace P := Classical.arbitrary (AlexandrovSpace P)
  let S : Set (AlexandrovSpace P) := {y | Joined x₀ y}
  have hS_open : IsOpen S := isOpen_alexandrovSpace_iff_forall.mpr fun y z hy hyz ↦
    hy.trans (joined_of_le_alexandrovSpace hyz).symm
  have hS_closed : IsClosed S := isOpen_compl_iff.mp <|
    isOpen_alexandrovSpace_iff_forall.mpr fun y z hy hyz hz ↦
      hy (hz.trans (joined_of_le_alexandrovSpace hyz))
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, Joined.refl x₀⟩
  refine ⟨⟨x₀⟩, fun x y ↦ ?_⟩
  have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
  have hy : y ∈ S := hS_univ ▸ Set.mem_univ y
  exact hx.symm.trans hy

private theorem nonempty_iterSubdiv_orderComplex {P : Type*} [PartialOrder P]
    [Nonempty P] (n : ℕ) : ∀ r : ℕ, Nonempty (IterSubdivVertex (orderComplex (Fin n → P)) r)
  | 0 => ⟨fun _ ↦ Classical.arbitrary P⟩
  | r + 1 =>
    let ⟨v⟩ := nonempty_iterSubdiv_orderComplex n r
    ⟨⟨{v}, (iterSubdiv (orderComplex (Fin n → P)) r).singleton_mem v⟩⟩

/-- For a nonempty poset $P$, every stage satisfies $\mathsf{CC}_n^r(P) \ge 1$. -/
theorem one_le_combinatorialComplexityStage {P : Type*} [PartialOrder P] [Nonempty P]
    (n r : ℕ) : 1 ≤ combinatorialComplexityStage P n r := by
  have : Nonempty (IterSubdivVertex (orderComplex (Fin n → P)) r) :=
    nonempty_iterSubdiv_orderComplex n r
  rw [combinatorialComplexityStage_def]
  refine le_sInf ?_
  rintro k ⟨k_nat, m, Q, _, rfl, _, _, hcov, _⟩
  by_contra hlt
  obtain rfl : k_nat = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt))
  exact absurd (hcov ▸ Set.mem_univ _ : ofPoset (Classical.arbitrary _) ∈ ⋃ i : Fin 0, Q i)
    (by simp)

/-- Stage upper bound $\mathsf{CC}_n(P) \le \mathsf{CC}_n^r(P)$. -/
theorem combinatorialComplexity_le_stage (P : Type*) [PartialOrder P] (n r : ℕ) :
    combinatorialComplexity P n ≤ combinatorialComplexityStage P n r := by
  rw [combinatorialComplexity_def]; exact iInf_le _ r

/-- For a nonempty poset $P$, $\mathsf{CC}_n(P) \ge 1$. -/
theorem one_le_combinatorialComplexity {P : Type*} [PartialOrder P] [Nonempty P]
    (n : ℕ) : 1 ≤ combinatorialComplexity P n := by
  rw [combinatorialComplexity_def]; exact le_iInf fun r ↦ one_le_combinatorialComplexityStage n r

end ConnectedPosets

/-! ### 2. Tanaka's $n = 2$ Symmetric Combinatorial Complexity Comparison -/

section TanakaComparison

/-- For even $m$, canonical order isomorphism $J_{2, m} \simeq_o J_{2m}$ placing $0 \in J_{2,m}$
at midpoint $m \in J_{2m}$, branch $0$ decreasing to $0$, and branch $1$ increasing to $2m$. -/
def starFenceTwoOrderIso {m : ℕ} (hm : Even m) : StarFencePoset 2 m ≃o FencePoset (2 * m) where
  toFun w := match w.toOption with
    | none => FencePoset.mk ⟨m, by omega⟩
    | some (k, 0) => FencePoset.mk ⟨m - (k.1 + 1), by omega⟩
    | some (k, 1) => FencePoset.mk ⟨m + (k.1 + 1), by omega⟩
  invFun x :=
    if hlt : x.val.1 < m then StarFencePoset.ofOption (some (⟨m - 1 - x.val.1, by omega⟩, 0))
    else if hgt : m < x.val.1 then StarFencePoset.ofOption (some (⟨x.val.1 - m - 1, by omega⟩, 1))
    else StarFencePoset.ofOption none
  left_inv w := by
    rcases w with ⟨_ | ⟨k, j⟩⟩
    · simp
    · fin_cases j <;> dsimp only
      · have h1 : m - (k.1 + 1) < m := by omega
        simp only [h1, ↓reduceDIte]
        exact StarFencePoset.ext (congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) rfl))
      · have h1 : ¬ m + (k.1 + 1) < m := by omega
        have h2 : m < m + (k.1 + 1) := by omega
        simp only [h1, ↓reduceDIte, h2]
        exact StarFencePoset.ext (congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) rfl))
  right_inv x := by
    dsimp only; split_ifs with hlt hgt
    · ext; dsimp; omega
    · ext; dsimp; omega
    · ext; dsimp; omega
  map_rel_iff' {a b} := by
    obtain ⟨r, hr⟩ := hm
    have hevM : Even m := ⟨r, hr⟩
    have hle_eq {i j : Fin (2 * m + 1)} :
        (FencePoset.mk i : FencePoset (2 * m)) ≤ FencePoset.mk j ↔
          i.1 = j.1 ∨ (Even i.1 ∧ (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1)) := by
      rw [FencePoset.le_iff]
      constructor <;> rintro (h | ⟨hev, hs⟩)
      · exact Or.inl (congrArg (fun x : FencePoset (2 * m) ↦ x.val.1) h)
      · exact Or.inr ⟨hev, hs⟩
      · exact Or.inl (FencePoset.ext (Fin.ext h))
      · exact Or.inr ⟨hev, hs⟩
    have hsucc_eq {k₁ k₂ : Fin m} :
        (FencePoset.mk k₁.succ : FencePoset m) ≤ FencePoset.mk k₂.succ ↔
          k₁.1 = k₂.1 ∨ (Even (k₁.1 + 1) ∧ (k₂.1 + 1 = k₁.1 + 2 ∨ k₁.1 + 1 = k₂.1 + 2)) := by
      rw [FencePoset.le_iff]
      constructor <;> rintro (h | ⟨hev, hs⟩)
      · exact Or.inl (by
          have := congrArg (fun x : FencePoset m ↦ x.val.1) h; simp only [Fin.val_succ] at this
          omega)
      · exact Or.inr ⟨by simpa using hev, by simpa only [Fin.val_succ] using hs⟩
      · exact Or.inl (FencePoset.ext (Fin.ext (by simp [h])))
      · exact Or.inr ⟨by simpa using hev, by simpa only [Fin.val_succ] using hs⟩
    rcases a with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases b with ⟨_ | ⟨k₂, j₂⟩⟩
    · simp
    · have hk₂ := k₂.isLt
      fin_cases j₂ <;> dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      · rw [hle_eq, StarFencePoset.none_le_some_iff]
        constructor
        · rintro (h | ⟨_, h1 | h1⟩) <;> dsimp at * <;> omega
        · intro hk; exact Or.inr ⟨hevM, Or.inr (by dsimp; omega)⟩
      · rw [hle_eq, StarFencePoset.none_le_some_iff]
        constructor
        · rintro (h | ⟨_, h1 | h1⟩) <;> dsimp at * <;> omega
        · intro hk; exact Or.inr ⟨hevM, Or.inl (by dsimp; omega)⟩
    · have hk₁ := k₁.isLt
      fin_cases j₁ <;> dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      · change _ ↔ StarFencePoset.ofOption (some (k₁, 0)) ≤ StarFencePoset.ofOption none
        rw [hle_eq]
        exact ⟨fun h ↦ by rcases h with h | ⟨⟨s, hs⟩, h1 | h1⟩ <;> dsimp at * <;> omega,
          fun h ↦ False.elim h⟩
      · change _ ↔ StarFencePoset.ofOption (some (k₁, 1)) ≤ StarFencePoset.ofOption none
        rw [hle_eq]
        exact ⟨fun h ↦ by rcases h with h | ⟨⟨s, hs⟩, h1 | h1⟩ <;> dsimp at * <;> omega,
          fun h ↦ False.elim h⟩
    · have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      · rw [hle_eq, StarFencePoset.some_le_some_iff, hsucc_eq]
        simp only [true_and]; constructor
        · rintro (h | ⟨⟨s, hs⟩, h1 | h1⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨⟨r - s, by omega⟩, by omega⟩
          · exact Or.inr ⟨⟨r - s, by omega⟩, by omega⟩
        · rintro (h | ⟨⟨s, hs⟩, h1 | h1⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨⟨r - s, by omega⟩, by omega⟩
          · exact Or.inr ⟨⟨r - s, by omega⟩, by omega⟩
      · rw [hle_eq, StarFencePoset.some_le_some_iff]
        refine ⟨fun h ↦ by rcases h with h | ⟨⟨s, hs⟩, h1 | h1⟩ <;> dsimp at * <;> omega,
          fun ⟨h, _⟩ ↦ by cases h⟩
      · rw [hle_eq, StarFencePoset.some_le_some_iff]
        refine ⟨fun h ↦ by rcases h with h | ⟨⟨s, hs⟩, h1 | h1⟩ <;> dsimp at * <;> omega,
          fun ⟨h, _⟩ ↦ by cases h⟩
      · rw [hle_eq, StarFencePoset.some_le_some_iff, hsucc_eq]
        simp only [true_and]; constructor
        · rintro (h | ⟨⟨s, hs⟩, h1 | h1⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨⟨s - r, by omega⟩, by omega⟩
          · exact Or.inr ⟨⟨s - r, by omega⟩, by omega⟩
        · rintro (h | ⟨⟨s, hs⟩, h1 | h1⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨⟨r + s, by omega⟩, by omega⟩
          · exact Or.inr ⟨⟨r + s, by omega⟩, by omega⟩

@[simp] theorem starFenceTwoOrderIso_endpoint_zero {m : ℕ} (hm : Even m) :
    starFenceTwoOrderIso hm (starFenceEndpoint 2 m 0) = FencePoset.mk 0 := by
  cases m with
  | zero => rw [starFenceEndpoint_zero]; apply FencePoset.ext; apply Fin.ext; rfl
  | succ m' =>
    rw [starFenceEndpoint_succ]; apply FencePoset.ext; apply Fin.ext
    change m' + 1 - (m' + 1) = 0; omega

@[simp] theorem starFenceTwoOrderIso_endpoint_one {m : ℕ} (hm : Even m) :
    starFenceTwoOrderIso hm (starFenceEndpoint 2 m 1) = FencePoset.mk (Fin.last (2 * m)) := by
  cases m with
  | zero => rw [starFenceEndpoint_zero]; apply FencePoset.ext; apply Fin.ext; rfl
  | succ m' =>
    rw [starFenceEndpoint_succ]; apply FencePoset.ext; apply Fin.ext
    change (m' + 1) + (m' + 1) = 2 * (m' + 1); omega

theorem starFenceTwoOrderIso_swap {m : ℕ} (hm : Even m) (w : StarFencePoset 2 m) :
    starFenceTwoOrderIso hm (starFencePermAct (Equiv.swap 0 1) w) =
      FencePoset.revOrderIso (even_two_mul m) (starFenceTwoOrderIso hm w) := by
  rcases w with ⟨_ | ⟨k, j⟩⟩
  · simp only [starFencePermAct_none, FencePoset.revOrderIso_apply]
    apply FencePoset.ext; apply Fin.ext
    simp only [starFenceTwoOrderIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Fin.val_rev]
    omega
  · have hk := k.isLt
    fin_cases j <;> apply FencePoset.ext <;> apply Fin.ext
    · change (starFenceTwoOrderIso hm (starFencePermAct (Equiv.swap 0 1)
          (StarFencePoset.ofOption (some (k, 0))))).val.1 =
        (FencePoset.revOrderIso (even_two_mul m) (starFenceTwoOrderIso hm
          (StarFencePoset.ofOption (some (k, 0))))).val.1
      simp [starFenceTwoOrderIso, Fin.val_rev]; omega
    · change (starFenceTwoOrderIso hm (starFencePermAct (Equiv.swap 0 1)
          (StarFencePoset.ofOption (some (k, 1))))).val.1 =
        (FencePoset.revOrderIso (even_two_mul m) (starFenceTwoOrderIso hm
          (StarFencePoset.ofOption (some (k, 1))))).val.1
      simp [starFenceTwoOrderIso, Fin.val_rev]; omega

/-- Compatibility of `fencePathEvalMap` and `combPathEvalMap` under `starFenceTwoOrderIso`. -/
theorem fencePathEvalMap_comp_starFenceTwoOrderIso (P : Type*) [PartialOrder P] {m : ℕ}
    (hm : Even m) (γ : FencePoset (2 * m) →o P) :
    combPathEvalMap P 2 m (γ.comp ⟨starFenceTwoOrderIso hm, (starFenceTwoOrderIso hm).monotone⟩) =
      ![(fencePathEvalMap P (2 * m) γ).1, (fencePathEvalMap P (2 * m) γ).2] := by
  ext j; fin_cases j <;> simp

/-- For even $m$, $\mathsf{CC}_{2,m}^{\Sigma,r}(P)$ coincides with Tanaka's
$\mathbb{Z}_2$-equivariant fence-path formulation on $J_{2m}$. -/
theorem symmetricCCLevelStage_two_eq_tanaka (P : Type*) [PartialOrder P] (r : ℕ) {m : ℕ}
    (hm : Even m) :
    symmetricCCLevelStage P 2 r m =
      sInf {k : ℕ∞ | ∃ (k_nat : ℕ)
        (Q : Fin k_nat → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin 2 → P)) r)))
        (s : ∀ i : Fin k_nat,
          {v : IterSubdivVertex (orderComplex (Fin 2 → P)) r // ofPoset v ∈ Q i} →o
            (FencePoset (2 * m) →o P))
        (hinv : ∀ i, IsActionInvariant
          (fun g x ↦ ofPoset (iterSubdivPosetPermAct P 2 r g x.toPoset)) (Q i)),
        (k : ℕ∞) = k_nat ∧ (∀ i, IsOpen (Q i)) ∧ (⋃ i, Q i) = Set.univ ∧
        (∀ (i : Fin k_nat) (v), fencePathEvalMap P (2 * m) (s i v) =
          (tauPowerMap P 2 r v.1 0, tauPowerMap P 2 r v.1 1)) ∧
        (∀ (i : Fin k_nat) (v), s i (subposetPermAct (hinv i) (Equiv.swap 0 1) v) =
          (s i v).comp ⟨FencePoset.revOrderIso (even_two_mul m),
            (FencePoset.revOrderIso (even_two_mul m)).monotone⟩)} := by
  let e : StarFencePoset 2 m ≃o FencePoset (2 * m) := starFenceTwoOrderIso hm
  let eHom : StarFencePoset 2 m →o FencePoset (2 * m) := ⟨e, e.monotone⟩
  let eSymmHom : FencePoset (2 * m) →o StarFencePoset 2 m := ⟨e.symm, e.symm.monotone⟩
  have hperm2 : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide
  rw [symmetricCCLevelStage_def]; apply le_antisymm <;> refine sInf_le_sInf ?_
  · rintro k ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, hsec, hswap⟩
    let s' : ∀ i : Fin k_nat,
        {v : IterSubdivVertex (orderComplex (Fin 2 → P)) r // ofPoset v ∈ Q i} →o
          (StarFencePoset 2 m →o P) := fun i ↦
      ⟨fun v ↦ (s i v).comp eHom, fun _ _ hv w ↦ (s i).monotone hv (eHom w)⟩
    refine ⟨k_nat, Q, s', hinv, rfl, hopen, hcov, fun i v ↦ ?_, fun i g v ↦ ?_⟩
    · change combPathEvalMap P 2 m ((s i v).comp eHom) = tauPowerMap P 2 r v.1
      rw [fencePathEvalMap_comp_starFenceTwoOrderIso P hm (s i v), hsec i v]
      ext j; fin_cases j <;> rfl
    · rcases hperm2 g with rfl | rfl
      · simp
      · ext w
        change s i (subposetPermAct (hinv i) (Equiv.swap 0 1) v) (e w) =
          starFenceFunPermAct (Equiv.swap 0 1) ((s i v).comp eHom) w
        rw [hswap i v, starFenceFunPermAct_apply, show (Equiv.swap (0 : Fin 2) 1)⁻¹ =
          Equiv.swap 0 1 from Equiv.symm_swap 0 1]
        exact congrArg (s i v) (starFenceTwoOrderIso_swap hm w).symm
  · rintro k ⟨k_nat, Q, s, hinv, rfl, hopen, hcov, hsec, heq⟩
    let s' : ∀ i : Fin k_nat,
        {v : IterSubdivVertex (orderComplex (Fin 2 → P)) r // ofPoset v ∈ Q i} →o
          (FencePoset (2 * m) →o P) := fun i ↦
      ⟨fun v ↦ (s i v).comp eSymmHom, fun _ _ hv w ↦ (s i).monotone hv (eSymmHom w)⟩
    refine ⟨k_nat, Q, s', hinv, rfl, hopen, hcov, fun i v ↦ ?_, fun i v ↦ ?_⟩
    · have h0 := congrFun (hsec i v) 0; have h1 := congrFun (hsec i v) 1
      rw [combPathEvalMap_apply] at h0 h1
      rw [fencePathEvalMap_apply]
      ext
      · change s i v (e.symm ⟨0⟩) = tauPowerMap P 2 r v.1 0
        rw [show e.symm ⟨0⟩ = starFenceEndpoint 2 m 0 from e.symm_apply_eq.mpr
          (starFenceTwoOrderIso_endpoint_zero hm).symm]
        exact h0
      · change s i v (e.symm ⟨Fin.last (2 * m)⟩) = tauPowerMap P 2 r v.1 1
        rw [show e.symm ⟨Fin.last (2 * m)⟩ = starFenceEndpoint 2 m 1 from e.symm_apply_eq.mpr
          (starFenceTwoOrderIso_endpoint_one hm).symm]
        exact h1
    · ext w
      change s i (subposetPermAct (hinv i) (Equiv.swap 0 1) v) (e.symm w) =
        s i v (e.symm (FencePoset.revOrderIso (even_two_mul m) w))
      rw [heq i (Equiv.swap 0 1) v, starFenceFunPermAct_apply, show (Equiv.swap (0 : Fin 2) 1)⁻¹ =
        Equiv.swap 0 1 from Equiv.symm_swap 0 1]
      exact congrArg (s i v) (e.eq_symm_apply.mpr
        ((starFenceTwoOrderIso_swap hm (e.symm w)).trans
          (congrArg (FencePoset.revOrderIso (even_two_mul m)) (e.apply_symm_apply w))))

end TanakaComparison

/-! ### 3. Order-Complex / Power Bridges, Non-Symmetric Theorem, Lemma 4.18(i), and Theorem B -/

section ComplexityBridges

private lemma posetSubcomplex_mem_cover {W : Type*} [PartialOrder W]
    (S : AbstractSimplicialComplex W) (hS : S = orderComplex W) {m : ℕ}
    {Q : Fin m → Set (AlexandrovSpace W)} (hopen : ∀ i, IsOpen (Q i))
    (hcov : (⋃ i, Q i) = Set.univ) {σ : Finset W} (hσ : σ ∈ S) :
    ∃ i, σ ∈ S ∧ ∀ v ∈ σ, ofPoset v ∈ Q i := by
  subst hS
  have hσ' := mem_orderComplex_iff.mp hσ
  have hch : IsChain (· ≤ ·) (σ : Set W) := hσ'.2
  obtain ⟨vmax, _, hmax_le⟩ :=
    hch.exists_isGreatest σ.finite_toSet (Finset.coe_nonempty.mpr hσ'.1)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ▸ Set.mem_univ (ofPoset vmax))
  refine ⟨i, mem_orderComplex_iff.mpr hσ', fun v hv ↦ ?_⟩
  exact (isOpen_alexandrovSpace_iff_forall.mp (hopen i)) (ofPoset vmax) (ofPoset v) hi
    (hmax_le (mem_coe.mpr hv))

private def posetSubcomplex {W : Type*}
    (S : AbstractSimplicialComplex W) (Q : Set (AlexandrovSpace W)) :
    PreAbstractSimplicialComplex W where
  faces := {σ | σ ∈ S ∧ ∀ v ∈ σ, ofPoset v ∈ Q}
  isRelLowerSet_faces := fun {_} ⟨hσ, hq⟩ ↦
    ⟨(S.isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      ⟨(S.isRelLowerSet_faces hσ).2 hτσ hτ, fun v hv ↦ hq v (hτσ hv)⟩⟩

private def castAlexSet {P : Type*} [PartialOrder P] {n r : ℕ}
    (Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r))) :
    Set (AlexandrovSpace (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)) := Q

private lemma posetSubcomplex_mem_cover_cast {P : Type*} [PartialOrder P] {n r m : ℕ}
    (S : AbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r)
    {Q : Fin m → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r))}
    (hopen : ∀ i, IsOpen (Q i)) (hcov : (⋃ i, Q i) = Set.univ)
    {σ : Finset (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)} (hσ : σ ∈ S) :
    ∃ i, σ ∈ posetSubcomplex S (castAlexSet (Q i)) := by
  subst hS
  have hS' : iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r =
      orderComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :=
    (orderComplex_iterSubdivVertex_eq (Fin n → P) r).symm
  let Q' : Fin m → Set (AlexandrovSpace (IterSubdivVertex
      (ofOrderComplex (Fin n → P)).toComplex r)) := fun i ↦ castAlexSet (Q i)
  exact posetSubcomplex_mem_cover _ hS' hopen hcov hσ

private def vertexComplexToOrderSubposetCast {P : Type*} [PartialOrder P] [DecidableEq P]
    {n r : ℕ} (Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r))) :
    (posetSubcomplex (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r)
        (castAlexSet Q)).vertexComplex →ₛ
      orderComplex {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q} where
  toFun v := ⟨v.1, ((mem_vertices.mp v.2).2 v.1 (Finset.mem_singleton_self v.1))⟩
  map_face' τ hτ := by
    have hS' : iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r =
        orderComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :=
      (orderComplex_iterSubdivVertex_eq (Fin n → P) r).symm
    have hτ₁ : Finset.image Subtype.val τ ∈
        orderComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :=
      hS' ▸ (mem_vertexComplex.mp hτ).1
    rw [mem_orderComplex_iff] at hτ₁
    refine mem_orderComplex_iff.mpr
      ⟨Finset.image_nonempty.mpr (Finset.image_nonempty.mp hτ₁.1), ?_⟩
    rintro _ ha _ hb _
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a, haτ, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨b, hbτ, rfl⟩
    exact hτ₁.2.total (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val haτ))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hbτ))

private lemma mem_iterSubdivPosetPermAct_succ {P : Type*} [PartialOrder P] (n r : ℕ)
    (g : Equiv.Perm (Fin n)) (σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))
    (w : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    w ∈ (iterSubdivPosetPermAct P n (r + 1) g σ).1 ↔
      ∃ v ∈ σ.1, iterSubdivPosetPermAct P n r g v = w := by
  classical
  let hact := (isOrderedSimplicialComplexAction_orderComplexPower P n).toSimplicial
  let σ' : 𝒳(iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) := σ
  let w' : IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r := w
  have h1 : (iterSubdivPosetPermAct P n (r + 1) g σ).1 =
      (facePermAct (iterSubdivAction hact r).2 g σ').1 := by
    rw [iterSubdivPosetPermAct_apply, iterSubdivAction_succ_fst]
  have hmem : w' ∈ (facePermAct (iterSubdivAction hact r).2 g σ').1 ↔
      ∃ v ∈ σ'.1, (iterSubdivAction hact r).1 g v = w' :=
    mem_facePermAct_iff (iterSubdivAction hact r).2 g σ' w'
  refine (Finset.ext_iff.mp h1 w').trans (hmem.trans ?_)
  simp_rw [iterSubdivPosetPermAct_apply]; rfl

private def toOfOrderSubdivFinset {P : Type*} [PartialOrder P] {n r : ℕ}
    (σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1)) :
    Finset (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) := σ.1

private lemma mem_toOfOrderSubdivFinset_permAct {P : Type*} [PartialOrder P] (n r : ℕ)
    (g : Equiv.Perm (Fin n)) (σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))
    (w : IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :
    w ∈ toOfOrderSubdivFinset (iterSubdivPosetPermAct P n (r + 1) g σ) ↔
      ∃ v ∈ toOfOrderSubdivFinset σ,
        (iterSubdivPosetPermAct P n r g v :
          IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) = w :=
  mem_iterSubdivPosetPermAct_succ n r g σ w

private noncomputable def subcomplexFaceFinset {P : Type*} [PartialOrder P] {n r : ℕ}
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (s : Finset (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)) :
    Finset L.vertices :=
  let _ := Classical.decPred (· ∈ L.vertices)
  s.subtype (· ∈ L.vertices)

private lemma mem_subcomplexFaceFinset {P : Type*} [PartialOrder P] {n r : ℕ}
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (s : Finset (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (v : L.vertices) :
    v ∈ subcomplexFaceFinset L s ↔ v.1 ∈ s := by
  let _ := Classical.decPred (· ∈ L.vertices)
  exact Finset.mem_subtype

private lemma iterSubdivAction_eq_permAct {P : Type*} [PartialOrder P] (n r : ℕ)
    (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) (ofOrderComplex (Fin n → P)))
    (g : Equiv.Perm (Fin n)) (v : IterSubdivVertex (orderComplex (Fin n → P)) r) :
    (iterSubdivAction hactM.toSimplicial r).1 g v = iterSubdivPosetPermAct P n r g v := by
  obtain rfl := Subsingleton.elim hactM (isOrderedSimplicialComplexAction_orderComplexPower P n)
  rw [iterSubdivPosetPermAct_apply]

private theorem combProj_eq_proj_comp_approx {P : Type*} [PartialOrder P] {n : ℕ}
    [DecidableEq P] (r : ℕ)
    (proj : Fin n → ((ofOrderComplex (Fin n → P)).toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j) (j : Fin n)
    (v : IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :
    ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)) v =
      combProj P n r j v := by
  let v' : IterSubdivVertex (orderComplex (Fin n → P)) r := v
  have h1 : ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)) v =
      iterOrderedApproxId (ofOrderComplex (Fin n → P)) r v j := by
    rw [SimplicialMap.comp_apply, hproj j]
  have h2 : combProj P n r j v' = (orderComplexMap (iterPosetApproxId (Fin n → P) r)) v' j := by
    rw [combProj_apply, tauPowerMap_apply, orderComplexMap_apply]
  exact h1.trans ((congrFun (congrFun (coe_orderComplexMap_iterPosetApproxId (Fin n → P) r)
    v') j).symm.trans h2.symm)

private lemma combProj_incl_eq {P : Type*} [PartialOrder P] [DecidableEq P] {n r : ℕ}
    (proj : Fin n → ((ofOrderComplex (Fin n → P)).toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j)
    (Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
    (hL : posetSubcomplex (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (castAlexSet Q) ≤
      (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r).toPreAbstractSimplicialComplex)
    (j : Fin n) :
    (orderComplexMap (restrictOrderHom Q (combProj P n r j))).comp
        (vertexComplexToOrderSubposetCast Q) =
      ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
        (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) hL) :=
  DFunLike.ext _ _ fun v ↦ by
    rw [SimplicialMap.comp_apply, orderComplexMap_apply, restrictOrderHom_apply,
      SimplicialMap.comp_apply, vertexComplexInclusion_apply]
    change combProj P n r j v.1 =
      ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)) v.1
    exact (combProj_eq_proj_comp_approx r proj hproj j v.1).symm

private lemma vertexComplexToOrderSubposetCast_equivariant {P : Type*} [PartialOrder P]
    [DecidableEq P] {n r : ℕ}
    (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) (ofOrderComplex (Fin n → P)))
    (Q : Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) r)))
    (hQinv : IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n r g x.toPoset)) Q)
    (hLinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄,
      σ ∈ posetSubcomplex (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (castAlexSet Q) →
        σ.image ((iterSubdivAction hactM.toSimplicial r).1 g) ∈
          posetSubcomplex (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (castAlexSet Q)) :
    IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (vertexSubAction hLinv)
      (fun g v ↦ subposetPermAct hQinv g v) (vertexComplexToOrderSubposetCast Q) :=
  (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g v ↦ Subtype.ext <| by
    have hv : (vertexSubAction hLinv g v).1 = (iterSubdivAction hactM.toSimplicial r).1 g v.1 :=
      vertexSubAction_coe hLinv g v
    have hact : (iterSubdivAction hactM.toSimplicial r).1 g v.1 =
        iterSubdivPosetPermAct P n r g v.1 := iterSubdivAction_eq_permAct n r hactM g v.1
    have hs : (subposetPermAct hQinv g (vertexComplexToOrderSubposetCast Q v)).1 =
        iterSubdivPosetPermAct P n r g v.1 := subposetPermAct_coe hQinv g _
    exact (hv.trans hact).trans hs.symm

private lemma monotone_iterOrderedApproxId_orderComplex {P : Type*} [PartialOrder P] {n : ℕ}
    [DecidableEq P] (r : ℕ) :
    Monotone (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r) := by
  intro a b hab
  have heq := coe_orderComplexMap_iterPosetApproxId (Fin n → P) r
  have ha : iterOrderedApproxId (ofOrderComplex (Fin n → P)) r a =
      iterPosetApproxId (Fin n → P) r a :=
    (congrFun heq a).symm.trans (orderComplexMap_apply _ a)
  have hb : iterOrderedApproxId (ofOrderComplex (Fin n → P)) r b =
      iterPosetApproxId (Fin n → P) r b :=
    (congrFun heq b).symm.trans (orderComplexMap_apply _ b)
  rw [ha, hb]; exact (iterPosetApproxId (Fin n → P) r).monotone hab

private def facePosetOfSubcomplex {P : Type*} [PartialOrder P] {n r : ℕ}
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)) :
    Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))) :=
  {σ | σ.toPoset.1 ∈ L}

private lemma isOpen_facePosetOfSubcomplex {P : Type*} [PartialOrder P] {n r : ℕ}
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)) :
    IsOpen (facePosetOfSubcomplex L) :=
  isOpen_facePoset_subcomplex (iterSubdiv (orderComplex (Fin n → P)) r) L

private lemma eq_univ_iUnion_facePosetOfSubcomplex {P : Type*} [PartialOrder P] {n r m : ℕ}
    (S : AbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r)
    (L : Fin m → PreAbstractSimplicialComplex
      (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hcov : ∀ σ ∈ S, ∃ i, σ ∈ L i) :
    (⋃ i, facePosetOfSubcomplex (L i)) = Set.univ :=
  eq_univ_of_forall fun σ ↦ mem_iUnion.mpr (hcov σ.toPoset.1 (hS ▸ σ.toPoset.2))

private lemma isActionInvariant_facePosetOfSubcomplex {P : Type*} [PartialOrder P] [DecidableEq P]
    {n r : ℕ} (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) (ofOrderComplex (Fin n → P)))
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hLinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄,
      σ ∈ L → σ.image ((iterSubdivAction hactM.toSimplicial r).1 g) ∈ L) :
    IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n (r + 1) g x.toPoset))
      (facePosetOfSubcomplex L) := by
  intro g σ hσ
  change toOfOrderSubdivFinset (iterSubdivPosetPermAct P n (r + 1) g σ.toPoset) ∈ L
  have hact_eq := iterSubdivAction_eq_permAct n r hactM
  have h1 : toOfOrderSubdivFinset (iterSubdivPosetPermAct P n (r + 1) g σ.toPoset) =
      (toOfOrderSubdivFinset σ.toPoset).image ((iterSubdivAction hactM.toSimplicial r).1 g) := by
    ext w
    rw [mem_toOfOrderSubdivFinset_permAct, Finset.mem_image]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, (hact_eq g v).trans hvw⟩,
      fun ⟨v, hv, hvw⟩ ↦ ⟨v, hv, (hact_eq g v).symm.trans hvw⟩⟩
  exact h1 ▸ hLinv g hσ

private noncomputable def subcomplexFaceEmbedding' {P : Type*} [PartialOrder P] [DecidableEq P]
    {n r : ℕ}
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)) :
    {σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) //
        ofPoset σ ∈ facePosetOfSubcomplex L} →o
      SetLike.Face L.vertexComplex.toPreAbstractSimplicialComplex where
  toFun σ := ⟨subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1), by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_vertexComplex]
    have hs : toOfOrderSubdivFinset σ.1 ∈ L := σ.2
    have himg : (subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1)).image Subtype.val =
        toOfOrderSubdivFinset σ.1 := by
      ext v; simp only [Finset.mem_image, mem_subcomplexFaceFinset, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_vertices_of_mem hs hv, hv⟩⟩
    rw [himg]; exact hs⟩
  monotone' _ _ h v hv := by
    rw [mem_subcomplexFaceFinset] at hv ⊢
    exact h hv

private lemma subcomplexFaceEmbedding'_equivariant {P : Type*} [PartialOrder P] [DecidableEq P]
    {n r : ℕ} (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) (ofOrderComplex (Fin n → P)))
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hLinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄,
      σ ∈ L → σ.image ((iterSubdivAction hactM.toSimplicial r).1 g) ∈ L)
    (hQinv : IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n (r + 1) g x.toPoset))
      (facePosetOfSubcomplex L))
    (g : Equiv.Perm (Fin n))
    (σ : {σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) //
        ofPoset σ ∈ facePosetOfSubcomplex L}) :
    subcomplexFaceEmbedding' L (subposetPermAct hQinv g σ) =
      facePermAct (isSimplicialComplexAction_vertexSubAction
        (iterSubdivAction hactM.toSimplicial r).2 hLinv)
        g (subcomplexFaceEmbedding' L σ) := by
  have hact_eq := iterSubdivAction_eq_permAct n r hactM
  apply Subtype.ext; ext v
  rw [mem_facePermAct_iff]
  have hlhs : v ∈ (subcomplexFaceEmbedding' L (subposetPermAct hQinv g σ)).1 ↔
      v.1 ∈ toOfOrderSubdivFinset (iterSubdivPosetPermAct P n (r + 1) g σ.1) := by
    change v ∈ subcomplexFaceFinset L (toOfOrderSubdivFinset (subposetPermAct hQinv g σ).1) ↔ _
    rw [mem_subcomplexFaceFinset, subposetPermAct_coe]
  rw [hlhs, mem_toOfOrderSubdivFinset_permAct]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have hmem : w ∈ L.vertices := mem_vertices_of_mem (σ.2 : toOfOrderSubdivFinset σ.1 ∈ L) hw
    refine ⟨⟨w, hmem⟩, ?_, Subtype.ext ((vertexSubAction_coe hLinv g _).trans
      ((hact_eq g w).trans hwv))⟩
    change (⟨w, hmem⟩ : L.vertices) ∈ subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1)
    rw [mem_subcomplexFaceFinset]; exact hw
  · rintro ⟨w, hw, hwv⟩
    change w ∈ subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1) at hw
    rw [mem_subcomplexFaceFinset] at hw
    have heq : (iterSubdivAction hactM.toSimplicial r).1 g w.1 = v.1 := by
      have hval := congrArg Subtype.val hwv
      rwa [vertexSubAction_coe] at hval
    exact ⟨w.1, hw, (hact_eq g w.1).symm.trans heq⟩

private lemma orderedMaxVertex_subcomplexFaceEmbedding' {P : Type*} [PartialOrder P]
    [DecidableEq P] {n r : ℕ}
    {L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r)}
    (hL : L ≤ (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r).toPreAbstractSimplicialComplex)
    (σ : {σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) //
        ofPoset σ ∈ facePosetOfSubcomplex L}) :
    (orderedMaxVertexOrderHom
        ({ toComplex := L.vertexComplex
           isChain_face := fun _ hτ _ ha _ hb hne ↦
             (iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r).isChain_face
               (hL (mem_vertexComplex.mp hτ))
               (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
               (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
               (Subtype.coe_ne_coe.mpr hne) } :
          OrderedSimplicialComplex L.vertices)
        (subcomplexFaceEmbedding' L σ)).1 =
      orderedMaxVertexOrderHom (iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r) σ.1 := by
  let K_L : OrderedSimplicialComplex L.vertices :=
    { toComplex := L.vertexComplex
      isChain_face := fun _ hτ _ ha _ hb hne ↦
        (iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r).isChain_face
          (hL (mem_vertexComplex.mp hτ)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb)) (Subtype.coe_ne_coe.mpr hne) }
  let eσ := subcomplexFaceEmbedding' L σ
  let K_r := iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r
  let σ₀ : 𝒳(K_r.toComplex) := σ.1
  have hv₀_mem : (orderedMaxVertex K_L eσ).1 ∈ σ₀.1 := by
    have hm : orderedMaxVertex K_L eσ ∈ eσ.1 := orderedMaxVertex_mem K_L eσ
    change orderedMaxVertex K_L eσ ∈ subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1) at hm
    exact (mem_subcomplexFaceFinset L _ _).mp hm
  have hw₀_in : orderedMaxVertex K_r σ₀ ∈ σ₀.1 := orderedMaxVertex_mem K_r σ₀
  have hw₀_v : orderedMaxVertex K_r σ₀ ∈ L.vertices :=
    mem_vertices_of_mem (σ.2 : toOfOrderSubdivFinset σ.1 ∈ L) hw₀_in
  have hw₀_le : ⟨orderedMaxVertex K_r σ₀, hw₀_v⟩ ≤ orderedMaxVertex K_L eσ := by
    refine le_orderedMaxVertex K_L eσ ?_
    change (⟨orderedMaxVertex K_r σ₀, hw₀_v⟩ : L.vertices) ∈
      subcomplexFaceFinset L (toOfOrderSubdivFinset σ.1)
    exact (mem_subcomplexFaceFinset L _ _).mpr hw₀_in
  change (orderedMaxVertexOrderHom K_L eσ).1 = orderedMaxVertexOrderHom K_r σ₀
  rw [orderedMaxVertexOrderHom_apply, orderedMaxVertexOrderHom_apply]
  exact le_antisymm (le_orderedMaxVertex K_r σ₀ hv₀_mem) hw₀_le

private lemma posetApproxId_faceOrderHom_subcomplex {P : Type*} [PartialOrder P]
    [DecidableEq P] {n r : ℕ}
    (proj : Fin n → ((ofOrderComplex (Fin n → P)).toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j)
    (L : PreAbstractSimplicialComplex (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r))
    (hL : L ≤ (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r).toPreAbstractSimplicialComplex)
    (j : Fin n)
    (σ : {σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) //
        ofPoset σ ∈ facePosetOfSubcomplex L}) :
    posetApproxId P (faceOrderHom (((proj j).comp
      (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
        (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) hL))
          (subcomplexFaceEmbedding' L σ)) =
      restrictOrderHom (facePosetOfSubcomplex L) (combProj P n (r + 1) j) σ := by
  let φj := ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
    (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) hL)
  let K_L : OrderedSimplicialComplex L.vertices :=
    { toComplex := L.vertexComplex
      isChain_face := fun _ hτ _ ha _ hb hne ↦
        (iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r).isChain_face
          (hL (mem_vertexComplex.mp hτ)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb)) (Subtype.coe_ne_coe.mpr hne) }
  have hφm : Monotone φj := fun a b hab ↦ by
    dsimp only [φj]
    simp_rw [SimplicialMap.comp_apply, vertexComplexInclusion_apply, hproj j]
    exact monotone_iterOrderedApproxId_orderComplex r hab j
  rw [posetApproxId_faceOrderHom_of_monotone K_L φj hφm (subcomplexFaceEmbedding' L σ)]
  dsimp only [φj]
  rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply, vertexComplexInclusion_apply,
    orderedMaxVertex_subcomplexFaceEmbedding' hL σ, hproj j]
  let σ₀ : IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex (r + 1) := σ.1
  let w₀ := orderedMaxVertexOrderHom (iterOrderedSubdiv (ofOrderComplex (Fin n → P)) r) σ₀
  let w₀' : IterSubdivVertex (orderComplex (Fin n → P)) r := w₀
  have hpt : iterOrderedApproxId (ofOrderComplex (Fin n → P)) r w₀ j =
      tauPowerMap P n r w₀' j := by
    have hcoe := congrFun (congrFun (coe_orderComplexMap_iterPosetApproxId (Fin n → P) r) w₀') j
    rw [tauPowerMap_apply]
    exact hcoe.symm.trans
      (congrFun (orderComplexMap_apply (iterPosetApproxId (Fin n → P) r) w₀') j)
  rw [hpt, restrictOrderHom_apply]
  change tauPowerMap P n r w₀' j = combProj P n (r + 1) j σ.1
  rw [combProj_apply, tauPowerMap_succ]; rfl

private lemma combinatoriallyHomotopic_comp_left {P Q R : Type*} [Preorder P] [Preorder Q]
    [Preorder R] {n : ℕ} (θ : Q →o R) {f : Fin n → (P →o Q)} (hf : CombinatoriallyHomotopic f) :
    CombinatoriallyHomotopic (fun j ↦ θ.comp (f j)) := by
  rw [combinatoriallyHomotopic_def] at hf ⊢
  rcases hf with ⟨m, H, hH⟩; exact ⟨m, θ.comp H, fun x j ↦ congrArg θ (hH x j)⟩

private lemma combinatoriallyHomotopic_comp_right {P P' Q : Type*} [Preorder P] [Preorder P']
    [Preorder Q] {n : ℕ} {f : Fin n → (P →o Q)} (hf : CombinatoriallyHomotopic f) (ψ : P' →o P) :
    CombinatoriallyHomotopic (fun j ↦ (f j).comp ψ) := by
  rw [combinatoriallyHomotopic_def] at hf ⊢
  rcases hf with ⟨m, H, hH⟩
  exact ⟨m, H.comp (OrderHom.prodMap ψ OrderHom.id), fun x j ↦ hH (ψ x) j⟩

private lemma symmetricallyCombinatoriallyHomotopic_comp_left {P Q R : Type*} [Preorder P]
    [Preorder Q] [Preorder R] {n : ℕ} {act : Equiv.Perm (Fin n) → P → P} (θ : Q →o R)
    {f : Fin n → (P →o Q)} (hf : SymmetricallyCombinatoriallyHomotopic act f) :
    SymmetricallyCombinatoriallyHomotopic act (fun j ↦ θ.comp (f j)) := by
  rw [symmetricallyCombinatoriallyHomotopic_def] at hf ⊢
  rcases hf with ⟨heq, m, H, hH1, hHeq⟩
  exact ⟨fun g j x ↦ congrArg θ (heq g j x), m, θ.comp H, fun x j ↦ congrArg θ (hH1 x j),
    fun g x w ↦ congrArg θ (hHeq g x w)⟩

private lemma symmetricallyCombinatoriallyHomotopic_comp_right {P P' Q : Type*} [Preorder P]
    [Preorder P'] [Preorder Q] {n : ℕ} {act' : Equiv.Perm (Fin n) → P' → P'}
    {act : Equiv.Perm (Fin n) → P → P} {f : Fin n → (P →o Q)}
    (hf : SymmetricallyCombinatoriallyHomotopic act f) (ψ : P' →o P)
    (hψ : ∀ g x, ψ (act' g x) = act g (ψ x)) :
    SymmetricallyCombinatoriallyHomotopic act' (fun j ↦ (f j).comp ψ) := by
  rw [symmetricallyCombinatoriallyHomotopic_def] at hf ⊢
  rcases hf with ⟨heq, m, H, hH1, hHeq⟩
  exact ⟨fun g j x ↦ by simp [hψ g x, heq g j (ψ x)], m,
    H.comp (OrderHom.prodMap ψ OrderHom.id), fun x j ↦ hH1 (ψ x) j,
    fun g x w ↦ by simpa [hψ g x] using hHeq g (ψ x) w⟩

private theorem simplicialComplexityStage_le_comb_aux {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} [DecidableEq P] (r : ℕ)
    (M : OrderedSimplicialComplex (Fin n → P)) (hM : M = ofOrderComplex (Fin n → P))
    (proj : Fin n → (M.toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j) :
    let S := iterSubdiv M.toComplex r
    sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
      (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex),
      (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ (i : Fin m) (j₁ j₂ : Fin n),
        SameContiguityClass
          (((proj j₁).comp (iterOrderedApproxId M r)).comp (vertexComplexInclusion S (hL i)))
          (((proj j₂).comp (iterOrderedApproxId M r)).comp (vertexComplexInclusion S (hL i))))} ≤
      combinatorialComplexityStage P n r := by
  subst hM
  rw [combinatorialComplexityStage_eq_sInf_combinatoriallyHomotopic]; refine le_sInf ?_
  rintro k ⟨k_nat, Q, rfl, hopen, hcov, hcomb⟩
  let S := iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r
  have hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r := rfl
  let L : Fin k_nat → PreAbstractSimplicialComplex
      (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :=
    fun i ↦ posetSubcomplex S (castAlexSet (Q i))
  have hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex := fun _ _ h ↦ h.1
  refine sInf_le ⟨k_nat, L, hL, rfl,
    fun σ hσ ↦ posetSubcomplex_mem_cover_cast S hS hopen hcov hσ, fun i j₁ j₂ ↦ ?_⟩
  let incl := vertexComplexToOrderSubposetCast (Q i)
  have _ : Finite (IterSubdivVertex (orderComplex (Fin n → P)) r) := finite_iterSubdivVertex _ r
  have _ : Finite {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} :=
    Subtype.finite
  have hsc := sameContiguityClass_orderComplexMap_of_combinatoriallyHomotopic
    (fun j ↦ restrictOrderHom (Q i) (combProj P n r j)) (hcomb i) j₁ j₂
  have hcomp := hsc.comp_right incl
  rwa [combProj_incl_eq proj hproj (Q i) (hL i) j₁,
    combProj_incl_eq proj hproj (Q i) (hL i) j₂] at hcomp

private theorem comb_succ_le_simplicialComplexityStage_aux {P : Type*} [PartialOrder P]
    {n : ℕ} (hn : 0 < n) (r : ℕ) [DecidableEq P]
    (M : OrderedSimplicialComplex (Fin n → P)) (hM : M = ofOrderComplex (Fin n → P))
    (proj : Fin n → (M.toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j) :
    combinatorialComplexityStage P n (r + 1) ≤
      let S := iterSubdiv M.toComplex r
      sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
        (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex),
        (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ (i : Fin m) (j₁ j₂ : Fin n),
          SameContiguityClass
            (((proj j₁).comp (iterOrderedApproxId M r)).comp (vertexComplexInclusion S (hL i)))
            (((proj j₂).comp (iterOrderedApproxId M r)).comp
              (vertexComplexInclusion S (hL i))))} := by
  subst hM
  rw [combinatorialComplexityStage_eq_sInf_combinatoriallyHomotopic]; refine le_sInf ?_
  rintro k ⟨m, L, hL, rfl, hcov, hsc⟩
  let S := iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r
  have hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r := rfl
  let Q : Fin m → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))) :=
    fun i ↦ facePosetOfSubcomplex (L i)
  refine sInf_le ⟨m, Q, rfl, fun i ↦ isOpen_facePosetOfSubcomplex (L i),
    eq_univ_iUnion_facePosetOfSubcomplex S hS L hcov, fun i ↦ ?_⟩
  let φ (j : Fin n) := ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
    (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (hL i))
  have hcomb := combinatoriallyHomotopic_faceOrderHom_of_sameContiguityClass
    (L i).vertexComplex (orderComplex P) hn φ (hsc i)
  have hcomb' := combinatoriallyHomotopic_comp_right
    (combinatoriallyHomotopic_comp_left (posetApproxId P) hcomb)
    (subcomplexFaceEmbedding' (L i))
  have heq : (fun j : Fin n ↦ ((posetApproxId P).comp (faceOrderHom (φ j))).comp
      (subcomplexFaceEmbedding' (L i))) =
      fun j : Fin n ↦ restrictOrderHom (Q i) (combProj P n (r + 1) j) :=
    funext fun j ↦ OrderHom.ext _ _ (funext fun σ ↦
      posetApproxId_faceOrderHom_subcomplex proj hproj (L i) (hL i) j σ)
  rwa [heq] at hcomb'

/-- Stage comparison: $\mathsf{SC}^r_n(\mathcal{K}(P)) \le \mathsf{CC}_n^r(P)$ for any finite
poset $P$. -/
theorem simplicialComplexityStage_ofOrderComplex_le (P : Type*) [PartialOrder P] [Finite P]
    (n r : ℕ) :
    simplicialComplexityStage (ofOrderComplex P) n r ≤ combinatorialComplexityStage P n r := by
  let _ := Classical.decEq P
  rw [simplicialComplexityStage_eq_sInf]
  simp_rw [simplicialProj_def]
  exact simplicialComplexityStage_le_comb_aux r ((ofOrderComplex P).orderedPower n)
    (OrderedSimplicialComplex.ext (orderedPower_ofOrderComplex P n))
    ((ofOrderComplex P).orderedPowerProj n) (fun j v ↦ orderedPowerProj_apply _ n j v)

/-- Stage comparison: $\mathsf{CC}_n^{r+1}(P) \le \mathsf{SC}^r_n(\mathcal{K}(P))$ for $n > 0$. -/
theorem combinatorialComplexityStage_succ_le_simplicial (P : Type*) [PartialOrder P]
    {n : ℕ} (hn : 0 < n) (r : ℕ) :
    combinatorialComplexityStage P n (r + 1) ≤
      simplicialComplexityStage (ofOrderComplex P) n r := by
  let _ := Classical.decEq P
  rw [simplicialComplexityStage_eq_sInf]
  simp_rw [simplicialProj_def]
  exact comb_succ_le_simplicialComplexityStage_aux hn r ((ofOrderComplex P).orderedPower n)
    (OrderedSimplicialComplex.ext (orderedPower_ofOrderComplex P n))
    ((ofOrderComplex P).orderedPowerProj n) (fun j v ↦ orderedPowerProj_apply _ n j v)

/-- For any finite poset $P$ and $n > 0$,
$\mathsf{CC}_n(P) = \mathsf{SC}_n(\mathcal{K}(P))$. -/
theorem combinatorialComplexity_eq_simplicialComplexity (P : Type*) [PartialOrder P] [Finite P]
    {n : ℕ} (hn : 0 < n) :
    combinatorialComplexity P n = simplicialComplexity (ofOrderComplex P) n := by
  apply le_antisymm
  · rw [simplicialComplexity_def]; refine le_iInf fun r ↦ ?_
    exact (combinatorialComplexity_le_stage P n (r + 1)).trans
      (combinatorialComplexityStage_succ_le_simplicial P hn r)
  · rw [combinatorialComplexity_def]; refine le_iInf fun r ↦ ?_
    exact (simplicialComplexity_le_stage (ofOrderComplex P) n r).trans
      (simplicialComplexityStage_ofOrderComplex_le P n r)

/-- For any finite poset $P$ and $n > 0$,
$\mathsf{CC}_n(P) = \mathsf{TC}_n(|\mathcal{K}(P)|)$. -/
theorem combinatorialComplexity_eq_topologicalComplexity (P : Type*) [PartialOrder P] [Finite P]
    {n : ℕ} (hn : 0 < n) :
    combinatorialComplexity P n = topologicalComplexity (orderComplex P).Realization n := by
  rw [combinatorialComplexity_eq_simplicialComplexity P hn,
    simplicialComplexity_eq_topologicalComplexity (ofOrderComplex P) n, ofOrderComplex_toComplex]

private theorem symmetricSCStage_le_symmetricCCStage_aux {P : Type*} [PartialOrder P] [Finite P]
    {n : ℕ} [DecidableEq P] (r : ℕ)
    (M : OrderedSimplicialComplex (Fin n → P)) (hM : M = ofOrderComplex (Fin n → P))
    (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) M)
    (proj : Fin n → (M.toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j) :
    let S := iterSubdiv M.toComplex r
    let hactR := iterSubdivAction hactM.toSimplicial r
    sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
      (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex)
      (hLinv : ∀ (i : Fin m) (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L i → σ.image (hactR.1 g) ∈ L i),
      (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ i : Fin m, SymmetricallyContiguous
        (vertexSubAction (hLinv i))
        (fun j ↦ ((proj j).comp (iterOrderedApproxId M r)).comp
          (vertexComplexInclusion S (hL i))))} ≤
      symmetricCCStage P n r := by
  subst hM
  rw [symmetricCCStage_eq_sInf_symmetricallyHomotopic]; refine le_sInf ?_
  rintro k ⟨k_nat, Q, hQinv, rfl, hopen, hcov, hsym⟩
  let S := iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r
  have hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r := rfl
  let L : Fin k_nat → PreAbstractSimplicialComplex
      (IterSubdivVertex (ofOrderComplex (Fin n → P)).toComplex r) :=
    fun i ↦ posetSubcomplex S (castAlexSet (Q i))
  have hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex := fun _ _ h ↦ h.1
  have hact_eq := iterSubdivAction_eq_permAct n r hactM
  have hLinv : ∀ (i : Fin k_nat) (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L i →
      σ.image ((iterSubdivAction hactM.toSimplicial r).1 g) ∈ L i := fun i g σ hσ ↦ by
    refine ⟨(iterSubdivAction hactM.toSimplicial r).2.image_mem g hσ.1, fun w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    change ofPoset ((iterSubdivAction hactM.toSimplicial r).1 g v) ∈ Q i
    rw [hact_eq g v]; exact hQinv i g (ofPoset v) (hσ.2 v hv)
  refine sInf_le ⟨k_nat, L, hL, hLinv, rfl,
    fun σ hσ ↦ posetSubcomplex_mem_cover_cast S hS hopen hcov hσ, fun i ↦ ?_⟩
  let incl := vertexComplexToOrderSubposetCast (Q i)
  have _ : Finite (IterSubdivVertex (orderComplex (Fin n → P)) r) := finite_iterSubdivVertex _ r
  have _ : Finite {v : IterSubdivVertex (orderComplex (Fin n → P)) r // ofPoset v ∈ Q i} :=
    Subtype.finite
  have hincl_eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (vertexSubAction (hLinv i))
      (fun g v ↦ subposetPermAct (hQinv i) g v) incl :=
    vertexComplexToOrderSubposetCast_equivariant hactM (Q i) (hQinv i) (hLinv i)
  have hsc := symmetricallyContiguous_orderComplexMap_of_symmetricallyHomotopic
    (subposetPermAct (hQinv i)) (subposetPermAct_one (hQinv i)) (subposetPermAct_mul (hQinv i))
    (fun j ↦ restrictOrderHom (Q i) (combProj P n r j)) (hsym i)
  have hcomp := hsc.comp_right incl hincl_eq
  have heq : (fun j : Fin n ↦
      (orderComplexMap (restrictOrderHom (Q i) (combProj P n r j))).comp incl) =
      fun j ↦ ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
        (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (hL i)) :=
    funext fun j ↦ combProj_incl_eq proj hproj (Q i) (hL i) j
  rwa [heq] at hcomp

/-- Stage lower bound $\mathsf{SC}_n^{\Sigma,r}(\mathcal{K}(P)) \le \mathsf{CC}_n^{\Sigma,r}(P)$
for any finite poset $P$. -/
theorem symmetricSCStage_le_symmetricCCStage (P : Type*) [PartialOrder P] [Finite P]
    (n r : ℕ) : symmetricSCStage (ofOrderComplex P) n r ≤ symmetricCCStage P n r := by
  let _ := Classical.decEq P
  rw [symmetricSCStage_eq_with, symmetricSCStageWith_def]
  exact symmetricSCStage_le_symmetricCCStage_aux r ((ofOrderComplex P).orderedPower n)
    (OrderedSimplicialComplex.ext (orderedPower_ofOrderComplex P n))
    (isOrderedSimplicialComplexAction_orderedPower (ofOrderComplex P) n)
    ((ofOrderComplex P).orderedPowerProj n) (fun j v ↦ orderedPowerProj_apply _ n j v)

/-- Unstabilized comparison $\mathsf{SC}_n^\Sigma(\mathcal{K}(P)) \le
\mathsf{CC}_n^{\Sigma,r}(P)$ for any finite poset $P$ and $r \ge 0$. -/
theorem symmetricSC_le_symmetricCCStage (P : Type*) [PartialOrder P] [Finite P]
    (n r : ℕ) : symmetricSC (ofOrderComplex P) n ≤ symmetricCCStage P n r :=
  (symmetricSC_le_stage (ofOrderComplex P) n r).trans
    (symmetricSCStage_le_symmetricCCStage P n r)

/-- The **$n$-th symmetric combinatorial complexity**
$\mathsf{CC}^\Sigma_n(P) := \min_{r \ge 0} \mathsf{CC}_n^{\Sigma,r}(P)$. -/
noncomputable def symmetricCC (P : Type*) [PartialOrder P] (n : ℕ) : ℕ∞ :=
  ⨅ r : ℕ, symmetricCCStage P n r

theorem symmetricCC_def (P : Type*) [PartialOrder P] (n : ℕ) :
    symmetricCC P n = ⨅ r : ℕ, symmetricCCStage P n r := by rfl

/-- Stage upper bound $\mathsf{CC}_n^\Sigma(P) \le \mathsf{CC}_n^{\Sigma,r}(P)$. -/
theorem symmetricCC_le_stage (P : Type*) [PartialOrder P] (n r : ℕ) :
    symmetricCC P n ≤ symmetricCCStage P n r := by
  rw [symmetricCC_def]; exact iInf_le _ r

/-- For a nonempty poset $P$, $\mathsf{CC}^\Sigma_n(P) \ge 1$. -/
theorem one_le_symmetricCC {P : Type*} [PartialOrder P] [Nonempty P] (n : ℕ) :
    1 ≤ symmetricCC P n := by
  rw [symmetricCC_def]; exact le_iInf fun r ↦ symmetricCCStage_pos_of_nonempty n r

private theorem symmetricCCStage_succ_le_symmetricSCStage_aux {P : Type*} [PartialOrder P]
    {n : ℕ} [DecidableEq P] (r : ℕ)
    (M : OrderedSimplicialComplex (Fin n → P)) (hM : M = ofOrderComplex (Fin n → P))
    (hactM : IsOrderedSimplicialComplexAction (Equiv.Perm (Fin n))
      (permActTuple (X := P) (n := n)) M)
    (proj : Fin n → (M.toComplex →ₛ orderComplex P))
    (hproj : ∀ (j : Fin n) (v : Fin n → P), proj j v = v j) :
    symmetricCCStage P n (r + 1) ≤
      let S := iterSubdiv M.toComplex r
      let hactR := iterSubdivAction hactM.toSimplicial r
      sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
        (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex)
        (hLinv : ∀ (i : Fin m) (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L i → σ.image (hactR.1 g) ∈ L i),
        (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ i : Fin m, SymmetricallyContiguous
          (vertexSubAction (hLinv i))
          (fun j ↦ ((proj j).comp (iterOrderedApproxId M r)).comp
            (vertexComplexInclusion S (hL i))))} := by
  subst hM
  rw [symmetricCCStage_eq_sInf_symmetricallyHomotopic]; refine le_sInf ?_
  rintro k ⟨m, L, hL, hLinv, rfl, hcov, hsc⟩
  let S := iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r
  have hS : S = iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r := rfl
  let Q : Fin m → Set (AlexandrovSpace (IterSubdivVertex (orderComplex (Fin n → P)) (r + 1))) :=
    fun i ↦ facePosetOfSubcomplex (L i)
  have hQinv : ∀ i, IsActionInvariant
      (fun g x ↦ ofPoset (iterSubdivPosetPermAct P n (r + 1) g x.toPoset)) (Q i) := fun i ↦
    isActionInvariant_facePosetOfSubcomplex hactM (L i) (hLinv i)
  refine sInf_le ⟨m, Q, hQinv, rfl, fun i ↦ isOpen_facePosetOfSubcomplex (L i),
    eq_univ_iUnion_facePosetOfSubcomplex S hS L hcov, fun i ↦ ?_⟩
  let φ (j : Fin n) := ((proj j).comp (iterOrderedApproxId (ofOrderComplex (Fin n → P)) r)).comp
    (vertexComplexInclusion (iterSubdiv (ofOrderComplex (Fin n → P)).toComplex r) (hL i))
  let hsub := isSimplicialComplexAction_vertexSubAction (iterSubdivAction hactM.toSimplicial r).2
    (hLinv i)
  have hsym := symmetricallyHomotopic_faceOrderHom_of_symmetricallyContiguous
    (L i).vertexComplex (orderComplex P) hsub φ (hsc i)
  have hemb_eq : ∀ g (σ : {σ : IterSubdivVertex (orderComplex (Fin n → P)) (r + 1) //
      ofPoset σ ∈ Q i}),
      subcomplexFaceEmbedding' (L i) (subposetPermAct (hQinv i) g σ) =
        facePermAct hsub g (subcomplexFaceEmbedding' (L i) σ) :=
    subcomplexFaceEmbedding'_equivariant hactM (L i) (hLinv i) (hQinv i)
  have hsym' := symmetricallyCombinatoriallyHomotopic_comp_right
    (symmetricallyCombinatoriallyHomotopic_comp_left (posetApproxId P) hsym)
    (subcomplexFaceEmbedding' (L i)) hemb_eq
  have heq : (fun j : Fin n ↦ ((posetApproxId P).comp (faceOrderHom (φ j))).comp
      (subcomplexFaceEmbedding' (L i))) =
      fun j : Fin n ↦ restrictOrderHom (Q i) (combProj P n (r + 1) j) :=
    funext fun j ↦ OrderHom.ext _ _ (funext fun σ ↦
      posetApproxId_faceOrderHom_subcomplex proj hproj (L i) (hL i) j σ)
  rwa [heq] at hsym'

/-- Stage comparison: $\mathsf{CC}_n^{\Sigma,r+1}(P) \le
\mathsf{SC}_n^{\Sigma,r}(\mathcal{K}(P))$. -/
theorem symmetricCCStage_succ_le_symmetricSCStage (P : Type*) [PartialOrder P] (n r : ℕ) :
    symmetricCCStage P n (r + 1) ≤ symmetricSCStage (ofOrderComplex P) n r := by
  let _ := Classical.decEq P
  rw [symmetricSCStage_eq_with, symmetricSCStageWith_def]
  exact symmetricCCStage_succ_le_symmetricSCStage_aux r ((ofOrderComplex P).orderedPower n)
    (OrderedSimplicialComplex.ext (orderedPower_ofOrderComplex P n))
    (isOrderedSimplicialComplexAction_orderedPower (ofOrderComplex P) n)
    ((ofOrderComplex P).orderedPowerProj n) (fun j v ↦ orderedPowerProj_apply _ n j v)

/-- Combinatorial-to-simplicial equality: for any finite poset $P$ and $n \ge 0$,
$\mathsf{CC}_n^\Sigma(P) = \mathsf{SC}_n^\Sigma(\mathcal{K}(P))$. -/
theorem symmetricCC_eq_symmetricSC (P : Type*) [PartialOrder P] [Finite P] (n : ℕ) :
    symmetricCC P n = symmetricSC (ofOrderComplex P) n := by
  apply le_antisymm
  · rw [symmetricSC_def]; refine le_iInf fun r ↦ ?_
    exact (symmetricCC_le_stage P n (r + 1)).trans
      (symmetricCCStage_succ_le_symmetricSCStage P n r)
  · rw [symmetricCC_def]; exact le_iInf fun r ↦ symmetricSC_le_symmetricCCStage P n r

/-- Combinatorial-to-topological equality: for any finite poset $P$ and $n > 0$,
$\mathsf{CC}_n^\Sigma(P) = \mathsf{TC}_n^\Sigma(|\mathcal{K}(P)|)$. -/
theorem symmetricCC_eq_symmetricTC (P : Type*) [PartialOrder P] [Finite P] {n : ℕ}
    (hn : 0 < n) : symmetricCC P n = symmetricTC (orderComplex P).Realization n := by
  rw [symmetricCC_eq_symmetricSC P n, symmetricSC_eq_symmetricTC (ofOrderComplex P) hn,
    ofOrderComplex_toComplex]

end ComplexityBridges

/-! ### 4. Nontrivial Intended-Domain Joint-Satisfiability Witness (`CrownPoset`) -/

section CrownWitness

/-- The $4$-element crown poset ($S^0 * S^0$): two minimal elements (`isTop = false`) each below
both maximal elements (`isTop = true`), forming a connected finite model of the circle $S^1$. -/
@[ext]
structure CrownPoset where
  /-- Layer indicator (`false` for minimal elements, `true` for maximal elements). -/
  isTop : Bool
  /-- Branch selector within the layer. -/
  branch : Bool

namespace CrownPoset

instance instDecidableEqCrownPoset : DecidableEq CrownPoset :=
  fun a b ↦ decidable_of_iff (a.isTop = b.isTop ∧ a.branch = b.branch)
    ⟨fun ⟨h1, h2⟩ ↦ CrownPoset.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance instFintypeCrownPoset : Fintype CrownPoset :=
  Fintype.ofEquiv (Bool × Bool) ⟨fun p ↦ ⟨p.1, p.2⟩, fun c ↦ (c.isTop, c.branch),
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

instance instNonemptyCrownPoset : Nonempty CrownPoset := ⟨⟨false, false⟩⟩

instance instPartialOrderCrownPoset : PartialOrder CrownPoset where
  le x y := x = y ∨ (x.isTop = false ∧ y.isTop = true)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | ⟨ha, hb⟩ <;> rcases h2 with rfl | ⟨hc, hd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hc, hd⟩
    · exact Or.inr ⟨ha, hb⟩
    · simp [hb] at hc
  le_antisymm _ _ h1 h2 := by
    rcases h1 with rfl | ⟨_, hb⟩; · rfl
    rcases h2 with rfl | ⟨hc, _⟩; · rfl
    simp [hb] at hc

theorem le_iff {x y : CrownPoset} : x ≤ y ↔ x = y ∨ (x.isTop = false ∧ y.isTop = true) :=
  Iff.rfl

private def v0 : CrownPoset := ⟨false, false⟩
private def v1 : CrownPoset := ⟨true, false⟩
private def v2 : CrownPoset := ⟨false, true⟩
private def v3 : CrownPoset := ⟨true, true⟩

private lemma univ_eq :
    (Finset.univ : Finset CrownPoset) = {v0, v1, v2, v3} := by
  ext x; rcases x with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ <;> simp [v0, v1, v2, v3]

end CrownPoset

/-- `AlexandrovSpace CrownPoset` is connected. -/
instance instConnectedSpaceAlexandrovCrownPoset :
    ConnectedSpace (AlexandrovSpace CrownPoset) := by
  refine @ConnectedSpace.mk _ _ (preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_) inferInstance
  by_cases hne : U.Nonempty
  · right
    have h_rel : ∀ {a b : CrownPoset}, a ≤ b → (ofPoset a ∈ U ↔ ofPoset b ∈ U) := fun {a b} hab ↦
      ⟨fun ha ↦ by
        by_contra hb
        exact (isOpen_alexandrovSpace_iff_forall.mp hU.isClosed.isOpen_compl)
          (ofPoset b) (ofPoset a) hb hab ha,
      fun hb ↦ (isOpen_alexandrovSpace_iff_forall.mp hU.isOpen) (ofPoset b) (ofPoset a) hb hab⟩
    have h01 : ofPoset CrownPoset.v0 ∈ U ↔ ofPoset CrownPoset.v1 ∈ U :=
      h_rel (Or.inr ⟨rfl, rfl⟩)
    have h21 : ofPoset CrownPoset.v2 ∈ U ↔ ofPoset CrownPoset.v1 ∈ U :=
      h_rel (Or.inr ⟨rfl, rfl⟩)
    have h23 : ofPoset CrownPoset.v2 ∈ U ↔ ofPoset CrownPoset.v3 ∈ U :=
      h_rel (Or.inr ⟨rfl, rfl⟩)
    have hv0 : ofPoset CrownPoset.v0 ∈ U := by
      obtain ⟨x, hx⟩ := hne
      rcases x with ⟨⟨⟨_ | _⟩, ⟨_ | _⟩⟩⟩
      · exact hx
      · exact h01.mpr (h21.mp hx)
      · exact h01.mpr hx
      · exact h01.mpr (h21.mp (h23.mpr hx))
    exact eq_univ_of_forall fun x ↦ by
      rcases x with ⟨⟨⟨_ | _⟩, ⟨_ | _⟩⟩⟩
      · exact hv0
      · exact h21.mpr (h01.mp hv0)
      · exact h01.mp hv0
      · exact h23.mp (h21.mpr (h01.mp hv0))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- `AlexandrovSpace CrownPoset` is path-connected. -/
theorem pathConnectedSpace_alexandrov_crownPoset :
    PathConnectedSpace (AlexandrovSpace CrownPoset) :=
  pathConnectedSpace_alexandrovSpace_of_connectedSpace

private noncomputable def crownComplexVal (x : (orderComplex CrownPoset).Realization) : ℂ :=
  ((x.1 CrownPoset.v0 - x.1 CrownPoset.v2 : ℝ) : ℂ) +
    ((x.1 CrownPoset.v1 - x.1 CrownPoset.v3 : ℝ) : ℂ) * Complex.I

private lemma crownComplexVal_ne_zero (x : (orderComplex CrownPoset).Realization) :
    crownComplexVal x ≠ 0 := by
  have hch := (mem_orderComplex_iff.mp (support_mem _ x)).2
  have h02 : x.1 CrownPoset.v0 = 0 ∨ x.1 CrownPoset.v2 = 0 := by
    by_contra h; push Not at h
    rcases hch.total (mem_coe.mpr (Finsupp.mem_support_iff.mpr h.1))
        (mem_coe.mpr (Finsupp.mem_support_iff.mpr h.2)) with hle | hle <;>
      simp [CrownPoset.le_iff, CrownPoset.v0, CrownPoset.v2] at hle
  have h13 : x.1 CrownPoset.v1 = 0 ∨ x.1 CrownPoset.v3 = 0 := by
    by_contra h; push Not at h
    rcases hch.total (mem_coe.mpr (Finsupp.mem_support_iff.mpr h.1))
        (mem_coe.mpr (Finsupp.mem_support_iff.mpr h.2)) with hle | hle <;>
      simp [CrownPoset.le_iff, CrownPoset.v1, CrownPoset.v3] at hle
  have hnn := Realization.nonneg _ x
  have hre : |x.1 CrownPoset.v0 - x.1 CrownPoset.v2| =
      x.1 CrownPoset.v0 + x.1 CrownPoset.v2 := by
    rcases h02 with h0 | h2
    · simp [h0, abs_of_nonneg (hnn _)]
    · simp [h2, abs_of_nonneg (hnn _)]
  have him : |x.1 CrownPoset.v1 - x.1 CrownPoset.v3| =
      x.1 CrownPoset.v1 + x.1 CrownPoset.v3 := by
    rcases h13 with h1 | h3
    · simp [h1, abs_of_nonneg (hnn _)]
    · simp [h3, abs_of_nonneg (hnn _)]
  have hsum :
      x.1 CrownPoset.v0 + x.1 CrownPoset.v1 + x.1 CrownPoset.v2 + x.1 CrownPoset.v3 = 1 := by
    have hs := (Finsupp.sum_fintype x.1 (fun _ r ↦ r) (fun _ ↦ rfl)).symm.trans
      (Realization.sum_eq_one _ x)
    rw [CrownPoset.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    linarith [hs]
  intro hz
  have hre0 : x.1 CrownPoset.v0 - x.1 CrownPoset.v2 = 0 := by
    have := congrArg Complex.re hz; simpa [crownComplexVal] using this
  have him0 : x.1 CrownPoset.v1 - x.1 CrownPoset.v3 = 0 := by
    have := congrArg Complex.im hz; simpa [crownComplexVal] using this
  rw [hre0, abs_zero] at hre; rw [him0, abs_zero] at him; linarith [hsum]

private noncomputable def crownCircleMap : C((orderComplex CrownPoset).Realization, Circle) where
  toFun x := ⟨‖crownComplexVal x‖⁻¹ • crownComplexVal x,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (crownComplexVal_ne_zero x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcoe := (orderComplex CrownPoset).continuous_realization_coe
    have hc : Continuous crownComplexVal :=
      (Complex.continuous_ofReal.comp
        (((continuous_apply CrownPoset.v0).comp hcoe).sub
          ((continuous_apply CrownPoset.v2).comp hcoe))).add
      ((Complex.continuous_ofReal.comp
        (((continuous_apply CrownPoset.v1).comp hcoe).sub
          ((continuous_apply CrownPoset.v3).comp hcoe))).mul continuous_const)
    exact ((continuous_norm.comp hc).inv₀ fun x ↦ norm_ne_zero_iff.mpr
      (crownComplexVal_ne_zero x)).smul hc

private noncomputable def crownLoopWeight (t : unitInterval) (v : CrownPoset) : ℝ :=
  let θ := 2 * Real.pi * (t : ℝ)
  let d := |Real.cos θ| + |Real.sin θ|
  match v with
  | ⟨false, false⟩ => max (Real.cos θ) 0 / d
  | ⟨true, false⟩ => max (Real.sin θ) 0 / d
  | ⟨false, true⟩ => max (-Real.cos θ) 0 / d
  | ⟨true, true⟩ => max (-Real.sin θ) 0 / d

private lemma crownLoopDenom_pos (t : unitInterval) :
    0 < |Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))| := by
  have hnn : 0 ≤ |Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))| := by
    positivity
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  have hzero := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp heq.symm
  have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (t : ℝ))
  simp [abs_eq_zero.mp hzero.1, abs_eq_zero.mp hzero.2] at h1

private lemma crownLoopWeight_sum (t : unitInterval) :
    ∑ v : CrownPoset, crownLoopWeight t v = 1 := by
  rw [CrownPoset.univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [crownLoopWeight, CrownPoset.v0, CrownPoset.v1, CrownPoset.v2, CrownPoset.v3]
  have hd := crownLoopDenom_pos t
  have hca : max (Real.cos (2 * Real.pi * (t : ℝ))) 0 +
      max (-Real.cos (2 * Real.pi * (t : ℝ))) 0 = |Real.cos (2 * Real.pi * (t : ℝ))| := by
    rcases le_total (Real.cos (2 * Real.pi * (t : ℝ))) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  have hsa : max (Real.sin (2 * Real.pi * (t : ℝ))) 0 +
      max (-Real.sin (2 * Real.pi * (t : ℝ))) 0 = |Real.sin (2 * Real.pi * (t : ℝ))| := by
    rcases le_total (Real.sin (2 * Real.pi * (t : ℝ))) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  have htot : max (Real.cos (2 * Real.pi * (t : ℝ))) 0 /
        (|Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))|) +
      (max (Real.sin (2 * Real.pi * (t : ℝ))) 0 /
        (|Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))|) +
      (max (-Real.cos (2 * Real.pi * (t : ℝ))) 0 /
        (|Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))|) +
      max (-Real.sin (2 * Real.pi * (t : ℝ))) 0 /
        (|Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))|))) =
      ((max (Real.cos (2 * Real.pi * (t : ℝ))) 0 +
        max (-Real.cos (2 * Real.pi * (t : ℝ))) 0) +
      (max (Real.sin (2 * Real.pi * (t : ℝ))) 0 +
        max (-Real.sin (2 * Real.pi * (t : ℝ))) 0)) /
      (|Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))|) := by ring
  rw [htot, hca, hsa, div_self hd.ne']

private def mkRealization {V : Type*} (K : AbstractSimplicialComplex V) (x : V →₀ ℝ)
    (hsupp : x.support ∈ K) (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r ↦ r) = 1) :
    K.Realization := by
  classical
  exact ⟨x, (mem_realization_iff (K := K)).mpr ⟨x.support, hsupp, by
    rw [Finset.coe_image]; exact mem_standardSimplex_iff.mpr ⟨hnn, hsum, Finset.Subset.rfl⟩⟩⟩

private noncomputable def crownLoopFun (t : unitInterval) : (orderComplex CrownPoset).Realization :=
  let f := Finsupp.equivFunOnFinite.symm (crownLoopWeight t)
  mkRealization (orderComplex CrownPoset) f (by
    have hd := crownLoopDenom_pos t
    have hsum := crownLoopWeight_sum t
    have hne : f.support.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at he
      have := congrArg (fun g : CrownPoset →₀ ℝ ↦ ∑ v : CrownPoset, g v) he
      simp [f, hsum] at this
    refine mem_orderComplex_iff.mpr ⟨hne, fun a ha b hb _ ↦ ?_⟩
    have ha' : crownLoopWeight t a ≠ 0 := by simpa [f] using ha
    have hb' : crownLoopWeight t b ≠ 0 := by simpa [f] using hb
    rcases a with ⟨aT, aB⟩; rcases b with ⟨bT, bB⟩
    cases aT <;> cases bT
    · cases aB <;> cases bB
      · exact Or.inl le_rfl
      · exfalso; dsimp only [crownLoopWeight] at ha' hb'
        rcases le_total (Real.cos (2 * Real.pi * (t : ℝ))) 0 with h | h <;>
          simp [h, hd.ne'] at ha' hb'
      · exfalso; dsimp only [crownLoopWeight] at ha' hb'
        rcases le_total (Real.cos (2 * Real.pi * (t : ℝ))) 0 with h | h <;>
          simp [h, hd.ne'] at ha' hb'
      · exact Or.inl le_rfl
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases aB <;> cases bB
      · exact Or.inl le_rfl
      · exfalso; dsimp only [crownLoopWeight] at ha' hb'
        rcases le_total (Real.sin (2 * Real.pi * (t : ℝ))) 0 with h | h <;>
          simp [h, hd.ne'] at ha' hb'
      · exfalso; dsimp only [crownLoopWeight] at ha' hb'
        rcases le_total (Real.sin (2 * Real.pi * (t : ℝ))) 0 with h | h <;>
          simp [h, hd.ne'] at ha' hb'
      · exact Or.inl le_rfl)
    (fun v ↦ by
      dsimp only [f, Finsupp.equivFunOnFinite_symm_apply_apply]
      rcases v with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ <;>
        exact div_nonneg (le_max_right _ _) (crownLoopDenom_pos t).le)
    (by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa [f] using crownLoopWeight_sum t)

private noncomputable def crownLoop :
    Path (AbstractSimplicialComplex.vertex (orderComplex CrownPoset) CrownPoset.v0)
      (AbstractSimplicialComplex.vertex (orderComplex CrownPoset) CrownPoset.v0) where
  toFun := crownLoopFun
  continuous_toFun := by
    have hind := ((orderComplex CrownPoset).isClosedEmbedding_realization_coe
      (Set.toFinite (orderComplex CrownPoset).faces)).isInducing
    rw [hind.continuous_iff]; refine continuous_pi fun v ↦ ?_
    change Continuous fun t : unitInterval ↦ crownLoopWeight t v
    have hθ : Continuous fun t : unitInterval ↦ 2 * Real.pi * (t : ℝ) :=
      continuous_const.mul continuous_subtype_val
    have hd : Continuous fun t : unitInterval ↦
        |Real.cos (2 * Real.pi * (t : ℝ))| + |Real.sin (2 * Real.pi * (t : ℝ))| :=
      (Real.continuous_cos.comp hθ).abs.add (Real.continuous_sin.comp hθ).abs
    rcases v with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩
    · exact ((Real.continuous_cos.comp hθ).max continuous_const).div hd
        fun t ↦ (crownLoopDenom_pos t).ne'
    · exact (((Real.continuous_cos.comp hθ).neg).max continuous_const).div hd
        fun t ↦ (crownLoopDenom_pos t).ne'
    · exact ((Real.continuous_sin.comp hθ).max continuous_const).div hd
        fun t ↦ (crownLoopDenom_pos t).ne'
    · exact (((Real.continuous_sin.comp hθ).neg).max continuous_const).div hd
        fun t ↦ (crownLoopDenom_pos t).ne'
  source' := Subtype.ext <| Finsupp.ext fun v ↦ by
    change crownLoopWeight 0 v = _
    rcases v with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ <;> simp [crownLoopWeight, CrownPoset.v0]
  target' := Subtype.ext <| Finsupp.ext fun v ↦ by
    change crownLoopWeight 1 v = _
    rcases v with ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ <;>
      simp [crownLoopWeight, CrownPoset.v0, Real.cos_two_pi, Real.sin_two_pi]

private lemma crownCircleMap_crownLoop (t : unitInterval) :
    crownCircleMap (crownLoop t) = Circle.expLoop t := by
  let θ := 2 * Real.pi * (t : ℝ)
  let d := |Real.cos θ| + |Real.sin θ|
  have hd : 0 < d := crownLoopDenom_pos t
  have hwt (v : CrownPoset) : (crownLoop t).1 v = crownLoopWeight t v := by
    change (Finsupp.equivFunOnFinite.symm (crownLoopWeight t)) v = crownLoopWeight t v
    exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
  have hre : (crownComplexVal (crownLoop t)).re = Real.cos θ / d := by
    have hcr (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    rw [crownComplexVal, hcr, hwt CrownPoset.v0, hwt CrownPoset.v2]
    dsimp only [crownLoopWeight, CrownPoset.v0, CrownPoset.v2]
    rcases le_total (Real.cos θ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have him : (crownComplexVal (crownLoop t)).im = Real.sin θ / d := by
    have hci (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [crownComplexVal, hci, hwt CrownPoset.v1, hwt CrownPoset.v3]
    dsimp only [crownLoopWeight, CrownPoset.v1, CrownPoset.v3]
    rcases le_total (Real.sin θ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hval : crownComplexVal (crownLoop t) = d⁻¹ • (Circle.expLoop t : ℂ) := by
    apply Complex.ext
    · rw [hre, Complex.real_smul, Complex.re_ofReal_mul, Circle.expLoop_apply, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re]; ring
    · rw [him, Complex.real_smul, Complex.im_ofReal_mul, Circle.expLoop_apply, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]; ring
  apply Subtype.ext
  change ‖crownComplexVal (crownLoop t)‖⁻¹ • crownComplexVal (crownLoop t) = _
  rw [hval, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), Circle.norm_coe, mul_one,
    inv_inv, ← mul_smul, mul_inv_cancel₀ hd.ne', one_smul]

/-- The geometric realization $|\mathcal{K}(\mathrm{CrownPoset})|$ is not contractible (it wraps
onto $S^1$ with degree $1$). -/
theorem not_contractibleSpace_crownPoset_realization :
    ¬ ContractibleSpace (orderComplex CrownPoset).Realization := by
  intro hcont
  let _ : SimplyConnectedSpace (orderComplex CrownPoset).Realization := inferInstance
  let base := AbstractSimplicialComplex.vertex (orderComplex CrownPoset) CrownPoset.v0
  have hbot : (_root_.FundamentalGroup.map crownCircleMap base).range = ⊥ :=
    TauCeti.FundamentalGroup.map_range_eq_bot_of_simplyConnectedSpace crownCircleMap base
  let q := _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk crownLoop)
  have hq1 : _root_.FundamentalGroup.map crownCircleMap base q = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ Set.mem_range_self q)
  have hfp := TauCeti.FundamentalGroup.map_fromPath crownCircleMap base crownLoop
  rw [hq1] at hfp
  have hdeg := congrArg (Circle.fundamentalGroupMulEquiv (crownCircleMap base)) hfp
  rw [map_one, Circle.fundamentalGroupMulEquiv_fromPath,
    Circle.degree_congr _ Circle.expLoop crownCircleMap_crownLoop, Circle.degree_expLoop] at hdeg
  exact absurd (congrArg Multiplicative.toAdd hdeg.symm) one_ne_zero

/-- Joint-satisfiability benchmark on `CrownPoset`: all hypotheses of Theorem B hold jointly with
strictly nontrivial symmetric complexity $\mathsf{CC}^\Sigma_n(\mathrm{CrownPoset}) =
\mathsf{SC}^\Sigma_n(\mathcal{K}(\mathrm{CrownPoset})) =
\mathsf{TC}^\Sigma_n(|\mathcal{K}(\mathrm{CrownPoset})|) \ge 2$ for every $n \ge 2$. -/
theorem two_le_symmetricCC_crownPoset {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ symmetricCC CrownPoset n ∧
      symmetricCC CrownPoset n = symmetricSC (ofOrderComplex CrownPoset) n ∧
      symmetricCC CrownPoset n = symmetricTC (orderComplex CrownPoset).Realization n := by
  have hn0 : 0 < n := by omega
  have h1 : 1 ≤ symmetricCC CrownPoset n := one_le_symmetricCC n
  have hne : symmetricCC CrownPoset n ≠ 1 := by
    rw [symmetricCC_eq_symmetricTC CrownPoset hn0]
    exact (symmetricTC_eq_one_iff_contractibleSpace _ hn).not.mpr
      not_contractibleSpace_crownPoset_realization
  have h2 : (2 : ℕ∞) ≤ symmetricCC CrownPoset n :=
    Order.add_one_le_of_lt (lt_of_le_of_ne h1 hne.symm)
  exact ⟨h2, symmetricCC_eq_symmetricSC CrownPoset n, symmetricCC_eq_symmetricTC CrownPoset hn0⟩

end CrownWitness

end Papers.arxiv_2104_03038
