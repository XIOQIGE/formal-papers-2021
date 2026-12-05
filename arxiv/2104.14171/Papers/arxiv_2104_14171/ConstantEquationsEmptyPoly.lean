module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.CliqueHelpers

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Section 4 (Part IIIa): Empty-Blocks Reduction Construction & Polynomial Time (`arXiv:2104.14171`)

Construction, structural invariants (`r = 2`, `IsDuplicateFree`, `HasNoJokers`, `c = O(κ²)`), and
polynomial-time computability of the repaired single-wall reduction from `Clique` to
`StringEquationsEmptyBlocks` for **Theorem 7 (`prop:W-hard-2eq-emptyBlocks`)**.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- Fixed satisfiable `r = 2` duplicate-free joker-free instance for
`StringEquationsEmptyBlocks`. -/
@[expose] def yes2Empty : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩, ⟨[1, 0], [1, 0]⟩]⟩

theorem yes2Empty_eq : yes2Empty = ⟨[⟨[0, 1], [0, 1]⟩, ⟨[1, 0], [1, 0]⟩]⟩ := rfl

/-- Fixed unsatisfiable `r = 2` duplicate-free joker-free instance for
`StringEquationsEmptyBlocks` (the same block list `[0, 1]` cannot evaluate to both `[0, 1]` and
`[1, 0]`). -/
@[expose] def no2Empty : StringEquationsSystem :=
  ⟨[⟨[0, 1], [0, 1]⟩, ⟨[1, 0], [0, 1]⟩]⟩

/-- Reversal-wall length `K(κ) = 3κ² + 5κ + 7`, strictly exceeding the count of all non-wall blocks
in each equation of the Theorem 7 reduction. -/
@[expose] def wallLen7 (κ : ℕ) : ℕ :=
  3 * κ * κ + 5 * κ + 7

theorem wallLen7_eq (κ : ℕ) : wallLen7 κ = 3 * κ * κ + 5 * κ + 7 := rfl

/-- Separator block `Z` ID for the repaired Theorem 7 reduction. -/
@[expose] def idZ7 : ℕ := 0

/-- Separator block `Z'` ID for the repaired Theorem 7 reduction. -/
@[expose] def idZ7' : ℕ := 1

/-- Vertex-section gap block `A_i` ID for Theorem 7. -/
@[expose] def idA7 (i : ℕ) : ℕ := 2 + i

/-- Edge-section gap block `B_{idx}` ID for Theorem 7. -/
@[expose] def idB7 (κ idx : ℕ) : ℕ := κ + 3 + idx

/-- First `Γ`-bracket block `Γ_s` ID for Theorem 7. -/
@[expose] def idG7 (κ pLen s : ℕ) : ℕ := κ + pLen + 4 + s

/-- Second `Γ'`-bracket block `Γ'_s` ID for Theorem 7. -/
@[expose] def idG7' (κ pLen s : ℕ) : ℕ := 3 * κ + pLen + 5 + s

/-- Reversal-wall block `Φ_t` ID for Theorem 7. -/
@[expose] def idPhi7 (κ pLen t : ℕ) : ℕ := 5 * κ + pLen + 6 + t

/-- First vertex-choice block `X_{i,j}` ID for Theorem 7. -/
@[expose] def idX7 (κ pLen i j : ℕ) : ℕ :=
  5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j)

/-- Second vertex-choice block `X'_{i,j}` ID for Theorem 7. -/
@[expose] def idX7' (κ pLen i j : ℕ) : ℕ :=
  5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j)

theorem idZ7_eq : idZ7 = 0 := rfl
theorem idZ7'_eq : idZ7' = 1 := rfl
theorem idA7_eq (i : ℕ) : idA7 i = 2 + i := rfl
theorem idB7_eq (κ idx : ℕ) : idB7 κ idx = κ + 3 + idx := rfl
theorem idG7_eq (κ pLen s : ℕ) : idG7 κ pLen s = κ + pLen + 4 + s := rfl
theorem idG7'_eq (κ pLen s : ℕ) : idG7' κ pLen s = 3 * κ + pLen + 5 + s := rfl
theorem idPhi7_eq (κ pLen t : ℕ) : idPhi7 κ pLen t = 5 * κ + pLen + 6 + t := rfl
theorem idX7_eq (κ pLen i j : ℕ) :
    idX7 κ pLen i j = 5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) := rfl
theorem idX7'_eq (κ pLen i j : ℕ) :
    idX7' κ pLen i j = 5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) := rfl

/-- Prefix block list `Γ₀, Γ₁, …, Γ_{2κ}` parameterized by `mkG`. -/
@[expose] def gammaBlocks7 (mkG : ℕ → ℕ) (κ : ℕ) : List ℕ :=
  (List.range (2 * κ + 1)).map mkG

theorem gammaBlocks7_eq (mkG : ℕ → ℕ) (κ : ℕ) :
    gammaBlocks7 mkG κ = (List.range (2 * κ + 1)).map mkG := rfl

/-- Forward reversal-wall blocks `Φ₀, …, Φ_{K-1}`. -/
@[expose] def phiBlocks7 (κ pLen : ℕ) : List ℕ :=
  (List.range (wallLen7 κ)).map (idPhi7 κ pLen)

theorem phiBlocks7_eq (κ pLen : ℕ) :
    phiBlocks7 κ pLen = (List.range (wallLen7 κ)).map (idPhi7 κ pLen) := rfl

/-- Reversed reversal-wall blocks `Φ_{K-1}, …, Φ₀`. -/
@[expose] def phiBlocks7Rev (κ pLen : ℕ) : List ℕ :=
  (List.range (wallLen7 κ)).map fun t ↦ idPhi7 κ pLen (wallLen7 κ - 1 - t)

theorem phiBlocks7Rev_eq (κ pLen : ℕ) :
    phiBlocks7Rev κ pLen =
      (List.range (wallLen7 κ)).map fun t ↦ idPhi7 κ pLen (wallLen7 κ - 1 - t) := rfl

/-- Vertex-section block sequence with `Γ`-brackets around each vertex group. -/
@[expose] def vertBlocks7 (κ : ℕ) (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) : List ℕ :=
  [mkG 0, idA7 0] ++ (List.range κ).flatMap fun i ↦
    [mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
      [mkG (2 * i + 2), idA7 (i + 1)]

theorem vertBlocks7_eq (κ : ℕ) (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) :
    vertBlocks7 κ mkG mkX = [mkG 0, idA7 0] ++ (List.range κ).flatMap fun i ↦
      [mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
        [mkG (2 * i + 2), idA7 (i + 1)] := rfl

/-- Edge-section block sequence for Theorem 7. -/
@[expose] def edgeBlocks7 (κ : ℕ) (ps : List (ℕ × ℕ)) (mkX : ℕ → ℕ → ℕ) : List ℕ :=
  [idB7 κ 0] ++ ps.zipIdx.flatMap fun (p, idx) ↦
    [mkX p.1 p.2, mkX p.2 p.1, idB7 κ (idx + 1)]

theorem edgeBlocks7_eq (κ : ℕ) (ps : List (ℕ × ℕ)) (mkX : ℕ → ℕ → ℕ) :
    edgeBlocks7 κ ps mkX = [idB7 κ 0] ++ ps.zipIdx.flatMap fun (p, idx) ↦
      [mkX p.1 p.2, mkX p.2 p.1, idB7 κ (idx + 1)] := rfl

/-- Vertex target section with `γ`-brackets:
`γ x₀ ∏_{v=0}^{n-1} (γ v^m γ x_{v+1})`. -/
@[expose] def mkVertSecGamma (n m γ : ℕ) : List ℕ :=
  [γ, n] ++ (List.range n).flatMap fun v ↦ [γ] ++ List.replicate m v ++ [γ, n + v + 1]

theorem mkVertSecGamma_eq (n m γ : ℕ) :
    mkVertSecGamma n m γ =
      [γ, n] ++ (List.range n).flatMap fun v ↦ [γ] ++ List.replicate m v ++ [γ, n + v + 1] := rfl

/-- Repaired reduction from `Clique` to `r = 2` duplicate-free joker-free
`StringEquationsEmptyBlocks` (`arXiv:2104.14171`, Theorem 7 / `prop:W-hard-2eq-emptyBlocks`),
using a pigeonhole reversal wall `Φ₀ … Φ_{K-1}` in place of the 2-block `Φ₁ Φ₂` gadget. -/
@[expose] def cliqueTo2EqEmpty (x : CliqueInstance) : StringEquationsSystem :=
  let κ := cliqueCappedM x
  let n := x.graph.distinctVertices.length
  let es := cliqueOrderedEdges x.graph
  if decide (x.m ≤ 2) then
    if cliqueSmallDecide x then yes2Empty else no2Empty
  else if decide (n < x.m) || decide (es.length = 0) then
    no2Empty
  else
    let ps := orderedPairs κ
    let pLen := ps.length
    let K := wallLen7 κ
    let z := 2 * n + es.length + 2
    let γ := 2 * n + es.length + 3
    let phiBase := 2 * n + es.length + 4
    let tail := [z] ++ mkVertSecGamma n (κ - 1) γ ++ [z] ++ mkEdgeSec (2 * n + 1) es
    let tgt1 := List.replicate (2 * κ + 1) γ ++
      (List.range K).map (fun t ↦ phiBase + t) ++ tail
    let tgt2 := List.replicate (2 * κ + 1) γ ++
      (List.range K).map (fun t ↦ phiBase + (K - 1 - t)) ++ tail
    let blks1 := gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
      [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
      [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)
    let blks2 := gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
      [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
      [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)
    ⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩

theorem cliqueTo2EqEmpty_eq (x : CliqueInstance) :
    cliqueTo2EqEmpty x =
      let κ := cliqueCappedM x
      let n := x.graph.distinctVertices.length
      let es := cliqueOrderedEdges x.graph
      if decide (x.m ≤ 2) then
        if cliqueSmallDecide x then yes2Empty else no2Empty
      else if decide (n < x.m) || decide (es.length = 0) then
        no2Empty
      else
        let ps := orderedPairs κ
        let pLen := ps.length
        let K := wallLen7 κ
        let z := 2 * n + es.length + 2
        let γ := 2 * n + es.length + 3
        let phiBase := 2 * n + es.length + 4
        let tail := [z] ++ mkVertSecGamma n (κ - 1) γ ++ [z] ++ mkEdgeSec (2 * n + 1) es
        let tgt1 := List.replicate (2 * κ + 1) γ ++
          (List.range K).map (fun t ↦ phiBase + t) ++ tail
        let tgt2 := List.replicate (2 * κ + 1) γ ++
          (List.range K).map (fun t ↦ phiBase + (K - 1 - t)) ++ tail
        let blks1 := gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
          [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
          [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)
        let blks2 := gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
          [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
          [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)
        ⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩ :=
  rfl

private theorem nodup_vertBlocks7 {κ : ℕ} {mkG : ℕ → ℕ} {mkX : ℕ → ℕ → ℕ}
    (hinjG : ∀ s₁ s₂, s₁ < 2 * κ + 1 → s₂ < 2 * κ + 1 → mkG s₁ = mkG s₂ → s₁ = s₂)
    (hinjX : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
      mkX i₁ j₁ = mkX i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hG_gt : ∀ s, s < 2 * κ + 1 → κ + 2 < mkG s)
    (hX_gt : ∀ i j, i < κ → j < κ → κ + 2 < mkX i j)
    (hGX : ∀ s i j, s < 2 * κ + 1 → i < κ → j < κ → mkG s ≠ mkX i j) :
    (vertBlocks7 κ mkG mkX).Nodup := by
  unfold vertBlocks7
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h; have := hG_gt 0 (by omega); simp only [idA7] at h; omega
  · rw [List.nodup_flatMap]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [List.mem_range] at hi
      rw [List.append_assoc, List.nodup_append, List.nodup_append]
      refine ⟨List.nodup_singleton _, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · refine List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (List.nodup_range.filter _)
          simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
          exact (hinjX i j₁ i j₂ hi hj₁.1 hi hj₂.1 heq).2
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          intro h; have := hG_gt (2 * i + 2) (by omega); simp only [idA7] at h; omega
        · intro a ha b hb heq
          subst heq
          simp only [List.mem_map, List.mem_filter, List.mem_range] at ha
          obtain ⟨j, ⟨hj, _⟩, rfl⟩ := ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with h | h
          · exact hGX (2 * i + 2) i j (by omega) hi hj h.symm
          · have := hX_gt i j hi hj; simp only [idA7] at h; omega
      · intro a ha b hb heq
        simp only [List.mem_singleton] at ha; subst ha; subst heq
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with ⟨j, ⟨hj, _⟩, h⟩ | h | h
        · exact hGX (2 * i + 1) i j (by omega) hi hj h.symm
        · have := hinjG (2 * i + 1) (2 * i + 2) (by omega) (by omega) h; omega
        · have := hG_gt (2 * i + 1) (by omega); simp only [idA7] at h; omega
    · refine List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne a ha₁ ha₂ ↦ ?_
      simp only [List.mem_range] at hi₁ hi₂
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
      rcases ha₁ with (rfl | ⟨j₁, ⟨hj₁, _⟩, rfl⟩) | rfl | rfl <;>
        rcases ha₂ with (h | ⟨j₂, ⟨hj₂, _⟩, h⟩) | h | h
      · have := hinjG _ _ (by omega) (by omega) h; omega
      · exact hGX (2 * i₁ + 1) i₂ j₂ (by omega) hi₂ hj₂ h.symm
      · have := hinjG _ _ (by omega) (by omega) h; omega
      · have := hG_gt (2 * i₁ + 1) (by omega); simp only [idA7] at h; omega
      · exact hGX (2 * i₂ + 1) i₁ j₁ (by omega) hi₁ hj₁ h.symm
      · exact hne (hinjX i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ h.symm).1
      · exact hGX (2 * i₂ + 2) i₁ j₁ (by omega) hi₁ hj₁ h.symm
      · have := hX_gt i₁ j₁ hi₁ hj₁; simp only [idA7] at h; omega
      · have := hinjG _ _ (by omega) (by omega) h; omega
      · exact hGX (2 * i₁ + 2) i₂ j₂ (by omega) hi₂ hj₂ h.symm
      · have := hinjG _ _ (by omega) (by omega) h; omega
      · have := hG_gt (2 * i₁ + 2) (by omega); simp only [idA7] at h; omega
      · have := hG_gt (2 * i₂ + 1) (by omega); simp only [idA7] at h; omega
      · have := hX_gt i₂ j₂ hi₂ hj₂; simp only [idA7] at h; omega
      · have := hG_gt (2 * i₂ + 2) (by omega); simp only [idA7] at h; omega
      · simp only [idA7] at h; omega
  · intro a ha b hb heq
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    rcases ha with rfl | rfl
    · rcases hbi with (h | ⟨j, ⟨hj, _⟩, h⟩) | h | h
      · have := hinjG 0 (2 * i + 1) (by omega) (by omega) h; omega
      · exact hGX 0 i j (by omega) hi hj h.symm
      · have := hinjG 0 (2 * i + 2) (by omega) (by omega) h; omega
      · have := hG_gt 0 (by omega); simp only [idA7] at h; omega
    · rcases hbi with (h | ⟨j, ⟨hj, _⟩, h⟩) | h | h
      · have := hG_gt (2 * i + 1) (by omega); simp only [idA7] at h; omega
      · have := hX_gt i j hi hj; simp only [idA7] at h; omega
      · have := hG_gt (2 * i + 2) (by omega); simp only [idA7] at h; omega
      · simp only [idA7] at h; omega

private theorem nodup_edgeBlocks7 {κ : ℕ} {mkX : ℕ → ℕ → ℕ}
    (hinj : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
      mkX i₁ j₁ = mkX i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)
    (hgt : ∀ i j, i < κ → j < κ → κ + (orderedPairs κ).length + 3 < mkX i j) :
    (edgeBlocks7 κ (orderedPairs κ) mkX).Nodup := by
  set ps := orderedPairs κ
  unfold edgeBlocks7
  rw [List.singleton_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, not_exists, not_and]
    intro x hx hmem
    have hp := mem_of_mem_zipIdx hx
    obtain ⟨h1, h2, _⟩ := mem_orderedPairs_iff.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq
    · have := hgt x.1.1 x.1.2 h1 h2; simp only [idB7] at heq; omega
    · have := hgt x.1.2 x.1.1 h2 h1; simp only [idB7] at heq; omega
    · simp only [idB7] at heq; omega
  · rw [List.nodup_flatMap]
    have hps_nodup : ps.Nodup := by
      refine (pairLexLt_orderedPairs κ).imp ?_
      intro a b h heq; subst heq; exact pairLexLt_irrefl a h
    have hzip_nodup : ps.zipIdx.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hs := congrArg Prod.snd hij
      simp only [List.getElem_zipIdx, Nat.zero_add] at hs
      exact Fin.ext hs
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hp := mem_of_mem_zipIdx hx
      obtain ⟨h1, h2, h12⟩ := mem_orderedPairs_iff.1 hp
      have hx2_lt : x.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hgt1 := hgt x.1.1 x.1.2 h1 h2
      have hgt2 := hgt x.1.2 x.1.1 h2 h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun heq ↦ Nat.ne_of_lt h12 (hinj x.1.1 x.1.2 x.1.2 x.1.1 h1 h2 h2 h1 heq).1,
        fun heq ↦ by simp only [idB7] at heq; omega⟩,
        fun heq ↦ by simp only [idB7] at heq; omega⟩
    · refine hzip_nodup.imp_of_mem fun {x y} hx hy hne a ha₁ ha₂ ↦ ?_
      have hpx := mem_of_mem_zipIdx hx
      have hpy := mem_of_mem_zipIdx hy
      obtain ⟨hx1, hx2, hx12⟩ := mem_orderedPairs_iff.1 hpx
      obtain ⟨hy1, hy2, hy12⟩ := mem_orderedPairs_iff.1 hpy
      have hidx_ne : x.2 ≠ y.2 := by
        intro heq
        obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hx
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk₁ hk₂
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget₁ hget₂
        have hk : k₁ = k₂ := by
          have s1 := congrArg Prod.snd hget₁; have s2 := congrArg Prod.snd hget₂
          dsimp only at s1 s2; omega
        subst hk; exact hne (hget₁.symm.trans hget₂)
      have hxp_ne : x.1 ≠ y.1 := by
        intro heq
        obtain ⟨k₁, hk₁, hget₁⟩ := List.getElem_of_mem hx
        obtain ⟨k₂, hk₂, hget₂⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk₁ hk₂
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget₁ hget₂
        have h1 := congrArg Prod.fst hget₁; have h2 := congrArg Prod.fst hget₂
        dsimp only at h1 h2
        have hk : k₁ = k₂ := (List.Nodup.getElem_inj_iff hps_nodup).1 (h1.trans (heq.trans h2.symm))
        subst hk; exact hidx_ne (by
          have s1 := congrArg Prod.snd hget₁; have s2 := congrArg Prod.snd hget₂
          dsimp only at s1 s2; omega)
      have hx2_lt : x.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hy2_lt : y.2 < ps.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← hget]; exact hk
      have hgx1 := hgt x.1.1 x.1.2 hx1 hx2
      have hgx2 := hgt x.1.2 x.1.1 hx2 hx1
      have hgy1 := hgt y.1.1 y.1.2 hy1 hy2
      have hgy2 := hgt y.1.2 y.1.1 hy2 hy1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha₁ ha₂
      rcases ha₁ with rfl | rfl | rfl <;> rcases ha₂ with h | h | h
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx1 hx2 hy1 hy2 h
        exact hxp_ne (Prod.ext e1 e2)
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx1 hx2 hy2 hy1 h; omega
      · simp only [idB7] at h; omega
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx2 hx1 hy1 hy2 h; omega
      · obtain ⟨e1, e2⟩ := hinj _ _ _ _ hx2 hx1 hy2 hy1 h
        exact hxp_ne (Prod.ext e2 e1)
      · simp only [idB7] at h; omega
      · simp only [idB7] at h; omega
      · simp only [idB7] at h; omega
      · simp only [idB7] at h; omega

/-- Length upper bound on `vertBlocks7`. -/
theorem length_vertBlocks7_le (κ : ℕ) (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) :
    (vertBlocks7 κ mkG mkX).length ≤ κ * κ + 3 * κ + 2 := by
  unfold vertBlocks7
  rw [List.length_append, List.length_flatMap]
  have hsum : ((List.range κ).map fun i ↦
      ([mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
        [mkG (2 * i + 2), idA7 (i + 1)]).length).sum ≤ κ * (κ + 3) := by
    have hle := List.sum_le_length_nsmul
      ((List.range κ).map fun i ↦
        ([mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
          [mkG (2 * i + 2), idA7 (i + 1)]).length)
      (κ + 3) fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        have hfl : ((List.range κ).filter fun j ↦ decide (j ≠ i)).length ≤ κ :=
          (List.length_filter_le _ _).trans (by simp)
        omega
    simpa [smul_eq_mul] using hle
  simp only [List.length_cons, List.length_nil]
  nlinarith

/-- Length upper bound on `edgeBlocks7`. -/
theorem length_edgeBlocks7_le (κ : ℕ) (mkX : ℕ → ℕ → ℕ) :
    (edgeBlocks7 κ (orderedPairs κ) mkX).length ≤ 3 * κ * κ + 1 := by
  set ps := orderedPairs κ
  unfold edgeBlocks7
  simp only [List.length_append, List.length_singleton, List.length_flatMap]
  have hmap : (ps.zipIdx.map fun (p, idx) ↦
      ([mkX p.1 p.2, mkX p.2 p.1, idB7 κ (idx + 1)]).length) = List.replicate ps.length 3 :=
    List.ext_getElem (by simp) fun j _ _ ↦ by simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  have hps := length_orderedPairs_le κ
  nlinarith

/-- Tighter length bound for `orderedPairs κ` (`2 * (orderedPairs κ).length ≤ κ * κ`). -/
theorem two_mul_length_orderedPairs_le (κ : ℕ) :
    2 * (orderedPairs κ).length ≤ κ * κ := by
  simp only [orderedPairs_eq]
  have hsum : ((List.range κ).map fun i ↦
      ((List.range κ).filter fun j ↦ decide (i < j)).length).sum * 2 ≤ κ * κ := by
    have hrec : ∀ m : ℕ, 2 * ((List.range m).map fun i ↦
        ((List.range m).filter fun j ↦ decide (i < j)).length).sum = m * (m - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        nth_rw 2 [List.range_succ]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hlast : ((List.range (m + 1)).filter fun j ↦ decide (m < j)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro j hj; simp only [List.mem_range] at hj; simp [show ¬m < j by omega]
        have hstep : ((List.range m).map fun i ↦
            ((List.range (m + 1)).filter fun j ↦ decide (i < j)).length) =
            ((List.range m).map fun i ↦
              ((List.range m).filter fun j ↦ decide (i < j)).length + 1) := by
          refine List.map_congr_left fun i hi ↦ ?_
          simp only [List.mem_range] at hi
          rw [List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
          simp [hi]
        rw [hlast, Nat.add_zero, hstep]
        have hadd1 : ∀ l : List ℕ, (l.map fun i ↦
            ((List.range m).filter fun j ↦ decide (i < j)).length + 1).sum =
            (l.map fun i ↦ ((List.range m).filter fun j ↦ decide (i < j)).length).sum +
              l.length := by
          intro l; induction l with
          | nil => simp
          | cons a as ihl => simp [ihl]; omega
        rw [hadd1, List.length_range, Nat.mul_add, ih]
        cases m with
        | zero => simp
        | succ m' =>
          simp only [Nat.add_sub_cancel]
          ring
    have h := hrec κ
    have hle : κ * (κ - 1) ≤ κ * κ := Nat.mul_le_mul_left κ (Nat.sub_le κ 1)
    omega
  rw [List.length_flatMap]
  have heq : ((List.range κ).map fun i ↦
      (((List.range κ).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)).length) =
      ((List.range κ).map fun i ↦ ((List.range κ).filter fun j ↦ decide (i < j)).length) :=
    List.map_congr_left fun _ _ ↦ by simp
  rw [heq]; omega

/-- Structural invariants of `cliqueTo2EqEmpty`: `r = 2`, duplicate-free, joker-free, and
`maxEqSize ≤ 6κ² + 10κ + 13`. -/
theorem cliqueTo2EqEmpty_props (x : CliqueInstance) :
    (cliqueTo2EqEmpty x).numEquations = 2 ∧
    (cliqueTo2EqEmpty x).IsDuplicateFree ∧
    (cliqueTo2EqEmpty x).HasNoJokers ∧
    (cliqueTo2EqEmpty x).maxEqSize ≤ 6 * x.m * x.m + 10 * x.m + 13 := by
  dsimp only [cliqueTo2EqEmpty]
  split_ifs with h1 h2 h3
  · exact ⟨rfl, by simp [yes2Empty, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by intro b hb; simp only [yes2Empty, StringEquationsSystem.mem_blockVars_iff,
        List.mem_cons, List.not_mem_nil, or_false] at hb
         obtain ⟨_, rfl | rfl, hm⟩ := hb <;>
           (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm;
            rcases hm with rfl | rfl <;>
              simp [yes2Empty, StringEquationsSystem.isJoker_iff,
                StringEquationsSystem.occCount_eq]),
      by simp [yes2Empty, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no2Empty, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by intro b hb; simp only [no2Empty, StringEquationsSystem.mem_blockVars_iff,
        List.mem_cons, List.not_mem_nil, or_false] at hb
         obtain ⟨_, rfl | rfl, hm⟩ := hb <;>
           (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm;
            rcases hm with rfl | rfl <;>
              simp [no2Empty, StringEquationsSystem.isJoker_iff,
                StringEquationsSystem.occCount_eq]),
      by simp [no2Empty, StringEquationsSystem.maxEqSize_eq]⟩
  · exact ⟨rfl, by simp [no2Empty, StringEquationsSystem.isDuplicateFree_iff,
      StringEquation.isDuplicateFree_iff],
      by intro b hb; simp only [no2Empty, StringEquationsSystem.mem_blockVars_iff,
        List.mem_cons, List.not_mem_nil, or_false] at hb
         obtain ⟨_, rfl | rfl, hm⟩ := hb <;>
           (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm;
            rcases hm with rfl | rfl <;>
              simp [no2Empty, StringEquationsSystem.isJoker_iff,
                StringEquationsSystem.occCount_eq]),
      by simp [no2Empty, StringEquationsSystem.maxEqSize_eq]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h3
    simp only [decide_eq_true_eq] at h1
    have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
    set κ := cliqueCappedM x
    set ps := orderedPairs κ
    set pLen := ps.length
    set K := wallLen7 κ
    have hκ_pos : 0 < κ := by omega
    have hinjX : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX7 κ pLen i₁ j₁ = idX7 κ pLen i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ _ hj₁ _ hj₂ heq
      simp only [idX7] at heq
      have hmul : κ * i₁ + j₁ = κ * i₂ + j₂ := by nlinarith
      have h1' : i₁ = i₂ := by
        have := congrArg (· / κ) hmul
        simpa [Nat.mul_add_div hκ_pos, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] using this
      subst h1'; exact ⟨rfl, by omega⟩
    have hinjX' : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX7' κ pLen i₁ j₁ = idX7' κ pLen i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ _ hj₁ _ hj₂ heq
      simp only [idX7'] at heq
      have hmul : κ * i₁ + j₁ = κ * i₂ + j₂ := by nlinarith
      have h1' : i₁ = i₂ := by
        have := congrArg (· / κ) hmul
        simpa [Nat.mul_add_div hκ_pos, Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] using this
      subst h1'; exact ⟨rfl, by omega⟩
    have hmem_v : ∀ (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) (a : ℕ), a ∈ vertBlocks7 κ mkG mkX →
        (∃ i ≤ κ, a = idA7 i) ∨ (∃ s < 2 * κ + 1, a = mkG s) ∨
          (∃ i < κ, ∃ j < κ, j ≠ i ∧ a = mkX i j) := by
      intro mkG mkX a ha
      simp only [vertBlocks7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at ha
      rcases ha with (rfl | rfl) | ⟨i, hi, (rfl | ⟨j, ⟨hj, hji⟩, rfl⟩) | rfl | rfl⟩
      · exact Or.inr (Or.inl ⟨0, by omega, rfl⟩)
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · exact Or.inr (Or.inl ⟨2 * i + 1, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, hi, j, hj, hji, rfl⟩)
      · exact Or.inr (Or.inl ⟨2 * i + 2, by omega, rfl⟩)
      · exact Or.inl ⟨i + 1, hi, rfl⟩
    have hmem_e : ∀ (mkX : ℕ → ℕ → ℕ) (a : ℕ), a ∈ edgeBlocks7 κ ps mkX →
        (∃ idx ≤ pLen, a = idB7 κ idx) ∨ (∃ i < κ, ∃ j < κ, j ≠ i ∧ a = mkX i j) := by
      intro mkX a ha
      simp only [edgeBlocks7, List.singleton_append, List.mem_cons, List.mem_flatMap] at ha
      rcases ha with rfl | ⟨y, hy, hm⟩
      · exact Or.inl ⟨0, Nat.zero_le _, rfl⟩
      · have hp := mem_of_mem_zipIdx hy
        obtain ⟨h1', h2', h12⟩ := mem_orderedPairs_iff.1 hp
        have hy2 : y.2 < pLen := by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy
          simp only [List.length_zipIdx] at hk
          simp only [List.getElem_zipIdx, Nat.zero_add] at hget
          rw [← hget]; exact hk
        simp only [List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inr ⟨y.1.1, h1', y.1.2, h2', Nat.ne_of_gt h12, rfl⟩
        · exact Or.inr ⟨y.1.2, h2', y.1.1, h1', Nat.ne_of_lt h12, rfl⟩
        · exact Or.inl ⟨y.2 + 1, hy2, rfl⟩
    have hdisjXX' : ∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
        idX7 κ pLen i₁ j₁ ≠ idX7' κ pLen i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ hi₁ hj₁ _ _
      simp only [idX7, idX7']
      have : i₁ * κ + j₁ < κ * κ := by
        calc i₁ * κ + j₁ < i₁ * κ + κ := by omega
          _ = (i₁ + 1) * κ := by ring
          _ ≤ κ * κ := Nat.mul_le_mul_right κ hi₁
      omega
    have hnodup_gen : ∀ (mkGp mkGv : ℕ → ℕ) (phiL : List ℕ) (z₁ z₂ : ℕ) (mkV mkE : ℕ → ℕ → ℕ),
        z₁ ≠ z₂ → z₁ ≤ 1 → z₂ ≤ 1 →
        phiL.Nodup →
        (∀ a ∈ phiL, 5 * κ + pLen + 6 ≤ a ∧ a < 5 * κ + pLen + 6 + K) →
        (∀ s₁ s₂, s₁ < 2 * κ + 1 → s₂ < 2 * κ + 1 → mkGp s₁ = mkGp s₂ → s₁ = s₂) →
        (∀ s₁ s₂, s₁ < 2 * κ + 1 → s₂ < 2 * κ + 1 → mkGv s₁ = mkGv s₂ → s₁ = s₂) →
        (∀ s, s < 2 * κ + 1 → κ + pLen + 4 ≤ mkGp s ∧ mkGp s < 5 * κ + pLen + 6) →
        (∀ s, s < 2 * κ + 1 → κ + pLen + 4 ≤ mkGv s ∧ mkGv s < 5 * κ + pLen + 6) →
        (∀ s₁ s₂, s₁ < 2 * κ + 1 → s₂ < 2 * κ + 1 → mkGp s₁ ≠ mkGv s₂) →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
          mkV i₁ j₁ = mkV i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ →
          mkE i₁ j₁ = mkE i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
        (∀ i j, i < κ → j < κ → 5 * κ + pLen + 6 + K ≤ mkV i j) →
        (∀ i j, i < κ → j < κ → 5 * κ + pLen + 6 + K ≤ mkE i j) →
        (∀ i₁ j₁ i₂ j₂, i₁ < κ → j₁ < κ → i₂ < κ → j₂ < κ → mkV i₁ j₁ ≠ mkE i₂ j₂) →
        (gammaBlocks7 mkGp κ ++ phiL ++ [z₁] ++ vertBlocks7 κ mkGv mkV ++
          [z₂] ++ edgeBlocks7 κ ps mkE).Nodup := by
      intro mkGp mkGv phiL z₁ z₂ mkV mkE hz h1z h2z hphi_nd hphi_rng
        hiGp hiGv hrGp hrGv hdG hiV hiE hgV hgE hdX
      have hndGp : (gammaBlocks7 mkGp κ).Nodup :=
        List.Nodup.map_on (fun s₁ hs₁ s₂ hs₂ h ↦
          hiGp s₁ s₂ (List.mem_range.1 hs₁) (List.mem_range.1 hs₂) h) List.nodup_range
      have hndV : (vertBlocks7 κ mkGv mkV).Nodup :=
        nodup_vertBlocks7 hiGv hiV
          (fun s hs ↦ by have := (hrGv s hs).1; omega)
          (fun i j hi hj ↦ by have := hgV i j hi hj; omega)
          (fun s i j hs hi hj h ↦ by have := (hrGv s hs).2; have := hgV i j hi hj; omega)
      have hndE : (edgeBlocks7 κ ps mkE).Nodup :=
        nodup_edgeBlocks7 hiE fun i j hi hj ↦ by
          have := hgE i j hi hj; dsimp only [pLen, ps] at this; omega
      -- Every component lies in a pairwise disjoint region of `ℕ`
      simp only [List.append_assoc, List.nodup_append]
      refine ⟨hndGp, ⟨hphi_nd, ⟨List.nodup_singleton _, ⟨hndV, ⟨List.nodup_singleton _, hndE,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro a ha b hb heq
        simp only [List.mem_singleton] at ha; subst ha; subst heq
        rcases hmem_e mkE _ hb with ⟨idx, _, h⟩ | ⟨i, hi, j, hj, _, h⟩
        · simp only [idB7] at h; omega
        · have := hgE i j hi hj; omega
      · intro a ha b hb heq; subst heq
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hmem_v mkGv mkV a ha with ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨i, hi, j, hj, _, rfl⟩
        · rcases hb with h | hb
          · simp only [idA7] at h; omega
          · rcases hmem_e mkE _ hb with ⟨idx, _, h⟩ | ⟨i', hi', j', hj', _, h⟩
            · simp only [idA7, idB7] at h; omega
            · have := hgE i' j' hi' hj'; simp only [idA7] at h; omega
        · rcases hb with h | hb
          · have := (hrGv s hs).1; omega
          · rcases hmem_e mkE _ hb with ⟨idx, hidx, h⟩ | ⟨i', hi', j', hj', _, h⟩
            · have := (hrGv s hs).1; simp only [idB7] at h; omega
            · have := (hrGv s hs).2; have := hgE i' j' hi' hj'; omega
        · rcases hb with h | hb
          · have := hgV i j hi hj; omega
          · rcases hmem_e mkE _ hb with ⟨idx, hidx, h⟩ | ⟨i', hi', j', hj', _, h⟩
            · have := hgV i j hi hj; simp only [idB7] at h; omega
            · exact hdX i j i' j' hi hj hi' hj' h
      · intro a ha b hb heq
        simp only [List.mem_singleton] at ha; subst ha; subst heq
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hv | h | he
        · rcases hmem_v mkGv mkV _ hv with ⟨i, _, h⟩ | ⟨s, hs, h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idA7] at h; omega
          · have := (hrGv s hs).1; omega
          · have := hgV i j hi hj; omega
        · exact hz h
        · rcases hmem_e mkE _ he with ⟨idx, _, h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idB7] at h; omega
          · have := hgE i j hi hj; omega
      · intro a ha b hb heq; subst heq
        obtain ⟨ha1, ha2⟩ := hphi_rng a ha
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with rfl | hv | rfl | he
        · omega
        · rcases hmem_v mkGv mkV _ hv with ⟨i, hi, h⟩ | ⟨s, hs, h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idA7] at h; omega
          · have := (hrGv s hs).2; omega
          · have := hgV i j hi hj; omega
        · omega
        · rcases hmem_e mkE _ he with ⟨idx, hidx, h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idB7] at h; omega
          · have := hgE i j hi hj; omega
      · intro a ha b hb heq; subst heq
        simp only [gammaBlocks7, List.mem_map, List.mem_range] at ha
        obtain ⟨s, hs, rfl⟩ := ha
        obtain ⟨hs1, hs2⟩ := hrGp s hs
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hphi | rfl | hv | rfl | he
        · have := (hphi_rng _ hphi).1; omega
        · omega
        · rcases hmem_v mkGv mkV _ hv with ⟨i, hi, h⟩ | ⟨s', hs', h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idA7] at h; omega
          · exact hdG s s' hs hs' h
          · have := hgV i j hi hj; omega
        · omega
        · rcases hmem_e mkE _ he with ⟨idx, hidx, h⟩ | ⟨i, hi, j, hj, _, h⟩
          · simp only [idB7] at h; omega
          · have := hgE i j hi hj; omega
    have hndPhi : (phiBlocks7 κ pLen).Nodup :=
      List.Nodup.map_on (fun a _ b _ h ↦ by simp only [idPhi7] at h; omega) List.nodup_range
    have hndPhiRev : (phiBlocks7Rev κ pLen).Nodup :=
      List.Nodup.map_on (fun a ha b hb h ↦ by
        simp only [List.mem_range] at ha hb; simp only [idPhi7] at h; omega) List.nodup_range
    have hnd1 : (gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
        [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
        [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)).Nodup :=
      hnodup_gen (idG7 κ pLen) (idG7' κ pLen) (phiBlocks7 κ pLen) idZ7 idZ7'
        (idX7 κ pLen) (idX7' κ pLen) (by decide) (by decide) (by decide) hndPhi
        (fun a ha ↦ by
          simp only [phiBlocks7, List.mem_map, List.mem_range] at ha
          obtain ⟨t, ht, rfl⟩ := ha; simp only [idPhi7]; omega)
        (fun s₁ s₂ _ _ h ↦ by simp only [idG7] at h; omega)
        (fun s₁ s₂ _ _ h ↦ by simp only [idG7'] at h; omega)
        (fun s hs ↦ by simp only [idG7]; omega)
        (fun s hs ↦ by simp only [idG7']; omega)
        (fun s₁ s₂ hs₁ hs₂ h ↦ by simp only [idG7, idG7'] at h; omega)
        hinjX hinjX' (fun _ _ _ _ ↦ by simp only [idX7]; omega)
        (fun _ _ _ _ ↦ by simp only [idX7']; omega) hdisjXX'
    have hnd2 : (gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
        [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
        [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)).Nodup :=
      hnodup_gen (idG7' κ pLen) (idG7 κ pLen) (phiBlocks7Rev κ pLen) idZ7' idZ7
        (idX7' κ pLen) (idX7 κ pLen) (by decide) (by decide) (by decide) hndPhiRev
        (fun a ha ↦ by
          simp only [phiBlocks7Rev, List.mem_map, List.mem_range] at ha
          obtain ⟨t, ht, rfl⟩ := ha; simp only [idPhi7]; omega)
        (fun s₁ s₂ _ _ h ↦ by simp only [idG7'] at h; omega)
        (fun s₁ s₂ _ _ h ↦ by simp only [idG7] at h; omega)
        (fun s hs ↦ by simp only [idG7']; omega)
        (fun s hs ↦ by simp only [idG7]; omega)
        (fun s₁ s₂ hs₁ hs₂ h ↦ by simp only [idG7, idG7'] at h; omega)
        hinjX' hinjX (fun _ _ _ _ ↦ by simp only [idX7']; omega)
        (fun _ _ _ _ ↦ by simp only [idX7]; omega)
        (fun i₁ j₁ i₂ j₂ hi₁ hj₁ hi₂ hj₂ h ↦ hdisjXX' i₂ j₂ i₁ j₁ hi₂ hj₂ hi₁ hj₁ h.symm)
    -- Every block occurs in both equations, so `occCount b = 2 ≠ 1`
    have hmem_G_in_V : ∀ mkG mkX s, s < 2 * κ + 1 → mkG s ∈ vertBlocks7 κ mkG mkX := by
      intro mkG mkX s hs
      simp only [vertBlocks7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range]
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact Or.inl (Or.inl rfl)
      · right
        refine ⟨(s - 1) / 2, by omega, ?_⟩
        by_cases hev : (s - 1) % 2 = 0
        · left; left; congr 1; omega
        · right; left; congr 1; omega
    have hmem_X_in_E : ∀ mkX i j, i < κ → j < κ → j ≠ i →
        mkX i j ∈ edgeBlocks7 κ ps mkX := by
      intro mkX i j hi hj hji
      simp only [edgeBlocks7, List.mem_append, List.mem_singleton, List.mem_flatMap]
      right
      rcases lt_trichotomy i j with hij | rfl | hlt
      · have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hi, hj, hij⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
        refine ⟨((i, j), idx), ?_, by simp⟩
        have hm' : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
        simpa [hget] using hm'
      · exact absurd rfl hji
      · have hp : (j, i) ∈ ps := mem_orderedPairs_iff.2 ⟨hj, hi, hlt⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
        refine ⟨((j, i), idx), ?_, by simp⟩
        have hm' : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
        simpa [hget] using hm'
    have hmem_A_in_V : ∀ mkG mkX i, i ≤ κ → idA7 i ∈ vertBlocks7 κ mkG mkX := by
      intro mkG mkX i hi
      simp only [vertBlocks7, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨i - 1, by omega, Or.inr (Or.inr (by congr 1; omega))⟩
    have hmem_X_in_V : ∀ mkG mkX i j, i < κ → j < κ → j ≠ i →
        mkX i j ∈ vertBlocks7 κ mkG mkX := by
      intro mkG mkX i j hi hj hji
      simp only [vertBlocks7, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      exact Or.inr ⟨i, hi, Or.inl (Or.inr ⟨j, ⟨hj, hji⟩, rfl⟩)⟩
    have hmem_B_in_E : ∀ mkX idx, idx ≤ pLen → idB7 κ idx ∈ edgeBlocks7 κ ps mkX := by
      intro mkX idx hidx
      simp only [edgeBlocks7, List.mem_append, List.mem_singleton, List.mem_flatMap]
      rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · exact Or.inl rfl
      · right
        have hlt : idx - 1 < ps.length := by omega
        refine ⟨(ps[idx - 1], idx - 1), ?_, by simp [show idx - 1 + 1 = idx by omega]⟩
        have hm' : ps.zipIdx[idx - 1]'(by simp [hlt]) ∈ ps.zipIdx := List.getElem_mem _
        simpa using hm'
    have hmem_same : ∀ b,
        (b ∈ gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
          [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
          [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)) ↔
        (b ∈ gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
          [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
          [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)) := by
      intro b
      have hphi_iff : b ∈ phiBlocks7 κ pLen ↔ b ∈ phiBlocks7Rev κ pLen := by
        simp only [phiBlocks7, phiBlocks7Rev, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨K - 1 - t, by omega, by congr 1; omega⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨K - 1 - t, by omega, rfl⟩
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (((((h | h) | rfl) | h) | rfl) | h)
        · simp only [gammaBlocks7, List.mem_map, List.mem_range] at h
          obtain ⟨s, hs, rfl⟩ := h
          exact Or.inl (Or.inl (Or.inr (hmem_G_in_V _ _ s hs)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hphi_iff.1 h)))))
        · exact Or.inl (Or.inr rfl)
        · rcases hmem_v _ _ b h with ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨i, hi, j, hj, hji, rfl⟩
          · exact Or.inl (Or.inl (Or.inr (hmem_A_in_V _ _ i hi)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)))))
          · exact Or.inr (hmem_X_in_E _ i j hi hj hji)
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · rcases hmem_e _ b h with ⟨idx, hidx, rfl⟩ | ⟨i, hi, j, hj, hji, rfl⟩
          · exact Or.inr (hmem_B_in_E _ idx hidx)
          · exact Or.inl (Or.inl (Or.inr (hmem_X_in_V _ _ i j hi hj hji)))
      · rintro (((((h | h) | rfl) | h) | rfl) | h)
        · simp only [gammaBlocks7, List.mem_map, List.mem_range] at h
          obtain ⟨s, hs, rfl⟩ := h
          exact Or.inl (Or.inl (Or.inr (hmem_G_in_V _ _ s hs)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hphi_iff.2 h)))))
        · exact Or.inl (Or.inr rfl)
        · rcases hmem_v _ _ b h with ⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨i, hi, j, hj, hji, rfl⟩
          · exact Or.inl (Or.inl (Or.inr (hmem_A_in_V _ _ i hi)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
              (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)))))
          · exact Or.inr (hmem_X_in_E _ i j hi hj hji)
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · rcases hmem_e _ b h with ⟨idx, hidx, rfl⟩ | ⟨i, hi, j, hj, hji, rfl⟩
          · exact Or.inr (hmem_B_in_E _ idx hidx)
          · exact Or.inl (Or.inl (Or.inr (hmem_X_in_V _ _ i j hi hj hji)))
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro eq heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl
      · exact hnd1
      · exact hnd2
    · intro b hb
      simp only [StringEquationsSystem.mem_blockVars_iff, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      obtain ⟨_, rfl | rfl, hm⟩ := hb
      · have hm2 := (hmem_same b).1 hm
        simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only at hm ⊢
        rw [List.count_append]
        have hc1 := List.count_pos_iff.2 hm
        have hc2 := List.count_pos_iff.2 hm2
        omega
      · have hm1 := (hmem_same b).2 hm
        simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        dsimp only at hm ⊢
        rw [List.count_append]
        have hc1 := List.count_pos_iff.2 hm1
        have hc2 := List.count_pos_iff.2 hm
        omega
    · have hlenG1 : (gammaBlocks7 (idG7 κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7]
      have hlenG2 : (gammaBlocks7 (idG7' κ pLen) κ).length = 2 * κ + 1 := by simp [gammaBlocks7]
      have hlenP1 : (phiBlocks7 κ pLen).length = K := by simp [phiBlocks7, K]
      have hlenP2 : (phiBlocks7Rev κ pLen).length = K := by simp [phiBlocks7Rev, K]
      have hlenV1 := length_vertBlocks7_le κ (idG7' κ pLen) (idX7 κ pLen)
      have hlenV2 := length_vertBlocks7_le κ (idG7 κ pLen) (idX7' κ pLen)
      have hlenE1 : (edgeBlocks7 κ ps (idX7' κ pLen)).length ≤ 3 * (κ * κ / 2) + 2 := by
        unfold edgeBlocks7
        simp only [List.length_append, List.length_singleton, List.length_flatMap]
        have hmap : (ps.zipIdx.map fun (p, idx) ↦
            ([idX7' κ pLen p.1 p.2, idX7' κ pLen p.2 p.1, idB7 κ (idx + 1)]).length) =
            List.replicate ps.length 3 := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        rw [hmap, List.sum_replicate, smul_eq_mul]
        have h2 : 2 * ps.length ≤ κ * κ := two_mul_length_orderedPairs_le κ
        omega
      have hlenE2 : (edgeBlocks7 κ ps (idX7 κ pLen)).length ≤ 3 * (κ * κ / 2) + 2 := by
        unfold edgeBlocks7
        simp only [List.length_append, List.length_singleton, List.length_flatMap]
        have hmap : (ps.zipIdx.map fun (p, idx) ↦
            ([idX7 κ pLen p.1 p.2, idX7 κ pLen p.2 p.1, idB7 κ (idx + 1)]).length) =
            List.replicate ps.length 3 := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
        rw [hmap, List.sum_replicate, smul_eq_mul]
        have h2 : 2 * ps.length ≤ κ * κ := two_mul_length_orderedPairs_le κ
        omega
      simp only [StringEquationsSystem.maxEqSize_eq, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, Nat.zero_max, List.length_append, List.length_singleton,
        hlenG1, hlenG2, hlenP1, hlenP2]
      rw [max_le_iff]
      have hK_def : K = 3 * κ * κ + 5 * κ + 7 := rfl
      have hκ' : κ = x.m := hκ
      have hdiv_le : 2 * (κ * κ / 2) ≤ κ * κ := Nat.mul_div_le (κ * κ) 2
      constructor <;> (rw [hK_def, ← hκ']; nlinarith)

/-- `cliqueTo2EqEmpty` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueTo2EqEmpty :
    ComputableInPolyTime cliqueTo2EqEmpty encCliqueInstance encStringEquations := by
  unfold cliqueTo2EqEmpty
  have hm := computableInPolyTime_clique_m
  have hG := computableInPolyTime_clique_graph
  have hκ := computableInPolyTime_cliqueCappedM
  have hn := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hes := computableInPolyTime_cliqueOrderedEdges.comp hG
  have hsmall : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m ≤ 2))
      encCliqueInstance encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 2) hm)).of_enc_eq fun x ↦ by
      congr 1; change decide (x.m ≤ 2) = !decide (2 < x.m)
      by_cases h : 2 < x.m
      · simp [h, show ¬x.m ≤ 2 by omega]
      · simp [h, show x.m ≤ 2 by omega]
  have hbad := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hm)
    (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list _).comp hes) (ComputableInPolyTime.const 0))
  have hmain : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let κ := cliqueCappedM x
        let n := x.graph.distinctVertices.length
        let es := cliqueOrderedEdges x.graph
        let ps := orderedPairs κ
        let pLen := ps.length
        let K := wallLen7 κ
        let z := 2 * n + es.length + 2
        let γ := 2 * n + es.length + 3
        let phiBase := 2 * n + es.length + 4
        let tail := [z] ++ mkVertSecGamma n (κ - 1) γ ++ [z] ++ mkEdgeSec (2 * n + 1) es
        let tgt1 := List.replicate (2 * κ + 1) γ ++
          (List.range K).map (fun t ↦ phiBase + t) ++ tail
        let tgt2 := List.replicate (2 * κ + 1) γ ++
          (List.range K).map (fun t ↦ phiBase + (K - 1 - t)) ++ tail
        let blks1 := gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
          [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
          [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)
        let blks2 := gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
          [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
          [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)
        (⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩ : StringEquationsSystem))
      encCliqueInstance encStringEquations := by
    have hps := computableInPolyTime_orderedPairs.comp hκ
    have hpLen := (ComputableInPolyTime.length_list _).comp hps
    have h2κ1 : ComputableInPolyTime (fun x ↦ 2 * cliqueCappedM x + 1)
        encCliqueInstance encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hκ))
        (ComputableInPolyTime.const 1)
    have hK : ComputableInPolyTime (fun x ↦ wallLen7 (cliqueCappedM x))
        encCliqueInstance encUnary := by
      unfold wallLen7
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.const 3).prod hκ)).prod hκ))
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 5).prod hκ)))
        (ComputableInPolyTime.const 7)
    have h2n := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hn)
    have h2n1 := ComputableInPolyTime.unary_add' h2n (ComputableInPolyTime.const 1)
    have h2nEs := ComputableInPolyTime.unary_add' h2n
      ((ComputableInPolyTime.length_list _).comp hes)
    have hz := ComputableInPolyTime.unary_add' h2nEs (ComputableInPolyTime.const 2)
    have hγ := ComputableInPolyTime.unary_add' h2nEs (ComputableInPolyTime.const 3)
    have hphiB := ComputableInPolyTime.unary_add' h2nEs (ComputableInPolyTime.const 4)
    have hzList := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hz)
      (ComputableInPolyTime.const [])
    have hγRep := ComputableInPolyTime.replicate h2κ1
      (ComputableInPolyTime.unary_to_binary.comp hγ)
    have hphiTgt1 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range (wallLen7 (cliqueCappedM x))).map fun t ↦
            (2 * x.graph.distinctVertices.length + (cliqueOrderedEdges x.graph).length + 4) + t)
        encCliqueInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (hphiB.comp (.fst encCliqueInstance encUnary))
            (.snd encCliqueInstance encUnary)))
    have hphiTgt2 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range (wallLen7 (cliqueCappedM x))).map fun t ↦
            (2 * x.graph.distinctVertices.length + (cliqueOrderedEdges x.graph).length + 4) +
              (wallLen7 (cliqueCappedM x) - 1 - t))
        encCliqueInstance (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (hphiB.comp (.fst encCliqueInstance encUnary))
            (ComputableInPolyTime.unary_sub'
              (ComputableInPolyTime.unary_sub' (hK.comp (.fst encCliqueInstance encUnary))
                (ComputableInPolyTime.const 1))
              (.snd encCliqueInstance encUnary))))
    have hvertSecG : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkVertSecGamma x.graph.distinctVertices.length (cliqueCappedM x - 1)
            (2 * x.graph.distinctVertices.length + (cliqueOrderedEdges x.graph).length + 3))
        encCliqueInstance (encList encNat) := by
      unfold mkVertSecGamma
      have h0 := ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hγ)
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp hn)
          (ComputableInPolyTime.const []))
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (List.range x.graph.distinctVertices.length).flatMap fun v ↦
              [2 * x.graph.distinctVertices.length + (cliqueOrderedEdges x.graph).length + 3] ++
                List.replicate (cliqueCappedM x - 1) v ++
                [2 * x.graph.distinctVertices.length + (cliqueOrderedEdges x.graph).length + 3,
                  x.graph.distinctVertices.length + v + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
        have hγI := ComputableInPolyTime.unary_to_binary.comp
          (hγ.comp (.fst encCliqueInstance encUnary))
        have hγL := ComputableInPolyTime.cons' hγI (ComputableInPolyTime.const [])
        have hrep := ComputableInPolyTime.replicate
          (ComputableInPolyTime.unary_sub' (hκ.comp (.fst encCliqueInstance encUnary))
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.unary_to_binary.comp (.snd encCliqueInstance encUnary))
        have hsep := ComputableInPolyTime.cons' hγI
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_add' (hn.comp (.fst encCliqueInstance encUnary))
                  (.snd encCliqueInstance encUnary))
                (ComputableInPolyTime.const 1)))
            (ComputableInPolyTime.const []))
        exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hγL hrep) hsep
      exact ComputableInPolyTime.listAppend' h0 hflat
    have hedgeSec : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          mkEdgeSec (2 * x.graph.distinctVertices.length + 1) (cliqueOrderedEdges x.graph))
        encCliqueInstance (encList encNat) := by
      simp only [mkEdgeSec_eq]
      have h0 :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp h2n1)
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (cliqueOrderedEdges x.graph).zipIdx.flatMap fun (e, idx) ↦
              [e.1, e.2, 2 * x.graph.distinctVertices.length + 1 + idx + 1])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hes) ?_
        let encZ := encPair (encPair encUnary encUnary) encUnary
        have he1 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance encZ)))
        have he2 := ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd encUnary encUnary).comp
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
              (.snd encCliqueInstance encZ)))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ)
        have hsep := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (h2n1.comp (.fst encCliqueInstance encZ)) hidx)
            (ComputableInPolyTime.const 1))
        exact ComputableInPolyTime.cons' he1
          (ComputableInPolyTime.cons' he2
            (ComputableInPolyTime.cons' hsep (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' h0 hflat
    have htail := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hzList hvertSecG) hzList) hedgeSec
    have htgt1 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hγRep hphiTgt1) htail
    have htgt2 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hγRep hphiTgt2) htail
    -- Polynomial-time block-list builders
    have hshG1 : ComputableInPolyTime (fun z : ℕ × ℕ ↦ z.1 + z.2 + 4)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.fst encUnary encUnary) (.snd encUnary encUnary))
        (ComputableInPolyTime.const 4)
    have hshG2 : ComputableInPolyTime (fun z : ℕ × ℕ ↦ 3 * z.1 + z.2 + 5)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 3).prod (.fst encUnary encUnary)))
          (.snd encUnary encUnary))
        (ComputableInPolyTime.const 5)
    have hshPhi : ComputableInPolyTime (fun z : ℕ × ℕ ↦ 5 * z.1 + z.2 + 6)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 5).prod (.fst encUnary encUnary)))
          (.snd encUnary encUnary))
        (ComputableInPolyTime.const 6)
    have hshK : ComputableInPolyTime (fun z : ℕ × ℕ ↦ 5 * z.1 + z.2 + 6 + wallLen7 z.1)
        (encPair encUnary encUnary) encUnary := by
      have hw : ComputableInPolyTime (fun z : ℕ × ℕ ↦ wallLen7 z.1)
          (encPair encUnary encUnary) encUnary := by
        unfold wallLen7
        have hf := ComputableInPolyTime.fst encUnary encUnary
        exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul.comp
              ((ComputableInPolyTime.unary_mul.comp
                ((ComputableInPolyTime.const 3).prod hf)).prod hf))
            (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 5).prod hf)))
          (ComputableInPolyTime.const 7)
      exact ComputableInPolyTime.unary_add' hshPhi hw
    have hshX2 : ComputableInPolyTime
        (fun z : ℕ × ℕ ↦ 5 * z.1 + z.2 + 6 + wallLen7 z.1 + z.1 * z.1)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_add' hshK
        (ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.fst encUnary encUnary).prod (.fst encUnary encUnary)))
    have hmkG : ∀ (shG : ℕ → ℕ → ℕ),
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shG z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime
          (fun x : CliqueInstance ↦
            gammaBlocks7 (fun s ↦ shG (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length + s)
              (cliqueCappedM x))
          encCliqueInstance (encList encNat) := by
      intro shG hsh
      unfold gammaBlocks7
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h2κ1) ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (hsh.comp ((hκ.comp (.fst encCliqueInstance encUnary)).prod
            (hpLen.comp (.fst encCliqueInstance encUnary))))
          (.snd encCliqueInstance encUnary))
    have hphiB1 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          phiBlocks7 (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length)
        encCliqueInstance (encList encNat) := by
      unfold phiBlocks7 idPhi7
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (hshPhi.comp ((hκ.comp (.fst encCliqueInstance encUnary)).prod
            (hpLen.comp (.fst encCliqueInstance encUnary))))
          (.snd encCliqueInstance encUnary))
    have hphiB2 : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          phiBlocks7Rev (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length)
        encCliqueInstance (encList encNat) := by
      unfold phiBlocks7Rev idPhi7
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (hshPhi.comp ((hκ.comp (.fst encCliqueInstance encUnary)).prod
            (hpLen.comp (.fst encCliqueInstance encUnary))))
          (ComputableInPolyTime.unary_sub'
            (ComputableInPolyTime.unary_sub' (hK.comp (.fst encCliqueInstance encUnary))
              (ComputableInPolyTime.const 1))
            (.snd encCliqueInstance encUnary)))
    have hmkVert : ∀ (shG shX : ℕ → ℕ → ℕ),
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shG z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shX z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime
          (fun x : CliqueInstance ↦
            vertBlocks7 (cliqueCappedM x)
              (fun s ↦ shG (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length + s)
              (fun i j ↦ shX (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                (i * cliqueCappedM x + j)))
          encCliqueInstance (encList encNat) := by
      intro shG shX hshG hshX
      unfold vertBlocks7
      have hG0 := ComputableInPolyTime.cons'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (hshG.comp (hκ.prod hpLen))
            (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const (encIn := encCliqueInstance)
          (encOut := encList encNat) [idA7 0])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (List.range (cliqueCappedM x)).flatMap fun i ↦
              [shG (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length + (2 * i + 1)] ++
                ((List.range (cliqueCappedM x)).filter fun j ↦ decide (j ≠ i)).map
                  (fun j ↦ shX (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                    (i * cliqueCappedM x + j)) ++
                [shG (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length + (2 * i + 2),
                  idA7 (i + 1)])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hκ) ?_
        let encCI := encPair encCliqueInstance encUnary
        have hκI := hκ.comp (.fst encCliqueInstance encUnary)
        have hpLenI := hpLen.comp (.fst encCliqueInstance encUnary)
        have hiI : ComputableInPolyTime (fun z : CliqueInstance × ℕ ↦ z.2) encCI encUnary :=
          .snd encCliqueInstance encUnary
        have h2i := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hiI)
        have hshGI := hshG.comp (hκI.prod hpLenI)
        have hG1 := ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' hshGI
              (ComputableInPolyTime.unary_add' h2i (ComputableInPolyTime.const 1))))
          (ComputableInPolyTime.const [])
        have hfilt : ComputableInPolyTime
            (fun z : CliqueInstance × ℕ ↦
              (List.range (cliqueCappedM z.1)).filter fun j ↦ decide (j ≠ z.2))
            encCI (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hκI) ?_
          exact (ComputableInPolyTime.bool_not.comp
            (ComputableInPolyTime.decide_eq' (.snd encCI encUnary)
              (hiI.comp (.fst encCI encUnary)))).of_enc_eq fun _ ↦ rfl
        have hmap : ComputableInPolyTime
            (fun z : CliqueInstance × ℕ ↦
              ((List.range (cliqueCappedM z.1)).filter fun j ↦ decide (j ≠ z.2)).map
                (fun j ↦ shX (cliqueCappedM z.1) (orderedPairs (cliqueCappedM z.1)).length +
                  (z.2 * cliqueCappedM z.1 + j)))
            encCI (encList encNat) := by
          refine ComputableInPolyTime.mapWithInput hfilt ?_
          let encCIJ := encPair encCI encUnary
          have hκJ := hκI.comp (.fst encCI encUnary)
          have hpLenJ := hpLenI.comp (.fst encCI encUnary)
          have hiJ := hiI.comp (.fst encCI encUnary)
          have hjJ : ComputableInPolyTime
              (fun w : (CliqueInstance × ℕ) × ℕ ↦ w.2) encCIJ encUnary :=
            .snd encCI encUnary
          exact ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (hshX.comp (hκJ.prod hpLenJ))
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul.comp (hiJ.prod hκJ)) hjJ))
        have hG2A := ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' hshGI
              (ComputableInPolyTime.unary_add' h2i (ComputableInPolyTime.const 2))))
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
                (ComputableInPolyTime.unary_add' hiI (ComputableInPolyTime.const 1))))
            (ComputableInPolyTime.const []))
        exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hG1 hmap) hG2A
      exact ComputableInPolyTime.listAppend' hG0 hflat
    have hmkEdge : ∀ (shX : ℕ → ℕ → ℕ),
        ComputableInPolyTime (fun z : ℕ × ℕ ↦ shX z.1 z.2)
          (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime
          (fun x : CliqueInstance ↦
            edgeBlocks7 (cliqueCappedM x) (orderedPairs (cliqueCappedM x))
              (fun i j ↦ shX (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                (i * cliqueCappedM x + j)))
          encCliqueInstance (encList encNat) := by
      intro shX hshX
      unfold edgeBlocks7
      have hB0 := ComputableInPolyTime.cons'
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hκ (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.const [])
      have hflat : ComputableInPolyTime
          (fun x : CliqueInstance ↦
            (orderedPairs (cliqueCappedM x)).zipIdx.flatMap fun (p, idx) ↦
              [shX (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                  (p.1 * cliqueCappedM x + p.2),
               shX (cliqueCappedM x) (orderedPairs (cliqueCappedM x)).length +
                  (p.2 * cliqueCappedM x + p.1),
               idB7 (cliqueCappedM x) (idx + 1)])
          encCliqueInstance (encList encNat) := by
        refine ComputableInPolyTime.flatMapWithInput
          ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hps) ?_
        let encZ := encPair (encPair encUnary encUnary) encUnary
        have hκZ := hκ.comp (.fst encCliqueInstance encZ)
        have hpLenZ := hpLen.comp (.fst encCliqueInstance encZ)
        have hshZ := hshX.comp (hκZ.prod hpLenZ)
        have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
            (.snd encCliqueInstance encZ))
        have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp
          ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp
            (.snd encCliqueInstance encZ))
        have hidx := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
          (.snd encCliqueInstance encZ)
        have hv1 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hshZ
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul.comp (hp1.prod hκZ)) hp2))
        have hv2 := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hshZ
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul.comp (hp2.prod hκZ)) hp1))
        have hbi := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' hκZ (ComputableInPolyTime.const 3))
            (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)))
        exact ComputableInPolyTime.cons' hv1
          (ComputableInPolyTime.cons' hv2
            (ComputableInPolyTime.cons' hbi (ComputableInPolyTime.const [])))
      exact ComputableInPolyTime.listAppend' hB0 hflat
    have hg1 := hmkG (fun κ pLen ↦ κ + pLen + 4) hshG1
    have hg2 := hmkG (fun κ pLen ↦ 3 * κ + pLen + 5) hshG2
    have hv1 := hmkVert (fun κ pLen ↦ 3 * κ + pLen + 5)
      (fun κ pLen ↦ 5 * κ + pLen + 6 + wallLen7 κ) hshG2 hshK
    have hv2 := hmkVert (fun κ pLen ↦ κ + pLen + 4)
      (fun κ pLen ↦ 5 * κ + pLen + 6 + wallLen7 κ + κ * κ) hshG1 hshX2
    have he1 := hmkEdge (fun κ pLen ↦ 5 * κ + pLen + 6 + wallLen7 κ + κ * κ) hshX2
    have he2 := hmkEdge (fun κ pLen ↦ 5 * κ + pLen + 6 + wallLen7 κ) hshK
    have hblks1 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hg1 hphiB1) (ComputableInPolyTime.const [idZ7]))
          hv1)
        (ComputableInPolyTime.const [idZ7'])) he1
    have hblks2 := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hg2 hphiB2) (ComputableInPolyTime.const [idZ7']))
          hv2)
        (ComputableInPolyTime.const [idZ7])) he2
    exact computableInPolyTime_sys_mk
      (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htgt1 hblks1)
        (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htgt2 hblks2)
          (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.ite' hsmall
    (ComputableInPolyTime.ite' computableInPolyTime_cliqueSmallDecide
      (ComputableInPolyTime.const yes2Empty) (ComputableInPolyTime.const no2Empty))
    (ComputableInPolyTime.ite' hbad (ComputableInPolyTime.const no2Empty) hmain)

end Papers.arxiv_2104_14171
