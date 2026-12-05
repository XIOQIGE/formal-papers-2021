module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2111_03933.StrongPackingCore

/-!
# Counterexample to Unguarded Reflection Along an Edge (`lem:reflection`)

Formalizes the counterexample showing that Lemma 9 (`lem:reflection`) in Section 4.1 of Cranston,
Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`)
requires the reflection chord `{v_0, v_t}` not to be crossed by any edge of the convex geometric
graph (proved in `StrongPackingCore.lean` as `IsStronglyPackable.reflectAlongEdge`), under standard
Lean axioms:

- `unguardedReflectionCounterexample`: the 6-vertex, 8-edge CGG on `Fin 6` with extremal edges
  `{0,1}, {1,2}, {2,3}, {3,4}, {4,5}`, reflection edge `{0,2}`, and crossing chords `{1,3}, {1,4}`.
- `isStronglyPackable_unguardedReflectionCounterexample`: explicit packable length-set family
  showing that `unguardedReflectionCounterexample` is strongly packable.
- `not_isStronglyPackable_reflectAlongEdge_counterexample`: reflecting along `{0,2}` drops the two
  crossing chords, leaving 6 edges of which 5 are extremal (`5^2 = 25 > 24 = 4 * 6`), so the
  reflected CGG is neither convex-packable nor strongly packable by Proposition 6.
-/

public section

namespace Papers.arxiv_2111_03933

/-! ### Counterexample to Unguarded Reflection (Source Erratum) -/

section ReflectionCounterexample

private def ugcEdges : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 2), (1, 3), (1, 4)]

/-- The 6-vertex, 8-edge CGG on `Fin 6` with edges `{0,1}, {1,2}, {2,3}, {3,4}, {4,5}, {0,2}` and
crossing chords `{1,3}, {1,4}`. Edges `{1,3}` and `{1,4}` cross `{0,2}`, violating the
non-crossing hypothesis of repaired Lemma 9 (`IsStronglyPackable.reflectAlongEdge`). -/
def unguardedReflectionCounterexample : SimpleGraph (Fin 6) where
  Adj u v := AdjOfList ugcEdges u v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [adjOfList_iff, ugcEdges] at h⟩

private lemma adj_ugc_iff (u v : Fin 6) :
    unguardedReflectionCounterexample.Adj u v ↔
      (u, v) ∈ ugcEdges ∨ (v, u) ∈ ugcEdges :=
  Iff.rfl

private lemma cggEdgeCount_unguardedReflectionCounterexample :
    cggEdgeCount unguardedReflectionCounterexample = 8 := by
  classical
  have hedge : unguardedReflectionCounterexample.edgeFinset =
      {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(0, 2), s(1, 3), s(1, 4)} := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      fin_cases u <;> fin_cases v <;>
        simp [adj_ugc_iff, ugcEdges]
  change unguardedReflectionCounterexample.edgeFinset.card = 8
  rw [hedge]; decide

private def ugcSet (n i : ℕ) : Finset ℕ :=
  let M : ℕ := n / 16
  {2 * M + 2 * i - 1, 5 * M - i, 2 * i - 1, 2 * M - 2 * i, 2 * M + 2 * i,
   7 * M + i - 1, 5 * M + i - 1, 7 * M - i - 1}

private lemma nodup_eight {a b c d e f g h : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hag : a ≠ g) (hah : a ≠ h)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (hef : e ≠ f) (heg : e ≠ g) (heh : e ≠ h)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ([a, b, c, d, e, f, g, h] : List ℕ).Nodup := by
  simp [hab, hac, had, hae, haf, hag, hah, hbc, hbd, hbe, hbf, hbg, hbh,
    hcd, hce, hcf, hcg, hch, hde, hdf, hdg, hdh, hef, heg, heh, hfg, hfh, hgh]

private lemma exists_ugc_copy {n i : ℕ} (hn : 16 * (1 + 1) ≤ n)
    (hi : i ∈ Finset.Icc 1 (n / 16 - 1)) :
    (∃ c : CGGCopy unguardedReflectionCounterexample n, c.lengthSet = ugcSet n i) ∧
      (ugcSet n i).card = 8 := by
  rw [Finset.mem_Icc] at hi
  dsimp only [ugcSet]
  have hdiv : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
  generalize n / 16 = M at hi hdiv ⊢
  have hM2 : 2 ≤ M := by omega
  let v : Fin 6 → ℕ
    | 0 => 0
    | 1 => 2 * M + 2 * i - 1
    | 2 => 7 * M + i - 1
    | 3 => 7 * M + 3 * i - 2
    | 4 => 9 * M + i - 2
    | 5 => 11 * M + 3 * i - 2
  have hv_mono : StrictMono v := strictMono_fin (fun k hk ↦ by
    rcases k with _ | _ | _ | _ | _ | _ <;> first | omega | (dsimp only [v]; omega))
  have hv_lt : ∀ k, v k < n := fun k ↦ by fin_cases k <;> dsimp only [v] <;> omega
  let L : List ℕ :=
    [2 * M + 2 * i - 1, 5 * M - i, 2 * i - 1, 2 * M - 2 * i, 2 * M + 2 * i,
     7 * M + i - 1, 5 * M + i - 1, 7 * M - i - 1]
  refine exists_cggCopy_of_list _ adj_ugc_iff v hv_lt (isCyclicCw_of_strictMono hv_mono hv_lt)
    L _ (by dsimp only [L]; ext u; simp)
    (nodup_eight (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))))
  all_goals dsimp only [v]; rw [cyclicLen_of_sub_le_half _ _ ⟨by omega, by omega⟩]; omega

/-- `unguardedReflectionCounterexample` is strongly packable (via `n / 16 - 1` copies per `n`,
partitioning `{1, ..., 8(n/16) - 2}` into disjoint parity/interval blocks with `0` gaps below
`2(n/16) - 2`). -/
theorem isStronglyPackable_unguardedReflectionCounterexample :
    IsStronglyPackable unguardedReflectionCounterexample := by
  refine isStronglyPackable_of_two_families 8 16 1 1
    cggEdgeCount_unguardedReflectionCounterexample (by omega) (by decide) (by decide)
    (fun n ↦ Finset.Icc 1 (n / 16 - 1)) ugcSet
    (fun _ ↦ (∅ : Finset Unit)) (fun _ _ ↦ ∅)
    (fun _ hn i hi ↦ exists_ugc_copy hn hi)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n _ i₁ hi₁ i₂ hi₂ hne ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      rw [Function.onFun, Finset.disjoint_left]; dsimp only [ugcSet]
      generalize n / 16 = M at hi₁ hi₂ ⊢
      intro u hu₁ hu₂; simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂; omega)
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun _ _ _ _ _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun n hn ↦ by simp [Nat.card_Icc])

private lemma reflect_ugc_adj_iff (u v : Fin 6) :
    (reflectAlongEdge unguardedReflectionCounterexample 2).Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(0, 2)} :
        Finset (Sym2 (Fin 6))) := by
  fin_cases u <;> fin_cases v <;>
    simp [reflectAlongEdge_adj_iff, adj_ugc_iff, ugcEdges]

/-- Reflecting `unguardedReflectionCounterexample` along `{0, 2}` yields a 6-vertex, 6-edge CGG
whose 5 extremal edges `{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}` form a convex edge set with
`5^2 = 25 > 24 = 4 * 6`, so it is neither convex-packable nor strongly packable. -/
theorem not_isStronglyPackable_reflectAlongEdge_counterexample :
    ¬ IsStronglyPackable (reflectAlongEdge unguardedReflectionCounterexample 2) := by
  classical
  let R := reflectAlongEdge unguardedReflectionCounterexample 2
  have hedge_set :
      R.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(0, 2)} := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact reflect_ugc_adj_iff u v
  let A : Finset (Sym2 (Fin 6)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)}
  have hA_sub : ∀ e ∈ A, e ∈ R.edgeSet := fun e he ↦ by
    rw [← SimpleGraph.mem_edgeFinset, hedge_set]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
  have hA_ext : ∀ e ∈ A, edgeCyclicLen e = 1 := fun e he ↦ by
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  have hconv : IsConvexEdgeSet R A := isConvexEdgeSet_of_isExtremalPair hA_sub hA_ext
  have hlt : 4 * cggEdgeCount R < A.card ^ 2 := by
    have hcard_R : cggEdgeCount R = 6 := by
      change R.edgeFinset.card = 6; rw [hedge_set]; decide
    have hcard_A : A.card = 5 := by decide
    rw [hcard_R, hcard_A]; omega
  intro hstrong
  exact not_isConvexPackable_of_card_sq_gt hconv hlt hstrong.isConvexPackable

end ReflectionCounterexample

end Papers.arxiv_2111_03933
