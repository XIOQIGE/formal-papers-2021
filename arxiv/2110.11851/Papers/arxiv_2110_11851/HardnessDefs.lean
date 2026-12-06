module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.Defs
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Encoded Decision Problems for Section 5 Hardness (`arXiv:2110.11851`)

Canonical polynomial-time-encoded decision problems decoding directly into `LinearEqInstance`
and `UniqueGamesInstance` from `Defs.lean`:
- `MinDisAgree2Instance`, `encMinDisAgree2`, `MinDisAgree2` (`\textsc{MinDisAgree}[2]`)
- `MinLinEqFullInstance`, `encMinLinEqFull`, `MinLinEqFull` (`\minLinEqQcomp`)
- `MinUniqueGamesFullInstance`, `encMinUniqueGamesFull`, `MinUniqueGamesFull` (`\UGC`)
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

section EncodedProblems

/-- An instance of `\textsc{MinDisAgree}[2]` (Giotis–Guruswami 2006) on the complete graph `K_n`:
pairs in `plusEdges` (in either order) are labeled `+`, all other edges are labeled `-`, and
`bound` is the target upper bound on the number of disagreements. -/
@[ext]
structure MinDisAgree2Instance where
  /-- Number of vertices `n` of the complete graph `K_n`. -/
  n : ℕ
  /-- List of unordered `+`-edge pairs; all other edges are `-`-edges. -/
  plusEdges : List (ℕ × ℕ)
  /-- Target upper bound on the number of disagreements. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Standard dense encoding of `MinDisAgree2Instance`: `n` and endpoint indices in unary (at most
the complete-graph size) and `bound` in binary. -/
enc_structure encMinDisAgree2 : MinDisAgree2Instance where
  n : encUnary,
  plusEdges : (encList (encPair encUnary encUnary)),
  bound : encNat

/-- Executable test for whether pair `(u, v)` is a `+`-edge of a `MinDisAgree2Instance`. -/
def MinDisAgree2Instance.isPlus (x : MinDisAgree2Instance) (u v : ℕ) : Bool :=
  x.plusEdges.any (fun e => decide (e = (u, v))) || x.plusEdges.any (fun e => decide (e = (v, u)))

theorem MinDisAgree2Instance.isPlus_symm (x : MinDisAgree2Instance) (u v : ℕ) :
    x.isPlus u v = x.isPlus v u := by
  simp [isPlus, Bool.or_comm]

/-- Canonical decoding of a `MinDisAgree2Instance` as a complete-graph `LinearEqInstance` mod `2`:
`+`-edges get `c = 0` (`x_u = x_v`) and `-`-edges get `c = 1` (`x_u ≠ x_v`), matching
`main.tex:1344–1347`. -/
def MinDisAgree2Instance.toLinearEq2 (x : MinDisAgree2Instance) :
    LinearEqInstance (Fin x.n) (⊤ : SimpleGraph (Fin x.n)) 2 where
  c u v := if u = v then 0 else if x.isPlus u.val v.val then 0 else 1
  c_skew u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte, x.isPlus_symm v.val u.val]
      split_ifs <;> decide
  c_diag u := by simp

/-- Number of disagreements of a 2-clustering `f : Fin x.n → Bool` on `x`: `+`-edges with
different endpoints plus `-`-edges with equal endpoints. -/
def MinDisAgree2Instance.disagree (x : MinDisAgree2Instance) (f : Fin x.n → Bool) : ℕ :=
  ((⊤ : SimpleGraph (Fin x.n)).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide ((x.isPlus u.val v.val ∧ f u ≠ f v) ∨
      (!x.isPlus u.val v.val ∧ f u = f v)),
      fun u v => by
        dsimp only
        rw [x.isPlus_symm u.val v.val]
        simp only [decide_eq_decide]
        tauto⟩ e = true).card

/-- Exact equivalence between `MinDisAgree2` disagreements and `LinearEqInstance` unsatisfied
constraints mod `2` (`main.tex:1344–1348`). -/
theorem MinDisAgree2Instance.disagree_eq_unsatCount (x : MinDisAgree2Instance)
    (f : Fin x.n → Bool) :
    x.disagree f = x.toLinearEq2.toUG.unsatCount (fun u => if f u then (1 : ZMod 2) else 0) := by
  unfold disagree
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  congr 1; ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
      UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply, toLinearEq2,
      Sym2.lift_mk, decide_eq_true_eq]
    refine and_congr_right fun hmem => ?_
    have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp hmem)
    simp only [huv, ↓reduceIte]
    cases hp : x.isPlus u.val v.val <;> cases hfu : f u <;> cases hfv : f v <;> simp

/-- Decision set for `\textsc{MinDisAgree}[2]`: some 2-clustering has at most `x.bound`
disagreements. -/
def MinDisAgree2 : Set MinDisAgree2Instance :=
  { x | ∃ f : Fin x.n → Bool, x.disagree f ≤ x.bound }

theorem mem_MinDisAgree2_iff_optVal {x : MinDisAgree2Instance} :
    x ∈ MinDisAgree2 ↔ x.toLinearEq2.toUG.optVal ≤ x.bound := by
  constructor
  · rintro ⟨f, hf⟩
    rw [x.disagree_eq_unsatCount f] at hf
    exact (x.toLinearEq2.toUG.optVal_le _).trans hf
  · intro hopt
    obtain ⟨g, hg⟩ := x.toLinearEq2.toUG.exists_optimal
    refine ⟨fun u => decide (g u = 1), ?_⟩
    rw [x.disagree_eq_unsatCount]
    have hfun : (fun u => if decide (g u = 1) then (1 : ZMod 2) else 0) = g := by
      ext u
      have hz : g u = 0 ∨ g u = 1 := by
        generalize g u = z; fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hz with h | h <;> simp [h]
    rw [hfun, hg]
    exact hopt

/-- An instance of complete-graph `\minLinEqQcomp`: `n` vertices, an `n × n` constraint matrix
`cTable` (upper triangle `u < v` determines `c u v mod q`, lower triangle skew-symmetrized), and
a target upper bound `bound` on unsatisfied constraints. -/
@[ext]
structure MinLinEqFullInstance where
  /-- Number of vertices `n` of the complete graph `K_n`. -/
  n : ℕ
  /-- Constraint offset matrix `cTable`; upper triangle `u < v` defines `c u v mod q`. -/
  cTable : List (List ℕ)
  /-- Target upper bound on the number of unsatisfied linear equations. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Standard dense encoding of `MinLinEqFullInstance`. -/
enc_structure encMinLinEqFull : MinLinEqFullInstance where
  n : encUnary,
  cTable : (encList (encList encNat)),
  bound : encNat

/-- Canonical decoding of `MinLinEqFullInstance` into `LinearEqInstance (Fin x.n) ⊤ q`,
automatically skew-symmetric with zero diagonal. -/
def MinLinEqFullInstance.toLinearEq (q : ℕ) (x : MinLinEqFullInstance) :
    LinearEqInstance (Fin x.n) (⊤ : SimpleGraph (Fin x.n)) q where
  c u v :=
    if u = v then 0
    else if u.val < v.val then ((x.cTable.getD u.val []).getD v.val 0 : ZMod q)
    else -((x.cTable.getD v.val []).getD u.val 0 : ZMod q)
  c_skew u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      by_cases hlt : u.val < v.val
      · have hngt : ¬ v.val < u.val := by omega
        simp [huv, hvu, hlt, hngt]
      · have hgt : v.val < u.val := by
          have : u.val ≠ v.val := fun h => huv (Fin.ext h)
          omega
        simp [huv, hvu, hlt, hgt]
  c_diag u := by simp

/-- Decision set for complete-graph `\minLinEqQcomp`: optimal unsatisfied count `≤ x.bound`. -/
def MinLinEqFull (q : ℕ) : Set MinLinEqFullInstance :=
  { x | (x.toLinearEq q).toUG.optVal ≤ x.bound }

/-- An instance of complete-graph `\UGC`: `n` vertices, an `n × n` table `permTable` of
permutation lists on `Fin q` (upper triangle `u < v` defines `π u v`, lower triangle uses
`π.symm`), and a target upper bound `bound`. -/
@[ext]
structure MinUniqueGamesFullInstance where
  /-- Number of vertices `n` of the complete graph `K_n`. -/
  n : ℕ
  /-- Table of permutation lists; upper triangle `u < v` defines `π u v`. -/
  permTable : List (List (List ℕ))
  /-- Target upper bound on the number of unsatisfied edge constraints. -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Standard dense encoding of `MinUniqueGamesFullInstance`. -/
enc_structure encMinUniqueGamesFull : MinUniqueGamesFullInstance where
  n : encUnary,
  permTable : (encList (encList (encList encNat))),
  bound : encNat

/-- Decode a list of natural numbers into a permutation of `Fin q` (falling back to `Equiv.refl`
if the map `a ↦ L.getD a 0 % q` is not bijective). -/
noncomputable def decodePerm {q : ℕ} (hq : 0 < q) (L : List ℕ) : Equiv.Perm (Fin q) := by
  classical
  let f : Fin q → Fin q := fun a => ⟨L.getD a.val 0 % q, Nat.mod_lt _ hq⟩
  exact if hf : Function.Bijective f then Equiv.ofBijective f hf else Equiv.refl (Fin q)

theorem decodePerm_of_bijective {q : ℕ} (hq : 0 < q) (L : List ℕ) (p : Equiv.Perm (Fin q))
    (hp : ∀ a : Fin q, L.getD a.val 0 % q = (p a).val) :
    decodePerm hq L = p := by
  classical
  unfold decodePerm
  let f : Fin q → Fin q := fun a => ⟨L.getD a.val 0 % q, Nat.mod_lt _ hq⟩
  have hfp : f = p := by
    ext a; exact hp a
  have hf : Function.Bijective f := hfp ▸ p.bijective
  simp only [f, hf, ↓reduceDIte]
  ext a
  exact hp a

/-- Canonical decoding of `MinUniqueGamesFullInstance` into
`UniqueGamesInstance (Fin x.n) ⊤ (Fin q)`. -/
noncomputable def MinUniqueGamesFullInstance.toUniqueGames {q : ℕ} (hq : 0 < q)
    (x : MinUniqueGamesFullInstance) :
    UniqueGamesInstance (Fin x.n) (⊤ : SimpleGraph (Fin x.n)) (Fin q) where
  π u v :=
    if u.val < v.val then decodePerm hq ((x.permTable.getD u.val []).getD v.val [])
    else if v.val < u.val then (decodePerm hq ((x.permTable.getD v.val []).getD u.val [])).symm
    else Equiv.refl (Fin q)
  π_symm u v := by
    by_cases hlt : u.val < v.val
    · have hngt : ¬ v.val < u.val := by omega
      simp [hlt, hngt]
    · by_cases hgt : v.val < u.val
      · simp [hlt, hgt]
      · simp [hlt, hgt]
  π_diag u := by simp

/-- Decision set for complete-graph `\UGC`: optimal unsatisfied count `≤ x.bound`. -/
def MinUniqueGamesFull {q : ℕ} (hq : 0 < q) : Set MinUniqueGamesFullInstance :=
  { x | (x.toUniqueGames hq).optVal ≤ x.bound }

end EncodedProblems

section EncodedProblemsAPI

theorem MinDisAgree2Instance.isPlus_iff (x : MinDisAgree2Instance) (u v : ℕ) :
    x.isPlus u v = true ↔ (u, v) ∈ x.plusEdges ∨ (v, u) ∈ x.plusEdges := by
  unfold isPlus
  simp

theorem MinDisAgree2Instance.isPlus_eq_any (x : MinDisAgree2Instance) (u v : ℕ) :
    x.isPlus u v =
      (x.plusEdges.any (fun e => decide (e = (u, v))) ||
        x.plusEdges.any (fun e => decide (e = (v, u)))) := by
  unfold isPlus; rfl

theorem MinDisAgree2Instance.disagree_eq_card (x : MinDisAgree2Instance) (f : Fin x.n → Bool) :
    x.disagree f =
      ((⊤ : SimpleGraph (Fin x.n)).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((x.isPlus u.val v.val ∧ f u ≠ f v) ∨
          (!x.isPlus u.val v.val ∧ f u = f v)),
          fun u v => by
            dsimp only
            rw [x.isPlus_symm u.val v.val]
            simp only [decide_eq_decide]
            tauto⟩ e = true).card := by
  unfold disagree; rfl

theorem MinDisAgree2Instance.toLinearEq2_c (x : MinDisAgree2Instance) (u v : Fin x.n) :
    x.toLinearEq2.c u v = if u = v then 0 else if x.isPlus u.val v.val then 0 else 1 := by
  unfold toLinearEq2; rfl

theorem mem_MinDisAgree2_iff {x : MinDisAgree2Instance} :
    x ∈ MinDisAgree2 ↔ ∃ f : Fin x.n → Bool, x.disagree f ≤ x.bound := by
  unfold MinDisAgree2; rfl

theorem MinLinEqFullInstance.toLinearEq_c (q : ℕ) (x : MinLinEqFullInstance) (u v : Fin x.n) :
    (x.toLinearEq q).c u v =
      if u = v then 0
      else if u.val < v.val then ((x.cTable.getD u.val []).getD v.val 0 : ZMod q)
      else -((x.cTable.getD v.val []).getD u.val 0 : ZMod q) := by
  unfold toLinearEq; rfl

theorem mem_MinLinEqFull_iff {q : ℕ} {x : MinLinEqFullInstance} :
    x ∈ MinLinEqFull q ↔ (x.toLinearEq q).toUG.optVal ≤ x.bound := by
  unfold MinLinEqFull; rfl

theorem MinUniqueGamesFullInstance.toUniqueGames_π {q : ℕ} (hq : 0 < q)
    (x : MinUniqueGamesFullInstance) (u v : Fin x.n) :
    (x.toUniqueGames hq).π u v =
      if u.val < v.val then decodePerm hq ((x.permTable.getD u.val []).getD v.val [])
      else if v.val < u.val then (decodePerm hq ((x.permTable.getD v.val []).getD u.val [])).symm
      else Equiv.refl (Fin q) := by
  unfold toUniqueGames; rfl

theorem mem_MinUniqueGamesFull_iff {q : ℕ} (hq : 0 < q) {x : MinUniqueGamesFullInstance} :
    x ∈ MinUniqueGamesFull hq ↔ (x.toUniqueGames hq).optVal ≤ x.bound := by
  unfold MinUniqueGamesFull; rfl

/-- The `Fin G.distinctVertices.length`-indexed `SimpleGraph` induced by a `Graph`. -/
def simpleMaxCutFinGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin G.distinctVertices.length) where
  Adj u v := G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD v.val 0) = true
  symm := ⟨fun u v h => by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h => by
    rw [Cslib.Complexity.Graph.adjBool_eq_true_iff] at h
    exact G.toSimpleGraph.loopless.irrefl _ h⟩

theorem simpleMaxCutFinGraph_adj (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) :
    (simpleMaxCutFinGraph G).Adj u v ↔
      G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD v.val 0) = true :=
  Iff.rfl

instance instDecidableRelSimpleMaxCutFinGraph (G : Cslib.Complexity.Graph) :
    DecidableRel (simpleMaxCutFinGraph G).Adj := fun u v =>
  decidable_of_iff _ (simpleMaxCutFinGraph_adj G u v).symm

/-- Characterization of `SimpleMaxCut` membership via cuts of `simpleMaxCutFinGraph x.graph`. -/
theorem simpleMaxCut_mem_iff_fin (x : Cslib.Complexity.SimpleMaxCutInstance) :
    x ∈ Cslib.Complexity.SimpleMaxCut ↔
      ∃ T : Finset (Fin x.graph.distinctVertices.length),
        x.bound ≤ ((simpleMaxCutFinGraph x.graph).edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
            fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
  classical
  open Cslib.Complexity in
  let G := x.graph
  let n := G.distinctVertices.length
  let Gfin := simpleMaxCutFinGraph G
  simp only [Cslib.Complexity.SimpleMaxCut, Set.mem_ofPred_eq]
  have hcard_eq : ∀ T : Finset (Fin n),
      (G.induced.interedges (T.map G.vertexEquiv.toEmbedding)
        (T.map G.vertexEquiv.toEmbedding)ᶜ).card =
      (Gfin.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide ((u ∈ T) ≠ (v ∈ T)),
          fun u v => by dsimp only; simp only [ne_comm]⟩ e = true).card := by
    intro T
    refine Finset.card_bij
      (fun p _ => s(G.vertexEquiv.symm p.1, G.vertexEquiv.symm p.2)) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
        Equiv.coe_toEmbedding, Cslib.Complexity.Graph.induced_adj] at hab
      rcases hab with ⟨⟨u, hu, rfl⟩, hb, hadj⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Sym2.lift_mk, decide_eq_true_eq, Gfin, simpleMaxCutFinGraph_adj,
        Equiv.symm_apply_apply, Cslib.Complexity.Graph.adjBool_eq_true_iff]
      have hvb : G.vertexEquiv.symm b ∉ T := fun h =>
        hb ⟨G.vertexEquiv.symm b, h, G.vertexEquiv.apply_symm_apply b⟩
      rw [← Cslib.Complexity.Graph.vertexEquiv_apply, ← Cslib.Complexity.Graph.vertexEquiv_apply,
        G.vertexEquiv.apply_symm_apply]
      exact ⟨hadj, by simp [hu, hvb]⟩
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
        Equiv.coe_toEmbedding] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨e1, e2⟩ | ⟨e1, _⟩
      · exact Prod.ext (G.vertexEquiv.symm.injective e1) (G.vertexEquiv.symm.injective e2)
      · exfalso
        have ha1 : G.vertexEquiv.symm a₁ ∈ T := by obtain ⟨u, hu, rfl⟩ := h1.1; simpa using hu
        have hb2 : G.vertexEquiv.symm b₂ ∉ T := fun h =>
          h2.2.1 ⟨G.vertexEquiv.symm b₂, h, G.vertexEquiv.apply_symm_apply b₂⟩
        exact hb2 (e1 ▸ ha1)
    · intro s hs
      induction s using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hs
        simp only [Sym2.lift_mk, decide_eq_true_eq, Gfin, simpleMaxCutFinGraph_adj,
          Cslib.Complexity.Graph.adjBool_eq_true_iff] at hs
        rcases hs with ⟨hadj, hne⟩
        rw [← Cslib.Complexity.Graph.vertexEquiv_apply,
          ← Cslib.Complexity.Graph.vertexEquiv_apply] at hadj
        by_cases hu : u ∈ T
        · have hv : v ∉ T := by simpa [hu] using hne
          refine ⟨(G.vertexEquiv u, G.vertexEquiv v), ?_, by simp⟩
          simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
            Equiv.coe_toEmbedding, Cslib.Complexity.Graph.induced_adj]
          refine ⟨⟨u, hu, rfl⟩, fun ⟨w, hw, hwe⟩ => hv (G.vertexEquiv.injective hwe ▸ hw), hadj⟩
        · have hv : v ∈ T := by simpa [hu] using hne
          refine ⟨(G.vertexEquiv v, G.vertexEquiv u), ?_, by simp [Sym2.eq_swap]⟩
          simp only [SimpleGraph.mem_interedges_iff, Finset.mem_compl, Finset.mem_map,
            Equiv.coe_toEmbedding, Cslib.Complexity.Graph.induced_adj]
          refine ⟨⟨v, hv, rfl⟩,
            fun ⟨w, hw, hwe⟩ => hu (G.vertexEquiv.injective hwe ▸ hw), hadj.symm⟩
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.map G.vertexEquiv.symm.toEmbedding, ?_⟩
    rw [← hcard_eq]; simpa [Finset.map_map] using hS
  · rintro ⟨T, hT⟩
    exact ⟨T.map G.vertexEquiv.toEmbedding, by rw [hcard_eq T]; exact hT⟩

end EncodedProblemsAPI

end Papers.arxiv_2110_11851
