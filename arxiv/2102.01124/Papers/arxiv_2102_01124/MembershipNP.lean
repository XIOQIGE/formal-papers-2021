module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Pandey, Vibha Sahlot, "Role
   Coloring Bipartite Graphs", arXiv:2102.01124, https://arxiv.org/abs/2102.01124. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2102_01124.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# NP Membership of Role Coloring and Graph Class Languages

Polynomial-time verifiers proving membership in `Cslib.Complexity.NP encGraph` for $k$-role
coloring, $R$-role coloring, bipartite graphs, connected graphs, almost bipartite graphs, and
their intersections (`main.tex:267, 375, 635`).

## Main results

* `Papers.arxiv_2102_01124.KRoleColoring.mem_NP`: `KRoleColoring k ∈ NP encGraph`
  (`main.tex:375`).
* `Papers.arxiv_2102_01124.RRoleColoring.mem_NP`: `RRoleColoring R ∈ NP encGraph`
  (`main.tex:267`).
* `Papers.arxiv_2102_01124.BipartiteGraph.mem_NP`, `ConnectedGraph.mem_NP`.
* `Papers.arxiv_2102_01124.BipartiteKRoleColoring.mem_NP`,
  `ConnectedBipartiteKRoleColoring.mem_NP`, `ConnectedBipartiteRRoleColoring.mem_NP`.
* `Papers.arxiv_2102_01124.AlmostBipartiteVertex.mem_NP`,
  `AlmostBipartiteEdge.mem_NP`, `AlmostBipartite.mem_NP`,
  `AlmostBipartiteVertexKRoleColoring.mem_NP`, `AlmostBipartiteEdgeKRoleColoring.mem_NP`,
  `AlmostBipartiteKRoleColoring.mem_NP`, `ConnectedAlmostBipartiteKRoleColoring.mem_NP`.
-/

public section

namespace Papers.arxiv_2102_01124

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared helpers for unary-block vertex colorings -/

private theorem colorOf_unaryBlocks {k : ℕ} {G : Graph} {c : ℕ → ℕ}
    (hc : ∀ v ∈ G.vertices, c v < k) {v : ℕ} (hv : v ∈ G.vertices) :
    KColoring.colorOf k G.vertices
      (unaryBlocks k (k * (encGraph G).length) fun i ↦ c (G.vertices.getD i 0)) v = c v := by
  have hlt : G.vertices.idxOf v < G.vertices.length := List.idxOf_lt_length_iff.2 hv
  have hget : G.vertices.getD (G.vertices.idxOf v) 0 = v := by
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
  have hlen := G.length_vertices_le_encGraph
  rw [KColoring.colorOf, countP_unaryBlocks (by rw [hget]; exact (hc v hv).le)
    (Nat.mul_le_mul_left k (by omega)), hget]

private theorem computableInPolyTime_colorOf_graph (k : ℕ) :
    ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ KColoring.colorOf k p.1.1.vertices p.1.2 p.2)
      (encPair (encPair encGraph encBits) encNat) encUnary :=
  (KColoring.computableInPolyTime_colorOf k).comp
    (g := fun p : (Graph × List Bool) × ℕ ↦ ((p.1.1.vertices, p.1.2), p.2)) (by fun_prop)

private theorem computableInPolyTime_hasNbrColor (k : ℕ) :
    ComputableInPolyTime
      (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦
        p.1.1.1.vertices.any fun z ↦
          p.1.1.1.adjBool p.1.2 z &&
            decide (KColoring.colorOf k p.1.1.1.vertices p.1.1.2 z = p.2))
      (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encBool := by
  have hcol := computableInPolyTime_colorOf_graph k
  have hV : ComputableInPolyTime (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦ p.1.1.1.vertices)
      (encPair (encPair (encPair encGraph encBits) encNat) encUnary) (encList encNat) := by
    fun_prop
  have hcolz : ComputableInPolyTime
      (fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦
        KColoring.colorOf k q.1.1.1.1.vertices q.1.1.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encNat) encUnary :=
    hcol.comp
      (g := fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦ (q.1.1.1, q.2)) (by fun_prop)
  have hadj : ComputableInPolyTime
      (fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1.adjBool q.1.1.2 q.2)
      (encPair (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encNat) encBool :=
    Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
  exact anyWithInput hV (bool_and' hadj (hcolz.decide_eq' (by fun_prop)))

/-! ### `KRoleColoring k ∈ NP` -/

namespace KRoleColoring

private def verifier (k : ℕ) (x : Graph × List Bool) : Bool :=
  let G := x.1
  let w := x.2
  let col := KColoring.colorOf k G.vertices w
  (G.vertices.all fun v ↦ decide (col v < k)) &&
    ((List.range k).all fun c ↦ G.vertices.any fun v ↦ decide (col v = c)) &&
    (G.vertices.all fun u ↦ G.vertices.all fun v ↦
      !decide (col u = col v) ||
        (List.range k).all fun c ↦
          decide ((G.vertices.any fun z ↦ G.adjBool u z && decide (col z = c)) =
            (G.vertices.any fun z ↦ G.adjBool v z && decide (col z = c))))

private theorem mem_KRoleColoring_iff {k : ℕ} {G : Graph} :
    G ∈ KRoleColoring k ↔
      ∃ c : ℕ → ℕ, (∀ v ∈ G.vertices, c v < k) ∧
        (∀ r < k, ∃ v ∈ G.vertices, c v = r) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, c u = c v →
          ∀ r < k, (∃ z ∈ G.vertices, G.toSimpleGraph.Adj u z ∧ c z = r) ↔
            (∃ z ∈ G.vertices, G.toSimpleGraph.Adj v z ∧ c z = r)) := by
  classical
  constructor
  · rintro ⟨α, hsurj, hrole⟩
    refine ⟨fun v ↦ if hv : v ∈ G.vertices then (α ⟨v, hv⟩).val else 0, fun v hv ↦ ?_,
      fun r hr ↦ ?_, fun u hu v hv huv r hr ↦ ?_⟩
    · simp [hv, (α ⟨v, hv⟩).isLt]
    · obtain ⟨⟨v, hv⟩, hαv⟩ := hsurj ⟨r, hr⟩
      exact ⟨v, hv, by simp [hv, hαv]⟩
    · have huv' : α ⟨u, hu⟩ = α ⟨v, hv⟩ := Fin.ext (by simpa [hu, hv] using huv)
      have hEq := hrole ⟨u, hu⟩ ⟨v, hv⟩ huv'
      have hmem : (⟨r, hr⟩ : Fin k) ∈ α '' G.induced.neighborSet ⟨u, hu⟩ ↔
          (⟨r, hr⟩ : Fin k) ∈ α '' G.induced.neighborSet ⟨v, hv⟩ := by rw [hEq]
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
        Subtype.exists] at hmem
      constructor
      · rintro ⟨z, hz, huz, hcz⟩
        have h1 : ∃ a, ∃ ha : a ∈ G.vertices, G.toSimpleGraph.Adj u a ∧ α ⟨a, ha⟩ = ⟨r, hr⟩ :=
          ⟨z, hz, huz, Fin.ext (by simpa [hz] using hcz)⟩
        obtain ⟨z', hz', hvz', hαz'⟩ := hmem.mp h1
        exact ⟨z', hz', hvz', by simp [hz', hαz']⟩
      · rintro ⟨z, hz, hvz, hcz⟩
        have h1 : ∃ a, ∃ ha : a ∈ G.vertices, G.toSimpleGraph.Adj v a ∧ α ⟨a, ha⟩ = ⟨r, hr⟩ :=
          ⟨z, hz, hvz, Fin.ext (by simpa [hz] using hcz)⟩
        obtain ⟨z', hz', huz', hαz'⟩ := hmem.mpr h1
        exact ⟨z', hz', huz', by simp [hz', hαz']⟩
  · rintro ⟨c, hlt, hsurj, hrole⟩
    refine ⟨fun v ↦ ⟨c v.1, hlt v.1 v.2⟩, fun r ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨v, hv, hcv⟩ := hsurj r.1 r.2
      exact ⟨⟨v, hv⟩, Fin.ext hcv⟩
    · have huv' : c u.1 = c v.1 := congrArg Fin.val huv
      ext r
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj, Subtype.exists,
        Fin.ext_iff, exists_prop]
      exact hrole u.1 u.2 v.1 v.2 huv' r.1 r.2

private theorem isVerifier (k : ℕ) :
    IsVerifier encGraph (Polynomial.C k * Polynomial.X) (verifier k) (KRoleColoring k) := by
  intro G
  rw [mem_KRoleColoring_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, verifier,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨c, hlt, hsurj, hrole⟩
    let w := unaryBlocks k (k * (encGraph G).length) fun i ↦ c (G.vertices.getD i 0)
    have hcol : ∀ v ∈ G.vertices, KColoring.colorOf k G.vertices w v = c v := fun v hv ↦
      colorOf_unaryBlocks hlt hv
    refine ⟨w, length_unaryBlocks .., ⟨fun v hv ↦ by rw [hcol v hv]; exact hlt v hv,
      fun r hr ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
    · obtain ⟨v, hv, hcv⟩ := hsurj r hr
      exact ⟨v, hv, by rw [hcol v hv, hcv]⟩
    · by_cases huv : KColoring.colorOf k G.vertices w u = KColoring.colorOf k G.vertices w v
      · refine Or.inr fun r hr ↦ ?_
        rw [hcol u hu, hcol v hv] at huv
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨z, hz, huz, hcz⟩
          rw [hcol z hz] at hcz
          obtain ⟨z', hz', hvz', hcz'⟩ := (hrole u hu v hv huv r hr).mp ⟨z, hz, huz, hcz⟩
          exact ⟨z', hz', hvz', by rw [hcol z' hz', hcz']⟩
        · rintro ⟨z, hz, hvz, hcz⟩
          rw [hcol z hz] at hcz
          obtain ⟨z', hz', huz', hcz'⟩ := (hrole u hu v hv huv r hr).mpr ⟨z, hz, hvz, hcz⟩
          exact ⟨z', hz', huz', by rw [hcol z' hz', hcz']⟩
      · exact Or.inl huv
  · rintro ⟨w, -, ⟨hlt, hsurj⟩, hrole⟩
    refine ⟨KColoring.colorOf k G.vertices w, hlt, hsurj, fun u hu v hv huv r hr ↦ ?_⟩
    have hEq := (hrole u hu v hv).resolve_left (not_not.mpr huv) r hr
    have hiff := Bool.eq_iff_iff.mp hEq
    simpa only [List.any_eq_true, Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq]
      using hiff

private theorem computableInPolyTime_verifier (k : ℕ) :
    ComputableInPolyTime (verifier k) (encPair encGraph encBits) encBool := by
  have hcol := computableInPolyTime_colorOf_graph k
  have hnbr := computableInPolyTime_hasNbrColor k
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hpart1 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun v ↦ decide (KColoring.colorOf k x.1.vertices x.2 v < k))
      (encPair encGraph encBits) encBool :=
    allWithInput hV (unary_lt' hcol (const k))
  have hpart2 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        (List.range k).all fun c ↦
          x.1.vertices.any fun v ↦ decide (KColoring.colorOf k x.1.vertices x.2 v = c))
      (encPair encGraph encBits) encBool := by
    refine allWithInput (encA := encUnary) (const (List.range k)) ?_
    refine anyWithInput (hV.comp (fst _ _)) ?_
    have hcolv : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf k q.1.1.1.vertices q.1.1.2 q.2)
        (encPair (encPair (encPair encGraph encBits) encUnary) encNat) encUnary :=
      hcol.comp (g := fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2)) (by fun_prop)
    exact hcolv.decide_eq' (by fun_prop)
  have hpart3 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun u ↦ x.1.vertices.all fun v ↦
          !decide (KColoring.colorOf k x.1.vertices x.2 u =
              KColoring.colorOf k x.1.vertices x.2 v) ||
            (List.range k).all fun c ↦
              decide ((x.1.vertices.any fun z ↦
                  x.1.adjBool u z && decide (KColoring.colorOf k x.1.vertices x.2 z = c)) =
                (x.1.vertices.any fun z ↦
                  x.1.adjBool v z && decide (KColoring.colorOf k x.1.vertices x.2 z = c))))
      (encPair encGraph encBits) encBool := by
    apply allWithInput hV
    apply allWithInput (hV.comp (fst _ _))
    have hcu : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf k q.1.1.1.vertices q.1.1.2 q.1.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary :=
      hcol.comp (fst (encPair (encPair encGraph encBits) encNat) encNat)
    have hcv : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf k q.1.1.1.vertices q.1.1.2 q.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary :=
      hcol.comp (g := fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2)) (by fun_prop)
    have hnu : ComputableInPolyTime
        (fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦
          q.1.1.1.1.vertices.any fun z ↦
            q.1.1.1.1.adjBool q.1.1.2 z &&
              decide (KColoring.colorOf k q.1.1.1.1.vertices q.1.1.1.2 z = q.2))
        (encPair (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary) encBool :=
      hnbr.comp
        (g := fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦ (q.1.1, q.2)) (by fun_prop)
    have hnv : ComputableInPolyTime
        (fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦
          q.1.1.1.1.vertices.any fun z ↦
            q.1.1.1.1.adjBool q.1.2 z &&
              decide (KColoring.colorOf k q.1.1.1.1.vertices q.1.1.1.2 z = q.2))
        (encPair (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary) encBool :=
      hnbr.comp
        (g := fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ ↦ ((q.1.1.1, q.1.2), q.2)) (by fun_prop)
    exact bool_or.comp ((bool_not.comp (hcu.decide_eq' hcv)).prod
      (allWithInput (encA := encUnary) (const (List.range k)) (hnu.decide_eq' hnv)))
  unfold verifier
  exact bool_and' (bool_and' hpart1 hpart2) hpart3

/-- **`KRoleColoring k` belongs to `NP`** (`main.tex:375`). -/
theorem mem_NP (k : ℕ) : KRoleColoring k ∈ NP encGraph :=
  ⟨Polynomial.C k * Polynomial.X, verifier k, computableInPolyTime_verifier k, isVerifier k⟩

end KRoleColoring

/-! ### `RRoleColoring R ∈ NP` -/

namespace RRoleColoring

private def adjPairs {k : ℕ} (R : RoleGraph (Fin k)) [DecidableRel R.Adj] : List (ℕ × ℕ) :=
  (List.range k).flatMap fun a ↦
    (List.range k).filterMap fun b ↦
      if h : a < k ∧ b < k then
        if R.Adj ⟨a, h.1⟩ ⟨b, h.2⟩ then some (a, b) else none
      else none

private theorem mem_adjPairs_iff {k : ℕ} (R : RoleGraph (Fin k)) [DecidableRel R.Adj]
    {a b : ℕ} :
    (a, b) ∈ adjPairs R ↔ ∃ ha : a < k, ∃ hb : b < k, R.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [adjPairs, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    split_ifs at h with hlt hadj
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha', hb', hadj⟩
  · rintro ⟨ha, hb, hadj⟩
    refine ⟨a, ha, b, hb, ?_⟩
    simp [ha, hb, hadj]

private def verifier {k : ℕ} (R : RoleGraph (Fin k)) [DecidableRel R.Adj]
    (x : Graph × List Bool) : Bool :=
  let G := x.1
  let w := x.2
  let col := KColoring.colorOf k G.vertices w
  (G.vertices.all fun v ↦ decide (col v < k)) &&
    ((List.range k).all fun c ↦ G.vertices.any fun v ↦ decide (col v = c)) &&
    (G.vertices.all fun u ↦ (List.range k).all fun c ↦
      decide ((G.vertices.any fun z ↦ G.adjBool u z && decide (col z = c)) =
        ((adjPairs R).any fun p ↦ decide (p.1 = col u) && decide (p.2 = c))))

private theorem mem_RRoleColoring_iff {k : ℕ} {R : RoleGraph (Fin k)} {G : Graph} :
    G ∈ RRoleColoring R ↔
      ∃ c : ℕ → ℕ, (∀ v ∈ G.vertices, c v < k) ∧
        (∀ r < k, ∃ v ∈ G.vertices, c v = r) ∧
        (∀ u ∈ G.vertices, ∀ r < k,
          (∃ z ∈ G.vertices, G.toSimpleGraph.Adj u z ∧ c z = r) ↔
            ∃ hu : c u < k, ∃ hr : r < k, R.Adj ⟨c u, hu⟩ ⟨r, hr⟩) := by
  classical
  constructor
  · rintro ⟨α, hsurj, hrole⟩
    refine ⟨fun v ↦ if hv : v ∈ G.vertices then (α ⟨v, hv⟩).val else 0, fun v hv ↦ ?_,
      fun r hr ↦ ?_, fun u hu r hr ↦ ?_⟩
    · simp [hv, (α ⟨v, hv⟩).isLt]
    · obtain ⟨⟨v, hv⟩, hαv⟩ := hsurj ⟨r, hr⟩
      exact ⟨v, hv, by simp [hv, hαv]⟩
    · have hmem : (⟨r, hr⟩ : Fin k) ∈ α '' G.induced.neighborSet ⟨u, hu⟩ ↔
          R.Adj (α ⟨u, hu⟩) ⟨r, hr⟩ := by rw [hrole ⟨u, hu⟩]; rfl
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj,
        Subtype.exists] at hmem
      constructor
      · rintro ⟨z, hz, huz, hcz⟩
        have h1 : ∃ a, ∃ ha : a ∈ G.vertices, G.toSimpleGraph.Adj u a ∧ α ⟨a, ha⟩ = ⟨r, hr⟩ :=
          ⟨z, hz, huz, Fin.ext (by simpa [hz] using hcz)⟩
        have hadj := hmem.mp h1
        exact ⟨by simp [hu, (α ⟨u, hu⟩).isLt], hr, by simpa [hu] using hadj⟩
      · rintro ⟨_, _, hadj⟩
        have hadj' : R.Adj (α ⟨u, hu⟩) ⟨r, hr⟩ := by simpa [hu] using hadj
        obtain ⟨z, hz, huz, hαz⟩ := hmem.mpr hadj'
        exact ⟨z, hz, huz, by simp [hz, hαz]⟩
  · rintro ⟨c, hlt, hsurj, hrole⟩
    refine ⟨fun v ↦ ⟨c v.1, hlt v.1 v.2⟩, fun r ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨v, hv, hcv⟩ := hsurj r.1 r.2
      exact ⟨⟨v, hv⟩, Fin.ext hcv⟩
    · ext r
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Graph.induced_adj, Subtype.exists,
        Fin.ext_iff, RoleGraph.mem_neighborSet, exists_prop]
      rw [hrole u.1 u.2 r.1 r.2]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hlt u.1 u.2, r.2, h⟩⟩

private theorem isVerifier {k : ℕ} (R : RoleGraph (Fin k)) [DecidableRel R.Adj] :
    IsVerifier encGraph (Polynomial.C k * Polynomial.X) (verifier R) (RRoleColoring R) := by
  intro G
  rw [mem_RRoleColoring_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, verifier,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hpairs : ∀ a b, (∃ p ∈ adjPairs R, p.1 = a ∧ p.2 = b) ↔
      ∃ ha : a < k, ∃ hb : b < k, R.Adj ⟨a, ha⟩ ⟨b, hb⟩ := fun a b ↦ by
    rw [← mem_adjPairs_iff R]
    exact ⟨fun ⟨p, hp, h1, h2⟩ ↦ by rwa [← h1, ← h2], fun h ↦ ⟨(a, b), h, rfl, rfl⟩⟩
  constructor
  · rintro ⟨c, hlt, hsurj, hrole⟩
    let w := unaryBlocks k (k * (encGraph G).length) fun i ↦ c (G.vertices.getD i 0)
    have hcol : ∀ v ∈ G.vertices, KColoring.colorOf k G.vertices w v = c v := fun v hv ↦
      colorOf_unaryBlocks hlt hv
    refine ⟨w, length_unaryBlocks .., ⟨fun v hv ↦ by rw [hcol v hv]; exact hlt v hv,
      fun r hr ↦ ?_⟩, fun u hu r hr ↦ ?_⟩
    · obtain ⟨v, hv, hcv⟩ := hsurj r hr
      exact ⟨v, hv, by rw [hcol v hv, hcv]⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq,
        hpairs]
      rw [hcol u hu, ← hrole u hu r hr]
      exact ⟨fun ⟨z, hz, huz, hcz⟩ ↦ ⟨z, hz, huz, by rwa [hcol z hz] at hcz⟩,
        fun ⟨z, hz, huz, hcz⟩ ↦ ⟨z, hz, huz, by rw [hcol z hz, hcz]⟩⟩
  · rintro ⟨w, -, ⟨hlt, hsurj⟩, hrole⟩
    refine ⟨KColoring.colorOf k G.vertices w, hlt, hsurj, fun u hu r hr ↦ ?_⟩
    have hiff := Bool.eq_iff_iff.mp (hrole u hu r hr)
    simpa only [List.any_eq_true, Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq,
      hpairs] using hiff

private theorem computableInPolyTime_verifier {k : ℕ} (R : RoleGraph (Fin k))
    [DecidableRel R.Adj] :
    ComputableInPolyTime (verifier R) (encPair encGraph encBits) encBool := by
  have hcol := computableInPolyTime_colorOf_graph k
  have hnbr := computableInPolyTime_hasNbrColor k
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hpart1 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun v ↦ decide (KColoring.colorOf k x.1.vertices x.2 v < k))
      (encPair encGraph encBits) encBool :=
    allWithInput hV (unary_lt' hcol (const k))
  have hpart2 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        (List.range k).all fun c ↦
          x.1.vertices.any fun v ↦ decide (KColoring.colorOf k x.1.vertices x.2 v = c))
      (encPair encGraph encBits) encBool := by
    refine allWithInput (encA := encUnary) (const (List.range k)) ?_
    refine anyWithInput (hV.comp (fst _ _)) ?_
    have hcolv : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf k q.1.1.1.vertices q.1.1.2 q.2)
        (encPair (encPair (encPair encGraph encBits) encUnary) encNat) encUnary :=
      hcol.comp (g := fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2)) (by fun_prop)
    exact hcolv.decide_eq' (by fun_prop)
  have hradj : ComputableInPolyTime
      (fun p : ((Graph × List Bool) × ℕ) × ℕ ↦
        (adjPairs R).any fun q ↦
          decide (q.1 = KColoring.colorOf k p.1.1.1.vertices p.1.1.2 p.1.2) && decide (q.2 = p.2))
      (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encBool := by
    refine anyWithInput (encA := encPair encUnary encUnary) (const (adjPairs R)) (bool_and' ?_ ?_)
    · exact (ComputableInPolyTime.fst encUnary encUnary |>.comp (snd _ _)).decide_eq'
        (hcol.comp (g := fun q : (((Graph × List Bool) × ℕ) × ℕ) × ℕ × ℕ ↦ q.1.1) (by fun_prop))
    · exact (ComputableInPolyTime.snd encUnary encUnary |>.comp (snd _ _)).decide_eq'
        (by fun_prop)
  have hpart3 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun u ↦ (List.range k).all fun c ↦
          decide ((x.1.vertices.any fun z ↦
              x.1.adjBool u z && decide (KColoring.colorOf k x.1.vertices x.2 z = c)) =
            ((adjPairs R).any fun p ↦
              decide (p.1 = KColoring.colorOf k x.1.vertices x.2 u) && decide (p.2 = c))))
      (encPair encGraph encBits) encBool :=
    allWithInput hV (allWithInput (encA := encUnary) (const (List.range k))
      (hnbr.decide_eq' hradj))
  unfold verifier
  exact bool_and' (bool_and' hpart1 hpart2) hpart3

/-- **`RRoleColoring R` belongs to `NP`** (`main.tex:267`). -/
theorem mem_NP {k : ℕ} (R : RoleGraph (Fin k)) : RRoleColoring R ∈ NP encGraph := by
  classical
  exact ⟨Polynomial.C k * Polynomial.X, verifier R, computableInPolyTime_verifier R, isVerifier R⟩

end RRoleColoring

/-! ### `BipartiteGraph ∈ NP` and `ConnectedGraph ∈ NP` -/

/-- **`BipartiteGraph` belongs to `NP`** (coinciding with `KColoring 2`). -/
theorem BipartiteGraph.mem_NP : BipartiteGraph ∈ NP encGraph :=
  KColoring.mem_NP 2

namespace ConnectedGraph

private def distOf (V : List ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range V.length).countP fun c ↦ w.getD (V.length * V.idxOf v + c) false

private def verifier (x : Graph × List Bool) : Bool :=
  let G := x.1
  let w := x.2
  let V := G.vertices
  let r := V.getD 0 0
  let d := distOf V w
  !V.isEmpty && decide (d r = 0) &&
    (V.all fun v ↦
      decide (d v < V.length) &&
        (!decide (d v = 0) || decide (v = r)) &&
        (decide (d v = 0) || V.any fun u ↦ G.adjBool u v && decide (d u + 1 = d v)))

private theorem exists_walk_length_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (r v : V) : ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n := by
  obtain ⟨p⟩ := hconn.preconnected r v
  exact ⟨p.length, p, rfl⟩

private theorem walk_pred_of_length_pos {V : Type*} {G : SimpleGraph V} {r v : V}
    (p : G.Walk r v) (hpos : 0 < p.length) :
    ∃ u : V, G.Adj u v ∧ ∃ q : G.Walk r u, q.length + 1 = p.length := by
  have hrev_pos : 0 < p.reverse.length := by simpa using hpos
  generalize hq : p.reverse = pr at hrev_pos
  cases pr with
  | nil => simp at hrev_pos
  | @cons _ u _ hadj rest =>
    refine ⟨u, hadj.symm, rest.reverse, ?_⟩
    have hlen : p.length = (SimpleGraph.Walk.cons hadj rest).length := by
      rw [← hq, SimpleGraph.Walk.length_reverse]
    simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen ⊢
    omega

private theorem mem_ConnectedGraph_iff {G : Graph} :
    G ∈ ConnectedGraph ↔
      G.vertices ≠ [] ∧
        ∃ d : ℕ → ℕ,
          let r := G.vertices.getD 0 0
          d r = 0 ∧
            ∀ v ∈ G.vertices,
              d v < G.vertices.length ∧ (d v = 0 → v = r) ∧
                (d v ≠ 0 → ∃ u ∈ G.vertices, G.toSimpleGraph.Adj u v ∧ d u + 1 = d v) := by
  classical
  constructor
  · intro hconn
    have hne : G.vertices ≠ [] := by
      intro hnil
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      simp [hnil] at hv
    have hr_mem : G.vertices.getD 0 0 ∈ G.vertices := by
      cases hV : G.vertices with
      | nil => exact (hne hV).elim
      | cons a l => simp
    let r : {v // v ∈ G.vertices} := ⟨G.vertices.getD 0 0, hr_mem⟩
    let d : ℕ → ℕ := fun v ↦
      if hv : v ∈ G.vertices then Nat.find (exists_walk_length_of_connected hconn r ⟨v, hv⟩)
      else 0
    refine ⟨hne, d, ?_, fun v hv ↦ ?_⟩
    · simp only [d, hr_mem, dite_true]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨SimpleGraph.Walk.nil, rfl⟩)
    · have hspec : ∃ p : G.induced.Walk r ⟨v, hv⟩, p.length = d v := by
        simpa only [d, hv, dite_true] using Nat.find_spec
          (exists_walk_length_of_connected hconn r ⟨v, hv⟩)
      obtain ⟨p, hp⟩ := hspec
      have hmin : ∀ q : G.induced.Walk r ⟨v, hv⟩, d v ≤ q.length := fun q ↦ by
        simpa only [d, hv, dite_true] using Nat.find_min'
          (exists_walk_length_of_connected hconn r ⟨v, hv⟩) ⟨q, rfl⟩
      have hlt : d v < G.vertices.length := by
        have hpath := p.toPath
        have hle1 : d v ≤ hpath.1.length := hmin hpath.1
        have hlt2 : hpath.1.length < Fintype.card {x // x ∈ G.vertices} := hpath.2.length_lt
        have hcard : Fintype.card {x // x ∈ G.vertices} ≤ G.vertices.length := by
          rw [Graph.card_vertexSubtype]
          exact G.vertices.toFinset_card_le
        omega
      refine ⟨hlt, fun hd0 ↦ ?_, fun hdne ↦ ?_⟩
      · rw [hd0] at hp
        have hEq := SimpleGraph.Walk.eq_of_length_eq_zero hp
        exact congrArg Subtype.val hEq.symm
      · obtain ⟨u, hadj, q, hqlen⟩ := walk_pred_of_length_pos p (by omega)
        have hdu_le : d u.1 ≤ q.length := by
          simpa only [d, u.2, dite_true] using Nat.find_min'
            (exists_walk_length_of_connected hconn r u) ⟨q, rfl⟩
        have hdu_ge : q.length ≤ d u.1 := by
          obtain ⟨qu, hqu⟩ := Nat.find_spec (exists_walk_length_of_connected hconn r u)
          have hstep := hmin (qu.append (SimpleGraph.Walk.cons hadj .nil))
          simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil] at hstep
          have hdu_eq : d u.1 = Nat.find (exists_walk_length_of_connected hconn r u) := by
            simp [d, u.2]
          omega
        exact ⟨u.1, u.2, hadj, by omega⟩
  · rintro ⟨hne, d, hdr, hall⟩
    have hr_mem : G.vertices.getD 0 0 ∈ G.vertices := by
      cases hV : G.vertices with
      | nil => exact (hne hV).elim
      | cons a l => simp
    let r : {v // v ∈ G.vertices} := ⟨G.vertices.getD 0 0, hr_mem⟩
    have hreach : ∀ m : ℕ, ∀ v : {x // x ∈ G.vertices}, d v.1 = m → G.induced.Reachable r v := by
      intro m
      induction m with
      | zero =>
        intro v hv
        have heq : v = r := Subtype.ext ((hall v.1 v.2).2.1 hv)
        rw [heq]
      | succ m ih =>
        intro v hv
        obtain ⟨u, hu, huv, hdu⟩ := (hall v.1 v.2).2.2 (by omega)
        have hr_u : G.induced.Reachable r ⟨u, hu⟩ := ih ⟨u, hu⟩ (by dsimp only; omega)
        exact hr_u.trans (SimpleGraph.Adj.reachable huv)
    exact { preconnected := fun u v ↦ (hreach (d u.1) u rfl).symm.trans (hreach (d v.1) v rfl)
            nonempty := ⟨r⟩ }

private theorem isVerifier :
    IsVerifier encGraph (Polynomial.X ^ 2) verifier ConnectedGraph := by
  intro G
  rw [mem_ConnectedGraph_iff]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, verifier, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, decide_eq_false_iff_not, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hne, d, hdr, hall⟩
    let w := unaryBlocks G.vertices.length ((encGraph G).length ^ 2)
      fun i ↦ d (G.vertices.getD i 0)
    have hdist : ∀ v ∈ G.vertices, distOf G.vertices w v = d v := by
      intro v hv
      have hlt : G.vertices.idxOf v < G.vertices.length := List.idxOf_lt_length_iff.2 hv
      have hget : G.vertices.getD (G.vertices.idxOf v) 0 = v := by
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      have hlen := G.length_vertices_le_encGraph
      rw [distOf, countP_unaryBlocks (by rw [hget]; exact (hall v hv).1.le)
        (calc G.vertices.length * (G.vertices.idxOf v + 1)
            ≤ (encGraph G).length * (encGraph G).length := Nat.mul_le_mul hlen (by omega)
          _ = (encGraph G).length ^ 2 := (sq _).symm), hget]
    have hr_mem : G.vertices.getD 0 0 ∈ G.vertices := by
      cases hV : G.vertices with
      | nil => exact (hne hV).elim
      | cons a l => simp
    refine ⟨w, length_unaryBlocks .., ⟨hne, by rw [hdist _ hr_mem, hdr]⟩, fun v hv ↦ ?_⟩
    rw [hdist v hv]
    refine ⟨⟨(hall v hv).1, ?_⟩, ?_⟩
    · by_cases h0 : d v = 0
      · exact Or.inr ((hall v hv).2.1 h0)
      · exact Or.inl h0
    · by_cases h0 : d v = 0
      · exact Or.inl h0
      · obtain ⟨u, hu, huv, hdu⟩ := (hall v hv).2.2 h0
        exact Or.inr ⟨u, hu, huv, by rw [hdist u hu, hdu]⟩
  · rintro ⟨w, -, ⟨hne, hdr⟩, hall⟩
    refine ⟨hne, distOf G.vertices w, hdr, fun v hv ↦ ?_⟩
    obtain ⟨⟨hlt, hzero⟩, hstep⟩ := hall v hv
    refine ⟨hlt, fun h0 ↦ hzero.resolve_left (not_not.mpr h0), fun hne0 ↦
      hstep.resolve_left hne0⟩

private theorem computableInPolyTime_distOf :
    ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ distOf p.1.1.vertices p.1.2 p.2)
      (encPair (encPair encGraph encBits) encNat) encUnary := by
  unfold distOf
  have hlenV : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ p.1.1.vertices.length)
      (encPair (encPair encGraph encBits) encNat) encUnary :=
    (length_list encNat).comp (by fun_prop)
  have hrange : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ List.range p.1.1.vertices.length)
      (encPair (encPair encGraph encBits) encNat) (encList encUnary) :=
    range.comp hlenV
  have hidx : ComputableInPolyTime
      (fun p : (Graph × List Bool) × ℕ ↦ p.1.1.vertices.idxOf p.2)
      (encPair (encPair encGraph encBits) encNat) encUnary :=
    idxOfWithInput (by fun_prop) (by fun_prop)
  refine countPWithInput hrange ?_
  have hpos : ComputableInPolyTime
      (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
        q.1.1.1.vertices.length * q.1.1.1.vertices.idxOf q.1.2 + q.2)
      (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encUnary := by
    have hmul : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          q.1.1.1.vertices.length * q.1.1.1.vertices.idxOf q.1.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encUnary) encUnary :=
      unary_mul.comp ((hlenV.comp (fst _ _)).prod (hidx.comp (fst _ _)))
    exact unary_add.comp (hmul.prod (snd _ _))
  exact (bitsGetD false).comp
    ((ComputableInPolyTime.snd encGraph encBits |>.comp (fst _ _) |>.comp (fst _ _)).prod hpos)

private theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encGraph encBits) encBool := by
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hlenV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices.length)
      (encPair encGraph encBits) encUnary :=
    (length_list encNat).comp hV
  have hroot : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices.getD 0 0)
      (encPair encGraph encBits) encNat :=
    (listGetD (encA := encNat) (encL := encList encNat) 0).comp (hV.prod (const 0))
  have hd := computableInPolyTime_distOf
  have hne : ComputableInPolyTime (fun x : Graph × List Bool ↦ !x.1.vertices.isEmpty)
      (encPair encGraph encBits) encBool := by
    have hEq : (fun x : Graph × List Bool ↦ !x.1.vertices.isEmpty) =
        fun x ↦ decide (0 < x.1.vertices.length) := by
      funext x
      cases x.1.vertices <;> rfl
    rw [hEq]
    exact unary_lt' (const 0) hlenV
  have hdr : ComputableInPolyTime
      (fun x : Graph × List Bool ↦ decide (distOf x.1.vertices x.2 (x.1.vertices.getD 0 0) = 0))
      (encPair encGraph encBits) encBool :=
    (hd.comp (id'.prod hroot)).decide_eq' (const 0)
  have hall : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun v ↦
          decide (distOf x.1.vertices x.2 v < x.1.vertices.length) &&
            (!decide (distOf x.1.vertices x.2 v = 0) || decide (v = x.1.vertices.getD 0 0)) &&
            (decide (distOf x.1.vertices x.2 v = 0) ||
              x.1.vertices.any fun u ↦
                x.1.adjBool u v &&
                  decide (distOf x.1.vertices x.2 u + 1 = distOf x.1.vertices x.2 v)))
      (encPair encGraph encBits) encBool := by
    apply allWithInput hV
    have hlt := unary_lt' hd (hlenV.comp (fst _ _))
    have h0 := hd.decide_eq' (const 0)
    have heqr := (snd (encPair encGraph encBits) encNat).decide_eq' (hroot.comp (fst _ _))
    have hany : ComputableInPolyTime
        (fun p : (Graph × List Bool) × ℕ ↦
          p.1.1.vertices.any fun u ↦
            p.1.1.adjBool u p.2 &&
              decide (distOf p.1.1.vertices p.1.2 u + 1 = distOf p.1.1.vertices p.1.2 p.2))
        (encPair (encPair encGraph encBits) encNat) encBool := by
      refine anyWithInput (hV.comp (fst _ _)) (bool_and' ?_ ?_)
      · exact Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
      · have hdu : ComputableInPolyTime
            (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
              distOf q.1.1.1.vertices q.1.1.2 q.2 + 1)
            (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary :=
          unary_add.comp
            ((hd.comp (g := fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2))
              (by fun_prop)).prod (const 1))
        exact hdu.decide_eq' (hd.comp (fst _ _))
    exact bool_and' (bool_and' hlt (bool_or.comp ((bool_not.comp h0).prod heqr)))
      (bool_or.comp (h0.prod hany))
  unfold verifier
  exact bool_and' (bool_and' hne hdr) hall

/-- **`ConnectedGraph` belongs to `NP`.** -/
theorem mem_NP : ConnectedGraph ∈ NP encGraph :=
  ⟨Polynomial.X ^ 2, verifier, computableInPolyTime_verifier, isVerifier⟩

end ConnectedGraph

/-! ### Intersections with bipartite and connected classes -/

/-- **`BipartiteKRoleColoring k` belongs to `NP`.** -/
theorem BipartiteKRoleColoring.mem_NP (k : ℕ) : BipartiteKRoleColoring k ∈ NP encGraph :=
  inter_mem_NP BipartiteGraph.mem_NP (KRoleColoring.mem_NP k)

/-- **`ConnectedBipartiteKRoleColoring k` belongs to `NP`.** -/
theorem ConnectedBipartiteKRoleColoring.mem_NP (k : ℕ) :
    ConnectedBipartiteKRoleColoring k ∈ NP encGraph :=
  inter_mem_NP ConnectedGraph.mem_NP (BipartiteKRoleColoring.mem_NP k)

/-- **`ConnectedBipartiteRRoleColoring R` belongs to `NP`.** -/
theorem ConnectedBipartiteRRoleColoring.mem_NP {k : ℕ} (R : RoleGraph (Fin k)) :
    ConnectedBipartiteRRoleColoring R ∈ NP encGraph :=
  inter_mem_NP ConnectedGraph.mem_NP (inter_mem_NP BipartiteGraph.mem_NP (RRoleColoring.mem_NP R))

/-! ### `AlmostBipartite* ∈ NP` -/

namespace AlmostBipartiteVertex

private def verifier (d : ℕ) (x : Graph × List Bool) : Bool :=
  let G := x.1
  let w := x.2
  let col := KColoring.colorOf 3 G.vertices w
  (G.vertices.all fun v ↦ decide (col v < 3)) &&
    decide ((G.distinctVertices.countP fun v ↦ decide (col v = 2)) ≤ d) &&
    (G.vertices.all fun u ↦ G.vertices.all fun v ↦
      !(G.adjBool u v && !decide (col u = 2) && !decide (col v = 2) && decide (col u = col v)))

private theorem countP_distinctVertices_eq_card {G : Graph} (p : ℕ → Bool) :
    G.distinctVertices.countP p =
      (Finset.univ.filter fun v : {x // x ∈ G.vertices} ↦ p v.1 = true).card := by
  classical
  have hnodup := G.nodup_distinctVertices
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine Finset.card_bij (fun a ha ↦ ⟨a, G.mem_distinctVertices.mp (List.mem_filter.mp
      (List.mem_toFinset.mp ha)).1⟩) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
      (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨G.mem_distinctVertices.mpr b.2, hb⟩),
      Subtype.ext rfl⟩

private theorem isVerifier (d : ℕ) :
    IsVerifier encGraph (Polynomial.C 3 * Polynomial.X) (verifier d)
      {G : Graph | IsAlmostBipartiteVertex d G.induced} := by
  classical
  intro G
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    verifier, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Graph.adjBool_eq_false_iff]
  constructor
  · rintro ⟨S, hScard, ⟨col⟩⟩
    let c : ℕ → ℕ := fun v ↦
      if hv : v ∈ G.vertices then
        if hS : (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ S then 2
        else (col ⟨⟨v, hv⟩, hS⟩).val
      else 0
    have hlt : ∀ v ∈ G.vertices, c v < 3 := by
      intro v hv
      simp only [c, hv, dite_true]
      split_ifs with hS
      · omega
      · exact Nat.lt_trans (col ⟨⟨v, hv⟩, hS⟩).isLt (by omega)
    let w := unaryBlocks 3 (3 * (encGraph G).length) fun i ↦ c (G.vertices.getD i 0)
    have hcol : ∀ v ∈ G.vertices, KColoring.colorOf 3 G.vertices w v = c v := fun v hv ↦
      colorOf_unaryBlocks hlt hv
    refine ⟨w, length_unaryBlocks .., ⟨fun v hv ↦ by rw [hcol v hv]; exact hlt v hv, ?_⟩,
      fun u hu v hv ↦ ?_⟩
    · rw [countP_distinctVertices_eq_card]
      have hsub : (Finset.univ.filter fun v : {x // x ∈ G.vertices} ↦
          decide (KColoring.colorOf 3 G.vertices w v.1 = 2) = true) = S := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hcol v.1 v.2,
          c, v.2, dite_true]
        split_ifs with hS
        · simp [hS]
        · have := (col ⟨v, hS⟩).isLt
          simp [hS]
          omega
      rw [hsub]
      exact hScard
    · rw [hcol u hu, hcol v hv]
      by_cases huv : G.toSimpleGraph.Adj u v
      · by_cases huS : (⟨u, hu⟩ : {x // x ∈ G.vertices}) ∈ S
        · exact Or.inl (Or.inl (Or.inr (by simp [c, hu, huS])))
        · by_cases hvS : (⟨v, hv⟩ : {x // x ∈ G.vertices}) ∈ S
          · exact Or.inl (Or.inr (by simp [c, hv, hvS]))
          · refine Or.inr ?_
            simp only [c, hu, hv, huS, hvS, ↓reduceDIte]
            intro hEq
            exact col.valid (v := ⟨⟨u, hu⟩, huS⟩) (w := ⟨⟨v, hv⟩, hvS⟩) huv (Fin.ext hEq)
      · exact Or.inl (Or.inl (Or.inl huv))
  · rintro ⟨w, -, ⟨hlt, hcnt⟩, hadj⟩
    let c := KColoring.colorOf 3 G.vertices w
    let S : Finset {x // x ∈ G.vertices} := Finset.univ.filter fun v ↦ c v.1 = 2
    have hScard : S.card ≤ d := by
      rw [countP_distinctVertices_eq_card] at hcnt
      simpa only [S, decide_eq_true_eq] using hcnt
    refine ⟨S, hScard, ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c v.1.1, by
        have h1 : c v.1.1 < 3 := hlt v.1.1 v.1.2
        have h2 : c v.1.1 ≠ 2 := by
          intro heq
          exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        omega⟩) ?_⟩⟩
    intro u v huv heq
    have hcEq : c u.1.1 = c v.1.1 := congrArg Fin.val heq
    have hu2 : c u.1.1 ≠ 2 := fun h ↦ u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv2 : c v.1.1 ≠ 2 := fun h ↦ v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rcases hadj u.1.1 u.1.2 v.1.1 v.1.2 with ((h | h) | h) | h
    · exact h huv
    · exact hu2 h
    · exact hv2 h
    · exact h hcEq

private theorem computableInPolyTime_verifier (d : ℕ) :
    ComputableInPolyTime (verifier d) (encPair encGraph encBits) encBool := by
  have hcol := computableInPolyTime_colorOf_graph 3
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hDV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.distinctVertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hpart1 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun v ↦ decide (KColoring.colorOf 3 x.1.vertices x.2 v < 3))
      (encPair encGraph encBits) encBool :=
    allWithInput hV (unary_lt' hcol (const 3))
  have hcnt : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.distinctVertices.countP fun v ↦ decide (KColoring.colorOf 3 x.1.vertices x.2 v = 2))
      (encPair encGraph encBits) encUnary :=
    countPWithInput hDV (hcol.decide_eq' (const 2))
  have hpart2 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        decide ((x.1.distinctVertices.countP
          fun v ↦ decide (KColoring.colorOf 3 x.1.vertices x.2 v = 2)) ≤ d))
      (encPair encGraph encBits) encBool :=
    unary_le' hcnt (const d)
  have hpart3 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun u ↦ x.1.vertices.all fun v ↦
          !(x.1.adjBool u v && !decide (KColoring.colorOf 3 x.1.vertices x.2 u = 2) &&
            !decide (KColoring.colorOf 3 x.1.vertices x.2 v = 2) &&
            decide (KColoring.colorOf 3 x.1.vertices x.2 u =
              KColoring.colorOf 3 x.1.vertices x.2 v)))
      (encPair encGraph encBits) encBool := by
    apply allWithInput hV
    apply allWithInput (hV.comp (fst _ _))
    have hcu : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf 3 q.1.1.1.vertices q.1.1.2 q.1.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary :=
      hcol.comp (fst (encPair (encPair encGraph encBits) encNat) encNat)
    have hcv : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦
          KColoring.colorOf 3 q.1.1.1.vertices q.1.1.2 q.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encNat) encUnary :=
      hcol.comp (g := fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ (q.1.1, q.2)) (by fun_prop)
    have hadj : ComputableInPolyTime
        (fun q : ((Graph × List Bool) × ℕ) × ℕ ↦ q.1.1.1.adjBool q.1.2 q.2)
        (encPair (encPair (encPair encGraph encBits) encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
    exact bool_not.comp (bool_and' (bool_and' (bool_and' hadj
      (bool_not.comp (hcu.decide_eq' (const 2))))
      (bool_not.comp (hcv.decide_eq' (const 2)))) (hcu.decide_eq' hcv))
  unfold verifier
  exact bool_and' (bool_and' hpart1 hpart2) hpart3

/-- **`{G | IsAlmostBipartiteVertex d G.induced}` belongs to `NP`.** -/
theorem mem_NP (d : ℕ) : {G : Graph | IsAlmostBipartiteVertex d G.induced} ∈ NP encGraph :=
  ⟨Polynomial.C 3 * Polynomial.X, verifier d, computableInPolyTime_verifier d, isVerifier d⟩

end AlmostBipartiteVertex

namespace AlmostBipartiteEdge

private def verifier (d : ℕ) (x : Graph × List Bool) : Bool :=
  let G := x.1
  let w := x.2
  let col := KColoring.colorOf 2 G.vertices w
  (G.vertices.all fun v ↦ decide (col v < 2)) &&
    decide (((G.distinctVertices.flatMap fun u ↦ G.distinctVertices.map fun v ↦ (u, v)).countP
      fun p ↦ decide (p.1 < p.2) && G.adjBool p.1 p.2 && decide (col p.1 = col p.2)) ≤ d)

private theorem nodup_product_distinctVertices (G : Graph) :
    (G.distinctVertices.flatMap fun u ↦ G.distinctVertices.map fun v ↦ (u, v)).Nodup := by
  have hnd := G.nodup_distinctVertices
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ hnd.map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine hnd.pairwise_of_forall_ne fun u _ v _ huv ↦ ?_
  intro p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, hEq⟩ := List.mem_map.mp hp₂
  exact huv (Prod.mk.inj hEq).1.symm

private theorem countP_monoPairs_eq_card {G : Graph} (c : ℕ → ℕ) :
    ((G.distinctVertices.flatMap fun u ↦ G.distinctVertices.map fun v ↦ (u, v)).countP
      fun p ↦ decide (p.1 < p.2) && G.adjBool p.1 p.2 && decide (c p.1 = c p.2)) =
      (Finset.univ.filter fun p : {x // x ∈ G.vertices} × {x // x ∈ G.vertices} ↦
        p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2 ∧ c p.1.1 = c p.2.1).card := by
  classical
  have hnd := nodup_product_distinctVertices G
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij
    (fun p hp ↦
      have hmem := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
      have h1 : p.1 ∈ G.vertices := by
        obtain ⟨u, hu, h2⟩ := List.mem_flatMap.mp hmem
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
        exact G.mem_distinctVertices.mp hu
      have h2 : p.2 ∈ G.vertices := by
        obtain ⟨u, _, h2'⟩ := List.mem_flatMap.mp hmem
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2'
        exact G.mem_distinctVertices.mp hv
      (⟨p.1, h1⟩, ⟨p.2, h2⟩))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg (fun q ↦ q.1.1) h)
      (congrArg (fun q ↦ q.2.1) h)) (fun q hq ↦ ?_)
  · have hpred := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hpred
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj]
    exact ⟨hpred.1.1, hpred.1.2, hpred.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.induced_adj] at hq
    refine ⟨(q.1.1, q.2.1), List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_, ?_⟩),
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · exact List.mem_flatMap.mpr ⟨q.1.1, G.mem_distinctVertices.mpr q.1.2,
        List.mem_map.mpr ⟨q.2.1, G.mem_distinctVertices.mpr q.2.2, rfl⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩

private theorem isVerifier (d : ℕ) :
    IsVerifier encGraph (Polynomial.C 2 * Polynomial.X) (verifier d)
      {G : Graph | IsAlmostBipartiteEdge d G.induced} := by
  classical
  intro G
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    verifier, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨F, hFcard, ⟨col⟩⟩
    let c : ℕ → ℕ := fun v ↦ if hv : v ∈ G.vertices then (col ⟨v, hv⟩).val else 0
    have hlt : ∀ v ∈ G.vertices, c v < 2 := fun v hv ↦ by
      simp only [c, hv, dite_true]
      exact (col ⟨v, hv⟩).isLt
    let w := unaryBlocks 2 (2 * (encGraph G).length) fun i ↦ c (G.vertices.getD i 0)
    have hcol : ∀ v ∈ G.vertices, KColoring.colorOf 2 G.vertices w v = c v := fun v hv ↦
      colorOf_unaryBlocks hlt hv
    refine ⟨w, length_unaryBlocks .., fun v hv ↦ by rw [hcol v hv]; exact hlt v hv, ?_⟩
    rw [countP_monoPairs_eq_card]
    refine le_trans (Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)) hFcard
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_contra hnotF
      have hadj' : (G.induced.deleteEdges (F : Set (Sym2 _))).Adj p.1 p.2 :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hp.2.1, hnotF⟩
      have hne := col.valid hadj'
      have hce : (col p.1).val = (col p.2).val := by
        simpa only [hcol p.1.1 p.1.2, hcol p.2.1 p.2.2, c, p.1.2, p.2.2, dite_true] using hp.2.2
      exact hne (Fin.ext hce)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hlt1 := hp₁.1
        have hlt2 := hp₂.1
        rw [h1, h2] at hlt1
        omega
  · rintro ⟨w, -, hlt, hcnt⟩
    let c := KColoring.colorOf 2 G.vertices w
    rw [countP_monoPairs_eq_card] at hcnt
    let P := Finset.univ.filter fun p : {x // x ∈ G.vertices} × {x // x ∈ G.vertices} ↦
      p.1.1 < p.2.1 ∧ G.induced.Adj p.1 p.2 ∧ c p.1.1 = c p.2.1
    let F : Finset (Sym2 {x // x ∈ G.vertices}) := P.image fun p ↦ s(p.1, p.2)
    refine ⟨F, Finset.card_image_le.trans hcnt,
      ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨c v.1, hlt v.1 v.2⟩) ?_⟩⟩
    intro u v huv heq
    rw [SimpleGraph.deleteEdges_adj] at huv
    have hcEq : c u.1 = c v.1 := congrArg Fin.val heq
    have hne : u.1 ≠ v.1 := fun h ↦ huv.1.ne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hltuv | hltvu
    · exact huv.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltuv, huv.1, hcEq⟩, rfl⟩))
    · exact huv.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hltvu, huv.1.symm, hcEq.symm⟩,
          Sym2.eq_swap⟩))

private theorem computableInPolyTime_verifier (d : ℕ) :
    ComputableInPolyTime (verifier d) (encPair encGraph encBits) encBool := by
  have hcol := computableInPolyTime_colorOf_graph 2
  have hV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.vertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hDV : ComputableInPolyTime (fun x : Graph × List Bool ↦ x.1.distinctVertices)
      (encPair encGraph encBits) (encList encNat) := by fun_prop
  have hpart1 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.vertices.all fun v ↦ decide (KColoring.colorOf 2 x.1.vertices x.2 v < 2))
      (encPair encGraph encBits) encBool :=
    allWithInput hV (unary_lt' hcol (const 2))
  have hpairs : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        x.1.distinctVertices.flatMap fun u ↦ x.1.distinctVertices.map fun v ↦ (u, v))
      (encPair encGraph encBits) (encList (encPair encNat encNat)) :=
    flatMapWithInput hDV (mapWithInput (hDV.comp (fst _ _)) (by fun_prop))
  have hcnt : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        (x.1.distinctVertices.flatMap fun u ↦ x.1.distinctVertices.map fun v ↦ (u, v)).countP
          fun p ↦ decide (p.1 < p.2) && x.1.adjBool p.1 p.2 &&
            decide (KColoring.colorOf 2 x.1.vertices x.2 p.1 =
              KColoring.colorOf 2 x.1.vertices x.2 p.2))
      (encPair encGraph encBits) encUnary := by
    refine countPWithInput hpairs (bool_and' (bool_and' ?_ ?_) ?_)
    · exact binary_lt' (by fun_prop) (by fun_prop)
    · exact Graph.computableInPolyTime_adjBool_comp
        (enc := encPair (encPair encGraph encBits) (encPair encNat encNat))
        (by fun_prop) (by fun_prop) (by fun_prop)
    · exact (hcol.comp (g := fun q : (Graph × List Bool) × ℕ × ℕ ↦ (q.1, q.2.1))
        (by fun_prop)).decide_eq'
        (hcol.comp (g := fun q : (Graph × List Bool) × ℕ × ℕ ↦ (q.1, q.2.2)) (by fun_prop))
  have hpart2 : ComputableInPolyTime
      (fun x : Graph × List Bool ↦
        decide (((x.1.distinctVertices.flatMap fun u ↦ x.1.distinctVertices.map fun v ↦
            (u, v)).countP
          fun p ↦ decide (p.1 < p.2) && x.1.adjBool p.1 p.2 &&
            decide (KColoring.colorOf 2 x.1.vertices x.2 p.1 =
              KColoring.colorOf 2 x.1.vertices x.2 p.2)) ≤ d))
      (encPair encGraph encBits) encBool :=
    unary_le' hcnt (const d)
  unfold verifier
  exact bool_and' hpart1 hpart2

/-- **`{G | IsAlmostBipartiteEdge d G.induced}` belongs to `NP`.** -/
theorem mem_NP (d : ℕ) : {G : Graph | IsAlmostBipartiteEdge d G.induced} ∈ NP encGraph :=
  ⟨Polynomial.C 2 * Polynomial.X, verifier d, computableInPolyTime_verifier d, isVerifier d⟩

end AlmostBipartiteEdge

/-- **`{G | IsAlmostBipartite d G.induced}` belongs to `NP`.** -/
theorem AlmostBipartite.mem_NP (d : ℕ) :
    {G : Graph | IsAlmostBipartite d G.induced} ∈ NP encGraph :=
  union_mem_NP (AlmostBipartiteVertex.mem_NP d) (AlmostBipartiteEdge.mem_NP d)

/-- **`AlmostBipartiteVertexKRoleColoring d k` belongs to `NP`.** -/
theorem AlmostBipartiteVertexKRoleColoring.mem_NP (d k : ℕ) :
    AlmostBipartiteVertexKRoleColoring d k ∈ NP encGraph :=
  inter_mem_NP (AlmostBipartiteVertex.mem_NP d) (KRoleColoring.mem_NP k)

/-- **`AlmostBipartiteEdgeKRoleColoring d k` belongs to `NP`.** -/
theorem AlmostBipartiteEdgeKRoleColoring.mem_NP (d k : ℕ) :
    AlmostBipartiteEdgeKRoleColoring d k ∈ NP encGraph :=
  inter_mem_NP (AlmostBipartiteEdge.mem_NP d) (KRoleColoring.mem_NP k)

/-- **`AlmostBipartiteKRoleColoring d k` belongs to `NP`.** -/
theorem AlmostBipartiteKRoleColoring.mem_NP (d k : ℕ) :
    AlmostBipartiteKRoleColoring d k ∈ NP encGraph :=
  inter_mem_NP (AlmostBipartite.mem_NP d) (KRoleColoring.mem_NP k)

/-- **`ConnectedAlmostBipartiteKRoleColoring d k` belongs to `NP`.** -/
theorem ConnectedAlmostBipartiteKRoleColoring.mem_NP (d k : ℕ) :
    ConnectedAlmostBipartiteKRoleColoring d k ∈ NP encGraph :=
  inter_mem_NP ConnectedGraph.mem_NP (AlmostBipartiteKRoleColoring.mem_NP d k)

end Papers.arxiv_2102_01124
