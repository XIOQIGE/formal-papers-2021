module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.ComplexityPSPACE
public import Papers.arxiv_2102_07374.LBA
import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness
import CslibFrontier.Computability.Complexity.Problems.NCL.Instance.StepPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness of MatchKAT and `dup`-Free NetKAT Equivalence

This module proves Theorem 14 and Corollary 15 (`main.tex:804-832`) of Xiang Long,
*MatchKAT: An Algebraic Foundation For Match-Action* (`arXiv:2102.07374`):

* **PSPACE-hardness** via a polynomial-time reduction from the complement of AND/OR
  Nondeterministic Constraint Logic configuration reachability (`Cslib.Complexity.NCL.AndOrNCLᶜ`)
  to `DupFreeNetKATEquivProblem`, transferred to `MatchKATEquivProblem` along the polynomial-time
  translation `⌊·⌋` (`polyTimeReducible_dupFreeNetKAT_matchKAT`).
* **Theorem 14** (`matchKAT_equiv_pspaceComplete`): deciding MatchKAT equivalence is
  `PSPACE`-complete (`main.tex:808-811`).
* **Corollary 15** (`dupFreeNetKAT_equiv_pspaceComplete`): deciding equivalence of `dup`-free
  binary NetKAT is `PSPACE`-complete (`main.tex:827-829`).
* Concrete non-degenerate joint non-vacuity witnesses for MatchKAT, `dup`-free NetKAT, LBA
  acceptance/rejection (`LBA.lean`), and the equivalence decision problems.

## Main results

* `Papers.«arxiv-2102.07374».dupFreeNetKATEquiv_pspaceHard`: `PSPACE`-hardness of `dup`-free
  binary NetKAT equivalence.
* `Papers.«arxiv-2102.07374».matchKATEquiv_pspaceHard`: `PSPACE`-hardness of MatchKAT equivalence.
* `Papers.«arxiv-2102.07374».matchKAT_equiv_pspaceComplete`: Theorem 14 (`main.tex:808-811`).
* `Papers.«arxiv-2102.07374».dupFreeNetKAT_equiv_pspaceComplete`: Corollary 15
  (`main.tex:827-829`).
-/

public section

namespace Papers.arxiv_2102_07374

open _root_.Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.NCL

/-! ### List Combinators and Token Formulas -/

private def RawNetKATTest.mulList : List RawNetKATTest → RawNetKATTest
  | [] => .one
  | a :: l => .mul a (mulList l)

private theorem RawNetKATTest.mulList_tokens (l : List RawNetKATTest) :
    (RawNetKATTest.mulList l).tokens =
      (l.flatMap fun a => (5, 0) :: a.tokens) ++ [(1, 0)] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [mulList, RawNetKATTest.tokens_mul, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

private theorem RawNetKATTest.mulList_wellFormed {n : ℕ} {l : List RawNetKATTest}
    (h : ∀ a ∈ l, a.WellFormed n) : (RawNetKATTest.mulList l).WellFormed n := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)⟩

private theorem RawNetKATTest.evalNetKATTest_mulList (n : ℕ) (l : List RawNetKATTest)
    (π : Packet n) :
    evalNetKATTest ((RawNetKATTest.mulList l).toNetKATTest n) π ↔
      ∀ a ∈ l, evalNetKATTest (a.toNetKATTest n) π := by
  induction l with
  | nil => simp [mulList]
  | cons a l ih =>
    simp [mulList, ih]

private def RawDupFreeNetKAT.mulList : List RawDupFreeNetKAT → RawDupFreeNetKAT
  | [] => .test .one
  | p :: ps => .mul p (mulList ps)

private theorem RawDupFreeNetKAT.mulList_tokens (l : List RawDupFreeNetKAT) :
    (RawDupFreeNetKAT.mulList l).tokens =
      (l.flatMap fun p => (11, 0) :: p.tokens) ++ [(7, 0), (1, 0)] := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [mulList, RawDupFreeNetKAT.tokens_mul, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

private theorem RawDupFreeNetKAT.mulList_wellFormed {n : ℕ} {l : List RawDupFreeNetKAT}
    (h : ∀ p ∈ l, p.WellFormed n) : (RawDupFreeNetKAT.mulList l).WellFormed n := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem p hq)⟩

private def RawDupFreeNetKAT.addList : List RawDupFreeNetKAT → RawDupFreeNetKAT
  | [] => .test .zero
  | p :: ps => .add p (addList ps)

private theorem RawDupFreeNetKAT.addList_tokens (l : List RawDupFreeNetKAT) :
    (RawDupFreeNetKAT.addList l).tokens =
      (l.flatMap fun p => (10, 0) :: p.tokens) ++ [(7, 0), (0, 0)] := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [addList, RawDupFreeNetKAT.tokens_add, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

private theorem RawDupFreeNetKAT.addList_wellFormed {n : ℕ} {l : List RawDupFreeNetKAT}
    (h : ∀ p ∈ l, p.WellFormed n) : (RawDupFreeNetKAT.addList l).WellFormed n := by
  induction l with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem p hq)⟩

private theorem RawDupFreeNetKAT.rel_addList (n : ℕ) (l : List RawDupFreeNetKAT)
    (π π' : Packet n) :
    MatchKAT.rel n ((RawDupFreeNetKAT.addList l).toMatchKAT n) π π' ↔
      ∃ p ∈ l, MatchKAT.rel n (p.toMatchKAT n) π π' := by
  induction l with
  | nil =>
    simp [addList, MatchKAT.rel_test]
  | cons p ps ih =>
    simp only [addList, RawDupFreeNetKAT.toMatchKAT_add, MatchKAT.rel_add, ih, List.mem_cons,
      exists_eq_or_imp]

/-! ### Reducing `AndOrNCLᶜ` to `DupFreeNetKATEquivProblem` -/

private def defaultWP : WeightedPort ℕ := ⟨⟨0, false⟩, 0⟩

private def portTest (p : Port ℕ) : RawNetKATTest := .eq p.edge p.dir

private def vertexTest (v : Vertex ℕ) : RawNetKATTest :=
  let ws := v.ports.map WeightedPort.weight
  let p0 := (v.ports.headD defaultWP).port
  let p1 := (v.ports.tail.headD defaultWP).port
  let p2 := (v.ports.tail.tail.headD defaultWP).port
  if ws == [1, 1, 2] then .add (portTest p2) (.mul (portTest p0) (portTest p1))
  else if ws == [1, 2, 1] then .add (portTest p1) (.mul (portTest p0) (portTest p2))
  else if ws == [2, 1, 1] then .add (portTest p0) (.mul (portTest p1) (portTest p2))
  else .add (portTest p0) (.add (portTest p1) (portTest p2))

private theorem vertexTest_wellFormed {n : ℕ} {v : Vertex ℕ}
    (hv : v.checkAndOr = true) (hb : ∀ p ∈ v.ports, p.port.edge < n) :
    (vertexTest v).WellFormed n := by
  have hshape : v.ports.length = 3 := ((Vertex.checkAndOr_eq_true_iff v).mp hv).shape.1
  rcases v with ⟨ps, m⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hshape
  have ha : a.port.edge < n := hb a (by simp)
  have hb' : b.port.edge < n := hb b (by simp)
  have hc : c.port.edge < n := hb c (by simp)
  unfold vertexTest portTest
  dsimp only [List.headD, List.tail]
  split_ifs <;> simp [RawNetKATTest.wellFormed_add_iff, RawNetKATTest.wellFormed_mul_iff,
    RawNetKATTest.wellFormed_eq_iff, ha, hb', hc]

private theorem evalNetKATTest_vertexTest {n : ℕ} {v : Vertex ℕ}
    (hv : v.checkAndOr = true) (hb : ∀ p ∈ v.ports, p.port.edge < n)
    (π : Packet n) :
    evalNetKATTest ((vertexTest v).toNetKATTest n) π ↔
      v.Sat (fun e => if h : e < n then π ⟨e, h⟩ else false) := by
  simp only [Vertex.checkAndOr, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases v with ⟨ps, m⟩
  rcases hv with ⟨hm, hw⟩
  dsimp only at hm hw
  subst hm
  have hlen : ps.length = 3 := by
    rcases hw with h | h | h | h <;> simpa using congrArg List.length h
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  have ha : a.port.edge < n := hb a (by simp)
  have hb' : b.port.edge < n := hb b (by simp)
  have hc : c.port.edge < n := hb c (by simp)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
  rcases hw with ⟨w0, w1, w2⟩ | ⟨w0, w1, w2⟩ | ⟨w0, w1, w2⟩ | ⟨w0, w1, w2⟩
  · have hsat : (Vertex.mk [a, b, c] 2).Sat (fun e => if h : e < n then π ⟨e, h⟩ else false) ↔
        c.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∨
        (a.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∧
         b.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false)) := by
      have hv_eq : Vertex.mk [a, b, c] 2 = Vertex.and a.port b.port c.port := by
        rcases a with ⟨pa, wa⟩; rcases b with ⟨pb, wb⟩; rcases c with ⟨pc, wc⟩
        dsimp only at w0 w1 w2; subst w0 w1 w2; rfl
      rw [hv_eq, Vertex.sat_and]
    rw [hsat]
    simp [vertexTest, portTest, w0, w1, w2, Port.In, ha, hb', hc]
  · have hsat : (Vertex.mk [a, b, c] 2).Sat (fun e => if h : e < n then π ⟨e, h⟩ else false) ↔
        b.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∨
        (a.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∧
         c.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false)) := by
      have hp : [a, b, c].Perm (Vertex.and a.port c.port b.port).ports := by
        rcases a with ⟨pa, wa⟩; rcases b with ⟨pb, wb⟩; rcases c with ⟨pc, wc⟩
        dsimp only at w0 w1 w2; subst w0 w1 w2
        exact List.Perm.cons _ (List.Perm.swap _ _ [])
      rw [Vertex.sat_iff_of_perm (v := Vertex.mk [a, b, c] 2) (w := Vertex.and a.port c.port b.port)
        hp rfl, Vertex.sat_and]
    rw [hsat]
    simp [vertexTest, portTest, w0, w1, w2, Port.In, ha, hb', hc]
  · have hsat : (Vertex.mk [a, b, c] 2).Sat (fun e => if h : e < n then π ⟨e, h⟩ else false) ↔
        a.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∨
        (b.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∧
         c.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false)) := by
      have hp : [a, b, c].Perm (Vertex.and b.port c.port a.port).ports := by
        rcases a with ⟨pa, wa⟩; rcases b with ⟨pb, wb⟩; rcases c with ⟨pc, wc⟩
        dsimp only at w0 w1 w2; subst w0 w1 w2
        exact (List.Perm.swap _ _ [_]).trans (List.Perm.cons _ (List.Perm.swap _ _ []))
      rw [Vertex.sat_iff_of_perm (v := Vertex.mk [a, b, c] 2) (w := Vertex.and b.port c.port a.port)
        hp rfl, Vertex.sat_and]
    rw [hsat]
    simp [vertexTest, portTest, w0, w1, w2, Port.In, ha, hb', hc]
  · have hsat : (Vertex.mk [a, b, c] 2).Sat (fun e => if h : e < n then π ⟨e, h⟩ else false) ↔
        a.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∨
        b.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) ∨
        c.port.In (fun e => if h : e < n then π ⟨e, h⟩ else false) := by
      have hv_eq : Vertex.mk [a, b, c] 2 = Vertex.or a.port b.port c.port := by
        rcases a with ⟨pa, wa⟩; rcases b with ⟨pb, wb⟩; rcases c with ⟨pc, wc⟩
        dsimp only at w0 w1 w2; subst w0 w1 w2; rfl
      rw [hv_eq, Vertex.sat_or]
    rw [hsat]
    simp [vertexTest, portTest, w0, w1, w2, Port.In, ha, hb', hc]

private def legalTest (g : AndOrGraph) : RawNetKATTest :=
  RawNetKATTest.mulList (g.vertices.map vertexTest)

private def setupTerm (s : List Bool) : RawDupFreeNetKAT :=
  RawDupFreeNetKAT.mulList ((s.zip (List.range s.length)).map fun p => .assign p.2 p.1)

private def flipOne (e : ℕ) : RawDupFreeNetKAT :=
  .add (.mul (.test (.eq e false)) (.assign e true))
    (.mul (.test (.eq e true)) (.assign e false))

private def stepTerm (g : AndOrGraph) (n : ℕ) : RawDupFreeNetKAT :=
  .mul (RawDupFreeNetKAT.addList ((List.range n).map flipOne)) (.test (legalTest g))

private def targetTest (t : List Bool) : RawNetKATTest :=
  RawNetKATTest.mulList ((t.zip (List.range t.length)).map fun p => .eq p.2 p.1)

private def nclPolicy (x : AndOrNCL.Instance) : RawDupFreeNetKAT :=
  .mul (.mul (setupTerm x.initial) (.star (stepTerm x.graph x.initial.length)))
    (.test (targetTest x.target))

private def nclGuard (x : AndOrNCL.Instance) : Bool :=
  x.graph.checkValid &&
    ((decide (x.initial.length = x.graph.edgeCount) &&
      decide (x.target.length = x.graph.edgeCount)) &&
      x.graph.checkLegal x.initial)

private def nclToDupFreeNetKAT (x : AndOrNCL.Instance) : DupFreeNetKATInst :=
  if nclGuard x then
    ⟨x.initial.length, nclPolicy x, .test .zero⟩
  else
    ⟨0, .test .zero, .test .zero⟩

/-! ### Polynomial-Time Computability of `nclToDupFreeNetKAT` -/

private theorem computableInPolyTime_portTok :
    ComputableInPolyTime
      (fun p : Port ℕ => (if p.dir then (3, p.edge) else (2, p.edge) : SyntaxTok))
      (encPort encNat) encSyntaxTok := by
  have hdir : ComputableInPolyTime (fun p : Port ℕ => p.dir) (encPort encNat) encBool := by
    fun_prop
  have hedge : ComputableInPolyTime (fun p : Port ℕ => p.edge) (encPort encNat) encNat := by
    fun_prop
  exact ComputableInPolyTime.ite hdir
    ((ComputableInPolyTime.const 3).prod hedge)
    ((ComputableInPolyTime.const 2).prod hedge)

private theorem computableInPolyTime_vertexTestTokens :
    ComputableInPolyTime (fun v : Vertex ℕ => (vertexTest v).tokens)
      (encVertex encNat) (encList encSyntaxTok) := by
  let encIn := encVertex encNat
  let encWP := encWeightedPort encNat
  have hps : ComputableInPolyTime (fun v : Vertex ℕ => v.ports) encIn (encList encWP) := by
    fun_prop
  have hws : ComputableInPolyTime (fun v : Vertex ℕ => v.ports.map WeightedPort.weight)
      encIn (encList encNat) := by fun_prop
  have htl := (ComputableInPolyTime.tail (encA := encWP) (encL := encList encWP)).comp hps
  have htt := (ComputableInPolyTime.tail (encA := encWP) (encL := encList encWP)).comp htl
  have hw0 := (ComputableInPolyTime.headD (encA := encWP) (encL := encList encWP) defaultWP).comp
    hps
  have hw1 := (ComputableInPolyTime.headD (encA := encWP) (encL := encList encWP) defaultWP).comp
    htl
  have hw2 := (ComputableInPolyTime.headD (encA := encWP) (encL := encList encWP) defaultWP).comp
    htt
  have hp0 : ComputableInPolyTime (fun v : Vertex ℕ => (v.ports.headD defaultWP).port)
      encIn (encPort encNat) := by fun_prop
  have hp1 : ComputableInPolyTime (fun v : Vertex ℕ => (v.ports.tail.headD defaultWP).port)
      encIn (encPort encNat) := by fun_prop
  have hp2 : ComputableInPolyTime (fun v : Vertex ℕ => (v.ports.tail.tail.headD defaultWP).port)
      encIn (encPort encNat) := by fun_prop
  have ht0 := computableInPolyTime_portTok.comp hp0
  have ht1 := computableInPolyTime_portTok.comp hp1
  have ht2 := computableInPolyTime_portTok.comp hp2
  have consT : ∀ {f : Vertex ℕ → SyntaxTok} {g : Vertex ℕ → List SyntaxTok},
      ComputableInPolyTime f encIn encSyntaxTok →
      ComputableInPolyTime g encIn (encList encSyntaxTok) →
      ComputableInPolyTime (fun v : Vertex ℕ => f v :: g v) encIn (encList encSyntaxTok) :=
    fun hf hg => ComputableInPolyTime.cons' hf hg
  have cnil : ComputableInPolyTime (fun _ : Vertex ℕ => ([] : List SyntaxTok))
      encIn (encList encSyntaxTok) := ComputableInPolyTime.const []
  have mk5 := fun {a b c : Vertex ℕ → SyntaxTok}
      (ha : ComputableInPolyTime a encIn encSyntaxTok)
      (hb : ComputableInPolyTime b encIn encSyntaxTok)
      (hc : ComputableInPolyTime c encIn encSyntaxTok)
      (op : SyntaxTok) =>
    consT (ComputableInPolyTime.const (4, 0))
      (consT ha (consT (ComputableInPolyTime.const op) (consT hb (consT hc cnil))))
  have hbr0 := mk5 ht2 ht0 ht1 (5, 0)
  have hbr1 := mk5 ht1 ht0 ht2 (5, 0)
  have hbr2 := mk5 ht0 ht1 ht2 (5, 0)
  have hbr3 := mk5 ht0 ht1 ht2 (4, 0)
  have hite := ComputableInPolyTime.ite
    (ComputableInPolyTime.beq hws (ComputableInPolyTime.const [1, 1, 2])) hbr0
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.beq hws (ComputableInPolyTime.const [1, 2, 1])) hbr1
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.beq hws (ComputableInPolyTime.const [2, 1, 1])) hbr2 hbr3))
  refine hite.of_enc_eq fun v => congrArg (encList encSyntaxTok) ?_
  have hpt : ∀ p : Port ℕ, (portTest p).tokens = [if p.dir then (3, p.edge) else (2, p.edge)] := by
    intro ⟨e, d⟩; cases d <;> rfl
  unfold vertexTest
  dsimp only [Function.comp_apply]
  by_cases c1 : (v.ports.map WeightedPort.weight == [1, 1, 2]) = true
  · simp [c1, hpt]
  by_cases c2 : (v.ports.map WeightedPort.weight == [1, 2, 1]) = true
  · simp [c1, c2, hpt]
  by_cases c3 : (v.ports.map WeightedPort.weight == [2, 1, 1]) = true
  · simp [c1, c2, c3, hpt]
  · simp [c1, c2, c3, hpt]

private theorem computableInPolyTime_nclGuard :
    ComputableInPolyTime nclGuard encAndOrNCL encBool := by
  have hg : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph)
      encAndOrNCL encAndOrGraph := by fun_prop
  have hs : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial)
      encAndOrNCL encBits :=
    (bits_encList_polyTime encBool).2.comp
      (by fun_prop : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial)
        encAndOrNCL (encList encBool))
  have ht : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target)
      encAndOrNCL encBits :=
    (bits_encList_polyTime encBool).2.comp
      (by fun_prop : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target)
        encAndOrNCL (encList encBool))
  have hw : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph.edgeCount)
      encAndOrNCL encNat := by fun_prop
  have hns : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial.length)
      encAndOrNCL encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp hs
  have hnt : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target.length)
      encAndOrNCL encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp ht
  have h1 := (ComputableInPolyTime.unary_to_binary.comp hns).decide_eq' hw
  have h2 := (ComputableInPolyTime.unary_to_binary.comp hnt).decide_eq' hw
  have hv := AndOrGraph.computableInPolyTime_checkValid.comp hg
  have hl := AndOrGraph.computableInPolyTime_checkLegal hg hs
  exact ComputableInPolyTime.bool_and' hv
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) hl)

private theorem computableInPolyTime_flatMap {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encIn : γ ↪ List Bool}
    {f : α → List β} {list : γ → List α}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).flatMap f) encIn (encList encB) :=
  ComputableInPolyTime.flatMapWith (hf.comp (ComputableInPolyTime.snd encBool encA))
    (ComputableInPolyTime.const false) hlist

private theorem computableInPolyTime_nclToDupFreeNetKAT :
    ComputableInPolyTime nclToDupFreeNetKAT encAndOrNCL encDupFreeNetKATInst := by
  let encIn := encAndOrNCL
  let encT := encList encSyntaxTok
  have hg : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph) encIn encAndOrGraph := by
    fun_prop
  have hvs : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.graph.vertices)
      encIn (encList (encVertex encNat)) := by fun_prop
  have hsL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial)
      encIn (encList encBool) := by fun_prop
  have htL : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target)
      encIn (encList encBool) := by fun_prop
  have hn : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.initial.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encList encBool)).comp hsL
  have htn : ComputableInPolyTime (fun x : AndOrNCL.Instance => x.target.length)
      encIn encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encList encBool)).comp htL
  have hlegal : ComputableInPolyTime (fun x : AndOrNCL.Instance => (legalTest x.graph).tokens)
      encIn encT := by
    have hv_step : ComputableInPolyTime
        (fun v : Vertex ℕ => (5, 0) :: (vertexTest v).tokens) (encVertex encNat) encT :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0))
        computableInPolyTime_vertexTestTokens
    have hfm : ComputableInPolyTime
        (fun x : AndOrNCL.Instance =>
          x.graph.vertices.flatMap fun v => (5, 0) :: (vertexTest v).tokens)
        encIn encT := computableInPolyTime_flatMap hv_step hvs
    have happ := (ComputableInPolyTime.listAppend encSyntaxTok).comp
      (hfm.prod (ComputableInPolyTime.const [(1, 0)]))
    refine happ.of_enc_eq fun x => congrArg encT ?_
    simp [legalTest, RawNetKATTest.mulList_tokens, List.flatMap_map]
  have hsetup : ComputableInPolyTime (fun x : AndOrNCL.Instance => (setupTerm x.initial).tokens)
      encIn encT := by
    have hzip : ComputableInPolyTime
        (fun x : AndOrNCL.Instance => x.initial.zip (List.range x.initial.length))
        encIn (encList (encPair encBool encUnary)) :=
      (ComputableInPolyTime.zip encBool encUnary).comp
        (hsL.prod (ComputableInPolyTime.range.comp hn))
    have hitem : ComputableInPolyTime
        (fun p : Bool × ℕ => [(11, 0), (if p.1 then 9 else 8, p.2)])
        (encPair encBool encUnary) encT := by
      have hb := ComputableInPolyTime.fst encBool encUnary
      have hi := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encBool encUnary)
      have htag : ComputableInPolyTime (fun p : Bool × ℕ => if p.1 then 9 else 8)
          (encPair encBool encUnary) encUnary :=
        ComputableInPolyTime.ite hb (ComputableInPolyTime.const 9)
          (ComputableInPolyTime.const 8)
      exact ComputableInPolyTime.cons' (ComputableInPolyTime.const (11, 0))
        (ComputableInPolyTime.cons' (htag.prod hi) (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encSyntaxTok).comp
      ((computableInPolyTime_flatMap hitem hzip).prod
        (ComputableInPolyTime.const [(7, 0), (1, 0)]))
    refine happ.of_enc_eq fun x => congrArg encT ?_
    rw [setupTerm, RawDupFreeNetKAT.mulList_tokens, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro p _
    cases p.1 <;> rfl
  have hstep : ComputableInPolyTime
      (fun x : AndOrNCL.Instance => (stepTerm x.graph x.initial.length).tokens) encIn encT := by
    have hflip : ComputableInPolyTime
        (fun e : ℕ =>
          [(10, 0), (10, 0), (11, 0), (7, 0), (2, e), (9, e), (11, 0), (7, 0), (3, e), (8, e)])
        encUnary encT := by
      have he := ComputableInPolyTime.unary_to_binary
      have c := fun (t : SyntaxTok) => (ComputableInPolyTime.const (encIn := encUnary)
        (encOut := encSyntaxTok) t)
      have mk := fun {f : ℕ → SyntaxTok} {g : ℕ → List SyntaxTok}
          (hf : ComputableInPolyTime f encUnary encSyntaxTok)
          (hg : ComputableInPolyTime g encUnary encT) =>
        ComputableInPolyTime.cons' hf hg
      have t2 := (ComputableInPolyTime.const (encOut := encUnary) 2).prod he
      have t9 := (ComputableInPolyTime.const (encOut := encUnary) 9).prod he
      have t3 := (ComputableInPolyTime.const (encOut := encUnary) 3).prod he
      have t8 := (ComputableInPolyTime.const (encOut := encUnary) 8).prod he
      exact mk (c (10, 0)) (mk (c (10, 0)) (mk (c (11, 0)) (mk (c (7, 0)) (mk t2 (mk t9
        (mk (c (11, 0)) (mk (c (7, 0)) (mk t3 (mk t8 (ComputableInPolyTime.const []))))))))))
    have hflips := computableInPolyTime_flatMap hflip (ComputableInPolyTime.range.comp hn)
    have hadd := (ComputableInPolyTime.listAppend encSyntaxTok).comp
      (hflips.prod (ComputableInPolyTime.const [(7, 0), (0, 0)]))
    have htest := ComputableInPolyTime.cons' (ComputableInPolyTime.const (7, 0)) hlegal
    have hmul := ComputableInPolyTime.cons' (ComputableInPolyTime.const (11, 0))
      ((ComputableInPolyTime.listAppend encSyntaxTok).comp (hadd.prod htest))
    refine hmul.of_enc_eq fun x => congrArg encT ?_
    simp [stepTerm, RawDupFreeNetKAT.addList_tokens, List.flatMap_map, flipOne]
  have htgt : ComputableInPolyTime (fun x : AndOrNCL.Instance => (targetTest x.target).tokens)
      encIn encT := by
    have hzip : ComputableInPolyTime
        (fun x : AndOrNCL.Instance => x.target.zip (List.range x.target.length))
        encIn (encList (encPair encBool encUnary)) :=
      (ComputableInPolyTime.zip encBool encUnary).comp
        (htL.prod (ComputableInPolyTime.range.comp htn))
    have hitem : ComputableInPolyTime
        (fun p : Bool × ℕ => [(5, 0), (if p.1 then 3 else 2, p.2)])
        (encPair encBool encUnary) encT := by
      have hb := ComputableInPolyTime.fst encBool encUnary
      have hi := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encBool encUnary)
      have htag : ComputableInPolyTime (fun p : Bool × ℕ => if p.1 then 3 else 2)
          (encPair encBool encUnary) encUnary :=
        ComputableInPolyTime.ite hb (ComputableInPolyTime.const 3)
          (ComputableInPolyTime.const 2)
      exact ComputableInPolyTime.cons' (ComputableInPolyTime.const (5, 0))
        (ComputableInPolyTime.cons' (htag.prod hi) (ComputableInPolyTime.const []))
    have happ := (ComputableInPolyTime.listAppend encSyntaxTok).comp
      ((computableInPolyTime_flatMap hitem hzip).prod
        (ComputableInPolyTime.const [(1, 0)]))
    refine happ.of_enc_eq fun x => congrArg encT ?_
    rw [targetTest, RawNetKATTest.mulList_tokens, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro p _
    cases p.1 <;> rfl
  have hpol : ComputableInPolyTime (fun x : AndOrNCL.Instance => nclPolicy x)
      encIn encRawDupFreeNetKAT := by
    have hstar := ComputableInPolyTime.cons' (ComputableInPolyTime.const (12, 0)) hstep
    have htest := ComputableInPolyTime.cons' (ComputableInPolyTime.const (7, 0)) htgt
    have h1 := ComputableInPolyTime.cons' (ComputableInPolyTime.const (11, 0))
      ((ComputableInPolyTime.listAppend encSyntaxTok).comp (hsetup.prod hstar))
    have h2 := ComputableInPolyTime.cons' (ComputableInPolyTime.const (11, 0))
      ((ComputableInPolyTime.listAppend encSyntaxTok).comp (h1.prod htest))
    refine h2.of_enc_eq fun x => ?_
    rw [encRawDupFreeNetKAT_apply]
    rfl
  have hgood : ComputableInPolyTime
      (fun x : AndOrNCL.Instance =>
        (⟨x.initial.length, nclPolicy x, .test .zero⟩ : DupFreeNetKATInst))
      encIn encDupFreeNetKATInst :=
    (hn.prod (hpol.prod (ComputableInPolyTime.const (.test .zero : RawDupFreeNetKAT)))).of_enc_eq
      fun _ => rfl
  exact ComputableInPolyTime.ite computableInPolyTime_nclGuard hgood
    (ComputableInPolyTime.const (⟨0, .test .zero, .test .zero⟩ : DupFreeNetKATInst))

/-! ### Correctness of the NCL Reduction -/

private theorem rel_setupTerm (s : List Bool) (π π' : Packet s.length) :
    MatchKAT.rel s.length ((setupTerm s).toMatchKAT s.length) π π' ↔
      π' = fun i => s[i.1] := by
  have haux : ∀ (l : List (Bool × ℕ)) (π σ : Packet s.length),
      (∀ p ∈ l, p.2 < s.length) →
      (l.map Prod.snd).Nodup →
      (MatchKAT.rel s.length
        ((RawDupFreeNetKAT.mulList (l.map fun p => .assign p.2 p.1)).toMatchKAT s.length) π σ ↔
        ∀ i : Fin s.length,
          (∀ b, (b, i.1) ∈ l → σ i = b) ∧ ((∀ b, (b, i.1) ∉ l) → σ i = π i)) := by
    intro l
    induction l with
    | nil =>
      intro π σ _ _
      simp only [List.map_nil, RawDupFreeNetKAT.mulList, RawDupFreeNetKAT.toMatchKAT_test,
        RawNetKATTest.toMatchExpr_one, MatchKAT.rel_test, List.not_mem_nil, false_implies,
        forall_const, not_false_eq_true, true_and]
      simp [funext_iff]
    | cons p ps ih =>
      intro π σ hlt hnodup
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      have hp_lt : p.2 < s.length := hlt p List.mem_cons_self
      have hps_lt : ∀ q ∈ ps, q.2 < s.length := fun q hq => hlt q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, RawDupFreeNetKAT.mulList, RawDupFreeNetKAT.toMatchKAT_mul,
        RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_mul, MatchKAT.rel_assign hp_lt,
        exists_eq_left]
      rw [ih (Function.update π ⟨p.2, hp_lt⟩ p.1) σ hps_lt hnodup.2]
      constructor
      · intro h i
        rcases h i with ⟨hin, hout⟩
        constructor
        · intro b hb
          rcases List.mem_cons.mp hb with heq | hmem
          · have h1 : b = p.1 := (Prod.mk.inj heq).1
            have h2 : i.1 = p.2 := (Prod.mk.inj heq).2
            have hnotin : ∀ b', (b', i.1) ∉ ps := fun b' hm =>
              hnodup.1 ⟨(b', i.1), hm, h2⟩
            have hi_eq : i = ⟨p.2, hp_lt⟩ := Fin.ext h2
            rw [hout hnotin, hi_eq, Function.update_self, h1]
          · exact hin b hmem
        · intro hnot
          have hne : i ≠ ⟨p.2, hp_lt⟩ := fun heq =>
            hnot p.1 (by rw [heq]; exact List.mem_cons_self)
          have hnot' : ∀ b, (b, i.1) ∉ ps := fun b hb => hnot b (List.mem_cons_of_mem p hb)
          rw [hout hnot', Function.update_of_ne hne]
      · intro h i
        rcases h i with ⟨hin, hout⟩
        constructor
        · intro b hb; exact hin b (List.mem_cons_of_mem p hb)
        · intro hnot
          by_cases heq : i = ⟨p.2, hp_lt⟩
          · subst heq
            rw [Function.update_self]
            exact hin p.1 List.mem_cons_self
          · rw [Function.update_of_ne heq]
            apply hout
            intro b hb
            rcases List.mem_cons.mp hb with h1 | h2
            · exact heq (Fin.ext (Prod.mk.inj h1).2)
            · exact hnot b h2
  have hlt : ∀ p ∈ s.zip (List.range s.length), p.2 < s.length := by
    intro p hp
    have := List.of_mem_zip hp
    exact List.mem_range.mp this.2
  have hnodup : ((s.zip (List.range s.length)).map Prod.snd).Nodup := by
    have hmap : (s.zip (List.range s.length)).map Prod.snd = List.range s.length := by
      rw [List.map_snd_zip]
      simp
    rw [hmap]
    exact List.nodup_range
  rw [setupTerm, haux _ π π' hlt hnodup]
  constructor
  · intro h
    funext i
    apply (h i).1
    rw [List.mem_iff_getElem]
    refine ⟨i.1, by simp [i.2], ?_⟩
    simp
  · rintro rfl i
    refine ⟨fun b hb => ?_, fun hnot => ?_⟩
    · rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨k, hk, hget⟩
      simp only [List.length_zip, List.length_range, min_self] at hk
      simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hget
      have hki : k = i.1 := hget.2
      subst hki
      exact hget.1
    · exfalso
      apply hnot s[i.1]
      rw [List.mem_iff_getElem]
      refine ⟨i.1, by simp [i.2], by simp⟩

private theorem evalNetKATTest_targetTest (t : List Bool) (π : Packet t.length) :
    evalNetKATTest ((targetTest t).toNetKATTest t.length) π ↔ π = fun i => t[i.1] := by
  rw [targetTest, RawNetKATTest.evalNetKATTest_mulList]
  constructor
  · intro h
    funext i
    have hmem : RawNetKATTest.eq i.1 t[i.1] ∈
        (t.zip (List.range t.length)).map fun p => RawNetKATTest.eq p.2 p.1 := by
      refine List.mem_map.mpr ⟨(t[i.1], i.1), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i.1, by simp [i.2], by simp⟩
    have := h _ hmem
    simpa [i.2] using this
  · rintro rfl a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, hget⟩
    simp only [List.length_zip, List.length_range, min_self] at hk
    simp only [List.getElem_zip, List.getElem_range] at hget
    subst hget
    simp [hk]

private theorem test_rel_iff {n : ℕ} {b : RawNetKATTest} (hb : b.WellFormed n)
    (π π' : Packet n) :
    MatchKAT.rel n ((RawDupFreeNetKAT.test b).toMatchKAT n) π π' ↔
      π' = π ∧ evalNetKATTest (b.toNetKATTest n) π := by
  rw [RawDupFreeNetKAT.toMatchKAT_test, MatchKAT.rel_test, RawNetKATTest.toMatchExpr_eq_binary hb]
  have hmem := thm_netkat_to_matchkat_binary (n := n) (.test (b.toNetKATTest n))
    (PacketHistory.singleton π)
  have hiff : π ∈ (binaryNetKATTestToMatchExpr n (b.toNetKATTest n)).evalFin n ↔
      evalNetKATTest (b.toNetKATTest n) π := by
    have := Set.ext_iff.mp hmem π
    simp only [binaryNetKATToMatchKAT_test, evalMatchKAT_test, PacketHistory.singleton_head,
      Set.mem_inter_iff, Set.mem_singleton_iff, true_and, mem_hdSet_iff, evalNetKAT_test,
      Set.mem_ofPred_eq] at this
    constructor
    · intro hπ; rcases this.mpr hπ with ⟨_, ⟨rfl, h⟩, _⟩; exact h
    · intro h; exact this.mp ⟨⟨π, []⟩, ⟨rfl, h⟩, rfl⟩
  rw [hiff]

private theorem polyTimeReducible_AndOrNCL_compl_dupFreeNetKAT :
    PolyTimeReducible encAndOrNCL encDupFreeNetKATInst
      Cslib.Complexity.NCL.AndOrNCLᶜ DupFreeNetKATEquivProblem := by
  refine ⟨nclToDupFreeNetKAT, computableInPolyTime_nclToDupFreeNetKAT, fun x => ?_⟩
  unfold nclToDupFreeNetKAT
  by_cases hg : nclGuard x = true
  · simp only [hg, ↓reduceIte]
    simp only [nclGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨hval_b, ⟨hs_len, ht_len⟩, hleg_b⟩
    have hval : x.graph.Valid := (AndOrGraph.checkValid_eq_true_iff x.graph).mp hval_b
    have hleg_init : x.graph.graph.Legal (x.graph.config x.initial) :=
      (AndOrGraph.checkLegal_eq_true_iff x.graph hval.1 x.initial).mp hleg_b
    have hverts_chk : x.graph.checkVertices = true :=
      (AndOrGraph.checkVertices_eq_true_iff x.graph hval.1).mpr hval.2.1
    have hverts_all : ∀ u ∈ x.graph.vertices, u.checkAndOr = true := by
      simpa [AndOrGraph.checkVertices, List.all_eq_true] using hverts_chk
    have hlegal_wf : (legalTest x.graph).WellFormed x.initial.length := by
      apply RawNetKATTest.mulList_wellFormed
      intro a ha
      rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
      exact vertexTest_wellFormed (hverts_all v hv) fun p hp => hs_len.symm ▸ hval.1 v hv p hp
    have hsetup_wf : (setupTerm x.initial).WellFormed x.initial.length := by
      apply RawDupFreeNetKAT.mulList_wellFormed
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact List.mem_range.mp (List.of_mem_zip hq).2
    have hstep_wf : (stepTerm x.graph x.initial.length).WellFormed x.initial.length := by
      refine ⟨RawDupFreeNetKAT.addList_wellFormed fun p hp => ?_, hlegal_wf⟩
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      have he' : e < x.initial.length := List.mem_range.mp he
      exact ⟨⟨he', he'⟩, ⟨he', he'⟩⟩
    have htgt_wf : (targetTest x.target).WellFormed x.initial.length := by
      apply RawNetKATTest.mulList_wellFormed
      intro a ha
      rcases List.mem_map.mp ha with ⟨q, hq, rfl⟩
      have := List.mem_range.mp (List.of_mem_zip hq).2
      rw [RawNetKATTest.wellFormed_eq_iff]; omega
    have hpol_wf : (nclPolicy x).WellFormed x.initial.length := ⟨⟨hsetup_wf, hstep_wf⟩, htgt_wf⟩
    have hzero_wf : (RawDupFreeNetKAT.test .zero).WellFormed x.initial.length := trivial
    have hmem_equiv : (⟨x.initial.length, nclPolicy x, .test .zero⟩ : DupFreeNetKATInst) ∈
        DupFreeNetKATEquivProblem ↔
        ∀ π π' : Packet x.initial.length,
          ¬ MatchKAT.rel x.initial.length ((nclPolicy x).toMatchKAT x.initial.length) π π' := by
      simp only [mem_dupFreeNetKATEquivProblem_iff, hpol_wf, hzero_wf, true_and]
      rw [dupFreeNetKAT_sound_and_complete ((nclPolicy x).toNetKAT_isDupFree _)
          ((RawDupFreeNetKAT.test .zero).toNetKAT_isDupFree _),
        evalNetKAT_dupFree_eq_iff_hdSet ((nclPolicy x).toNetKAT_isDupFree _)
          ((RawDupFreeNetKAT.test .zero).toNetKAT_isDupFree _)]
      have hmk := (nclPolicy x).toMatchKAT_eq_binary hpol_wf
      have hmk0 := (RawDupFreeNetKAT.test .zero).toMatchKAT_eq_binary hzero_wf
      constructor
      · intro hhd π π' hrel
        have heq := hhd (PacketHistory.singleton π)
        rw [thm_netkat_to_matchkat_binary, thm_netkat_to_matchkat_binary, ← hmk, ← hmk0] at heq
        have h0 : π' ∈ evalMatchKAT x.initial.length
            ((RawDupFreeNetKAT.test .zero).toMatchKAT x.initial.length) {π} :=
          heq ▸ hrel
        simp at h0
      · intro hnot h
        rw [thm_netkat_to_matchkat_binary, thm_netkat_to_matchkat_binary, ← hmk, ← hmk0]
        ext π'
        simp only [RawDupFreeNetKAT.toMatchKAT_test, RawNetKATTest.toMatchExpr_zero,
          evalMatchKAT_test, MatchExpr.evalFin_bot, Set.inter_empty, Set.mem_empty_iff_false,
          iff_false]
        exact hnot h.head π'
    rw [hmem_equiv]
    let castPkt : Packet x.initial.length → (Fin x.graph.edgeCount → Bool) :=
      fun π i => π (i.cast hs_len.symm)
    let uncastPkt : (Fin x.graph.edgeCount → Bool) → Packet x.initial.length :=
      fun s i => s (i.cast hs_len)
    have hlegal_iff : ∀ π : Packet x.initial.length,
        evalNetKATTest ((legalTest x.graph).toNetKATTest x.initial.length) π ↔
          x.graph.graph.Legal (castPkt π) := by
      intro π
      rw [legalTest, RawNetKATTest.evalNetKATTest_mulList]
      have hmap_all : (∀ a ∈ x.graph.vertices.map vertexTest,
          evalNetKATTest (a.toNetKATTest x.initial.length) π) ↔
          ∀ v ∈ x.graph.vertices,
            v.Sat (fun e => if h : e < x.initial.length then π ⟨e, h⟩ else false) := by
        constructor
        · intro h v hv
          exact (evalNetKATTest_vertexTest (hverts_all v hv)
            (fun p hp => hs_len.symm ▸ hval.1 v hv p hp) π).mp
            (h _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
        · intro h a ha
          rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
          exact (evalNetKATTest_vertexTest (hverts_all v hv)
            (fun p hp => hs_len.symm ▸ hval.1 v hv p hp) π).mpr (h v hv)
      rw [hmap_all, ← AndOrGraph.config_ofFn x.graph (castPkt π),
        ← AndOrGraph.checkLegal_eq_true_iff x.graph hval.1 (List.ofFn (castPkt π))]
      simp only [AndOrGraph.checkLegal, List.all_eq_true, Vertex.checkSat_eq_true_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      have hfn : (fun e => if h : e < x.initial.length then π ⟨e, h⟩ else false) =
          (fun e => (List.ofFn (castPkt π)).getD e false) := by
        funext e
        by_cases he : e < x.initial.length
        · have he' : e < (List.ofFn (castPkt π)).length := by simp [hs_len.symm, he]
          rw [dite_eq_left he, List.getD_eq_getElem _ _ he', List.getElem_ofFn]
          rfl
        · have he' : (List.ofFn (castPkt π)).length ≤ e := by simp [hs_len.symm]; omega
          rw [dite_eq_right he, List.getD_eq_default _ _ he']
      rw [hfn]
    have hstep_iff : ∀ π σ : Packet x.initial.length,
        MatchKAT.rel x.initial.length ((stepTerm x.graph x.initial.length).toMatchKAT
          x.initial.length) π σ ↔
        (∃ e : Fin x.graph.edgeCount, castPkt σ = reverse (castPkt π) e) ∧
          x.graph.graph.Legal (castPkt σ) := by
      intro π σ
      rw [stepTerm, RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul]
      constructor
      · rintro ⟨τ, hflip, htest⟩
        rw [test_rel_iff hlegal_wf] at htest
        rcases htest with ⟨rfl, hleg⟩
        rw [RawDupFreeNetKAT.rel_addList] at hflip
        rcases hflip with ⟨p, hp, hrel⟩
        rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
        have he_lt : e < x.initial.length := List.mem_range.mp he
        have he_g : e < x.graph.edgeCount := hs_len ▸ he_lt
        refine ⟨⟨⟨e, he_g⟩, ?_⟩, (hlegal_iff σ).mp hleg⟩
        rw [flipOne, RawDupFreeNetKAT.toMatchKAT_add, MatchKAT.rel_add] at hrel
        rcases hrel with h0 | h1
        · rw [RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul] at h0
          rcases h0 with ⟨τ', ht, ha⟩
          rw [test_rel_iff (b := .eq e false) he_lt] at ht
          rcases ht with ⟨hτ', hbit⟩
          rw [hτ'] at ha
          rw [RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_assign he_lt] at ha
          have hbit' : π ⟨e, he_lt⟩ = false := by
            simpa [he_lt] using hbit
          funext j
          rw [ha]
          by_cases hj : j = ⟨e, he_g⟩
          · subst hj; simp [castPkt, reverse, hbit']
          · have hj' : j.cast hs_len.symm ≠ ⟨e, he_lt⟩ := fun h =>
              hj (Fin.ext (by simpa using congrArg Fin.val h))
            simp [castPkt, reverse, hj, Function.update_of_ne hj']
        · rw [RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul] at h1
          rcases h1 with ⟨τ', ht, ha⟩
          rw [test_rel_iff (b := .eq e true) he_lt] at ht
          rcases ht with ⟨hτ', hbit⟩
          rw [hτ'] at ha
          rw [RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_assign he_lt] at ha
          have hbit' : π ⟨e, he_lt⟩ = true := by
            simpa [he_lt] using hbit
          funext j
          rw [ha]
          by_cases hj : j = ⟨e, he_g⟩
          · subst hj; simp [castPkt, reverse, hbit']
          · have hj' : j.cast hs_len.symm ≠ ⟨e, he_lt⟩ := fun h =>
              hj (Fin.ext (by simpa using congrArg Fin.val h))
            simp [castPkt, reverse, hj, Function.update_of_ne hj']
      · rintro ⟨⟨e, hrev⟩, hleg⟩
        refine ⟨σ, ?_, (test_rel_iff hlegal_wf σ σ).mpr ⟨rfl, (hlegal_iff σ).mpr hleg⟩⟩
        rw [RawDupFreeNetKAT.rel_addList]
        have he_lt : e.1 < x.initial.length := hs_len.symm ▸ e.2
        refine ⟨flipOne e.1, List.mem_map.mpr ⟨e.1, List.mem_range.mpr he_lt, rfl⟩, ?_⟩
        have hσ_eq : σ = Function.update π ⟨e.1, he_lt⟩ (!π ⟨e.1, he_lt⟩) := by
          funext j
          have hj := congrFun hrev (j.cast hs_len)
          by_cases hje : j = ⟨e.1, he_lt⟩
          · subst hje
            have hcast1 : (⟨e.1, he_lt⟩ : Fin x.initial.length).cast hs_len = e := Fin.ext rfl
            have hcast2 : e.cast hs_len.symm = ⟨e.1, he_lt⟩ := Fin.ext rfl
            simpa [castPkt, reverse, hcast1, hcast2] using hj
          · have hne : j.cast hs_len ≠ e := fun h =>
              hje (Fin.ext (by simpa using congrArg Fin.val h))
            simpa [castPkt, reverse, hne, Function.update_of_ne hje] using hj
        rw [flipOne, RawDupFreeNetKAT.toMatchKAT_add, MatchKAT.rel_add]
        cases hpi : π ⟨e.1, he_lt⟩
        · left
          rw [RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul]
          refine ⟨π, (test_rel_iff (b := .eq e.1 false) he_lt π π).mpr ⟨rfl, by
            simp [he_lt, hpi]⟩, ?_⟩
          rw [RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_assign he_lt]
          simpa [hpi] using hσ_eq
        · right
          rw [RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul]
          refine ⟨π, (test_rel_iff (b := .eq e.1 true) he_lt π π).mpr ⟨rfl, by
            simp [he_lt, hpi]⟩, ?_⟩
          rw [RawDupFreeNetKAT.toMatchKAT_assign, MatchKAT.rel_assign he_lt]
          simpa [hpi] using hσ_eq
    have hstar_iff : ∀ π σ : Packet x.initial.length,
        x.graph.graph.Legal (castPkt π) →
        (Relation.ReflTransGen
          (MatchKAT.rel x.initial.length ((stepTerm x.graph x.initial.length).toMatchKAT
            x.initial.length)) π σ ↔
        x.graph.graph.Reachable (castPkt π) (castPkt σ)) := by
      intro π σ hlegπ
      constructor
      · intro h
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | head hst _ ih =>
          rcases (hstep_iff _ _).mp hst with ⟨⟨e, hrev⟩, hlegb⟩
          exact .head ⟨hlegπ, hlegb, e, hrev⟩ (ih hlegb)
      · intro h
        have hcast : ∀ s t, x.graph.graph.Reachable s t →
            Relation.ReflTransGen
              (MatchKAT.rel x.initial.length ((stepTerm x.graph x.initial.length).toMatchKAT
                x.initial.length)) (uncastPkt s) (uncastPkt t) := by
          intro s t hst
          induction hst using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | head hstep _ ih =>
            rcases hstep with ⟨_, hlegb, e, hrev⟩
            refine .head ((hstep_iff _ _).mpr ⟨⟨e, ?_⟩, ?_⟩) ih
            · simpa [castPkt, uncastPkt] using hrev
            · simpa [castPkt, uncastPkt] using hlegb
        have := hcast (castPkt π) (castPkt σ) h
        have hu1 : uncastPkt (castPkt π) = π := by funext i; rfl
        have hu2 : uncastPkt (castPkt σ) = σ := by funext i; rfl
        rwa [hu1, hu2] at this
    let π_init : Packet x.initial.length := fun i => x.initial[i.1]
    let π_tgt : Packet x.initial.length := fun i => x.target[i.1]'(by omega)
    have hinit_eq : castPkt π_init = x.graph.config x.initial := by
      funext i
      simp only [castPkt, π_init, AndOrGraph.config]
      rw [List.getD_eq_getElem _ _ (hs_len.symm ▸ i.2)]
      rfl
    have htgt_eq : castPkt π_tgt = x.graph.config x.target := by
      funext i
      simp only [castPkt, π_tgt, AndOrGraph.config]
      rw [List.getD_eq_getElem _ _ (ht_len.symm ▸ i.2)]
      rfl
    have htgt_test_iff : ∀ σ : Packet x.initial.length,
        evalNetKATTest ((targetTest x.target).toNetKATTest x.initial.length) σ ↔ σ = π_tgt := by
      intro σ
      have heq_len : x.initial.length = x.target.length := hs_len.trans ht_len.symm
      rw [targetTest, RawNetKATTest.evalNetKATTest_mulList]
      constructor
      · intro h
        funext i
        have hi_t : i.1 < x.target.length := heq_len ▸ i.2
        have hmem : RawNetKATTest.eq i.1 x.target[i.1] ∈
            (x.target.zip (List.range x.target.length)).map fun p => RawNetKATTest.eq p.2 p.1 := by
          refine List.mem_map.mpr ⟨(x.target[i.1], i.1), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨i.1, by simp [hi_t], by simp⟩
        have := h _ hmem
        simpa [i.2] using this
      · rintro rfl a ha
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        rcases hp with ⟨k, hk, hget⟩
        simp only [List.length_zip, List.length_range, min_self] at hk
        simp only [List.getElem_zip, List.getElem_range] at hget
        subst hget
        have hk' : k < x.initial.length := heq_len.symm ▸ hk
        simp [hk', π_tgt]
    have hpol_rel : ∀ π π' : Packet x.initial.length,
        MatchKAT.rel x.initial.length ((nclPolicy x).toMatchKAT x.initial.length) π π' ↔
          π' = π_tgt ∧ x.graph.graph.Reachable (x.graph.config x.initial)
            (x.graph.config x.target) := by
      intro π π'
      rw [nclPolicy, RawDupFreeNetKAT.toMatchKAT_mul, MatchKAT.rel_mul]
      simp only [test_rel_iff htgt_wf, htgt_test_iff]
      simp only [RawDupFreeNetKAT.toMatchKAT_mul, RawDupFreeNetKAT.toMatchKAT_star,
        MatchKAT.rel_mul, MatchKAT.rel_star, rel_setupTerm, exists_eq_left]
      constructor
      · rintro ⟨σ, hst, rfl, rfl⟩
        exact ⟨rfl, by
          rw [← hinit_eq, ← htgt_eq]
          exact (hstar_iff π_init π_tgt (hinit_eq.symm ▸ hleg_init)).mp hst⟩
      · rintro ⟨rfl, hreach⟩
        refine ⟨π_tgt, ?_, rfl, rfl⟩
        exact (hstar_iff π_init π_tgt (hinit_eq.symm ▸ hleg_init)).mpr
          (by rw [hinit_eq, htgt_eq]; exact hreach)
    simp only [hpol_rel]
    rw [Set.mem_compl_iff, AndOrNCL, Set.mem_ofPred_eq]
    exact ⟨fun hnot π π' hpair => hnot ⟨hval, hs_len, ht_len, hleg_init, hpair.2⟩,
      fun hall ⟨_, _, _, _, hreach⟩ => hall π_init π_tgt ⟨rfl, hreach⟩⟩
  · have hgf : nclGuard x = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have hmem_yes : (⟨0, .test .zero, .test .zero⟩ : DupFreeNetKATInst) ∈
        DupFreeNetKATEquivProblem := ⟨trivial, trivial, NetKATEquiv.refl _⟩
    have hnot_ncl : x ∉ Cslib.Complexity.NCL.AndOrNCL := by
      rintro ⟨hval, hs, ht, hleg, _⟩
      have : nclGuard x = true := by
        simp [nclGuard, (AndOrGraph.checkValid_eq_true_iff x.graph).mpr hval, hs, ht,
          (AndOrGraph.checkLegal_eq_true_iff x.graph hval.1 x.initial).mpr hleg]
      exact hg this
    exact ⟨fun _ => hmem_yes, fun _ => hnot_ncl⟩

/-! ### Theorem 14 and Corollary 15 (`main.tex:808-832`) -/

/-- `AndOrNCLᶜ` is `PSPACE`-hard because `PSPACE` is closed under complement. -/
private theorem AndOrNCL_compl_pspaceHard :
    PSPACEHard encAndOrNCL Cslib.Complexity.NCL.AndOrNCLᶜ :=
  PolyTimeHard.compl (fun _ _ hA => compl_mem_PSPACE hA)
    Cslib.Complexity.NCL.AndOrNCL_pspaceHard

/-- Equivalence of `dup`-free binary NetKAT expressions is `PSPACE`-hard (`main.tex:827-829`). -/
theorem dupFreeNetKATEquiv_pspaceHard :
    PSPACEHard encDupFreeNetKATInst DupFreeNetKATEquivProblem :=
  AndOrNCL_compl_pspaceHard.trans polyTimeReducible_AndOrNCL_compl_dupFreeNetKAT

/-- Equivalence of MatchKAT expressions is `PSPACE`-hard (`main.tex:808-811`). -/
theorem matchKATEquiv_pspaceHard :
    PSPACEHard encMatchKATInst MatchKATEquivProblem :=
  dupFreeNetKATEquiv_pspaceHard.trans polyTimeReducible_dupFreeNetKAT_matchKAT

/-- **Theorem 14** (`main.tex:808-811`): Deciding equivalence of MatchKAT expressions is
`PSPACE`-complete. -/
theorem matchKAT_equiv_pspaceComplete :
    PSPACEComplete encMatchKATInst MatchKATEquivProblem :=
  ⟨matchKATEquiv_mem_PSPACE, matchKATEquiv_pspaceHard⟩

/-- **Corollary 15** (`main.tex:827-829`): Deciding equivalence of `dup`-free binary NetKAT
expressions is `PSPACE`-complete. -/
theorem dupFreeNetKAT_equiv_pspaceComplete :
    PSPACEComplete encDupFreeNetKATInst DupFreeNetKATEquivProblem :=
  ⟨dupFreeNetKATEquiv_mem_PSPACE, dupFreeNetKATEquiv_pspaceHard⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate positive witness for `MatchKATEquivProblem` at width `n = 2`, involving
Kleene star, bit assignment, bit-string concatenation, intersection, and complementation. -/
theorem witness_matchKATEquiv_yes :
    let e₁ : MatchKAT :=
      .mul (.test (.concat (.bit false) .any))
        (.star (.mul (.assign 0 true) (.test (.compl (.concat (.bit false) .any)))))
    let e₂ : MatchKAT :=
      .add (.test (.concat (.bit false) .any))
        (.mul (.test (.concat (.bit false) .any)) (.assign 0 true))
    (⟨2, e₁, e₂⟩ : MatchKATInst) ∈ MatchKATEquivProblem := by
  intro e₁ e₂
  have hwf₁ : e₁.WellFormed 2 := by
    simp [e₁, MatchKAT.wellFormed_mul_iff, MatchKAT.wellFormed_star_iff,
      MatchKAT.wellFormed_test_iff, MatchKAT.wellFormed_assign_iff, MatchExpr.wellFormed_compl_iff,
      MatchExpr.wellFormed_concat_iff, MatchExpr.wellFormed_bit, MatchExpr.wellFormed_any]
  have hwf₂ : e₂.WellFormed 2 := by
    simp [e₂, MatchKAT.wellFormed_add_iff, MatchKAT.wellFormed_mul_iff,
      MatchKAT.wellFormed_test_iff, MatchKAT.wellFormed_assign_iff, MatchExpr.wellFormed_concat_iff,
      MatchExpr.wellFormed_bit, MatchExpr.wellFormed_any]
  refine ⟨hwf₁, hwf₂, (thm_soundness_and_completeness hwf₁ hwf₂).mpr ?_⟩
  rw [evalMatchKAT_eq_iff_rel_eq]
  funext π π'
  apply propext
  have htest0 : ∀ σ : Packet 2,
      σ ∈ (MatchExpr.concat (.bit false) .any).evalFin 2 ↔ σ 0 = false := by
    intro σ
    simp only [MatchExpr.mem_evalFin, MatchExpr.eval_concat, MatchExpr.eval_bit, MatchExpr.eval_any,
      Set.mem_ofPred_eq, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero]
    constructor
    · rintro ⟨w₁, w₂, h1, _, hcat⟩
      rcases h1 with rfl
      have := congrArg List.head? hcat
      simpa using this.symm
    · intro h0
      exact ⟨[false], [σ 1], rfl, by cases σ 1 <;> simp, by simp [h0]⟩
  have htest1 : ∀ σ : Packet 2,
      σ ∈ (MatchExpr.compl (.concat (.bit false) .any)).evalFin 2 ↔ σ 0 = true := by
    intro σ
    rw [MatchExpr.mem_evalFin, MatchExpr.eval_compl, Set.mem_sdiff]
    have hnot := htest0 σ
    rw [MatchExpr.mem_evalFin] at hnot
    rw [hnot]
    simp only [Set.mem_ofPred_eq, List.length_ofFn, MatchExpr.width_concat, MatchExpr.width_bit,
      MatchExpr.width_any, true_and]
    cases σ 0 <;> simp
  have hstep : ∀ σ τ : Packet 2,
      MatchKAT.rel 2 (.mul (.assign 0 true) (.test (.compl (.concat (.bit false) .any)))) σ τ ↔
        τ = Function.update σ 0 true := by
    intro σ τ
    simp only [MatchKAT.rel_mul, MatchKAT.rel_assign (show 0 < 2 by omega), exists_eq_left,
      MatchKAT.rel_test, htest1, Fin.isValue]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; exact ⟨rfl, by simp⟩
  simp only [e₁, e₂, MatchKAT.rel_mul, MatchKAT.rel_add, MatchKAT.rel_star, MatchKAT.rel_test,
    MatchKAT.rel_assign (show 0 < 2 by omega), htest0, Fin.isValue]
  constructor
  · rintro ⟨σ, ⟨hσ, hπ0⟩, hrt⟩
    subst hσ
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inl ⟨rfl, hπ0⟩
    | @head _ b h1 hrest =>
      have hb : b = Function.update σ 0 true := (hstep σ b).mp h1
      have hfix : ∀ ρ τ,
          Relation.ReflTransGen
            (MatchKAT.rel 2 (.mul (.assign 0 true)
              (.test (.compl (.concat (.bit false) .any))))) ρ τ →
          ρ = Function.update σ 0 true → τ = Function.update σ 0 true := by
        intro ρ τ hτ
        induction hτ using Relation.ReflTransGen.head_induction_on with
        | refl => intro h; exact h
        | head hs _ ih =>
          intro hρ
          subst hρ
          have hs' := (hstep _ _).mp hs
          have hupd : Function.update (Function.update σ 0 true) 0 true =
              Function.update σ 0 true := by funext i; by_cases h : i = 0 <;> simp [h]
          exact ih (hs'.trans hupd)
      exact .inr ⟨σ, ⟨rfl, hπ0⟩, hfix _ π' (hb ▸ hrest) rfl⟩
  · rintro (⟨hπ, hπ0⟩ | ⟨σ, ⟨hσ, hπ0⟩, hπ'⟩)
    · exact ⟨π, ⟨rfl, hπ0⟩, hπ ▸ .refl⟩
    · exact ⟨σ, ⟨hσ, hπ0⟩, hπ' ▸ .single ((hstep σ _).mpr rfl)⟩

/-- Non-degenerate negative witness for `MatchKATEquivProblem` at width `n = 2`. -/
theorem witness_matchKATEquiv_no :
    (⟨2, .assign 0 true, .assign 1 true⟩ : MatchKATInst) ∉ MatchKATEquivProblem := by
  rintro ⟨_, _, hmk⟩
  have hsound := congrFun (MatchKATEquiv.sound hmk) {fun _ => false}
  have hmem : Function.update (fun _ : Fin 2 => false) 0 true ∈
      evalMatchKAT 2 (.assign 0 true) {fun _ => false} := by
    simp
  rw [hsound] at hmem
  simp only [evalMatchKAT_assign, show 1 < 2 by omega, ↓reduceDIte, Set.image_singleton,
    Set.mem_singleton_iff] at hmem
  have h0 := congrFun hmem 0
  simp at h0

/-- Concrete non-degenerate accepting 3-state LBA witness inhabiting
`lba_accepts_iff_not_equiv_bot`. -/
theorem witness_lba_accepts :
    let M : LBA :=
      { numStates := 3
        start := 0
        accept := 1
        reject := 2
        trans := fun q sym =>
          if q = 0 then match sym with | .bit _ => [(1, .bit true, .R)] | _ => [] else []
        endMarker_left := by intro q q' sym d h; split_ifs at h <;> simp at h
        endMarker_right := by intro q q' sym d h; split_ifs at h <;> simp at h
        no_markers_interior := by
          intro q b q' sym d h; split_ifs at h
          · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact ⟨true, h.2.1⟩
          · simp at h
        accept_halting := fun _ => rfl
        reject_halting := fun _ => rfl }
    M.Accepts [true, false] ∧
      ¬ MatchKATEquiv (lbaWidth M 2) (lbaExpr M [true, false]) (.bot (lbaWidth M 2)) := by
  intro M
  have hacc : M.Accepts [true, false] := by
    let c₀ := M.initConfig [true, false]
    have hread : c₀.read = .bit true := by
      have hr := c₀.read_eq_bit_of_pos (by simp [c₀]) (by simp [c₀])
      simpa [c₀] using hr
    let c₁ : LBAConfig M 2 :=
      ⟨1, LBA.moveHead c₀.head .R, Function.update c₀.tape 0 true⟩
    refine ⟨c₁, Relation.ReflTransGen.single ?_, rfl⟩
    refine ⟨1, .bit true, .R, ?_, rfl, rfl, ?_⟩
    · rw [hread]; simp [M]
    · simp [c₀, c₁]
  exact ⟨hacc, (lba_accepts_iff_not_equiv_bot M [true, false]).mp hacc⟩

/-- Concrete non-degenerate rejecting 3-state LBA witness inhabiting
`lba_accepts_iff_not_equiv_bot`. -/
theorem witness_lba_rejects :
    let M : LBA :=
      { numStates := 3
        start := 0
        accept := 1
        reject := 2
        trans := fun _ _ => []
        endMarker_left := by intro _ _ _ _ h; simp at h
        endMarker_right := by intro _ _ _ _ h; simp at h
        no_markers_interior := by intro _ _ _ _ _ h; simp at h
        accept_halting := fun _ => rfl
        reject_halting := fun _ => rfl }
    ¬ M.Accepts [true, false] ∧
      MatchKATEquiv (lbaWidth M 2) (lbaExpr M [true, false]) (.bot (lbaWidth M 2)) := by
  intro M
  have hrej : ¬ M.Accepts [true, false] := by
    rintro ⟨c, hrt, hc⟩
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => simp [M] at hc
    | head hst _ => rcases hst with ⟨_, _, _, ht, _⟩; simp [M] at ht
  have heq : MatchKATEquiv (lbaWidth M 2) (lbaExpr M [true, false]) (.bot (lbaWidth M 2)) := by
    by_contra hne
    exact hrej ((lba_accepts_iff_not_equiv_bot M [true, false]).mpr hne)
  exact ⟨hrej, heq⟩

end Papers.arxiv_2102_07374
