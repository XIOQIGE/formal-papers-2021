module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Fleming, Mika Göös, Russell
   Impagliazzo, Toniann Pitassi, Robert Robere, Li-Yang Tan, Avi Wigderson, "On the Power and
   Limitations of Branch and Cut", arXiv:2102.05019, https://arxiv.org/abs/2102.05019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2102_05019.ExpanderDepthLB
import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random `k`-XOR and `k`-CNF Semantic Cutting Planes Depth Lower Bounds

This module formalizes the random formula distributions and **Theorem `thm:randomLB`**
(`Applications.tex:16-46`): for every `k ≥ 6`, there exists a linear clause density `m = C * n`
such that both a random `k`-XOR formula `F ~ XOR(m, n, k)` and a random `k`-CNF formula
`F ~ F(m, n, k)` are unsatisfiable and require Semantic Cutting Planes (`sCP`) refutation depth
`Ω(n)` with probability tending to `1` as `n → ∞`.

## Main definitions

* `KXOREq`, `KClause`, `randKXOR`, `randKCNF`: uniform independent models `XOR(m, n, k)` and
  `F(m, n, k)` built via `Cslib.Probability.PMF.pi`.
* `xorSampleToParitySystem`, `xorSampleCNF`, `kCNFSampleToCNF`, `kClauseToKXOR`: conversions to
  parity systems and CNFs and the exact `2^(k-1)`-to-1 coupling from `k`-clauses to `k`-XOR
  equations.

## Main results

* `randKCNF_map_eq_randKXOR`: exact pushforward of `randKCNF` under `kClauseToKXOR` equals
  `randKXOR`.
* `random_kXOR_boundaryExpander_whp`: random `k`-XOR (`k ≥ 6`, `m = C * n`) is an
  `(n / D, 3/5 + 3)`-boundary expander with probability tending to `1`.
* `random_kXOR_scpDepth_lb_whp`: **Theorem `thm:randomLB`, Part 1**.
* `random_kCNF_scpDepth_lb_whp`: **Theorem `thm:randomLB`, Part 2**.
-/

public section

namespace Papers.arxiv_2102_05019

open Cslib Cslib.Logic.PL Cslib.Probability Finset

/-! ### Random `k`-XOR and `k`-CNF Models -/

/-- A `k`-XOR equation over `Fin n`: a `k`-element variable subset and a parity bit. -/
abbrev KXOREq (n k : ℕ) : Type :=
  { S : Finset (Fin n) // S.card = k } × Bool

/-- A `k`-clause over `Fin n`: a `k`-element variable subset and a polarity for each variable in
increasing index order. -/
abbrev KClause (n k : ℕ) : Type :=
  { S : Finset (Fin n) // S.card = k } × (Fin k → Bool)

/-- Convert a `KXOREq` to a `ParityEquation`. -/
@[expose] def KXOREq.toParityEq {n k : ℕ} (e : KXOREq n k) : ParityEquation (Fin n) :=
  ⟨e.1.1, e.2⟩

/-- Convert a sample of `m` `k`-XOR equations to a `ParitySystem`. -/
@[expose] def xorSampleToParitySystem {n m k : ℕ} (ω : Fin m → KXOREq n k) :
    ParitySystem (Fin n) :=
  List.ofFn fun i => (ω i).toParityEq

theorem mem_xorSampleToParitySystem_iff {n m k : ℕ} {ω : Fin m → KXOREq n k}
    {e : ParityEquation (Fin n)} :
    e ∈ xorSampleToParitySystem ω ↔ ∃ i : Fin m, (ω i).toParityEq = e :=
  List.mem_ofFn

/-- The clausal encoding of a sampled `k`-XOR system. -/
@[expose] noncomputable def xorSampleCNF {n m k : ℕ} (ω : Fin m → KXOREq n k) : CNF (Fin n) :=
  paritySystemCNF (xorSampleToParitySystem ω)

theorem mem_xorSampleCNF_iff {n m k : ℕ} {ω : Fin m → KXOREq n k} {c : Clause (Fin n)} :
    c ∈ xorSampleCNF ω ↔ ∃ i : Fin m, c ∈ CNF.parityOnEq (ω i).1.1 (ω i).2 := by
  rw [xorSampleCNF, mem_paritySystemCNF_iff]
  constructor
  · rintro ⟨e, he, hc⟩
    obtain ⟨i, rfl⟩ := mem_xorSampleToParitySystem_iff.1 he
    exact ⟨i, hc⟩
  · rintro ⟨i, hc⟩
    exact ⟨(ω i).toParityEq, mem_xorSampleToParitySystem_iff.2 ⟨i, rfl⟩, hc⟩

/-- Convert a `KClause` to a `Clause (Fin n)` using the canonical order embedding of its `k`-set. -/
@[expose] def KClause.toClause {n k : ℕ} (c : KClause n k) : Clause (Fin n) :=
  List.ofFn fun i : Fin k => (c.1.1.orderEmbOfFin c.1.2 i, c.2 i)

/-- Convert a sample of `m` `k`-clauses to a `CNF (Fin n)`. -/
@[expose] def kCNFSampleToCNF {n m k : ℕ} (ω : Fin m → KClause n k) : CNF (Fin n) :=
  List.ofFn fun i => (ω i).toClause

/-- Canonical `k`-element subset `{0, ..., k - 1} ⊆ Fin n` witnessing nonemptiness when `k ≤ n`. -/
@[expose] def defaultKSubset {n k : ℕ} (hk : k ≤ n) : { S : Finset (Fin n) // S.card = k } :=
  ⟨Finset.univ.filter fun j : Fin n => j.val < k, by
    have h : (Finset.univ.filter fun j : Fin n => j.val < k) =
        (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [h, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
      Finset.card_univ, Fintype.card_fin]⟩

/-- The distribution `XOR(m, n, k)` of `m` independent uniformly random `k`-XOR equations on `n`
variables (`Applications.tex:19`). -/
@[expose] noncomputable def randKXOR (n m k : ℕ) (hk : k ≤ n) : PMF (Fin m → KXOREq n k) :=
  Cslib.Probability.PMF.pi fun _ : Fin m =>
    @PMF.uniformOfFintype (KXOREq n k) _ ⟨(defaultKSubset hk, false)⟩

/-- The distribution `F(m, n, k)` of `m` independent uniformly random `k`-clauses on `n` variables
(`Applications.tex:18`). -/
@[expose] noncomputable def randKCNF (n m k : ℕ) (hk : k ≤ n) : PMF (Fin m → KClause n k) :=
  Cslib.Probability.PMF.pi fun _ : Fin m =>
    @PMF.uniformOfFintype (KClause n k) _ ⟨(defaultKSubset hk, fun _ => false)⟩

/-- The unique `k`-XOR equation whose clausal encoding contains a given `k`-clause
(`Applications.tex:37-40`). -/
@[expose] def kClauseToKXOR {n k : ℕ} (c : KClause n k) : KXOREq n k :=
  (c.1, !(parityOn Finset.univ fun i : Fin k => !(c.2 i)))

/-! ### Exact Coupling Between `randKCNF` and `randKXOR` -/

private theorem parityOn_orderEmb {n k : ℕ} (S : { S : Finset (Fin n) // S.card = k })
    (f : Fin n → Bool) :
    parityOn S.1 f = parityOn Finset.univ (fun i : Fin k => f (S.1.orderEmbOfFin S.2 i)) := by
  simp only [parityOn]
  congr 2
  have hbij : Finset.filter (fun v => f v = true) S.1 =
      (Finset.filter (fun i : Fin k => f (S.1.orderEmbOfFin S.2 i) = true) Finset.univ).image
        (S.1.orderEmbOfFin S.2) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvS, hfv⟩
      have hmem : v ∈ Set.range (S.1.orderEmbOfFin S.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hvS
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, hfv, rfl⟩
    · rintro ⟨i, hfi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S.1 S.2 i, hfi⟩
  rw [hbij, Finset.card_image_of_injective _ (S.1.orderEmbOfFin S.2).injective]

/-- Every `k`-clause `c` has the exact same literal finset (hence identical `toIneq` and Boolean
semantics) as one of the clauses in `CNF.parityOnEq (kClauseToKXOR c).1.1 (kClauseToKXOR c).2`. -/
theorem exists_mem_parityOnEq_toFinset_eq {n k : ℕ} (c : KClause n k) :
    ∃ c' ∈ CNF.parityOnEq (kClauseToKXOR c).1.1 (kClauseToKXOR c).2,
      c'.toFinset = c.toClause.toFinset := by
  classical
  let e := c.1.1.orderEmbOfFin c.1.2
  let A : Finset (Fin n) := (Finset.univ.filter fun i : Fin k => !(c.2 i) = true).image e
  have hAsub : A ⊆ c.1.1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.orderEmbOfFin_mem c.1.1 c.1.2 i
  have hAeval : ∀ i : Fin k, decide (e i ∈ A) = !(c.2 i) := by
    intro i
    have hiff : e i ∈ A ↔ !(c.2 i) = true := by
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj, hjeq⟩ => e.injective hjeq ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    cases h : c.2 i <;> simp [hiff, h]
  have hparA : parityOn c.1.1 (fun v => decide (v ∈ A)) ≠ (kClauseToKXOR c).2 := by
    rw [parityOn_orderEmb c.1]
    have hcongr : parityOn Finset.univ (fun i : Fin k => decide (e i ∈ A)) =
        parityOn Finset.univ (fun i : Fin k => !(c.2 i)) :=
      parityOn_congr fun i _ => hAeval i
    rw [hcongr, kClauseToKXOR]
    cases h : parityOn Finset.univ (fun i : Fin k => !(c.2 i)) <;> simp
  refine ⟨Clause.exclude c.1.1 (fun v => decide (v ∈ A)), ?_, ?_⟩
  · rw [CNF.parityOnEq, List.mem_map]
    exact ⟨A, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAsub, hparA⟩), rfl⟩
  · ext l
    simp only [List.mem_toFinset, Clause.mem_exclude, KClause.toClause, List.mem_ofFn]
    constructor
    · rintro ⟨hl1, hl2⟩
      have hmem : l.1 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hl1
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i, Prod.ext hi ?_⟩
      rw [hl2, ← hi, hAeval i, Bool.not_not]
    · rintro ⟨i, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem c.1.1 c.1.2 i, by rw [hAeval i, Bool.not_not]⟩

private theorem eval_eq_of_toFinset_eq {ι : Type*} [DecidableEq ι] {c₁ c₂ : Clause ι}
    (h : c₁.toFinset = c₂.toFinset) (σ : ι → Bool) : c₁.eval σ = c₂.eval σ := by
  have hiff : c₁.eval σ = true ↔ c₂.eval σ = true := by
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor <;> rintro ⟨l, hl, hsat⟩
    · exact ⟨l, List.mem_toFinset.1 (h ▸ List.mem_toFinset.2 hl), hsat⟩
    · exact ⟨l, List.mem_toFinset.1 (h.symm ▸ List.mem_toFinset.2 hl), hsat⟩
  cases h1 : c₁.eval σ <;> cases h2 : c₂.eval σ <;> simp_all

/-- If every clause of `φ₁` has a semantically identical counterpart in `φ₂`, any `sCP` refutation
of `φ₁` transports to an `sCP` refutation of `φ₂` with the same depth. -/
private theorem scpRefutableInDepth_of_clause_equiv {n d : ℕ} {φ₁ φ₂ : CNF (Fin n)}
    (hmap : ∀ c ∈ φ₁, ∃ c' ∈ φ₂, ∀ σ : Fin n → Bool, c.eval σ = c'.eval σ)
    (h : SCPRefutableInDepth φ₁ d) : SCPRefutableInDepth φ₂ d := by
  obtain ⟨D, hD⟩ := h
  let D' : SCPDAG φ₂ :=
    { numNodes := D.numNodes
      root := D.root
      label := D.label
      children := D.children
      acyclic := D.acyclic
      root_univ := D.root_univ
      internal_sound := D.internal_sound
      leaf_sound := fun u hu => by
        obtain ⟨c, hc, hfal⟩ := D.leaf_sound u hu
        obtain ⟨c', hc', heq⟩ := hmap c hc
        exact ⟨c', hc', fun σ hσ => (heq σ).symm.trans (hfal σ hσ)⟩ }
  have hnd : ∀ k : ℕ, ∀ u : Fin D.numNodes, u.val = k → D'.nodeDepth u = D.nodeDepth u := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu
      cases hch : D.children u with
      | none =>
        rw [D'.nodeDepth_leaf hch, D.nodeDepth_leaf hch]
      | some vw =>
        rcases vw with ⟨v, w⟩
        have hlt := D.acyclic u v w hch
        rw [D'.nodeDepth_internal hch, D.nodeDepth_internal hch,
          ih v.val (hu ▸ hlt.1) v rfl, ih w.val (hu ▸ hlt.2) w rfl]
  exact ⟨D', (hnd D.root.val D.root rfl).trans_le hD⟩

private theorem scpRefutableInDepth_kCNF_to_kXOR {n m k d : ℕ} (ω : Fin m → KClause n k)
    (h : SCPRefutableInDepth (kCNFSampleToCNF ω) d) :
    SCPRefutableInDepth (xorSampleCNF fun i => kClauseToKXOR (ω i)) d := by
  refine scpRefutableInDepth_of_clause_equiv (fun c hc => ?_) h
  rw [kCNFSampleToCNF, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨c', hc', hfin⟩ := exists_mem_parityOnEq_toFinset_eq (ω i)
  refine ⟨c', ?_, fun σ => (eval_eq_of_toFinset_eq hfin σ).symm⟩
  exact mem_xorSampleCNF_iff.2 ⟨i, hc'⟩

private theorem parityOn_update_flip {k : ℕ} (hk : 0 < k) (pol : Fin k → Bool) :
    parityOn Finset.univ
        (fun i : Fin k => !(Function.update pol ⟨0, hk⟩ (!(pol ⟨0, hk⟩)) i)) =
      !(parityOn Finset.univ fun i : Fin k => !(pol i)) := by
  let z : Fin k := ⟨0, hk⟩
  let f : Fin k → Bool := fun i => !(pol i)
  let g : Fin k → Bool := fun i => !(Function.update pol z (!(pol z)) i)
  have hz_not : z ∉ Finset.univ.erase z := Finset.notMem_erase z Finset.univ
  have huniv : Finset.univ = insert z (Finset.univ.erase z) :=
    (Finset.insert_erase (Finset.mem_univ z)).symm
  have hfg : ∀ i ∈ Finset.univ.erase z, g i = f i := fun i hi => by
    simp [g, f, Function.update_of_ne (Finset.mem_erase.1 hi).1]
  have hgz : g z = !(f z) := by simp [g, f]
  have hsplit : ∀ h : Fin k → Bool,
      (Finset.univ.filter fun i => h i = true).card =
        (if h z = true then 1 else 0) +
          ((Finset.univ.erase z).filter fun i => h i = true).card := by
    intro h
    conv_lhs => rw [huniv]
    rw [Finset.filter_insert]
    split_ifs with hhz
    · rw [Finset.card_insert_of_notMem (fun hm => hz_not (Finset.mem_filter.1 hm).1)]; omega
    · omega
  have heq_rest : ((Finset.univ.erase z).filter fun i => g i = true).card =
      ((Finset.univ.erase z).filter fun i => f i = true).card := by
    congr 1
    exact Finset.filter_congr fun i hi => by rw [hfg i hi]
  change decide ((Finset.univ.filter fun i => g i = true).card % 2 = 1) =
    !decide ((Finset.univ.filter fun i => f i = true).card % 2 = 1)
  rw [hsplit g, hsplit f, heq_rest, hgz]
  set c := ((Finset.univ.erase z).filter fun i => f i = true).card
  cases hf : f z <;> rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp [Nat.add_mod, hc]

private theorem card_kClauseToKXOR_fiber {n k : ℕ} (hk : 0 < k) (e : KXOREq n k) :
    (Finset.univ.filter fun c : KClause n k => kClauseToKXOR c = e).card = 2 ^ (k - 1) := by
  classical
  let P : Finset (Fin k → Bool) :=
    Finset.univ.filter fun pol => (!(parityOn Finset.univ fun i : Fin k => !(pol i))) = e.2
  have hbijP : (Finset.univ.filter fun c : KClause n k => kClauseToKXOR c = e).card = P.card := by
    refine Finset.card_bij (fun c _ => c.2) ?_ ?_ ?_
    · intro c hc
      have hEq := (Finset.mem_filter.1 hc).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.snd hEq⟩
    · intro c₁ hc₁ c₂ hc₂ h2
      have h1 : c₁.1 = e.1 := congrArg Prod.fst (Finset.mem_filter.1 hc₁).2
      have h1' : c₂.1 = e.1 := congrArg Prod.fst (Finset.mem_filter.1 hc₂).2
      exact Prod.ext (h1.trans h1'.symm) h2
    · intro pol hpol
      refine ⟨(e.1, pol), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Prod.ext rfl (Finset.mem_filter.1 hpol).2
  let flip0 : (Fin k → Bool) → (Fin k → Bool) := fun pol =>
    Function.update pol ⟨0, hk⟩ (!(pol ⟨0, hk⟩))
  have hflip_inv : ∀ pol, flip0 (flip0 pol) = pol := by
    intro pol; ext i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [flip0]
    · simp [flip0, Function.update_of_ne hi]
  have hcompl_card : P.card = (Finset.univ \ P).card := by
    refine Finset.card_bij (fun pol _ => flip0 pol) ?_ ?_ ?_
    · intro pol hpol
      have hp := (Finset.mem_filter.1 hpol).2
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, flip0,
        parityOn_update_flip hk pol, Bool.not_not]
      rw [← hp]
      cases parityOn Finset.univ (fun i : Fin k => !(pol i)) <;> decide
    · intro a _ b _ hab
      simpa [hflip_inv] using congrArg flip0 hab
    · intro pol hpol
      have hnot : (!(parityOn Finset.univ fun i : Fin k => !(pol i))) ≠ e.2 := by
        have := (Finset.mem_sdiff.1 hpol).2
        simpa [P] using this
      refine ⟨flip0 pol, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hflip_inv pol⟩
      simp only [flip0, parityOn_update_flip hk pol]
      cases h1 : parityOn Finset.univ (fun i : Fin k => !(pol i)) <;> cases h2 : e.2 <;>
        simp_all
  have hsum : P.card + (Finset.univ \ P).card = 2 ^ k := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  omega

/-- **Exact pushforward (`Applications.tex:37-44`)**: pushing `randKCNF n m k` forward through
coordinatewise `kClauseToKXOR` reproduces `randKXOR n m k` identically (for `1 ≤ k ≤ n`). -/
theorem randKCNF_map_eq_randKXOR {n m k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) :
    (randKCNF n m k hk).map (fun ω i => kClauseToKXOR (ω i)) = randKXOR n m k hk := by
  classical
  have hsingle :
      (@PMF.uniformOfFintype (KClause n k) _ ⟨(defaultKSubset hk, fun _ => false)⟩).map
        kClauseToKXOR =
      @PMF.uniformOfFintype (KXOREq n k) _ ⟨(defaultKSubset hk, false)⟩ := by
    ext e
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    have hsum : ∑ a : KClause n k,
        (if e = kClauseToKXOR a then (Fintype.card (KClause n k) : ENNReal)⁻¹ else 0) =
        ((Finset.univ.filter fun a : KClause n k => kClauseToKXOR a = e).card : ENNReal) *
          (Fintype.card (KClause n k) : ENNReal)⁻¹ := by
      have hfilt : (Finset.univ.filter fun a : KClause n k => e = kClauseToKXOR a) =
          (Finset.univ.filter fun a : KClause n k => kClauseToKXOR a = e) := by
        ext a; simp [eq_comm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hfilt]
    rw [hsum, card_kClauseToKXOR_fiber hk0 e]
    have hcardC : Fintype.card (KClause n k) =
        Fintype.card { S : Finset (Fin n) // S.card = k } * 2 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcardX : Fintype.card (KXOREq n k) =
        Fintype.card { S : Finset (Fin n) // S.card = k } * 2 := by
      rw [Fintype.card_prod, Fintype.card_bool]
    have hcardS_pos : 0 < Fintype.card { S : Finset (Fin n) // S.card = k } :=
      Fintype.card_pos_iff.2 ⟨defaultKSubset hk⟩
    have hmul : Fintype.card (KClause n k) = 2 ^ (k - 1) * Fintype.card (KXOREq n k) := by
      rw [hcardC, hcardX]
      have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ]
      rw [hpow]; ring
    rw [hmul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  rw [randKCNF, randKXOR, ← Cslib.Probability.PMF.pi_map]
  congr 1
  funext _
  exact hsingle

/-! ### Random `k`-XOR Boundary Expansion with High Probability -/

private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have h1 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    have h2 := ENNReal.toReal_le_add h1 (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
    linarith

private theorem choose_le_three_mul_div_pow' {n k : ℕ} (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2 : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ 3 ^ k := by
    refine (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k).trans ?_
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) k
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hkR k)]
  have h3 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := Nat.choose_le_pow_div k n
  calc (n.choose k : ℝ) * (k : ℝ) ^ k
      ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hkR.le k)
    _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * 3 ^ k := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg n) k)
    _ = 3 ^ k * (n : ℝ) ^ k := mul_comm _ _

private theorem choose_div_choose_le_pow {t n k : ℕ} (ht : t ≤ n) (hk : k ≤ n) :
    (t.choose k : ℝ) / (n.choose k : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := by omega
    subst this; simp
  have hnc_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hk)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [div_pow, div_le_div_iff₀ hnc_pos (pow_pos hn_pos k)]
  have hnat : t.choose k * n ^ k ≤ t ^ k * n.choose k := by
    have hmul : (t.choose k * n ^ k) * Nat.factorial k ≤
        (t ^ k * n.choose k) * Nat.factorial k := by
      have h1 : t.choose k * Nat.factorial k = t.descFactorial k := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : n.choose k * Nat.factorial k = n.descFactorial k := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      calc (t.choose k * n ^ k) * Nat.factorial k
          = (t.choose k * Nat.factorial k) * n ^ k := by ring
        _ = t.descFactorial k * n ^ k := by rw [h1]
        _ ≤ t ^ k * n.descFactorial k := Nat.descFactorial_mul_pow_le ht k
        _ = t ^ k * (n.choose k * Nat.factorial k) := by rw [h2]
        _ = (t ^ k * n.choose k) * Nat.factorial k := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)
  exact_mod_cast hnat

private theorem card_kSubset_eq_choose (n k : ℕ) :
    Fintype.card { S : Finset (Fin n) // S.card = k } = n.choose k := by
  have heq : Fintype.card { S : Finset (Fin n) // S.card = k } =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.1 S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Probability under `randKXOR n m k` that every equation in `W` has its variables inside `T`. -/
private theorem randKXOR_prob_subset_le {n m k : ℕ} (hk : k ≤ n)
    (W : Finset (Fin m)) (T : Finset (Fin n)) :
    ((randKXOR n m k hk).toOuterMeasure {ω | ∀ i ∈ W, (ω i).1.1 ⊆ T}).toReal ≤
      ((T.card : ℝ) / (n : ℝ)) ^ (k * W.card) := by
  classical
  have : Nonempty (KXOREq n k) := ⟨(defaultKSubset hk, false)⟩
  have hpi : randKXOR n m k hk = PMF.uniformOfFintype (Fin m → KXOREq n k) := by
    simpa [randKXOR] using
      (Cslib.Probability.PMF.pi_uniformOfFintype (ι := Fin m) (α := fun _ => KXOREq n k))
  have hsum : ((randKXOR n m k hk).toOuterMeasure {ω | ∀ i ∈ W, (ω i).1.1 ⊆ T}).toReal =
      ((Finset.univ.filter fun ω : Fin m → KXOREq n k => ∀ i ∈ W, (ω i).1.1 ⊆ T).card : ℝ) /
        ((Fintype.card (KXOREq n k) : ℝ) ^ m) := by
    rw [hpi, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rfl
  rw [hsum]
  let goodEq : Finset (KXOREq n k) := Finset.univ.filter fun e => e.1.1 ⊆ T
  have hgood_card : goodEq.card = T.card.choose k * 2 := by
    have hbij : goodEq.card = (T.powersetCard k ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_bij (fun e _ => (e.1.1, e.2)) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_product.2
          ⟨Finset.mem_powersetCard.2 ⟨(Finset.mem_filter.1 he).2, e.1.2⟩, Finset.mem_univ _⟩
      · intro a _ b _ hab
        exact Prod.ext (Subtype.ext (Prod.mk.inj hab).1) (Prod.mk.inj hab).2
      · intro p hp
        obtain ⟨hS, hcard⟩ := Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).1
        exact ⟨(⟨p.1, hcard⟩, p.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, rfl⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_bool]
  have htot_card : Fintype.card (KXOREq n k) = n.choose k * 2 := by
    rw [Fintype.card_prod, card_kSubset_eq_choose, Fintype.card_bool]
  have hfilt : (Finset.univ.filter fun ω : Fin m → KXOREq n k => ∀ i ∈ W, (ω i).1.1 ⊆ T) =
      Fintype.piFinset fun i : Fin m => if i ∈ W then goodEq else Finset.univ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ W
      · simp [hi, goodEq, h i hi]
      · simp [hi]
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte, goodEq, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  have hcard_filt : (Finset.univ.filter fun ω : Fin m → KXOREq n k =>
      ∀ i ∈ W, (ω i).1.1 ⊆ T).card =
      goodEq.card ^ W.card * (Fintype.card (KXOREq n k)) ^ (m - W.card) := by
    rw [hfilt, Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun i : Fin m => i ∈ W).card = W.card := by
      have : (Finset.univ.filter fun i : Fin m => i ∈ W) = W := by ext; simp
      rw [this]
    have h2 : (Finset.univ.filter fun i : Fin m => i ∉ W).card = m - W.card := by
      have : (Finset.univ.filter fun i : Fin m => i ∉ W) = Finset.univ \ W := by
        ext; simp
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, Finset.card_univ]
  rw [hcard_filt, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hWle : W.card ≤ m := (Finset.card_le_univ W).trans_eq (Fintype.card_fin m)
  have htot_pos : (0 : ℝ) < (Fintype.card (KXOREq n k) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hratio : ((goodEq.card : ℝ) ^ W.card * (Fintype.card (KXOREq n k) : ℝ) ^ (m - W.card)) /
      (Fintype.card (KXOREq n k) : ℝ) ^ m =
      ((T.card.choose k : ℝ) / (n.choose k : ℝ)) ^ W.card := by
    have hpow : (Fintype.card (KXOREq n k) : ℝ) ^ m =
        (Fintype.card (KXOREq n k) : ℝ) ^ W.card *
        (Fintype.card (KXOREq n k) : ℝ) ^ (m - W.card) := by
      rw [← pow_add, Nat.add_sub_of_le hWle]
    rw [hpow, mul_div_mul_right _ _ (pow_pos htot_pos _).ne', ← div_pow, hgood_card, htot_card]
    push_cast
    rw [mul_div_mul_right _ _ (by norm_num)]
  rw [hratio, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (choose_div_choose_le_pow ((Finset.card_le_univ T).trans_eq (Fintype.card_fin n)) hk) _

/-- Elementary fifth-power bound for the vertex-expansion union-bound term at subset size `w`. -/
private theorem random_kXOR_term_pow_five {n C k w : ℕ} (hC : 1 ≤ C) (hk6 : 6 ≤ k)
    (hw2 : 2 ≤ w) (hkw : k * w ≤ n) :
    let m := C * n
    let t := ((5 * k - 6) * w) / 5
    let A : ℕ := (3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6
    ((m.choose w : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (k * w)) ^ 5 ≤
      (((A : ℝ) * (w : ℝ)) / (n : ℝ)) ^ w := by
  intro m t A
  have hmul_lo : 24 * w ≤ (5 * k - 6) * w := Nat.mul_le_mul_right w (by omega)
  have hmul_hi : (5 * k - 6) * w + 6 * w = 5 * (k * w) := by
    have h1 : (5 * k - 6) + 6 = 5 * k := by omega
    calc (5 * k - 6) * w + 6 * w = ((5 * k - 6) + 6) * w := by ring
      _ = 5 * k * w := by rw [h1]
      _ = 5 * (k * w) := by ring
  have ht_pos : 0 < t := by dsimp [t]; omega
  have ht_le_kw : t ≤ k * w := by dsimp [t]; omega
  have he_ge : 6 * w ≤ 5 * (k * w - t) := by dsimp [t]; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by nlinarith)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  have ht_posR : (0 : ℝ) < t := Nat.cast_pos.2 ht_pos
  have htn_nonneg : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
  have htn_le1 : (t : ℝ) / n ≤ (k : ℝ) * (w : ℝ) / n := by
    gcongr; exact_mod_cast ht_le_kw
  have hkwn_le1 : (k : ℝ) * (w : ℝ) / n ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hkw
  have hm_choose : (m.choose w : ℝ) ≤ (3 * (C : ℝ) * (n : ℝ) / (w : ℝ)) ^ w := by
    have h := choose_le_three_mul_div_pow' (n := m) (k := w) (by omega)
    simpa [m, Nat.cast_mul, mul_assoc] using h
  have hn_choose : (n.choose t : ℝ) ≤ (3 * (n : ℝ) / (t : ℝ)) ^ t :=
    choose_le_three_mul_div_pow' ht_pos
  have hbase : (m.choose w : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (k * w) ≤
      (3 * (C : ℝ)) ^ w * (3 : ℝ) ^ (k * w) * ((n : ℝ) / (w : ℝ)) ^ w *
        (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (k * w - t) := by
    have hpow_split : ((t : ℝ) / (n : ℝ)) ^ (k * w) =
        ((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (k * w - t) := by
      rw [← pow_add, Nat.add_sub_of_le ht_le_kw]
    have hcancel : (3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t = (3 : ℝ) ^ t := by
      rw [← mul_pow]; congr 1; field_simp
    have h3t : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (k * w) :=
      pow_le_pow_right₀ (by norm_num) ht_le_kw
    have hrew_m : (3 * (C : ℝ) * (n : ℝ) / (w : ℝ)) ^ w =
        (3 * (C : ℝ)) ^ w * ((n : ℝ) / (w : ℝ)) ^ w := by
      rw [← mul_pow]; congr 1; ring
    have htkw : ((t : ℝ) / (n : ℝ)) ^ (k * w - t) ≤
        (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (k * w - t) :=
      pow_le_pow_left₀ htn_nonneg htn_le1 _
    calc (m.choose w : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (k * w)
        ≤ (3 * (C : ℝ) * (n : ℝ) / (w : ℝ)) ^ w * (3 * (n : ℝ) / (t : ℝ)) ^ t *
            ((t : ℝ) / (n : ℝ)) ^ (k * w) := by gcongr
      _ = (3 * (C : ℝ)) ^ w * ((n : ℝ) / (w : ℝ)) ^ w *
            ((3 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
            ((t : ℝ) / (n : ℝ)) ^ (k * w - t) := by rw [hrew_m, hpow_split]; ring
      _ = (3 * (C : ℝ)) ^ w * (3 : ℝ) ^ t * ((n : ℝ) / (w : ℝ)) ^ w *
            ((t : ℝ) / (n : ℝ)) ^ (k * w - t) := by rw [hcancel]; ring
      _ ≤ (3 * (C : ℝ)) ^ w * (3 : ℝ) ^ (k * w) * ((n : ℝ) / (w : ℝ)) ^ w *
            (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (k * w - t) := by gcongr
  calc ((m.choose w : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (k * w)) ^ 5
      ≤ ((3 * (C : ℝ)) ^ w * (3 : ℝ) ^ (k * w) * ((n : ℝ) / (w : ℝ)) ^ w *
          (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (k * w - t)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hbase 5
    _ = ((3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) * ((n : ℝ) / (w : ℝ)) ^ (5 * w)) *
          (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (5 * (k * w - t)) := by
        simp only [mul_pow, ← pow_mul]
        ring
    _ ≤ ((3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) * ((n : ℝ) / (w : ℝ)) ^ (5 * w)) *
          (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (6 * w) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_pow_of_le_one (by positivity) hkwn_le1 he_ge
    _ = (((A : ℝ) * (w : ℝ)) / (n : ℝ)) ^ w := by
        have hA : (A : ℝ) = (3 * (C : ℝ)) ^ 5 * (3 : ℝ) ^ (5 * k) * (k : ℝ) ^ 6 := by
          dsimp [A]; push_cast; ring
        rw [hA]
        have h1 : (((3 * (C : ℝ)) ^ 5 * (3 : ℝ) ^ (5 * k) * (k : ℝ) ^ 6 * (w : ℝ)) / (n : ℝ)) ^ w =
            (3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) * (k : ℝ) ^ (6 * w) *
              ((w : ℝ) / (n : ℝ)) ^ w := by
          have : ((3 * (C : ℝ)) ^ 5 * (3 : ℝ) ^ (5 * k) * (k : ℝ) ^ 6 * (w : ℝ)) / (n : ℝ) =
              (3 * (C : ℝ)) ^ 5 * (3 : ℝ) ^ (5 * k) * (k : ℝ) ^ 6 * ((w : ℝ) / (n : ℝ)) := by ring
          rw [this, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [h1]
        have hcancel2 : ((n : ℝ) / (w : ℝ)) ^ (5 * w) * (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (6 * w) =
            (k : ℝ) ^ (6 * w) * ((w : ℝ) / (n : ℝ)) ^ w := by
          have h56 : (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (6 * w) =
              (k : ℝ) ^ (6 * w) * (((w : ℝ) / (n : ℝ)) ^ (5 * w) * ((w : ℝ) / (n : ℝ)) ^ w) := by
            rw [← pow_add, show 5 * w + w = 6 * w by omega, ← mul_pow]
            congr 1; ring
          rw [h56]
          have hnw : ((n : ℝ) / (w : ℝ)) ^ (5 * w) * ((w : ℝ) / (n : ℝ)) ^ (5 * w) = 1 := by
            rw [← mul_pow]; field_simp; simp
          calc ((n : ℝ) / (w : ℝ)) ^ (5 * w) *
                ((k : ℝ) ^ (6 * w) * (((w : ℝ) / (n : ℝ)) ^ (5 * w) * ((w : ℝ) / (n : ℝ)) ^ w))
              = (k : ℝ) ^ (6 * w) *
                  (((n : ℝ) / (w : ℝ)) ^ (5 * w) * ((w : ℝ) / (n : ℝ)) ^ (5 * w)) *
                  ((w : ℝ) / (n : ℝ)) ^ w := by ring
            _ = (k : ℝ) ^ (6 * w) * ((w : ℝ) / (n : ℝ)) ^ w := by rw [hnw, mul_one]
        calc (3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) * ((n : ℝ) / (w : ℝ)) ^ (5 * w) *
              (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (6 * w)
            = (3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) *
                (((n : ℝ) / (w : ℝ)) ^ (5 * w) * (((k : ℝ) * (w : ℝ)) / (n : ℝ)) ^ (6 * w)) := by
              ring
          _ = (3 * (C : ℝ)) ^ (5 * w) * (3 : ℝ) ^ (5 * k * w) * (k : ℝ) ^ (6 * w) *
                ((w : ℝ) / (n : ℝ)) ^ w := by rw [hcancel2]; ring

/-- **Random `k`-XOR boundary expansion w.h.p.**: for every `k ≥ 6` and density `C ≥ 1`, letting
`D := 32 * (3 * C)^5 * 3^(5*k) * k^6` and `r(n) := n / D`, a random `k`-XOR system
`F ~ XOR(C * n, n, k)` is an `(r(n), 3/5 + 3)`-boundary expander with probability tending to `1`
as `n → ∞`. -/
theorem random_kXOR_boundaryExpander_whp (k C : ℕ) (hk6 : 6 ≤ k) (hC : 1 ≤ C) :
    let D := 32 * ((3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : k ≤ n),
      ((randKXOR n (C * n) k hn).toOuterMeasure
        {ω | ¬ IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω)) (n / D)
          ((3 / 5 : ℝ) + 3)}).toReal < ε := by
  intro D ε hε
  classical
  set A : ℕ := (3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6
  have hA_pos : 1 ≤ A := Nat.succ_le_of_lt (by dsimp [A]; positivity)
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℕ, (1 / 2 : ℝ) ^ B₀ < ε / 2 := by
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨B₀, ?_⟩
    have hpow : (B₀ : ℝ) < (2 : ℝ) ^ B₀ := by exact_mod_cast Nat.lt_two_pow_self (n := B₀)
    have hgt : 2 / ε < (2 : ℝ) ^ B₀ := hB₀.trans hpow
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have h2 := (div_lt_iff₀ hε).1 hgt
    linarith
  set B : ℕ := max B₀ 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hB_tail : (1 / 2 : ℝ) ^ B < ε / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left B₀ 2)).trans_lt hB₀
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((A : ℝ) * (B : ℝ) / (ε / (2 * (B : ℝ))) ^ 5)
  refine ⟨max (max k (A * B + 1)) (max N₁ D), le_trans (le_max_left _ _) (le_max_left _ _),
    fun n hn_ge hn => ?_⟩
  set m := C * n
  set r := n / D
  have hD_ge_k : k ≤ D := by
    dsimp [D, A]
    have h1 : 1 ≤ (3 * C) ^ 5 * 3 ^ (5 * k) := Nat.succ_le_of_lt (by positivity)
    have h2 : k ≤ k ^ 6 := Nat.le_self_pow (by omega) k
    nlinarith
  have hkr_le_n : k * r ≤ n := by
    have h1 : D * r ≤ n := Nat.mul_div_le n D
    exact (Nat.mul_le_mul_right r hD_ge_k).trans h1
  let badEvent : Set (Fin m → KXOREq n k) :=
    ⋃ w ∈ Finset.Icc 2 r,
      ⋃ W ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
        ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (((5 * k - 6) * w) / 5),
          {ω | ∀ i ∈ W, (ω i).1.1 ⊆ T}
  have hsub_bad :
      {ω | ¬ IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω)) r
        ((3 / 5 : ℝ) + 3)} ⊆ badEvent := by
    intro ω hnot
    have hleft : Bipartite.IsLeftBounded (constraintGraph (xorSampleToParitySystem ω)) k := by
      intro i
      have hvars : (xorSampleToParitySystem ω)[i].vars =
          (ω ⟨i.val, by simpa [xorSampleToParitySystem] using i.isLt⟩).1.1 := by
        change ((xorSampleToParitySystem ω)[i.val]'(i.isLt)).vars = _
        simp [xorSampleToParitySystem, KXOREq.toParityEq]
      have habove : Finset.univ.bipartiteAbove (constraintGraph (xorSampleToParitySystem ω)) i =
          (xorSampleToParitySystem ω)[i].vars := by
        ext j
        simp [Finset.mem_bipartiteAbove, constraintGraph_iff]
      rw [habove, hvars]
      exact le_of_eq (ω ⟨i.val, by simpa [xorSampleToParitySystem] using i.isLt⟩).1.2
    have hnotV : ¬ Bipartite.IsVertexExpander (constraintGraph (xorSampleToParitySystem ω)) r
        ((k : ℝ) - 6 / 5) := by
      intro hV
      apply hnot
      intro W hW
      have h1 := hV.le_card_uniqueNeighbors hleft hW
      have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      have hcoeff : ((3 / 5 : ℝ) + 3) * (W.card : ℝ) ≤
          (2 * ((k : ℝ) - 6 / 5) - (k : ℝ)) * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact hcoeff.trans h1
    rw [Bipartite.IsVertexExpander] at hnotV
    push Not at hnotV
    obtain ⟨W_sys, hWle, hNlt⟩ := hnotV
    set N_W := Bipartite.neighbors (constraintGraph (xorSampleToParitySystem ω)) W_sys
    have hW2 : 2 ≤ W_sys.card := by
      by_contra hlt2
      have hcases : W_sys.card = 0 ∨ W_sys.card = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0] at hNlt
        linarith [Nat.cast_nonneg (α := ℝ) N_W.card]
      · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 h1
        have hN_eq : N_W = (xorSampleToParitySystem ω)[i₀].vars := by
          ext j
          simp [N_W, Bipartite.mem_neighbors, constraintGraph_iff]
        have hvars_card : ((xorSampleToParitySystem ω)[i₀].vars).card = k := by
          change ((xorSampleToParitySystem ω)[i₀.val]'(i₀.isLt)).vars.card = k
          simp [xorSampleToParitySystem, KXOREq.toParityEq, (ω _).1.2]
        rw [hN_eq, hvars_card, Finset.card_singleton, Nat.cast_one, mul_one] at hNlt
        linarith
    set w := W_sys.card
    set t := ((5 * k - 6) * w) / 5
    have hNle_t : N_W.card ≤ t := by
      have h5 : (5 : ℝ) * (N_W.card : ℝ) < ((5 * (k : ℝ) - 6) * (w : ℝ)) := by linarith
      have h5nat : 5 * N_W.card < (5 * k - 6) * w := by
        have hcast : ((5 * N_W.card : ℕ) : ℝ) < (((5 * k - 6) * w : ℕ) : ℝ) := by
          have hsub : ((5 * k - 6 : ℕ) : ℝ) = 5 * (k : ℝ) - 6 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast
          rw [hsub]
          linarith
        exact_mod_cast hcast
      dsimp [t]; omega
    have ht_le_n : t ≤ n := by
      have hle5 : (5 * k - 6) * w ≤ 5 * (k * w) := by
        have : 5 * k - 6 ≤ 5 * k := by omega
        exact (Nat.mul_le_mul_right w this).trans_eq (by ring)
      have htkw : t ≤ k * w := by dsimp [t]; omega
      exact htkw.trans ((Nat.mul_le_mul_left k hWle).trans hkr_le_n)
    have hrem : t - N_W.card ≤ (Finset.univ \ N_W).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨S_ext, hSsub, hScard⟩ := Finset.exists_subset_card_eq hrem
    set T := N_W ∪ S_ext
    have hTdisj : Disjoint N_W S_ext :=
      Finset.disjoint_right.2 fun x hx => (Finset.mem_sdiff.1 (hSsub hx)).2
    have hTcard : T.card = t := by rw [Finset.card_union_of_disjoint hTdisj, hScard]; omega
    have hlen : (xorSampleToParitySystem ω).length = m := List.length_ofFn
    let castIdx : Fin (xorSampleToParitySystem ω).length → Fin m := Fin.cast hlen
    have hcast_inj : Function.Injective castIdx := Fin.cast_injective hlen
    let W : Finset (Fin m) := W_sys.image castIdx
    have hWcard : W.card = w := Finset.card_image_of_injective W_sys hcast_inj
    refine Set.mem_iUnion₂.2 ⟨w, Finset.mem_Icc.2 ⟨hW2, hWle⟩,
      Set.mem_iUnion₂.2 ⟨W, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hWcard⟩,
      Set.mem_iUnion₂.2 ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTcard⟩, ?_⟩⟩⟩
    intro i hi v hv
    obtain ⟨i₀, hi₀W, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_union_left _ (Bipartite.mem_neighbors.2 ⟨i₀, hi₀W, ?_⟩)
    rw [constraintGraph_iff]
    change v ∈ ((xorSampleToParitySystem ω)[i₀.val]'(i₀.isLt)).vars
    simp only [xorSampleToParitySystem, List.getElem_ofFn, KXOREq.toParityEq]
    exact hv
  let μ := randKXOR n m k hn
  have hmono_prob :
      (μ.toOuterMeasure {ω | ¬ IsBoundaryExpander
        (constraintGraph (xorSampleToParitySystem ω)) r ((3 / 5 : ℝ) + 3)}).toReal ≤
      (μ.toOuterMeasure badEvent).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.measure_mono hsub_bad)
  have hsum_le : (μ.toOuterMeasure badEvent).toReal ≤
      ∑ w ∈ Finset.Icc 2 r,
        (m.choose w : ℝ) * (n.choose (((5 * k - 6) * w) / 5) : ℝ) *
          ((((5 * k - 6) * w) / 5 : ℕ) / (n : ℝ)) ^ (k * w) := by
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
    calc ∑ W ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
            (μ.toOuterMeasure (⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard
              (((5 * k - 6) * w) / 5), {ω | ∀ i ∈ W, (ω i).1.1 ⊆ T})).toReal
        ≤ ∑ W ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
            ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (((5 * k - 6) * w) / 5),
              (μ.toOuterMeasure {ω | ∀ i ∈ W, (ω i).1.1 ⊆ T}).toReal :=
          Finset.sum_le_sum fun W _ => toOuterMeasure_biUnion_toReal_le μ _ _
      _ ≤ ∑ W ∈ (Finset.univ : Finset (Fin m)).powersetCard w,
            ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard (((5 * k - 6) * w) / 5),
              ((((5 * k - 6) * w) / 5 : ℕ) / (n : ℝ)) ^ (k * w) := by
          refine Finset.sum_le_sum fun W hW => Finset.sum_le_sum fun T hT => ?_
          have hWc := (Finset.mem_powersetCard.1 hW).2
          have hTc := (Finset.mem_powersetCard.1 hT).2
          simpa [hWc, hTc] using randKXOR_prob_subset_le hn W T
      _ = (m.choose w : ℝ) * (n.choose (((5 * k - 6) * w) / 5) : ℝ) *
            ((((5 * k - 6) * w) / 5 : ℕ) / (n : ℝ)) ^ (k * w) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  let pTerm (w : ℕ) : ℝ :=
    (m.choose w : ℝ) * (n.choose (((5 * k - 6) * w) / 5) : ℝ) *
      ((((5 * k - 6) * w) / 5 : ℕ) / (n : ℝ)) ^ (k * w)
  have hp_half : ∀ w ∈ Finset.Icc 2 r, pTerm w ≤ (1 / 2 : ℝ) ^ w := by
    intro w hw
    have hw2 := (Finset.mem_Icc.1 hw).1
    have hwr := (Finset.mem_Icc.1 hw).2
    have hkw : k * w ≤ n := (Nat.mul_le_mul_left k hwr).trans hkr_le_n
    have h5 := random_kXOR_term_pow_five hC hk6 hw2 hkw
    have hAwn : (A : ℝ) * (w : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) ^ 5 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hDw : D * w ≤ n := (Nat.mul_le_mul_left D hwr).trans (Nat.mul_div_le n D)
      have h32 : 32 * (A : ℝ) * (w : ℝ) ≤ (n : ℝ) := by
        have : 32 * A * w ≤ n := hDw
        exact_mod_cast this
      rw [div_le_iff₀ hn_pos]; norm_num; linarith
    have hpow5 : (pTerm w) ^ 5 ≤ ((1 / 2 : ℝ) ^ w) ^ 5 := by
      calc (pTerm w) ^ 5 ≤ (((A : ℝ) * (w : ℝ)) / (n : ℝ)) ^ w := h5
        _ ≤ ((1 / 2 : ℝ) ^ 5) ^ w := pow_le_pow_left₀ (by positivity) hAwn w
        _ = ((1 / 2 : ℝ) ^ w) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 5 ≠ 0)
    linarith
  have hp_small : ∀ w ∈ Finset.Icc 2 r, w ≤ B → pTerm w < ε / (2 * (B : ℝ)) := by
    intro w hw hwB
    have hw2 := (Finset.mem_Icc.1 hw).1
    have hwr := (Finset.mem_Icc.1 hw).2
    have hkw : k * w ≤ n := (Nat.mul_le_mul_left k hwr).trans hkr_le_n
    have h5 := random_kXOR_term_pow_five hC hk6 hw2 hkw
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hAB_le_n : (A : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
      have : A * B + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
      exact_mod_cast (show A * B ≤ n by omega)
    have hAw_le : (A : ℝ) * (w : ℝ) / (n : ℝ) ≤ (A : ℝ) * (B : ℝ) / (n : ℝ) := by
      gcongr
    have hABn_le1 : (A : ℝ) * (B : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hAB_le_n
    have hN1_lt : (A : ℝ) * (B : ℝ) / (n : ℝ) < (ε / (2 * (B : ℝ))) ^ 5 := by
      have hN1_le_n : (N₁ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)
      have hgt : (A : ℝ) * (B : ℝ) / (ε / (2 * (B : ℝ))) ^ 5 < (n : ℝ) := hN₁.trans_le hN1_le_n
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ (by positivity)).1 hgt
      linarith
    have hpow5 : (pTerm w) ^ 5 < (ε / (2 * (B : ℝ))) ^ 5 := by
      calc (pTerm w) ^ 5 ≤ (((A : ℝ) * (w : ℝ)) / (n : ℝ)) ^ w := h5
        _ ≤ (((A : ℝ) * (B : ℝ)) / (n : ℝ)) ^ w := pow_le_pow_left₀ (by positivity) hAw_le w
        _ ≤ (((A : ℝ) * (B : ℝ)) / (n : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hABn_le1 (by omega)
        _ = (A : ℝ) * (B : ℝ) / (n : ℝ) := pow_one _
        _ < (ε / (2 * (B : ℝ))) ^ 5 := hN1_lt
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge 5
    linarith
  have hsplit : ∑ w ∈ Finset.Icc 2 r, pTerm w < ε := by
    have hpart : ∑ w ∈ Finset.Icc 2 r, pTerm w =
        (∑ w ∈ (Finset.Icc 2 r).filter (· ≤ B), pTerm w) +
        (∑ w ∈ (Finset.Icc 2 r).filter (fun w => ¬ w ≤ B), pTerm w) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    have hhead : ∑ w ∈ (Finset.Icc 2 r).filter (· ≤ B), pTerm w ≤ ε / 2 := by
      have hcard_le : ((Finset.Icc 2 r).filter (· ≤ B)).card ≤ B := by
        have hsub : (Finset.Icc 2 r).filter (· ≤ B) ⊆ Finset.Icc 1 B := fun w hw => by
          rw [Finset.mem_filter, Finset.mem_Icc] at hw
          exact Finset.mem_Icc.2 ⟨by omega, hw.2⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ w ∈ (Finset.Icc 2 r).filter (· ≤ B), pTerm w
          ≤ ∑ _w ∈ (Finset.Icc 2 r).filter (· ≤ B), (ε / (2 * (B : ℝ))) :=
            Finset.sum_le_sum fun w hw =>
              (hp_small w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2).le
        _ = (((Finset.Icc 2 r).filter (· ≤ B)).card : ℝ) * (ε / (2 * (B : ℝ))) := by simp
        _ ≤ (B : ℝ) * (ε / (2 * (B : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = ε / 2 := by field_simp
    have htail : ∑ w ∈ (Finset.Icc 2 r).filter (fun w => ¬ w ≤ B), pTerm w < ε / 2 := by
      have hsub_t : (Finset.Icc 2 r).filter (fun w => ¬ w ≤ B) ⊆
          Finset.Icc (B + 1) (max r B) := fun w hw => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hw
        exact Finset.mem_Icc.2 ⟨by omega, le_trans hw.1.2 (le_max_left _ _)⟩
      have htele : ∀ K : ℕ, B ≤ K →
          ∑ w ∈ Finset.Icc (B + 1) K, (1 / 2 : ℝ) ^ w = (1 / 2 : ℝ) ^ B - (1 / 2 : ℝ) ^ K := by
        intro K
        induction K with
        | zero =>
          intro hBK; omega
        | succ K ihK =>
          intro hBK
          rcases eq_or_lt_of_le hBK with heq | hlt
          · rw [← heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          · have hsp : Finset.Icc (B + 1) (K + 1) =
                insert (K + 1) (Finset.Icc (B + 1) K) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ihK (by omega), pow_succ]
            ring
      have hgeo : ∑ w ∈ Finset.Icc (B + 1) (max r B), (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ B := by
        rw [htele (max r B) (le_max_right r B)]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (max r B) := by positivity
        linarith
      calc ∑ w ∈ (Finset.Icc 2 r).filter (fun w => ¬ w ≤ B), pTerm w
          ≤ ∑ w ∈ (Finset.Icc 2 r).filter (fun w => ¬ w ≤ B), (1 / 2 : ℝ) ^ w :=
            Finset.sum_le_sum fun w hw => hp_half w (Finset.mem_filter.1 hw).1
        _ ≤ ∑ w ∈ Finset.Icc (B + 1) (max r B), (1 / 2 : ℝ) ^ w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ => by positivity
        _ ≤ (1 / 2 : ℝ) ^ B := hgeo
        _ < ε / 2 := hB_tail
    linarith
  exact (hmono_prob.trans hsum_le).trans_lt hsplit

/-! ### Hoeffding + Union Bound for Maximum Satisfied Constraints -/

/-- Generic Hoeffding + union bound over all `2^n` Boolean assignments for `m` independent uniform
constraints whose single-constraint satisfaction probability is identically `p₀`. -/
theorem uniform_pi_max_sat_le_whp {α : Type*} [Fintype α] [Nonempty α]
    {n m : ℕ} (sat : (Fin n → Bool) → α → Prop) [∀ σ a, Decidable (sat σ a)]
    {p₀ γ : ℝ} (hγ : 0 ≤ γ)
    (hmean : ∀ σ : Fin n → Bool,
      ((Finset.univ.filter fun a : α => sat σ a).card : ℝ) / (Fintype.card α : ℝ) = p₀) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m => PMF.uniformOfFintype α).toOuterMeasure
      {ω | ∃ σ : Fin n → Bool,
        (p₀ + γ) * (m : ℝ) ≤
          ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)}).toReal ≤
      (2 : ℝ) ^ n * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
  classical
  let μ := Cslib.Probability.PMF.pi fun _ : Fin m => PMF.uniformOfFintype α
  have hcov :
      {ω : Fin m → α | ∃ σ : Fin n → Bool,
        (p₀ + γ) * (m : ℝ) ≤
          ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)} =
      ⋃ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
        {ω : Fin m → α | (p₀ + γ) * (m : ℝ) ≤
          ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)} := by
    ext ω; simp
  rw [hcov]
  refine (toOuterMeasure_biUnion_toReal_le μ _ _).trans ?_
  have heach : ∀ σ : Fin n → Bool,
      (μ.toOuterMeasure {ω : Fin m → α | (p₀ + γ) * (m : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)}).toReal ≤
      Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
    intro σ
    let score : Fin m → α → ℝ := fun _ a => if sat σ a then 1 else 0
    have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : Fin m => PMF.uniformOfFintype α) score
      (fun _ a _ => by dsimp [score]; split_ifs <;> simp) hγ
    have hinner : ∀ i : Fin m,
        ∑ a : α, (PMF.uniformOfFintype α a).toReal * score i a = p₀ := by
      intro _
      rw [← hmean σ]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, score,
        mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hmean_eq : (∑ i : Fin m, ∑ a : α, (PMF.uniformOfFintype α a).toReal * score i a) =
        (m : ℝ) * p₀ := by
      rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hscore_sum : ∀ ω : Fin m → α,
        (∑ i : Fin m, score i (ω i)) =
          ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ) := by
      intro ω
      simp [score]
    have hev : {ω : Fin m → α | (p₀ + γ) * (m : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)} =
        {ω : Fin m → α |
          (∑ i : Fin m, ∑ a : α, (PMF.uniformOfFintype α a).toReal * score i a) +
            (Fintype.card (Fin m) : ℝ) * γ ≤ ∑ i : Fin m, score i (ω i)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hmean_eq, hscore_sum, Fintype.card_fin]
      constructor <;> intro h <;> linarith
    rw [hev]
    simpa [Fintype.card_fin] using hhoeff
  calc ∑ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
          (μ.toOuterMeasure {ω | (p₀ + γ) * (m : ℝ) ≤
            ((Finset.univ.filter fun i : Fin m => sat σ (ω i)).card : ℝ)}).toReal
      ≤ ∑ _σ ∈ (Finset.univ : Finset (Fin n → Bool)), Real.exp (-2 * (m : ℝ) * γ ^ 2) :=
        Finset.sum_le_sum fun σ _ => heach σ
    _ = (2 : ℝ) ^ n * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
        simp [Fintype.card_bool, Fintype.card_fin]

theorem two_mul_exp_neg_two_lt_half : 2 * Real.exp (-2 : ℝ) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 2 := Real.exp_pos 2
  have hinv : (Real.exp 2)⁻¹ < 1 / 4 := by
    rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith
  linarith

/-- Single-equation satisfaction fraction for `KXOREq n k` is exactly `1 / 2`. -/
theorem kXOR_sat_mean {n k : ℕ} (hk : k ≤ n) (σ : Fin n → Bool) :
    ((Finset.univ.filter fun e : KXOREq n k => parityOn e.1.1 σ = e.2).card : ℝ) /
      (Fintype.card (KXOREq n k) : ℝ) = 1 / 2 := by
  have hcard : (Finset.univ.filter fun e : KXOREq n k => parityOn e.1.1 σ = e.2).card =
      Fintype.card { S : Finset (Fin n) // S.card = k } := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb h1
      have hae := (Finset.mem_filter.1 ha).2
      have hbe := (Finset.mem_filter.1 hb).2
      exact Prod.ext h1 (by rw [← hae, ← hbe, h1])
    · intro S _
      exact ⟨(S, parityOn S.1 σ), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have htot : Fintype.card (KXOREq n k) =
      Fintype.card { S : Finset (Fin n) // S.card = k } * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have hpos : (0 : ℝ) < Fintype.card { S : Finset (Fin n) // S.card = k } :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨defaultKSubset hk⟩)
  rw [hcard, htot, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Single-clause satisfaction fraction for `KClause n k` is exactly `1 - 1 / 2 ^ k`. -/
theorem kClause_sat_mean {n k : ℕ} (hk : k ≤ n) (σ : Fin n → Bool) :
    ((Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true).card : ℝ) /
      (Fintype.card (KClause n k) : ℝ) = 1 - 1 / (2 : ℝ) ^ k := by
  classical
  have hfal : (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = false).card =
      Fintype.card { S : Finset (Fin n) // S.card = k } := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c _ => c.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb h1
      have hfa : ∀ i : Fin k, a.2 i = !(σ (a.1.1.orderEmbOfFin a.1.2 i)) := by
        intro i
        have hnot : ¬ (a.toClause.eval σ = true) := by simp [(Finset.mem_filter.1 ha).2]
        rw [Clause.eval_eq_true_iff σ a.toClause] at hnot
        push Not at hnot
        have hi := hnot (a.1.1.orderEmbOfFin a.1.2 i, a.2 i) (by
          rw [KClause.toClause, List.mem_ofFn]; exact ⟨i, rfl⟩)
        cases hs : σ (a.1.1.orderEmbOfFin a.1.2 i) <;> cases hp : a.2 i <;> simp_all
      have hfb : ∀ i : Fin k, b.2 i = !(σ (b.1.1.orderEmbOfFin b.1.2 i)) := by
        intro i
        have hnot : ¬ (b.toClause.eval σ = true) := by simp [(Finset.mem_filter.1 hb).2]
        rw [Clause.eval_eq_true_iff σ b.toClause] at hnot
        push Not at hnot
        have hi := hnot (b.1.1.orderEmbOfFin b.1.2 i, b.2 i) (by
          rw [KClause.toClause, List.mem_ofFn]; exact ⟨i, rfl⟩)
        cases hs : σ (b.1.1.orderEmbOfFin b.1.2 i) <;> cases hp : b.2 i <;> simp_all
      refine Prod.ext h1 ?_
      funext i
      rw [hfa i, hfb i]
      cases a; cases b; simp only at h1; subst h1; rfl
    · intro S _
      refine ⟨(S, fun i => !(σ (S.1.orderEmbOfFin S.2 i))),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      cases h : (KClause.toClause (S, fun i => !(σ (S.1.orderEmbOfFin S.2 i)))).eval σ with
      | false => rfl
      | true =>
        rw [Clause.eval_eq_true_iff] at h
        obtain ⟨l, hl, hsat⟩ := h
        rw [KClause.toClause, List.mem_ofFn] at hl
        obtain ⟨i, rfl⟩ := hl
        simp at hsat
  have hsum : (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true).card +
      (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = false).card =
      Fintype.card (KClause n k) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true)
        (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = false) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true) ∪
        (Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = false) = Finset.univ := by
      ext c; simp
    rw [hunion, Finset.card_univ]
  have htot : Fintype.card (KClause n k) =
      Fintype.card { S : Finset (Fin n) // S.card = k } * 2 ^ k := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hposS : (0 : ℝ) < Fintype.card { S : Finset (Fin n) // S.card = k } :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨defaultKSubset hk⟩)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsat_real :
      ((Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true).card : ℝ) =
      (Fintype.card (KClause n k) : ℝ) -
        (Fintype.card { S : Finset (Fin n) // S.card = k } : ℝ) := by
    have hR : ((Finset.univ.filter fun c : KClause n k => c.toClause.eval σ = true).card : ℝ) +
        (Fintype.card { S : Finset (Fin n) // S.card = k } : ℝ) =
        (Fintype.card (KClause n k) : ℝ) := by
      rw [← hfal]; exact_mod_cast hsum
    linarith
  rw [hsat_real, htot]
  push_cast
  field_simp

/-- Combine two failure events each `< ε / 2` into a joint success probability `≥ 1 - ε`. -/
theorem prob_inter_ge_one_sub {α : Type*} (μ : PMF α) (E₁ E₂ : Set α) {ε : ℝ}
    (h1 : (μ.toOuterMeasure E₁ᶜ).toReal < ε / 2)
    (h2 : (μ.toOuterMeasure E₂ᶜ).toReal < ε / 2) :
    1 - ε ≤ (μ.toOuterMeasure (E₁ ∩ E₂)).toReal := by
  have hcompl : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hunion : (μ.toOuterMeasure (E₁ ∩ E₂)ᶜ).toReal ≤
      (μ.toOuterMeasure E₁ᶜ).toReal + (μ.toOuterMeasure E₂ᶜ).toReal := by
    rw [hcompl]
    exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le E₁ᶜ E₂ᶜ)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ (E₁ ∩ E₂)
  linarith

/-! ### Theorem `thm:randomLB` (`Applications.tex:21-46`) -/

/-- **Theorem `thm:randomLB`, Part 1 (`Applications.tex:24`)**: for every `k ≥ 6`, there exist
explicit constants `C ≥ 1` (`m = C * n`) and `κ > 0` such that a random `k`-XOR formula
`F ~ XOR(C * n, n, k)` is unsatisfiable and requires Semantic Cutting Planes (`sCP`) refutation
depth strictly greater than `κ * n` with probability tending to `1` as `n → ∞`. -/
theorem random_kXOR_scpDepth_lb_whp (k : ℕ) (hk6 : 6 ≤ k) :
    ∃ (C : ℕ) (κ : ℝ), 1 ≤ C ∧ 0 < κ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : k ≤ n),
        1 - ε ≤ ((randKXOR n (C * n) k hn).toOuterMeasure
          {ω | ¬ (xorSampleCNF ω).Satisfiable ∧
            ∀ D : SCPDAG (xorSampleCNF ω), κ * (n : ℝ) < (D.depth : ℝ)}).toReal := by
  classical
  obtain ⟨C, hC_eq⟩ : ∃ C : ℕ, C = 16 := ⟨16, rfl⟩
  have hC1 : 1 ≤ C := by omega
  let D : ℕ := 32 * ((3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (8 * (D : ℝ))
  refine ⟨C, κ, hC1, by dsimp [κ]; positivity, fun ε hε => ?_⟩
  obtain ⟨N_exp, hN_exp_k, hExp⟩ :=
    random_kXOR_boundaryExpander_whp k C hk6 hC1 (ε / 2) (half_pos hε)
  obtain ⟨N_sat, hN_sat⟩ : ∃ N_sat : ℕ, (1 / 2 : ℝ) ^ N_sat < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).1 (hM.trans hpow)]
  refine ⟨max (max N_exp N_sat) (2 * D), le_trans hN_exp_k (le_trans (le_max_left _ _)
    (le_max_left _ _)), fun n hn_ge hn => ?_⟩
  have hn_exp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_sat : N_sat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_2D : 2 * D ≤ n := le_trans (le_max_right _ _) hn_ge
  have hr_pos : 0 < n / D := Nat.div_pos (by omega) hD_pos
  let E₁ : Set (Fin (C * n) → KXOREq n k) :=
    {ω | IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω)) (n / D) ((3 / 5 : ℝ) + 3)}
  let E₂ : Set (Fin (C * n) → KXOREq n k) :=
    {ω | ¬ ∃ σ : Fin n → Bool,
      ((1 / 2 : ℝ) + 1 / 4) * ((C * n : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin (C * n) => parityOn (ω i).1.1 σ = (ω i).2).card : ℝ)}
  have hfail1 : ((randKXOR n (C * n) k hn).toOuterMeasure E₁ᶜ).toReal < ε / 2 :=
    hExp n hn_exp hn
  have hfail2 : ((randKXOR n (C * n) k hn).toOuterMeasure E₂ᶜ).toReal < ε / 2 := by
    have : Nonempty (KXOREq n k) := ⟨(defaultKSubset hn, false)⟩
    have hhoeff := uniform_pi_max_sat_le_whp (α := KXOREq n k) (n := n) (m := C * n)
      (fun σ e => parityOn e.1.1 σ = e.2) (p₀ := 1 / 2) (γ := 1 / 4) (by norm_num)
      (kXOR_sat_mean hn)
    have hcompl_eq : E₂ᶜ = {ω | ∃ σ : Fin n → Bool,
        ((1 / 2 : ℝ) + 1 / 4) * ((C * n : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun i : Fin (C * n) =>
            parityOn (ω i).1.1 σ = (ω i).2).card : ℝ)} := by
      ext ω; simp [E₂]
    rw [hcompl_eq]
    have hexp_eq : (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2) =
        (2 * Real.exp (-2 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      rw [hC_eq]; push_cast; ring
    have hlt_half : (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * (1 / 4 : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) ^ n := by
      rw [hexp_eq]
      exact pow_le_pow_left₀ (by positivity) two_mul_exp_neg_two_lt_half.le n
    have hlt_eps : (1 / 2 : ℝ) ^ n < ε / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat
    exact (hhoeff.trans hlt_half).trans_lt hlt_eps
  have hinter := prob_inter_ge_one_sub (randKXOR n (C * n) k hn) E₁ E₂ hfail1 hfail2
  refine hinter.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ω hω => ?_))
  rcases hω with ⟨hE₁, hE₂⟩
  refine ⟨?_, fun D_dag => ?_⟩
  · rintro ⟨σ, hσ⟩
    apply hE₂
    refine ⟨σ, ?_⟩
    rw [xorSampleCNF, eval_paritySystemCNF_eq_true_iff] at hσ
    have hall : (Finset.univ.filter fun i : Fin (C * n) =>
        parityOn (ω i).1.1 σ = (ω i).2) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmem : (ω i).toParityEq ∈ xorSampleToParitySystem ω := by
        rw [xorSampleToParitySystem, List.mem_ofFn]; exact ⟨i, rfl⟩
      exact hσ _ hmem
    rw [hall, Finset.card_univ, Fintype.card_fin]
    have hpos : (0 : ℝ) ≤ ((C * n : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hlb := scpDepth_expander_ge (xorSampleToParitySystem ω)
      (by norm_num : (0 : ℝ) ≤ 3 / 5) hE₁ ⟨D_dag, le_rfl⟩
    have hdiv : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
      have h1 : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hD_pos
      have h2 : n ≤ 2 * D * (n / D) := by
        have : 1 ≤ n / D := hr_pos
        nlinarith
      have h2R : (n : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by exact_mod_cast h2
      rw [div_le_iff₀ (by positivity)]; linarith
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
    have hstrict : κ * (n : ℝ) < (3 / 5 : ℝ) * ((n / D : ℕ) : ℝ) / 2 := by
      dsimp [κ]
      have h3 : (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 ≤
          (3 / 5 : ℝ) * ((n / D : ℕ) : ℝ) / 2 := by gcongr
      have h4 : (1 / (8 * (D : ℝ))) * (n : ℝ) < (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 := by
        have hnum : (1 / 8 : ℝ) < 3 / 20 := by norm_num
        have hpos_nd : 0 < (n : ℝ) / (D : ℝ) := div_pos hn_posR hDR
        have hL : (1 / (8 * (D : ℝ))) * (n : ℝ) = (1 / 8 : ℝ) * ((n : ℝ) / (D : ℝ)) := by ring
        have hR : (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 =
            (3 / 20 : ℝ) * ((n : ℝ) / (D : ℝ)) := by ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_right hnum hpos_nd
      exact h4.trans_le h3
    rw [mul_comm] at hlb
    exact hstrict.trans_le hlb

/-- **Theorem `thm:randomLB`, Part 2 (`Applications.tex:25`)**: for every `k ≥ 6`, there exist
explicit constants `C ≥ 1` (`m = C * n`) and `κ > 0` such that a random `k`-CNF formula
`F ~ F(C * n, n, k)` is unsatisfiable and requires Semantic Cutting Planes (`sCP`) refutation
depth strictly greater than `κ * n` with probability tending to `1` as `n → ∞`. -/
theorem random_kCNF_scpDepth_lb_whp (k : ℕ) (hk6 : 6 ≤ k) :
    ∃ (C : ℕ) (κ : ℝ), 1 ≤ C ∧ 0 < κ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (hn : k ≤ n),
        1 - ε ≤ ((randKCNF n (C * n) k hn).toOuterMeasure
          {ω | ¬ (kCNFSampleToCNF ω).Satisfiable ∧
            ∀ D : SCPDAG (kCNFSampleToCNF ω), κ * (n : ℝ) < (D.depth : ℝ)}).toReal := by
  classical
  obtain ⟨C, hC_eq⟩ : ∃ C : ℕ, C = 4 * 2 ^ (2 * k) := ⟨_, rfl⟩
  let D : ℕ := 32 * ((3 * C) ^ 5 * 3 ^ (5 * k) * k ^ 6)
  have hC1 : 1 ≤ C := Nat.succ_le_of_lt (by rw [hC_eq]; positivity)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let κ : ℝ := 1 / (8 * (D : ℝ))
  refine ⟨C, κ, hC1, by dsimp [κ]; positivity, fun ε hε => ?_⟩
  obtain ⟨N_exp, hN_exp_k, hExp⟩ :=
    random_kXOR_boundaryExpander_whp k C hk6 hC1 (ε / 2) (half_pos hε)
  obtain ⟨N_sat, hN_sat⟩ : ∃ N_sat : ℕ, (1 / 2 : ℝ) ^ N_sat < ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨M, ?_⟩
    have hpow : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).1 (hM.trans hpow)]
  refine ⟨max (max N_exp N_sat) (2 * D), le_trans hN_exp_k (le_trans (le_max_left _ _)
    (le_max_left _ _)), fun n hn_ge hn => ?_⟩
  have hn_exp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_sat : N_sat ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
  have hn_2D : 2 * D ≤ n := le_trans (le_max_right _ _) hn_ge
  have hr_pos : 0 < n / D := Nat.div_pos (by omega) hD_pos
  let push : (Fin (C * n) → KClause n k) → (Fin (C * n) → KXOREq n k) :=
    fun ω i => kClauseToKXOR (ω i)
  let E₁ : Set (Fin (C * n) → KClause n k) :=
    {ω | IsBoundaryExpander (constraintGraph (xorSampleToParitySystem (push ω)))
      (n / D) ((3 / 5 : ℝ) + 3)}
  let E₂ : Set (Fin (C * n) → KClause n k) :=
    {ω | ¬ ∃ σ : Fin n → Bool,
      ((1 - 1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ (k + 1)) * ((C * n : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun i : Fin (C * n) => (ω i).toClause.eval σ = true).card : ℝ)}
  have hfail1 : ((randKCNF n (C * n) k hn).toOuterMeasure E₁ᶜ).toReal < ε / 2 := by
    have hmap_eq : (randKCNF n (C * n) k hn).toOuterMeasure E₁ᶜ =
        (randKXOR n (C * n) k hn).toOuterMeasure
          {ω | ¬ IsBoundaryExpander (constraintGraph (xorSampleToParitySystem ω))
            (n / D) ((3 / 5 : ℝ) + 3)} := by
      rw [← randKCNF_map_eq_randKXOR (by omega : 0 < k) hn, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap_eq]
    exact hExp n hn_exp hn
  have hfail2 : ((randKCNF n (C * n) k hn).toOuterMeasure E₂ᶜ).toReal < ε / 2 := by
    have : Nonempty (KClause n k) := ⟨(defaultKSubset hn, fun _ => false)⟩
    have hhoeff := uniform_pi_max_sat_le_whp (α := KClause n k) (n := n) (m := C * n)
      (fun σ c => c.toClause.eval σ = true)
      (p₀ := 1 - 1 / (2 : ℝ) ^ k) (γ := 1 / (2 : ℝ) ^ (k + 1)) (by positivity)
      (kClause_sat_mean hn)
    have hcompl_eq : E₂ᶜ = {ω | ∃ σ : Fin n → Bool,
        ((1 - 1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ (k + 1)) * ((C * n : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun i : Fin (C * n) =>
            (ω i).toClause.eval σ = true).card : ℝ)} := by
      ext ω; simp [E₂]
    rw [hcompl_eq]
    have hexp_eq :
        (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) ^ 2) =
        (2 * Real.exp (-2 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      have hC_cast : ((C * n : ℕ) : ℝ) = 4 * ((2 : ℝ) ^ k) ^ 2 * (n : ℝ) := by
        rw [hC_eq]; push_cast; rw [mul_comm 2 k, pow_mul]
      rw [hC_cast, pow_succ]
      field_simp
      ring
    have hlt_half :
        (2 : ℝ) ^ n * Real.exp (-2 * ((C * n : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) ^ 2) ≤
        (1 / 2 : ℝ) ^ n := by
      rw [hexp_eq]
      exact pow_le_pow_left₀ (by positivity) two_mul_exp_neg_two_lt_half.le n
    have hlt_eps : (1 / 2 : ℝ) ^ n < ε / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_sat).trans_lt hN_sat
    exact (hhoeff.trans hlt_half).trans_lt hlt_eps
  have hinter := prob_inter_ge_one_sub (randKCNF n (C * n) k hn) E₁ E₂ hfail1 hfail2
  refine hinter.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun ω hω => ?_))
  rcases hω with ⟨hE₁, hE₂⟩
  refine ⟨?_, fun D_dag => ?_⟩
  · rintro ⟨σ, hσ⟩
    apply hE₂
    refine ⟨σ, ?_⟩
    have hall : (Finset.univ.filter fun i : Fin (C * n) => (ω i).toClause.eval σ = true) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmem : (ω i).toClause ∈ kCNFSampleToCNF ω := by
        rw [kCNFSampleToCNF, List.mem_ofFn]; exact ⟨i, rfl⟩
      exact (CNF.eval_eq_true_iff _ _).1 hσ _ hmem
    rw [hall, Finset.card_univ, Fintype.card_fin]
    have hfrac : (1 - 1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ (k + 1) < 1 := by
      rw [pow_succ]
      have : 1 / ((2 : ℝ) ^ k * 2) < 1 / (2 : ℝ) ^ k := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        linarith
      linarith
    have hpos : (0 : ℝ) < ((C * n : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (by omega) (by omega))
    nlinarith
  · obtain ⟨D_xor, hD_xor⟩ := scpRefutableInDepth_kCNF_to_kXOR ω ⟨D_dag, le_rfl⟩
    have hlb := scpDepth_expander_ge (xorSampleToParitySystem (push ω))
      (by norm_num : (0 : ℝ) ≤ 3 / 5) hE₁ ⟨D_xor, le_rfl⟩
    have hdiv : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n / D : ℕ) : ℝ) := by
      have h1 : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hD_pos
      have h2 : n ≤ 2 * D * (n / D) := by
        have : 1 ≤ n / D := hr_pos
        nlinarith
      have h2R : (n : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by exact_mod_cast h2
      rw [div_le_iff₀ (by positivity)]; linarith
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
    have hstrict : κ * (n : ℝ) < (3 / 5 : ℝ) * ((n / D : ℕ) : ℝ) / 2 := by
      dsimp [κ]
      have h3 : (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 ≤
          (3 / 5 : ℝ) * ((n / D : ℕ) : ℝ) / 2 := by gcongr
      have h4 : (1 / (8 * (D : ℝ))) * (n : ℝ) < (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 := by
        have hnum : (1 / 8 : ℝ) < 3 / 20 := by norm_num
        have hpos_nd : 0 < (n : ℝ) / (D : ℝ) := div_pos hn_posR hDR
        have hL : (1 / (8 * (D : ℝ))) * (n : ℝ) = (1 / 8 : ℝ) * ((n : ℝ) / (D : ℝ)) := by ring
        have hR : (3 / 5 : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) / 2 =
            (3 / 20 : ℝ) * ((n : ℝ) / (D : ℝ)) := by ring
        rw [hL, hR]
        exact mul_lt_mul_of_pos_right hnum hpos_nd
      exact h4.trans_le h3
    have hD_cast : (D_xor.depth : ℝ) ≤ (D_dag.depth : ℝ) := Nat.cast_le.2 hD_xor
    rw [mul_comm] at hlb
    exact (hstrict.trans_le hlb).trans_le hD_cast

end Papers.arxiv_2102_05019
