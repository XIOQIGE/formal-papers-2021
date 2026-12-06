module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2107_13809.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# From One Relation to Directed Graphs: Core Counting Lower Bounds (Section 5.3, Part 1)

This module formalizes the first half of Section 5.3 (`mpartition_arxiv.tex:661-733`) of Barsukov
and Kanté (`arXiv:2107.13809`), establishing the domain blow-up lower bound between ternary
`⋆`-structures (`σ̃ = {R(·,·,·)}`) and binary `⋆`-graphs:

* `CoreStruct`, `CoreClass`, `cardCoreClasses`, `cardG2` (`|𝒢_2^n|`), and `cardG3` (`|𝒢_3^n|`):
  homomorphic-equivalence (equivalently isomorphism) classes of `n`-element core `(⋆, σ)`-structures
  (`mpartition_arxiv.tex:673-676`), together with the loop restriction `core_dirGraph_loop_ne_star`
  (`mpartition_arxiv.tex:674`) and exact isomorphism bridge `coreClass_eq_iff_iso`;
* `lem_3to2many` and `lem_3to2many_nat` (Lemma 5.6 / `lem:3to2many`, `mpartition_arxiv.tex:678`):
  `|𝒢_3^n| ≥ |𝒢_2^n| · 3^{n(n - 1)^2 - 1}` for every positive integer `n`;
* `cor_3to2many` (Corollary 5.7, `mpartition_arxiv.tex:724`): for all `n, m ∈ ℕ`, if
  `|𝒢_3^n| < |𝒢_2^m|`, then `m > √(n(n - 1)^2 - 1)` (and `(n : ℝ) * (n - 1)^2 - 1 < (m : ℝ)^2`).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib

/-- Single ternary relation signature `σ̃ = {R(·,·,·)}` (`mpartition_arxiv.tex:669`). -/
abbrev ternarySig : FinSignature := FinSignature.singleRelSig 3

/-- Core `(⋆, σ)`-structures on the canonical `n`-element domain `Fin n`
(`mpartition_arxiv.tex:673-675`). -/
@[expose] def CoreStruct (σ : FinSignature) (n : ℕ) : Type :=
  { s : RelStruct σ.arity PosetStar (Fin n) // s.IsCore }

/-- Setoid of homomorphic equivalence on `n`-element core `(⋆, σ)`-structures. -/
@[expose] def coreSetoid (σ : FinSignature) (n : ℕ) : Setoid (CoreStruct σ n) where
  r A B := A.1.HomEquiv B.1
  iseqv :=
    { refl := fun A ↦ RelStruct.HomEquiv.refl A.1
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Class `𝒢_σ^n` of `n`-element core `(⋆, σ)`-structures modulo homomorphic equivalence
(equivalently up to isomorphism, see `coreClass_eq_iff_iso`; `mpartition_arxiv.tex:673-675`). -/
@[expose] def CoreClass (σ : FinSignature) (n : ℕ) : Type :=
  Quotient (coreSetoid σ n)

/-- Two `n`-element core `(⋆, σ)`-structures represent the same class in `CoreClass σ n` iff they
are homomorphically equivalent, and iff they are isomorphic (`mpartition_arxiv.tex:288,673`). -/
theorem coreClass_eq_iff_iso {σ : FinSignature} {n : ℕ} (A B : CoreStruct σ n) :
    (Quotient.mk (coreSetoid σ n) A = Quotient.mk (coreSetoid σ n) B ↔ A.1.HomEquiv B.1) ∧
    (A.1.HomEquiv B.1 ↔ Nonempty (A.1.Iso B.1)) :=
  ⟨Quotient.eq, ⟨fun h ↦ A.2.iso_of_homEquiv B.2 h, fun ⟨e⟩ ↦ e.homEquiv⟩⟩

/-- Canonical bijection between `RelStruct σ.arity PosetStar (Fin n)` and its interpretation table.
-/
def relStructEquivTable (σ : FinSignature) (n : ℕ) :
    RelStruct σ.arity PosetStar (Fin n) ≃
      ((i : Fin σ.numRels) → (Fin (σ.arity i) → Fin n) → PosetStar) where
  toFun s := s.interp
  invFun f := ⟨f⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

/-- Finite cardinality instance on `RelStruct σ.arity PosetStar (Fin n)`. -/
local instance instFintypeRelStructStar (σ : FinSignature) (n : ℕ) :
    Fintype (RelStruct σ.arity PosetStar (Fin n)) :=
  Fintype.ofEquiv _ (relStructEquivTable σ n).symm

/-- Finite cardinality instance on `CoreStruct σ n`. -/
noncomputable local instance instFintypeCoreStruct (σ : FinSignature) (n : ℕ) :
    Fintype (CoreStruct σ n) :=
  let := Classical.decPred fun s : RelStruct σ.arity PosetStar (Fin n) ↦ s.IsCore
  Subtype.fintype _

/-- Finite cardinality instance on `CoreClass σ n`. -/
noncomputable instance instFintypeCoreClass (σ : FinSignature) (n : ℕ) :
    Fintype (CoreClass σ n) := by
  classical
  exact Quotient.fintype (coreSetoid σ n)

/-- Every finite core `(⋆, σ)`-structure `G` with `G.numVerts = n` represents a unique class in
`CoreClass σ n`, and every class arises from such a structure. -/
theorem exists_coreClass_rep {σ : FinSignature} {n : ℕ} (G : FinRelStruct σ PosetStar)
    (hn : G.numVerts = n) (hcore : G.struct.IsCore) :
    ∃ A : CoreStruct σ n, Nonempty (G.struct.Iso A.1) := by
  rcases G with ⟨m, s⟩
  dsimp at hn hcore
  subst hn
  exact ⟨⟨s, hcore⟩, ⟨RelStruct.Iso.refl s⟩⟩

/-- Number `|𝒢_σ^n|` of pairwise homomorphically inequivalent `n`-element core `(⋆, σ)`-structures.
-/
noncomputable def cardCoreClasses (σ : FinSignature) (n : ℕ) : ℕ :=
  Fintype.card (CoreClass σ n)

/-- Cardinality `|𝒢_2^n|` of the class of pairwise homomorphically inequivalent `n`-element core
`⋆`-graphs (`mpartition_arxiv.tex:673`). -/
noncomputable abbrev cardG2 (n : ℕ) : ℕ :=
  cardCoreClasses FinSignature.dirGraphSig n

/-- Cardinality `|𝒢_3^n|` of the class of pairwise homomorphically inequivalent `n`-element core
ternary `⋆`-structures (`mpartition_arxiv.tex:674-675`). -/
noncomputable abbrev cardG3 (n : ℕ) : ℕ :=
  cardCoreClasses ternarySig n

private theorem card_posetStar : Fintype.card PosetStar = 3 := rfl

/-- Loop property of core `⋆`-graphs on `n ≥ 2` vertices (`mpartition_arxiv.tex:674`): no vertex `x`
can have `E^G(x, x) = ⋆`, because the constant map `fun _ ↦ x` would be a non-bijective
endomorphism. -/
theorem core_dirGraph_loop_ne_star {n : ℕ} (hn : 2 ≤ n)
    (G : CoreStruct FinSignature.dirGraphSig n) (x : Fin n) :
    G.1.interp 0 ![x, x] ≠ .star := by
  intro hstar
  let f : G.1.Hom G.1 :=
    { toFun := fun _ ↦ x
      map_rel' := fun r t ↦ by
        obtain rfl : r = 0 := Fin.eq_zero r
        have hcomp : (fun _ ↦ x) ∘ t = ![x, x] := by ext s; fin_cases s <;> rfl
        rw [hcomp, hstar]
        exact le_top }
  have hinj := (G.2 f).injective
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hinj rfl
  have hv : (0 : ℕ) = 1 := congrArg Fin.val h01
  omega

private theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ x : Fin n, f x = x := by
  have hge : ∀ k : ℕ, ∀ hk : k < n, k ≤ (f ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (f ⟨k, by omega⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hf (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      omega
  have hle : ∀ d k : ℕ, ∀ hk : k < n, n - 1 - k = d → (f ⟨k, hk⟩).1 ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk_eq : k = n - 1 := by omega
      have hlt := (f ⟨k, hk⟩).2
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have h2 : (f ⟨k, hk⟩).1 < (f ⟨k + 1, hk1⟩).1 :=
        hf (show (⟨k, hk⟩ : Fin n) < ⟨k + 1, hk1⟩ from Nat.lt_succ_self k)
      omega
  intro ⟨k, hk⟩
  exact Fin.ext (le_antisymm (hle (n - 1 - k) k hk rfl) (hge k hk))

/-- For every `n : ℕ`, `1 ≤ |𝒢_2^n|` (`mpartition_arxiv.tex:730`), witnessed by the rigid linear
order `⋆`-graph `E(i, j) = if i < j then ⋆ else 0`. -/
theorem one_le_cardG2 (n : ℕ) : 1 ≤ cardG2 n := by
  let lin : RelStruct FinSignature.dirGraphSig.arity PosetStar (Fin n) :=
    { interp := fun _ t ↦ if t 0 < t 1 then .star else .zero }
  have hcore : lin.IsCore := by
    intro f
    have hsm : StrictMono f := by
      intro x y hxy
      have hrel := f.map_rel 0 ![x, y]
      dsimp [lin] at hrel
      simp only [hxy, ↓reduceIte] at hrel
      by_cases hfxy : f x < f y
      · exact hfxy
      · simp only [hfxy, ↓reduceIte] at hrel
        exact absurd hrel (by decide)
    have hid : (f : Fin n → Fin n) = _root_.id := funext (strictMono_fin_eq_id hsm)
    rw [hid]
    exact Function.bijective_id
  have : Nonempty (CoreClass FinSignature.dirGraphSig n) :=
    ⟨Quotient.mk (coreSetoid FinSignature.dirGraphSig n) ⟨lin, hcore⟩⟩
  exact Fintype.card_pos

/-- Upper bound `|𝒢_2^m| ≤ 3^{m^2}` for every `m : ℕ` (`mpartition_arxiv.tex:728-730`). -/
theorem cardG2_le_three_pow_sq (m : ℕ) : cardG2 m ≤ 3 ^ (m ^ 2) := by
  classical
  let := instFintypeRelStructStar FinSignature.dirGraphSig m
  have h1 : Fintype.card (CoreClass FinSignature.dirGraphSig m) ≤
      Fintype.card (CoreStruct FinSignature.dirGraphSig m) :=
    Fintype.card_le_of_surjective (Quotient.mk (coreSetoid FinSignature.dirGraphSig m))
      (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩)
  have h2 : Fintype.card (CoreStruct FinSignature.dirGraphSig m) ≤
      Fintype.card (RelStruct FinSignature.dirGraphSig.arity PosetStar (Fin m)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h3 : Fintype.card (RelStruct FinSignature.dirGraphSig.arity PosetStar (Fin m)) =
      3 ^ (m ^ 2) := by
    rw [Fintype.card_congr (relStructEquivTable FinSignature.dirGraphSig m)]
    simp [card_posetStar, sq]
  exact (h1.trans h2).trans h3.le

private theorem cardCoreClasses_singleRel_zero {k : ℕ} (hk : 1 ≤ k) :
    cardCoreClasses (FinSignature.singleRelSig k) 0 = 1 := by
  let s0 : RelStruct (FinSignature.singleRelSig k).arity PosetStar (Fin 0) :=
    ⟨fun _ t ↦ Fin.elim0 (t ⟨0, hk⟩)⟩
  have hcore : s0.IsCore := fun f ↦
    ⟨fun x ↦ Fin.elim0 x, fun y ↦ Fin.elim0 y⟩
  have hsub : Subsingleton (CoreClass (FinSignature.singleRelSig k) 0) :=
    ⟨Quotient.ind₂ fun a b ↦ Quotient.sound
      ⟨⟨Fin.elim0, fun _ t ↦ Fin.elim0 (t ⟨0, hk⟩)⟩,
       ⟨Fin.elim0, fun _ t ↦ Fin.elim0 (t ⟨0, hk⟩)⟩⟩⟩
  have : Unique (CoreClass (FinSignature.singleRelSig k) 0) :=
    { default := Quotient.mk _ ⟨s0, hcore⟩
      uniq := fun x ↦ Subsingleton.elim x _ }
  exact Fintype.card_unique

private theorem cardCoreClasses_singleRel_one (k : ℕ) :
    cardCoreClasses (FinSignature.singleRelSig k) 1 = 3 := by
  let mkS (v : PosetStar) : CoreStruct (FinSignature.singleRelSig k) 1 :=
    ⟨⟨fun _ _ ↦ v⟩, fun f ↦
      ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩
  let φ : PosetStar → CoreClass (FinSignature.singleRelSig k) 1 :=
    fun v ↦ Quotient.mk _ (mkS v)
  have hbij : Bijective φ := by
    refine ⟨fun v₁ v₂ h ↦ ?_, Quotient.ind fun ⟨s, _⟩ ↦ ?_⟩
    · obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ : (mkS v₁).1.HomEquiv (mkS v₂).1 := Quotient.exact h
      exact le_antisymm (f₁.map_rel 0 (fun _ ↦ 0)) (f₂.map_rel 0 (fun _ ↦ 0))
    · refine ⟨s.interp 0 (fun _ ↦ 0), Quotient.sound ?_⟩
      have heq : ∀ r t, s.interp r t = s.interp 0 (fun _ ↦ 0) := fun r t ↦ by
        obtain rfl : r = 0 := Fin.eq_zero r
        congr 1; funext j; exact Subsingleton.elim (t j) 0
      exact ⟨⟨_root_.id, fun r t ↦ (heq r t).symm.le⟩,
        ⟨_root_.id, fun r t ↦ (heq r t).le⟩⟩
  exact (Fintype.card_of_bijective hbij).symm.trans card_posetStar

private theorem cardG2_two_mul_three_le_cardG3_two :
    cardG2 2 * 3 ≤ cardG3 2 := by
  classical
  -- Step 1: `cardG2 2 ≤ 36` since both loops avoid `.star`.
  have hG2 : cardG2 2 ≤ 36 := by
    have hq : cardG2 2 ≤ Fintype.card (CoreStruct FinSignature.dirGraphSig 2) :=
      Fintype.card_le_of_surjective (Quotient.mk (coreSetoid FinSignature.dirGraphSig 2))
        (fun q ↦ Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩)
    let enc (G : CoreStruct FinSignature.dirGraphSig 2) :
        Bool × Bool × PosetStar × PosetStar :=
      (G.1.interp 0 ![0, 0] == .one, G.1.interp 0 ![1, 1] == .one,
       G.1.interp 0 ![0, 1], G.1.interp 0 ![1, 0])
    have hinj : Injective enc := by
      intro G₁ G₂ h
      have h00_1 := core_dirGraph_loop_ne_star (by decide) G₁ 0
      have h00_2 := core_dirGraph_loop_ne_star (by decide) G₂ 0
      have h11_1 := core_dirGraph_loop_ne_star (by decide) G₁ 1
      have h11_2 := core_dirGraph_loop_ne_star (by decide) G₂ 1
      have he00 : (G₁.1.interp 0 ![0, 0] == .one) = (G₂.1.interp 0 ![0, 0] == .one) :=
        congrArg Prod.fst h
      have he11 : (G₁.1.interp 0 ![1, 1] == .one) = (G₂.1.interp 0 ![1, 1] == .one) :=
        congrArg (fun p ↦ p.2.1) h
      have he01 : G₁.1.interp 0 ![0, 1] = G₂.1.interp 0 ![0, 1] :=
        congrArg (fun p ↦ p.2.2.1) h
      have he10 : G₁.1.interp 0 ![1, 0] = G₂.1.interp 0 ![1, 0] :=
        congrArg (fun p ↦ p.2.2.2) h
      refine Subtype.ext (RelStruct.ext (funext fun r ↦ funext fun t ↦ ?_))
      obtain rfl : r = 0 := Fin.eq_zero r
      have ht : t = ![t 0, t 1] := by ext s; fin_cases s <;> rfl
      rw [ht]
      generalize t 0 = a, t 1 = b
      fin_cases a <;> fin_cases b
      · cases h1 : G₁.1.interp 0 ![0, 0] <;> cases h2 : G₂.1.interp 0 ![0, 0] <;>
          simp_all
      · exact he01
      · exact he10
      · cases h1 : G₁.1.interp 0 ![1, 1] <;> cases h2 : G₂.1.interp 0 ![1, 1] <;>
          simp_all
    have hcard : Fintype.card (Bool × Bool × PosetStar × PosetStar) = 36 := by
      simp [card_posetStar]
    exact hq.trans ((Fintype.card_le_of_injective enc hinj).trans hcard.le)
  -- Step 2: `729 = 3^6 ≤ cardG3 2` by fixing `R(0,0,0) = 0`, `R(1,1,1) = 1`, and varying the 6
  -- non-constant triples freely over `{0, 1, ⋆}`.
  let S₂ : Finset (Fin 3 → Fin 2) :=
    Finset.univ.filter fun t ↦ ¬ (t 0 = t 1 ∧ t 1 = t 2)
  have hS₂ : S₂.card = 6 := by
    let diag : Finset (Fin 3 → Fin 2) := {fun _ ↦ 0, fun _ ↦ 1}
    have hdisj : Disjoint S₂ diag := by
      rw [Finset.disjoint_left]
      intro t ht hd
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [diag, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact ht ⟨rfl, rfl⟩
    have hunion : S₂ ∪ diag = Finset.univ := by
      ext t
      simp only [Finset.mem_union, S₂, Finset.mem_filter, Finset.mem_univ, true_and, diag,
        Finset.mem_insert, Finset.mem_singleton, iff_true]
      by_cases h : t 0 = t 1 ∧ t 1 = t 2
      · right
        rcases h with ⟨h01, h12⟩
        rcases Fin.eq_zero_or_eq_succ (t 0) with h0 | ⟨j, h0⟩
        · left; ext s; fin_cases s <;> simp_all
        · obtain rfl : j = 0 := Fin.eq_zero j
          right; ext s; fin_cases s <;> simp_all
      · exact Or.inl h
    have hdiag : diag.card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact absurd (congrFun h 0) (by decide)
    have huniv : (Finset.univ : Finset (Fin 3 → Fin 2)).card = 8 := by simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, huniv, hdiag] at hsum
    omega
  let mkB (α : S₂ → PosetStar) : RelStruct ternarySig.arity PosetStar (Fin 2) :=
    { interp := fun _ t ↦
        if ht : t ∈ S₂ then α ⟨t, ht⟩
        else if t 0 = 0 then .zero else .one }
  have hrig : ∀ (α β : S₂ → PosetStar) (f : (mkB α).Hom (mkB β)), ∀ x, f x = x := by
    intro α β f x
    have h0n : (fun _ : Fin 3 ↦ (0 : Fin 2)) ∉ S₂ := by simp [S₂]
    have h1n : (fun _ : Fin 3 ↦ (1 : Fin 2)) ∉ S₂ := by simp [S₂]
    have hf0n : f ∘ (fun _ : Fin 3 ↦ (0 : Fin 2)) ∉ S₂ := by simp [S₂]
    have hf1n : f ∘ (fun _ : Fin 3 ↦ (1 : Fin 2)) ∉ S₂ := by simp [S₂]
    have hr0 := f.map_rel 0 (fun _ ↦ 0)
    have hr1 := f.map_rel 0 (fun _ ↦ 1)
    simp only [mkB, h0n, h1n, hf0n, hf1n, ↓reduceDIte, Function.comp_apply, ↓reduceIte,
      one_ne_zero] at hr0 hr1
    fin_cases x
    · by_cases h : f 0 = 0
      · exact h
      · simp only [h, ↓reduceIte] at hr0; exact absurd hr0 (by decide)
    · by_cases h : f 1 = 0
      · simp only [h, ↓reduceIte] at hr1; exact absurd hr1 (by decide)
      · rcases Fin.eq_zero_or_eq_succ (f 1) with hf1 | ⟨j, hf1⟩
        · exact absurd hf1 h
        · obtain rfl : j = 0 := Fin.eq_zero j; exact hf1
  let ψ (α : S₂ → PosetStar) : CoreClass ternarySig 2 :=
    Quotient.mk _ ⟨mkB α, fun f ↦ by
      have hid : (f : Fin 2 → Fin 2) = _root_.id := funext (hrig α α f)
      rw [hid]; exact Function.bijective_id⟩
  have hψ_inj : Injective ψ := by
    intro α β h
    obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ : (mkB α).HomEquiv (mkB β) := Quotient.exact h
    funext ⟨t, ht⟩
    have hc1 : f₁ ∘ t = t := funext fun s ↦ hrig α β f₁ (t s)
    have hc2 : f₂ ∘ t = t := funext fun s ↦ hrig β α f₂ (t s)
    have h1 := f₁.map_rel 0 t; rw [hc1] at h1
    have h2 := f₂.map_rel 0 t; rw [hc2] at h2
    simp only [mkB, ht, ↓reduceDIte] at h1 h2
    exact le_antisymm h1 h2
  have hG3 : 729 ≤ cardG3 2 := by
    have hcard : Fintype.card (S₂ → PosetStar) = 729 := by
      simp [card_posetStar, hS₂]
    exact hcard ▸ Fintype.card_le_of_injective ψ hψ_inj
  omega

/-- Flip `0 ↔ 1` (`1 - E^G(a, a)` in `mpartition_arxiv.tex:693`). -/
private def oppLoop : PosetStar → PosetStar
  | .zero => .one
  | _ => .zero

private theorem not_le_oppLoop {e : PosetStar} (he : e ≠ .star) :
    ¬ e ≤ oppLoop e ∧ ¬ oppLoop e ≤ e := by
  cases e <;> simp_all [oppLoop]

private theorem oppLoop_eq_of_ne {e₁ e₂ : PosetStar} (h₁ : e₁ ≠ .star) (h₂ : e₂ ≠ .star)
    (hne : e₁ ≠ e₂) : oppLoop e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [oppLoop]

/-- Free triple set of cardinality `n(n - 1)^2 - 1` for `n ≥ 3` in the proof of Lemma 5.6
(`mpartition_arxiv.tex:699-704`). -/
private def freeTriples {n : ℕ} (hn : 3 ≤ n) : Finset (Fin 3 → Fin n) :=
  let _ : NeZero n := ⟨by omega⟩
  let tSpec : Fin 3 → Fin n := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  Finset.univ.filter fun t ↦
    t 0 ≠ 0 ∧ ¬ (t 0 = t 1 ∧ t 1 = t 2) ∧ ¬ (t 1 ≠ 0 ∧ t 2 = 0) ∧ t ≠ tSpec

private theorem card_freeTriples {n : ℕ} (hn : 3 ≤ n) :
    (freeTriples hn).card = n * (n - 1) ^ 2 - 1 := by
  have : NeZero n := ⟨by omega⟩
  let tSpec : Fin 3 → Fin n := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  let A₁ : Finset (Fin 3 → Fin n) := Finset.univ.filter fun t ↦ t 0 = 0
  let A₂ : Finset (Fin 3 → Fin n) := Finset.univ.filter fun t ↦ t 0 ≠ 0 ∧ t 0 = t 1 ∧ t 1 = t 2
  let A₃ : Finset (Fin 3 → Fin n) := Finset.univ.filter fun t ↦ t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ t 2 = 0
  let A₄ : Finset (Fin 3 → Fin n) := {tSpec}
  have hA₁ : A₁.card = n ^ 2 := by
    let e : Fin n × Fin n ≃ A₁ :=
      { toFun := fun p ↦ ⟨![0, p.1, p.2], by simp [A₁]⟩
        invFun := fun t ↦ (t.1 1, t.1 2)
        left_inv := fun ⟨x, y⟩ ↦ rfl
        right_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
          have ht0 : t 0 = 0 := (Finset.mem_filter.mp ht).2
          ext s; fin_cases s <;> simp [ht0] }
    simpa [sq] using (Fintype.card_congr e).symm
  have hcard_nz : Fintype.card { x : Fin n // x ≠ 0 } = n - 1 := by simp
  have hA₂ : A₂.card = n - 1 := by
    let e : { x : Fin n // x ≠ 0 } ≃ A₂ :=
      { toFun := fun x ↦ ⟨![x.1, x.1, x.1], by simp [A₂, x.2]⟩
        invFun := fun t ↦ ⟨t.1 0, (Finset.mem_filter.mp t.2).2.1⟩
        left_inv := fun ⟨x, _⟩ ↦ rfl
        right_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
          obtain ⟨_, h01, h12⟩ := (Finset.mem_filter.mp ht).2
          ext s; fin_cases s <;> simp [h01, ← h12] }
    have hc := (Fintype.card_congr e).symm
    simpa [hcard_nz] using hc
  have hA₃ : A₃.card = (n - 1) ^ 2 := by
    let e : { x : Fin n // x ≠ 0 } × { y : Fin n // y ≠ 0 } ≃ A₃ :=
      { toFun := fun p ↦ ⟨![p.1.1, p.2.1, 0], by simp [A₃, p.1.2, p.2.2]⟩
        invFun := fun t ↦
          (⟨t.1 0, (Finset.mem_filter.mp t.2).2.1⟩, ⟨t.1 1, (Finset.mem_filter.mp t.2).2.2.1⟩)
        left_inv := fun ⟨⟨x, _⟩, ⟨y, _⟩⟩ ↦ rfl
        right_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
          obtain ⟨_, _, ht2⟩ := (Finset.mem_filter.mp ht).2
          ext s; fin_cases s <;> simp [ht2] }
    have hc := (Fintype.card_congr e).symm
    simpa [Fintype.card_prod, hcard_nz, sq] using hc
  have hA₄ : A₄.card = 1 := Finset.card_singleton tSpec
  have hd12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun t h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun t h12 h3 ↦ by
    obtain ⟨ht0, _, ht2⟩ := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ht0 (Finset.mem_filter.mp h1).2
    · obtain ⟨_, h01, h12'⟩ := (Finset.mem_filter.mp h2).2
      exact ht0 (h01.trans (h12'.trans ht2))
  have hd1234 : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := Finset.disjoint_left.mpr fun t h123 h4 ↦ by
    rw [Finset.mem_singleton.mp h4] at h123
    rcases Finset.mem_union.mp h123 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · have h10 : (⟨1, by omega⟩ : Fin n) = 0 := (Finset.mem_filter.mp h1).2
        exact Nat.one_ne_zero (congrArg Fin.val h10)
      · have h12 : (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := (Finset.mem_filter.mp h2).2.2.2
        have hv : (1 : ℕ) = 2 := congrArg Fin.val h12; omega
    · have h20 : (⟨2, by omega⟩ : Fin n) = 0 := (Finset.mem_filter.mp h3).2.2.2
      have hv : (2 : ℕ) = 0 := congrArg Fin.val h20; omega
  have hfixed_card : (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card = n ^ 2 + (n - 1) + (n - 1) ^ 2 + 1 := by
    rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, hA₁, hA₂, hA₃, hA₄]
  have hdisj_free : Disjoint (freeTriples hn) (A₁ ∪ A₂ ∪ A₃ ∪ A₄) := by
    rw [Finset.disjoint_left]
    intro t hf ha
    obtain ⟨h1, h2, h3, h4⟩ := (Finset.mem_filter.mp hf).2
    simp only [A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ha
    tauto
  have hunion_all : freeTriples hn ∪ (A₁ ∪ A₂ ∪ A₃ ∪ A₄) = Finset.univ := by
    ext t
    simp only [freeTriples, A₁, A₂, A₃, A₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, iff_true]
    tauto
  have huniv : (Finset.univ : Finset (Fin 3 → Fin n)).card = n ^ 3 := by simp
  have hsum := Finset.card_union_of_disjoint hdisj_free
  rw [hunion_all, huniv, hfixed_card] at hsum
  have hpos1 : 1 ≤ n := by omega
  have hpos2 : 1 ≤ n * (n - 1) ^ 2 := by
    have : 2 ≤ n - 1 := by omega
    nlinarith
  zify [hpos1, hpos2] at hsum ⊢
  linarith

/-- Construction of the ternary structure `G_3 ∈ 𝒢_G` associated to `G ∈ 𝒢_2^n` and free-triple
assignment `α` (`mpartition_arxiv.tex:688-698`). -/
private def buildG3 {n : ℕ} (hn : 3 ≤ n) (G : CoreStruct FinSignature.dirGraphSig n)
    (α : freeTriples hn → PosetStar) : RelStruct ternarySig.arity PosetStar (Fin n) where
  interp _ t :=
    let _ : NeZero n := ⟨by omega⟩
    if h1 : t 0 = 0 then G.1.interp 0 ![t 1, t 2]
    else if h2 : t 0 = t 1 ∧ t 1 = t 2 then oppLoop (G.1.interp 0 ![0, 0])
    else if h3 : t 1 ≠ 0 ∧ t 2 = 0 then (if t 0 < t 1 then .star else .zero)
    else if h4 : t = ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] then .star
    else α ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2, h3, h4⟩⟩

private theorem hom_buildG3_rigid {n : ℕ} (hn : 3 ≤ n)
    (G₁ G₂ : CoreStruct FinSignature.dirGraphSig n)
    (α₁ : freeTriples hn → PosetStar) (α₂ : freeTriples hn → PosetStar)
    (h : (buildG3 hn G₁ α₁).Hom (buildG3 hn G₂ α₂)) :
    (∀ x : Fin n, h x = x) ∧ Nonempty (G₁.1.Hom G₂.1) := by
  have : NeZero n := ⟨by omega⟩
  have he1 : G₁.1.interp 0 ![0, 0] ≠ .star := core_dirGraph_loop_ne_star (by omega) G₁ 0
  have he2 : G₂.1.interp 0 ![0, 0] ≠ .star := core_dirGraph_loop_ne_star (by omega) G₂ 0
  have hloop_eval : ∀ (G : CoreStruct FinSignature.dirGraphSig n) (α : freeTriples hn → PosetStar)
      (x : Fin n), (buildG3 hn G α).interp 0 ![x, x, x] =
        if x = 0 then G.1.interp 0 ![0, 0] else oppLoop (G.1.interp 0 ![0, 0]) := by
    intro G α x
    dsimp [buildG3]
    by_cases hx : x = 0 <;> simp [hx]
  -- Step 1: `E^{G₁}(0, 0) = E^{G₂}(0, 0)` (`mpartition_arxiv.tex:710-714`).
  have he_eq : G₁.1.interp 0 ![0, 0] = G₂.1.interp 0 ![0, 0] := by
    by_contra hne
    have hopp : oppLoop (G₁.1.interp 0 ![0, 0]) = G₂.1.interp 0 ![0, 0] :=
      oppLoop_eq_of_ne he1 he2 hne
    have hmap0 : ∀ x : Fin n, x ≠ 0 → h x = 0 := by
      intro x hx
      have hrel := h.map_rel 0 ![x, x, x]
      have hc : h ∘ ![x, x, x] = ![h x, h x, h x] := by ext s; fin_cases s <;> rfl
      rw [hc, hloop_eval, hloop_eval] at hrel
      simp only [hx, ↓reduceIte, hopp] at hrel
      by_contra hhx
      simp only [hhx, ↓reduceIte] at hrel
      exact (not_le_oppLoop he2).1 hrel
    let tSpec : Fin 3 → Fin n := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
    have h1nz : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun e ↦ Nat.one_ne_zero (congrArg Fin.val e)
    have h2nz : (⟨2, by omega⟩ : Fin n) ≠ 0 :=
      fun e ↦ by have hv : (2 : ℕ) = 0 := congrArg Fin.val e; omega
    have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ :=
      fun e ↦ by have hv : (1 : ℕ) = 2 := congrArg Fin.val e; omega
    have htval : (buildG3 hn G₁ α₁).interp 0 tSpec = .star := by
      have h0s : tSpec 0 = ⟨1, by omega⟩ := rfl
      have h2f : ¬ (tSpec 0 = tSpec 1 ∧ tSpec 1 = tSpec 2) := fun h' ↦ h12 h'.2
      have h3f : ¬ (tSpec 1 ≠ 0 ∧ tSpec 2 = 0) := fun h' ↦ h2nz h'.2
      have h4t : tSpec = ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := rfl
      dsimp only [buildG3]
      simp only [h2f, h3f, ↓reduceDIte]
      split_ifs with h0'
      · exact absurd (h0s.symm.trans h0') h1nz
      · rfl
    have hct : h ∘ tSpec = ![0, 0, 0] := by
      ext s; fin_cases s <;> simp [tSpec, hmap0 _ h1nz, hmap0 _ h2nz]
    have hrel := h.map_rel 0 tSpec
    rw [htval, hct, hloop_eval] at hrel
    simp only [↓reduceIte, posetStar_star_le_iff] at hrel
    exact he2 hrel
  -- Step 2: `h 0 = 0` and `∀ x ≠ 0, h x ≠ 0` by the loop property (`mpartition_arxiv.tex:714-715`).
  have hh0 : h 0 = 0 := by
    have hrel := h.map_rel 0 ![0, 0, 0]
    have hc : h ∘ ![(0 : Fin n), 0, 0] = ![h 0, h 0, h 0] := by ext s; fin_cases s <;> rfl
    rw [hc, hloop_eval, hloop_eval] at hrel
    simp only [↓reduceIte, he_eq] at hrel
    by_contra hh0
    simp only [hh0, ↓reduceIte] at hrel
    exact (not_le_oppLoop he2).1 hrel
  have hhnz : ∀ x : Fin n, x ≠ 0 → h x ≠ 0 := by
    intro x hx hhx
    have hrel := h.map_rel 0 ![x, x, x]
    have hc : h ∘ ![x, x, x] = ![0, 0, 0] := by ext s; fin_cases s <;> simp [hhx]
    rw [hc, hloop_eval, hloop_eval] at hrel
    simp only [hx, ↓reduceIte, he_eq] at hrel
    exact (not_le_oppLoop he2).2 hrel
  -- Step 3: `h` is strictly monotone by the linear ordering property (`mpartition_arxiv.tex:715`).
  have hsm : StrictMono h := by
    intro x y hxy
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y ≠ 0 := fun hy ↦ by subst hy; exact lt_irrefl _ hxy
      rw [hh0]
      exact Nat.pos_of_ne_zero fun e ↦ hhnz y hy0 (Fin.ext e)
    · have hy0 : y ≠ 0 := fun hy ↦ by subst hy; exact Nat.not_lt_zero x.1 hxy
      have hrel := h.map_rel 0 ![x, y, 0]
      have hc : h ∘ ![x, y, 0] = ![h x, h y, 0] := by ext s; fin_cases s <;> simp [hh0]
      have heval0 : ∀ (G : CoreStruct FinSignature.dirGraphSig n)
          (α : freeTriples hn → PosetStar) (u v : Fin n), u ≠ 0 → v ≠ 0 →
          (buildG3 hn G α).interp 0 ![u, v, 0] = if u < v then .star else .zero := by
        intro G α u v hu hv
        dsimp only [buildG3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq, hu, hv,
          not_false_eq_true, and_false, and_true, ↓reduceDIte]
        by_cases hlt : u < v <;> simp [hlt]
      have hlhs : (buildG3 hn G₁ α₁).interp 0 ![x, y, 0] = .star := by
        rw [heval0 G₁ α₁ x y hx0 hy0]; simp [hxy]
      have hrhs : (buildG3 hn G₂ α₂).interp 0 ![h x, h y, 0] =
          if h x < h y then .star else .zero :=
        heval0 G₂ α₂ (h x) (h y) (hhnz x hx0) (hhnz y hy0)
      rw [hc, hlhs, hrhs] at hrel
      split_ifs at hrel with hlt
      · exact hlt
      · exact absurd hrel (by decide)
  have hid : ∀ x : Fin n, h x = x := strictMono_fin_eq_id hsm
  -- Step 4: the identity map is a homomorphism `G₁ → G₂` (`mpartition_arxiv.tex:715-716`).
  refine ⟨hid, ⟨⟨_root_.id, fun r t ↦ ?_⟩⟩⟩
  obtain rfl : r = 0 := Fin.eq_zero r
  have ht : t = ![t 0, t 1] := by ext s; fin_cases s <;> rfl
  have hrel := h.map_rel 0 ![0, t 0, t 1]
  have hc : h ∘ ![0, t 0, t 1] = ![0, t 0, t 1] := by ext s; fin_cases s <;> simp [hid]
  rw [hc] at hrel
  dsimp [buildG3] at hrel
  simpa [← ht] using hrel

/-- Natural-number form of **Lemma 5.6 (`lem:3to2many`, `mpartition_arxiv.tex:678`)**:
`|𝒢_3^n| ≥ |𝒢_2^n| · 3^{n(n - 1)^2 - 1}` for every `n ≥ 1` (and for `n ≥ 2` the exponent
`n * (n - 1) ^ 2 - 1` is non-truncated). -/
theorem lem_3to2many_nat {n : ℕ} (hn : 1 ≤ n) :
    cardG2 n * 3 ^ (n * (n - 1) ^ 2 - 1) ≤ cardG3 n := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    have hdir : FinSignature.dirGraphSig = FinSignature.singleRelSig 2 := rfl
    simp [cardG2, cardG3, ternarySig, hdir, cardCoreClasses_singleRel_one]
  · by_cases hn2 : n = 2
    · subst hn2
      simpa using cardG2_two_mul_three_le_cardG3_two
    · have hn3 : 3 ≤ n := by omega
      let Φ (p : CoreClass FinSignature.dirGraphSig n × (freeTriples hn3 → PosetStar)) :
          CoreClass ternarySig n :=
        Quotient.mk _ ⟨buildG3 hn3 p.1.out p.2, fun f ↦ by
          have hid : (f : Fin n → Fin n) = _root_.id :=
            funext (hom_buildG3_rigid hn3 p.1.out p.1.out p.2 p.2 f).1
          rw [hid]; exact Function.bijective_id⟩
      have hΦ_inj : Injective Φ := by
        rintro ⟨c₁, α₁⟩ ⟨c₂, α₂⟩ h
        obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ :
            (buildG3 hn3 c₁.out α₁).HomEquiv (buildG3 hn3 c₂.out α₂) := Quotient.exact h
        obtain ⟨hid₁, hg₁⟩ := hom_buildG3_rigid hn3 c₁.out c₂.out α₁ α₂ f₁
        obtain ⟨hid₂, hg₂⟩ := hom_buildG3_rigid hn3 c₂.out c₁.out α₂ α₁ f₂
        have hc : c₁ = c₂ := by
          rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
          exact Quotient.sound ⟨hg₁, hg₂⟩
        subst hc
        refine Prod.ext rfl (funext fun ⟨t, ht⟩ ↦ ?_)
        obtain ⟨ht1, ht2, ht3, ht4⟩ := (Finset.mem_filter.mp ht).2
        have heval : ∀ α : freeTriples hn3 → PosetStar,
            (buildG3 hn3 c₁.out α).interp 0 t = α ⟨t, ht⟩ := fun α ↦ by
          dsimp only [buildG3]
          simp only [ht1, ht2, ht3, ht4, ↓reduceDIte]
        have hc1 : f₁ ∘ t = t := funext fun s ↦ hid₁ (t s)
        have hc2 : f₂ ∘ t = t := funext fun s ↦ hid₂ (t s)
        have hr1 := f₁.map_rel 0 t; rw [hc1, heval, heval] at hr1
        have hr2 := f₂.map_rel 0 t; rw [hc2, heval, heval] at hr2
        exact le_antisymm hr1 hr2
      have hcard : Fintype.card
          (CoreClass FinSignature.dirGraphSig n × (freeTriples hn3 → PosetStar)) =
          cardG2 n * 3 ^ (n * (n - 1) ^ 2 - 1) := by
        simp [Fintype.card_prod, cardG2, cardCoreClasses, card_posetStar, card_freeTriples hn3]
      exact hcard ▸ Fintype.card_le_of_injective Φ hΦ_inj

/-- **Lemma 5.6 (`lem:3to2many`, `mpartition_arxiv.tex:678`)**: for every positive integer `n ≥ 1`,
`|𝒢_3^n| ≥ |𝒢_2^n| · 3^{n(n - 1)^2 - 1}` (evaluated over `ℝ` with exact integer exponent
`n(n - 1)^2 - 1 ∈ ℤ`, including `3^{-1}` at `n = 1`). -/
theorem lem_3to2many {n : ℕ} (hn : 1 ≤ n) :
    (cardG2 n : ℝ) * (3 : ℝ) ^ ((n : ℤ) * ((n : ℤ) - 1) ^ 2 - 1) ≤ (cardG3 n : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : cardG2 1 = 3 := cardCoreClasses_singleRel_one 2
    have h3 : cardG3 1 = 3 := cardCoreClasses_singleRel_one 3
    rw [h2, h3]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    have hpos1 : 1 ≤ n := hn
    have hpos2 : 1 ≤ n * (n - 1) ^ 2 := by
      have : 1 ≤ n - 1 := by omega
      nlinarith
    have hexp : (n : ℤ) * ((n : ℤ) - 1) ^ 2 - 1 = ((n * (n - 1) ^ 2 - 1 : ℕ) : ℤ) := by
      push_cast [hpos1, hpos2]
      rfl
    rw [hexp, zpow_natCast]
    exact_mod_cast lem_3to2many_nat hn

/-- **Corollary 5.7 (`mpartition_arxiv.tex:724`)**: for all `n, m ∈ ℕ`, if `|𝒢_3^n| < |𝒢_2^m|`,
then `(n : ℝ) * (n - 1)^2 - 1 < (m : ℝ)^2` and `√(n(n - 1)^2 - 1) < m`. -/
theorem cor_3to2many (n m : ℕ) (h : cardG3 n < cardG2 m) :
    (n : ℝ) * ((n : ℝ) - 1) ^ 2 - 1 < (m : ℝ) ^ 2 ∧
      √((n : ℝ) * ((n : ℝ) - 1) ^ 2 - 1) < (m : ℝ) := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    have hg20 : cardG2 0 = 1 := cardCoreClasses_singleRel_zero (by decide)
    rw [hg20] at h
    by_cases hn0 : n = 0
    · subst hn0
      have hg30 : cardG3 0 = 1 := cardCoreClasses_singleRel_zero (by decide)
      omega
    · have h1 := one_le_cardG2 n
      have h2 := lem_3to2many_nat (n := n) (by omega)
      have hp : 1 ≤ 3 ^ (n * (n - 1) ^ 2 - 1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hsq : (n : ℝ) * ((n : ℝ) - 1) ^ 2 - 1 < (m : ℝ) ^ 2 := by
    by_cases hn2 : n < 2
    · interval_cases n <;> norm_num <;> nlinarith
    · have hn_ge : 2 ≤ n := by omega
      have h3pow : 3 ^ (n * (n - 1) ^ 2 - 1) < 3 ^ (m ^ 2) := calc
        3 ^ (n * (n - 1) ^ 2 - 1)
          = 1 * 3 ^ (n * (n - 1) ^ 2 - 1) := (one_mul _).symm
        _ ≤ cardG2 n * 3 ^ (n * (n - 1) ^ 2 - 1) :=
            Nat.mul_le_mul_right _ (one_le_cardG2 n)
        _ ≤ cardG3 n := lem_3to2many_nat (by omega)
        _ < cardG2 m := h
        _ ≤ 3 ^ (m ^ 2) := cardG2_le_three_pow_sq m
      have hlt_nat : n * (n - 1) ^ 2 - 1 < m ^ 2 := by
        by_contra hge
        exact Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (by omega)) h3pow
      have hpos1 : 1 ≤ n := by omega
      have hpos2 : 1 ≤ n * (n - 1) ^ 2 := by
        have : 1 ≤ n - 1 := by omega
        nlinarith
      have hlt_r : ((n * (n - 1) ^ 2 - 1 : ℕ) : ℝ) < ((m ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      have hlhs : ((n * (n - 1) ^ 2 - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) ^ 2 - 1 := by
        rw [Nat.cast_sub hpos2, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpos1, Nat.cast_one]
      simpa [hlhs] using hlt_r
  exact ⟨hsq, (Real.sqrt_lt' hm_r).mpr hsq⟩

end Papers.arxiv_2107_13809
