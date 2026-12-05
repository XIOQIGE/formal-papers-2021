module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal

/-!
# Finite Double Boolean Operations, Primary Extensions, and Preimages

Formalization of the finite-operation and primary ideal/filter results in Section 3 of
Howlader–Banerjee, *Topological Representation of Double Boolean Algebras* (`arXiv:2103.11387`,
`2021-03-21`), under standard Lean axioms.

## Main declarations

- `finInf`, `finSup`, `finBSup`, `finBInf`, `toInfSubalgebra_finInf`, `toSupSubalgebra_finSup`,
  `toInfSubalgebra_finBSup`, `toSupSubalgebra_finBInf`, `finBSup_infPart`, `finBInf_supPart`,
  `finiteBMeet_singleton_counterexample`, `finInf_dbaLE_finBSup_le_finSup`,
  `finInf_dbaLE_finBInf_le_finSup`: nonempty finite dBa operations with singleton/insert/order
  API, projections to `InfSubalgebra` and `SupSubalgebra`, repaired idempotence conditions,
  explicit singleton counterexample, and finite sandwich bounds.
- `exists_le_primaryIdeal`, `exists_le_primaryFilter`: extension of proper ideals and filters to
  primary ideals and filters.
- `hom_map_dbaLE`, `comapPrimaryIdeal`, `comapPrimaryFilter`, `mapPrimaryIdeal`,
  `mapPrimaryFilter`, `mapPrimaryIdeal_comapPrimaryIdeal`, `mapPrimaryFilter_comapPrimaryFilter`,
  `comapPrimaryIdeal_mapPrimaryIdeal`, `comapPrimaryFilter_mapPrimaryFilter`: order preservation,
  preimages, quasi-isomorphism images, and round-trip identities for primary ideals and filters.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`):
  - §3: `finInf`, `finSup`, `finBSup`, `finBInf` (`Notation \ref{finite boolean join and meet}`),
    `finBSup_infPart`, `finBInf_supPart`, `finiteBMeet_singleton_counterexample`
    (`Note \ref{finite-B-meet}`), `finInf_dbaLE_finBSup_le_finSup`,
    `finInf_dbaLE_finBInf_le_finSup` (`Proposition \ref{relation of join and meet}`),
    `exists_le_primaryIdeal`, `exists_le_primaryFilter` (`Theorem \ref{primary ideal thorem}`),
    `hom_map_dbaLE`, `comapPrimaryIdeal`, `comapPrimaryFilter`, `mapPrimaryIdeal`,
    `mapPrimaryFilter` (`Proposition \ref{inv-img-prim}`).

## Formalization Notes

- Discrepancy in `Note \ref{finite-B-meet}` (`arXiv:2103.11387`, lines 930–933):
  `finBSup B ∈ D_⊓` and `finBInf B ∈ D_⊔` require either `2 ≤ B.card` or every element of `B`
  lies in `D_⊓` (respectively `D_⊔`); disproved for arbitrary singletons `{p}` on a genuine
  `ObjOrientedProtoconcept` algebra (`finiteBMeet_singleton_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Order Concept
open scoped Order.DoubleBooleanAlgebra

/-! ### Section 3: Nonempty finite dBa operations and finite meet-join bounds -/

section FiniteOps

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Lift a binary operation on `α` to `Option α` with `none` acting as a two-sided identity. -/
def optBinOp {α : Type*} (op : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some x, some y => some (op x y)

/-- Commutativity of `optBinOp` lifted from a commutative binary operation. -/
theorem optBinOp_comm {α : Type*} (op : α → α → α) (hcomm : ∀ x y : α, op x y = op y x) :
    Std.Commutative (optBinOp op) where
  comm x y := by
    cases x <;> cases y <;> simp [optBinOp, hcomm]

/-- Associativity of `optBinOp` lifted from an associative binary operation. -/
theorem optBinOp_assoc {α : Type*} (op : α → α → α)
    (hassoc : ∀ x y z : α, op x (op y z) = op (op x y) z) :
    Std.Associative (optBinOp op) where
  assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp [optBinOp, hassoc]

/-- Associativity of the derived Boolean join `bSup` in a double Boolean algebra. -/
theorem bSup_assoc (x y z : D) :
    DoubleBooleanAlgebra.bSup x (DoubleBooleanAlgebra.bSup y z) =
      DoubleBooleanAlgebra.bSup (DoubleBooleanAlgebra.bSup x y) z := by
  simp only [DoubleBooleanAlgebra.bSup_def, DoubleBooleanAlgebra.neg_neg_inf,
    DoubleBooleanAlgebra.inf_assoc]

/-- Associativity of the derived Boolean meet `bInf` in a double Boolean algebra. -/
theorem bInf_assoc (x y z : D) :
    DoubleBooleanAlgebra.bInf x (DoubleBooleanAlgebra.bInf y z) =
      DoubleBooleanAlgebra.bInf (DoubleBooleanAlgebra.bInf x y) z := by
  simp only [DoubleBooleanAlgebra.bInf_def, DoubleBooleanAlgebra.opp_opp_sup,
    DoubleBooleanAlgebra.sup_assoc]

/-- Fold a commutative associative binary operation over a finite subset of `D`, defaulting to
`⊥` on the empty set. -/
def finDbaFold (op : D → D → D) (hcomm : ∀ x y : D, op x y = op y x)
    (hassoc : ∀ x y z : D, op x (op y z) = op (op x y) z) (B : Finset D) : D :=
  let _ : Std.Commutative (optBinOp op) := optBinOp_comm op hcomm
  let _ : Std.Associative (optBinOp op) := optBinOp_assoc op hassoc
  (Finset.fold (optBinOp op) none some B).getD ⊥

private lemma finDbaFold_singleton (op : D → D → D) (hcomm : ∀ x y : D, op x y = op y x)
    (hassoc : ∀ x y z : D, op x (op y z) = op (op x y) z) (a : D) :
    finDbaFold op hcomm hassoc {a} = a := by
  let _ : Std.Commutative (optBinOp op) := optBinOp_comm op hcomm
  let _ : Std.Associative (optBinOp op) := optBinOp_assoc op hassoc
  change (Finset.fold (optBinOp op) none some {a}).getD ⊥ = a
  rw [Finset.fold_singleton]
  rfl

private lemma finDbaFold_insert (op : D → D → D) (hcomm : ∀ x y : D, op x y = op y x)
    (hassoc : ∀ x y z : D, op x (op y z) = op (op x y) z) [DecidableEq D]
    {a : D} {B : Finset D} (ha : a ∉ B) (hB : B.Nonempty) :
    finDbaFold op hcomm hassoc (insert a B) = op a (finDbaFold op hcomm hassoc B) := by
  let _ : Std.Commutative (optBinOp op) := optBinOp_comm op hcomm
  let _ : Std.Associative (optBinOp op) := optBinOp_assoc op hassoc
  have hsome : ∃ y, Finset.fold (optBinOp op) none some B = some y := by
    obtain ⟨b, hb⟩ := hB
    rw [← Finset.insert_erase hb, Finset.fold_insert (Finset.notMem_erase b B)]
    cases Finset.fold (optBinOp op) none some (B.erase b) with
    | none => exact ⟨b, rfl⟩
    | some z => exact ⟨op b z, rfl⟩
  obtain ⟨y, hy⟩ := hsome
  change (Finset.fold (optBinOp op) none some (insert a B)).getD ⊥ =
    op a ((Finset.fold (optBinOp op) none some B).getD ⊥)
  rw [Finset.fold_insert ha, hy]
  rfl

/-- Finite meet $\sqcap B$ of a nonempty finite subset `B : Finset D`. -/
def finInf (B : Finset D) : D :=
  finDbaFold (· ⊓ ·) DoubleBooleanAlgebra.inf_comm DoubleBooleanAlgebra.inf_assoc B

/-- Finite join $\sqcup B$ of a nonempty finite subset `B : Finset D`. -/
def finSup (B : Finset D) : D :=
  finDbaFold (· ⊔ ·) DoubleBooleanAlgebra.sup_comm DoubleBooleanAlgebra.sup_assoc B

/-- Finite Boolean join $\vee B$ of a nonempty finite subset `B : Finset D`. -/
def finBSup (B : Finset D) : D :=
  finDbaFold DoubleBooleanAlgebra.bSup DoubleBooleanAlgebra.bSup_comm bSup_assoc B

/-- Finite Boolean meet $\wedge B$ of a nonempty finite subset `B : Finset D`. -/
def finBInf (B : Finset D) : D :=
  finDbaFold DoubleBooleanAlgebra.bInf DoubleBooleanAlgebra.bInf_comm bInf_assoc B

@[simp, grind =] theorem finInf_singleton (a : D) : finInf ({a} : Finset D) = a :=
  finDbaFold_singleton _ DoubleBooleanAlgebra.inf_comm DoubleBooleanAlgebra.inf_assoc a

@[simp, grind =] theorem finSup_singleton (a : D) : finSup ({a} : Finset D) = a :=
  finDbaFold_singleton _ DoubleBooleanAlgebra.sup_comm DoubleBooleanAlgebra.sup_assoc a

@[simp, grind =] theorem finBSup_singleton (a : D) : finBSup ({a} : Finset D) = a :=
  finDbaFold_singleton _ DoubleBooleanAlgebra.bSup_comm bSup_assoc a

@[simp, grind =] theorem finBInf_singleton (a : D) : finBInf ({a} : Finset D) = a :=
  finDbaFold_singleton _ DoubleBooleanAlgebra.bInf_comm bInf_assoc a

@[simp] theorem finInf_insert [DecidableEq D] {a : D} {B : Finset D} (ha : a ∉ B)
    (hB : B.Nonempty) : finInf (insert a B) = a ⊓ finInf B :=
  finDbaFold_insert _ DoubleBooleanAlgebra.inf_comm DoubleBooleanAlgebra.inf_assoc ha hB

@[simp] theorem finSup_insert [DecidableEq D] {a : D} {B : Finset D} (ha : a ∉ B)
    (hB : B.Nonempty) : finSup (insert a B) = a ⊔ finSup B :=
  finDbaFold_insert _ DoubleBooleanAlgebra.sup_comm DoubleBooleanAlgebra.sup_assoc ha hB

@[simp] theorem finBSup_insert [DecidableEq D] {a : D} {B : Finset D} (ha : a ∉ B)
    (hB : B.Nonempty) : finBSup (insert a B) = DoubleBooleanAlgebra.bSup a (finBSup B) :=
  finDbaFold_insert _ DoubleBooleanAlgebra.bSup_comm bSup_assoc ha hB

@[simp] theorem finBInf_insert [DecidableEq D] {a : D} {B : Finset D} (ha : a ∉ B)
    (hB : B.Nonempty) : finBInf (insert a B) = DoubleBooleanAlgebra.bInf a (finBInf B) :=
  finDbaFold_insert _ DoubleBooleanAlgebra.bInf_comm bInf_assoc ha hB

/-- Projection of `finInf B` into the Boolean algebra `InfSubalgebra D`. -/
theorem toInfSubalgebra_finInf {B : Finset D} (hB : B.Nonempty) :
    DoubleBooleanAlgebra.toInfSubalgebra (finInf B) =
      B.inf DoubleBooleanAlgebra.toInfSubalgebra := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finInf_insert ha hs, Finset.inf_insert, ← ih hs]
      apply DoubleBooleanAlgebra.InfSubalgebra.ext
      simp only [DoubleBooleanAlgebra.toInfSubalgebra_coe,
        DoubleBooleanAlgebra.InfSubalgebra.coe_inf, DoubleBooleanAlgebra.inf_idem_inf,
        DoubleBooleanAlgebra.inf_self_inf, DoubleBooleanAlgebra.inf_inf_self]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp [Finset.inf_singleton]

/-- Projection of `finSup B` into the Boolean algebra `SupSubalgebra D`. -/
theorem toSupSubalgebra_finSup {B : Finset D} (hB : B.Nonempty) :
    DoubleBooleanAlgebra.toSupSubalgebra (finSup B) =
      B.sup DoubleBooleanAlgebra.toSupSubalgebra := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finSup_insert ha hs, Finset.sup_insert, ← ih hs]
      apply DoubleBooleanAlgebra.SupSubalgebra.ext
      simp only [DoubleBooleanAlgebra.toSupSubalgebra_coe,
        DoubleBooleanAlgebra.SupSubalgebra.coe_sup, DoubleBooleanAlgebra.sup_idem_sup,
        DoubleBooleanAlgebra.sup_self_sup, DoubleBooleanAlgebra.sup_sup_self]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp [Finset.sup_singleton]

/-- Projection of `finBSup B` into the Boolean algebra `InfSubalgebra D`. -/
theorem toInfSubalgebra_finBSup {B : Finset D} (hB : B.Nonempty) :
    DoubleBooleanAlgebra.toInfSubalgebra (finBSup B) =
      B.sup DoubleBooleanAlgebra.toInfSubalgebra := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finBSup_insert ha hs, Finset.sup_insert, ← ih hs]
      apply DoubleBooleanAlgebra.InfSubalgebra.ext
      simp only [DoubleBooleanAlgebra.toInfSubalgebra_coe,
        DoubleBooleanAlgebra.InfSubalgebra.coe_sup, DoubleBooleanAlgebra.bSup_def,
        DoubleBooleanAlgebra.neg_inf_self, DoubleBooleanAlgebra.neg_inf_neg_self]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp [Finset.sup_singleton]

/-- Projection of `finBInf B` into the Boolean algebra `SupSubalgebra D`. -/
theorem toSupSubalgebra_finBInf {B : Finset D} (hB : B.Nonempty) :
    DoubleBooleanAlgebra.toSupSubalgebra (finBInf B) =
      B.inf DoubleBooleanAlgebra.toSupSubalgebra := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finBInf_insert ha hs, Finset.inf_insert, ← ih hs]
      apply DoubleBooleanAlgebra.SupSubalgebra.ext
      simp only [DoubleBooleanAlgebra.toSupSubalgebra_coe,
        DoubleBooleanAlgebra.SupSubalgebra.coe_inf, DoubleBooleanAlgebra.bInf_def,
        DoubleBooleanAlgebra.opp_sup_self, DoubleBooleanAlgebra.opp_sup_opp_self]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp [Finset.inf_singleton]

/-- Every element `a ∈ B` bounds `finInf B` from above in Wille's quasi-order. -/
theorem finInf_dbaLE_of_mem {B : Finset D} {a : D} (ha : a ∈ B) : finInf B ⊑ a := by
  classical
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finInf_singleton]
    exact DoubleBooleanAlgebra.dbaLE_refl a
  · obtain ⟨b, hb, hba⟩ := hnt.exists_ne a
    have hBe : (B.erase a).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩⟩
    rw [← Finset.insert_erase ha, finInf_insert (Finset.notMem_erase a B) hBe]
    exact DoubleBooleanAlgebra.inf_dbaLE_left a (finInf (B.erase a))

/-- If `x ⊑ a` for all `a ∈ B` (`B` nonempty), then `x ⊓ x ⊑ finInf B`. -/
theorem infPart_dbaLE_finInf {B : Finset D} (hB : B.Nonempty) {x : D}
    (hx : ∀ a ∈ B, x ⊑ a) : x ⊓ x ⊑ finInf B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finInf_insert ha hs]
      have hxa : x ⊑ a := hx a (Finset.mem_insert_self a s)
      have hxs : x ⊓ x ⊑ finInf s := ih hs fun b hb ↦ hx b (Finset.mem_insert_of_mem hb)
      have hle := DoubleBooleanAlgebra.inf_dbaLE_inf hxa hxs
      rwa [DoubleBooleanAlgebra.inf_inf_self] at hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using DoubleBooleanAlgebra.dbaLE_trans (DoubleBooleanAlgebra.inf_dbaLE_left x x)
        (hx a (Finset.mem_singleton_self a))

/-- Every element `a ∈ B` bounds `finSup B` from below in Wille's quasi-order. -/
theorem dbaLE_finSup_of_mem {B : Finset D} {a : D} (ha : a ∈ B) : a ⊑ finSup B := by
  classical
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finSup_singleton]
    exact DoubleBooleanAlgebra.dbaLE_refl a
  · obtain ⟨b, hb, hba⟩ := hnt.exists_ne a
    have hBe : (B.erase a).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩⟩
    rw [← Finset.insert_erase ha, finSup_insert (Finset.notMem_erase a B) hBe]
    exact DoubleBooleanAlgebra.dbaLE_sup_left a (finSup (B.erase a))

/-- If `a ⊑ x` for all `a ∈ B` (`B` nonempty), then `finSup B ⊑ x ⊔ x`. -/
theorem finSup_dbaLE_supPart {B : Finset D} (hB : B.Nonempty) {x : D}
    (hx : ∀ a ∈ B, a ⊑ x) : finSup B ⊑ x ⊔ x := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finSup_insert ha hs]
      have hax : a ⊑ x := hx a (Finset.mem_insert_self a s)
      have hsx : finSup s ⊑ x ⊔ x := ih hs fun b hb ↦ hx b (Finset.mem_insert_of_mem hb)
      have hle := DoubleBooleanAlgebra.sup_dbaLE_sup hax hsx
      rwa [DoubleBooleanAlgebra.sup_sup_self] at hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using DoubleBooleanAlgebra.dbaLE_trans (hx a (Finset.mem_singleton_self a))
        (DoubleBooleanAlgebra.dbaLE_sup_left x x)

/-- Join form of the finite-fold idempotence condition: for a nonempty finite subset `B` of `D`,
`finBSup B ∈ D_⊓` provided `2 ≤ B.card` or every element of `B` lies in `D_⊓`. -/
theorem finBSup_infPart {B : Finset D} (hB : B.Nonempty)
    (hcard : 2 ≤ B.card ∨ ∀ a ∈ B, a ⊓ a = a) :
    finBSup B ⊓ finBSup B = finBSup B := by
  classical
  obtain ⟨a, ha⟩ := hB
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finBSup_singleton]
    rcases hcard with hc | hmem
    · simp at hc
    · exact hmem a (Finset.mem_singleton_self a)
  · obtain ⟨b, hb, hab⟩ := hnt.exists_ne a
    have hBe : (B.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab.symm, ha⟩⟩
    rw [← Finset.insert_erase hb, finBSup_insert (Finset.notMem_erase b B) hBe]
    exact DoubleBooleanAlgebra.bSup_inf_self _ _

/-- Meet form of the finite-fold idempotence condition: for a nonempty finite subset `B` of `D`,
`finBInf B ∈ D_⊔` provided `2 ≤ B.card` or every element of `B` lies in `D_⊔`. -/
theorem finBInf_supPart {B : Finset D} (hB : B.Nonempty)
    (hcard : 2 ≤ B.card ∨ ∀ a ∈ B, a ⊔ a = a) :
    finBInf B ⊔ finBInf B = finBInf B := by
  classical
  obtain ⟨a, ha⟩ := hB
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finBInf_singleton]
    rcases hcard with hc | hmem
    · simp at hc
    · exact hmem a (Finset.mem_singleton_self a)
  · obtain ⟨b, hb, hab⟩ := hnt.exists_ne a
    have hBe : (B.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab.symm, ha⟩⟩
    rw [← Finset.insert_erase hb, finBInf_insert (Finset.notMem_erase b B) hBe]
    exact DoubleBooleanAlgebra.bInf_sup_self _ _

/-- For every `a ∈ B`, `a ⊓ a ⊑ finBSup B`. -/
theorem infPart_dbaLE_finBSup_of_mem {B : Finset D} {a : D} (ha : a ∈ B) :
    a ⊓ a ⊑ finBSup B := by
  have hle : DoubleBooleanAlgebra.toInfSubalgebra a ≤
      DoubleBooleanAlgebra.toInfSubalgebra (finBSup B) := by
    rw [toInfSubalgebra_finBSup ⟨a, ha⟩]
    exact Finset.le_sup ha
  exact DoubleBooleanAlgebra.dbaLE_trans
    ((DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp hle)
    (DoubleBooleanAlgebra.inf_dbaLE_left _ _)

/-- If `a ⊑ x` for all `a ∈ B` (`B` nonempty), then `finBSup B ⊑ x`. -/
theorem finBSup_dbaLE {B : Finset D} (hB : B.Nonempty) {x : D}
    (hx : ∀ a ∈ B, a ⊑ x) : finBSup B ⊑ x := by
  obtain ⟨a, ha⟩ := hB
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finBSup_singleton]
    exact hx a (Finset.mem_singleton_self a)
  · have hsup : DoubleBooleanAlgebra.toInfSubalgebra (finBSup B) ≤
        DoubleBooleanAlgebra.toInfSubalgebra x := by
      rw [toInfSubalgebra_finBSup ⟨a, ha⟩]
      exact Finset.sup_le fun b hb ↦
        ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart _ _).mp (hx b hb)).1
    have hle := (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp hsup
    simp only [DoubleBooleanAlgebra.toInfSubalgebra_coe] at hle
    have hcard : 2 ≤ B.card := Finset.one_lt_card.mpr hnt
    rw [finBSup_infPart ⟨a, ha⟩ (Or.inl hcard)] at hle
    exact DoubleBooleanAlgebra.dbaLE_trans hle (DoubleBooleanAlgebra.inf_dbaLE_left x x)

/-- For every `a ∈ B`, `finBInf B ⊑ a ⊔ a`. -/
theorem finBInf_dbaLE_supPart_of_mem {B : Finset D} {a : D} (ha : a ∈ B) :
    finBInf B ⊑ a ⊔ a := by
  have hle : DoubleBooleanAlgebra.toSupSubalgebra (finBInf B) ≤
      DoubleBooleanAlgebra.toSupSubalgebra a := by
    rw [toSupSubalgebra_finBInf ⟨a, ha⟩]
    exact Finset.inf_le ha
  exact DoubleBooleanAlgebra.dbaLE_trans (DoubleBooleanAlgebra.dbaLE_sup_left _ _)
    ((DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp hle)

/-- If `x ⊑ a` for all `a ∈ B` (`B` nonempty), then `x ⊑ finBInf B`. -/
theorem dbaLE_finBInf {B : Finset D} (hB : B.Nonempty) {x : D}
    (hx : ∀ a ∈ B, x ⊑ a) : x ⊑ finBInf B := by
  obtain ⟨a, ha⟩ := hB
  rcases Finset.eq_singleton_or_nontrivial ha with rfl | hnt
  · rw [finBInf_singleton]
    exact hx a (Finset.mem_singleton_self a)
  · have hinf : DoubleBooleanAlgebra.toSupSubalgebra x ≤
        DoubleBooleanAlgebra.toSupSubalgebra (finBInf B) := by
      rw [toSupSubalgebra_finBInf ⟨a, ha⟩]
      exact Finset.le_inf fun b hb ↦
        ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart _ _).mp (hx b hb)).2
    have hle := (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp hinf
    simp only [DoubleBooleanAlgebra.toSupSubalgebra_coe] at hle
    have hcard : 2 ≤ B.card := Finset.one_lt_card.mpr hnt
    rw [finBInf_supPart ⟨a, ha⟩ (Or.inl hcard)] at hle
    exact DoubleBooleanAlgebra.dbaLE_trans (DoubleBooleanAlgebra.dbaLE_sup_left x x) hle

/-- Counterexample showing that singleton `finBSup {p}` need not lie in `D_⊓` and singleton
`finBInf {p}` need not lie in `D_⊔` on the genuine double Boolean algebra of object-oriented
protoconcepts over `(Fin 2, Fin 2, fun i j ↦ i = 0 ∧ j = 0)`. -/
theorem finiteBMeet_singleton_counterexample :
    ∃ (p : ObjOrientedProtoconcept (Fin 2) (Fin 2) (fun i j ↦ i = 0 ∧ j = 0)),
      finBSup ({p} : Finset _) ⊓ finBSup ({p} : Finset _) ≠ finBSup ({p} : Finset _) ∧
      finBInf ({p} : Finset _) ⊔ finBInf ({p} : Finset _) ≠ finBInf ({p} : Finset _) := by
  have hpos_univ : propPos (fun i j : Fin 2 ↦ i = 0 ∧ j = 0) univ = {0} := by
    ext x
    simp [mem_propPos_iff]
  have hpos_zero : propPos (fun i j : Fin 2 ↦ i = 0 ∧ j = 0) {0} = {0} := by
    ext x
    simp [mem_propPos_iff]
  let p : ObjOrientedProtoconcept (Fin 2) (Fin 2) (fun i j ↦ i = 0 ∧ j = 0) :=
    ⟨univ, {0}, by rw [objNec_univ, hpos_univ, hpos_zero]⟩
  refine ⟨p, ?_, ?_⟩
  · rw [finBSup_singleton]
    intro h
    have hi := congrArg ObjOrientedProtoconcept.intent h
    simp only [ObjOrientedProtoconcept.inf_intent, p, union_self, objNec_univ] at hi
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hi ▸ mem_univ (1 : Fin 2)
    exact absurd (mem_singleton_iff.mp h1) (by decide)
  · rw [finBInf_singleton]
    intro h
    have he := congrArg ObjOrientedProtoconcept.extent h
    simp only [ObjOrientedProtoconcept.sup_extent, p, inter_self, hpos_zero] at he
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := he.symm ▸ mem_univ (1 : Fin 2)
    exact absurd (mem_singleton_iff.mp h1) (by decide)

/-- Finite sandwich inequality for Boolean join:
$\sqcap B \sqsubseteq \vee B \sqsubseteq \sqcup B$ for any nonempty finite `B : Finset D`. -/
theorem finInf_dbaLE_finBSup_le_finSup {B : Finset D} (hB : B.Nonempty) :
    finInf B ⊑ finBSup B ∧ finBSup B ⊑ finSup B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨h1, h2⟩ := ih hs
      rw [finInf_insert ha hs, finBSup_insert ha hs, finSup_insert ha hs]
      have hb1 := DoubleBooleanAlgebra.inf_dbaLE_bSup a (finBSup s)
      have hb2 := DoubleBooleanAlgebra.bSup_dbaLE_sup a (finSup s)
      have hm1 : a ⊓ finInf s ⊑ a ⊓ finBSup s := by
        rw [DoubleBooleanAlgebra.inf_comm a (finInf s),
          DoubleBooleanAlgebra.inf_comm a (finBSup s)]
        exact DoubleBooleanAlgebra.inf_dbaLE_inf_right h1 a
      have hm2 : DoubleBooleanAlgebra.bSup a (finBSup s) ⊑
          DoubleBooleanAlgebra.bSup a (finSup s) := by
        have hx : DoubleBooleanAlgebra.toInfSubalgebra (finBSup s) ≤
            DoubleBooleanAlgebra.toInfSubalgebra (finSup s) :=
          ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart _ _).mp h2).1
        have hsup := sup_le_sup_left hx (DoubleBooleanAlgebra.toInfSubalgebra a)
        have hle := (DoubleBooleanAlgebra.InfSubalgebra.le_iff_dbaLE _ _).mp hsup
        simp only [DoubleBooleanAlgebra.InfSubalgebra.coe_sup,
          DoubleBooleanAlgebra.toInfSubalgebra_coe, DoubleBooleanAlgebra.bSup_def,
          DoubleBooleanAlgebra.neg_inf_self] at hle
        exact hle
      exact ⟨DoubleBooleanAlgebra.dbaLE_trans hm1 hb1,
        DoubleBooleanAlgebra.dbaLE_trans hm2 hb2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- Finite sandwich inequality for Boolean meet:
$\sqcap B \sqsubseteq \wedge B \sqsubseteq \sqcup B$ for any nonempty finite `B : Finset D`. -/
theorem finInf_dbaLE_finBInf_le_finSup {B : Finset D} (hB : B.Nonempty) :
    finInf B ⊑ finBInf B ∧ finBInf B ⊑ finSup B := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨h1, h2⟩ := ih hs
      rw [finInf_insert ha hs, finBInf_insert ha hs, finSup_insert ha hs]
      have hb1 := DoubleBooleanAlgebra.inf_dbaLE_bInf a (finInf s)
      have hb2 := DoubleBooleanAlgebra.bInf_dbaLE_sup a (finBInf s)
      have hm1 : DoubleBooleanAlgebra.bInf a (finInf s) ⊑
          DoubleBooleanAlgebra.bInf a (finBInf s) := by
        have hx : DoubleBooleanAlgebra.toSupSubalgebra (finInf s) ≤
            DoubleBooleanAlgebra.toSupSubalgebra (finBInf s) :=
          ((DoubleBooleanAlgebra.dbaLE_iff_infPart_and_supPart _ _).mp h1).2
        have hinf := inf_le_inf_left (DoubleBooleanAlgebra.toSupSubalgebra a) hx
        have hle := (DoubleBooleanAlgebra.SupSubalgebra.le_iff_dbaLE _ _).mp hinf
        simp only [DoubleBooleanAlgebra.SupSubalgebra.coe_inf,
          DoubleBooleanAlgebra.toSupSubalgebra_coe, DoubleBooleanAlgebra.bInf_def,
          DoubleBooleanAlgebra.opp_sup_self] at hle
        exact hle
      have hm2 : a ⊔ finBInf s ⊑ a ⊔ finSup s := by
        rw [DoubleBooleanAlgebra.sup_comm a (finBInf s),
          DoubleBooleanAlgebra.sup_comm a (finSup s)]
        exact DoubleBooleanAlgebra.sup_dbaLE_sup_right h2 a
      exact ⟨DoubleBooleanAlgebra.dbaLE_trans hb1 hm1,
        DoubleBooleanAlgebra.dbaLE_trans hb2 hm2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- A nonempty finite meet lies in a filter iff every element lies in the filter. -/
theorem finInf_mem_filter_iff {F : DoubleBooleanAlgebra.Filter D} {B : Finset D}
    (hB : B.Nonempty) : finInf B ∈ F ↔ ∀ a ∈ B, a ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finInf_insert ha hs, DoubleBooleanAlgebra.Filter.inf_mem_iff, ih hs,
        Finset.forall_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- A nonempty finite join lies in an ideal iff every element lies in the ideal. -/
theorem finSup_mem_ideal_iff {I : DoubleBooleanAlgebra.Ideal D} {B : Finset D}
    (hB : B.Nonempty) : finSup B ∈ I ↔ ∀ a ∈ B, a ∈ I := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finSup_insert ha hs, DoubleBooleanAlgebra.Ideal.sup_mem_iff, ih hs,
        Finset.forall_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- A nonempty finite Boolean join lies in a primary filter iff some element lies in it. -/
theorem finBSup_mem_primaryFilter_iff {F : DoubleBooleanAlgebra.PrimaryFilter D}
    {B : Finset D} (hB : B.Nonempty) : finBSup B ∈ F ↔ ∃ a ∈ B, a ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finBSup_insert ha hs, DoubleBooleanAlgebra.bSup_def,
        DoubleBooleanAlgebra.PrimaryFilter.neg_mem_iff,
        DoubleBooleanAlgebra.PrimaryFilter.inf_mem_iff,
        DoubleBooleanAlgebra.PrimaryFilter.neg_mem_iff,
        DoubleBooleanAlgebra.PrimaryFilter.neg_mem_iff, not_and_or, not_not, not_not, ih hs,
        Finset.exists_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- A nonempty finite Boolean meet lies in a primary ideal iff some element lies in it. -/
theorem finBInf_mem_primaryIdeal_iff {I : DoubleBooleanAlgebra.PrimaryIdeal D}
    {B : Finset D} (hB : B.Nonempty) : finBInf B ∈ I ↔ ∃ a ∈ B, a ∈ I := by
  classical
  induction B using Finset.induction_on with
  | empty => exact absurd hB Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rw [finBInf_insert ha hs, DoubleBooleanAlgebra.bInf_def,
        DoubleBooleanAlgebra.PrimaryIdeal.opp_mem_iff,
        DoubleBooleanAlgebra.PrimaryIdeal.sup_mem_iff,
        DoubleBooleanAlgebra.PrimaryIdeal.opp_mem_iff,
        DoubleBooleanAlgebra.PrimaryIdeal.opp_mem_iff, not_and_or, not_not, not_not, ih hs,
        Finset.exists_mem_insert]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

end FiniteOps

/-! ### Section 3: Primary ideal and primary filter extension -/

section PrimaryExtension

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Every proper ideal in a double Boolean algebra is contained in a primary ideal. -/
theorem exists_le_primaryIdeal {I : DoubleBooleanAlgebra.Ideal D} (hI : I.IsProper) :
    ∃ J : DoubleBooleanAlgebra.PrimaryIdeal D, I ≤ J.toIdeal :=
  hI.exists_le_primaryIdeal

/-- Every proper filter in a double Boolean algebra is contained in a primary filter. -/
theorem exists_le_primaryFilter {F : DoubleBooleanAlgebra.Filter D} (hF : F.IsProper) :
    ∃ G : DoubleBooleanAlgebra.PrimaryFilter D, F ≤ G.toFilter :=
  hF.exists_le_primaryFilter

end PrimaryExtension

/-! ### Section 3: Preimages and quasi-isomorphism images of primary ideals and filters -/

section PrimImages

variable {M D : Type*} [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra D]

/-- Every double Boolean algebra homomorphism preserves Wille's quasi-order `⊑`. -/
theorem hom_map_dbaLE (h : DoubleBooleanHom M D) {a b : M} (hab : a ⊑ b) : h a ⊑ h b :=
  h.map_dbaLE hab

/-- The preimage of a primary ideal under a dBa homomorphism is a primary ideal. -/
def comapPrimaryIdeal (h : DoubleBooleanHom M D) (I : DoubleBooleanAlgebra.PrimaryIdeal D) :
    DoubleBooleanAlgebra.PrimaryIdeal M :=
  let I₀ : DoubleBooleanAlgebra.Ideal M :=
    { carrier := h ⁻¹' (I : Set D)
      nonempty' := ⟨⊥, by simp only [Set.mem_preimage, SetLike.mem_coe, h.map_bot, I.bot_mem]⟩
      sup_mem' {a b} ha hb := by
        simp only [Set.mem_preimage, SetLike.mem_coe, h.map_sup] at ha hb ⊢
        exact I.toIdeal.sup_mem ha hb
      mem_of_dbaLE' {a b} hab hb := by
        simp only [Set.mem_preimage, SetLike.mem_coe] at hb ⊢
        exact I.mem_of_dbaLE (h.map_dbaLE hab) hb }
  { toIdeal := I₀
    isPrimary :=
      { ne_univ := fun hu ↦ I.top_notMem <| by
          have hmem : (⊤ : M) ∈ I₀ := by rw [← SetLike.mem_coe, hu]; trivial
          have hmem' : h ⊤ ∈ I := hmem
          rwa [h.map_top] at hmem'
        mem_or_opp_mem := fun x ↦ by
          rcases I.mem_or_opp_mem (h x) with hx | hox
          · exact Or.inl hx
          · refine Or.inr ?_
            change h (DoubleBooleanAlgebra.opp x) ∈ I
            rwa [h.map_opp] } }

@[simp, grind =] theorem mem_comapPrimaryIdeal {h : DoubleBooleanHom M D}
    {I : DoubleBooleanAlgebra.PrimaryIdeal D} {x : M} :
    x ∈ comapPrimaryIdeal h I ↔ h x ∈ I := Iff.rfl

/-- The preimage of a primary filter under a dBa homomorphism is a primary filter. -/
def comapPrimaryFilter (h : DoubleBooleanHom M D) (F : DoubleBooleanAlgebra.PrimaryFilter D) :
    DoubleBooleanAlgebra.PrimaryFilter M :=
  let F₀ : DoubleBooleanAlgebra.Filter M :=
    { carrier := h ⁻¹' (F : Set D)
      nonempty' := ⟨⊤, by simp only [Set.mem_preimage, SetLike.mem_coe, h.map_top, F.top_mem]⟩
      inf_mem' {a b} ha hb := by
        simp only [Set.mem_preimage, SetLike.mem_coe, h.map_inf] at ha hb ⊢
        exact F.toFilter.inf_mem ha hb
      mem_of_dbaLE' {a b} hab ha := by
        simp only [Set.mem_preimage, SetLike.mem_coe] at ha ⊢
        exact F.mem_of_dbaLE (h.map_dbaLE hab) ha }
  { toFilter := F₀
    isPrimary :=
      { ne_univ := fun hu ↦ F.bot_notMem <| by
          have hmem : (⊥ : M) ∈ F₀ := by rw [← SetLike.mem_coe, hu]; trivial
          have hmem' : h ⊥ ∈ F := hmem
          rwa [h.map_bot] at hmem'
        mem_or_neg_mem := fun x ↦ by
          rcases F.mem_or_neg_mem (h x) with hx | hnx
          · exact Or.inl hx
          · refine Or.inr ?_
            change h (DoubleBooleanAlgebra.neg x) ∈ F
            rwa [h.map_neg] } }

@[simp, grind =] theorem mem_comapPrimaryFilter {h : DoubleBooleanHom M D}
    {F : DoubleBooleanAlgebra.PrimaryFilter D} {x : M} :
    x ∈ comapPrimaryFilter h F ↔ h x ∈ F := Iff.rfl

/-- The image of a primary ideal under a dBa quasi-isomorphism is a primary ideal. -/
def mapPrimaryIdeal (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (I : DoubleBooleanAlgebra.PrimaryIdeal M) : DoubleBooleanAlgebra.PrimaryIdeal D :=
  let I₀ : DoubleBooleanAlgebra.Ideal D :=
    { carrier := h '' (I : Set M)
      nonempty' := ⟨⊥, ⊥, I.bot_mem, h.map_bot⟩
      sup_mem' {x y} hx hy := by
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        exact ⟨a ⊔ b, I.toIdeal.sup_mem ha hb, h.map_sup a b⟩
      mem_of_dbaLE' {x y} hxy hy := by
        rcases hy with ⟨a, ha, rfl⟩
        obtain ⟨d, rfl⟩ := hh.2 x
        exact ⟨d, I.mem_of_dbaLE ((hh.1 d a).mpr hxy) ha, rfl⟩ }
  { toIdeal := I₀
    isPrimary :=
      { ne_univ := fun hu ↦ I.top_notMem <| by
          have htop : (⊤ : D) ∈ I₀ := by rw [← SetLike.mem_coe, hu]; trivial
          rcases htop with ⟨y, hy, hytop⟩
          have hle : (⊤ : M) ⊑ y := (hh.1 ⊤ y).mpr (by
            rw [h.map_top, hytop]
            exact DoubleBooleanAlgebra.dbaLE_refl _)
          exact I.mem_of_dbaLE hle hy
        mem_or_opp_mem := fun z ↦ by
          obtain ⟨e, rfl⟩ := hh.2 z
          rcases I.mem_or_opp_mem e with he | hoe
          · exact Or.inl ⟨e, he, rfl⟩
          · exact Or.inr ⟨DoubleBooleanAlgebra.opp e, hoe, h.map_opp e⟩ } }

@[simp, grind =] theorem mem_mapPrimaryIdeal {h : DoubleBooleanHom M D} (hh : h.IsQuasiIso)
    {I : DoubleBooleanAlgebra.PrimaryIdeal M} {y : D} :
    y ∈ mapPrimaryIdeal h hh I ↔ ∃ x ∈ I, h x = y := Iff.rfl

/-- The image of a primary filter under a dBa quasi-isomorphism is a primary filter. -/
def mapPrimaryFilter (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (F : DoubleBooleanAlgebra.PrimaryFilter M) : DoubleBooleanAlgebra.PrimaryFilter D :=
  let F₀ : DoubleBooleanAlgebra.Filter D :=
    { carrier := h '' (F : Set M)
      nonempty' := ⟨⊤, ⊤, F.top_mem, h.map_top⟩
      inf_mem' {x y} hx hy := by
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        exact ⟨a ⊓ b, F.toFilter.inf_mem ha hb, h.map_inf a b⟩
      mem_of_dbaLE' {x y} hxy hx := by
        rcases hx with ⟨a, ha, rfl⟩
        obtain ⟨d, rfl⟩ := hh.2 y
        exact ⟨d, F.mem_of_dbaLE ((hh.1 a d).mpr hxy) ha, rfl⟩ }
  { toFilter := F₀
    isPrimary :=
      { ne_univ := fun hu ↦ F.bot_notMem <| by
          have hbot : (⊥ : D) ∈ F₀ := by rw [← SetLike.mem_coe, hu]; trivial
          rcases hbot with ⟨y, hy, hybot⟩
          have hle : y ⊑ (⊥ : M) := (hh.1 y ⊥).mpr (by
            rw [h.map_bot, hybot]
            exact DoubleBooleanAlgebra.dbaLE_refl _)
          exact F.mem_of_dbaLE hle hy
        mem_or_neg_mem := fun z ↦ by
          obtain ⟨e, rfl⟩ := hh.2 z
          rcases F.mem_or_neg_mem e with he | hne
          · exact Or.inl ⟨e, he, rfl⟩
          · exact Or.inr ⟨DoubleBooleanAlgebra.neg e, hne, h.map_neg e⟩ } }

@[simp, grind =] theorem mem_mapPrimaryFilter {h : DoubleBooleanHom M D} (hh : h.IsQuasiIso)
    {F : DoubleBooleanAlgebra.PrimaryFilter M} {y : D} :
    y ∈ mapPrimaryFilter h hh F ↔ ∃ x ∈ F, h x = y := Iff.rfl

/-- For a quasi-isomorphism `h`, taking the image of the preimage of a primary ideal recovers
it. -/
@[simp] theorem mapPrimaryIdeal_comapPrimaryIdeal (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (I : DoubleBooleanAlgebra.PrimaryIdeal D) :
    mapPrimaryIdeal h hh (comapPrimaryIdeal h I) = I := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_mapPrimaryIdeal, mem_comapPrimaryIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hh.2 y
    exact ⟨x, hy, rfl⟩

/-- For a quasi-isomorphism `h`, taking the image of the preimage of a primary filter recovers
it. -/
@[simp] theorem mapPrimaryFilter_comapPrimaryFilter (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (F : DoubleBooleanAlgebra.PrimaryFilter D) :
    mapPrimaryFilter h hh (comapPrimaryFilter h F) = F := by
  refine SetLike.ext fun y ↦ ?_
  simp only [mem_mapPrimaryFilter, mem_comapPrimaryFilter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hh.2 y
    exact ⟨x, hy, rfl⟩

/-- For a quasi-isomorphism `h`, taking the preimage of the image of a primary ideal recovers
it. -/
@[simp] theorem comapPrimaryIdeal_mapPrimaryIdeal (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (I : DoubleBooleanAlgebra.PrimaryIdeal M) :
    comapPrimaryIdeal h (mapPrimaryIdeal h hh I) = I := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_comapPrimaryIdeal, mem_mapPrimaryIdeal]
  constructor
  · rintro ⟨a, ha, hax⟩
    have hle : x ⊑ a := (hh.1 x a).mpr (by rw [hax]; exact DoubleBooleanAlgebra.dbaLE_refl _)
    exact I.mem_of_dbaLE hle ha
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- For a quasi-isomorphism `h`, taking the preimage of the image of a primary filter recovers
it. -/
@[simp] theorem comapPrimaryFilter_mapPrimaryFilter (h : DoubleBooleanHom M D) (hh : h.IsQuasiIso)
    (F : DoubleBooleanAlgebra.PrimaryFilter M) :
    comapPrimaryFilter h (mapPrimaryFilter h hh F) = F := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_comapPrimaryFilter, mem_mapPrimaryFilter]
  constructor
  · rintro ⟨a, ha, hax⟩
    have hle : a ⊑ x := (hh.1 a x).mpr (by rw [hax]; exact DoubleBooleanAlgebra.dbaLE_refl _)
    exact F.mem_of_dbaLE hle ha
  · intro hx
    exact ⟨x, hx, rfl⟩

end PrimImages

end Papers.arxiv_2103_11387
