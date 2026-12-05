module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.CyclicDales
public import Papers.arxiv_2105_10388.Defs

/-!
# Linear-to-Cyclic Pinnacle Bijection and Cyclic Factor Placements

Linear-to-cyclic pinnacle bijection and cyclic factor placements for prescribed pinnacle sets under
standard Lean axioms (re-exporting `Defs` and `CyclicDales`):

- Canonical bijection `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle` (and its
  admissible-set specialization `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle_of_mem`)
  between linear permutations `π : Equiv.Perm (Fin n)` with `pinnacleSet π = S` and cyclic
  permutations `c : CyclicPerm (n + 1)` with `cyclicPinnacleSet c = insert (n + 1) S`, together
  with the `n = 1, S = {2}` boundary counterexample
  `Papers.arxiv_2105_10388.isEmpty_permPinnacle_equiv_cyclicPinnacle_two`.
- Factor placements `Papers.arxiv_2105_10388.CyclicPlacement`, induced cyclic permutations
  `Papers.arxiv_2105_10388.CyclicPlacement.toCyclicPerm`, and gap dale sets
  `Papers.arxiv_2105_10388.CyclicPlacement.daleSet`.

## Main declarations

- `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle`,
  `Papers.arxiv_2105_10388.permPinnacleEquivCyclicPinnacle_of_mem`,
  `Papers.arxiv_2105_10388.pinnaclePermCount_eq_card_cyclicPinnacleSet`,
  `Papers.arxiv_2105_10388.isEmpty_permPinnacle_equiv_cyclicPinnacle_two`.
- `Papers.arxiv_2105_10388.CyclicPlacement`,
  `Papers.arxiv_2105_10388.CyclicPlacement.toCyclicPerm`,
  `Papers.arxiv_2105_10388.CyclicPlacement.daleSet`,
  `Papers.arxiv_2105_10388.CyclicPlacement.daleSet_permDaleGap`.

## Source correspondence

`main.tex` (``):
- `` (Section 4, lines 1074–1079): `permPinnacleEquivCyclicPinnacle`,
  `permPinnacleEquivCyclicPinnacle_of_mem`, `pinnaclePermCount_eq_card_cyclicPinnacleSet`, and
  `isEmpty_permPinnacle_equiv_cyclicPinnacle_two`.
- Placements and dale sets (Section 4, lines 1088–1105): `CyclicPlacement`,
  `CyclicPlacement.toCyclicPerm`, and `CyclicPlacement.daleSet`.

## Formalization Notes

In `` (`main.tex` lines 1074–1079), `S` is implicitly assumed not to contain `n + 1`
(as holds automatically for every `S ∈ admissiblePinnacleSets n`, discharged in
`permPinnacleEquivCyclicPinnacle_of_mem`): for an unguarded `S : Finset ℕ` with `n + 1 ∈ S` (for
instance `n = 1` and `S = {2}`), no permutation in `Equiv.Perm (Fin 1)` has pinnacle set `{2}`,
whereas `CyclicPerm 2` has a cyclic permutation with cyclic pinnacle set `insert 2 {2} = {2}`
(`isEmpty_permPinnacle_equiv_cyclicPinnacle_two`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Linear-to-cyclic pinnacle bijection -/

section LinearCyclicBijection

private lemma insert_add_one_pinnacleSet_eq_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    {S : Finset ℕ} (hS : n + 1 ∉ S) :
    insert (n + 1) (pinnacleSet π) = insert (n + 1) S ↔ pinnacleSet π = S := by
  have hn1 : n + 1 ∉ pinnacleSet π := fun hm ↦ by
    have := (Finset.mem_Icc.mp (pinnacleSet_subset_Icc π hm)).2; omega
  refine ⟨fun h ↦ ?_, congrArg (insert (n + 1))⟩
  simpa only [Finset.erase_insert hn1, Finset.erase_insert hS] using
    congrArg (fun A : Finset ℕ ↦ A.erase (n + 1)) h

/-- Canonical bijection between linear permutations `π : Equiv.Perm (Fin n)` with
`pinnacleSet π = S` and cyclic permutations `c : CyclicPerm (n + 1)` with
`cyclicPinnacleSet c = insert (n + 1) S`, when `1 ≤ n` and `n + 1 ∉ S`. -/
def permPinnacleEquivCyclicPinnacle {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ} (hS : n + 1 ∉ S) :
    {π : Equiv.Perm (Fin n) // pinnacleSet π = S} ≃
      {c : CyclicPerm (n + 1) // cyclicPinnacleSet c = insert (n + 1) S} :=
  (CyclicPerm.equivPermInit n).symm.subtypeEquiv fun π ↦ by
    rw [cyclicPinnacleSet_equivPermInit_symm hn π, ← pinnacleSet_def,
      insert_add_one_pinnacleSet_eq_iff π hS]

@[simp, grind =]
theorem permPinnacleEquivCyclicPinnacle_apply {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : n + 1 ∉ S) (π : {π : Equiv.Perm (Fin n) // pinnacleSet π = S}) :
    (permPinnacleEquivCyclicPinnacle hn hS π).1 = (CyclicPerm.equivPermInit n).symm π.1 := rfl

@[simp, grind =]
theorem permPinnacleEquivCyclicPinnacle_symm_apply {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : n + 1 ∉ S) (c : {c : CyclicPerm (n + 1) // cyclicPinnacleSet c = insert (n + 1) S}) :
    ((permPinnacleEquivCyclicPinnacle hn hS).symm c).1 = CyclicPerm.equivPermInit n c.1 := rfl

/-- No admissible pinnacle set `S ∈ admissiblePinnacleSets n` contains `n + 1`. -/
theorem add_one_notMem_of_mem_admissiblePinnacleSets {n : ℕ} {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) : n + 1 ∉ S := by
  obtain ⟨π, rfl⟩ := mem_admissiblePinnacleSets_iff.mp hS
  intro hm
  have := (Finset.mem_Icc.mp (pinnacleSet_subset_Icc π hm)).2
  omega

/-- Canonical bijection between linear permutations `π : Equiv.Perm (Fin n)` with
`pinnacleSet π = S` and cyclic permutations `c : CyclicPerm (n + 1)` with
`cyclicPinnacleSet c = insert (n + 1) S`, specialized to `S ∈ admissiblePinnacleSets n`. -/
def permPinnacleEquivCyclicPinnacle_of_mem {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) :
    {π : Equiv.Perm (Fin n) // pinnacleSet π = S} ≃
      {c : CyclicPerm (n + 1) // cyclicPinnacleSet c = insert (n + 1) S} :=
  permPinnacleEquivCyclicPinnacle hn (add_one_notMem_of_mem_admissiblePinnacleSets hS)

@[simp, grind =]
theorem permPinnacleEquivCyclicPinnacle_of_mem_apply {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n) (π : {π : Equiv.Perm (Fin n) // pinnacleSet π = S}) :
    (permPinnacleEquivCyclicPinnacle_of_mem hn hS π).1 =
      (CyclicPerm.equivPermInit n).symm π.1 := rfl

@[simp, grind =]
theorem permPinnacleEquivCyclicPinnacle_of_mem_symm_apply {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : S ∈ admissiblePinnacleSets n)
    (c : {c : CyclicPerm (n + 1) // cyclicPinnacleSet c = insert (n + 1) S}) :
    ((permPinnacleEquivCyclicPinnacle_of_mem hn hS).symm c).1 =
      CyclicPerm.equivPermInit n c.1 := rfl

/-- For `1 ≤ n` and `n + 1 ∉ S`, `pinnaclePermCount S n` equals the number of cyclic permutations
in `CyclicPerm (n + 1)` whose cyclic pinnacle set is `insert (n + 1) S`. -/
theorem pinnaclePermCount_eq_card_cyclicPinnacleSet {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : n + 1 ∉ S) :
    pinnaclePermCount S n =
      #{c : CyclicPerm (n + 1) | cyclicPinnacleSet c = insert (n + 1) S} := by
  rw [pinnaclePermCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (permPinnacleEquivCyclicPinnacle hn hS)

/-- Counterexample showing `n + 1 ∉ S` is required in `permPinnacleEquivCyclicPinnacle`: at
`n = 1` and `S = {2}`, no permutation in `Equiv.Perm (Fin 1)` has pinnacle set `{2}`, whereas
`CyclicPerm.mk 1 : CyclicPerm 2` has cyclic pinnacle set `insert 2 {2} = {2}`. -/
theorem isEmpty_permPinnacle_equiv_cyclicPinnacle_two :
    IsEmpty ({π : Equiv.Perm (Fin 1) // pinnacleSet π = {2}} ≃
      {c : CyclicPerm 2 // cyclicPinnacleSet c = insert 2 {2}}) :=
  ⟨fun e ↦ by
    have h := (e.symm ⟨CyclicPerm.mk 1, cyclicPinnacleSet_one_fin_two⟩).2
    rw [pinnacleSet_one] at h
    exact absurd h (by decide)⟩

end LinearCyclicBijection

/-! ### Placements, induced cyclic permutations, and dale sets -/

section Placements

/-- A placement of the non-pinnacle elements `[1, n + 1] \setminus (S \cup \{n + 1\})` into the
increasing (`.left`) and decreasing (`.right`) factors around a cyclic ordering `order` of the
`|S| + 1` pinnacle indices of `S \cup \{n + 1\}`. -/
@[ext]
structure CyclicPlacement (S : Finset ℕ) (n : ℕ) : Type where
  /-- Cyclic ordering `[τ]` of the `|S| + 1` pinnacle indices `Fin (|S| + 1)`. -/
  order : CyclicPerm (S.card + 1)
  /-- Factor assignment sending each non-pinnacle `x ∈ [1, n + 1] \ (S ∪ {n + 1})` to a pinnacle
  index `k : Fin (|S| + 1)` and factor side `DaleSide` (`.left` increasing into `s_{k+1}`, or
  `.right` decreasing from `s_{k+1}`). -/
  assign : ↑(Finset.Icc 1 (n + 1) \ insert (n + 1) S) → Fin (S.card + 1) × DaleSide
  /-- Every non-pinnacle is strictly smaller than the pinnacle heading its assigned factor. -/
  valid : ∀ x : ↑(Finset.Icc 1 (n + 1) \ insert (n + 1) S),
    x.1 < pinnacleBoundary S n ((assign x).1.val + 1)

/-- Canonical product decomposition of `CyclicPlacement S n` into `order` and valid slot choices. -/
def CyclicPlacement.equivProd (S : Finset ℕ) (n : ℕ) :
    CyclicPlacement S n ≃
      CyclicPerm (S.card + 1) ×
        (∀ x : ↑(Finset.Icc 1 (n + 1) \ insert (n + 1) S),
          {p : Fin (S.card + 1) × DaleSide // x.1 < pinnacleBoundary S n (p.1.val + 1)}) where
  toFun P := (P.order, fun x ↦ ⟨P.assign x, P.valid x⟩)
  invFun q := ⟨q.1, fun x ↦ (q.2 x).1, fun x ↦ (q.2 x).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `DecidableEq` instance on `CyclicPlacement S n`. -/
instance instDecidableEqCyclicPlacement (S : Finset ℕ) (n : ℕ) :
    DecidableEq (CyclicPlacement S n) :=
  Equiv.decidableEq (CyclicPlacement.equivProd S n)

/-- Computable `Fintype` instance on `CyclicPlacement S n`. -/
instance instFintypeCyclicPlacement (S : Finset ℕ) (n : ℕ) :
    Fintype (CyclicPlacement S n) :=
  Fintype.ofEquiv _ (CyclicPlacement.equivProd S n).symm

/-- Canonical linear representative of `P.order` fixing `Fin.last S.card` at the end. -/
def CyclicPlacement.extOrder {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    Equiv.Perm (Fin (S.card + 1)) :=
  extendPermLast (CyclicPerm.equivPermInit S.card P.order)

theorem CyclicPlacement.extOrder_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    P.extOrder = extendPermLast (CyclicPerm.equivPermInit S.card P.order) := rfl

@[simp, grind =]
theorem CyclicPlacement.extOrder_last {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    P.extOrder (Fin.last S.card) = Fin.last S.card := by simp [CyclicPlacement.extOrder]

@[simp, grind =]
theorem CyclicPlacement.mk_extOrder {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    CyclicPerm.mk P.extOrder = P.order :=
  (CyclicPerm.equivPermInit S.card).symm_apply_apply P.order

/-- Finset of non-pinnacles assigned by `P` to a given factor slot `(k, side)`. -/
def CyclicPlacement.factorSet {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (slot : Fin (S.card + 1) × DaleSide) : Finset ℕ :=
  (Finset.univ.filter (fun x ↦ P.assign x = slot)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp, grind =]
theorem CyclicPlacement.mem_factorSet_iff {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (slot : Fin (S.card + 1) × DaleSide) {v : ℕ} :
    v ∈ P.factorSet slot ↔
      ∃ h : v ∈ Finset.Icc 1 (n + 1) \ insert (n + 1) S, P.assign ⟨v, h⟩ = slot := by
  simp only [CyclicPlacement.factorSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨a, ha, h, heq⟩ ↦ heq ▸ ⟨ha, h⟩, fun ⟨hv, h⟩ ↦ ⟨v, hv, h, rfl⟩⟩

/-- Every element of `P.factorSet (k, side)` is strictly smaller than the bounding pinnacle
`pinnacleBoundary S n (k.val + 1)`. -/
theorem CyclicPlacement.factorSet_lt_boundary {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (k : Fin (S.card + 1)) (side : DaleSide) {v : ℕ} (hv : v ∈ P.factorSet (k, side)) :
    v < pinnacleBoundary S n (k.val + 1) := by
  obtain ⟨hm, ha⟩ := (P.mem_factorSet_iff (k, side)).mp hv
  simpa only [ha] using P.valid ⟨v, hm⟩

/-- Ordered word of non-pinnacles placed in the cyclic gap `(g, cyclicNext g)` of `P.extOrder`. -/
def CyclicPlacement.gapWord {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) : List ℕ :=
  ((P.factorSet (P.extOrder g, .right)).sort (· ≤ ·)).reverse ++
    (P.factorSet (P.extOrder (cyclicNext g), .left)).sort (· ≤ ·)

theorem CyclicPlacement.gapWord_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) :
    P.gapWord g =
      ((P.factorSet (P.extOrder g, .right)).sort (· ≤ ·)).reverse ++
        (P.factorSet (P.extOrder (cyclicNext g), .left)).sort (· ≤ ·) := rfl

/-- Finset of all non-pinnacles placed in the cyclic gap `(g, cyclicNext g)` of `P.extOrder`. -/
def CyclicPlacement.gapElemSet {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) : Finset ℕ :=
  P.factorSet (P.extOrder g, .right) ∪ P.factorSet (P.extOrder (cyclicNext g), .left)

theorem CyclicPlacement.gapElemSet_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) :
    P.gapElemSet g =
      P.factorSet (P.extOrder g, .right) ∪ P.factorSet (P.extOrder (cyclicNext g), .left) := rfl

private lemma nodup_gapWord {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) : (P.gapWord g).Nodup := by
  rw [CyclicPlacement.gapWord, List.nodup_append]
  refine ⟨List.nodup_reverse.mpr ((P.factorSet _).sort_nodup (· ≤ ·)),
    (P.factorSet _).sort_nodup (· ≤ ·), fun x hx y hy hxy ↦ ?_⟩
  subst hxy
  rw [List.mem_reverse, Finset.mem_sort] at hx; rw [Finset.mem_sort] at hy
  exact absurd (congrArg Prod.snd
    (((P.mem_factorSet_iff _).mp hx).2.symm.trans ((P.mem_factorSet_iff _).mp hy).2)) (by simp)

/-- Membership in `P.gapWord g` coincides with membership in `P.gapElemSet g`. -/
theorem CyclicPlacement.mem_gapWord_iff {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (g : Fin (S.card + 1)) (v : ℕ) :
    v ∈ P.gapWord g ↔ v ∈ P.gapElemSet g := by
  rw [CyclicPlacement.gapWord, CyclicPlacement.gapElemSet, List.mem_append, List.mem_reverse,
    Finset.mem_sort, Finset.mem_sort, Finset.mem_union]

/-- Elements appearing in `P.gapWord g` do not lie in `insert (n + 1) S`. -/
theorem CyclicPlacement.notMem_insert_of_mem_gapWord {S : Finset ℕ} {n : ℕ}
    (P : CyclicPlacement S n) (g : Fin (S.card + 1)) {v : ℕ} (hv : v ∈ P.gapWord g) :
    v ∉ insert (n + 1) S := by
  rcases Finset.mem_union.mp ((P.mem_gapWord_iff g v).mp hv) with hv | hv <;>
    exact (Finset.mem_sdiff.mp ((P.mem_factorSet_iff _).mp hv).1).2

/-- Full 1-based linear word of length `n + 1` (ending with `n + 1`) induced by `P`. -/
def CyclicPlacement.fullWord {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) : List ℕ :=
  (List.finRange (S.card + 1)).flatMap fun a ↦
    P.gapWord (cyclicPrev a) ++ [pinnacleBoundary S n ((P.extOrder a).val + 1)]

theorem CyclicPlacement.fullWord_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    P.fullWord = (List.finRange (S.card + 1)).flatMap fun a ↦
      P.gapWord (cyclicPrev a) ++ [pinnacleBoundary S n ((P.extOrder a).val + 1)] := rfl

/-- Every pinnacle boundary value `pinnacleBoundary S n (k + 1)` belongs to `insert (n + 1) S`. -/
theorem pinnacleBoundary_mem_insert {S : Finset ℕ} {n : ℕ} (k : Fin (S.card + 1)) :
    pinnacleBoundary S n (k.val + 1) ∈ insert (n + 1) S :=
  Fin.lastCases (by simp) (fun j ↦ by
    rw [Fin.val_castSucc, pinnacleBoundary_of_lt S n (Nat.succ_pos _) (by simp)]
    exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S rfl j)) k

/-- Any element `v ∈ insert (n + 1) S` is realized as `pinnacleBoundary S n (k + 1)`. -/
theorem exists_fin_pinnacleBoundary_eq {S : Finset ℕ} {n : ℕ} {v : ℕ}
    (hv : v ∈ insert (n + 1) S) :
    ∃ k : Fin (S.card + 1), pinnacleBoundary S n (k.val + 1) = v := by
  rcases Finset.mem_insert.mp hv with rfl | hvS
  · exact ⟨Fin.last S.card, by simp⟩
  · obtain ⟨j, rfl⟩ : v ∈ Set.range (S.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨j.castSucc,
      by rw [Fin.val_castSucc, pinnacleBoundary_of_lt S n (Nat.succ_pos _) (by simp)]; rfl⟩

/-- `k ↦ pinnacleBoundary S n (k + 1)` is strictly monotone on `Fin (S.card + 1)` when
`S ⊆ Finset.Icc 1 n`. -/
theorem pinnacleBoundary_succ_strictMono {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    StrictMono (fun k : Fin (S.card + 1) ↦ pinnacleBoundary S n (k.val + 1)) :=
  fun _ k₂ hlt ↦ pinnacleBoundary_strictMono hS (Nat.add_lt_add_right hlt 1)
    (Nat.succ_le_of_lt k₂.isLt)

private lemma mem_fullWord_iff {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) (v : ℕ) :
    v ∈ P.fullWord ↔ v ∈ Finset.Icc 1 (n + 1) := by
  simp only [CyclicPlacement.fullWord, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_singleton, P.mem_gapWord_iff, CyclicPlacement.gapElemSet,
    Finset.mem_union]
  constructor
  · rintro ⟨a, (hv | hv) | rfl⟩
    · exact (Finset.mem_sdiff.mp ((P.mem_factorSet_iff _).mp hv).1).1
    · exact (Finset.mem_sdiff.mp ((P.mem_factorSet_iff _).mp hv).1).1
    · rcases Finset.mem_insert.mp
          (pinnacleBoundary_mem_insert (S := S) (n := n) (P.extOrder a)) with hlast | hvS
      · rw [hlast, Finset.mem_Icc]; omega
      · have hIcc := Finset.mem_Icc.mp (hS hvS); rw [Finset.mem_Icc]; omega
  · intro hvIcc
    by_cases hvPin : v ∈ insert (n + 1) S
    · obtain ⟨k, hk⟩ := exists_fin_pinnacleBoundary_eq (n := n) hvPin
      exact ⟨P.extOrder.symm k, Or.inr (by simp [hk])⟩
    · have hv : v ∈ Finset.Icc 1 (n + 1) \ insert (n + 1) S := Finset.mem_sdiff.mpr ⟨hvIcc, hvPin⟩
      rcases hslot : P.assign ⟨v, hv⟩ with ⟨k, _ | _⟩
      · refine ⟨P.extOrder.symm k, Or.inl (Or.inr ?_)⟩
        rw [cyclicNext_cyclicPrev, P.extOrder.apply_symm_apply]
        exact (P.mem_factorSet_iff _).mpr ⟨hv, hslot⟩
      · refine ⟨cyclicNext (P.extOrder.symm k), Or.inl (Or.inl ?_)⟩
        rw [cyclicPrev_cyclicNext, P.extOrder.apply_symm_apply]
        exact (P.mem_factorSet_iff _).mpr ⟨hv, hslot⟩

private lemma nodup_fullWord {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) : P.fullWord.Nodup := by
  rw [CyclicPlacement.fullWord, List.nodup_flatMap]
  refine ⟨fun a _ ↦ List.nodup_append.mpr ⟨nodup_gapWord P _, List.nodup_singleton _,
      fun v hv w hw hvw ↦ ?_⟩, ?_⟩
  · subst hvw; rw [List.mem_singleton] at hw
    exact P.notMem_insert_of_mem_gapWord _ hv (hw ▸ pinnacleBoundary_mem_insert _)
  · refine (List.nodup_finRange (S.card + 1)).imp_of_mem fun {a₁ a₂} _ _ hne v hv₁ hv₂ ↦ ?_
    simp only [List.mem_append, List.mem_singleton] at hv₁ hv₂
    rcases hv₁ with hg₁ | rfl <;> rcases hv₂ with hg₂ | hp₂
    · rw [P.mem_gapWord_iff, CyclicPlacement.gapElemSet, Finset.mem_union] at hg₁ hg₂
      rcases hg₁ with hf₁ | hf₁ <;> rcases hg₂ with hf₂ | hf₂
      · have heq := congrArg Prod.fst
          (((P.mem_factorSet_iff _).mp hf₁).2.symm.trans ((P.mem_factorSet_iff _).mp hf₂).2)
        exact hne (cyclicPrev_injective (P.extOrder.injective heq))
      · exact absurd (congrArg Prod.snd
          (((P.mem_factorSet_iff _).mp hf₁).2.symm.trans ((P.mem_factorSet_iff _).mp hf₂).2))
          (by simp)
      · exact absurd (congrArg Prod.snd
          (((P.mem_factorSet_iff _).mp hf₁).2.symm.trans ((P.mem_factorSet_iff _).mp hf₂).2))
          (by simp)
      · have heq := congrArg Prod.fst
          (((P.mem_factorSet_iff _).mp hf₁).2.symm.trans ((P.mem_factorSet_iff _).mp hf₂).2)
        rw [cyclicNext_cyclicPrev, cyclicNext_cyclicPrev] at heq
        exact hne (P.extOrder.injective heq)
    · exact P.notMem_insert_of_mem_gapWord _ hg₁ (hp₂ ▸ pinnacleBoundary_mem_insert _)
    · exact P.notMem_insert_of_mem_gapWord _ hg₂ (pinnacleBoundary_mem_insert _)
    · exact hne (P.extOrder.injective ((pinnacleBoundary_succ_strictMono hS).injective hp₂))

/-- Length of `P.fullWord` equals `n + 1` whenever `S ⊆ Finset.Icc 1 n`. -/
theorem CyclicPlacement.length_fullWord {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) : P.fullWord.length = n + 1 := by
  have hfin : P.fullWord.toFinset = Finset.Icc 1 (n + 1) := by
    ext v; rw [List.mem_toFinset, mem_fullWord_iff hS P]
  rw [← List.toFinset_card_of_nodup (nodup_fullWord hS P), hfin]; simp

/-- Subtracting `1` from each entry of `P.fullWord` yields a list permutation of
`List.finRange (n + 1)` whenever `S ⊆ Finset.Icc 1 n`. -/
theorem perm_zeroWord {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) :
    (P.fullWord.attach.map fun x ↦
      (⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩ :
        Fin (n + 1))).Perm (List.finRange (n + 1)) := by
  have hnodup : (P.fullWord.attach.map fun x ↦
      (⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩ :
        Fin (n + 1))).Nodup := by
    refine ((nodup_fullWord hS P).attach).map fun x₁ x₂ heq ↦ ?_
    have hv₁ := (Finset.mem_Icc.mp ((mem_fullWord_iff hS P x₁.1).mp x₁.2)).1
    have hv₂ := (Finset.mem_Icc.mp ((mem_fullWord_iff hS P x₂.1).mp x₂.2)).1
    have hsub : x₁.1 - 1 = x₂.1 - 1 := congrArg Fin.val heq
    exact Subtype.ext (by omega)
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange (n + 1))).mpr fun u ↦ ?_
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_finRange, iff_true]
  exact ⟨u.val + 1, (mem_fullWord_iff hS P _).mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    Fin.ext (by simp)⟩

/-- Linear permutation of `Fin (n + 1)` (fixing `Fin.last n`) induced by `P` when `S ⊆ [1, n]`. -/
def CyclicPlacement.toExtPerm {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.ofWord
    (P.fullWord.attach.map fun x ↦
      ⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩)
    (perm_zeroWord hS P)

/-- Entrywise relation between `P.toExtPerm hS` and `P.fullWord`. -/
theorem CyclicPlacement.val_toExtPerm_add_one {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) (i : Fin (n + 1)) :
    (P.toExtPerm hS i).val + 1 =
      P.fullWord[i.val]'(i.isLt.trans_eq (P.length_fullWord hS).symm) := by
  have hlen_z : (P.fullWord.attach.map fun x ↦
      (⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩ :
        Fin (n + 1))).length = n + 1 := by simp [P.length_fullWord hS]
  have hq : ((P.fullWord.attach.map fun x ↦
      (⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩ :
        Fin (n + 1)))[i.val]?).map (fun u ↦ u.val + 1) =
        some (P.fullWord[i.val]'(i.isLt.trans_eq (P.length_fullWord hS).symm)) := by
    rw [List.getElem?_eq_getElem (i.isLt.trans_eq hlen_z.symm)]
    simp only [Option.map_some, List.getElem_map, List.getElem_attach]
    have hmem : P.fullWord[i.val]'(i.isLt.trans_eq (P.length_fullWord hS).symm) ∈ P.fullWord :=
      List.getElem_mem _
    have h1 := (Finset.mem_Icc.mp ((mem_fullWord_iff hS P _).mp hmem)).1
    congr 1; omega
  have hq' : ((P.fullWord.attach.map fun x ↦
      (⟨x.1 - 1, by have := Finset.mem_Icc.mp ((mem_fullWord_iff hS P x.1).mp x.2); omega⟩ :
        Fin (n + 1)))[i.val]?).map (fun u ↦ u.val + 1) = some ((P.toExtPerm hS i).val + 1) := by
    rw [List.getElem?_eq_getElem (i.isLt.trans_eq hlen_z.symm)]; rfl
  exact Option.some.inj (hq'.symm.trans hq)

/-- `P.toExtPerm hS` fixes `Fin.last n`. -/
theorem CyclicPlacement.toExtPerm_last {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) : P.toExtPerm hS (Fin.last n) = Fin.last n := by
  have hinit : ∃ init : List ℕ, P.fullWord = init ++ [n + 1] := by
    rw [CyclicPlacement.fullWord, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_singleton, P.extOrder_last, Fin.val_last, pinnacleBoundary_card_add_one,
      ← List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨init, hinit⟩ := hinit
  have hlen : init.length = n := by
    have h := P.length_fullWord hS
    rw [hinit, List.length_append, List.length_singleton] at h; omega
  have hval := P.val_toExtPerm_add_one hS (Fin.last n)
  simp only [Fin.val_last] at hval
  have hget : P.fullWord[n]'(by rw [P.length_fullWord hS]; omega) = n + 1 := by simp [hinit, hlen]
  rw [hget] at hval
  exact Fin.ext (by simp; omega)

/-- The cyclic permutation in `CyclicPerm (n + 1)` induced by a placement
`P : CyclicPlacement S n`. -/
def CyclicPlacement.toCyclicPerm {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    CyclicPerm (n + 1) :=
  if hS : S ⊆ Finset.Icc 1 n then CyclicPerm.mk (P.toExtPerm hS) else CyclicPerm.mk 1

theorem CyclicPlacement.toCyclicPerm_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n) :
    P.toCyclicPerm =
      if hS : S ⊆ Finset.Icc 1 n then CyclicPerm.mk (P.toExtPerm hS) else CyclicPerm.mk 1 := rfl

/-- When `S ⊆ Finset.Icc 1 n`, `P.toCyclicPerm` equals `CyclicPerm.mk (P.toExtPerm hS)`. -/
theorem CyclicPlacement.toCyclicPerm_of_subset {S : Finset ℕ} {n : ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (P : CyclicPlacement S n) :
    P.toCyclicPerm = CyclicPerm.mk (P.toExtPerm hS) := by
  simp only [CyclicPlacement.toCyclicPerm_def, hS, ↓reduceDIte]

/-- The dale set of a placement `P : CyclicPlacement S n` at `e : DaleElem S.card`, consisting of
all non-pinnacles placed in the cyclic gap of `P.order` corresponding to `e` that are strictly
smaller than `pinnacleBoundary S n (e.rank.val + 1)` (the smaller of the two bounding pinnacles). -/
def CyclicPlacement.daleSet {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (e : DaleElem S.card) : Finset ℕ :=
  let hd : 1 ≤ S.card := Nat.succ_le_of_lt (Nat.zero_lt_of_lt e.rank.isLt)
  (Finset.univ.filter (fun g : Fin (S.card + 1) ↦ permDaleGap hd P.extOrder g = e)).biUnion
    fun g ↦ (P.gapElemSet g).filter (· < pinnacleBoundary S n (e.rank.val + 1))

theorem CyclicPlacement.daleSet_def {S : Finset ℕ} {n : ℕ} (P : CyclicPlacement S n)
    (e : DaleElem S.card) :
    P.daleSet e =
      let hd : 1 ≤ S.card := Nat.succ_le_of_lt (Nat.zero_lt_of_lt e.rank.isLt)
      (Finset.univ.filter (fun g : Fin (S.card + 1) ↦ permDaleGap hd P.extOrder g = e)).biUnion
        fun g ↦ (P.gapElemSet g).filter (· < pinnacleBoundary S n (e.rank.val + 1)) := rfl

@[simp, grind =]
theorem CyclicPlacement.daleSet_permDaleGap {S : Finset ℕ} {n : ℕ} (hd : 1 ≤ S.card)
    (P : CyclicPlacement S n) (g : Fin (S.card + 1)) :
    P.daleSet (permDaleGap hd P.extOrder g) =
      (P.gapElemSet g).filter
        (· < pinnacleBoundary S n ((permDaleGap hd P.extOrder g).rank.val + 1)) := by
  rw [CyclicPlacement.daleSet_def]; dsimp only
  have hflt : Finset.univ.filter
      (fun g' : Fin (S.card + 1) ↦ permDaleGap hd P.extOrder g' = permDaleGap hd P.extOrder g) =
      {g} := by
    ext g'; simp [(permDaleGap_injective hd P.extOrder).eq_iff]
  rw [hflt, Finset.singleton_biUnion]

end Placements

end Papers.arxiv_2105_10388
