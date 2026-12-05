module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08122.Examples2

/-!
# Concrete Lattice Separations for Figures 1–6

This module provides computable validators for semidistrim label independence, semidistributivity,
rank-based chain bounds, extremal/trim chains, and overlapping cover labelings, and proves the
concrete lattice separation theorems for Figures 1–6 of Colin Defant and Nathan Williams,
*Semidistrim Lattices* (`arXiv:2111.08122v1`):

- `fig1Left_semidistributive_not_trim`: `Fig1Left` is semidistributive but not trim.
- `fig1Middle_trim_not_semidistributive`: `Fig1Middle` is trim but not semidistributive.
- `fig1Right_semidistrim_not_trim_not_semidistributive`: `Fig1Right` is semidistrim, not trim, and
  not semidistributive.
- `fig2_paired_not_uniquelyPaired`: `Fig2` ($\mathcal{M}_3$) is paired but not uniquely paired.
- `fig3_extremal_uniquelyPaired_not_trim`: `Fig3` is extremal and uniquely paired, has a
  join-irreducible with $|\mathcal{M}(j_3)| > 1$, and is not trim.
- `fig4_compatiblyDismantlable_not_semidistrim` (Example 4.2): `Fig4` has dismantling pair
  $(j_0, m_0)$, is compatibly dismantlable, and is neither semidistrim nor semidistributive.
- `fig5_compatiblyDismantlable_iic_not_compatiblyDismantlable`: `Fig5` is compatibly dismantlable,
  whereas its lower interval $[\hat{0}, m_1]$ is not compatibly dismantlable.
- `fig6_overlapping_bijective_not_compatiblyDismantlable`: `Fig6` is uniquely paired and
  overlapping with bijective independent-set join map, yet is not compatibly dismantlable.

Figures 7–12 are proved in `Papers/arxiv_2111_08122/Counterexamples.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08122

section PropertyValidators

theorem isJoinBound_iff_tableSup {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (hValid : isValidLatticeTable n le bot top = true) {i j u : Fin n} :
    isJoinBound n le i j u = true ↔ u = tableSup n le top i j := by
  refine ⟨fun hu => ?_, fun h => h ▸ table_sup_spec hValid i j⟩
  have hs := table_sup_spec hValid i j
  rw [isJoinBound_def] at hu hs
  simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hu hs
  exact table_antisymm hValid u _
    ((hu.2 _).resolve_left (by simp [hs.1.1, hs.1.2]))
    ((hs.2 _).resolve_left (by simp [hu.1.1, hu.1.2]))

theorem isMeetBound_iff_tableInf {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (hValid : isValidLatticeTable n le bot top = true) {i j u : Fin n} :
    isMeetBound n le i j u = true ↔ u = tableInf n le bot i j := by
  refine ⟨fun hu => ?_, fun h => h ▸ table_inf_spec hValid i j⟩
  have hi := table_inf_spec hValid i j
  rw [isMeetBound_def] at hu hi
  simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hu hi
  exact table_antisymm hValid u _
    ((hi.2 _).resolve_left (by simp [hu.1.1, hu.1.2]))
    ((hu.2 _).resolve_left (by simp [hi.1.1, hi.1.2]))

/-- Boolean check of join-semidistributivity on `(Fin n, le, bot, top)`. -/
@[expose] def checkJoinSemidistrib (n : ℕ) (le : Fin n → Fin n → Bool) (_bot _top : Fin n) : Bool :=
  finAll n fun x => finAll n fun y => finAll n fun z =>
    finAll n fun s => !(isJoinBound n le x y s && isJoinBound n le x z s) ||
      finAny n fun m => isMeetBound n le y z m && isJoinBound n le x m s

/-- Boolean check of meet-semidistributivity on `(Fin n, le, bot, top)`. -/
@[expose] def checkMeetSemidistrib (n : ℕ) (le : Fin n → Fin n → Bool) (_bot _top : Fin n) : Bool :=
  finAll n fun x => finAll n fun y => finAll n fun z =>
    finAll n fun m => !(isMeetBound n le x y m && isMeetBound n le x z m) ||
      finAny n fun s => isJoinBound n le y z s && isMeetBound n le x s m

theorem isJoinSemidistributive_of_check {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (hc : checkJoinSemidistrib n le bot top = true) :
    Order.IsJoinSemidistributive α := by
  simp only [checkJoinSemidistrib, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    finAny_eq_true, Bool.and_eq_true, isJoinBound_iff_tableSup hValid,
    isMeetBound_iff_tableInf hValid] at hc
  refine ⟨fun x y z hxy => e.injective ?_⟩
  have hxy' : tableSup n le top (e x) (e y) = tableSup n le top (e x) (e z) := by
    have h := congrArg e hxy
    rwa [table_e_sup e le bot top hValid hLE, table_e_sup e le bot top hValid hLE] at h
  obtain ⟨m, rfl, hs⟩ := (hc (e x) (e y) (e z) (tableSup n le top (e x) (e y))).resolve_left
    (by rw [table_sup_spec hValid, hxy', table_sup_spec hValid]; decide)
  rw [table_e_sup e le bot top hValid hLE, table_e_inf e le bot top hValid hLE,
    table_e_sup e le bot top hValid hLE, hs]

theorem isMeetSemidistributive_of_check {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (hc : checkMeetSemidistrib n le bot top = true) :
    Order.IsMeetSemidistributive α := by
  simp only [checkMeetSemidistrib, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    finAny_eq_true, Bool.and_eq_true, isJoinBound_iff_tableSup hValid,
    isMeetBound_iff_tableInf hValid] at hc
  refine ⟨fun x y z hxy => e.injective ?_⟩
  have hxy' : tableInf n le bot (e x) (e y) = tableInf n le bot (e x) (e z) := by
    have h := congrArg e hxy
    rwa [table_e_inf e le bot top hValid hLE, table_e_inf e le bot top hValid hLE] at h
  obtain ⟨s, rfl, hm⟩ := (hc (e x) (e y) (e z) (tableInf n le bot (e x) (e y))).resolve_left
    (by rw [table_inf_spec hValid, hxy', table_inf_spec hValid]; decide)
  rw [table_e_inf e le bot top hValid hLE, table_e_sup e le bot top hValid hLE,
    table_e_inf e le bot top hValid hLE, hm]

theorem isSemidistributive_of_check {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (hJ : checkJoinSemidistrib n le bot top = true)
    (hM : checkMeetSemidistrib n le bot top = true) :
    Order.IsSemidistributive α := by
  let _ := isJoinSemidistributive_of_check e le bot top hValid hLE hJ
  let _ := isMeetSemidistributive_of_check e le bot top hValid hLE hM
  exact ⟨⟩

theorem not_isJoinSemidistributive_of_witness {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top x y z s w : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ a b : α, a ≤ b ↔ le (e a) (e b) = true)
    (hs1 : isJoinBound n le x y s = true)
    (hs2 : isJoinBound n le x z s = true)
    (hw : isMeetBound n le y z w = true)
    (hnot : isJoinBound n le x w s = false) :
    ¬ Order.IsJoinSemidistributive α := fun hJ => by
  have hsup1 : tableSup n le top x y = s := ((isJoinBound_iff_tableSup hValid).mp hs1).symm
  have hsup2 : tableSup n le top x z = s := ((isJoinBound_iff_tableSup hValid).mp hs2).symm
  have hinf : tableInf n le bot y z = w := ((isMeetBound_iff_tableInf hValid).mp hw).symm
  have h1 : e.symm x ⊔ e.symm y = e.symm x ⊔ e.symm z := e.injective (by
    rw [table_e_sup e le bot top hValid hLE, table_e_sup e le bot top hValid hLE]
    simp only [e.apply_symm_apply, hsup1, hsup2])
  have h2 := congrArg e (hJ.join_inf_eq (e.symm x) (e.symm y) (e.symm z) h1)
  rw [table_e_sup e le bot top hValid hLE, table_e_inf e le bot top hValid hLE,
    table_e_sup e le bot top hValid hLE] at h2
  simp only [e.apply_symm_apply, hinf, hsup1] at h2
  exact Bool.eq_false_iff.mp hnot ((isJoinBound_iff_tableSup hValid).mpr h2.symm)

/-- Boolean check that `rk` is strictly monotone along `<` and bounded by `maxRk`. -/
@[expose] def checkRankBound (n : ℕ) (le : Fin n → Fin n → Bool) (rk : Array ℕ) (maxRk : ℕ) :
    Bool :=
  finAll n (fun i => decide (rk.getD i.1 0 ≤ maxRk)) &&
  finAll n fun i => finAll n fun j =>
    !(le i j && !(le j i)) || decide (rk.getD i.1 0 < rk.getD j.1 0)

theorem chain_length_le_of_checkRankBound {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {rk : Array ℕ} {maxRk : ℕ} (hRk : checkRankBound n le rk maxRk = true) :
    ∀ (m : ℕ) (d : Fin (m + 1) → α), StrictMono d → m ≤ maxRk := by
  simp only [checkRankBound, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hRk
  intro m d hd
  have hstep : ∀ k : Fin (m + 1), k.1 ≤ rk.getD (e (d k)).1 0 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
      have hlt : d ⟨k, hk'⟩ < d ⟨k + 1, hk⟩ := hd (Nat.lt_succ_self k)
      have h1 : le (e (d ⟨k, hk'⟩)) (e (d ⟨k + 1, hk⟩)) = true := (hLE _ _).mp hlt.le
      have h2 : le (e (d ⟨k + 1, hk⟩)) (e (d ⟨k, hk'⟩)) = false :=
        Bool.eq_false_iff.mpr fun h => hlt.not_ge ((hLE _ _).mpr h)
      have hrk_lt : rk.getD (e (d ⟨k, hk'⟩)).1 0 < rk.getD (e (d ⟨k + 1, hk⟩)).1 0 :=
        (hRk.2 (e (d ⟨k, hk'⟩)) (e (d ⟨k + 1, hk⟩))).resolve_left (by simp [h1, h2])
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') hrk_lt)
  exact (hstep (Fin.last m)).trans (hRk.1 (e (d (Fin.last m))))

theorem supIrred_iff_isJoinIrredIcc_bot_top {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (x : α) :
    SupIrred x ↔ isJoinIrredIcc n le bot top (e x) = true := by
  have hbot := table_symm_bot e le bot top hValid hLE
  have htop := table_symm_top e le bot top hValid hLE
  let _ : Fact (e.symm bot ≤ e.symm top) := ⟨hbot ▸ htop ▸ bot_le⟩
  let iso := iccBoundsOrderIso hbot htop
  constructor
  · intro hx
    have hI := ((joinIrredOrderIsoEquiv iso).symm ⟨x, hx⟩).2
    rw [coe_joinIrredOrderIsoEquiv_symm] at hI
    exact (supIrred_icc_iff_isJoinIrredIcc e le hLE bot top (iso.symm x)).mp hI
  · intro hB
    have hI := (supIrred_icc_iff_isJoinIrredIcc e le hLE bot top (iso.symm x)).mpr hB
    have hx := (joinIrredOrderIsoEquiv iso ⟨iso.symm x, hI⟩).2
    rwa [coe_joinIrredOrderIsoEquiv, iso.apply_symm_apply] at hx

theorem infIrred_iff_isMeetIrredIcc_bot_top {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (x : α) :
    InfIrred x ↔ isMeetIrredIcc n le bot top (e x) = true := by
  have hbot := table_symm_bot e le bot top hValid hLE
  have htop := table_symm_top e le bot top hValid hLE
  let _ : Fact (e.symm bot ≤ e.symm top) := ⟨hbot ▸ htop ▸ bot_le⟩
  let iso := iccBoundsOrderIso hbot htop
  constructor
  · intro hx
    have hI := ((meetIrredOrderIsoEquiv iso).symm ⟨x, hx⟩).2
    rw [coe_meetIrredOrderIsoEquiv_symm] at hI
    exact (infIrred_icc_iff_isMeetIrredIcc e le hLE bot top (iso.symm x)).mp hI
  · intro hB
    have hI := (infIrred_icc_iff_isMeetIrredIcc e le hLE bot top (iso.symm x)).mpr hB
    have hx := (meetIrredOrderIsoEquiv iso ⟨iso.symm x, hI⟩).2
    rwa [coe_meetIrredOrderIsoEquiv, iso.apply_symm_apply] at hx

theorem natCard_joinIrred_eq_finCount {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) :
    Nat.card {j : α // SupIrred j} = finCount n (isJoinIrredIcc n le bot top) :=
  natCard_subtype_eq_finCount e (supIrred_iff_isJoinIrredIcc_bot_top e le bot top hValid hLE)

theorem natCard_meetIrred_eq_finCount {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) :
    Nat.card {m : α // InfIrred m} = finCount n (isMeetIrredIcc n le bot top) :=
  natCard_subtype_eq_finCount e (infIrred_iff_isMeetIrredIcc_bot_top e le bot top hValid hLE)

theorem not_isExtremalLattice_of_rankBound {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {rk : Array ℕ} {maxRk : ℕ} (hRk : checkRankBound n le rk maxRk = true)
    (hLt : maxRk < finCount n (isJoinIrredIcc n le bot top)) :
    ¬ Order.IsExtremalLattice α := by
  rintro ⟨⟨k, c, _, _, hcov, _, hJ, _⟩⟩
  rw [natCard_joinIrred_eq_finCount e le bot top hValid hLE] at hJ
  have hmono : StrictMono (fun i : Fin (k + 1) => c i.1) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (hcov i.1 i.2).lt
  have hle := chain_length_le_of_checkRankBound e le hLE hRk k (fun i => c i.1) hmono
  omega

/-- Boolean test that `x` is left-modular in `(Fin n, le, bot, top)`. -/
@[expose] def isLeftModB (n : ℕ) (le : Fin n → Fin n → Bool) (_bot _top x : Fin n) : Bool :=
  finAll n fun y => finAll n fun z =>
    !(le y z) ||
      finAny n fun s => isJoinBound n le y x s &&
        finAny n fun m => isMeetBound n le x z m &&
          finAny n fun u => isMeetBound n le s z u && isJoinBound n le y m u

theorem isLeftModular_iff_isLeftModB {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (x : α) :
    Order.IsLeftModular x ↔ isLeftModB n le bot top (e x) = true := by
  rw [Order.isLeftModular_iff]
  simp only [isLeftModB, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', finAny_eq_true,
    Bool.and_eq_true, isJoinBound_iff_tableSup hValid, isMeetBound_iff_tableInf hValid]
  constructor
  · intro h y z
    by_cases hyz : le y z = true
    · right
      have hyz' : e.symm y ≤ e.symm z :=
        (hLE _ _).mpr (by simpa [e.apply_symm_apply] using hyz)
      have heq := congrArg e (h (e.symm y) (e.symm z) hyz')
      rw [table_e_inf e le bot top hValid hLE, table_e_sup e le bot top hValid hLE,
        table_e_sup e le bot top hValid hLE, table_e_inf e le bot top hValid hLE,
        e.apply_symm_apply, e.apply_symm_apply] at heq
      exact ⟨_, rfl, _, rfl, _, rfl, heq⟩
    · left; exact Bool.eq_false_iff.mpr hyz
  · intro h y z hyz
    apply e.injective
    have hyzB : le (e y) (e z) = true := (hLE y z).mp hyz
    obtain ⟨s, rfl, m, rfl, u, rfl, hu⟩ := (h (e y) (e z)).resolve_left (by simp [hyzB])
    rw [table_e_inf e le bot top hValid hLE, table_e_sup e le bot top hValid hLE,
      table_e_sup e le bot top hValid hLE, table_e_inf e le bot top hValid hLE, hu]

/-- Clean `List (Fin n)` saturated-chain verifier from `a` to `b`. -/
@[expose] def checkChainList (n : ℕ) (le : Fin n → Fin n → Bool) (a b : Fin n) :
    List (Fin n) → Bool
  | [] => false
  | [x] => (x == a) && (x == b)
  | x :: y :: rest =>
    (x == a) && isCovBy n le x y && checkChainList n le y b (y :: rest)

private lemma exists_chain_of_checkChainList {α : Type*} [Lattice α] {n : ℕ} (e : α ≃ Fin n)
    (le : Fin n → Fin n → Bool) (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) :
    ∀ (l : List (Fin n)) (a b : Fin n),
      checkChainList n le a b l = true →
      ∃ c : ℕ → α,
        c 0 = e.symm a ∧ c (l.length - 1) = e.symm b ∧
        (∀ i < l.length - 1, c i ⋖ c (i + 1)) ∧
        (∀ i ≤ l.length - 1, e (c i) ∈ l)
  | [], _, _, h => nomatch h
  | [x], a, b, h => by
    simp only [checkChainList, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => e.symm x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ => by simp [e.apply_symm_apply]⟩
  | x :: y :: rest, a, b, h => by
    simp only [checkChainList, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hcov⟩, hrest⟩ := h
    obtain ⟨c', hc'0, hc'end, hc'cov, hc'mem⟩ :=
      exists_chain_of_checkChainList e le hLE (y :: rest) y b hrest
    let c : ℕ → α := fun i => match i with | 0 => e.symm x | j + 1 => c' j
    refine ⟨c, rfl, hc'end, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero =>
        change e.symm x ⋖ c' 0
        rw [hc'0]
        exact (table_covBy_iff e le hLE _ _).mpr (by simpa [e.apply_symm_apply] using hcov)
      | succ j => exact hc'cov j (Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => simp [c, e.apply_symm_apply]
      | succ j => exact List.mem_cons_of_mem x (hc'mem j (Nat.le_of_succ_le_succ hi))

theorem isExtremalLattice_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (chain : List (Fin n)) (rk : Array ℕ) (k : ℕ)
    (hlen : chain.length = k + 1)
    (hChain : checkChainList n le bot top chain = true)
    (hRk : checkRankBound n le rk k = true)
    (hJ : finCount n (isJoinIrredIcc n le bot top) = k)
    (hM : finCount n (isMeetIrredIcc n le bot top) = k) :
    Order.IsExtremalLattice α := by
  obtain ⟨c, hc0, hcend, hcov, _⟩ := exists_chain_of_checkChainList e le hLE chain bot top hChain
  have hlen' : chain.length - 1 = k := by omega
  rw [hlen'] at hcend hcov
  rw [table_symm_bot e le bot top hValid hLE] at hc0
  rw [table_symm_top e le bot top hValid hLE] at hcend
  refine ⟨⟨k, c, hc0, hcend, hcov, chain_length_le_of_checkRankBound e le hLE hRk, ?_, ?_⟩⟩
  · rw [natCard_joinIrred_eq_finCount e le bot top hValid hLE, hJ]
  · rw [natCard_meetIrred_eq_finCount e le bot top hValid hLE, hM]

theorem isTrimLattice_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    (chain : List (Fin n)) (rk : Array ℕ) (k : ℕ)
    (hlen : chain.length = k + 1)
    (hChain : checkChainList n le bot top chain = true)
    (hLM : chain.all (isLeftModB n le bot top) = true)
    (hRk : checkRankBound n le rk k = true)
    (hJ : finCount n (isJoinIrredIcc n le bot top) = k)
    (hM : finCount n (isMeetIrredIcc n le bot top) = k) :
    Order.IsTrimLattice α := by
  have hExt := isExtremalLattice_of_check e le bot top hValid hLE chain rk k hlen hChain hRk hJ hM
  obtain ⟨c, hc0, hcend, hcov, hmem⟩ :=
    exists_chain_of_checkChainList e le hLE chain bot top hChain
  have hlen' : chain.length - 1 = k := by omega
  rw [hlen'] at hcend hcov hmem
  rw [table_symm_bot e le bot top hValid hLE] at hc0
  rw [table_symm_top e le bot top hValid hLE] at hcend
  have hLM_lat : Order.IsLeftModularLattice α := ⟨⟨k, c, hc0, hcend, hcov, fun i hi =>
    (isLeftModular_iff_isLeftModB e le bot top hValid hLE (c i)).mpr
      (List.all_eq_true.mp hLM _ (hmem i hi))⟩⟩
  exact Order.isTrimLattice_iff.mpr ⟨hExt, hLM_lat⟩

/-- Strictly evaluates `p` across `0..k-1` into a concrete `List Bool` accumulator. -/
@[expose] def memoPredAux {n : ℕ} (p : Fin n → Bool) : (k : ℕ) → k ≤ n → List Bool → List Bool
  | 0, _, acc => acc
  | m + 1, hk, acc =>
    match p ⟨m, Nat.lt_of_succ_le hk⟩ with
    | true => memoPredAux p m (Nat.le_of_succ_le hk) (true :: acc)
    | false => memoPredAux p m (Nat.le_of_succ_le hk) (false :: acc)

/-- Strictly evaluates `p : Fin n → Bool` into a ground `List Bool` of length `n`. -/
@[expose] def memoPred (n : ℕ) (p : Fin n → Bool) : List Bool :=
  memoPredAux p n le_rfl []

private lemma memoPredAux_getD {n : ℕ} (p : Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : List Bool) (i : Fin n),
      (memoPredAux p k hk acc).getD i.1 false =
        if h : i.1 < k then p ⟨i.1, Nat.lt_of_lt_of_le h hk⟩ else acc.getD (i.1 - k) false
  | 0, _, _, _ => by simp [memoPredAux]
  | m + 1, hk, acc, i => by
    have hstep : ∀ b : Bool,
        (memoPredAux p m (Nat.le_of_succ_le hk) (b :: acc)).getD i.1 false =
          if h : i.1 < m + 1 then
            (if i.1 = m then b else p ⟨i.1, Nat.lt_of_lt_of_le h hk⟩)
          else acc.getD (i.1 - (m + 1)) false := fun b => by
      rw [memoPredAux_getD]
      by_cases hlt : i.1 < m
      · have hne : i.1 ≠ m := Nat.ne_of_lt hlt
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : i.1 = m
        · subst heq; simp
        · have hgt : ¬ i.1 < m + 1 := fun h =>
            heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
          have hsub : i.1 - m = (i.1 - (m + 1)) + 1 := by omega
          simp [hlt, hgt, hsub]
    unfold memoPredAux
    cases hp : p ⟨m, Nat.lt_of_succ_le hk⟩ <;> rw [hstep]
    · by_cases h1 : i.1 < m + 1 <;> by_cases h2 : i.1 = m <;> simp_all
    · by_cases h1 : i.1 < m + 1 <;> by_cases h2 : i.1 = m <;> simp_all

private lemma memoPred_getD {n : ℕ} (p : Fin n → Bool) (i : Fin n) :
    (memoPred n p).getD i.1 false = p i := by
  rw [memoPred, memoPredAux_getD]; simp [i.2]

/-- Strictly evaluates `r : Fin n → Fin n → Bool` across rows `0..k-1`. -/
@[expose] def memoRelAux {n : ℕ} (r : Fin n → Fin n → Bool) :
    (k : ℕ) → k ≤ n → List (List Bool) → List (List Bool)
  | 0, _, acc => acc
  | m + 1, hk, acc =>
    memoRelAux r m (Nat.le_of_succ_le hk) (memoPred n (r ⟨m, Nat.lt_of_succ_le hk⟩) :: acc)

/-- Strictly evaluates `r : Fin n → Fin n → Bool` into a `List (List Bool)` table. -/
@[expose] def memoRel (n : ℕ) (r : Fin n → Fin n → Bool) : List (List Bool) :=
  memoRelAux r n le_rfl []

private lemma memoRelAux_getD {n : ℕ} (r : Fin n → Fin n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : List (List Bool)) (i j : Fin n),
      ((memoRelAux r k hk acc).getD i.1 []).getD j.1 false =
        if h : i.1 < k then r ⟨i.1, Nat.lt_of_lt_of_le h hk⟩ j
        else (acc.getD (i.1 - k) []).getD j.1 false
  | 0, _, _, _, _ => by simp [memoRelAux]
  | m + 1, hk, acc, i, j => by
    unfold memoRelAux
    rw [memoRelAux_getD]
    by_cases hlt : i.1 < m
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heq : i.1 = m
      · have hlt1 : i.1 < m + 1 := heq ▸ Nat.lt_succ_self _
        simp only [hlt, hlt1, ↓reduceDIte]
        have hsub : i.1 - m = 0 := by omega
        have hfin : (⟨m, Nat.lt_of_succ_le hk⟩ : Fin n) = ⟨i.1, Nat.lt_of_lt_of_le hlt1 hk⟩ :=
          Fin.ext heq.symm
        rw [hsub, List.getD_cons_zero, hfin, memoPred_getD]
      · have hgt : ¬ i.1 < m + 1 := fun h =>
          heq (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
        have hsub : i.1 - m = (i.1 - (m + 1)) + 1 := by omega
        simp [hlt, hgt, hsub]

private lemma memoRel_getD {n : ℕ} (r : Fin n → Fin n → Bool) (i j : Fin n) :
    ((memoRel n r).getD i.1 []).getD j.1 false = r i j := by
  rw [memoRel, memoRelAux_getD]; simp [i.2]

/-- Boolean check that both `downLabels` and `upLabels` are independent in `galoisSimpleGraph`
for all `x : Fin n`. -/
@[expose] def checkSemidistrimLabels (n : ℕ) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (fwd : Array ℕ) : Bool :=
  let jiL := memoPred n (isJoinIrredIcc n le bot top)
  let covL := memoRel n (isCovBy n le)
  finAll n fun x =>
    finAll n (fun j₁ => !(jiL.getD j₁.1 false) ||
      finAll n (fun j₂ => !(jiL.getD j₂.1 false && !(j₁ == j₂)) ||
        ((le j₁ (mapIdx fwd j₂) && le j₂ (mapIdx fwd j₁)) ||
         ((!(finAny n fun y₁ => (covL.getD y₁.1 []).getD x.1 false &&
              le y₁ (mapIdx fwd j₁) && le j₁ x) ||
           !(finAny n fun y₂ => (covL.getD y₂.1 []).getD x.1 false &&
              le y₂ (mapIdx fwd j₂) && le j₂ x)) &&
          (!(finAny n fun y₁ => (covL.getD x.1 []).getD y₁.1 false &&
              le x (mapIdx fwd j₁) && le j₁ y₁) ||
           !(finAny n fun y₂ => (covL.getD x.1 []).getD y₂.1 false &&
              le x (mapIdx fwd j₂) && le j₂ y₂))))))

/-- Global semidistrimness validator from a `.step bot top ...` dismantling certificate plus
`checkSemidistrimLabels`. -/
theorem isSemidistrimLattice_of_cert {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top j₀ m₀ : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {fwd rev : Array ℕ} {upper lower : DismantleCert n} {steps : ℕ}
    (hc : checkDismantleCert n le bot top steps (.step bot top j₀ m₀ fwd rev upper lower) = true)
    (hLabels : checkSemidistrimLabels n le bot top fwd = true) :
    IsSemidistrimLattice α := by
  have hCD : IsCompatiblyDismantlable α :=
    isCompatiblyDismantlable_of_cert e le bot top hValid hLE rfl hc
  obtain ⟨hUP0, hFwd, _⟩ :=
    isUniquelyPaired_of_check e le bot top hValid hLE
      (checkDismantleCert_step_checkUniquePairIcc hc)
  have hUP_eq : hCD.isUniquelyPairedLattice = hUP0 := Subsingleton.elim _ _
  have hJI : ∀ j : JoinIrred α, isJoinIrredIcc n le bot top (e j.1) = true := fun j =>
    (supIrred_iff_isJoinIrredIcc_bot_top e le bot top hValid hLE j.1).mp j.2
  simp only [checkSemidistrimLabels, memoPred_getD, memoRel_getD, finAll_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true'] at hLabels
  rw [isSemidistrimLattice_def]
  refine ⟨hCD, fun x => ⟨fun j₁ hj₁ j₂ hj₂ hne hadj => ?_, fun j₁ hj₁ j₂ hj₂ hne hadj => ?_⟩⟩
  · obtain ⟨y₁, hy₁_cov, hy₁_m, hj₁_x⟩ := mem_downLabels_iff.mp hj₁
    obtain ⟨y₂, hy₂_cov, hy₂_m, hj₂_x⟩ := mem_downLabels_iff.mp hj₂
    have hneB : ¬ (e j₁.1 == e j₂.1) = true :=
      fun h => hne (Subtype.ext (e.injective (beq_iff_eq.mp h)))
    have h1B : ¬ isJoinIrredIcc n le bot top (e j₁.1) = false :=
      Bool.eq_false_iff.not.mpr (not_not.mpr (hJI j₁))
    have h2T : (isJoinIrredIcc n le bot top (e j₂.1) && !(e j₁.1 == e j₂.1)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨hJI j₂, (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr hneB)⟩
    have h2B : ¬ (isJoinIrredIcc n le bot top (e j₂.1) && !(e j₁.1 == e j₂.1)) = false := by
      rw [h2T]; decide
    have hL := ((hLabels (e x) (e j₁.1)).resolve_left h1B (e j₂.1)).resolve_left h2B
    have hex₁ : finAny n (fun y => isCovBy n le y (e x) &&
        le y (mapIdx fwd (e j₁.1)) && le (e j₁.1) (e x)) = true := by
      rw [finAny_eq_true]
      refine ⟨e y₁, ?_⟩
      simp only [Bool.and_eq_true]
      have hm1 : le (e y₁) (e (uniquePairing hUP0 j₁ : α)) = true := (hLE _ _).mp (hUP_eq ▸ hy₁_m)
      rw [hFwd j₁] at hm1
      exact ⟨⟨(table_covBy_iff e le hLE y₁ x).mp hy₁_cov, hm1⟩, (hLE _ _).mp hj₁_x⟩
    have hex₂ : finAny n (fun y => isCovBy n le y (e x) &&
        le y (mapIdx fwd (e j₂.1)) && le (e j₂.1) (e x)) = true := by
      rw [finAny_eq_true]
      refine ⟨e y₂, ?_⟩
      simp only [Bool.and_eq_true]
      have hm2 : le (e y₂) (e (uniquePairing hUP0 j₂ : α)) = true := (hLE _ _).mp (hUP_eq ▸ hy₂_m)
      rw [hFwd j₂] at hm2
      exact ⟨⟨(table_covBy_iff e le hLE y₂ x).mp hy₂_cov, hm2⟩, (hLE _ _).mp hj₂_x⟩
    have hboth : le (e j₁.1) (mapIdx fwd (e j₂.1)) = true ∧
        le (e j₂.1) (mapIdx fwd (e j₁.1)) = true := by
      rcases hL with hok | ⟨hbad | hbad, _⟩
      · exact hok
      · exact absurd hex₁ (Bool.eq_false_iff.mp hbad)
      · exact absurd hex₂ (Bool.eq_false_iff.mp hbad)
    rw [galoisSimpleGraph_adj, galoisGraph_adj, galoisGraph_adj] at hadj
    rcases hadj with ⟨hn, _⟩ | ⟨hn, _⟩
    · exact hn ((hLE _ _).mpr (by rw [hUP_eq, hFwd j₂]; exact hboth.1))
    · exact hn ((hLE _ _).mpr (by rw [hUP_eq, hFwd j₁]; exact hboth.2))
  · obtain ⟨y₁, hy₁_cov, hx_m₁, hj₁_y₁⟩ := mem_upLabels_iff.mp hj₁
    obtain ⟨y₂, hy₂_cov, hx_m₂, hj₂_y₂⟩ := mem_upLabels_iff.mp hj₂
    have hneB : ¬ (e j₁.1 == e j₂.1) = true :=
      fun h => hne (Subtype.ext (e.injective (beq_iff_eq.mp h)))
    have h1B : ¬ isJoinIrredIcc n le bot top (e j₁.1) = false :=
      Bool.eq_false_iff.not.mpr (not_not.mpr (hJI j₁))
    have h2T : (isJoinIrredIcc n le bot top (e j₂.1) && !(e j₁.1 == e j₂.1)) = true :=
      (Bool.and_eq_true _ _).mpr ⟨hJI j₂, (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr hneB)⟩
    have h2B : ¬ (isJoinIrredIcc n le bot top (e j₂.1) && !(e j₁.1 == e j₂.1)) = false := by
      rw [h2T]; decide
    have hL := ((hLabels (e x) (e j₁.1)).resolve_left h1B (e j₂.1)).resolve_left h2B
    have hex₁ : finAny n (fun y => isCovBy n le (e x) y &&
        le (e x) (mapIdx fwd (e j₁.1)) && le (e j₁.1) y) = true := by
      rw [finAny_eq_true]
      refine ⟨e y₁, ?_⟩
      simp only [Bool.and_eq_true]
      have hm1 : le (e x) (e (uniquePairing hUP0 j₁ : α)) = true := (hLE _ _).mp (hUP_eq ▸ hx_m₁)
      rw [hFwd j₁] at hm1
      exact ⟨⟨(table_covBy_iff e le hLE x y₁).mp hy₁_cov, hm1⟩, (hLE _ _).mp hj₁_y₁⟩
    have hex₂ : finAny n (fun y => isCovBy n le (e x) y &&
        le (e x) (mapIdx fwd (e j₂.1)) && le (e j₂.1) y) = true := by
      rw [finAny_eq_true]
      refine ⟨e y₂, ?_⟩
      simp only [Bool.and_eq_true]
      have hm2 : le (e x) (e (uniquePairing hUP0 j₂ : α)) = true := (hLE _ _).mp (hUP_eq ▸ hx_m₂)
      rw [hFwd j₂] at hm2
      exact ⟨⟨(table_covBy_iff e le hLE x y₂).mp hy₂_cov, hm2⟩, (hLE _ _).mp hj₂_y₂⟩
    have hboth : le (e j₁.1) (mapIdx fwd (e j₂.1)) = true ∧
        le (e j₂.1) (mapIdx fwd (e j₁.1)) = true := by
      rcases hL with hok | ⟨_, hbad | hbad⟩
      · exact hok
      · exact absurd hex₁ (Bool.eq_false_iff.mp hbad)
      · exact absurd hex₂ (Bool.eq_false_iff.mp hbad)
    rw [galoisSimpleGraph_adj, galoisGraph_adj, galoisGraph_adj] at hadj
    rcases hadj with ⟨hn, _⟩ | ⟨hn, _⟩
    · exact hn ((hLE _ _).mpr (by rw [hUP_eq, hFwd j₂]; exact hboth.1))
    · exact hn ((hLE _ _).mpr (by rw [hUP_eq, hFwd j₁]; exact hboth.2))

/-- Boolean check of the overlapping property for a uniquely paired table lattice with pairing
lookup `fwd`. -/
@[expose] def checkOverlapping (n : ℕ) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (fwd : Array ℕ) : Bool :=
  let jiL := memoPred n (isJoinIrredIcc n le bot top)
  let covL := memoRel n (isCovBy n le)
  finAll n fun x => finAll n fun y => !((covL.getD x.1 []).getD y.1 false) ||
    finAny n fun j =>
      jiL.getD j.1 false && le x (mapIdx fwd j) && le j y &&
      finAll n fun j' =>
        !(jiL.getD j'.1 false && le x (mapIdx fwd j') && le j' y) || (j' == j)

theorem isOverlappingLattice_of_check {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {fwd : Array ℕ} {hUP : IsUniquelyPairedLattice α}
    (hFwd : ∀ j : JoinIrred α, e (uniquePairing hUP j : α) = mapIdx fwd (e j.1))
    (hOv : checkOverlapping n le bot top fwd = true) :
    IsOverlappingLattice hUP := by
  have hJI := supIrred_iff_isJoinIrredIcc_bot_top e le bot top hValid hLE
  simp only [checkOverlapping, memoPred_getD, memoRel_getD, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', finAny_eq_true, Bool.and_eq_true, beq_iff_eq] at hOv
  rw [isOverlappingLattice_def]
  intro x y hxy
  have hcovB := (table_covBy_iff e le hLE x y).mp hxy
  obtain ⟨ji, ⟨⟨hjB, hxmB⟩, hjyB⟩, huniq⟩ :=
    (hOv (e x) (e y)).resolve_left (by rw [hcovB]; decide)
  have hji_ir : SupIrred (e.symm ji) :=
    (hJI (e.symm ji)).mpr (by simpa [e.apply_symm_apply] using hjB)
  let j : JoinIrred α := ⟨e.symm ji, hji_ir⟩
  refine ⟨j, ⟨?_, ?_⟩, fun j' hj' => Subtype.ext (e.injective ?_)⟩
  · exact (hLE _ _).mpr (by rw [hFwd j]; simpa [j, e.apply_symm_apply] using hxmB)
  · exact (hLE _ _).mpr (by simpa [j, e.apply_symm_apply] using hjyB)
  · have hj'B : isJoinIrredIcc n le bot top (e j'.1) = true := (hJI j'.1).mp j'.2
    have h1 : le (e x) (mapIdx fwd (e j'.1)) = true := by
      rw [← hFwd j']; exact (hLE _ _).mp hj'.1
    have h2 : le (e j'.1) (e y) = true := (hLE _ _).mp hj'.2
    have heq := (huniq (e j'.1)).resolve_left (by rw [hj'B, h1, h2]; decide)
    simpa [j, e.apply_symm_apply] using heq

/-- Extract `IsDismantlingPair hUP (e.symm j₀) (e.symm m₀)` from a `.step bot top j₀ m₀ ...`
dismantling certificate. -/
theorem isDismantlingPair_of_cert {α : Type*} [Lattice α] [BoundedOrder α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool) (bot top j₀ m₀ : Fin n)
    (hValid : isValidLatticeTable n le bot top = true)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true)
    {fwd rev : Array ℕ} {upper lower : DismantleCert n} {steps : ℕ}
    (hc : checkDismantleCert n le bot top steps (.step bot top j₀ m₀ fwd rev upper lower) = true)
    (hUP : IsUniquelyPairedLattice α) :
    IsDismantlingPair hUP (e.symm j₀) (e.symm m₀) := by
  have hbot := table_symm_bot e le bot top hValid hLE
  have htop := table_symm_top e le bot top hValid hLE
  let _ : Fact (e.symm bot ≤ e.symm top) := ⟨hbot ▸ htop ▸ bot_le⟩
  let I := Set.Icc (e.symm bot) (e.symm top)
  let iso : I ≃o α := iccBoundsOrderIso hbot htop
  have hRes := isCompatiblyDismantlable_icc_of_cert e le bot top hValid hLE
    (.step bot top j₀ m₀ fwd rev upper lower) bot top rfl hc
  let hUP_I := hRes.1.isUniquelyPairedLattice
  have hj₀_mem : e.symm j₀ ∈ I := ⟨hbot ▸ bot_le, htop ▸ le_top⟩
  have hm₀_mem : e.symm m₀ ∈ I := ⟨hbot ▸ bot_le, htop ▸ le_top⟩
  let j₀I : I := ⟨e.symm j₀, hj₀_mem⟩
  let m₀I : I := ⟨e.symm m₀, hm₀_mem⟩
  have hdI := hRes.2 j₀ m₀ fwd rev upper lower rfl hUP_I hj₀_mem hm₀_mem
  let eU : Set.Ici j₀I ≃o Set.Ici (e.symm j₀) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hbot ▸ bot_le, htop ▸ le_top⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let eD : Set.Iic m₀I ≃o Set.Iic (e.symm m₀) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hbot ▸ bot_le, htop ▸ le_top⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hp : Order.IsPrimePair (e.symm j₀) (e.symm m₀) := fun x =>
    hdI.primePair ⟨x, hbot ▸ bot_le, htop ▸ le_top⟩
  have hU_CD : IsCompatiblyDismantlable (Set.Ici (e.symm j₀)) :=
    isCompatiblyDismantlable_of_orderIso eU hdI.upperDismantlable
  have hD_CD : IsCompatiblyDismantlable (Set.Iic (e.symm m₀)) :=
    isCompatiblyDismantlable_of_orderIso eD hdI.lowerDismantlable
  have hsup_coe : ∀ a b : I, ((a ⊔ b : I) : α) = a.1 ⊔ b.1 := fun a b =>
    le_antisymm
      (Subtype.coe_le_coe.mpr (sup_le (a := a) (b := b) le_sup_left le_sup_right))
      (sup_le (Subtype.coe_le_coe.mpr (le_sup_left (a := a) (b := b)))
        (Subtype.coe_le_coe.mpr (le_sup_right (a := a) (b := b))))
  have hinf_coe : ∀ a b : I, ((a ⊓ b : I) : α) = a.1 ⊓ b.1 := fun a b =>
    le_antisymm
      (le_inf (Subtype.coe_le_coe.mpr (inf_le_left (a := a) (b := b)))
        (Subtype.coe_le_coe.mpr (inf_le_right (a := a) (b := b))))
      (Subtype.coe_le_coe.mpr (le_inf (a := a) (b := b) inf_le_left inf_le_right))
  have hpair_eq : ∀ j : JoinIrred α,
      (uniquePairing hUP j : α) =
        (uniquePairing hUP_I ((joinIrredOrderIsoEquiv iso).symm j) : I).1 := by
    intro j
    have hUP_eq : hUP = isUniquelyPairedLattice_of_orderIso iso hUP_I := Subsingleton.elim _ _
    rw [hUP_eq]
    have h1 := uniquePairing_orderIso_apply iso hUP_I ((joinIrredOrderIsoEquiv iso).symm j)
    rw [(joinIrredOrderIsoEquiv iso).apply_symm_apply j] at h1
    exact h1
  have hinv_eq : ∀ m : MeetIrred α,
      ((uniquePairing hUP).symm m : α) =
        ((uniquePairing hUP_I).symm ((meetIrredOrderIsoEquiv iso).symm m) : I).1 := by
    intro m
    set j := (uniquePairing hUP).symm m
    have hm_eq : uniquePairing hUP j = m := (uniquePairing hUP).apply_symm_apply m
    let jI := (joinIrredOrderIsoEquiv iso).symm j
    have h1 := hpair_eq j
    rw [hm_eq] at h1
    have hmI_coe : ((meetIrredOrderIsoEquiv iso).symm m : I).1 = (m : α) :=
      congrArg Subtype.val (coe_meetIrredOrderIsoEquiv_symm iso m)
    have hpairI : uniquePairing hUP_I jI = (meetIrredOrderIsoEquiv iso).symm m :=
      Subtype.ext (Subtype.ext (h1.symm.trans hmI_coe.symm))
    rw [← hpairI, Equiv.symm_apply_apply]
    exact (congrArg Subtype.val (coe_joinIrredOrderIsoEquiv_symm iso j)).symm
  have hαi : ∀ j : JoinIrred α, e.symm j₀ ≤ (uniquePairing hUP j : α) →
      SupIrred (⟨e.symm j₀ ⊔ (j : α), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici (e.symm j₀)) := by
    intro j hj
    let jI := (joinIrredOrderIsoEquiv iso).symm j
    have hjI : j₀I ≤ (uniquePairing hUP_I jI : I) := by
      change e.symm j₀ ≤ (uniquePairing hUP_I jI : I).1; rwa [← hpair_eq j]
    have h_ir := (joinIrredOrderIsoEquiv eU ⟨_, hdI.alpha_supIrred jI hjI⟩).2
    rw [coe_joinIrredOrderIsoEquiv] at h_ir
    have hjI_coe : (jI : I).1 = (j : α) :=
      congrArg Subtype.val (coe_joinIrredOrderIsoEquiv_symm iso j)
    have heq_u : eU ⟨j₀I ⊔ (jI : I), Set.mem_Ici.mpr le_sup_left⟩ =
        (⟨e.symm j₀ ⊔ (j : α), Set.mem_Ici.mpr le_sup_left⟩ : Set.Ici (e.symm j₀)) := by
      apply Subtype.ext
      change ((j₀I ⊔ (jI : I) : I) : α) = _
      rw [hsup_coe, hjI_coe]
    rwa [heq_u] at h_ir
  have hαp : ∀ (j : JoinIrred α) (hj : e.symm j₀ ≤ (uniquePairing hUP j : α)),
      (((uniquePairing hU_CD.isUniquelyPairedLattice
        ⟨⟨e.symm j₀ ⊔ (j : α), Set.mem_Ici.mpr le_sup_left⟩, hαi j hj⟩ :
        MeetIrred (Set.Ici (e.symm j₀))) : Set.Ici (e.symm j₀)) : α) =
        (uniquePairing hUP j : α) := by
    intro j hj
    let jI := (joinIrredOrderIsoEquiv iso).symm j
    have hjI : j₀I ≤ (uniquePairing hUP_I jI : I) := by
      change e.symm j₀ ≤ (uniquePairing hUP_I jI : I).1; rwa [← hpair_eq j]
    have hUP_U_eq : hU_CD.isUniquelyPairedLattice =
        isUniquelyPairedLattice_of_orderIso eU hdI.upperDismantlable.isUniquelyPairedLattice :=
      Subsingleton.elim _ _
    rw [hUP_U_eq]
    let uI : JoinIrred (Set.Ici j₀I) := ⟨_, hdI.alpha_supIrred jI hjI⟩
    have hjI_coe : (jI : I).1 = (j : α) :=
      congrArg Subtype.val (coe_joinIrredOrderIsoEquiv_symm iso j)
    have hu_eq : joinIrredOrderIsoEquiv eU uI =
        ⟨⟨e.symm j₀ ⊔ (j : α), Set.mem_Ici.mpr le_sup_left⟩, hαi j hj⟩ := by
      apply Subtype.ext
      rw [coe_joinIrredOrderIsoEquiv]
      apply Subtype.ext
      change ((j₀I ⊔ (jI : I) : I) : α) = _
      rw [hsup_coe, hjI_coe]
    rw [← hu_eq, uniquePairing_orderIso_apply]
    exact (congrArg Subtype.val (hdI.alpha_pairing jI hjI)).trans (hpair_eq j).symm
  have hαb : Function.Bijective
      (fun j : {j : JoinIrred α // e.symm j₀ ≤ (uniquePairing hUP j : α)} =>
        (⟨⟨e.symm j₀ ⊔ (j.1 : α), Set.mem_Ici.mpr le_sup_left⟩,
          hαi j.1 j.2⟩ : JoinIrred (Set.Ici (e.symm j₀)))) := by
    classical
    let _ : Fintype {j : JoinIrred α // e.symm j₀ ≤ (uniquePairing hUP j : α)} :=
      Fintype.ofFinite _
    let _ : Fintype (JoinIrred (Set.Ici (e.symm j₀))) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ heq => ?_, ?_⟩
    · apply Subtype.ext; apply (uniquePairing hUP).injective; apply Subtype.ext
      exact (hαp j₁.1 j₁.2).symm.trans
        ((congrArg (fun u : JoinIrred (Set.Ici (e.symm j₀)) =>
          (((uniquePairing hU_CD.isUniquelyPairedLattice u : MeetIrred _) :
            Set.Ici (e.symm j₀)) : α)) heq).trans (hαp j₂.1 j₂.2))
    · let eqvM : {j : JoinIrred α // e.symm j₀ ≤ (uniquePairing hUP j : α)} ≃
          {m : MeetIrred α // e.symm j₀ ≤ (m : α)} :=
        ⟨fun j => ⟨uniquePairing hUP j.1, j.2⟩,
         fun m => ⟨(uniquePairing hUP).symm m.1, by simpa using m.2⟩,
         fun j => Subtype.ext ((uniquePairing hUP).symm_apply_apply j.1),
         fun m => Subtype.ext ((uniquePairing hUP).apply_symm_apply m.1)⟩
      exact Fintype.card_congr (eqvM.trans ((iciMeetIrredEquiv (e.symm j₀)).symm.trans
        (uniquePairing hU_CD.isUniquelyPairedLattice).symm))
  have hβi : ∀ m : MeetIrred α, ((uniquePairing hUP).symm m : α) ≤ e.symm m₀ →
      InfIrred (⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic (e.symm m₀)) := by
    intro m hm
    let mI := (meetIrredOrderIsoEquiv iso).symm m
    have hmI : ((uniquePairing hUP_I).symm mI : I) ≤ m₀I := by
      change ((uniquePairing hUP_I).symm mI : I).1 ≤ e.symm m₀; rwa [← hinv_eq m]
    have h_ir := (meetIrredOrderIsoEquiv eD ⟨_, hdI.beta_infIrred mI hmI⟩).2
    rw [coe_meetIrredOrderIsoEquiv] at h_ir
    have hmI_coe : (mI : I).1 = (m : α) :=
      congrArg Subtype.val (coe_meetIrredOrderIsoEquiv_symm iso m)
    have heq_d : eD ⟨m₀I ⊓ (mI : I), Set.mem_Iic.mpr inf_le_left⟩ =
        (⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩ : Set.Iic (e.symm m₀)) := by
      apply Subtype.ext
      change ((m₀I ⊓ (mI : I) : I) : α) = _
      rw [hinf_coe, hmI_coe]
    rwa [heq_d] at h_ir
  have hβp : ∀ (m : MeetIrred α) (hm : ((uniquePairing hUP).symm m : α) ≤ e.symm m₀),
      ((((uniquePairing hD_CD.isUniquelyPairedLattice).symm
        ⟨⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩ :
        JoinIrred (Set.Iic (e.symm m₀))) : Set.Iic (e.symm m₀)) : α) =
        ((uniquePairing hUP).symm m : α) := by
    intro m hm
    let mI := (meetIrredOrderIsoEquiv iso).symm m
    have hmI : ((uniquePairing hUP_I).symm mI : I) ≤ m₀I := by
      change ((uniquePairing hUP_I).symm mI : I).1 ≤ e.symm m₀; rwa [← hinv_eq m]
    have hUP_D_eq : hD_CD.isUniquelyPairedLattice =
        isUniquelyPairedLattice_of_orderIso eD hdI.lowerDismantlable.isUniquelyPairedLattice :=
      Subsingleton.elim _ _
    let dI : MeetIrred (Set.Iic m₀I) := ⟨_, hdI.beta_infIrred mI hmI⟩
    let jD0 := (uniquePairing hdI.lowerDismantlable.isUniquelyPairedLattice).symm dI
    have h1 := uniquePairing_orderIso_apply eD hdI.lowerDismantlable.isUniquelyPairedLattice jD0
    have hdI_eq : uniquePairing hdI.lowerDismantlable.isUniquelyPairedLattice jD0 = dI :=
      Equiv.apply_symm_apply _ _
    rw [hdI_eq] at h1
    have hmI_coe : (mI : I).1 = (m : α) :=
      congrArg Subtype.val (coe_meetIrredOrderIsoEquiv_symm iso m)
    have hd_eq : eD dI.1 = ⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩ := by
      apply Subtype.ext
      change ((m₀I ⊓ (mI : I) : I) : α) = _
      rw [hinf_coe, hmI_coe]
    have hpairD : uniquePairing hD_CD.isUniquelyPairedLattice (joinIrredOrderIsoEquiv eD jD0) =
        ⟨⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩ := by
      rw [hUP_D_eq]; exact Subtype.ext (h1.trans hd_eq)
    have hsymmD : (uniquePairing hD_CD.isUniquelyPairedLattice).symm
        ⟨⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩ =
        joinIrredOrderIsoEquiv eD jD0 :=
      (uniquePairing hD_CD.isUniquelyPairedLattice).symm_apply_eq.mpr hpairD.symm
    have h2 : ((((uniquePairing hD_CD.isUniquelyPairedLattice).symm
        ⟨⟨e.symm m₀ ⊓ (m : α), Set.mem_Iic.mpr inf_le_left⟩, hβi m hm⟩ :
        JoinIrred (Set.Iic (e.symm m₀))) : Set.Iic (e.symm m₀)) : α) =
        (jD0 : Set.Iic m₀I).1.1 := by
      rw [hsymmD, coe_joinIrredOrderIsoEquiv]
      rfl
    rw [h2]
    exact (congrArg Subtype.val (hdI.beta_pairing mI hmI)).trans (hinv_eq m).symm
  have hβb : Function.Bijective
      (fun m : {m : MeetIrred α // ((uniquePairing hUP).symm m : α) ≤ e.symm m₀} =>
        (⟨⟨e.symm m₀ ⊓ (m.1 : α), Set.mem_Iic.mpr inf_le_left⟩,
          hβi m.1 m.2⟩ : MeetIrred (Set.Iic (e.symm m₀)))) := by
    classical
    let _ : Fintype {m : MeetIrred α // ((uniquePairing hUP).symm m : α) ≤ e.symm m₀} :=
      Fintype.ofFinite _
    let _ : Fintype (MeetIrred (Set.Iic (e.symm m₀))) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun m₁ m₂ heq => ?_, ?_⟩
    · apply Subtype.ext; apply (uniquePairing hUP).symm.injective; apply Subtype.ext
      exact (hβp m₁.1 m₁.2).symm.trans
        ((congrArg (fun d : MeetIrred (Set.Iic (e.symm m₀)) =>
          ((((uniquePairing hD_CD.isUniquelyPairedLattice).symm d : JoinIrred _) :
            Set.Iic (e.symm m₀)) : α)) heq).trans (hβp m₂.1 m₂.2))
    · let eqvJ : {m : MeetIrred α // ((uniquePairing hUP).symm m : α) ≤ e.symm m₀} ≃
          {j : JoinIrred α // (j : α) ≤ e.symm m₀} :=
        ⟨fun m => ⟨(uniquePairing hUP).symm m.1, m.2⟩,
         fun j => ⟨uniquePairing hUP j.1, by simpa using j.2⟩,
         fun m => Subtype.ext ((uniquePairing hUP).apply_symm_apply m.1),
         fun j => Subtype.ext ((uniquePairing hUP).symm_apply_apply j.1)⟩
      exact Fintype.card_congr (eqvJ.trans ((iicJoinIrredEquiv (e.symm m₀)).symm.trans
        (uniquePairing hD_CD.isUniquelyPairedLattice)))
  exact ⟨hp, hU_CD, hD_CD, hαi, hαb, hαp, hβi, hβb, hβp⟩

end PropertyValidators

/-! ### Concrete Separations for Figures 1–6 -/

section Separations1To6

/-- **Figure 1 (Left)**: `Fig1Left` is semidistributive but not
trim. -/
theorem fig1Left_semidistributive_not_trim :
    Order.IsSemidistributive Fig1Left ∧ ¬ Order.IsTrimLattice Fig1Left := by
  refine ⟨isSemidistributive_of_check Fig1Left.equivFin Fig1Left.leBool 0 5 Fig1Left.valid
    Fig1Left.le_iff rfl rfl, fun hTrim => ?_⟩
  exact not_isExtremalLattice_of_rankBound Fig1Left.equivFin Fig1Left.leBool 0 5 Fig1Left.valid
    Fig1Left.le_iff (rk := #[0, 1, 1, 2, 2, 3]) (maxRk := 3) rfl (by decide)
    hTrim.toIsExtremalLattice

/-- **Figure 1 (Middle)**: `Fig1Middle` is trim but not
semidistributive. -/
theorem fig1Middle_trim_not_semidistributive :
    Order.IsTrimLattice Fig1Middle ∧ ¬ Order.IsSemidistributive Fig1Middle := by
  refine ⟨isTrimLattice_of_check Fig1Middle.equivFin Fig1Middle.leBool 0 6 Fig1Middle.valid
    Fig1Middle.le_iff [0, 1, 3, 4, 6] #[0, 1, 1, 2, 3, 2, 4] 4 rfl rfl rfl rfl rfl rfl,
    fun hSD => not_isJoinSemidistributive_of_witness Fig1Middle.equivFin Fig1Middle.leBool
      0 6 5 2 3 6 0 Fig1Middle.valid Fig1Middle.le_iff rfl rfl rfl rfl
      hSD.toIsJoinSemidistributive⟩

private def fig1RightCert : DismantleCert 8 :=
  .step 0 6 1 2 #[0, 2, 7, 5, 0, 4, 0, 3] #[0, 0, 1, 7, 5, 3, 0, 2]
    (.step 1 6 3 5 #[0, 0, 0, 5, 3, 4, 0, 0] #[0, 0, 0, 4, 5, 3, 0, 0]
      (.step 3 6 4 3 #[0, 0, 0, 0, 3, 0, 4, 0] #[0, 0, 0, 4, 6, 0, 0, 0]
        (.step 4 6 6 4 #[0, 0, 0, 0, 0, 0, 4, 0] #[0, 0, 0, 0, 6, 0, 0, 0] (.leaf 6) (.leaf 4))
        (.leaf 3))
      (.step 1 5 5 1 #[0, 0, 0, 0, 0, 1, 0, 0] #[0, 5, 0, 0, 0, 0, 0, 0] (.leaf 5) (.leaf 1)))
    (.step 0 2 2 7 #[0, 0, 7, 0, 0, 0, 0, 0] #[7, 0, 0, 0, 0, 0, 0, 2]
      (.leaf 2)
      (.step 0 7 7 0 #[0, 0, 0, 0, 0, 0, 0, 0] #[7, 0, 0, 0, 0, 0, 0, 0] (.leaf 7) (.leaf 0)))

/-- **Figure 1 (Right)**: `Fig1Right` is semidistrim, yet neither trim
nor semidistributive. -/
theorem fig1Right_semidistrim_not_trim_not_semidistributive :
    IsSemidistrimLattice Fig1Right ∧
      ¬ Order.IsTrimLattice Fig1Right ∧
      ¬ Order.IsSemidistributive Fig1Right := by
  refine ⟨isSemidistrimLattice_of_cert Fig1Right.equivFin Fig1Right.leBool 0 6 1 2
    Fig1Right.valid Fig1Right.le_iff (steps := 2)
    (hc := (rfl : checkDismantleCert 8 Fig1Right.leBool 0 6 2 fig1RightCert = true)) rfl,
    fun hTrim => ?_, fun hSD => ?_⟩
  · exact not_isExtremalLattice_of_rankBound Fig1Right.equivFin Fig1Right.leBool 0 6
      Fig1Right.valid Fig1Right.le_iff (rk := #[0, 1, 2, 2, 3, 2, 4, 1]) (maxRk := 4) rfl
      (by decide) hTrim.toIsExtremalLattice
  · exact not_isJoinSemidistributive_of_witness Fig1Right.equivFin Fig1Right.leBool
      0 6 5 2 3 6 0 Fig1Right.valid Fig1Right.le_iff rfl rfl rfl rfl hSD.toIsJoinSemidistributive

/-- **Figure 2**: the diamond lattice `Fig2` ($\mathcal{M}_3$) is paired but
not uniquely paired. -/
theorem fig2_paired_not_uniquelyPaired :
    IsPairedLattice Fig2 ∧ ¬ IsUniquelyPairedLattice Fig2 := by
  have hJI := supIrred_iff_isJoinIrredIcc_bot_top Fig2.equivFin Fig2.leBool 0 4 Fig2.valid
    Fig2.le_iff
  have hMI := infIrred_iff_isMeetIrredIcc_bot_top Fig2.equivFin Fig2.leBool 0 4 Fig2.valid
    Fig2.le_iff
  have hbot2 : (⊥ : Fig2) = ⟨0⟩ :=
    (table_symm_bot Fig2.equivFin Fig2.leBool 0 4 Fig2.valid Fig2.le_iff).symm
  have htop2 : (⊤ : Fig2) = ⟨4⟩ :=
    (table_symm_top Fig2.equivFin Fig2.leBool 0 4 Fig2.valid Fig2.le_iff).symm
  have hjExhaust : ∀ j : JoinIrred Fig2, j.1 = ⟨1⟩ ∨ j.1 = ⟨2⟩ ∨ j.1 = ⟨3⟩ := fun ⟨⟨v⟩, hj⟩ => by
    have hb : isJoinIrredIcc 5 Fig2.leBool 0 4 v = true := (hJI ⟨v⟩).mp hj
    fin_cases v
    exacts [absurd hb (by decide), Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      absurd hb (by decide)]
  have hmExhaust : ∀ m : MeetIrred Fig2, m.1 = ⟨1⟩ ∨ m.1 = ⟨2⟩ ∨ m.1 = ⟨3⟩ := fun ⟨⟨v⟩, hm⟩ => by
    have hb : isMeetIrredIcc 5 Fig2.leBool 0 4 v = true := (hMI ⟨v⟩).mp hm
    fin_cases v
    exacts [absurd hb (by decide), Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
      absurd hb (by decide)]
  let mkPair (fwd rev : Array ℕ)
      (hok : (finAll 5 (fun i => !(isJoinIrredIcc 5 Fig2.leBool 0 4 i) ||
        (isMeetIrredIcc 5 Fig2.leBool 0 4 (mapIdx fwd i) &&
          (mapIdx rev (mapIdx fwd i) == i) &&
          !(Fig2.leBool i (mapIdx fwd i)))) &&
        finAll 5 (fun j => !(isMeetIrredIcc 5 Fig2.leBool 0 4 j) ||
          (isJoinIrredIcc 5 Fig2.leBool 0 4 (mapIdx rev j) &&
            (mapIdx fwd (mapIdx rev j) == j)))) = true) :
      {κ : JoinIrred Fig2 ≃ MeetIrred Fig2 // IsLatticePairing κ ∧
        ∀ j : JoinIrred Fig2, (κ j).1.val = mapIdx fwd j.1.val} := by
    simp only [Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hok
    let κ : JoinIrred Fig2 ≃ MeetIrred Fig2 :=
      { toFun := fun j =>
          have hjB : isJoinIrredIcc 5 Fig2.leBool 0 4 j.1.val = true := (hJI j.1).mp j.2
          ⟨⟨mapIdx fwd j.1.val⟩,
            (hMI _).mpr ((hok.1 j.1.val).resolve_left (by rw [hjB]; decide)).1.1⟩
        invFun := fun m =>
          have hmB : isMeetIrredIcc 5 Fig2.leBool 0 4 m.1.val = true := (hMI m.1).mp m.2
          ⟨⟨mapIdx rev m.1.val⟩,
            (hJI _).mpr ((hok.2 m.1.val).resolve_left (by rw [hmB]; decide)).1⟩
        left_inv := fun j =>
          have hjB : isJoinIrredIcc 5 Fig2.leBool 0 4 j.1.val = true := (hJI j.1).mp j.2
          Subtype.ext (Fig2.ext ((hok.1 j.1.val).resolve_left (by rw [hjB]; decide)).1.2)
        right_inv := fun m =>
          have hmB : isMeetIrredIcc 5 Fig2.leBool 0 4 m.1.val = true := (hMI m.1).mp m.2
          Subtype.ext (Fig2.ext ((hok.2 m.1.val).resolve_left (by rw [hmB]; decide)).2) }
    refine ⟨κ, (isLatticePairing_iff κ).mpr fun j => ?_, fun _ => rfl⟩
    have hj0 : (⟨0⟩ : Fig2) ⋖ j.1 := by
      rcases hjExhaust j with h | h | h <;> (rw [h, Fig2.covBy_iff]; decide)
    have hm4 : (κ j).1 ⋖ (⟨4⟩ : Fig2) := by
      rcases hmExhaust (κ j) with h | h | h <;> (rw [h, Fig2.covBy_iff]; decide)
    have hpred : (⊥ : Fig2) = Order.supIrredPred j.1 :=
      hbot2.trans (Order.eq_supIrredPred_of_covBy j.2 hj0)
    have hsucc : (⊤ : Fig2) = Order.infIrredSucc (κ j).1 :=
      htop2.trans (Order.eq_infIrredSucc_of_covBy (κ j).2 hm4)
    have hjB : isJoinIrredIcc 5 Fig2.leBool 0 4 j.1.val = true := (hJI j.1).mp j.2
    have hnotB := ((hok.1 j.1.val).resolve_left (by rw [hjB]; decide)).2
    exact ⟨hpred ▸ bot_le, hsucc ▸ le_top, fun hle =>
      Bool.eq_false_iff.mp hnotB ((Fig2.le_iff j.1 (κ j).1).mp hle)⟩
  let p₁ := mkPair #[0, 2, 3, 1, 0] #[0, 3, 1, 2, 0] rfl
  let p₂ := mkPair #[0, 3, 1, 2, 0] #[0, 2, 3, 1, 0] rfl
  refine ⟨(isPairedLattice_def Fig2).mpr ⟨p₁.1, p₁.2.1⟩, fun hUP => ?_⟩
  have heq : p₁.1 = p₂.1 :=
    (eq_uniquePairing_of_isLatticePairing hUP p₁.2.1).trans
      (eq_uniquePairing_of_isLatticePairing hUP p₂.2.1).symm
  have hj1 : SupIrred (⟨1⟩ : Fig2) := (hJI ⟨1⟩).mpr rfl
  have hval := congrArg (fun f : JoinIrred Fig2 ≃ MeetIrred Fig2 => (f ⟨⟨1⟩, hj1⟩).1.val) heq
  rw [p₁.2.2 ⟨⟨1⟩, hj1⟩, p₂.2.2 ⟨⟨1⟩, hj1⟩] at hval
  change mapIdx #[0, 2, 3, 1, 0] (1 : Fin 5) = mapIdx #[0, 3, 1, 2, 0] (1 : Fin 5) at hval
  exact absurd hval (by decide)

/-- **Figure 3**: `Fig3` is extremal and uniquely paired, has
$|\mathcal{M}(j_3)| > 1$, and is not trim. -/
theorem fig3_extremal_uniquelyPaired_not_trim :
    Order.IsExtremalLattice Fig3 ∧
      IsUniquelyPairedLattice Fig3 ∧
      ¬ Order.IsTrimLattice Fig3 ∧
      ∃ j : JoinIrred Fig3, 1 < Nat.card ↥(pairedMeetSet j) := by
  have hExt : Order.IsExtremalLattice Fig3 :=
    isExtremalLattice_of_check Fig3.equivFin Fig3.leBool 0 8 Fig3.valid Fig3.le_iff
      [0, 2, 4, 7, 8] #[0, 1, 1, 1, 2, 2, 2, 3, 4] 4 rfl rfl rfl rfl rfl
  obtain ⟨hUP, _, _⟩ := isUniquelyPaired_of_check Fig3.equivFin Fig3.leBool 0 8 Fig3.valid
    Fig3.le_iff (fwd := #[0, 7, 6, 4, 5, 0, 0, 0, 0]) (rev := #[0, 0, 0, 0, 3, 4, 2, 1, 0])
    (steps := 2) rfl
  refine ⟨hExt, hUP, fun hTrim => ?_, ?_⟩
  · obtain ⟨k, c, hc0, hck, hcov, hlm⟩ :=
      hTrim.toIsLeftModularLattice.exists_saturatedChain_isLeftModular
    have hc0' : c 0 = ⟨0⟩ :=
      hc0.trans (table_symm_bot Fig3.equivFin Fig3.leBool 0 8 Fig3.valid Fig3.le_iff).symm
    have hck' : c k = ⟨8⟩ :=
      hck.trans (table_symm_top Fig3.equivFin Fig3.leBool 0 8 Fig3.valid Fig3.le_iff).symm
    have hk1 : 1 < k := by
      by_contra hle
      interval_cases k
      · exact absurd (congrArg Fig3.val (hc0'.symm.trans hck')) (by decide)
      · have hcov08 : (⟨0⟩ : Fig3) ⋖ ⟨8⟩ := hc0' ▸ hck' ▸ hcov 0 Nat.zero_lt_one
        rw [Fig3.covBy_iff] at hcov08
        exact absurd hcov08 (by decide)
    have hcov0 : isCovBy 9 Fig3.leBool 0 (c 1).val = true :=
      (table_covBy_iff Fig3.equivFin Fig3.leBool Fig3.le_iff ⟨0⟩ (c 1)).mp
        (hc0' ▸ hcov 0 (by omega))
    have hlm1 : isLeftModB 9 Fig3.leBool 0 8 (c 1).val = true :=
      (isLeftModular_iff_isLeftModB Fig3.equivFin Fig3.leBool 0 8 Fig3.valid
        Fig3.le_iff (c 1)).mp (hlm 1 (by omega))
    have hc1_eq : c 1 = ⟨2⟩ := by
      have hchk1 : (finAll 9 fun xi =>
          !(isCovBy 9 Fig3.leBool 0 xi && isLeftModB 9 Fig3.leBool 0 8 xi) || (xi == 2)) = true :=
        rfl
      simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk1
      exact Fig3.ext ((hchk1 (c 1).val).resolve_left (by simp [hcov0, hlm1]))
    have hcov1 : isCovBy 9 Fig3.leBool 2 (c 2).val = true :=
      (table_covBy_iff Fig3.equivFin Fig3.leBool Fig3.le_iff ⟨2⟩ (c 2)).mp
        (hc1_eq ▸ hcov 1 hk1)
    have hlm2 : isLeftModB 9 Fig3.leBool 0 8 (c 2).val = true :=
      (isLeftModular_iff_isLeftModB Fig3.equivFin Fig3.leBool 0 8 Fig3.valid
        Fig3.le_iff (c 2)).mp (hlm 2 (by omega))
    have hchk2 : (finAll 9 fun yi =>
        !(isCovBy 9 Fig3.leBool 2 yi) || !(isLeftModB 9 Fig3.leBool 0 8 yi)) = true := rfl
    simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk2
    exact (hchk2 (c 2).val).resolve_left (not_not.mpr hcov1) hlm2
  · have hj3_ir : SupIrred (⟨3⟩ : Fig3) :=
      (supIrred_iff_isJoinIrredIcc_bot_top Fig3.equivFin Fig3.leBool 0 8 Fig3.valid
        Fig3.le_iff ⟨3⟩).mpr rfl
    let j₃ : JoinIrred Fig3 := ⟨⟨3⟩, hj3_ir⟩
    refine ⟨j₃, ?_⟩
    have hpred : Order.supIrredPred (⟨3⟩ : Fig3) = ⟨0⟩ :=
      (Order.eq_supIrredPred_of_covBy hj3_ir ((Fig3.covBy_iff ⟨0⟩ ⟨3⟩).mpr (by decide))).symm
    have hinf3 := table_e_inf Fig3.equivFin Fig3.leBool 0 8 Fig3.valid Fig3.le_iff
    have hm3 : (⟨4⟩ : Fig3) ∈ pairedMeetSet j₃ := by
      rw [mem_pairedMeetSet_iff]
      refine ⟨Fig3.equivFin.injective (by
          change Fig3.equivFin ((⟨3⟩ : Fig3) ⊓ ⟨4⟩) =
            Fig3.equivFin (Order.supIrredPred (⟨3⟩ : Fig3))
          rw [hpred, hinf3]
          exact ((isMeetBound_iff_tableInf Fig3.valid).mp rfl).symm), fun y hy hmy => ?_⟩
      have hyB : isMeetBound 9 Fig3.leBool 3 y.val 0 = true := by
        have h := congrArg Fig3.equivFin hy
        change Fig3.equivFin ((⟨3⟩ : Fig3) ⊓ y) =
          Fig3.equivFin (Order.supIrredPred (⟨3⟩ : Fig3)) at h
        rw [hpred, hinf3] at h
        exact (isMeetBound_iff_tableInf Fig3.valid).mpr h.symm
      have hchk3 : (finAll 9 fun yi =>
          !(isMeetBound 9 Fig3.leBool 3 yi 0 && Fig3.leBool 4 yi) || Fig3.leBool yi 4) = true :=
        rfl
      simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk3
      have hmyB : Fig3.leBool 4 y.val = true := (Fig3.le_iff ⟨4⟩ y).mp hmy
      exact (Fig3.le_iff y ⟨4⟩).mpr ((hchk3 y.val).resolve_left (by simp [hyB, hmyB]))
    have hm4 : (⟨5⟩ : Fig3) ∈ pairedMeetSet j₃ := by
      rw [mem_pairedMeetSet_iff]
      refine ⟨Fig3.equivFin.injective (by
          change Fig3.equivFin ((⟨3⟩ : Fig3) ⊓ ⟨5⟩) =
            Fig3.equivFin (Order.supIrredPred (⟨3⟩ : Fig3))
          rw [hpred, hinf3]
          exact ((isMeetBound_iff_tableInf Fig3.valid).mp rfl).symm), fun y hy hmy => ?_⟩
      have hyB : isMeetBound 9 Fig3.leBool 3 y.val 0 = true := by
        have h := congrArg Fig3.equivFin hy
        change Fig3.equivFin ((⟨3⟩ : Fig3) ⊓ y) =
          Fig3.equivFin (Order.supIrredPred (⟨3⟩ : Fig3)) at h
        rw [hpred, hinf3] at h
        exact (isMeetBound_iff_tableInf Fig3.valid).mpr h.symm
      have hchk4 : (finAll 9 fun yi =>
          !(isMeetBound 9 Fig3.leBool 3 yi 0 && Fig3.leBool 5 yi) || Fig3.leBool yi 5) = true :=
        rfl
      simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk4
      have hmyB : Fig3.leBool 5 y.val = true := (Fig3.le_iff ⟨5⟩ y).mp hmy
      exact (Fig3.le_iff y ⟨5⟩).mpr ((hchk4 y.val).resolve_left (by simp [hyB, hmyB]))
    let _ : Fintype ↥(pairedMeetSet j₃) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    refine Fintype.one_lt_card_iff.mpr ⟨⟨⟨4⟩, hm3⟩, ⟨⟨5⟩, hm4⟩, fun h => ?_⟩
    injection h with h1
    injection h1 with h2
    exact absurd h2 (by decide)

private def fig4Cert : DismantleCert 9 :=
  .step 0 8 1 6 #[0, 6, 3, 7, 5, 4, 0, 0, 0] #[0, 0, 0, 2, 5, 4, 1, 3, 0]
    (.step 1 8 4 5 #[0, 0, 0, 0, 5, 4, 0, 0, 7] #[0, 0, 0, 0, 5, 4, 0, 8, 0]
      (.step 4 8 7 4 #[0, 0, 0, 0, 0, 0, 0, 4, 7] #[0, 0, 0, 0, 7, 0, 0, 8, 0]
        (.step 7 8 8 7 #[0, 0, 0, 0, 0, 0, 0, 0, 7] #[0, 0, 0, 0, 0, 0, 0, 8, 0]
          (.leaf 8) (.leaf 7))
        (.leaf 4))
      (.step 1 5 5 1 #[0, 0, 0, 0, 0, 1, 0, 0, 0] #[0, 5, 0, 0, 0, 0, 0, 0, 0]
        (.leaf 5) (.leaf 1)))
    (.step 0 6 2 3 #[0, 0, 3, 2, 0, 0, 0, 0, 0] #[0, 0, 3, 2, 0, 0, 0, 0, 0]
      (.step 2 6 6 2 #[0, 0, 0, 0, 0, 0, 2, 0, 0] #[0, 0, 6, 0, 0, 0, 0, 0, 0]
        (.leaf 6) (.leaf 2))
      (.step 0 3 3 0 #[0, 0, 0, 0, 0, 0, 0, 0, 0] #[3, 0, 0, 0, 0, 0, 0, 0, 0]
        (.leaf 3) (.leaf 0)))

private theorem fig4_supIrred (x : Fig4)
    (h : isJoinIrredIcc 9 Fig4.leBool 0 8 x.val = true) : SupIrred x :=
  (supIrred_iff_isJoinIrredIcc_bot_top Fig4.equivFin Fig4.leBool 0 8 Fig4.valid Fig4.le_iff x).mpr h

/-- **Figure 4 / Example 4.2**: `Fig4` is uniquely paired and compatibly
dismantlable with dismantling pair $(j_0, m_0)$, yet is neither semidistrim nor
semidistributive. -/
theorem fig4_compatiblyDismantlable_not_semidistrim :
    ∃ hUP : IsUniquelyPairedLattice Fig4,
      IsDismantlingPair hUP Fig4.j₀ Fig4.m₀ ∧
      IsCompatiblyDismantlable Fig4 ∧
      ¬ IsSemidistrimLattice Fig4 ∧
      ¬ Order.IsSemidistributive Fig4 := by
  have hc : checkDismantleCert 9 Fig4.leBool 0 8 2 fig4Cert = true := rfl
  have hCD : IsCompatiblyDismantlable Fig4 :=
    isCompatiblyDismantlable_of_cert Fig4.equivFin Fig4.leBool 0 8 Fig4.valid Fig4.le_iff rfl hc
  obtain ⟨hUP, hFwd, _⟩ := isUniquelyPaired_of_check Fig4.equivFin Fig4.leBool 0 8 Fig4.valid
    Fig4.le_iff (fwd := #[0, 6, 3, 7, 5, 4, 0, 0, 0]) (rev := #[0, 0, 0, 2, 5, 4, 1, 3, 0])
    (steps := 2) rfl
  refine ⟨hUP,
    isDismantlingPair_of_cert Fig4.equivFin Fig4.leBool 0 8 1 6 Fig4.valid Fig4.le_iff hc hUP,
    hCD, ?_, ?_⟩
  · intro hSD
    have hUP_eq : hSD.isUniquelyPairedLattice = hUP := Subsingleton.elim _ _
    have hbot4 : (⊥ : Fig4) = ⟨0⟩ :=
      (table_symm_bot Fig4.equivFin Fig4.leBool 0 8 Fig4.valid Fig4.le_iff).symm
    let u₀ : JoinIrred Fig4 := ⟨Fig4.j₀, fig4_supIrred Fig4.j₀ rfl⟩
    let u₁ : JoinIrred Fig4 := ⟨Fig4.j₁, fig4_supIrred Fig4.j₁ rfl⟩
    have hu₀_U : u₀ ∈ upLabels hSD.isOverlappingLattice (⟨0⟩ : Fig4) :=
      mem_upLabels_iff.mpr ⟨Fig4.j₀, (Fig4.covBy_iff ⟨0⟩ Fig4.j₀).mpr (by decide),
        hbot4 ▸ bot_le, le_rfl⟩
    have hu₁_U : u₁ ∈ upLabels hSD.isOverlappingLattice (⟨0⟩ : Fig4) :=
      mem_upLabels_iff.mpr ⟨Fig4.j₁, (Fig4.covBy_iff ⟨0⟩ Fig4.j₁).mpr (by decide),
        hbot4 ▸ bot_le, le_rfl⟩
    have hpair1 : (uniquePairing hSD.isUniquelyPairedLattice u₁ : Fig4) = ⟨3⟩ := by
      rw [hUP_eq]; exact Fig4.equivFin.injective (hFwd u₁)
    have hadj : (galoisSimpleGraph hSD.isUniquelyPairedLattice).Adj u₀ u₁ :=
      (galoisSimpleGraph_adj hSD.isUniquelyPairedLattice u₀ u₁).mpr
        (Or.inl ((galoisGraph_adj hSD.isUniquelyPairedLattice u₀ u₁).mpr
          ⟨fun h => absurd ((Fig4.le_iff _ _).mp (hpair1 ▸ h)) (by decide),
           fun h => absurd (congrArg (fun z => z.1.val) h) (by decide)⟩))
    exact hSD.upLabels_isIndepSet (⟨0⟩ : Fig4) hu₀_U hu₁_U
      (fun h => absurd (congrArg (fun z => z.1.val) h) (by decide)) hadj
  · intro hSDist
    exact not_isJoinSemidistributive_of_witness Fig4.equivFin Fig4.leBool 0 8 4 2 5 7 0
      Fig4.valid Fig4.le_iff rfl rfl rfl rfl hSDist.toIsJoinSemidistributive

private def fig5Cert : DismantleCert 12 :=
  .step 0 11 3 8 #[0, 10, 9, 8, 0, 4, 0, 6, 0, 0, 0, 0] #[0, 0, 0, 0, 5, 0, 7, 0, 3, 2, 1, 0]
    (.step 3 11 6 10 #[0, 0, 0, 0, 0, 0, 10, 6, 0, 0, 9, 0] #[0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 6, 0]
      (.step 6 11 9 6 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 9] #[0, 0, 0, 0, 0, 0, 9, 0, 0, 11, 0, 0]
        (.step 9 11 11 9 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]
          #[0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0] (.leaf 11) (.leaf 9))
        (.leaf 6))
      (.step 3 10 7 3 #[0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 0] #[0, 0, 0, 7, 0, 0, 0, 10, 0, 0, 0, 0]
        (.step 7 10 10 7 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0]
          #[0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0] (.leaf 10) (.leaf 7))
        (.leaf 3)))
    (.step 0 8 1 2 #[0, 2, 5, 0, 0, 4, 0, 0, 0, 0, 0, 0] #[0, 0, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0]
      (.step 1 8 4 5 #[0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0, 0] #[0, 0, 0, 0, 5, 4, 0, 0, 0, 0, 0, 0]
        (.step 4 8 8 4 #[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0] #[0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]
          (.leaf 8) (.leaf 4))
        (.step 1 5 5 1 #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] #[0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
          (.leaf 5) (.leaf 1)))
      (.step 0 2 2 0 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        (.leaf 2) (.leaf 0)))

private lemma natCard_joinIrred_icc_eq_finCount {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n) [Fact (e.symm a ≤ e.symm b)] :
    Nat.card (JoinIrred (Set.Icc (e.symm a) (e.symm b))) =
      finCount n (isJoinIrredIcc n le a b) := by
  let eqv : JoinIrred (Set.Icc (e.symm a) (e.symm b)) ≃
      {x : α // isJoinIrredIcc n le a b (e x) = true} :=
    { toFun := fun j => ⟨j.1.1, (supIrred_icc_iff_isJoinIrredIcc e le hLE a b j.1).mp j.2⟩
      invFun := fun x =>
        let hx := (mem_icc_iff_inIccB e le hLE a b x.1).mpr (inIccB_of_isJoinIrredIcc x.2)
        ⟨⟨x.1, hx⟩, (supIrred_icc_iff_isJoinIrredIcc e le hLE a b ⟨x.1, hx⟩).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv]
  exact natCard_subtype_eq_finCount e fun _ => Iff.rfl

private lemma natCard_meetIrred_icc_eq_finCount {α : Type*} [Lattice α] [Finite α]
    {n : ℕ} (e : α ≃ Fin n) (le : Fin n → Fin n → Bool)
    (hLE : ∀ x y : α, x ≤ y ↔ le (e x) (e y) = true) (a b : Fin n) [Fact (e.symm a ≤ e.symm b)] :
    Nat.card (MeetIrred (Set.Icc (e.symm a) (e.symm b))) =
      finCount n (isMeetIrredIcc n le a b) := by
  let eqv : MeetIrred (Set.Icc (e.symm a) (e.symm b)) ≃
      {x : α // isMeetIrredIcc n le a b (e x) = true} :=
    { toFun := fun m => ⟨m.1.1, (infIrred_icc_iff_isMeetIrredIcc e le hLE a b m.1).mp m.2⟩
      invFun := fun x =>
        let hx := (mem_icc_iff_inIccB e le hLE a b x.1).mpr (inIccB_of_isMeetIrredIcc x.2)
        ⟨⟨x.1, hx⟩, (infIrred_icc_iff_isMeetIrredIcc e le hLE a b ⟨x.1, hx⟩).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eqv]
  exact natCard_subtype_eq_finCount e fun _ => Iff.rfl

/-- **Figure 5**: `Fig5` is compatibly dismantlable, whereas its
lower interval $[\hat{0}, m_1]$ is not compatibly dismantlable. -/
theorem fig5_compatiblyDismantlable_iic_not_compatiblyDismantlable :
    IsCompatiblyDismantlable Fig5 ∧ ¬ IsCompatiblyDismantlable (Set.Iic Fig5.m₁) := by
  refine ⟨isCompatiblyDismantlable_of_cert Fig5.equivFin Fig5.leBool 0 11 Fig5.valid Fig5.le_iff
    rfl (steps := 2) (hc := (rfl : checkDismantleCert 12 Fig5.leBool 0 11 2 fig5Cert = true)),
    fun hCD_low => ?_⟩
  let _ : Fact ((Fig5.equivFin.symm 0 : Fig5) ≤ Fig5.equivFin.symm 9) :=
    ⟨(Fig5.le_iff ⟨0⟩ ⟨9⟩).mpr rfl⟩
  let I5 := Set.Icc (Fig5.equivFin.symm 0) (Fig5.equivFin.symm 9)
  let iso : Set.Iic Fig5.m₁ ≃o I5 :=
    { toFun := fun x => ⟨x.1, bot_le, x.2⟩
      invFun := fun x => ⟨x.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hUP_I : IsUniquelyPairedLattice I5 :=
    isUniquelyPairedLattice_of_orderIso iso hCD_low.isUniquelyPairedLattice
  have hcard_eq : Nat.card (JoinIrred I5) = Nat.card (MeetIrred I5) :=
    Nat.card_congr (uniquePairing hUP_I)
  rw [natCard_joinIrred_icc_eq_finCount Fig5.equivFin Fig5.leBool Fig5.le_iff 0 9,
    natCard_meetIrred_icc_eq_finCount Fig5.equivFin Fig5.leBool Fig5.le_iff 0 9] at hcard_eq
  exact absurd hcard_eq (by decide)

private theorem fig6_supIrred (x : Fig6)
    (h : isJoinIrredIcc 8 Fig6.leBool 0 7 x.val = true) : SupIrred x :=
  (supIrred_iff_isJoinIrredIcc_bot_top Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff x).mpr h

/-- **Figure 6**: `Fig6` is uniquely paired and overlapping, and the
join map on independent sets of its Galois graph is a bijection, yet `Fig6` is not compatibly
dismantlable. -/
theorem fig6_overlapping_bijective_not_compatiblyDismantlable :
    ∃ hUP : IsUniquelyPairedLattice Fig6,
      IsOverlappingLattice hUP ∧
      ¬ IsCompatiblyDismantlable Fig6 ∧
      Function.Bijective
        (fun I : {I : Set (JoinIrred Fig6) // (galoisSimpleGraph hUP).IsIndepSet I} =>
          joinOfIrredSet I.1) := by
  obtain ⟨hUP, hFwd, _⟩ := isUniquelyPaired_of_check Fig6.equivFin Fig6.leBool 0 7 Fig6.valid
    Fig6.le_iff (fwd := #[0, 5, 6, 4, 3, 2, 0, 0]) (rev := #[0, 0, 5, 4, 3, 1, 2, 0])
    (steps := 3) rfl
  have hOv : IsOverlappingLattice hUP :=
    isOverlappingLattice_of_check Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff hFwd rfl
  have hJI := supIrred_iff_isJoinIrredIcc_bot_top Fig6.equivFin Fig6.leBool 0 7 Fig6.valid
    Fig6.le_iff
  have hbot6 : (⊥ : Fig6) = ⟨0⟩ :=
    (table_symm_bot Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff).symm
  have htop6 : (⊤ : Fig6) = ⟨7⟩ :=
    (table_symm_top Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff).symm
  refine ⟨hUP, hOv, fun hCD => ?_, ?_⟩
  · have : Nontrivial Fig6 := ⟨⟨0⟩, ⟨7⟩, fun h => absurd (congrArg Fig6.val h) (by decide)⟩
    obtain ⟨j₀, m₀, hd⟩ := hCD.exists_isDismantlingPair
    have hj0_ne : j₀ ≠ ⟨0⟩ := hbot6 ▸ hd.primePair.supPrime.ne_bot
    have hm0_ne : m₀ ≠ ⟨7⟩ := htop6 ▸ hd.primePair.infPrime.ne_top
    have hj0_eq : j₀ = ⟨1⟩ := by
      have hchk : (finAll 8 fun ji => finAll 8 fun mi =>
          (ji == 0) || (mi == 7) ||
          !(finAll 8 fun xi => (Fig6.leBool xi mi && !(Fig6.leBool ji xi)) ||
            (!(Fig6.leBool xi mi) && Fig6.leBool ji xi)) ||
          (ji == 1)) = true := rfl
      simp only [finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        beq_iff_eq] at hchk
      have hjB : j₀.val ≠ 0 := fun h => hj0_ne (Fig6.ext h)
      have hmB : m₀.val ≠ 7 := fun h => hm0_ne (Fig6.ext h)
      have hpB : ∀ xi : Fin 8,
          (Fig6.leBool xi m₀.val && !Fig6.leBool j₀.val xi ||
            !Fig6.leBool xi m₀.val && Fig6.leBool j₀.val xi) = true := fun xi => by
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          Bool.not_eq_true', Bool.eq_false_iff, Bool.eq_false_iff]
        rcases hd.primePair ⟨xi⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Fig6.le_iff ⟨xi⟩ m₀).mp h1, (Fig6.le_iff j₀ ⟨xi⟩).not.mp h2⟩
        · exact Or.inr ⟨(Fig6.le_iff ⟨xi⟩ m₀).not.mp h1, (Fig6.le_iff j₀ ⟨xi⟩).mp h2⟩
      rcases hchk j₀.val m₀.val with ((h | h) | h) | h
      exacts [absurd h hjB, absurd h hmB, absurd (finAll_eq_true.mpr hpB) h, Fig6.ext h]
    subst hj0_eq
    let _ : Fact ((Fig6.equivFin.symm 1 : Fig6) ≤ Fig6.equivFin.symm 7) :=
      ⟨(Fig6.le_iff ⟨1⟩ ⟨7⟩).mpr rfl⟩
    let I6 := Set.Icc (Fig6.equivFin.symm 1) (Fig6.equivFin.symm 7)
    let isoU : Set.Ici (⟨1⟩ : Fig6) ≃o I6 :=
      { toFun := fun x => ⟨x.1, x.2, (le_top : x.1 ≤ ⊤).trans_eq htop6⟩
        invFun := fun x => ⟨x.1, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hUP_U : IsUniquelyPairedLattice I6 :=
      isUniquelyPairedLattice_of_orderIso isoU hd.upperDismantlable.isUniquelyPairedLattice
    have hcard_eq : Nat.card (JoinIrred I6) = Nat.card (MeetIrred I6) :=
      Nat.card_congr (uniquePairing hUP_U)
    rw [natCard_joinIrred_icc_eq_finCount Fig6.equivFin Fig6.leBool Fig6.le_iff 1 7,
      natCard_meetIrred_icc_eq_finCount Fig6.equivFin Fig6.leBool Fig6.le_iff 1 7] at hcard_eq
    exact absurd hcard_eq (by decide)
  · let j₀ : JoinIrred Fig6 := ⟨⟨1⟩, fig6_supIrred ⟨1⟩ rfl⟩
    let j₁ : JoinIrred Fig6 := ⟨⟨2⟩, fig6_supIrred ⟨2⟩ rfl⟩
    let j₂ : JoinIrred Fig6 := ⟨⟨3⟩, fig6_supIrred ⟨3⟩ rfl⟩
    let j₃ : JoinIrred Fig6 := ⟨⟨4⟩, fig6_supIrred ⟨4⟩ rfl⟩
    let j₄ : JoinIrred Fig6 := ⟨⟨5⟩, fig6_supIrred ⟨5⟩ rfl⟩
    have hExhaust : ∀ j : JoinIrred Fig6,
        j = j₀ ∨ j = j₁ ∨ j = j₂ ∨ j = j₃ ∨ j = j₄ := fun ⟨⟨val⟩, hj⟩ => by
      have hjB : isJoinIrredIcc 8 Fig6.leBool 0 7 val = true := (hJI ⟨val⟩).mp hj
      fin_cases val
      exacts [absurd hjB (by decide), Or.inl rfl, Or.inr (Or.inl rfl),
        Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        Or.inr (Or.inr (Or.inr (Or.inr rfl))), absurd hjB (by decide), absurd hjB (by decide)]
    have hDir : ∀ u v : JoinIrred Fig6,
        Fig6.leBool u.1.val (mapIdx #[0, 5, 6, 4, 3, 2, 0, 0] v.1.val) = false →
        u.1.val ≠ v.1.val → (galoisSimpleGraph hUP).Adj u v := fun u v hleF hne => by
      rw [galoisSimpleGraph_adj]
      refine Or.inl ((galoisGraph_adj hUP u v).mpr ⟨fun hle => ?_,
        fun heq => hne (congrArg (fun z => z.1.val) heq)⟩)
      have hB : Fig6.leBool u.1.val (Fig6.equivFin (uniquePairing hUP v : Fig6)) = true :=
        (Fig6.le_iff u.1 (uniquePairing hUP v).1).mp hle
      rw [hFwd v] at hB
      change Fig6.leBool u.1.val (mapIdx #[0, 5, 6, 4, 3, 2, 0, 0] v.1.val) = true at hB
      exact Bool.eq_false_iff.mp hleF hB
    have hNotAdj : ∀ u v : JoinIrred Fig6,
        Fig6.leBool u.1.val (mapIdx #[0, 5, 6, 4, 3, 2, 0, 0] v.1.val) = true →
        Fig6.leBool v.1.val (mapIdx #[0, 5, 6, 4, 3, 2, 0, 0] u.1.val) = true →
        ¬ (galoisSimpleGraph hUP).Adj u v := fun u v h1 h2 hadj => by
      rw [galoisSimpleGraph_adj, galoisGraph_adj, galoisGraph_adj] at hadj
      rcases hadj with ⟨hn, _⟩ | ⟨hn, _⟩
      · exact hn ((Fig6.le_iff u.1 _).mpr
          (by change Fig6.leBool _ (Fig6.equivFin _) = _; rwa [hFwd v]))
      · exact hn ((Fig6.le_iff v.1 _).mpr
          (by change Fig6.leBool _ (Fig6.equivFin _) = _; rwa [hFwd u]))
    have hIndSing : ∀ u : JoinIrred Fig6, (galoisSimpleGraph hUP).IsIndepSet {u} :=
      fun _ _ ha _ hb hne => absurd (ha.trans hb.symm) hne
    have hInd23 : (galoisSimpleGraph hUP).IsIndepSet ({j₂, j₃} : Set (JoinIrred Fig6)) := by
      rintro u (rfl | rfl) v (rfl | rfl) hne hadj
      exacts [hne rfl, hNotAdj j₂ j₃ (by decide) (by decide) hadj,
        hNotAdj j₃ j₂ (by decide) (by decide) hadj, hne rfl]
    have hInd04 : (galoisSimpleGraph hUP).IsIndepSet ({j₀, j₄} : Set (JoinIrred Fig6)) := by
      rintro u (rfl | rfl) v (rfl | rfl) hne hadj
      exacts [hne rfl, hNotAdj j₀ j₄ (by decide) (by decide) hadj,
        hNotAdj j₄ j₀ (by decide) (by decide) hadj, hne rfl]
    let invVec : Fin 8 → {I : Set (JoinIrred Fig6) // (galoisSimpleGraph hUP).IsIndepSet I} :=
      ![⟨∅, fun _ h => False.elim h⟩, ⟨{j₀}, hIndSing j₀⟩, ⟨{j₁}, hIndSing j₁⟩,
        ⟨{j₂}, hIndSing j₂⟩, ⟨{j₃}, hIndSing j₃⟩, ⟨{j₄}, hIndSing j₄⟩,
        ⟨{j₂, j₃}, hInd23⟩, ⟨{j₀, j₄}, hInd04⟩]
    have hJoinInv : ∀ k : Fin 8, joinOfIrredSet (invVec k).1 = ⟨k⟩ := fun k => by
      fin_cases k
      · exact (le_antisymm (joinOfIrredSet_le_iff.mpr fun _ h => False.elim h) bot_le).trans hbot6
      · exact le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj => hj ▸ le_rfl)
          (le_joinOfIrredSet (j := j₀) rfl)
      · exact le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj => hj ▸ le_rfl)
          (le_joinOfIrredSet (j := j₁) rfl)
      · exact le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj => hj ▸ le_rfl)
          (le_joinOfIrredSet (j := j₂) rfl)
      · exact le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj => hj ▸ le_rfl)
          (le_joinOfIrredSet (j := j₃) rfl)
      · exact le_antisymm (joinOfIrredSet_le_iff.mpr fun j hj => hj ▸ le_rfl)
          (le_joinOfIrredSet (j := j₄) rfl)
      · refine le_antisymm (joinOfIrredSet_le_iff.mpr ?_) ?_
        · rintro j (rfl | rfl) <;> exact (Fig6.le_iff _ _).mpr (by decide)
        · have h34 : (⟨6⟩ : Fig6) = (j₂ : Fig6) ⊔ (j₃ : Fig6) :=
            Fig6.equivFin.injective (by
              rw [table_e_sup Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff]
              exact (isJoinBound_iff_tableSup Fig6.valid).mp (by decide))
          change (⟨6⟩ : Fig6) ≤ _
          rw [h34]
          exact sup_le (le_joinOfIrredSet (Or.inl rfl)) (le_joinOfIrredSet (Or.inr rfl))
      · refine le_antisymm (joinOfIrredSet_le_iff.mpr ?_) ?_
        · rintro j (rfl | rfl) <;> exact (Fig6.le_iff _ _).mpr (by decide)
        · have h15 : (⟨7⟩ : Fig6) = (j₀ : Fig6) ⊔ (j₄ : Fig6) :=
            Fig6.equivFin.injective (by
              rw [table_e_sup Fig6.equivFin Fig6.leBool 0 7 Fig6.valid Fig6.le_iff]
              exact (isJoinBound_iff_tableSup Fig6.valid).mp (by decide))
          change (⟨7⟩ : Fig6) ≤ _
          rw [h15]
          exact sup_le (le_joinOfIrredSet (Or.inl rfl)) (le_joinOfIrredSet (Or.inr rfl))
    have hneJ : ∀ u v : JoinIrred Fig6, u.1.val ≠ v.1.val → u ≠ v :=
      fun _ _ h heq => h (congrArg (fun z => z.1.val) heq)
    have hCover : ∀ I : {I : Set (JoinIrred Fig6) // (galoisSimpleGraph hUP).IsIndepSet I},
        ∃ k : Fin 8, I = invVec k := fun I => by
      classical
      have hn : ∀ u v : JoinIrred Fig6, u ∈ I.1 → v ∈ I.1 → u ≠ v →
          ¬ (galoisSimpleGraph hUP).Adj u v := fun u v hu hv hne => I.2 hu hv hne
      by_cases h1 : j₁ ∈ I.1
      · refine ⟨2, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, fun hj => hj.symm ▸ h1⟩)⟩
        rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hn j₁ j₀ h1 hj (hneJ _ _ (by decide))
            (hDir j₁ j₀ (by decide) (by decide)))
        · rfl
        · exact False.elim (hn j₁ j₂ h1 hj (hneJ _ _ (by decide))
            (hDir j₁ j₂ (by decide) (by decide)))
        · exact False.elim (hn j₁ j₃ h1 hj (hneJ _ _ (by decide))
            (hDir j₁ j₃ (by decide) (by decide)))
        · exact False.elim (hn j₄ j₁ hj h1 (hneJ _ _ (by decide))
            (hDir j₄ j₁ (by decide) (by decide)))
      · by_cases h0 : j₀ ∈ I.1
        · have hnot2 : j₂ ∉ I.1 :=
            fun h2 => hn j₂ j₀ h2 h0 (hneJ _ _ (by decide)) (hDir j₂ j₀ (by decide) (by decide))
          have hnot3 : j₃ ∉ I.1 :=
            fun h3 => hn j₃ j₀ h3 h0 (hneJ _ _ (by decide)) (hDir j₃ j₀ (by decide) (by decide))
          by_cases h4 : j₄ ∈ I.1
          · refine ⟨7, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, ?_⟩)⟩
            · rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
              exacts [Or.inl rfl, absurd hj h1, absurd hj hnot2, absurd hj hnot3, Or.inr rfl]
            · rintro (rfl | rfl); exacts [h0, h4]
          · refine ⟨1, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, fun hj => hj.symm ▸ h0⟩)⟩
            rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
            exacts [rfl, absurd hj h1, absurd hj hnot2, absurd hj hnot3, absurd hj h4]
        · by_cases h4 : j₄ ∈ I.1
          · have hnot2 : j₂ ∉ I.1 :=
              fun h2 => hn j₂ j₄ h2 h4 (hneJ _ _ (by decide)) (hDir j₂ j₄ (by decide) (by decide))
            have hnot3 : j₃ ∉ I.1 :=
              fun h3 => hn j₃ j₄ h3 h4 (hneJ _ _ (by decide)) (hDir j₃ j₄ (by decide) (by decide))
            refine ⟨5, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, fun hj => hj.symm ▸ h4⟩)⟩
            rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
            exacts [absurd hj h0, absurd hj h1, absurd hj hnot2, absurd hj hnot3, rfl]
          · by_cases h2 : j₂ ∈ I.1
            · by_cases h3 : j₃ ∈ I.1
              · refine ⟨6, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, ?_⟩)⟩
                · rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
                  exacts [absurd hj h0, absurd hj h1, Or.inl rfl, Or.inr rfl, absurd hj h4]
                · rintro (rfl | rfl); exacts [h2, h3]
              · refine ⟨3, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, fun hj => hj.symm ▸ h2⟩)⟩
                rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
                exacts [absurd hj h0, absurd hj h1, rfl, absurd hj h3, absurd hj h4]
            · by_cases h3 : j₃ ∈ I.1
              · refine ⟨4, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, fun hj => hj.symm ▸ h3⟩)⟩
                rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
                exacts [absurd hj h0, absurd hj h1, absurd hj h2, rfl, absurd hj h4]
              · refine ⟨0, Subtype.ext (Set.ext fun j => ⟨fun hj => ?_, False.elim⟩)⟩
                rcases hExhaust j with rfl | rfl | rfl | rfl | rfl
                exacts [absurd hj h0, absurd hj h1, absurd hj h2, absurd hj h3, absurd hj h4]
    refine ⟨fun I₁ I₂ heq => ?_, fun x => ⟨invVec x.val, hJoinInv x.val⟩⟩
    obtain ⟨k₁, rfl⟩ := hCover I₁
    obtain ⟨k₂, rfl⟩ := hCover I₂
    have hk : (⟨k₁⟩ : Fig6) = ⟨k₂⟩ := (hJoinInv k₁).symm.trans (heq.trans (hJoinInv k₂))
    injection hk with hk'
    rw [hk']

end Separations1To6

end Papers.arxiv_2111_08122
