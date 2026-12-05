module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_12901.TailSets

/-!
# Order-Theoretic Hurewicz Theorem for Menger Games (`arXiv:2102.12901`)

Formalizes the Section 1 order-theoretic Hurewicz characterization from Renan Maneli
Mezabarba, *Pointless proofs of the Menger and Rothberger games*
(`lattices.tex`), showing that in any lattice `P` with
`Order.HasEnoughInfPrimes` and any `p : P`, the Menger finite-selection principle
$S_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$ holds for `Order.supCovers p` if and only if
Player I has no winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$.

## Main declarations

- `Papers.arxiv_2102_12901.hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne`:
  order-theoretic Hurewicz equivalence $S_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p) \iff
  \mathsf{I}\not\uparrow\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$.

## Source correspondence

- `lattices.tex` (Section 1):
  - Theorem 1.1 (``):
    `Papers.arxiv_2102_12901.hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne` (proved
    using `Papers.arxiv_2102_12901.IsStrictNiceLatticeTree` and
    `Papers.arxiv_2102_12901.isTailSet_niceTreeLevel` after separating the `IsBot p` and
    finite-stage-win cases).
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

/-! ### Order-theoretic Hurewicz theorem for `supCovers` -/

section PointlessHurewicz

private structure NiceBranchNode {P : Type*} [Lattice P] (τ : List (Finset P) → Set P) (p : P)
    where
  seq : ℕ → P
  hist : List (Finset P)
  stepMove : ℕ → Finset P
  strictMono : StrictMono seq
  sup_mem : Set.range seq ∈ supCovers p
  hist_legal : ∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)
  stepMove_sub : ∀ m, (stepMove m : Set P) ⊆ τ hist
  lub_step : ∀ m, IsLUB (⋃ G ∈ (hist ++ [stepMove m]), (G : Set P)) (seq m)

private lemma lt_of_strictMono_mem_supCovers {P : Type*} [PartialOrder P] {p : P} {f : ℕ → P}
    (hmono : StrictMono f) (hlub : Set.range f ∈ supCovers p) (m : ℕ) : f m < p :=
  (hmono (Nat.lt_succ_self m)).trans_le (le_of_mem_supCovers hlub ⟨m + 1, rfl⟩)

private lemma strictMono_subseq_of_monotone_lt {P : Type*} [PartialOrder P] {p : P}
    {raw : ℕ → P} (hmono : Monotone raw) (hlt : ∀ k, raw k < p)
    (hlub : Set.range raw ∈ supCovers p) :
    ∃ idx : ℕ → ℕ, idx 0 = 0 ∧ StrictMono idx ∧ StrictMono (fun j ↦ raw (idx j)) ∧
      Set.range (fun j ↦ raw (idx j)) ∈ supCovers p := by
  classical
  have hex : ∀ k, ∃ k' > k, raw k < raw k' := by
    intro k
    by_contra hall
    push Not at hall
    apply (hlt k).not_ge
    refine (mem_supCovers_iff.mp hlub).2 ?_
    rintro _ ⟨k', rfl⟩
    by_cases hk : k < k'
    · exact by_contra fun hnot ↦ hall k' hk (lt_of_le_not_ge (hmono hk.le) hnot)
    · exact hmono (Nat.le_of_not_lt hk)
  choose next hnext_gt hnext_lt using hex
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ next prev
  have hidx_succ : ∀ j, idx j < idx (j + 1) := fun j ↦ hnext_gt (idx j)
  have hraw_succ : ∀ j, raw (idx j) < raw (idx (j + 1)) := fun j ↦ hnext_lt (idx j)
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_succ
  have hraw_mono : StrictMono (fun j ↦ raw (idx j)) := strictMono_nat_of_lt_succ hraw_succ
  refine ⟨idx, rfl, hidx_mono, hraw_mono, mem_supCovers_iff.mpr ⟨?_, fun u hu ↦ ?_⟩⟩
  · rintro _ ⟨j, rfl⟩
    exact (hlt (idx j)).le
  · refine (mem_supCovers_iff.mp hlub).2 ?_
    rintro _ ⟨k, rfl⟩
    exact (hmono (hidx_mono.id_le k)).trans (hu ⟨k, rfl⟩)

private lemma exists_nat_surj_of_countable_nonempty {P : Type*} {S : Set P} (hcnt : S.Countable)
    (hne : S.Nonempty) : ∃ e : ℕ → P, Set.range e = S := by
  classical
  have : Countable S := hcnt.to_subtype
  have : Nonempty S := hne.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  refine ⟨fun n ↦ (f n : P), Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro ⟨n, rfl⟩
    exact (f n).2
  · obtain ⟨n, hn⟩ := hf ⟨x, hx⟩
    exact ⟨n, congrArg Subtype.val hn⟩

private lemma nonempty_of_mem_supCovers_not_isBot {P : Type*} [PartialOrder P] {p : P}
    (hnot_bot : ¬ IsBot p) {S : Set P} (hS : S ∈ supCovers p) : S.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  rw [hemp] at hS
  exact hnot_bot fun x ↦ (mem_supCovers_iff.mp hS).2 fun _ h ↦ h.elim

private lemma buildRootNiceNode {P : Type*} [Lattice P] {p : P}
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hnot_bot : ¬ IsBot p)
    (hno_fin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p) :
    ∃ node : NiceBranchNode τ p, node.hist = [] := by
  classical
  have hS_sup : τ [] ∈ supCovers p := hτ.mem []
  have hS_ne : (τ []).Nonempty := nonempty_of_mem_supCovers_not_isBot hnot_bot hS_sup
  obtain ⟨e, he⟩ := exists_nat_surj_of_countable_nonempty (hτ_cnt []) hS_ne
  let T : ℕ → Finset P := fun k ↦ (Finset.range (k + 1)).image e
  have hT_ne : ∀ k, (T k).Nonempty :=
    fun k ↦ Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let raw : ℕ → P := fun k ↦ (T k).sup' (hT_ne k) id
  have hT_sub : ∀ k, (T k : Set P) ⊆ τ [] := by
    intro k x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [← he]
    exact ⟨m, rfl⟩
  have hraw_lub : ∀ k, IsLUB (T k : Set P) (raw k) := fun k ↦
    ⟨fun x hx ↦ Finset.le_sup' id (Finset.mem_coe.mp hx),
      fun u hu ↦ Finset.sup'_le _ _ fun x hx ↦ hu (Finset.mem_coe.mpr hx)⟩
  have hraw_mono : Monotone raw := fun k₁ k₂ hk ↦
    Finset.sup'_le _ _ fun x hx ↦
      Finset.le_sup' id
        (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hk 1)) hx)
  have hraw_lt : ∀ k, raw k < p := by
    intro k
    have hle : raw k ≤ p := (hraw_lub k).2 fun x hx ↦ le_of_mem_supCovers hS_sup (hT_sub k hx)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcov : (⋃ G ∈ ([T k] : List (Finset P)), (G : Set P)) ∈ supCovers p := by
      have hun : (⋃ G ∈ ([T k] : List (Finset P)), (G : Set P)) = (T k : Set P) := by
        ext x; simp
      rw [hun, mem_supCovers_iff, ← heq]
      exact hraw_lub k
    exact hno_fin [T k] (fun i ↦ by fin_cases i; exact hT_sub k) hcov
  have hraw_sup : Set.range raw ∈ supCovers p := by
    refine mem_supCovers_iff.mpr ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (hraw_lt k).le
    · refine (mem_supCovers_iff.mp hS_sup).2 fun x hx ↦ ?_
      rw [← he] at hx
      obtain ⟨k, rfl⟩ := hx
      have hmem : e k ∈ (T k : Set P) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
      exact ((hraw_lub k).1 hmem).trans (hu ⟨k, rfl⟩)
  obtain ⟨idx, _, _, hseq_mono, hseq_sup⟩ :=
    strictMono_subseq_of_monotone_lt hraw_mono hraw_lt hraw_sup
  refine ⟨{
    seq := fun j ↦ raw (idx j)
    hist := []
    stepMove := fun j ↦ T (idx j)
    strictMono := hseq_mono
    sup_mem := hseq_sup
    hist_legal := fun i ↦ Fin.elim0 i
    stepMove_sub := fun j ↦ hT_sub (idx j)
    lub_step := fun j ↦ by
      have hun : (⋃ G ∈ (([] : List (Finset P)) ++ [T (idx j)]), (G : Set P)) =
          (T (idx j) : Set P) := by
        ext x; simp
      rw [hun]
      exact hraw_lub (idx j)
  }, rfl⟩

private lemma legalPrefix_append {P : Type*} (τ : List (Finset P) → Set P)
    (hist : List (Finset P)) (M : Finset P)
    (hhist : ∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1))
    (hM : (M : Set P) ⊆ τ hist) :
    ∀ i : Fin (hist ++ [M]).length, ((hist ++ [M])[i] : Set P) ⊆ τ ((hist ++ [M]).take i.1) := by
  intro i
  by_cases hi : i.1 < hist.length
  · have hi' : (hist ++ [M])[i] = hist[i.1] := List.getElem_append_left hi
    have htake : (hist ++ [M]).take i.1 = hist.take i.1 := List.take_append_of_le_length hi.le
    rw [hi', htake]
    exact hhist ⟨i.1, hi⟩
  · have hil : (hist ++ [M]).length = hist.length + 1 := by simp
    have hieq : i.1 = hist.length := by omega
    have hi' : (hist ++ [M])[i] = M := by simp [hieq]
    have htake : (hist ++ [M]).take i.1 = hist := by simp [hieq]
    rw [hi', htake]
    exact hM

private lemma buildChildNiceNode {P : Type*} [Lattice P] {p : P}
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hnot_bot : ¬ IsBot p)
    (hno_fin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p)
    (prev : NiceBranchNode τ p) (m : ℕ) :
    ∃ next : NiceBranchNode τ p,
      next.hist = prev.hist ++ [prev.stepMove m] ∧ next.seq 0 = prev.seq m := by
  classical
  let hist' : List (Finset P) := prev.hist ++ [prev.stepMove m]
  let a : P := prev.seq m
  have ha_lub : IsLUB (⋃ G ∈ hist', (G : Set P)) a := prev.lub_step m
  have ha_lt : a < p := lt_of_strictMono_mem_supCovers prev.strictMono prev.sup_mem m
  have hhist'_legal : ∀ i : Fin hist'.length, (hist'[i] : Set P) ⊆ τ (hist'.take i.1) :=
    legalPrefix_append τ prev.hist (prev.stepMove m) prev.hist_legal (prev.stepMove_sub m)
  have hS_sup : τ hist' ∈ supCovers p := hτ.mem hist'
  obtain ⟨e, he⟩ := exists_nat_surj_of_countable_nonempty (hτ_cnt hist')
    (nonempty_of_mem_supCovers_not_isBot hnot_bot hS_sup)
  let T : ℕ → Finset P := fun k ↦ (Finset.range (k + 1)).image e
  have hT_ne : ∀ k, (T k).Nonempty :=
    fun k ↦ Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let raw : ℕ → P := fun k ↦ a ⊔ (T k).sup' (hT_ne k) id
  have hT_sub : ∀ k, (T k : Set P) ⊆ τ hist' := by
    intro k x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [← he]; exact ⟨j, rfl⟩
  have hraw_lub : ∀ k, IsLUB (⋃ G ∈ (hist' ++ [T k]), (G : Set P)) (raw k) := by
    intro k
    have hun : (⋃ G ∈ (hist' ++ [T k]), (G : Set P)) =
        (⋃ G ∈ hist', (G : Set P)) ∪ (T k : Set P) := by
      ext x
      simp only [Set.mem_iUnion, List.mem_append, List.mem_singleton, exists_prop,
        Set.mem_union, Finset.mem_coe]
      exact ⟨fun ⟨G, hG, hx⟩ ↦ hG.elim (fun h ↦ Or.inl ⟨G, h, hx⟩) (fun h ↦ Or.inr (h ▸ hx)),
        fun h ↦ h.elim (fun ⟨G, hG, hx⟩ ↦ ⟨G, Or.inl hG, hx⟩) (fun hx ↦ ⟨T k, Or.inr rfl, hx⟩)⟩
    rw [hun]
    refine ⟨?_, fun u hu ↦ sup_le (ha_lub.2 fun x hx ↦ hu (Or.inl hx))
        (Finset.sup'_le _ _ fun x hx ↦ hu (Or.inr (Finset.mem_coe.mpr hx)))⟩
    rintro x (hx | hx)
    · exact (ha_lub.1 hx).trans le_sup_left
    · exact (Finset.le_sup' id (Finset.mem_coe.mp hx)).trans le_sup_right
  have hraw_mono : Monotone raw := fun _ _ hk ↦
    sup_le_sup_left (Finset.sup'_le _ _ fun _ hx ↦
      Finset.le_sup' id
        (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hk 1)) hx)) a
  have hraw_lt : ∀ k, raw k < p := by
    intro k
    have hle : raw k ≤ p := (hraw_lub k).2 fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨G, hG, hxG⟩
      rcases List.mem_append.mp hG with hGh | hGT
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hGh
        exact le_of_mem_supCovers (hτ.mem _) (hhist'_legal ⟨i, hi⟩ hxG)
      · rw [List.mem_singleton.mp hGT] at hxG
        exact le_of_mem_supCovers hS_sup (hT_sub k hxG)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcov : (⋃ G ∈ (hist' ++ [T k]), (G : Set P)) ∈ supCovers p := by
      rw [mem_supCovers_iff, ← heq]; exact hraw_lub k
    exact hno_fin (hist' ++ [T k])
      (legalPrefix_append τ hist' (T k) hhist'_legal (hT_sub k)) hcov
  let raw' : ℕ → P
    | 0 => a
    | k + 1 => raw k
  have hraw'_mono : Monotone raw' := monotone_nat_of_le_succ fun k ↦ by
    cases k with | zero => exact le_sup_left | succ k => exact hraw_mono (Nat.le_succ k)
  have hraw'_lt : ∀ k, raw' k < p
    | 0 => ha_lt
    | k + 1 => hraw_lt k
  have hraw'_sup : Set.range raw' ∈ supCovers p := by
    refine mem_supCovers_iff.mpr ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩; exact (hraw'_lt k).le
    · refine (mem_supCovers_iff.mp hS_sup).2 fun x hx ↦ ?_
      rw [← he] at hx; obtain ⟨k, rfl⟩ := hx
      have hmem : e k ∈ (T k : Set P) := Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
      exact ((Finset.le_sup' id (Finset.mem_coe.mp hmem)).trans le_sup_right).trans
        (hu ⟨k + 1, rfl⟩)
  obtain ⟨idx, hidx0, hidx_mono, hseq_mono, hseq_sup⟩ :=
    strictMono_subseq_of_monotone_lt hraw'_mono hraw'_lt hraw'_sup
  let stepMove : ℕ → Finset P
    | 0 => ∅
    | j + 1 => T (idx (j + 1) - 1)
  refine ⟨{
    seq := fun j ↦ raw' (idx j)
    hist := hist'
    stepMove := stepMove
    strictMono := hseq_mono
    sup_mem := hseq_sup
    hist_legal := hhist'_legal
    stepMove_sub := fun j ↦ by cases j with | zero => simp [stepMove] | succ j => exact hT_sub _
    lub_step := fun j ↦ by
      cases j with
      | zero =>
        have hun : (⋃ G ∈ (hist' ++ [(∅ : Finset P)]), (G : Set P)) =
            ⋃ G ∈ hist', (G : Set P) := by ext x; simp
        change IsLUB (⋃ G ∈ (hist' ++ [(∅ : Finset P)]), (G : Set P)) (raw' (idx 0))
        rw [hun, hidx0]; exact ha_lub
      | succ j =>
        have hpos : 0 < idx (j + 1) :=
          lt_of_le_of_lt (Nat.zero_le (idx 0)) (hidx_mono (Nat.succ_pos j))
        have hsub1 : idx (j + 1) - 1 + 1 = idx (j + 1) := Nat.sub_add_cancel hpos
        change IsLUB (⋃ G ∈ (hist' ++ [T (idx (j + 1) - 1)]), (G : Set P)) (raw' (idx (j + 1)))
        have heq : raw' (idx (j + 1)) = raw (idx (j + 1) - 1) := by rw [← hsub1]; rfl
        rw [heq]; exact hraw_lub (idx (j + 1) - 1)
  }, rfl, by dsimp only; rw [hidx0]⟩

private noncomputable def buildNiceBranchTree {P : Type*} [Lattice P] {p : P}
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hnot_bot : ¬ IsBot p)
    (hno_fin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p) :
    List ℕ → NiceBranchNode τ p
  | [] => Classical.choose (buildRootNiceNode τ hτ hτ_cnt hnot_bot hno_fin)
  | m :: r =>
    Classical.choose (buildChildNiceNode τ hτ hτ_cnt hnot_bot hno_fin
      (buildNiceBranchTree τ hτ hτ_cnt hnot_bot hno_fin r) m)

private lemma buildNiceBranchTree_nil_hist {P : Type*} [Lattice P] {p : P}
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hnot_bot : ¬ IsBot p)
    (hno_fin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p) :
    (buildNiceBranchTree τ hτ hτ_cnt hnot_bot hno_fin []).hist = [] :=
  Classical.choose_spec (buildRootNiceNode τ hτ hτ_cnt hnot_bot hno_fin)

private lemma buildNiceBranchTree_cons_spec {P : Type*} [Lattice P] {p : P}
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hnot_bot : ¬ IsBot p)
    (hno_fin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p)
    (m : ℕ) (r : List ℕ) :
    let prev := buildNiceBranchTree τ hτ hτ_cnt hnot_bot hno_fin r
    let next := buildNiceBranchTree τ hτ hτ_cnt hnot_bot hno_fin (m :: r)
    next.hist = prev.hist ++ [prev.stepMove m] ∧ next.seq 0 = prev.seq m :=
  Classical.choose_spec (buildChildNiceNode τ hτ hτ_cnt hnot_bot hno_fin
    (buildNiceBranchTree τ hτ hτ_cnt hnot_bot hno_fin r) m)

private lemma trace_strictNiceTree_legalFinPlay {P : Type*} [Lattice P] [HasEnoughInfPrimes P]
    {p : P} (hsel : Topology.HasFinSelection (supCovers p) (supCovers p))
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) (hbot : ¬ IsBot p)
    (hfin : ∀ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) →
      (⋃ G ∈ hist, (G : Set P)) ∉ supCovers p) :
    ∃ F : ℕ → Finset P, Topology.IsLegalFinPlay τ F ∧ (⋃ n : ℕ, (F n : Set P)) ∈ supCovers p := by
  classical
  let node : List ℕ → NiceBranchNode τ p := buildNiceBranchTree τ hτ hτ_cnt hbot hfin
  let A : List ℕ → ℕ → P := fun s m ↦ (node s.reverse).seq m
  have hA : IsStrictNiceLatticeTree p A := by
    refine isStrictNiceLatticeTree_iff.mpr ⟨fun s ↦ (node s.reverse).strictMono,
      fun s ↦ (node s.reverse).sup_mem, fun s m ↦ ?_⟩
    dsimp only [A]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact (buildNiceBranchTree_cons_spec τ hτ hτ_cnt hbot hfin m s.reverse).2
  let V : ℕ → Set P := fun n ↦
    {b : P | ∃ B ⊆ niceTreeLevel A n, (niceTreeLevel A n \ B).Finite ∧ IsGLB B b}
  obtain ⟨F', hF', hF'_sup⟩ := (Topology.hasFinSelection_iff.mp hsel) V
    fun n ↦ (isTailSet_niceTreeLevel hA n).tailInfs_mem_supCovers
  choose B hB_sub hB_cof hB_glb using fun (n : ℕ) (f : F' n) ↦ (hF' n).1 f.2
  let C : ℕ → Set P := fun n ↦ niceTreeLevel A n ∩ ⋂ (f : F' n), B n f
  have hC_cof : ∀ n, (niceTreeLevel A n \ C n).Finite := fun n ↦ by
    have heq : niceTreeLevel A n \ C n = ⋃ (f : F' n), (niceTreeLevel A n \ B n f) := by
      ext x
      simp only [C, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter, not_and, not_forall,
        Set.mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨hx, hnot⟩ ↦ let ⟨f, hf, hxf⟩ := hnot hx; ⟨f, hf, hx, hxf⟩,
        fun ⟨f, hf, hx, hxf⟩ ↦ ⟨hx, fun _ ↦ ⟨f, hf, hxf⟩⟩⟩
    rw [heq]
    have : Finite (F' n) := (hF' n).2.to_subtype
    exact Set.finite_iUnion fun f ↦ hB_cof n f
  have hC_zero : ∃ m₀ : ℕ, A [] m₀ ∈ C 0 := by
    have hinf0 : (Set.range (A [])).Infinite :=
      Set.infinite_range_of_injective (hA.strictMono []).injective
    have hC0_cof : (Set.range (A []) \ C 0).Finite := by rw [← niceTreeLevel_zero A]; exact hC_cof 0
    obtain ⟨y, ⟨m₀, rfl⟩, hy2⟩ := (hinf0.sdiff hC0_cof).nonempty
    exact ⟨m₀, by_contra fun hnot ↦ hy2 ⟨⟨m₀, rfl⟩, hnot⟩⟩
  let m₀ : ℕ := Classical.choose hC_zero
  have hm₀ : A [] m₀ ∈ C 0 := Classical.choose_spec hC_zero
  have hC_succ : ∀ (n : ℕ) (s : List ℕ), s.length = n + 1 →
      ∃ j : ℕ, A s (j + 1) ∈ C (n + 1) := fun n s hs ↦ by
    have hinf_rng : (Set.range (fun j : ℕ ↦ A s (j + 1))).Infinite :=
      Set.infinite_range_of_injective ((hA.strictMono s).injective.comp Nat.succ_injective)
    have hsub_rng : Set.range (fun j : ℕ ↦ A s (j + 1)) ⊆ niceTreeLevel A (n + 1) := by
      rintro _ ⟨j, rfl⟩; exact mem_niceTreeLevel_iff.mpr ⟨s, hs, j + 1, rfl⟩
    obtain ⟨y, ⟨j, rfl⟩, hy2⟩ := (hinf_rng.sdiff (hC_cof (n + 1))).nonempty
    exact ⟨j, by_contra fun hnot ↦ hy2 ⟨hsub_rng ⟨j, rfl⟩, hnot⟩⟩
  let nextBranch (n : ℕ) (s : {s : List ℕ // s.length = n + 1}) :
      {s' : List ℕ // s'.length = n + 2} :=
    ⟨s.1 ++ [Classical.choose (hC_succ n s.1 s.2) + 1], by simp [s.2]⟩
  let branch : (n : ℕ) → {s : List ℕ // s.length = n + 1} := Nat.rec ⟨[m₀], rfl⟩ nextBranch
  let idxAt (n : ℕ) : ℕ := Classical.choose (hC_succ n (branch n).1 (branch n).2)
  let F : ℕ → Finset P
    | 0 => (node []).stepMove m₀
    | n + 1 => (node (branch n).1.reverse).stepMove (idxAt n + 1)
  let g : ℕ → P
    | 0 => A [] m₀
    | n + 1 => A (branch n).1 (idxAt n + 1)
  have hg_mem : ∀ n, g n ∈ C n := fun n ↦ by
    cases n with
    | zero => exact hm₀
    | succ n => exact Classical.choose_spec (hC_succ n (branch n).1 (branch n).2)
  have hhist_eq : ∀ n,
      (node (branch n).1.reverse).hist = List.ofFn (fun i : Fin (n + 1) ↦ F i) := fun n ↦ by
    induction n with
    | zero =>
      change (node [m₀]).hist = [F 0]
      rw [(buildNiceBranchTree_cons_spec τ hτ hτ_cnt hbot hfin m₀ []).1,
        buildNiceBranchTree_nil_hist]; rfl
    | succ n ih =>
      have hrev : (branch (n + 1)).1.reverse = (idxAt n + 1) :: (branch n).1.reverse := by
        change ((branch n).1 ++ [idxAt n + 1]).reverse = _; simp
      rw [hrev, (buildNiceBranchTree_cons_spec τ hτ hτ_cnt hbot hfin
        (idxAt n + 1) (branch n).1.reverse).1, ih]
      change (List.ofFn fun i : Fin (n + 1) ↦ F i) ++ [F (n + 1)] =
        List.ofFn fun i : Fin (n + 2) ↦ F i
      rw [List.ofFn_succ' (f := fun i : Fin (n + 2) ↦ F i.1), List.concat_eq_append]
      simp [Fin.val_castSucc, Fin.val_last]
  have hF_legal : Topology.IsLegalFinPlay τ F := Topology.isLegalFinPlay_iff.mpr fun n ↦ by
    cases n with
    | zero =>
      have hsub : (F 0 : Set P) ⊆ τ (node []).hist := (node []).stepMove_sub m₀
      rwa [buildNiceBranchTree_nil_hist] at hsub
    | succ n =>
      have hsub : (F (n + 1) : Set P) ⊆ τ (node (branch n).1.reverse).hist :=
        (node (branch n).1.reverse).stepMove_sub _
      rwa [hhist_eq n] at hsub
  have hg_lub : ∀ n,
      IsLUB (⋃ G ∈ List.ofFn (fun i : Fin (n + 1) ↦ F i), (G : Set P)) (g n) := fun n ↦ by
    cases n with
    | zero =>
      have hL := (node []).lub_step m₀; rw [buildNiceBranchTree_nil_hist] at hL; exact hL
    | succ n =>
      have hL := (node (branch n).1.reverse).lub_step (idxAt n + 1)
      rw [hhist_eq n] at hL
      have hlist : (List.ofFn fun i : Fin (n + 1) ↦ F i.1) ++ [F (n + 1)] =
          List.ofFn fun i : Fin (n + 2) ↦ F i.1 := by
        rw [List.ofFn_succ' (f := fun i : Fin (n + 2) ↦ F i.1), List.concat_eq_append]
        simp [Fin.val_castSucc, Fin.val_last]
      change IsLUB
        (⋃ G ∈ (List.ofFn (fun i : Fin (n + 1) ↦ F i) ++ [F (n + 1)]), (G : Set P)) (g (n + 1))
        at hL
      rwa [hlist] at hL
  refine ⟨F, hF_legal, mem_supCovers_iff.mpr ⟨?_, fun u hu ↦ ?_⟩⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact le_of_mem_supCovers (hτ.mem _) ((Topology.isLegalFinPlay_iff.mp hF_legal) n hn)
  · refine (mem_supCovers_iff.mp hF'_sup).2 fun f hf ↦ ?_
    obtain ⟨n, hfn⟩ := Set.mem_iUnion.mp hf
    have hfg : f ≤ g n := (hB_glb n ⟨f, hfn⟩).1 (Set.mem_iInter.mp (hg_mem n).2 ⟨f, hfn⟩)
    have hgu : g n ≤ u := (hg_lub n).2 fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨G, hG, hxG⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hG
      exact hu (Set.mem_iUnion.mpr ⟨i.1, hxG⟩)
    exact hfg.trans hgu

private lemma exists_legalFinPlay_mem_supCovers_of_countable {P : Type*} [Lattice P]
    [HasEnoughInfPrimes P] {p : P} (hsel : Topology.HasFinSelection (supCovers p) (supCovers p))
    (τ : List (Finset P) → Set P) (hτ : Topology.IsFinGameStrategy (supCovers p) τ)
    (hτ_cnt : ∀ s, (τ s).Countable) :
    ∃ F : ℕ → Finset P, Topology.IsLegalFinPlay τ F ∧ (⋃ n : ℕ, (F n : Set P)) ∈ supCovers p := by
  classical
  by_cases hbot : IsBot p
  · refine ⟨fun _ ↦ ∅, Topology.isLegalFinPlay_iff.mpr fun _ ↦ by simp, ?_⟩
    have hun : (⋃ _ : ℕ, ((∅ : Finset P) : Set P)) = ∅ := by simp
    rw [hun, mem_supCovers_iff]
    exact ⟨fun _ h ↦ h.elim, fun b _ ↦ hbot b⟩
  by_cases hfin : ∃ hist : List (Finset P),
      (∀ i : Fin hist.length, (hist[i] : Set P) ⊆ τ (hist.take i.1)) ∧
      (⋃ G ∈ hist, (G : Set P)) ∈ supCovers p
  · obtain ⟨hist, hhist_legal, hhist_sup⟩ := hfin
    let F : ℕ → Finset P := fun n ↦ if h : n < hist.length then hist[n] else ∅
    have hF_legal : Topology.IsLegalFinPlay τ F := Topology.isLegalFinPlay_iff.mpr fun n ↦ by
      by_cases hn : n < hist.length
      · have hpref : (List.ofFn fun i : Fin n ↦ F i) = hist.take n := by
          apply List.ext_getElem
          · simp [hn.le]
          · intro j hj1 _
            have hj_hist : j < hist.length := lt_trans (by simpa using hj1) hn
            simp [F, hj_hist]
        dsimp only [F]; simp only [hn, ↓reduceDIte]; rw [hpref]; exact hhist_legal ⟨n, hn⟩
      · dsimp only [F]; simp [hn]
    have hF_cov : (⋃ n : ℕ, (F n : Set P)) = ⋃ G ∈ hist, (G : Set P) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_coe, F]
      constructor
      · rintro ⟨n, hn⟩; split_ifs at hn with hnl
        · exact ⟨hist[n], List.getElem_mem hnl, hn⟩
        · simp at hn
      · rintro ⟨G, hG, hxG⟩
        obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hG
        exact ⟨n, by simp [hn, hxG]⟩
    exact ⟨F, hF_legal, hF_cov ▸ hhist_sup⟩
  · push Not at hfin
    exact trace_strictNiceTree_legalFinPlay hsel τ hτ hτ_cnt hbot hfin

/-- Order-theoretic Hurewicz theorem: in any lattice `P` with `Order.HasEnoughInfPrimes` and any
`p : P`, the Menger finite-selection principle $S_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$
holds with respect to `Order.supCovers` if and only if Player I has no winning strategy in the
game $\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_p, \mathsf{V}_p)$. -/
theorem hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne
    {P : Type*} [Lattice P] [HasEnoughInfPrimes P] (p : P) :
    Topology.HasFinSelection (supCovers p) (supCovers p) ↔
      ¬ Topology.HasWinningFinStrategyOne (supCovers p) (supCovers p) := by
  refine ⟨fun hsel hwin ↦ ?_, Topology.HasFinSelection.of_not_hasWinningFinStrategyOne⟩
  have hcnt : ∀ A ∈ supCovers p, ∃ B ⊆ A, B.Countable ∧ B ∈ supCovers p := by
    intro A hA
    obtain ⟨V, hV, hVsup⟩ :=
      (Topology.hasFinSelection_iff.mp hsel) (fun _ : ℕ ↦ A) (fun _ ↦ hA)
    exact ⟨⋃ n, V n, Set.iUnion_subset fun n ↦ (hV n).1,
      Set.countable_iUnion fun n ↦ (hV n).2.countable, hVsup⟩
  obtain ⟨τ, hτ_win, hτ_cnt⟩ := Topology.exists_countable_isWinningFinOne hcnt hwin
  obtain ⟨F, hF_legal, hF_sup⟩ :=
    exists_legalFinPlay_mem_supCovers_of_countable hsel τ hτ_win.isFinGameStrategy hτ_cnt
  exact hτ_win.not_mem hF_legal hF_sup

end PointlessHurewicz

end Papers.arxiv_2102_12901
