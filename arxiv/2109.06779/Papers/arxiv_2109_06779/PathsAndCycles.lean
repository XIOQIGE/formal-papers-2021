module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2109_06779.BasicExamples

/-!
# Paths and Cycles

Domination, eternal domination, and autonomous domination numbers for small paths ($P_2, P_3$),
general paths ($P_n$ for $n \ge 4$), small cycles ($C_3, C_4, C_5$), and general cycles ($C_n$
for $n \ge 6$), computed over `SimpleGraph.pathGraph` and `SimpleGraph.cycleGraph` under standard
Lean axioms.

## Main declarations

- **Small paths $P_2$ and $P_3$**:
  `Papers.arxiv_2109_06779.dominationNumber_pathGraph_two`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_pathGraph_two`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_pathGraph_two`,
  `Papers.arxiv_2109_06779.dominationNumber_pathGraph_three`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_pathGraph_three`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_pathGraph_three`.
- **General paths**: `Papers.arxiv_2109_06779.autonomousDominationNumber_pathGraph`.
- **Small cycles $C_3$, $C_4$, and $C_5$**:
  `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph_three`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph_four`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph_five`.
- **General cycles**: `Papers.arxiv_2109_06779.autonomousDominationNumber_cycleGraph`.

## Source correspondence

Formalizes Section 4 (``, `autonomousDomination.tex:328-364`) of
Peter Ulrickson, "Autonomous Domination" (`arXiv:2109.06779v1`):
- Small paths (`autonomousDomination.tex:330` and Section 7 realizability base case $P_3$):
  `dominationNumber_pathGraph_two`, `eternalDominationNumber_pathGraph_two`,
  `autonomousDominationNumber_pathGraph_two`, `dominationNumber_pathGraph_three`,
  `eternalDominationNumber_pathGraph_three`, `autonomousDominationNumber_pathGraph_three`.
- `` (`autonomousDomination.tex:332-345`):
  `autonomousDominationNumber_pathGraph` (with $n = 4$ imported from `BasicExamples.lean`).
- Small cycles (`autonomousDomination.tex:349`): `autonomousDominationNumber_cycleGraph_three`,
  `autonomousDominationNumber_cycleGraph_four`, `autonomousDominationNumber_cycleGraph_five`.
- Cycle formula (`autonomousDomination.tex:351-361`): `autonomousDominationNumber_cycleGraph`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

/-! ### 1. Small Paths $P_2$ and $P_3$ -/

section SmallPaths

/-- The $2$-vertex path graph $P_2$ has domination number `1`. -/
theorem dominationNumber_pathGraph_two : (pathGraph 2).dominationNumber = 1 :=
  le_antisymm (((pathGraph 2).dominationNumber_le_of_isDominatingSet
    (S := {0}) (by decide)).trans_eq (by decide)) (pathGraph 2).one_le_dominationNumber_of_nonempty

/-- The $2$-vertex path graph $P_2$ has eternal domination number `1`. -/
theorem eternalDominationNumber_pathGraph_two :
    (pathGraph 2).eternalDominationNumber = 1 := by
  rw [pathGraph_two_eq_top]; exact eternalDominationNumber_top

/-- The $2$-vertex path graph $P_2$ has autonomous domination number `1`. -/
theorem autonomousDominationNumber_pathGraph_two :
    autonomousDominationNumber (pathGraph 2) = 1 := by
  rw [pathGraph_two_eq_top]; exact autonomousDominationNumber_top

/-- The $3$-vertex path graph $P_3$ has domination number `1`. -/
theorem dominationNumber_pathGraph_three : (pathGraph 3).dominationNumber = 1 :=
  le_antisymm (((pathGraph 3).dominationNumber_le_of_isDominatingSet
    (S := {1}) (by decide)).trans_eq (by decide)) (pathGraph 3).one_le_dominationNumber_of_nonempty

private lemma isIndepSet_02_pathGraph_three :
    (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hne <;> decide

/-- The $3$-vertex path graph $P_3$ has autonomous domination number `2`. -/
theorem autonomousDominationNumber_pathGraph_three :
    autonomousDominationNumber (pathGraph 3) = 2 := by
  refine le_antisymm ?_
    (by simpa using card_le_autonomousDominationNumber_of_isIndepSet isIndepSet_02_pathGraph_three)
  have : 1 ≤ (pathGraph 3).minDegree :=
    (pathGraph 3).le_minDegree_of_forall_le_degree 1 fun v ↦ by fin_cases v <;> decide
  have hle := autonomousDominationNumber_le_card_sub_minDegree (pathGraph 3)
  rw [Fintype.card_fin] at hle; omega

/-- The $3$-vertex path graph $P_3$ has eternal domination number `2`. -/
theorem eternalDominationNumber_pathGraph_three :
    (pathGraph 3).eternalDominationNumber = 2 :=
  le_antisymm
    ((eternalDominationNumber_le_autonomousDominationNumber (pathGraph 3)).trans_eq
      autonomousDominationNumber_pathGraph_three)
    (by simpa using isIndepSet_02_pathGraph_three.card_le_eternalDominationNumber)

end SmallPaths

/-! ### 2. Shared Helpers and General Paths $P_n$ ($n \ge 4$) -/

section Paths

private lemma adjDom_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    {u v : V} (hdomA : G.IsDominatingSet (A : Set V)) (hdomB : G.IsDominatingSet (B : Set V))
    (hu : u ∈ A) (hv : v ∉ A) (hadj : G.Adj u v) (heq : B = insert v (A.erase u)) :
    G.AdjacentDominatingSets (A : Set V) (B : Set V) :=
  (G.adjacentDominatingSets_iff _ _).mpr
    ⟨hdomA, hdomB, (G.adjacentSets_coe_iff A B).mpr ⟨u, hu, v, hv, hadj, heq⟩⟩

private lemma mem_ins_er {α : Type*} [DecidableEq α] {S : Finset α} {u v x : α}
    (hxS : x ∈ S) (hxu : x ≠ u) : x ∈ insert v (S.erase u) :=
  Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxS⟩)

private lemma notMem_ins_er {α : Type*} [DecidableEq α] {S : Finset α} {u v x : α}
    (hxS : x ∉ S) (hxv : x ≠ v) : x ∉ insert v (S.erase u) := fun h ↦
  (Finset.mem_insert.mp h).elim hxv (fun h' ↦ hxS (Finset.mem_of_mem_erase h'))

private lemma notMem_ins_er_self {α : Type*} [DecidableEq α] {S : Finset α} {u v : α}
    (huv : u ≠ v) : u ∉ insert v (S.erase u) := fun h ↦
  (Finset.mem_insert.mp h).elim huv (fun h' ↦ (Finset.mem_erase.mp h').1 rfl)

private lemma card_fin_map_le {n m : ℕ} {S : Finset (Fin n)} (f : Fin m → Fin n)
    (hf : Function.Injective f) (hsub : ∀ i, f i ∈ S) : m ≤ S.card := by
  simpa [Finset.card_map] using Finset.card_le_card (show Finset.univ.map ⟨f, hf⟩ ⊆ S from
    fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp hx; hi ▸ hsub i)

private lemma isDom_ins_er {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Finset V}
    {u v : V} (hdomT : G.IsDominatingSet (T : Set V)) (huv : G.Adj u v)
    (hcov : ∀ x, x ∉ insert v (T.erase u) → x ≠ u → G.Adj x u → ∃ z ∈ T, z ≠ u ∧ G.Adj x z) :
    G.IsDominatingSet ((insert v (T.erase u) : Finset V) : Set V) := by
  refine (G.isDominatingSet_iff _).mpr fun x hx ↦ ?_
  by_cases hxu : x = u
  · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _), hxu ▸ huv⟩
  · obtain ⟨z, hzT, hxz⟩ := (G.isDominatingSet_iff _).mp hdomT x fun h ↦ hx (mem_ins_er h hxu)
    by_cases hzu : z = u
    · obtain ⟨w, hwT, hwu, hxw⟩ := hcov x hx hxu (hzu ▸ hxz)
      exact ⟨w, Finset.mem_coe.mpr (mem_ins_er hwT hwu), hxw⟩
    · exact ⟨z, Finset.mem_coe.mpr (mem_ins_er hzT hzu), hxz⟩

private lemma exists_max_orb_superset {n : ℕ} {G : SimpleGraph (Fin n)} {I S : Finset (Fin n)}
    (hS : IsAutonomousDominatingSet G (S : Set (Fin n))) (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∃ T : Finset (Fin n), I ⊆ T ∧ T.card = S.card ∧
      Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) T ∧
      IsAutonomousDominatingSet G (T : Set (Fin n)) ∧
      (∀ X : Finset (Fin n), I ⊆ X → X.card = S.card →
        Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) X →
        ∑ x ∈ X, x.val ≤ ∑ x ∈ T, x.val) := by
  classical
  obtain ⟨S₀, hrel₀, hIS₀, hS₀c⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI
  let Orb : Finset (Finset (Fin n)) := Finset.univ.filter fun T ↦
    I ⊆ T ∧ T.card = S.card ∧ Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) T
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image Orb (fun X ↦ ∑ x ∈ X, x.val)
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hIS₀, hS₀c, hrel₀⟩⟩
  obtain ⟨-, hIT, hTc, hrelT⟩ := Finset.mem_filter.mp hT_mem
  exact ⟨T, hIT, hTc, hrelT, hS.of_reflTransGen hrelT,
    fun X hIX hXc hrelX ↦ hT_max X (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hIX, hXc, hrelX⟩)⟩

private lemma max_orb_step_lt_contra {n : ℕ} {G : SimpleGraph (Fin n)} {S I T₁ T₂ : Finset (Fin n)}
    (hOrb : ∀ X : Finset (Fin n), I ⊆ X → X.card = S.card →
      Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) X →
      ∑ x ∈ X, x.val ≤ ∑ x ∈ T₁, x.val)
    {u v : Fin n} (hIT₂ : I ⊆ T₂) (hrelT₁ : Relation.ReflTransGen G.AdjacentDominatingSets S T₁)
    (hTc : T₁.card = S.card) (hdomT₁ : G.IsDominatingSet T₁) (hdomT₂ : G.IsDominatingSet T₂)
    (hu : u ∈ T₁) (hv : v ∉ T₁) (hadj : G.Adj u v) (heq : T₂ = insert v (T₁.erase u))
    (hlt : u.val < v.val) : False := by
  have hadj₁₂ := adjDom_step hdomT₁ hdomT₂ hu hv hadj heq
  have hle := hOrb T₂ hIT₂ (hadj₁₂.card_eq.symm.trans hTc) (hrelT₁.tail hadj₁₂)
  have hs := Finset.sum_insert (s := T₁.erase u) (a := v) (f := Fin.val)
    (fun hm ↦ hv (Finset.mem_of_mem_erase hm))
  have he := Finset.add_sum_erase T₁ Fin.val hu
  rw [heq] at hle; omega

private lemma orb_max_shift_two {n : ℕ} {G : SimpleGraph (Fin n)} {S I T : Finset (Fin n)}
    (hOrb : ∀ X : Finset (Fin n), I ⊆ X → X.card = S.card →
      Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) X →
      ∑ x ∈ X, x.val ≤ ∑ x ∈ T, x.val)
    (hIT : I ⊆ T) (hTc : T.card = S.card)
    (hrelT : Relation.ReflTransGen G.AdjacentDominatingSets (S : Set (Fin n)) T)
    (hdomT : G.IsDominatingSet (T : Set (Fin n))) (hdomI : G.IsDominatingSet (I : Set (Fin n)))
    {u₀ u₁ u₂ : Fin n} (hu₀T : u₀ ∈ T) (hu₀I : u₀ ∉ I) (hu₁I : u₁ ∈ I) (hu₂T : u₂ ∉ T)
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) (hlt : u₀.val < u₂.val)
    (hN : ∀ x : Fin n, G.Adj x u₁ → x = u₀ ∨ x = u₂) : False := by
  have hu₁T : u₁ ∈ T := hIT hu₁I
  have h01_ne : u₀ ≠ u₁ := h01.ne; have h12_ne : u₁ ≠ u₂ := h12.ne
  let T₁ : Finset (Fin n) := insert u₂ (T.erase u₁)
  let T₂ : Finset (Fin n) := insert u₁ (T₁.erase u₀)
  have hdomT₁ : G.IsDominatingSet (T₁ : Set (Fin n)) :=
    isDom_ins_er hdomT h12 fun x hx _ hxu₁ ↦ by
      rcases hN x hxu₁ with rfl | rfl
      · exact absurd (mem_ins_er hu₀T h01_ne) hx
      · exact absurd (Finset.mem_insert_self _ _) hx
  have hIT₂ : I ⊆ T₂ := fun x hxI ↦ by
    by_cases hxu₁ : x = u₁
    · exact hxu₁ ▸ Finset.mem_insert_self u₁ _
    · exact mem_ins_er (mem_ins_er (hIT hxI) hxu₁) (fun h ↦ hu₀I (h ▸ hxI))
  have hadj₀₁ := adjDom_step hdomT hdomT₁ hu₁T hu₂T h12 (B := T₁) rfl
  have hadj₁₂ := adjDom_step hdomT₁ (hdomI.mono (Finset.coe_subset.mpr hIT₂))
    (mem_ins_er hu₀T h01_ne) (notMem_ins_er_self h12_ne) h01 (B := T₂) rfl
  have hle := hOrb T₂ hIT₂ (hadj₁₂.card_eq.symm.trans (hadj₀₁.card_eq.symm.trans hTc))
    ((hrelT.tail hadj₀₁).tail hadj₁₂)
  have hs1 := Finset.sum_insert (s := T.erase u₁) (a := u₂) (f := Fin.val)
    (fun hm ↦ hu₂T (Finset.mem_of_mem_erase hm))
  have he1 := Finset.add_sum_erase T Fin.val hu₁T
  have hs2 := Finset.sum_insert (s := T₁.erase u₀) (a := u₁) (f := Fin.val)
    (fun hm ↦ notMem_ins_er_self h12_ne (Finset.mem_of_mem_erase hm))
  have he2 := Finset.add_sum_erase T₁ Fin.val (mem_ins_er hu₀T h01_ne)
  dsimp only [T₁, T₂] at hle hs2 he2; omega

private lemma pathGraph_dominationNumber_le {n : ℕ} (hn : 4 ≤ n) :
    (pathGraph n).dominationNumber ≤ n - 2 := by
  let D : Finset (Fin n) :=
    ((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).erase ⟨n - 1, by omega⟩
  have hmemD : ∀ y : Fin n, y.val ≠ 0 → y.val ≠ n - 1 → y ∈ D := fun y h0 h1 ↦
    Finset.mem_erase.mpr ⟨fun h ↦ h1 (congrArg Fin.val h),
      Finset.mem_erase.mpr ⟨fun h ↦ h0 (congrArg Fin.val h), Finset.mem_univ y⟩⟩
  have hcard : D.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hdom : (pathGraph n).IsDominatingSet (D : Set (Fin n)) := by
    refine ((pathGraph n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
    by_cases hx0 : x.val = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_coe.mpr (hmemD _ (by simp) (by simp; omega)),
        pathGraph_adj.mpr (Or.inl (by simp [hx0]))⟩
    · have hxn : x.val = n - 1 := by by_contra h1; exact hx (hmemD x hx0 h1)
      exact ⟨⟨n - 2, by omega⟩, Finset.mem_coe.mpr (hmemD _ (by simp; omega) (by simp; omega)),
        pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
  exact ((pathGraph n).dominationNumber_le_of_isDominatingSet hdom).trans_eq hcard

private lemma pathGraph_isSecureDominatingSet_of_card_sub_two {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Fin n)} (hSc : S.card = n - 2)
    (hdom : (pathGraph n).IsDominatingSet (S : Set (Fin n))) :
    (pathGraph n).IsGuardSecureDominatingSet (S : Set (Fin n)) := by
  have hdomS := ((pathGraph n).isDominatingSet_iff (S : Set (Fin n))).mp hdom
  refine ((pathGraph n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hv ↦ ?_
  have hUe : ((Finset.univ \ S).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hSc]
    omega
  obtain ⟨u, hUe_eq⟩ := Finset.card_eq_one.mp hUe
  have hu_er : u ∈ (Finset.univ \ S).erase v := hUe_eq ▸ Finset.mem_singleton_self u
  have huv : u ≠ v := (Finset.mem_erase.mp hu_er).1
  have huS : u ∉ S := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hu_er)).2
  have hmemS : ∀ x : Fin n, x ≠ v → x ≠ u → x ∈ S := fun x hxv hxu ↦ by
    by_contra hx; exact hxu (Finset.mem_singleton.mp
      (hUe_eq ▸ Finset.mem_erase.mpr ⟨hxv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩))
  have hxu_of : ∀ {w x : Fin n}, x ∉ insert v (S.erase w) → x ≠ w → x = u := fun {w x} hx hxw ↦ by
    by_contra hxu
    exact hx (mem_ins_er (hmemS x (fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)) hxu) hxw)
  have hdom_nadj : ∀ {w : Fin n}, w ∈ S → (pathGraph n).Adj w v → ¬ (pathGraph n).Adj u w →
      (pathGraph n).IsDominatingSet ((insert v (S.erase w) : Finset (Fin n)) : Set (Fin n)) :=
    fun _ hwv hnadj ↦ isDom_ins_er hdom hwv fun _ hx hxu hxw ↦ absurd (hxu_of hx hxu ▸ hxw) hnadj
  by_cases hv0 : v.val = 0
  · obtain ⟨w, hwS, hadjvw⟩ := hdomS v hv
    have hw1 : w.val = 1 := by rw [pathGraph_adj] at hadjvw; omega
    by_cases hadjuw : (pathGraph n).Adj u w
    · have hu2 : u.val = 2 := by
        rw [pathGraph_adj] at hadjuw; have : u.val ≠ 0 := fun h ↦ huv (Fin.ext (by omega)); omega
      exact ⟨w, hwS, hadjvw.symm, isDom_ins_er hdom hadjvw.symm fun x hx hxw _ ↦
        hxu_of hx hxw ▸ ⟨⟨3, by omega⟩, hmemS _ (by simp [Fin.ext_iff, hv0])
          (by simp [Fin.ext_iff, hu2]), by simp [Fin.ext_iff, hw1],
          pathGraph_adj.mpr (Or.inl (by simp [hu2]))⟩⟩
    · exact ⟨w, hwS, hadjvw.symm, hdom_nadj hwS hadjvw.symm hadjuw⟩
  · by_cases hvn : v.val + 1 = n
    · obtain ⟨w, hwS, hadjvw⟩ := hdomS v hv
      have hwn : w.val = n - 2 := by rw [pathGraph_adj] at hadjvw; omega
      by_cases hadjuw : (pathGraph n).Adj u w
      · have hu3 : u.val = n - 3 := by
          rw [pathGraph_adj] at hadjuw; have := u.isLt
          have : u.val ≠ n - 1 := fun h ↦ huv (Fin.ext (by omega)); omega
        exact ⟨w, hwS, hadjvw.symm, isDom_ins_er hdom hadjvw.symm fun x hx hxw _ ↦
          hxu_of hx hxw ▸ ⟨⟨n - 4, by omega⟩, hmemS _ (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff, hu3]; omega), by simp [Fin.ext_iff, hwn]; omega,
            pathGraph_adj.mpr (Or.inr (by simp [hu3]; omega))⟩⟩
      · exact ⟨w, hwS, hadjvw.symm, hdom_nadj hwS hadjvw.symm hadjuw⟩
    · let wL : Fin n := ⟨v.val - 1, by omega⟩; let wR : Fin n := ⟨v.val + 1, by omega⟩
      have hwLv : (pathGraph n).Adj wL v := pathGraph_adj.mpr (Or.inl (by simp [wL]; omega))
      have hwRv : (pathGraph n).Adj wR v := pathGraph_adj.mpr (Or.inr (by simp [wR]))
      by_cases hL : u ≠ wL ∧ ¬ (pathGraph n).Adj u wL
      · have hwLS := hmemS wL (by simp [wL, Fin.ext_iff]; omega) hL.1.symm
        exact ⟨wL, hwLS, hwLv, hdom_nadj hwLS hwLv hL.2⟩
      · have hult : u.val < v.val := by
          rw [not_and_or, not_not, not_not] at hL
          rcases hL with rfl | hadj
          · simp [wL]; omega
          · rw [pathGraph_adj] at hadj; have := Fin.ext_iff.not.mp huv; dsimp [wL] at hadj; omega
        have hwRS := hmemS wR (by simp [wR, Fin.ext_iff]) (by simp [wR, Fin.ext_iff]; omega)
        exact ⟨wR, hwRS, hwRv, hdom_nadj hwRS hwRv fun hadj ↦ by
          rw [pathGraph_adj] at hadj; dsimp [wR] at hadj; omega⟩

private def pathOddSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val % 2 = 1

private lemma mem_pathOddSet {n : ℕ} {x : Fin n} :
    x ∈ pathOddSet n ↔ x.val % 2 = 1 := by simp [pathOddSet]

private lemma isIndepSet_pathOddSet (n : ℕ) :
    (pathGraph n).IsIndepSet (pathOddSet n : Set (Fin n)) := fun _ hu _ hv _ hadj ↦ by
  have := mem_pathOddSet.mp hu; have := mem_pathOddSet.mp hv; rw [pathGraph_adj] at hadj; omega

private lemma isDominatingSet_pathOddSet {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).IsDominatingSet (pathOddSet n : Set (Fin n)) := by
  refine ((pathGraph n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
  have hx0 : x.val % 2 = 0 := by have := mem_pathOddSet.not.mp hx; omega
  by_cases hlt : x.val + 1 < n
  · exact ⟨⟨x.val + 1, hlt⟩, Finset.mem_coe.mpr (mem_pathOddSet.mpr (by simp; omega)),
      pathGraph_adj.mpr (Or.inl rfl)⟩
  · exact ⟨⟨x.val - 1, by omega⟩, Finset.mem_coe.mpr (mem_pathOddSet.mpr (by simp; omega)),
      pathGraph_adj.mpr (Or.inr (by simp; omega))⟩

private lemma le_card_pathOddSet (n : ℕ) : n / 2 ≤ (pathOddSet n).card :=
  card_fin_map_le (fun i : Fin (n / 2) ↦ ⟨2 * i.val + 1, by omega⟩)
    (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    fun i ↦ mem_pathOddSet.mpr (by dsimp; omega)

private lemma pathGraph_lower_bound {n : ℕ} (hn : 5 ≤ n) :
    n - 2 ≤ autonomousDominationNumber (pathGraph n) := by
  rw [le_autonomousDominationNumber_iff]; intro S hSc hS
  obtain ⟨T, hIT, hTc, hrelT, hautT, hOrb⟩ := exists_max_orb_superset hS (isIndepSet_pathOddSet n)
  have hup : ∀ j : ℕ, (hj2 : 2 * j + 2 < n) →
      (⟨2 * j, by omega⟩ : Fin n) ∈ T → (⟨2 * j + 2, hj2⟩ : Fin n) ∈ T := by
    intro j hj2 hjT; by_contra hj2T
    exact orb_max_shift_two (u₁ := (⟨2 * j + 1, by omega⟩ : Fin n))
      hOrb hIT hTc hrelT hautT.isDominatingSet
      (isDominatingSet_pathOddSet (by omega)) hjT
      (fun h ↦ by have := mem_pathOddSet.mp h; dsimp at this; omega)
      (mem_pathOddSet.mpr (by dsimp; omega)) hj2T
      (pathGraph_adj.mpr (Or.inl rfl)) (pathGraph_adj.mpr (Or.inl rfl))
      (by dsimp; omega) fun x hx ↦ by
        rcases pathGraph_adj.mp hx with h | h
        · left; exact Fin.ext (by have : x.val + 1 = 2 * j + 1 := h; dsimp; omega)
        · right; exact Fin.ext (by have : 2 * j + 1 + 1 = x.val := h; dsimp; omega)
  have h4_not : (⟨4, by omega⟩ : Fin n) ∉ T := by
    intro h4T
    have h4_le : ∀ k, 2 ≤ k → (hk : 2 * k < n) → (⟨2 * k, hk⟩ : Fin n) ∈ T := fun k hk2 _ ↦ by
      induction k, hk2 using Nat.le_induction with
      | base => exact h4T
      | succ m _ ih => exact hup m (by omega) (ih (by omega))
    have hle := card_fin_map_le (S := T \ pathOddSet n)
      (fun i : Fin ((n + 1) / 2 - 2) ↦ ⟨2 * (i.val + 2), by omega⟩)
      (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) fun i ↦
        Finset.mem_sdiff.mpr ⟨h4_le (i.val + 2) (by omega) _,
          fun h ↦ by have := mem_pathOddSet.mp h; dsimp at this; omega⟩
    rw [Finset.card_sdiff_of_subset hIT, hTc] at hle; have := le_card_pathOddSet n; omega
  have h2_not : (⟨2, by omega⟩ : Fin n) ∉ T := fun h ↦ h4_not (hup 1 (by omega) h)
  have h0_not : (⟨0, by omega⟩ : Fin n) ∉ T := fun h ↦ h2_not (hup 0 (by omega) h)
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩; let v₃ : Fin n := ⟨3, by omega⟩; let v₄ : Fin n := ⟨4, by omega⟩
  have hv₁T : v₁ ∈ T := hIT (mem_pathOddSet.mpr (by simp [v₁]))
  have hv₃T : v₃ ∈ T := hIT (mem_pathOddSet.mpr (by simp [v₃]))
  let T' : Finset (Fin n) := insert v₄ (T.erase v₃)
  have hdomT' : (pathGraph n).IsDominatingSet (T' : Set (Fin n)) :=
    isDom_ins_er hautT.isDominatingSet (pathGraph_adj.mpr (Or.inl (by simp [v₃, v₄])))
      fun x hx _ h ↦ by
        rcases pathGraph_adj.mp h with h1 | h1 <;> dsimp [v₃] at h1
        · exact ⟨v₁, hv₁T, by simp [v₁, v₃, Fin.ext_iff],
            pathGraph_adj.mpr (Or.inr (by simp [v₁]; omega))⟩
        · exact absurd ((Fin.ext (by dsimp [v₄]; omega) : x = v₄) ▸ Finset.mem_insert_self _ _) hx
  have hadjT' := adjDom_step hautT.isDominatingSet hdomT' hv₃T h4_not
    (pathGraph_adj.mpr (Or.inl (by simp [v₃]))) rfl (B := T')
  have hsecT' := (hautT.of_reflTransGen (Relation.ReflTransGen.single hadjT')).isSecureDominatingSet
  obtain ⟨u, huT', hadjuv₂, hdom_after⟩ := ((pathGraph n).isGuardSecureDominatingSet_coe_iff T').mp
    hsecT' v₂ (notMem_ins_er h2_not (by simp [v₂, v₄, Fin.ext_iff]))
  have hu1 : u = v₁ := by
    rw [pathGraph_adj] at hadjuv₂
    rcases (by dsimp [v₂] at hadjuv₂; omega : u.val = 1 ∨ u.val = 3) with h1 | h3
    · exact Fin.ext h1
    · exact absurd ((Fin.ext h3 : u = v₃) ▸ huT')
        (notMem_ins_er_self (by simp [v₃, v₄, Fin.ext_iff]))
  subst hu1
  obtain ⟨z, hz, hadj0z⟩ := ((pathGraph n).isDominatingSet_iff _).mp hdom_after v₀
    (notMem_ins_er (notMem_ins_er h0_not (by simp [v₀, v₄, Fin.ext_iff]))
      (by simp [v₀, v₂, Fin.ext_iff]))
  have hz1 : z = v₁ := by rw [pathGraph_adj] at hadj0z; ext; dsimp [v₀, v₁] at hadj0z ⊢; omega
  exact notMem_ins_er_self (by simp [v₁, v₂, Fin.ext_iff]) (hz1 ▸ hz)

/-- For every $n \ge 4$, the path graph $P_n$ has autonomous domination number $n - 2$. -/
theorem autonomousDominationNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    autonomousDominationNumber (pathGraph n) = n - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact autonomousDominationNumber_pathGraph_four
  · exact le_antisymm (autonomousDominationNumber_le_of_forall_isSecureDominatingSet
      (pathGraph_dominationNumber_le hn)
      (fun _ ↦ pathGraph_isSecureDominatingSet_of_card_sub_two hn)) (pathGraph_lower_bound hn5)

end Paths

/-! ### 3. Small Cycles $C_3$, $C_4$, and $C_5$ -/

section SmallCycles

/-- The $3$-vertex cycle graph $C_3$ has autonomous domination number `1`. -/
theorem autonomousDominationNumber_cycleGraph_three :
    autonomousDominationNumber (cycleGraph 3) = 1 := by
  rw [cycleGraph_three_eq_top]; exact autonomousDominationNumber_top

/-- The $4$-vertex cycle graph $C_4$ has autonomous domination number `2`. -/
theorem autonomousDominationNumber_cycleGraph_four :
    autonomousDominationNumber (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ ?_
  · have : 2 ≤ (cycleGraph 4).minDegree :=
      (cycleGraph 4).le_minDegree_of_forall_le_degree 2 fun v ↦ by fin_cases v <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree (cycleGraph 4)
    rw [Fintype.card_fin] at hle; omega
  · have hI : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hne <;> decide
    simpa using card_le_autonomousDominationNumber_of_isIndepSet hI

/-- The $5$-vertex cycle graph $C_5$ has autonomous domination number `3`. -/
theorem autonomousDominationNumber_cycleGraph_five :
    autonomousDominationNumber (cycleGraph 5) = 3 := by
  refine le_antisymm ?_ ?_
  · have : 2 ≤ (cycleGraph 5).minDegree :=
      (cycleGraph 5).le_minDegree_of_forall_le_degree 2 fun v ↦ by fin_cases v <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree (cycleGraph 5)
    rw [Fintype.card_fin] at hle; omega
  · rw [le_autonomousDominationNumber_iff]; intro S hSc hS
    exact (by decide : ∀ T : Finset (Fin 5), T.card < 3 →
      ¬ (cycleGraph 5).IsGuardSecureDominatingSet (T : Set (Fin 5))) S hSc hS.isSecureDominatingSet

end SmallCycles

/-! ### 4. General Cycles $C_n$ ($n \ge 6$) -/

section Cycles

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 1 < n) (u v : Fin n) :
    (u - v).val = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n) := by
  rw [Fin.val_sub]; have := u.isLt; have := v.isLt
  by_cases huv : v.val ≤ u.val
  · rw [show n - v.val + u.val = (u.val - v.val) + 1 * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycleGraph_adj_val {n : ℕ} (hn : 3 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj', fin_sub_val_eq_one_iff (by omega), fin_sub_val_eq_one_iff (by omega)]; omega

private lemma cycleGraph_dominationNumber_le {n : ℕ} (hn : 6 ≤ n) :
    (cycleGraph n).dominationNumber ≤ n - 3 := by
  let v₀ : Fin n := ⟨0, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩; let v₄ : Fin n := ⟨4, by omega⟩
  let D : Finset (Fin n) := (((Finset.univ : Finset (Fin n)).erase v₀).erase v₂).erase v₄
  have hmemD : ∀ y : Fin n, y.val ≠ 0 → y.val ≠ 2 → y.val ≠ 4 → y ∈ D := fun y h0 h2 h4 ↦
    Finset.mem_erase.mpr ⟨fun h ↦ h4 (congrArg Fin.val h), Finset.mem_erase.mpr
      ⟨fun h ↦ h2 (congrArg Fin.val h), Finset.mem_erase.mpr
        ⟨fun h ↦ h0 (congrArg Fin.val h), Finset.mem_univ y⟩⟩⟩
  have hcard : D.card = n - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp [v₂, v₄, Fin.ext_iff],
        Finset.mem_erase.mpr ⟨by simp [v₀, v₄, Fin.ext_iff], Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨by simp [v₀, v₂, Fin.ext_iff], Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]; omega
  have hdom : (cycleGraph n).IsDominatingSet (D : Set (Fin n)) := by
    refine ((cycleGraph n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
    by_cases h0 : x.val = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_coe.mpr (hmemD _ (by simp) (by simp) (by simp)),
        (cycleGraph_adj_val (by omega)).mpr (Or.inl (by simp [h0]))⟩
    · by_cases h2 : x.val = 2
      · exact ⟨⟨1, by omega⟩, Finset.mem_coe.mpr (hmemD _ (by simp) (by simp) (by simp)),
          (cycleGraph_adj_val (by omega)).mpr (Or.inr (Or.inl (by simp [h2])))⟩
      · have h4 : x.val = 4 := by by_contra h4; exact hx (hmemD x h0 h2 h4)
        exact ⟨⟨3, by omega⟩, Finset.mem_coe.mpr (hmemD _ (by simp) (by simp) (by simp)),
          (cycleGraph_adj_val (by omega)).mpr (Or.inr (Or.inl (by simp [h4])))⟩
  exact ((cycleGraph n).dominationNumber_le_of_isDominatingSet hdom).trans_eq hcard

private lemma mod_sub_add_cancel {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (n - a + (a + b) % n) % n = b := by
  by_cases h : a + b < n
  · rw [Nat.mod_eq_of_lt h, show n - a + (a + b) = b + 1 * n by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · have hmod : (a + b) % n = a + b - n :=
      (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [hmod, show n - a + (a + b - n) = b by omega, Nat.mod_eq_of_lt hb]

private def cycleShiftIso {n : ℕ} (hn : 3 ≤ n) (v : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun x := ⟨(v.val + x.val) % n, Nat.mod_lt _ (by omega)⟩
  invFun y := ⟨(n - v.val + y.val) % n, Nat.mod_lt _ (by omega)⟩
  left_inv x := Fin.ext (mod_sub_add_cancel v.isLt x.isLt)
  right_inv y := Fin.ext (by
    have hv := v.isLt; have hy := y.isLt
    change (v.val + (n - v.val + y.val) % n) % n = y.val
    by_cases h : v.val = 0
    · simp [h, Nat.mod_eq_of_lt hy]
    · have h1 : n - v.val < n := by omega
      have h2 := mod_sub_add_cancel h1 hy
      rwa [show n - (n - v.val) = v.val by omega] at h2)
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj_val hn]
    have hx := x.isLt; have hy := y.isLt; have hv := v.isLt
    by_cases h1 : v.val + x.val < n <;> by_cases h2 : v.val + y.val < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
    · rw [Nat.mod_eq_of_lt h1, (Nat.mod_eq_sub_mod (by omega)).trans
        (Nat.mod_eq_of_lt (by omega))]; omega
    · rw [(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)),
        Nat.mod_eq_of_lt h2]; omega
    · rw [(Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega)),
        (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))]; omega

private lemma cycleGraph_cover_zero {n : ℕ} (hn : 6 ≤ n) {S : Finset (Fin n)} (hSc : S.card = n - 3)
    (hdom : (cycleGraph n).IsDominatingSet (S : Set (Fin n))) (hv : (⟨0, by omega⟩ : Fin n) ∉ S) :
    ∃ w ∈ S, (cycleGraph n).Adj w ⟨0, by omega⟩ ∧
      (cycleGraph n).IsDominatingSet
        ((insert ⟨0, by omega⟩ (S.erase w) : Finset (Fin n)) : Set (Fin n)) := by
  have hn3 : 3 ≤ n := by omega
  let v₀ : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩; let p2 : Fin n := ⟨2, by omega⟩; let p3 : Fin n := ⟨3, by omega⟩
  let m1 : Fin n := ⟨n - 1, by omega⟩; let m2 : Fin n := ⟨n - 2, by omega⟩
  let m3 : Fin n := ⟨n - 3, by omega⟩
  have hnot_four : ∀ {a b c d : Fin n},
      a.val ≠ b.val → a.val ≠ c.val → a.val ≠ d.val →
      b.val ≠ c.val → b.val ≠ d.val → c.val ≠ d.val →
      a ∉ S → b ∉ S → c ∉ S → d ∉ S → False := by
    intro a b c d hab hac had hbc hbd hcd ha hb hc hd
    have hle := Finset.card_le_card (show ({a, b, c, d} : Finset (Fin n)) ⊆ Finset.univ \ S from
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ‹_›⟩)
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hbc, hbd]),
      Finset.card_pair (Fin.ext_iff.not.mpr hcd),
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hSc] at hle
    omega
  have hm1_0 : (cycleGraph n).Adj m1 v₀ :=
    (cycleGraph_adj_val hn3).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [m1]; omega⟩)))
  have hp1_0 : (cycleGraph n).Adj p1 v₀ := (cycleGraph_adj_val hn3).mpr (Or.inr (Or.inl rfl))
  have htry_m1 : m1 ∈ S → m2 ∈ S ∨ m3 ∈ S →
      (cycleGraph n).IsDominatingSet ((insert v₀ (S.erase m1) : Finset (Fin n)) : Set (Fin n)) := by
    intro _ hok
    refine isDom_ins_er hdom hm1_0 fun x hx hxm1 hxm ↦ ?_
    have hx2 : x = m2 := by
      rcases (cycleGraph_adj_val hn3).mp hxm with h1 | h1 | ⟨hx0, _⟩ | ⟨hm0, _⟩
      · change x.val + 1 = n - 1 at h1; exact Fin.ext (by dsimp [m2]; omega)
      · dsimp [m1] at h1; have := x.isLt; exact Fin.ext (by dsimp [m2]; omega)
      · exact absurd (Fin.ext hx0 : x = v₀)
          fun h ↦ hx (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
      · dsimp [m1] at hm0; omega
    subst hx2
    rcases hok with h2 | h3
    · exact absurd (Finset.mem_coe.mpr (mem_ins_er h2
        (Fin.ext_iff.not.mpr (by dsimp [m2, m1]; omega)))) hx
    · exact ⟨m3, h3, Fin.ext_iff.not.mpr (by dsimp [m3, m1]; omega),
        (cycleGraph_adj_val hn3).mpr (Or.inr (Or.inl (by dsimp [m3, m2]; omega)))⟩
  have htry_p1 : p1 ∈ S → p2 ∈ S ∨ p3 ∈ S →
      (cycleGraph n).IsDominatingSet ((insert v₀ (S.erase p1) : Finset (Fin n)) : Set (Fin n)) := by
    intro _ hok
    refine isDom_ins_er hdom hp1_0 fun x hx _ hxp ↦ ?_
    have hx2 : x = p2 := by
      rcases (cycleGraph_adj_val hn3).mp hxp with h1 | h1 | ⟨hx0, _⟩ | ⟨_, hp0⟩ <;> dsimp [p1] at *
      · exact absurd (Fin.ext (by dsimp [v₀]; omega) : x = v₀)
          fun h ↦ hx (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
      · exact Fin.ext (by dsimp [p2]; omega)
      · exact absurd (Fin.ext hx0 : x = v₀)
          fun h ↦ hx (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
      · omega
    subst hx2
    rcases hok with h2 | h3
    · exact absurd (Finset.mem_coe.mpr (mem_ins_er h2
        (Fin.ext_iff.not.mpr (by dsimp [p2, p1]; omega)))) hx
    · exact ⟨p3, h3, Fin.ext_iff.not.mpr (by dsimp [p3, p1]; omega),
        (cycleGraph_adj_val hn3).mpr (Or.inl (by dsimp [p2, p3]))⟩
  by_cases hm1 : m1 ∈ S
  · by_cases hm_ok : m2 ∈ S ∨ m3 ∈ S
    · exact ⟨m1, hm1, hm1_0, htry_m1 hm1 hm_ok⟩
    · push Not at hm_ok
      have hp1 : p1 ∈ S := by
        by_contra hp1
        exact hnot_four (a := m3) (b := m2) (c := v₀) (d := p1)
          (by dsimp [m3, m2]; omega) (by dsimp [m3, v₀]; omega) (by dsimp [m3, p1]; omega)
          (by dsimp [m2, v₀]; omega) (by dsimp [m2, p1]; omega) (by dsimp [v₀, p1]; omega)
          hm_ok.2 hm_ok.1 hv hp1
      have hp_ok : p2 ∈ S ∨ p3 ∈ S := by
        by_contra hp; push Not at hp
        exact hnot_four (a := m3) (b := m2) (c := v₀) (d := p2)
          (by dsimp [m3, m2]; omega) (by dsimp [m3, v₀]; omega) (by dsimp [m3, p2]; omega)
          (by dsimp [m2, v₀]; omega) (by dsimp [m2, p2]; omega) (by dsimp [v₀, p2]; omega)
          hm_ok.2 hm_ok.1 hv hp.1
      exact ⟨p1, hp1, hp1_0, htry_p1 hp1 hp_ok⟩
  · have hp1 : p1 ∈ S := by
      obtain ⟨y, hyS, hadjvy⟩ := hdom v₀ hv
      rcases (cycleGraph_adj_val hn3).mp hadjvy with h1 | h1 | ⟨_, _⟩ | ⟨_, hn1⟩
      · exact (Fin.ext (by change 0 + 1 = y.val at h1; dsimp [p1]; omega) : y = p1) ▸
          Finset.mem_coe.mp hyS
      · exfalso; change y.val + 1 = 0 at h1; omega
      · exact absurd ((Fin.ext (by dsimp [m1]; omega) : y = m1) ▸ Finset.mem_coe.mp hyS) hm1
      · exfalso; dsimp [v₀] at hn1; omega
    have hp_ok : p2 ∈ S ∨ p3 ∈ S := by
      by_contra hp; push Not at hp
      exact hnot_four (a := m1) (b := v₀) (c := p2) (d := p3)
        (by dsimp [m1, v₀]; omega) (by dsimp [m1, p2]; omega) (by dsimp [m1, p3]; omega)
        (by dsimp [v₀, p2]; omega) (by dsimp [v₀, p3]; omega) (by dsimp [p2, p3]; omega)
        hm1 hv hp.1 hp.2
    exact ⟨p1, hp1, hp1_0, htry_p1 hp1 hp_ok⟩

private lemma cycleGraph_isSecureDominatingSet_of_card_sub_three {n : ℕ} (hn : 6 ≤ n)
    {S : Finset (Fin n)} (hSc : S.card = n - 3)
    (hdom : (cycleGraph n).IsDominatingSet (S : Set (Fin n))) :
    (cycleGraph n).IsGuardSecureDominatingSet (S : Set (Fin n)) := by
  classical
  refine ((cycleGraph n).isGuardSecureDominatingSet_coe_iff S).mpr fun v hv ↦ ?_
  let e := cycleShiftIso (by omega : 3 ≤ n) v
  let S' : Finset (Fin n) := S.map e.symm.toEquiv.toEmbedding
  have he0 : e ⟨0, by omega⟩ = v := Fin.ext (by
    change (v.val + 0) % n = v.val; rw [add_zero, Nat.mod_eq_of_lt v.isLt])
  have hv' : (⟨0, by omega⟩ : Fin n) ∉ S' := fun hm ↦ by
    obtain ⟨u, huS, hu⟩ := Finset.mem_map.mp hm
    have hu' : e.symm u = ⟨0, by omega⟩ := hu
    have heu : u = v := (e.eq_symm_apply.mp hu'.symm).symm.trans he0
    exact hv (heu ▸ huS)
  have hS'c : S'.card = n - 3 := (Finset.card_map _).trans hSc
  have hdom' : (cycleGraph n).IsDominatingSet (S' : Set (Fin n)) := by
    rw [Finset.coe_map]; exact (e.symm.isDominatingSet_image_iff (S : Set (Fin n))).mpr hdom
  obtain ⟨w', hw'S', hadj', hdom''⟩ := cycleGraph_cover_zero hn hS'c hdom' hv'
  obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp hw'S'
  have hwe : e w' = w := by
    have : e.symm w = w' := hw_eq
    rw [← this, e.apply_symm_apply]
  refine ⟨w, hwS, he0 ▸ hwe ▸ (e.map_adj_iff.mpr hadj'), ?_⟩
  have himg : (e '' ((insert (⟨0, by omega⟩ : Fin n) (S'.erase w') : Finset (Fin n)) :
      Set (Fin n))) = ((insert v (S.erase w) : Finset (Fin n)) : Set (Fin n)) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase, S',
      Finset.mem_map]
    constructor
    · rintro ⟨y, rfl | ⟨hne, u, huS, huy⟩, rfl⟩
      · exact Or.inl he0
      · have hye : e y = u := by
          have : e.symm u = y := huy
          rw [← this, e.apply_symm_apply]
        exact Or.inr ⟨fun hwu ↦ hne (e.injective (hwu.trans hwe.symm)), hye ▸ huS⟩
    · rintro (rfl | ⟨hxw, hxS⟩)
      · exact ⟨⟨0, by omega⟩, Or.inl rfl, he0⟩
      · exact ⟨e.symm x, Or.inr ⟨fun h ↦ hxw ((e.apply_symm_apply x).symm.trans
          ((congrArg e h).trans hwe)), x, hxS, rfl⟩, e.apply_symm_apply x⟩
  exact himg ▸ (e.isDominatingSet_image_iff _).mpr hdom''

private lemma autonomousDominationNumber_cycleGraph_six :
    autonomousDominationNumber (cycleGraph 6) = 3 := by
  refine le_antisymm (autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    (cycleGraph_dominationNumber_le (by omega))
    (fun _ ↦ cycleGraph_isSecureDominatingSet_of_card_sub_three (by omega))) ?_
  rw [le_autonomousDominationNumber_iff]; intro S hSc hS
  exact (by decide : ∀ T : Finset (Fin 6), T.card < 3 →
    ¬ (cycleGraph 6).IsGuardSecureDominatingSet (T : Set (Fin 6))) S hSc hS.isSecureDominatingSet

private lemma autonomousDominationNumber_cycleGraph_seven :
    autonomousDominationNumber (cycleGraph 7) = 4 := by
  refine le_antisymm (autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    (cycleGraph_dominationNumber_le (by omega))
    (fun _ ↦ cycleGraph_isSecureDominatingSet_of_card_sub_three (by omega))) ?_
  rw [le_autonomousDominationNumber_iff]; intro S hSc hS
  have hI : (cycleGraph 7).IsIndepSet (({0, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro u hu v hv hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> revert hne <;> decide
  have hge3 : 3 ≤ S.card := by
    simpa using (card_le_autonomousDominationNumber_of_isIndepSet hI).trans
      (autonomousDominationNumber_le_of_isAutonomousDominatingSet hS)
  obtain ⟨S', hrel, hsub, hS'c⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI
  have h3 : ({0, 3, 5} : Finset (Fin 7)).card = 3 := by decide
  have hS'_eq : S' = {0, 3, 5} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  subst hS'_eq
  have hstep := adjDom_step (G := cycleGraph 7) (A := {0, 3, 5}) (B := {0, 3, 6}) (u := 5) (v := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ (cycleGraph 7).IsGuardSecureDominatingSet
      (({0, 3, 6} : Finset (Fin 7)) : Set (Fin 7)))
    ((hS.of_reflTransGen hrel).of_reflTransGen
      (Relation.ReflTransGen.single hstep)).isSecureDominatingSet

private def cycleEvenSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val % 2 = 0 ∧ x.val + 1 < n

private lemma mem_cycleEvenSet {n : ℕ} {x : Fin n} :
    x ∈ cycleEvenSet n ↔ x.val % 2 = 0 ∧ x.val + 1 < n := by simp [cycleEvenSet]

private lemma isIndepSet_cycleEvenSet {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsIndepSet (cycleEvenSet n : Set (Fin n)) := fun _ hu _ hv _ hadj ↦ by
  obtain ⟨_, _⟩ := mem_cycleEvenSet.mp hu; obtain ⟨_, _⟩ := mem_cycleEvenSet.mp hv
  rw [cycleGraph_adj_val hn] at hadj; omega

private lemma isDominatingSet_cycleEvenSet {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsDominatingSet (cycleEvenSet n : Set (Fin n)) := by
  refine ((cycleGraph n).isDominatingSet_iff _).mpr fun x hx ↦ ?_
  have hxnot : ¬ (x.val % 2 = 0 ∧ x.val + 1 < n) := mem_cycleEvenSet.not.mp hx
  by_cases hxlast : x.val + 1 = n
  · exact ⟨⟨0, by omega⟩, Finset.mem_coe.mpr (mem_cycleEvenSet.mpr ⟨by simp, by simp; omega⟩),
      (cycleGraph_adj_val hn).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, hxlast⟩)))⟩
  · have := x.isLt; have : 0 < x.val := by omega
    exact ⟨⟨x.val - 1, by omega⟩, Finset.mem_coe.mpr
      (mem_cycleEvenSet.mpr ⟨by simp; omega, by simp; omega⟩),
      (cycleGraph_adj_val hn).mpr (Or.inr (Or.inl (by simp; omega)))⟩

private lemma le_card_cycleEvenSet (n : ℕ) : n / 2 ≤ (cycleEvenSet n).card :=
  card_fin_map_le (fun i : Fin (n / 2) ↦ ⟨2 * i.val, by omega⟩)
    (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    fun i ↦ mem_cycleEvenSet.mpr ⟨by dsimp; omega, by have := i.isLt; dsimp; omega⟩

private lemma cycleGraph_lower_bound {n : ℕ} (hn : 8 ≤ n) :
    n - 3 ≤ autonomousDominationNumber (cycleGraph n) := by
  rw [le_autonomousDominationNumber_iff]; intro S hSc hS
  have hn3 : 3 ≤ n := by omega
  obtain ⟨T, hIT, hTc, hrelT, hautT, hOrb⟩ :=
    exists_max_orb_superset hS (isIndepSet_cycleEvenSet hn3)
  have hdomT := hautT.isDominatingSet
  have hup_odd : ∀ j : ℕ, (hj3 : 2 * j + 3 < n) →
      (⟨2 * j + 1, by omega⟩ : Fin n) ∈ T → (⟨2 * j + 3, hj3⟩ : Fin n) ∈ T := by
    intro j hj3 hjT; by_contra hj3T
    exact orb_max_shift_two (u₁ := (⟨2 * j + 2, by omega⟩ : Fin n))
      hOrb hIT hTc hrelT hdomT (isDominatingSet_cycleEvenSet hn3) hjT
      (fun h ↦ by have := (mem_cycleEvenSet.mp h).1; dsimp at this; omega)
      (mem_cycleEvenSet.mpr ⟨by dsimp; omega, by dsimp; omega⟩) hj3T
      ((cycleGraph_adj_val hn3).mpr (Or.inl rfl))
      ((cycleGraph_adj_val hn3).mpr (Or.inl rfl))
      (by dsimp; omega) fun x hx ↦ by
        rcases (cycleGraph_adj_val hn3).mp hx with h1 | h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · left; exact Fin.ext (by have : x.val + 1 = 2 * j + 2 := h1; dsimp; omega)
        · right; exact Fin.ext (by have : 2 * j + 2 + 1 = x.val := h1; dsimp; omega)
        · exfalso; have : 2 * j + 2 + 1 = n := h2; omega
        · exfalso; have : 2 * j + 2 = 0 := h1; omega
  have hup_last_odd : n % 2 = 1 → (⟨n - 2, by omega⟩ : Fin n) ∈ T →
      (⟨n - 1, by omega⟩ : Fin n) ∈ T := by
    intro hnodd hn2T; by_contra hn1T
    let T₁ : Finset (Fin n) := insert ⟨n - 1, by omega⟩ (T.erase ⟨n - 2, by omega⟩)
    have hIT₁ : cycleEvenSet n ⊆ T₁ := fun x hxI ↦
      mem_ins_er (hIT hxI) fun h ↦ by
        have := (mem_cycleEvenSet.mp hxI).1; have : x.val = n - 2 := congrArg Fin.val h; omega
    exact max_orb_step_lt_contra hOrb hIT₁ hrelT hTc hdomT
      ((isDominatingSet_cycleEvenSet hn3).mono (Finset.coe_subset.mpr hIT₁))
      hn2T hn1T ((cycleGraph_adj_val hn3).mpr (Or.inl (by simp; omega))) rfl
      (by change n - 2 < n - 1; omega)
  have h7_not : (⟨7, by omega⟩ : Fin n) ∉ T := by
    intro h7T
    have hodd_le : ∀ k, 3 ≤ k → (hk : 2 * k + 1 < n) → (⟨2 * k + 1, hk⟩ : Fin n) ∈ T := by
      intro k hk3 _
      induction k, hk3 using Nat.le_induction with
      | base => exact h7T
      | succ m _ ih => exact hup_odd m (by omega) (ih (by omega))
    let f : Fin ((n + 1) / 2 - 3) → Fin n := fun i ↦
      if _ : i.val + 3 < n / 2 then ⟨2 * (i.val + 3) + 1, by omega⟩ else ⟨n - 1, by omega⟩
    have hf : Function.Injective f := fun i j h ↦ by
      have hv := congrArg Fin.val h; dsimp only [f] at hv
      by_cases hi : i.val + 3 < n / 2 <;> by_cases hj : j.val + 3 < n / 2 <;>
        simp only [hi, hj, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · have : n % 2 = 1 := by have := j.isLt; omega
        exact absurd hv (by omega)
      · have : n % 2 = 1 := by have := i.isLt; omega
        exact absurd hv (by omega)
      · have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
    have hle := card_fin_map_le f hf fun i ↦ by
      dsimp only [f]; split_ifs with hi
      · exact Finset.mem_sdiff.mpr ⟨hodd_le (i.val + 3) (by omega) _,
          fun h ↦ by have := (mem_cycleEvenSet.mp h).1; dsimp at this; omega⟩
      · have hnodd : n % 2 = 1 := by have := i.isLt; omega
        have heq : (⟨n - 2, by omega⟩ : Fin n) = ⟨2 * ((n - 3) / 2) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        exact Finset.mem_sdiff.mpr ⟨hup_last_odd hnodd (heq ▸ hodd_le ((n - 3) / 2) (by omega) _),
          fun h ↦ by have := (mem_cycleEvenSet.mp h).2; dsimp at this; omega⟩
    rw [Finset.card_sdiff_of_subset hIT, hTc] at hle; have := le_card_cycleEvenSet n; omega
  have h5_not : (⟨5, by omega⟩ : Fin n) ∉ T := fun h ↦ h7_not (hup_odd 2 (by omega) h)
  have h3_not : (⟨3, by omega⟩ : Fin n) ∉ T := fun h ↦ h5_not (hup_odd 1 (by omega) h)
  have h1_not : (⟨1, by omega⟩ : Fin n) ∉ T := fun h ↦ h3_not (hup_odd 0 (by omega) h)
  let v₁ : Fin n := ⟨1, by omega⟩; let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩; let v₄ : Fin n := ⟨4, by omega⟩
  let v₅ : Fin n := ⟨5, by omega⟩; let v₆ : Fin n := ⟨6, by omega⟩; let v₇ : Fin n := ⟨7, by omega⟩
  have hv₂T : v₂ ∈ T := hIT (mem_cycleEvenSet.mpr ⟨by simp [v₂], by simp [v₂]; omega⟩)
  have hv₄T : v₄ ∈ T := hIT (mem_cycleEvenSet.mpr ⟨by simp [v₄], by simp [v₄]; omega⟩)
  have hv₆T : v₆ ∈ T := hIT (mem_cycleEvenSet.mpr ⟨by simp [v₆], by simp [v₆]; omega⟩)
  let T₁ : Finset (Fin n) := insert v₁ (T.erase v₂)
  have hdomT₁ : (cycleGraph n).IsDominatingSet (T₁ : Set (Fin n)) :=
    isDom_ins_er hdomT ((cycleGraph_adj_val hn3).mpr (Or.inr (Or.inl (by simp [v₁, v₂]))))
      fun x hx _ h ↦ by
        rcases (cycleGraph_adj_val hn3).mp h with h1 | h1 | ⟨_, h2⟩ | ⟨h1, _⟩ <;> dsimp [v₂] at *
        · exact absurd ((Fin.ext (by dsimp [v₁]; omega) : x = v₁) ▸ Finset.mem_insert_self _ _) hx
        · exact ⟨v₄, hv₄T, by simp [v₄, Fin.ext_iff],
            (cycleGraph_adj_val hn3).mpr (Or.inl (by simp [v₄]; omega))⟩
        · omega
        · omega
  have hadj₁ := adjDom_step hdomT hdomT₁ hv₂T h1_not
    ((cycleGraph_adj_val hn3).mpr (Or.inr (Or.inl (by simp [v₂])))) rfl (B := T₁)
  let T₂ : Finset (Fin n) := insert v₇ (T₁.erase v₆)
  have hv₄T₁ : v₄ ∈ T₁ := mem_ins_er hv₄T (by simp [v₂, v₄, Fin.ext_iff])
  have hdomT₂ : (cycleGraph n).IsDominatingSet (T₂ : Set (Fin n)) :=
    isDom_ins_er hdomT₁ ((cycleGraph_adj_val hn3).mpr (Or.inl (by simp [v₆, v₇])))
      fun x hx _ h ↦ by
        rcases (cycleGraph_adj_val hn3).mp h with h1 | h1 | ⟨_, h2⟩ | ⟨h1, _⟩ <;> dsimp [v₆] at *
        · exact ⟨v₄, hv₄T₁, by simp [v₄, Fin.ext_iff],
            (cycleGraph_adj_val hn3).mpr (Or.inr (Or.inl (by simp [v₄]; omega)))⟩
        · exact absurd ((Fin.ext (by dsimp [v₇]; omega) : x = v₇) ▸ Finset.mem_insert_self _ _) hx
        · omega
        · omega
  have hadj₂ := adjDom_step hdomT₁ hdomT₂ (mem_ins_er hv₆T (by simp [v₂, v₆, Fin.ext_iff]))
    (notMem_ins_er h7_not (by simp [v₁, Fin.ext_iff]))
    ((cycleGraph_adj_val hn3).mpr (Or.inl (by simp [v₆]))) rfl (B := T₂)
  have hsecT₂ :=
    (hautT.of_reflTransGen ((Relation.ReflTransGen.single hadj₁).tail hadj₂)).isSecureDominatingSet
  have hv₅_not : v₅ ∉ T₂ := notMem_ins_er
    (notMem_ins_er h5_not (by simp [v₁, v₅, Fin.ext_iff])) (by simp [v₅, v₇, Fin.ext_iff])
  have hv₂_not : v₂ ∉ T₂ := notMem_ins_er (notMem_ins_er_self (by simp [v₁, v₂, Fin.ext_iff]))
    (by simp [v₂, v₇, Fin.ext_iff])
  have hv₆_not : v₆ ∉ T₂ := notMem_ins_er_self (by simp [v₆, v₇, Fin.ext_iff])
  obtain ⟨u, huT₂, hadjuv₃, hdom_after⟩ := ((cycleGraph n).isGuardSecureDominatingSet_coe_iff T₂).mp
    hsecT₂ v₃ (notMem_ins_er (notMem_ins_er h3_not (by simp [v₁, v₃, Fin.ext_iff]))
      (by simp [v₃, v₇, Fin.ext_iff]))
  have hu4 : u = v₄ := by
    rw [cycleGraph_adj_val hn3] at hadjuv₃
    rcases (by dsimp [v₃] at hadjuv₃; omega : u.val = 2 ∨ u.val = 4) with h2 | h4
    · exact absurd ((Fin.ext h2 : u = v₂) ▸ huT₂) hv₂_not
    · exact Fin.ext h4
  subst hu4
  obtain ⟨z, hz, hadj5z⟩ := ((cycleGraph n).isDominatingSet_iff _).mp hdom_after v₅
    (notMem_ins_er hv₅_not (by simp [v₃, v₅, Fin.ext_iff]))
  rw [cycleGraph_adj_val hn3] at hadj5z
  rcases (by dsimp [v₅] at hadj5z; omega : z.val = 4 ∨ z.val = 6) with h4 | h6
  · have hz4 : z = v₄ := Fin.ext h4; subst hz4
    exact notMem_ins_er_self (by simp [v₃, v₄, Fin.ext_iff]) hz
  · have hz6 : z = v₆ := Fin.ext h6; subst hz6
    exact notMem_ins_er hv₆_not (by simp [v₃, v₆, Fin.ext_iff]) hz

/-- For every $n \ge 6$, the cycle graph $C_n$ has autonomous domination number $n - 3$. -/
theorem autonomousDominationNumber_cycleGraph {n : ℕ} (hn : 6 ≤ n) :
    autonomousDominationNumber (cycleGraph n) = n - 3 := by
  by_cases hn6 : n = 6
  · subst hn6; exact autonomousDominationNumber_cycleGraph_six
  · by_cases hn7 : n = 7
    · subst hn7; exact autonomousDominationNumber_cycleGraph_seven
    · exact le_antisymm (autonomousDominationNumber_le_of_forall_isSecureDominatingSet
        (cycleGraph_dominationNumber_le hn)
        (fun _ ↦ cycleGraph_isSecureDominatingSet_of_card_sub_three hn))
        (cycleGraph_lower_bound (by omega))

end Cycles

end Papers.arxiv_2109_06779
