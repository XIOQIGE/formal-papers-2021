module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2109_06779.ComputationalMethods

/-!
# Graph Families: Complete Products, Ladders, and Complete Bipartite Graphs

Computes the domination, eternal domination, and autonomous domination numbers for Cartesian
products of complete graphs $K_p \square K_q$ ($p \le q$), ladder graphs $P_2 \square P_n$, and
complete bipartite graphs $K_{2,b}$ ($2 \le b$) from Section 5 and Section 7 of Peter Ulrickson,
"Autonomous Domination" (`arXiv:2109.06779v1`).

## Main declarations

- **Complete graph products $K_p \square K_q$**:
  `Papers.arxiv_2109_06779.dominationNumber_completeGraph_boxProd_of_lt`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_completeGraph_boxProd`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_completeGraph_boxProd`.
- **Ladder graphs $P_2 \square P_n$**:
  `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph_one`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph_two`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_ladderGraph`.
- **Complete bipartite graphs $K_{2,b}$**:
  `Papers.arxiv_2109_06779.dominationNumber_completeBipartiteGraph_two`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_completeBipartiteGraph_two`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_completeBipartiteGraph_two`.

## Source correspondence

Formalizes `` (`autonomousDomination.tex:365-400`) and the $K_{2,b}$
parameters used in `` (`autonomousDomination.tex:735-741`) of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- $K_p \square K_q$ (`autonomousDomination.tex:370-387`):
  `dominationNumber_completeGraph_boxProd_of_lt`,
  `eternalDominationNumber_completeGraph_boxProd`,
  `autonomousDominationNumber_completeGraph_boxProd`.
- $P_2 \square P_n$ (`autonomousDomination.tex:391-399`):
  `autonomousDominationNumber_ladderGraph`, `autonomousDominationNumber_ladderGraph_one`,
  `autonomousDominationNumber_ladderGraph_two`.
- $K_{2,b}$ (`autonomousDomination.tex:735-741`):
  `dominationNumber_completeBipartiteGraph_two`,
  `eternalDominationNumber_completeBipartiteGraph_two`,
  `autonomousDominationNumber_completeBipartiteGraph_two`.

## Formalization Notes

In `` (`autonomousDomination.tex:391-399`), the statement
$\gamma_{\mathrm{aut}}(P_2 \square P_n) = 2n - 3$ omits the hypothesis $3 \le n$: for $n = 1$,
$P_2 \square P_1 \cong K_2$ has $\gamma_{\mathrm{aut}} = 1 \neq 0$ (and $2 \cdot 1 - 3 = -1$ in
$\mathbb{Z}$); for $n = 2$, $P_2 \square P_2 \cong C_4$ has $\gamma_{\mathrm{aut}} = 2 \neq 1$.
Both boundary witnesses are proved alongside the repaired $3 \le n$ theorem.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph Function

/-! ### 1. Cartesian Products of Complete Graphs $K_p \square K_q$ -/

section CompleteBoxProd

private lemma boxProd_row_pairwise_disjoint (p q : ℕ) :
    Pairwise (Disjoint on fun i : Fin p ↦ {x : Fin p × Fin q | x.1 = i}) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)

private lemma boxProd_row_iUnion (p q : ℕ) :
    (⋃ i : Fin p, {x : Fin p × Fin q | x.1 = i}) = Set.univ := by ext x; simp

private lemma boxProd_row_isClique (p q : ℕ) (i : Fin p) :
    ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))).IsClique
      {x : Fin p × Fin q | x.1 = i} := fun _ hu _ hv huv ↦
  Or.inr ⟨(top_adj _ _).mpr fun h2 ↦ huv (Prod.ext (hu.trans hv.symm) h2), hu.trans hv.symm⟩

private lemma boxProd_row_ncard (p q : ℕ) (i : Fin p) :
    ({x : Fin p × Fin q | x.1 = i} : Set (Fin p × Fin q)).ncard = q := by
  have h : ({x : Fin p × Fin q | x.1 = i} : Set (Fin p × Fin q)) =
      ((Finset.univ.image (fun j : Fin q ↦ (i, j)) : Finset _) : Set _) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [h, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun _ _ e ↦ (Prod.mk.inj e).2,
    Finset.card_univ, Fintype.card_fin]

private lemma boxProd_row_barrier {p q : ℕ} {i j : Fin p} (hij : i ≠ j) {u : Fin p × Fin q}
    (hu : u.1 = i) :
    (((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))).neighborSet u ∩
      {x : Fin p × Fin q | x.1 = j}).Subsingleton := by
  rintro a ⟨hadja, haj⟩ b ⟨hadjb, hbj⟩
  rw [mem_neighborSet, boxProd_adj] at hadja hadjb
  have hua := hadja.elim And.right fun ⟨_, h1⟩ ↦ absurd (hu.symm.trans (h1.trans haj)) hij
  have hub := hadjb.elim And.right fun ⟨_, h1⟩ ↦ absurd (hu.symm.trans (h1.trans hbj)) hij
  exact Prod.ext (haj.trans hbj.symm) (hua.symm.trans hub)

/-- For `p < q`, the Cartesian product $K_p \square K_q$ has domination number `p`. -/
theorem dominationNumber_completeGraph_boxProd_of_lt {p q : ℕ} (hpq : p < q) :
    ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))).dominationNumber = p :=
  (dominationNumber_eq_of_clique_partition (boxProd_row_pairwise_disjoint p q)
    (boxProd_row_iUnion p q) (boxProd_row_isClique p q)
    (fun i ↦ by rw [boxProd_row_ncard, Fintype.card_fin]; exact hpq)
    (fun _ _ hij _ hu ↦ boxProd_row_barrier hij hu)).trans (Fintype.card_fin p)

/-- For `p ≤ q`, the Cartesian product $K_p \square K_q$ has eternal domination number `p`. -/
theorem eternalDominationNumber_completeGraph_boxProd {p q : ℕ} (hpq : p ≤ q) :
    ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))).eternalDominationNumber = p := by
  let G := (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))
  refine le_antisymm ((G.eternalDominationNumber_le_of_clique_cover (boxProd_row_iUnion p q)
    (boxProd_row_isClique p q)).trans_eq (Fintype.card_fin p)) ?_
  let f : Fin p ↪ Fin p × Fin q := ⟨fun i ↦ (i, Fin.castLE hpq i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hI : G.IsIndepSet ((Finset.univ.map f : Finset _) : Set _) := by
    rintro _ hx _ hy hxy hadj
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, f] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    rcases boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact hxy (congrArg f (Fin.ext (congrArg (fun k : Fin q ↦ k.val) h2)))
    · exact hxy (congrArg f h1)
  simpa using hI.card_le_eternalDominationNumber

private lemma coord_unique_of_surj {p : ℕ} {S : Finset (Fin p × Fin p)} (hSc : S.card = p)
    {π : Fin p × Fin p → Fin p} (hsurj : ∀ k : Fin p, ∃ x ∈ S, π x = k)
    {x₁ x₂ : Fin p × Fin p} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (heq : π x₁ = π x₂) : x₁ = x₂ := by
  by_contra hne
  have hsub : (Finset.univ : Finset (Fin p)) ⊆ (S.erase x₁).image π := fun k _ ↦ by
    by_cases hk : k = π x₁
    · exact Finset.mem_image.mpr
        ⟨x₂, Finset.mem_erase.mpr ⟨Ne.symm hne, h₂⟩, heq.symm.trans hk.symm⟩
    · obtain ⟨y, hyS, hy⟩ := hsurj k
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨fun e ↦ hk (e ▸ hy).symm, hyS⟩, hy⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem h₁, hSc] at hle; omega

private lemma autonomousDominationNumber_completeGraph_boxProd_sq_le (p : ℕ) :
    autonomousDominationNumber ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin p))) ≤ p := by
  classical
  let G := (⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin p))
  let HasProj (S : Finset (Fin p × Fin p)) (π : Fin p × Fin p → Fin p) :=
    ∀ k : Fin p, ∃ x ∈ S, π x = k
  let ℱ : Set (Set (Fin p × Fin p)) := {T | ∃ S : Finset (Fin p × Fin p),
    (S : Set (Fin p × Fin p)) = T ∧ S.card = p ∧ (HasProj S Prod.fst ∨ HasProj S Prod.snd)}
  have hdom : ∀ S : Finset (Fin p × Fin p),
      (HasProj S Prod.fst ∨ HasProj S Prod.snd) → G.IsDominatingSet (S : Set _) := by
    rintro S (h1 | h2) ⟨i, j⟩ hv
    · obtain ⟨⟨i', j'⟩, hxS, rfl⟩ := h1 i
      exact ⟨(i', j'), hxS, Or.inr ⟨(top_adj j j').mpr fun e ↦ hv (e ▸ hxS), rfl⟩⟩
    · obtain ⟨⟨i', j'⟩, hxS, rfl⟩ := h2 j
      exact ⟨(i', j'), hxS, Or.inl ⟨(top_adj i i').mpr fun e ↦ hv (e ▸ hxS), rfl⟩⟩
  have hstep : ∀ {S : Finset (Fin p × Fin p)} {π : Fin p × Fin p → Fin p},
      HasProj S π → ∀ {u v : Fin p × Fin p}, π u = π v → HasProj (insert v (S.erase u)) π := by
    intro S π hsurj u v huv k
    by_cases hk : k = π v
    · exact ⟨v, Finset.mem_insert_self _ _, hk.symm⟩
    · obtain ⟨x, hxS, hxk⟩ := hsurj k
      exact ⟨x, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun e ↦ hk (hxk ▸ huv ▸ congrArg π e), hxS⟩), hxk⟩
  let D : Finset (Fin p × Fin p) :=
    Finset.univ.map ⟨fun i : Fin p ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hD_mem : (D : Set (Fin p × Fin p)) ∈ ℱ := ⟨D, rfl, by simp [D],
    Or.inl fun i ↦ ⟨(i, i), Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩⟩
  have hℱ : IsAutonomousDominatingFamily G ℱ := by
    refine (isAutonomousDominatingFamily_iff G ℱ).mpr
      ⟨⟨_, hD_mem⟩, fun _ ⟨S, hST, _, h⟩ ↦ hST ▸ hdom S h, ?_, ?_⟩
    · rintro _ ⟨S, rfl, hSc, hrc⟩ v hv
      rcases hrc with h1 | h2
      · obtain ⟨u, huS, huv1⟩ := h1 v.1
        have hadjS : G.AdjacentSets (S : Set _) ((insert v (S.erase u) : Finset _) : Set _) :=
          (G.adjacentSets_coe_iff S _).mpr ⟨u, huS, v, hv,
            Or.inr ⟨(top_adj u.2 v.2).mpr fun e ↦ hv (Prod.ext huv1 e ▸ huS), huv1⟩, rfl⟩
        exact ⟨_, ⟨_, rfl, hadjS.card_eq.symm.trans hSc, Or.inl (hstep h1 huv1)⟩,
          ⟨hdom S (Or.inl h1), hdom _ (Or.inl (hstep h1 huv1)), hadjS⟩,
          Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      · obtain ⟨u, huS, huv2⟩ := h2 v.2
        have hadjS : G.AdjacentSets (S : Set _) ((insert v (S.erase u) : Finset _) : Set _) :=
          (G.adjacentSets_coe_iff S _).mpr ⟨u, huS, v, hv,
            Or.inl ⟨(top_adj u.1 v.1).mpr fun e ↦ hv (Prod.ext e huv2 ▸ huS), huv2⟩, rfl⟩
        exact ⟨_, ⟨_, rfl, hadjS.card_eq.symm.trans hSc, Or.inr (hstep h2 huv2)⟩,
          ⟨hdom S (Or.inr h2), hdom _ (Or.inr (hstep h2 huv2)), hadjS⟩,
          Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
    · rintro _ ⟨S, rfl, hSc, hrc⟩ T' hadj
      obtain ⟨S', rfl, hS'c⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
        (Relation.ReflTransGen.single hadj)
      obtain ⟨u, huS, v, _, hadj_uv, rfl⟩ := (G.adjacentSets_coe_iff S S').mp hadj.adjacentSets
      have hdom' := hadj.isDominatingSet_right
      refine ⟨insert v (S.erase u), rfl, hS'c.trans hSc, ?_⟩
      rcases hrc with h1 | h2
      · rcases boxProd_adj.mp hadj_uv with ⟨hadj1, _⟩ | ⟨_, heq1⟩
        · refine Or.inr fun y ↦ ?_
          have hemp : ∀ z : Fin p, (u.1, z) ∉ insert v (S.erase u) := fun z hm ↦ by
            rcases Finset.mem_insert.mp hm with hzv | hzm
            · exact (top_adj _ _).mp hadj1 (Prod.mk.inj hzv).1
            · obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hzm
              exact hzne (coord_unique_of_surj hSc h1 hzS huS rfl)
          obtain ⟨⟨x, z⟩, hxzS, hadjxz⟩ := hdom' (u.1, y) (hemp y)
          rcases boxProd_adj.mp hadjxz with ⟨_, hyz⟩ | ⟨_, hux⟩
          · exact ⟨(x, z), Finset.mem_coe.mp hxzS, hyz.symm⟩
          · exact (hemp z (hux.symm ▸ Finset.mem_coe.mp hxzS)).elim
        · exact Or.inl (hstep h1 heq1)
      · rcases boxProd_adj.mp hadj_uv with ⟨_, heq2⟩ | ⟨hadj2, _⟩
        · exact Or.inr (hstep h2 heq2)
        · refine Or.inl fun x ↦ ?_
          have hemp : ∀ z : Fin p, (z, u.2) ∉ insert v (S.erase u) := fun z hm ↦ by
            rcases Finset.mem_insert.mp hm with hzv | hzm
            · exact (top_adj _ _).mp hadj2 (Prod.mk.inj hzv).2
            · obtain ⟨hzne, hzS⟩ := Finset.mem_erase.mp hzm
              exact hzne (coord_unique_of_surj hSc h2 hzS huS rfl)
          obtain ⟨⟨z, y⟩, hzyS, hadjzy⟩ := hdom' (x, u.2) (hemp x)
          rcases boxProd_adj.mp hadjzy with ⟨_, huy⟩ | ⟨_, hxz⟩
          · exact (hemp z (huy.symm ▸ Finset.mem_coe.mp hzyS)).elim
          · exact ⟨(z, y), Finset.mem_coe.mp hzyS, hxz.symm⟩
  exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
    ((isAutonomousDominatingSet_iff G _).mpr ⟨ℱ, hℱ, hD_mem⟩)).trans_eq (by simp [D])

/-- For `p ≤ q`, the Cartesian product $K_p \square K_q$ has autonomous domination number `p`. -/
theorem autonomousDominationNumber_completeGraph_boxProd {p q : ℕ} (hpq : p ≤ q) :
    autonomousDominationNumber ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin q))) = p := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_antisymm (autonomousDominationNumber_completeGraph_boxProd_sq_le p)
      ((eternalDominationNumber_completeGraph_boxProd le_rfl).symm.trans_le
        (eternalDominationNumber_le_autonomousDominationNumber _))
  · exact (autonomousDominationNumber_eq_of_clique_partition (boxProd_row_pairwise_disjoint p q)
      (boxProd_row_iUnion p q) (boxProd_row_isClique p q)
      (fun i ↦ by rw [boxProd_row_ncard, Fintype.card_fin]; exact hlt)
      (fun _ _ hij _ hu ↦ boxProd_row_barrier hij hu)).trans (Fintype.card_fin p)

end CompleteBoxProd

/-! ### 2. Ladder Graphs $P_2 \square P_n$ -/

section LadderGraphs

private def flipFin2 (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

private lemma flipFin2_val (b : Fin 2) : (flipFin2 b).val = 1 - b.val := rfl

private lemma flipFin2_flipFin2 (b : Fin 2) : flipFin2 (flipFin2 b) = b :=
  Fin.ext (by rw [flipFin2_val, flipFin2_val]; omega)

private lemma flipFin2_ne (b : Fin 2) : flipFin2 b ≠ b := fun h ↦ by
  have := congrArg Fin.val h; rw [flipFin2_val] at this; omega

private lemma fin2_eq_or_eq_flip (a b : Fin 2) : a = b ∨ a = flipFin2 b := by
  rw [Fin.ext_iff, Fin.ext_iff, flipFin2_val]; omega

private lemma prod_fst_ne {n : ℕ} {a b : Fin 2} {i j : Fin n} (h : a ≠ b) : (a, i) ≠ (b, j) :=
  fun e ↦ h (Prod.mk.inj e).1

private lemma prod_snd_ne {n : ℕ} {a b : Fin 2} {i j : Fin n} (h : i.val ≠ j.val) :
    (a, i) ≠ (b, j) := fun e ↦ h (congrArg Fin.val (Prod.mk.inj e).2)

private lemma ladder_adj_iff {n : ℕ} {a b : Fin 2} {i j : Fin n} :
    (pathGraph 2 □ pathGraph n).Adj (a, i) (b, j) ↔
      (b = flipFin2 a ∧ i = j) ∨ (a = b ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
  rw [boxProd_adj]; simp only [pathGraph_adj, Fin.ext_iff, flipFin2_val]; omega

private lemma ladder_adj_rung {n : ℕ} (b : Fin 2) (i : Fin n) :
    (pathGraph 2 □ pathGraph n).Adj (b, i) (flipFin2 b, i) :=
  ladder_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)

private lemma ladder_adj_step {n : ℕ} (b : Fin 2) {i j : Fin n} (hij : i.val + 1 = j.val) :
    (pathGraph 2 □ pathGraph n).Adj (b, i) (b, j) :=
  ladder_adj_iff.mpr (Or.inr ⟨rfl, Or.inl hij⟩)

private def ladderRevIso (n : ℕ) : (pathGraph 2 □ pathGraph n) ≃g (pathGraph 2 □ pathGraph n) where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin 2)) Fin.revPerm
  map_rel_iff' {x y} := by
    rcases x with ⟨b₁, i₁⟩; rcases y with ⟨b₂, i₂⟩
    change (pathGraph 2 □ pathGraph n).Adj (b₁, i₁.rev) (b₂, i₂.rev) ↔
      (pathGraph 2 □ pathGraph n).Adj (b₁, i₁) (b₂, i₂)
    simp only [boxProd_adj, pathGraph_adj, Fin.val_rev, Fin.ext_iff]; omega

/-- The boundary ladder $P_2 \square P_1 \cong K_2$ has autonomous domination number `1`
(witnessing the failure of $2n - 3$ when $n = 1$). -/
theorem autonomousDominationNumber_ladderGraph_one :
    autonomousDominationNumber (pathGraph 2 □ pathGraph 1) = 1 := by
  have htop : (pathGraph 2 □ pathGraph 1) = ⊤ := by
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    simp only [boxProd_adj, pathGraph_adj, top_adj, ne_eq, Prod.mk.injEq, Fin.ext_iff]; omega
  exact htop ▸ autonomousDominationNumber_top

/-- The boundary ladder $P_2 \square P_2 \cong C_4$ has autonomous domination number `2`
(witnessing the failure of $2n - 3$ when $n = 2$). -/
theorem autonomousDominationNumber_ladderGraph_two :
    autonomousDominationNumber (pathGraph 2 □ pathGraph 2) = 2 := by
  let G := pathGraph 2 □ pathGraph 2
  refine le_antisymm ?_ ?_
  · let _ : DecidableRel G.Adj := fun x y ↦
      decidable_of_iff' _ (boxProd_adj (G := pathGraph 2) (H := pathGraph 2))
    have hmin : 2 ≤ G.minDegree := G.le_minDegree_of_forall_le_degree 2 fun ⟨b, i⟩ ↦ by
      fin_cases b <;> fin_cases i <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree G
    change autonomousDominationNumber G ≤ Fintype.card (Fin 2 × Fin 2) - G.minDegree at hle
    rw [Fintype.card_prod, Fintype.card_fin] at hle; change autonomousDominationNumber G ≤ 2; omega
  · let I : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    have hI : G.IsIndepSet (I : Set (Fin 2 × Fin 2)) := by
      intro x hx y hy hne hadj
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact hne rfl | simp [G, boxProd_adj, pathGraph_adj] at hadj
    simpa [I] using card_le_autonomousDominationNumber_of_isIndepSet hI

private lemma ladder_not_mem_four {n : ℕ} {S : Finset (Fin 2 × Fin n)} (hSc : S.card = 2 * n - 3)
    {a b c d : Fin 2 × Fin n} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hdiff : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) : False := by
  rcases hdiff with ⟨hab, hac, had, hbc, hbd, hcd⟩
  have hsub : ({a, b, c, d} : Finset (Fin 2 × Fin n)) ⊆ Finset.univ \ S := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, hSc] at hle; omega

private lemma ladder_fail_witness {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin 2 × Fin n)}
    (hSc : S.card = 2 * n - 3) {v w : Fin 2 × Fin n} (hv : v ∉ S)
    (hadjwv : (pathGraph 2 □ pathGraph n).Adj w v)
    (hfail : ¬ (pathGraph 2 □ pathGraph n).IsDominatingSet
      ((insert v (S.erase w) : Finset _) : Set _)) :
    ∃ z ∉ S, z ≠ v ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) ∧ (pathGraph 2 □ pathGraph n).Adj z w ∧
      ∃ q ∉ S, q ≠ v ∧ q ≠ z ∧ (pathGraph 2 □ pathGraph n).Adj z q := by
  let G := pathGraph 2 □ pathGraph n
  simp only [isDominatingSet_iff, not_forall, not_exists, not_and] at hfail
  obtain ⟨⟨c, k⟩, hzS', hno⟩ := hfail
  have hzv : (c, k) ≠ v := fun h ↦ hzS' (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))
  have hzw : (c, k) ≠ w := fun h ↦
    hno v (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) (h ▸ hadjwv)
  have hzS : (c, k) ∉ S := fun hm ↦
    hzS' (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzw, hm⟩)))
  have hnbr : ∀ y, G.Adj (c, k) y → y ≠ w → y ∉ S ∧ y ≠ v ∧ y ≠ (c, k) := fun y hadj hyw ↦
    ⟨fun hyS ↦ hno y (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hyw, hyS⟩))) hadj,
    fun hyv ↦ hno v (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) (hyv ▸ hadj), hadj.ne'⟩
  have hpair : ∀ {a b : Fin 2 × Fin n}, G.Adj (c, k) a → G.Adj (c, k) b → a ≠ b →
      a = w ∨ b = w := fun {a b} ha hb hab ↦ by
    by_contra hno'; push Not at hno'
    obtain ⟨haS, hav, haz⟩ := hnbr a ha hno'.1; obtain ⟨hbS, hbv, hbz⟩ := hnbr b hb hno'.2
    exact ladder_not_mem_four hSc hv hzS haS hbS
      ⟨hzv.symm, hav.symm, hbv.symm, haz.symm, hbz.symm, hab⟩
  let y₀ : Fin 2 × Fin n := (flipFin2 c, k); have ha0 : G.Adj (c, k) y₀ := ladder_adj_rung c k
  have hcorner : k.val = 0 ∨ k.val + 1 = n := by
    by_contra hk
    let y₁ : Fin 2 × Fin n := (c, ⟨k.val - 1, by omega⟩)
    let y₂ : Fin 2 × Fin n := (c, ⟨k.val + 1, by omega⟩)
    have ha1 : G.Adj (c, k) y₁ :=
      (ladder_adj_step c (i := ⟨k.val - 1, by omega⟩) (j := k) (by simp; omega)).symm
    have ha2 : G.Adj (c, k) y₂ := ladder_adj_step c (i := k) (j := ⟨k.val + 1, by omega⟩) rfl
    rcases hpair ha0 ha1 (prod_fst_ne (flipFin2_ne c)) with rfl | rfl
    · rcases hpair ha1 ha2 (prod_snd_ne (by change k.val - 1 ≠ k.val + 1; omega)) with h | h <;>
        exact prod_fst_ne (flipFin2_ne c).symm h
    · rcases hpair ha0 ha2 (prod_fst_ne (flipFin2_ne c)) with h | h
      · exact prod_fst_ne (flipFin2_ne c) h
      · exact prod_snd_ne (by change k.val - 1 ≠ k.val + 1; omega) h.symm
  let k' : Fin n := if _ : k.val = 0 then ⟨1, by omega⟩ else ⟨n - 2, by omega⟩
  have ha' : G.Adj (c, k) (c, k') := by
    dsimp [k']; split_ifs with h0
    · exact ladder_adj_step c (by simp [h0])
    · exact (ladder_adj_step c (by simp; omega)).symm
  rcases hpair ha0 ha' (prod_fst_ne (flipFin2_ne c)) with h0w | h1w
  · obtain ⟨h1S, h1v, h1z⟩ := hnbr (c, k') ha' (h0w ▸ (prod_fst_ne (flipFin2_ne c)).symm)
    exact ⟨(c, k), hzS, hzv, hcorner, h0w ▸ ha0, (c, k'), h1S, h1v, h1z, ha'⟩
  · obtain ⟨h0S, h0v, h0z⟩ := hnbr y₀ ha0 (h1w ▸ prod_fst_ne (flipFin2_ne c))
    exact ⟨(c, k), hzS, hzv, hcorner, h1w ▸ ha', y₀, h0S, h0v, h0z, ha0⟩

private lemma ladder_secure_corner_zero {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin 2 × Fin n)}
    (hSc : S.card = 2 * n - 3) (hS : (pathGraph 2 □ pathGraph n).IsDominatingSet (S : Set _))
    {b : Fin 2} (hv : (b, (⟨0, by omega⟩ : Fin n)) ∉ S) :
    ∃ w ∈ S, (pathGraph 2 □ pathGraph n).Adj w (b, ⟨0, by omega⟩) ∧
      (pathGraph 2 □ pathGraph n).IsDominatingSet
        ((insert (b, ⟨0, by omega⟩) (S.erase w) : Finset _) : Set _) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  by_cases hn₀ : (flipFin2 b, i₀) ∈ S
  · refine ⟨(flipFin2 b, i₀), hn₀, (ladder_adj_rung b i₀).symm, ?_⟩; by_contra hfail
    obtain ⟨⟨c, k⟩, _, hzv, hzcorn, hadjzw, _⟩ :=
      ladder_fail_witness hn hSc hv (ladder_adj_rung b i₀).symm hfail
    rcases ladder_adj_iff.mp hadjzw with ⟨hc, rfl⟩ | ⟨_, hk⟩
    · have hcb : c = b := Fin.ext (by
        have := congrArg Fin.val hc; simp only [flipFin2_val] at this; omega)
      exact hzv (Prod.ext hcb rfl)
    · dsimp only [i₀] at hk hzcorn; omega
  · have hn₁ : (b, i₁) ∈ S := by
      obtain ⟨⟨d, k⟩, hwS, hadjw⟩ := hS (b, i₀) hv
      rcases ladder_adj_iff.mp hadjw with ⟨rfl, rfl⟩ | ⟨rfl, hk⟩
      · exact absurd (Finset.mem_coe.mp hwS) hn₀
      · exact (Fin.ext (by simp [i₀, i₁] at hk ⊢; omega) : k = i₁) ▸ Finset.mem_coe.mp hwS
    refine ⟨(b, i₁), hn₁, (ladder_adj_step b rfl).symm, ?_⟩; by_contra hfail
    obtain ⟨⟨c, k⟩, hzS, hzv, hzcorn, hadjzw, ⟨d, m⟩, hqS, _, _, hadjzq⟩ :=
      ladder_fail_witness hn hSc hv (ladder_adj_step b rfl).symm hfail
    rcases ladder_adj_iff.mp hadjzw with ⟨_, rfl⟩ | ⟨hc, hk⟩
    · dsimp only [i₁] at hzcorn; omega
    · rcases (by dsimp only [i₀, i₁] at hk hzcorn; omega : k.val = 0 ∨ k.val = 2 ∧ n = 3) with
        hk0 | ⟨hk2, hn3⟩
      · exact hzv (Prod.ext hc (Fin.ext hk0))
      · rcases ladder_adj_iff.mp hadjzq with ⟨hd, hm⟩ | ⟨hd, hm⟩
        · exact ladder_not_mem_four hSc hv hn₀ hzS hqS ⟨prod_fst_ne (flipFin2_ne b).symm,
            prod_snd_ne (by change 0 ≠ k.val; omega),
            prod_snd_ne (by change 0 ≠ m.val; subst hm; omega),
            prod_snd_ne (by change 0 ≠ k.val; omega),
            prod_snd_ne (by change 0 ≠ m.val; subst hm; omega),
            prod_fst_ne (hd ▸ (flipFin2_ne c).symm)⟩
        · subst hc hd; exact hqS ((Fin.ext (by change m.val = 1; omega) : m = i₁) ▸ hn₁)

private lemma ladder_secure_interior {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin 2 × Fin n)}
    (hSc : S.card = 2 * n - 3) (hS : (pathGraph 2 □ pathGraph n).IsDominatingSet (S : Set _))
    {b : Fin 2} {i : Fin n} (hi0 : 0 < i.val) (hin : i.val + 1 < n) (hv : (b, i) ∉ S) :
    ∃ w ∈ S, (pathGraph 2 □ pathGraph n).Adj w (b, i) ∧
      (pathGraph 2 □ pathGraph n).IsDominatingSet
        ((insert (b, i) (S.erase w) : Finset _) : Set _) := by
  let G := pathGraph 2 □ pathGraph n
  by_cases hn₀ : (flipFin2 b, i) ∈ S
  · refine ⟨(flipFin2 b, i), hn₀, (ladder_adj_rung b i).symm, ?_⟩; by_contra hfail
    obtain ⟨⟨c, k⟩, hzS, _, hzcorn, hadjzw, ⟨d, m⟩, hqS, _, _, hadjzq⟩ :=
      ladder_fail_witness hn hSc hv (ladder_adj_rung b i).symm hfail
    rcases ladder_adj_iff.mp hadjzw with ⟨_, rfl⟩ | ⟨rfl, hk⟩
    · dsimp only at hzcorn; omega
    · rcases ladder_adj_iff.mp hadjzq with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
      · obtain ⟨⟨e, r⟩, huS, hadjqu⟩ := hS (flipFin2 (flipFin2 b), k) hqS
        rw [flipFin2_flipFin2] at hadjqu
        rcases ladder_adj_iff.mp hadjqu with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
        · exact hzS (Finset.mem_coe.mp huS)
        · exact hv ((Fin.ext (by dsimp only at hzcorn; omega) : r = i) ▸ Finset.mem_coe.mp huS)
      · exact hqS ((Fin.ext (by dsimp only at hzcorn; omega) : m = i) ▸ hn₀)
  · have hstep_fail : ∀ (j : Fin n), G.Adj (b, j) (b, i) →
        ¬ G.IsDominatingSet ((insert (b, i) (S.erase (b, j)) : Finset _) : Set _) →
        (j.val = 0 ∧ (flipFin2 b, (⟨0, by omega⟩ : Fin n)) ∉ S) ∨
        (j.val + 1 = n ∧ (flipFin2 b, (⟨n - 1, by omega⟩ : Fin n)) ∉ S) := by
      intro j hadjji hfail
      obtain ⟨⟨c, k⟩, hzS, hzv, hzcorn, hadjzw, q, hqS, hqv, hqz, hadjzq⟩ :=
        ladder_fail_witness hn hSc hv hadjji hfail
      have hqn₀ : q = (flipFin2 b, i) := by
        by_contra hne
        exact ladder_not_mem_four hSc hv hn₀ hzS hqS ⟨prod_fst_ne (flipFin2_ne b).symm,
          hzv.symm, hqv.symm, prod_snd_ne (by dsimp only at hzcorn; omega), Ne.symm hne, hqz.symm⟩
      subst hqn₀; rcases ladder_adj_iff.mp hadjzq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · dsimp only at hzcorn; exfalso; omega
      · rcases ladder_adj_iff.mp hadjzw with ⟨_, rfl⟩ | ⟨hbad, _⟩
        · dsimp only at hzcorn; rcases hzcorn with hk0 | hkn
          · exact Or.inl ⟨hk0, (Fin.ext hk0.symm : (⟨0, by omega⟩ : Fin n) = k) ▸ hzS⟩
          · exact Or.inr ⟨hkn, (Fin.ext (by simp; omega) : (⟨n - 1, by omega⟩ : Fin n) = k) ▸ hzS⟩
        · exact absurd hbad (flipFin2_ne b)
    let i₁ : Fin n := ⟨i.val - 1, by omega⟩; let i₂ : Fin n := ⟨i.val + 1, by omega⟩
    have hadj1 : G.Adj (b, i₁) (b, i) := ladder_adj_step b (by simp [i₁]; omega)
    have hadj2 : G.Adj (b, i₂) (b, i) := (ladder_adj_step b (by simp [i₂])).symm
    have hnot2 : ∀ x ∉ S, x.2.val < i.val →
        (b, i₂) ∈ S ∧ G.IsDominatingSet ((insert (b, i) (S.erase (b, i₂)) : Finset _) : Set _) := by
      intro x hxS hxlt
      have hn₂ : (b, i₂) ∈ S := by
        by_contra hn₂
        exact ladder_not_mem_four hSc hv hn₀ hxS hn₂ ⟨prod_fst_ne (flipFin2_ne b).symm,
          prod_snd_ne (by omega), prod_snd_ne (by change i.val ≠ i.val + 1; omega),
          prod_snd_ne (by omega), prod_snd_ne (by change i.val ≠ i.val + 1; omega),
          prod_snd_ne (by change x.2.val ≠ i.val + 1; omega)⟩
      refine ⟨hn₂, ?_⟩; by_contra hdom2
      rcases hstep_fail i₂ hadj2 hdom2 with ⟨hbad, _⟩ | ⟨hi2_last, hzlast⟩
      · simp [i₂] at hbad
      · exact ladder_not_mem_four hSc hv hn₀ hxS hzlast ⟨prod_fst_ne (flipFin2_ne b).symm,
          prod_snd_ne (by omega), prod_snd_ne (by change i.val ≠ n - 1; omega),
          prod_snd_ne (by omega), prod_snd_ne (by change i.val ≠ n - 1; omega),
          prod_snd_ne (by change x.2.val ≠ n - 1; omega)⟩
    by_cases hn₁ : (b, i₁) ∈ S
    · by_cases hdom1 : G.IsDominatingSet ((insert (b, i) (S.erase (b, i₁)) : Finset _) : Set _)
      · exact ⟨(b, i₁), hn₁, hadj1, hdom1⟩
      · rcases hstep_fail i₁ hadj1 hdom1 with ⟨_, hz0⟩ | ⟨hbad, _⟩
        · exact ⟨(b, i₂), (hnot2 _ hz0 hi0).1, hadj2, (hnot2 _ hz0 hi0).2⟩
        · simp [i₁] at hbad; omega
    · exact ⟨(b, i₂), (hnot2 _ hn₁ (by change i.val - 1 < i.val; omega)).1, hadj2,
        (hnot2 _ hn₁ (by change i.val - 1 < i.val; omega)).2⟩

private lemma autonomousDominationNumber_ladderGraph_le {n : ℕ} (hn : 3 ≤ n) :
    autonomousDominationNumber (pathGraph 2 □ pathGraph n) ≤ 2 * n - 3 := by
  let G := pathGraph 2 □ pathGraph n
  have hdom_le : G.dominationNumber ≤ 2 * n - 3 := by
    let A : Finset (Fin 2 × Fin n) := {(0, ⟨0, by omega⟩), (1, ⟨1, by omega⟩), (0, ⟨2, by omega⟩)}
    have hD : G.IsDominatingSet ((Finset.univ \ A : Finset _) : Set _) := fun ⟨b, i⟩ hv ↦ by
      by_cases hA : (b, i) ∈ A
      · refine ⟨(flipFin2 b, i), Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hm ↦ ?_⟩), ladder_adj_rung b i⟩
        simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Fin.ext_iff, flipFin2_val] at hA hm; omega
      · exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA⟩) hv
    have hAc : A.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp [Fin.ext_iff])]
    exact (G.dominationNumber_le_of_isDominatingSet hD).trans_eq (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, hAc])
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet hdom_le fun S hSc hSdom ↦
    (G.isGuardSecureDominatingSet_coe_iff S).mpr fun ⟨b, i⟩ hv ↦ ?_
  by_cases hi0 : i.val = 0
  · obtain ⟨w, hw, hadj, hdom⟩ := ladder_secure_corner_zero hn hSc hSdom
      (by rwa [show (⟨0, by omega⟩ : Fin n) = i from Fin.ext hi0.symm])
    exact ⟨w, hw, (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hadj,
      (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hdom⟩
  · by_cases hin : i.val + 1 = n
    · let e := ladderRevIso n; let S' : Finset (Fin 2 × Fin n) := S.image e
      have hev : e (b, i) = (b, ⟨0, by omega⟩) :=
        Prod.ext rfl (Fin.ext (by change i.rev.val = 0; rw [Fin.val_rev]; omega))
      have hv' : (b, (⟨0, by omega⟩ : Fin n)) ∉ S' := fun hm ↦ by
        obtain ⟨y, hyS, hy⟩ := Finset.mem_image.mp (hev ▸ hm); exact hv (e.injective hy ▸ hyS)
      obtain ⟨w', hw', hadjw', hdom'⟩ := ladder_secure_corner_zero hn
        (by rw [Finset.card_image_of_injective _ e.injective, hSc])
        (by simpa [S', Finset.coe_image] using (e.isDominatingSet_image_iff (S : Set _)).mpr hSdom)
        hv'
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hw'
      refine ⟨w, hwS, e.map_adj_iff.mp (hev.symm ▸ hadjw'), ?_⟩
      have himg : e '' ((insert (b, i) (S.erase w) : Finset _) : Set _) =
          ((insert (b, (⟨0, by omega⟩ : Fin n)) (S'.erase (e w)) : Finset _) : Set _) := by
        rw [← Finset.coe_image, Finset.image_insert, Finset.image_erase e.injective, hev]
      exact (e.isDominatingSet_image_iff _).mp (himg ▸ hdom')
    · exact ladder_secure_interior hn hSc hSdom (by omega) (by omega) hv

private def iRow (j : ℕ) : Fin 2 := ⟨j % 2, Nat.mod_lt _ (by decide)⟩

private lemma iRow_succ (j : ℕ) : iRow (j + 1) = flipFin2 (iRow j) :=
  Fin.ext (by dsimp [iRow, flipFin2]; omega)

private lemma le_autonomousDominationNumber_ladderGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 3 ≤ autonomousDominationNumber (pathGraph 2 □ pathGraph n) := by
  classical
  let G := pathGraph 2 □ pathGraph n
  let I : Finset (Fin 2 × Fin n) := Finset.univ.map
    ⟨fun k : Fin n ↦ (iRow k.val, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hmemI : ∀ (c : Fin 2) (k : Fin n), (c, k) ∈ I ↔ c = iRow k.val := fun c k ↦ by
    simp only [I, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hm⟩ ↦ (Prod.mk.inj hm).2 ▸ (Prod.mk.inj hm).1.symm,
      fun h ↦ ⟨k, Prod.ext h.symm rfl⟩⟩
  have hI_indep : G.IsIndepSet (I : Set (Fin 2 × Fin n)) := by
    rintro ⟨a, j⟩ ha ⟨b, k⟩ hb _ hadj
    obtain rfl := (hmemI a j).mp (Finset.mem_coe.mp ha)
    obtain rfl := (hmemI b k).mp (Finset.mem_coe.mp hb)
    rcases ladder_adj_iff.mp hadj with ⟨hc, rfl⟩ | ⟨hc, _⟩
    · exact flipFin2_ne _ hc.symm
    · have := congrArg Fin.val hc; dsimp [iRow] at this; omega
  have hdom_of : ∀ (X : Finset (Fin 2 × Fin n)) (P : ℕ → Prop),
      (∀ k : Fin n, P k.val → (iRow k.val, k) ∈ X) →
      ∀ x ∉ (X : Set _), P x.2.val → ∃ y ∈ (X : Set _), G.Adj x y := by
    rintro X P hX ⟨c, k⟩ hx hP
    rcases fin2_eq_or_eq_flip c (iRow k.val) with rfl | rfl
    · exact absurd (Finset.mem_coe.mpr (hX k hP)) hx
    · exact ⟨(iRow k.val, k), Finset.mem_coe.mpr (hX k hP), (ladder_adj_rung (iRow k.val) k).symm⟩
  have hI_dom : G.IsDominatingSet (I : Set _) := fun x hx ↦
    hdom_of I (fun _ ↦ True) (fun k _ ↦ (hmemI _ _).mpr rfl) x hx trivial
  have hI_card : I.card = n := by simp [I]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simpa [hI_card] using card_le_autonomousDominationNumber_of_isIndepSet hI_indep
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    obtain ⟨S₀, hSS₀, hIS₀, hS₀c⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI_indep
    let Orb : Finset (Finset (Fin 2 × Fin n)) := Finset.univ.filter fun T ↦
      I ⊆ T ∧ T.card = S.card ∧
        Relation.ReflTransGen G.AdjacentDominatingSets (S : Set _) (T : Set _)
    obtain ⟨T, hT_mem, hT_max⟩ := Orb.exists_max_image (fun X ↦ ∑ x ∈ X, x.2.val)
      ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIS₀, hS₀c, hSS₀⟩⟩
    obtain ⟨_, hIT, hTc, hST⟩ := Finset.mem_filter.mp hT_mem
    have hdom_T : G.IsDominatingSet (T : Set _) := hI_dom.mono (Finset.coe_subset.mpr hIT)
    have sum_swap : ∀ (A : Finset (Fin 2 × Fin n)) {a b : Fin 2 × Fin n},
        a ∈ A → b ∉ A → a.2.val + ∑ x ∈ insert b (A.erase a), x.2.val =
          b.2.val + ∑ x ∈ A, x.2.val := fun A a b ha hb ↦ by
      rw [Finset.sum_insert (fun h ↦ hb (Finset.mem_of_mem_erase h)), add_left_comm,
        Finset.add_sum_erase A (fun x : Fin 2 × Fin n ↦ x.2.val) ha]
    have hstep_up : ∀ j (hj : j < n) (hj1 : j + 1 < n),
        (flipFin2 (iRow j), (⟨j, hj⟩ : Fin n)) ∈ T →
        (flipFin2 (iRow (j + 1)), (⟨j + 1, hj1⟩ : Fin n)) ∈ T := by
      intro j hj hj1 huT; by_contra hnext
      let k₀ : Fin n := ⟨j, hj⟩; let k₁ : Fin n := ⟨j + 1, hj1⟩
      let p : Fin 2 × Fin n := (iRow (j + 1), k₁)
      let q : Fin 2 × Fin n := (flipFin2 (iRow (j + 1)), k₁)
      have hp_T : p ∈ T := hIT ((hmemI _ _).mpr rfl)
      let T₁ : Finset (Fin 2 × Fin n) := insert q (T.erase p)
      have hT₁_dom : G.IsDominatingSet (T₁ : Set _) := fun ⟨c, k⟩ hc ↦ by
        by_cases hxk : k.val = j + 1
        · obtain rfl : k = k₁ := Fin.ext hxk
          rcases fin2_eq_or_eq_flip c (iRow (j + 1)) with rfl | rfl
          · exact ⟨q, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ladder_adj_rung _ _⟩
          · exact absurd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hc
        · exact hdom_of T₁ (fun m ↦ m ≠ j + 1) (fun _ hm ↦ Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨prod_snd_ne hm, hIT ((hmemI _ _).mpr rfl)⟩)) (c, k) hc hxk
      have hadj1 : G.AdjacentDominatingSets (T : Set _) (T₁ : Set _) :=
        (G.adjacentDominatingSets_iff _ _).mpr ⟨hdom_T, hT₁_dom, (G.adjacentSets_coe_iff T T₁).mpr
          ⟨p, hp_T, q, hnext, ladder_adj_rung _ _, rfl⟩⟩
      let u : Fin 2 × Fin n := (flipFin2 (iRow j), k₀)
      let T₂ : Finset (Fin 2 × Fin n) := insert p (T₁.erase u)
      have hu_T₁ : u ∈ T₁ := Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨prod_snd_ne (by change j ≠ j + 1; omega), huT⟩)
      have hp_not_T₁ : p ∉ T₁ := fun hm ↦
        (Finset.mem_insert.mp hm).elim (prod_fst_ne (flipFin2_ne _).symm)
          fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hIT₂ : I ⊆ T₂ := fun ⟨c, k⟩ hxI ↦ by
        obtain rfl := (hmemI c k).mp hxI
        by_cases hx : (iRow k.val, k) = p
        · exact hx ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ ?_,
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx, hIT hxI⟩)⟩)
          have hkeq : k = k₀ := (Prod.mk.inj h).2
          subst hkeq; exact flipFin2_ne _ (Prod.mk.inj h).1.symm
      have hT₂_dom : G.IsDominatingSet (T₂ : Set _) := hI_dom.mono (Finset.coe_subset.mpr hIT₂)
      have hadj2 : G.AdjacentDominatingSets (T₁ : Set _) (T₂ : Set _) :=
        (G.adjacentDominatingSets_iff _ _).mpr ⟨hT₁_dom, hT₂_dom,
          (G.adjacentSets_coe_iff T₁ T₂).mpr ⟨u, hu_T₁, p, hp_not_T₁,
            ladder_adj_iff.mpr (Or.inr ⟨(iRow_succ j).symm, Or.inl rfl⟩), rfl⟩⟩
      have hsum1 := sum_swap T hp_T hnext; have hsum2 := sum_swap T₁ hu_T₁ hp_not_T₁
      have hmax := hT_max T₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIT₂,
        hadj2.card_eq.symm.trans (hadj1.card_eq.symm.trans hTc), (hST.tail hadj1).tail hadj2⟩)
      change (j + 1) + ∑ x ∈ T₁, x.2.val = (j + 1) + ∑ x ∈ T, x.2.val at hsum1
      change j + ∑ x ∈ T₂, x.2.val = (j + 1) + ∑ x ∈ T₁, x.2.val at hsum2; omega
    have hu_prop : ∀ m (hm : 3 + m < n), (0, (⟨3, by omega⟩ : Fin n)) ∈ T →
        (flipFin2 (iRow (3 + m)), (⟨3 + m, hm⟩ : Fin n)) ∈ T := by
      intro m; induction m with
      | zero => intro _ h; exact h
      | succ m ih => intro hm h3; exact hstep_up (3 + m) (by omega) hm (ih (by omega) h3)
    have hu3_not : (0, (⟨3, by omega⟩ : Fin n)) ∉ T := fun hu3 ↦ by
      let g : Fin (n - 3) ↪ Fin 2 × Fin n :=
        ⟨fun m ↦ (flipFin2 (iRow (3 + m.val)), ⟨3 + m.val, by omega⟩),
          fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega)⟩
      have hsub : Finset.univ.map g ⊆ T \ I := fun x hx ↦ by
        obtain ⟨m, _, rfl⟩ := Finset.mem_map.mp hx
        refine Finset.mem_sdiff.mpr ⟨hu_prop m.val (by omega) hu3, fun hm ↦ ?_⟩
        have heq := (hmemI (flipFin2 (iRow (3 + m.val))) ⟨3 + m.val, by omega⟩).mp hm
        exact flipFin2_ne _ (by simpa using heq : flipFin2 (iRow (3 + m.val)) = iRow (3 + m.val))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Finset.card_sdiff_of_subset hIT, hTc, hI_card] at hle; omega
    have hu2_not : (1, (⟨2, by omega⟩ : Fin n)) ∉ T := fun h ↦ hu3_not (hstep_up 2 _ _ h)
    have hu1_not : (0, (⟨1, by omega⟩ : Fin n)) ∉ T := fun h ↦ hu2_not (hstep_up 1 _ _ h)
    have hu0_not : (1, (⟨0, by omega⟩ : Fin n)) ∉ T := fun h ↦ hu1_not (hstep_up 0 _ _ h)
    let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
    let k₂ : Fin n := ⟨2, by omega⟩; let k₃ : Fin n := ⟨3, by omega⟩
    let T₁ : Finset (Fin 2 × Fin n) := insert (1, k₂) (T.erase (1, k₁))
    have h00_T₁ : (0, k₀) ∈ T₁ := Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨prod_snd_ne (by dsimp [k₀, k₁]; omega), hIT ((hmemI 0 k₀).mpr rfl)⟩)
    have hT₁_dom : G.IsDominatingSet (T₁ : Set _) := fun ⟨c, k⟩ hc ↦ by
      by_cases hk1 : k.val = 1
      · fin_cases c
        · exact ⟨(0, k₀), Finset.mem_coe.mpr h00_T₁, (ladder_adj_step 0 (by simp [k₀, hk1])).symm⟩
        · exact ⟨(1, k₂), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            ladder_adj_step 1 (by simp [k₂, hk1])⟩
      · exact hdom_of T₁ (fun m ↦ m ≠ 1) (fun _ hm ↦ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨prod_snd_ne hm, hIT ((hmemI _ _).mpr rfl)⟩)) (c, k) hc hk1
    have hadj1 : G.AdjacentDominatingSets (T : Set _) (T₁ : Set _) :=
      (G.adjacentDominatingSets_iff _ _).mpr ⟨hdom_T, hT₁_dom, (G.adjacentSets_coe_iff T T₁).mpr
        ⟨(1, k₁), hIT ((hmemI 1 k₁).mpr rfl), (1, k₂), hu2_not, ladder_adj_step 1 rfl, rfl⟩⟩
    let T₂ : Finset (Fin 2 × Fin n) := insert (0, k₃) (T₁.erase (0, k₂))
    have h00_T₂ : (0, k₀) ∈ T₂ := Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨prod_snd_ne (by dsimp [k₀, k₂]; omega), h00_T₁⟩)
    have h12_T₂ : (1, k₂) ∈ T₂ := Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨prod_fst_ne (by decide), Finset.mem_insert_self _ _⟩)
    have hT₂_dom : G.IsDominatingSet (T₂ : Set _) := fun ⟨c, k⟩ hc ↦ by
      by_cases hk1 : k.val = 1
      · fin_cases c
        · exact ⟨(0, k₀), Finset.mem_coe.mpr h00_T₂, (ladder_adj_step 0 (by simp [k₀, hk1])).symm⟩
        · exact ⟨(1, k₂), Finset.mem_coe.mpr h12_T₂, ladder_adj_step 1 (by simp [k₂, hk1])⟩
      · by_cases hk2 : k.val = 2
        · obtain rfl : k = k₂ := Fin.ext hk2
          fin_cases c
          · exact ⟨(1, k₂), Finset.mem_coe.mpr h12_T₂, ladder_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
          · exact absurd (Finset.mem_coe.mpr h12_T₂) hc
        · exact hdom_of T₂ (fun m ↦ m ≠ 1 ∧ m ≠ 2) (fun _ hm ↦ Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨prod_snd_ne hm.2, Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨prod_snd_ne hm.1, hIT ((hmemI _ _).mpr rfl)⟩)⟩))
            (c, k) hc ⟨hk1, hk2⟩
    have hadj2 : G.AdjacentDominatingSets (T₁ : Set _) (T₂ : Set _) :=
      (G.adjacentDominatingSets_iff _ _).mpr ⟨hT₁_dom, hT₂_dom, (G.adjacentSets_coe_iff T₁ T₂).mpr
        ⟨(0, k₂), Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨prod_snd_ne (by dsimp [k₂, k₁]; omega),
              hIT ((hmemI 0 k₂).mpr (Fin.ext (by simp [iRow, k₂])))⟩),
          (0, k₃), fun hm ↦ (Finset.mem_insert.mp hm).elim
            (prod_snd_ne (by dsimp [k₃, k₂]; omega)) fun h ↦ hu3_not (Finset.mem_of_mem_erase h),
          ladder_adj_step 0 rfl, rfl⟩⟩
    have hsec := (hS.of_reflTransGen ((hST.tail hadj1).tail hadj2)).isSecureDominatingSet
    have h10_T₂ : (1, k₀) ∉ T₂ := fun hm ↦ by
      simp only [T₂, T₁, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with h | ⟨_, h | ⟨_, h⟩⟩ <;>
        first | exact prod_snd_ne (by dsimp [k₀, k₃]; omega) h |
          exact prod_snd_ne (by dsimp [k₀, k₂]; omega) h | exact hu0_not h
    have h11_T₂ : (1, k₁) ∉ T₂ := fun hm ↦ by
      simp only [T₂, T₁, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with h | ⟨_, h | ⟨h, _⟩⟩ <;>
        first | exact prod_snd_ne (by dsimp [k₁, k₃]; omega) h |
          exact prod_snd_ne (by dsimp [k₁, k₂]; omega) h | exact h rfl
    obtain ⟨⟨wb, wk⟩, hwT₂, hadjw, hdom'⟩ :=
      (G.isGuardSecureDominatingSet_coe_iff T₂).mp hsec _ h10_T₂
    have hw_eq : (wb, wk) = (0, k₀) := by
      rcases ladder_adj_iff.mp hadjw with ⟨hc, hk⟩ | ⟨hc, hk⟩
      · obtain rfl : wk = k₀ := hk; fin_cases wb <;> [rfl; simp [flipFin2] at hc]
      · exfalso; exact h11_T₂ ((hc : wb = 1) ▸
          (Fin.ext (by dsimp [k₀, k₁] at hk ⊢; omega) : wk = k₁) ▸ hwT₂)
    rw [hw_eq] at hdom'
    have h01_not : ((0 : Fin 2), k₁) ∉
        ((insert ((1 : Fin 2), k₀) (T₂.erase ((0 : Fin 2), k₀)) : Finset _) : Set _) := by
      simp only [T₂, T₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
      rintro (h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩) <;>
        first | exact prod_snd_ne (by dsimp [k₁, k₀]; omega) h |
          exact prod_snd_ne (by dsimp [k₁, k₃]; omega) h |
          exact prod_snd_ne (by dsimp [k₁, k₂]; omega) h | exact hu1_not h
    obtain ⟨⟨c, k⟩, hyS', hadj01⟩ := hdom' (0, k₁) h01_not
    rcases ladder_adj_iff.mp hadj01 with ⟨hc, hk⟩ | ⟨hc, hk⟩
    · obtain rfl : c = 1 := hc; obtain rfl : k = k₁ := hk.symm
      exact (Finset.mem_insert.mp (Finset.mem_coe.mp hyS')).elim
        (prod_snd_ne (by dsimp [k₁, k₀]; omega)) fun h ↦ h11_T₂ (Finset.mem_of_mem_erase h)
    · obtain rfl : c = 0 := hc.symm
      rcases (by dsimp [k₁] at hk; omega : k.val = 0 ∨ k.val = 2) with hk0 | hk2
      · obtain rfl : k = k₀ := Fin.ext hk0
        exact (Finset.mem_insert.mp (Finset.mem_coe.mp hyS')).elim
          (prod_fst_ne (by decide)) fun h ↦ (Finset.mem_erase.mp h).1 rfl
      · obtain rfl : k = k₂ := Fin.ext hk2
        simp only [T₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hyS'
        rcases hyS' with h | ⟨_, h | ⟨h, _⟩⟩ <;>
          first | exact prod_snd_ne (by dsimp [k₂, k₀]; omega) h |
            exact prod_snd_ne (by dsimp [k₂, k₃]; omega) h | exact h rfl

/-- For `3 ≤ n`, the ladder graph $P_2 \square P_n$ has autonomous domination number `2 * n - 3`.
-/
theorem autonomousDominationNumber_ladderGraph {n : ℕ} (hn : 3 ≤ n) :
    autonomousDominationNumber (pathGraph 2 □ pathGraph n) = 2 * n - 3 :=
  le_antisymm (autonomousDominationNumber_ladderGraph_le hn)
    (le_autonomousDominationNumber_ladderGraph hn)

end LadderGraphs

/-! ### 3. Complete Bipartite Graphs $K_{2, b}$ -/

section CompleteBipartiteTwo

/-- For `2 ≤ b`, the complete bipartite graph $K_{2,b}$ has domination number `2`. -/
theorem dominationNumber_completeBipartiteGraph_two {b : ℕ} (hb : 2 ≤ b) :
    (completeBipartiteGraph (Fin 2) (Fin b)).dominationNumber = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin b)
  refine le_antisymm ?_ ?_
  · let D₀ : Finset (Fin 2 ⊕ Fin b) := {.inl 0, .inl 1}
    have hdom : G.IsDominatingSet (D₀ : Set (Fin 2 ⊕ Fin b)) := by
      rintro (i | j) hv
      · exfalso; apply hv; fin_cases i <;> simp [D₀]
      · exact ⟨.inl 0, by simp [D₀], by simp [G, completeBipartiteGraph_adj]⟩
    exact (G.dominationNumber_le_of_isDominatingSet hdom).trans Finset.card_le_two
  · obtain ⟨D, hD, hDc⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    rw [← hDc]; by_contra hlt
    rcases Nat.eq_zero_or_pos D.card with h0 | h1
    · obtain rfl : D = ∅ := Finset.card_eq_zero.mp h0
      obtain ⟨w, hw, _⟩ := hD (.inl 0) (by simp); simp at hw
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
      rcases x with i | j
      · obtain ⟨w, hw, hadj⟩ := hD (.inl (flipFin2 i)) (by simp [flipFin2_ne])
        rw [(by simpa using hw : w = .inl i)] at hadj; simp [G, completeBipartiteGraph_adj] at hadj
      · let j' : Fin b := ⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hj'ne : j' ≠ j := by simp only [j', ne_eq, Fin.ext_iff]; split_ifs <;> omega
        obtain ⟨w, hw, hadj⟩ := hD (.inr j') (by simp [hj'ne])
        rw [(by simpa using hw : w = .inr j)] at hadj; simp [G, completeBipartiteGraph_adj] at hadj

private lemma autonomousDominationNumber_completeBipartiteGraph_two_le {b : ℕ} (hb : 2 ≤ b) :
    autonomousDominationNumber (completeBipartiteGraph (Fin 2) (Fin b)) ≤ b := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin b)
  have hdom_pair : ∀ (T : Finset (Fin 2 ⊕ Fin b)) (i : Fin 2) (j : Fin b),
      Sum.inl i ∈ T → Sum.inr j ∈ T → G.IsDominatingSet (T : Set _) := by
    rintro T i j hi hj (i' | j') _
    · exact ⟨.inr j, Finset.mem_coe.mpr hj, by simp [G, completeBipartiteGraph_adj]⟩
    · exact ⟨.inl i, Finset.mem_coe.mpr hi, by simp [G, completeBipartiteGraph_adj]⟩
  refine autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    ((dominationNumber_completeBipartiteGraph_two hb).symm ▸ hb) fun S hSc _ ↦
    (G.isGuardSecureDominatingSet_coe_iff S).mpr fun v hv ↦ ?_
  have hsum : S.toLeft.card + S.toRight.card = b := S.card_toLeft_add_card_toRight.trans hSc
  have hL_le : S.toLeft.card ≤ 2 := (S.toLeft.card_le_univ).trans_eq (Fintype.card_fin 2)
  rcases Nat.lt_trichotomy S.toLeft.card 1 with hL0 | hL1 | hL2
  · have hR_all : ∀ j : Fin b, Sum.inr j ∈ S := fun j ↦ Finset.mem_toRight.mp
      ((Finset.eq_univ_of_card S.toRight (by rw [Fintype.card_fin]; omega)) ▸ Finset.mem_univ j)
    rcases v with i | j
    · let j₀ : Fin b := ⟨0, by omega⟩; let j₁ : Fin b := ⟨1, by omega⟩
      refine ⟨.inr j₀, hR_all j₀, by simp [G, completeBipartiteGraph_adj],
        hdom_pair _ i j₁ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by simp [j₀, j₁, Fin.ext_iff], hR_all j₁⟩))⟩
    · exact absurd (hR_all j) hv
  · have hRc : S.toRight.card = b - 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hL1
    have hi₀S : Sum.inl i₀ ∈ S := Finset.mem_toLeft.mp (hi₀ ▸ Finset.mem_singleton_self i₀)
    rcases v with i | j
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S.toRight.card)
      refine ⟨.inr j₀, Finset.mem_toRight.mp hj₀, by simp [G, completeBipartiteGraph_adj], ?_⟩
      rintro (i' | j') hx
      · exfalso; apply hx
        have hne : i ≠ i₀ := fun h ↦ hv (h ▸ hi₀S)
        rcases fin2_eq_or_eq_flip i' i₀ with rfl | rfl
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hi₀S⟩))
        · have heq : flipFin2 i₀ = i := Fin.ext (by
            have := Fin.val_ne_of_ne hne; rw [flipFin2_val]; omega)
          exact Finset.mem_coe.mpr (heq ▸ Finset.mem_insert_self _ _)
      · exact ⟨.inl i, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          by simp [G, completeBipartiteGraph_adj]⟩
    · refine ⟨.inl i₀, hi₀S, by simp [G, completeBipartiteGraph_adj], ?_⟩
      have huniv : insert j S.toRight = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_insert_of_notMem fun hm ↦ hv (Finset.mem_toRight.mp hm), hRc,
          Fintype.card_fin]; omega)
      have hS'_all : ∀ k : Fin b,
          Sum.inr k ∈ insert (Sum.inr j) (S.erase (Sum.inl i₀)) := fun k ↦ by
        rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ k) with rfl | hkR
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, Finset.mem_toRight.mp hkR⟩)
      rintro (i' | k) hx
      · exact ⟨.inr ⟨0, by omega⟩, Finset.mem_coe.mpr (hS'_all _),
          by simp [G, completeBipartiteGraph_adj]⟩
      · exact absurd (Finset.mem_coe.mpr (hS'_all k)) hx
  · have hL_all : ∀ i : Fin 2, Sum.inl i ∈ S := fun i ↦ Finset.mem_toLeft.mp
      ((Finset.eq_univ_of_card S.toLeft (by rw [Fintype.card_fin]; omega)) ▸ Finset.mem_univ i)
    rcases v with i | j
    · exact absurd (hL_all i) hv
    · exact ⟨.inl 0, hL_all 0, by simp [G, completeBipartiteGraph_adj],
        hdom_pair _ 1 j (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp, hL_all 1⟩))
          (Finset.mem_insert_self _ _)⟩

/-- For `2 ≤ b`, the complete bipartite graph $K_{2,b}$ has eternal domination number `b`. -/
theorem eternalDominationNumber_completeBipartiteGraph_two {b : ℕ} (hb : 2 ≤ b) :
    (completeBipartiteGraph (Fin 2) (Fin b)).eternalDominationNumber = b := by
  let G := completeBipartiteGraph (Fin 2) (Fin b)
  refine le_antisymm ((eternalDominationNumber_le_autonomousDominationNumber G).trans
    (autonomousDominationNumber_completeBipartiteGraph_two_le hb)) ?_
  let I : Finset (Fin 2 ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hI : G.IsIndepSet (I : Set (Fin 2 ⊕ Fin b)) := by
    intro x hx y hy _ hadj
    simp only [I, Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨_, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy; simp [G, completeBipartiteGraph_adj] at hadj
  simpa [I] using hI.card_le_eternalDominationNumber

/-- For `2 ≤ b`, the complete bipartite graph $K_{2,b}$ has autonomous domination number `b`. -/
theorem autonomousDominationNumber_completeBipartiteGraph_two {b : ℕ} (hb : 2 ≤ b) :
    autonomousDominationNumber (completeBipartiteGraph (Fin 2) (Fin b)) = b :=
  le_antisymm (autonomousDominationNumber_completeBipartiteGraph_two_le hb)
    ((eternalDominationNumber_completeBipartiteGraph_two hb).symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber _))

end CompleteBipartiteTwo

end Papers.arxiv_2109_06779
