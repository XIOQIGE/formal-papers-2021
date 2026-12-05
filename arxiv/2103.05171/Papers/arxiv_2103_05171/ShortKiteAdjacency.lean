module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05171.ShortKitePaths

/-!
# Short-Kite Kierstead-Path Adjacency Lemma

Formalization of the short-kite Kierstead-path adjacency theorem, its five-swap Kempe-chain
normalization, and a concrete joint non-vacuity witness for Yan Cao, Guantao Chen, and Songling
Shan, *An improvement to the vertex-splitting conjecture* (`arXiv:2103.05171v1`), proved under
standard Lean axioms.

Given a finite Class 2 simple graph `G`, a `6`-vertex short-kite `(a, b, c, u, x, y)` in `G`, and
a proper `G.maxDegree`-edge-coloring `φ` of `G.deleteEdges {s(a, b)}` admitting the two Kierstead
paths `[a, b, u, x]` and `[b, a, c, u, y]` with
`φ.missingColorSet x ∪ φ.missingColorSet y ⊆ φ.missingColorSet a ∪ φ.missingColorSet b`, at least
one of `x, y` has maximum degree `G.maxDegree`.

## Main declarations

- `Papers.arxiv_2103_05171.exists_shortKite_missingColorSet_x_eq`: five-swap Kempe reduction
  normalizing `φ.missingColorSet x` to `{o}` when `x` and `y` miss distinct colors.
- `Papers.arxiv_2103_05171.max_degree_eq_of_shortKite_kierstead`: main short-kite Kierstead-path
  maximum-degree theorem (`max (G.degree x) (G.degree y) = G.maxDegree`).
- `Papers.arxiv_2103_05171.witness_shortKite_kierstead_vertexSplit_top_fin_six`: concrete joint
  non-vacuity witness on `(⊤ : SimpleGraph (Fin 6)).vertexSplitGraph 0 {1} {2, 3, 4, 5}`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 3, Lemma 5 (``) and Section 4 (`LEM3`, lines
  677--970): `max_degree_eq_of_shortKite_kierstead`.
- Section 4, Claim 4 (lines 832--838): `exists_shortKite_missingColorSet_x_eq`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2103_05171
open SimpleGraph SimpleGraph.EdgeLabeling

/-! ### Private single-edge recoloring helpers -/

section RecolorHelpers
variable {V K : Type*}

private noncomputable def recolorEdge {H : SimpleGraph V} (ψ : H.EdgeLabeling K) (u v : V)
    (η : K) : H.EdgeLabeling K := by
  classical
  refine EdgeLabeling.mk (fun p q hpq ↦ if s(p, q) = s(u, v) then η else ψ.get p q hpq) ?_
  intro p q hpq; have hswap : s(q, p) = s(p, q) := Sym2.eq_swap
  by_cases h : s(p, q) = s(u, v)
  · simp [hswap, h]
  · simp only [hswap, h, ↓reduceIte]; exact EdgeLabeling.get_comm p q hpq.symm
private lemma recolorEdge_get_self {H : SimpleGraph V} (ψ : H.EdgeLabeling K) {u v : V}
    (huv : H.Adj u v) (η : K) : (recolorEdge ψ u v η).get u v huv = η := by
  classical change (if s(u, v) = s(u, v) then η else ψ.get u v huv) = η; simp
private lemma recolorEdge_get_of_ne {H : SimpleGraph V} (ψ : H.EdgeLabeling K) {u v p q : V}
    (hpq : H.Adj p q) (η : K) (hne : s(p, q) ≠ s(u, v)) :
    (recolorEdge ψ u v η).get p q hpq = ψ.get p q hpq := by
  classical change (if s(p, q) = s(u, v) then η else ψ.get p q hpq) = ψ.get p q hpq; simp [hne]

private lemma recolorEdge_isProper {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    (hψ : H.IsProperEdgeColoring ψ) {u v : V} {η : K}
    (hηu : η ∈ ψ.missingColorSet u) (hηv : η ∈ ψ.missingColorSet v) :
    H.IsProperEdgeColoring (recolorEdge ψ u v η) := by
  rw [isProperEdgeColoring_iff_forall_adj]; intro z w₁ w₂ h₁ h₂ hcol
  change (recolorEdge ψ u v η).get z w₁ h₁ = (recolorEdge ψ u v η).get z w₂ h₂ at hcol
  have h_one : ∀ {p q} (hp : H.Adj z p) (hq : H.Adj z q), s(z, p) = s(u, v) →
      s(z, q) ≠ s(u, v) → (recolorEdge ψ u v η).get z p hp = (recolorEdge ψ u v η).get z q hq →
      False := fun hp hq hep heq hc ↦ by
    have hηz : η ∈ ψ.missingColorSet z := by
      rcases Sym2.mem_iff.mp (hep ▸ Sym2.mem_mk_left z _) with rfl | rfl; exacts [hηu, hηv]
    have hcp : (recolorEdge ψ u v η).get z _ hp = η := by
      rcases Sym2.eq_iff.mp hep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact recolorEdge_get_self ψ hp η
      · rw [EdgeLabeling.get_comm, recolorEdge_get_self]
    rw [hcp, recolorEdge_get_of_ne ψ hq η heq] at hc
    exact mem_missingColorSet_iff.mp hηz (hc.symm ▸ ψ.mem_incidentColorSet_of_adj hq)
  by_cases he₁ : s(z, w₁) = s(u, v) <;> by_cases he₂ : s(z, w₂) = s(u, v)
  · exact (Sym2.eq_iff.mp (he₁.trans he₂.symm)).elim And.right
      fun ⟨_, hw⟩ ↦ False.elim (H.loopless.irrefl z (hw ▸ h₁))
  · exact False.elim (h_one h₁ h₂ he₁ he₂ hcol)
  · exact False.elim (h_one h₂ h₁ he₂ he₁ hcol.symm)
  · rw [recolorEdge_get_of_ne ψ h₁ η he₁, recolorEdge_get_of_ne ψ h₂ η he₂] at hcol
    exact isProperEdgeColoring_iff_forall_adj.mp hψ z w₁ w₂ h₁ h₂ hcol

private lemma recolorEdge_mem_missingColorSet_left {H : SimpleGraph V} {ψ : H.EdgeLabeling K}
    (hψ : H.IsProperEdgeColoring ψ) {u v : V} (huv : H.Adj u v) {η : K} :
    ψ.get u v huv ∈ (recolorEdge ψ u v η).missingColorSet u ↔ ψ.get u v huv ≠ η := by
  rw [mem_missingColorSet_iff, mem_incidentColorSet_iff]
  refine ⟨fun h h_eq ↦ h ⟨v, huv, (recolorEdge_get_self ψ huv η).trans h_eq.symm⟩, ?_⟩
  rintro hne ⟨w, huw, hcol⟩
  by_cases he : s(u, w) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨_, hwu⟩ | ⟨_, hwu⟩
    · subst hwu; rw [recolorEdge_get_self] at hcol; exact hne hcol.symm
    · exact H.loopless.irrefl u (hwu ▸ huw)
  · rw [recolorEdge_get_of_ne ψ huw η he] at hcol
    exact he ((isProperEdgeColoring_iff_forall_adj.mp hψ u w v huw huv hcol) ▸ rfl)
private lemma recolorEdge_missingColorSet_of_ne {H : SimpleGraph V} (ψ : H.EdgeLabeling K)
    {u v w : V} (η : K) (hwu : w ≠ u) (hwv : w ≠ v) :
    (recolorEdge ψ u v η).missingColorSet w = ψ.missingColorSet w := by
  have hne : ∀ z, s(w, z) ≠ s(u, v) := fun z heq ↦
    (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left w z)).elim hwu hwv
  ext c; simp only [mem_missingColorSet_iff, mem_incidentColorSet_iff]
  exact not_congr <| exists_congr fun z ↦ exists_congr fun hwz ↦ by
    rw [recolorEdge_get_of_ne ψ hwz η (hne z)]
private lemma recolorEdge_kempeGraph_eq_deleteEdges {H : SimpleGraph V} (ψ : H.EdgeLabeling K)
    {u v : V} {o γ η : K} (hoη : η ≠ o) (hγη : η ≠ γ) :
    (recolorEdge ψ u v η).kempeGraph o γ = (ψ.kempeGraph o γ).deleteEdges {s(u, v)} := by
  ext p q; simp only [kempeGraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨⟨hpq, hc⟩, hne⟩ ↦ ⟨hpq, by rwa [recolorEdge_get_of_ne ψ hpq η hne]⟩⟩
  rintro ⟨hpq, hc⟩
  have hne : s(p, q) ≠ s(u, v) := fun heq ↦ by
    have hpq_η : (recolorEdge ψ u v η).get p q hpq = η := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact recolorEdge_get_self ψ hpq η
      · rw [EdgeLabeling.get_comm, recolorEdge_get_self]
    exact (hpq_η ▸ hc).elim hoη hγη
  exact ⟨⟨hpq, by rwa [recolorEdge_get_of_ne ψ hpq η hne] at hc⟩, hne⟩

end RecolorHelpers

/-! ### Equal-color contradiction, five-swap normalization, and main theorem -/

section MainProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma case1_absurd (hc2 : G.IsClassTwo) {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o η : Fin G.maxDegree} (hmb : φ.missingColorSet b = {o}) (hmc : φ.missingColorSet c = ∅)
    (hmu : φ.missingColorSet u = ∅) (hmx : φ.missingColorSet x = {η})
    (hmy : φ.missingColorSet y = {η}) (huy_col : φ.get u y hH.adj_uy_del = o) : False := by
  obtain ⟨b', c', hH', φ₀, hux₀, huy₀, _, _, _, hφ₀, hK₀, _, hsub₀, hmb₀, _, hmu₀, hmx₀, hmy₀,
      huy₀_col, hnot_reach, _, _⟩ :=
    exists_shortKite_kempeSubchain_trichotomy hc2 hH hφ hK hKstar hsub
      hmb hmc hmu hmx hmy huy_col
  obtain ⟨_, _, hau, hax, _, _, hbu, hbx, _, _, _, _, hux, _, _⟩ := hH'.ne_six
  obtain ⟨_, hab_adj, hbu_adj, _, _, hux_adj, _⟩ := isShortKiteIn_iff.mp hH'
  obtain ⟨hδ_ma, _, hη_ma, ho_ne_δ, ho_ne_γ, ho_ne_η, hδ_ne_γ, hγ_ne_η, hδ_ne_η⟩ :=
    shortKite_colors_props hc2 hH' hφ₀ hK₀ hsub₀ hmb₀ hmx₀ hmy₀ huy₀_col
  set γ := φ₀.get u x hux₀; set δ := φ₀.get b' u hH'.adj_bu_del
  obtain ⟨hφ', _, _, _, hnot_ub', hnot_ux', _⟩ :=
    shortKite_areKempeLinked_shiftUncoloredEdge_bu hc2 hH' hφ₀ hmb₀ hmu₀ hmx₀ hmy₀
      huy₀_col hδ_ma hη_ma hδ_ne_η.symm
  let φ' := shiftUncoloredEdge hbu_adj hau φ₀
  have hmu' : φ'.missingColorSet u = {δ} := by
    rw [hφ₀.missingColorSet_shiftUncoloredEdge_right, hmu₀]; ext k; simp [δ]
  have hmb' := (missingColorSet_shiftUncoloredEdge_mid hab_adj hbu_adj hau φ₀).trans hmb₀
  have hmx' :=
    (missingColorSet_shiftUncoloredEdge_of_ne hbu_adj hau φ₀ hax.symm hbx.symm hux.symm).trans hmx₀
  have hux_bu := adj_deleteEdges_singleton_of_ne hux_adj hbx
  have hux'_col : φ'.get u x hux_bu = γ :=
    shiftUncoloredEdge_get_of_ne hbu_adj hau φ₀ hux_bu (deleteEdges_adj.mp hH'.adj_ux_del).2
  let ψ₁ := φ'.kempeSwap δ η u
  have hψ₁ : (G.deleteEdges {s(b', u)}).IsProperEdgeColoring ψ₁ := hφ'.kempeSwap
  have hη_u₁ : η ∈ ψ₁.missingColorSet u :=
    (missingColorSet_kempeSwap_singleton_left (.refl φ' δ η u) hmu') ▸ Set.mem_singleton η
  have hη_x₁ : η ∈ ψ₁.missingColorSet x :=
    ((φ'.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ux').trans hmx') ▸ Set.mem_singleton η
  have hux₁_col : ψ₁.get u x hux_bu = γ := by
    rw [φ'.kempeSwap_get_of_ne (hux'_col ▸ hδ_ne_γ.symm) (hux'_col ▸ hγ_ne_η), hux'_col]
  have hk₁_eq : ψ₁.kempeGraph o γ = φ₀.kempeGraph o γ :=
    (kempeGraph_kempeSwap_of_ne φ' u ho_ne_δ ho_ne_η hδ_ne_γ.symm hγ_ne_η).trans
      (kempeGraph_shiftUncoloredEdge_eq_of_ne hbu_adj hau φ₀ ho_ne_δ.symm hδ_ne_γ)
  let ψ₂ := recolorEdge ψ₁ u x η
  have hψ₂ := recolorEdge_isProper hψ₁ hη_u₁ hη_x₁
  have hγ_u₂ : γ ∈ ψ₂.missingColorSet u := by
    rw [← hux₁_col]
    exact (recolorEdge_mem_missingColorSet_left hψ₁ hux_bu).mpr (hux₁_col ▸ hγ_ne_η)
  have ho_b₂ : o ∈ ψ₂.missingColorSet b' := by
    rw [recolorEdge_missingColorSet_of_ne ψ₁ η hbu hbx,
      φ'.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ub', hmb']; exact Set.mem_singleton o
  have hnot_ub₂ : ¬ ψ₂.AreKempeLinked o γ u b' := by
    rw [areKempeLinked_iff, recolorEdge_kempeGraph_eq_deleteEdges ψ₁ ho_ne_η.symm hγ_ne_η.symm,
      hk₁_eq]; exact hnot_reach
  have ho_b₃ : o ∈ (ψ₂.kempeSwap o γ u).missingColorSet b' := by
    rwa [ψ₂.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ub₂]
  have ho_u₃ : o ∈ (ψ₂.kempeSwap o γ u).missingColorSet u := by
    classical
    rw [ψ₂.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl ψ₂ o γ u), Equiv.swap_apply_left]
    exact hγ_u₂
  exact (isClassTwo_iff_not_colorable_lineGraph.mp hc2)
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      (hψ₂.kempeSwap.exists_isProperEdgeColoring_of_mem_missingColorSet ho_b₃ ho_u₃))

private lemma claim4_swaps_one_to_three (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o τ γ : Fin G.maxDegree} (hτγ : τ ≠ γ) (hτo : τ ≠ o) (hmb : φ.missingColorSet b = {o})
    (hmx : φ.missingColorSet x = {τ}) (hmy : φ.missingColorSet y = {γ})
    {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y} (huy_col : φ.get u y huy_ab = o)
    (hlink_xu : φ.AreKempeLinked o τ x u) :
    let α := φ.get b u hH.adj_bu_del; let φ₁ := φ.kempeSwap o τ b
    let φ₂ := φ₁.kempeSwap α τ x; let φ₃ := φ₂.kempeSwap γ τ b
    (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₃ ∧
    φ.AreKempeLinked o τ a b ∧ ¬ φ₁.AreKempeLinked α τ x a ∧ φ₂.AreKempeLinked γ τ a b ∧
    φ₃.missingColorSet b = {γ} ∧ φ₃.missingColorSet x = {α} ∧ φ₃.missingColorSet y = {γ} ∧
    o ∈ φ₃.missingColorSet a ∧ τ ∈ φ.missingColorSet a ∧ α ≠ τ ∧
    φ₃.get b u hH.adj_bu_del = α ∧ φ₃.get u y huy_ab = o := by
  classical
  obtain ⟨hab, _, _, hax, hay, _, _, hbx, hby, _, _, _, _, _, _⟩ := hH.ne_six
  have hab_adj := (isShortKiteIn_iff.mp hH).2.1
  obtain ⟨hα_ma, _, hγ_ma, ho_ne_α, _, ho_ne_γ, _, _, hα_ne_γ⟩ :=
    shortKite_colors_props hc2 hH hφ hK hsub hmb hmx hmy huy_col
  set α := φ.get b u hH.adj_bu_del
  have ho_b : o ∈ φ.missingColorSet b := hmb ▸ Set.mem_singleton o
  have hτ_ma := (hsub (Or.inl (hmx ▸ Set.mem_singleton τ))).resolve_right
    fun h ↦ hτo (Set.mem_singleton_iff.mp (hmb ▸ h))
  have hlink_ab₀ := areKempeLinked_ab hc2 hab_adj hφ hτ_ma ho_b
  have hnot_bx₀ : ¬ φ.AreKempeLinked o τ b x := fun h ↦
    (hφ.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₀
      (Or.inr hτ_ma) (Or.inl ho_b) hax.symm hbx.symm
      (Or.inr (hmx ▸ Set.mem_singleton τ))).2 h.symm
  have hnot_bu₀ : ¬ φ.AreKempeLinked o τ b u := fun h ↦ hnot_bx₀ (h.trans hlink_xu.symm)
  have hnot_by₀ : ¬ φ.AreKempeLinked o τ b y := fun h ↦ hnot_bu₀
    (h.trans (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨huy_ab, Or.inl huy_col⟩).symm.reachable))
  have hα_ne_τ : α ≠ τ := fun heq ↦ hnot_bu₀
    (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨hH.adj_bu_del, Or.inr heq⟩).reachable)
  let φ₁ := φ.kempeSwap o τ b
  have hφ₁ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₁ := hφ.kempeSwap
  have hmb₁ := missingColorSet_kempeSwap_singleton_left (.refl φ o τ b) hmb
  have hmx₁ := (φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_bx₀).trans hmx
  have hmy₁ := (φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_by₀).trans hmy
  have hα_ma₁ := (φ.mem_missingColorSet_kempeSwap_of_ne b a ho_ne_α.symm hα_ne_τ).mpr hα_ma
  have hγ_ma₁ := (φ.mem_missingColorSet_kempeSwap_of_ne b a ho_ne_γ.symm hτγ.symm).mpr hγ_ma
  have hbu₁ : φ₁.get b u hH.adj_bu_del = α := by
    rw [EdgeLabeling.get_comm, φ.kempeSwap_get_of_not_areKempeLinked hnot_bu₀ hH.adj_bu_del.symm,
      EdgeLabeling.get_comm]
  have huy₁ := (φ.kempeSwap_get_of_not_areKempeLinked hnot_bu₀ huy_ab).trans huy_col
  let φ₂ := φ₁.kempeSwap α τ x
  have hφ₂ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₂ := hφ₁.kempeSwap
  have hlink_ab₁ := multifan_areKempeLinked hc2 hφ₁ (isMultifan_singleton_iff.mpr ⟨rfl, hab_adj⟩)
    hα_ma₁ (by simp) (hmb₁ ▸ Set.mem_singleton τ)
  obtain ⟨hnot_xa₁, hnot_xb₁⟩ :=
    hφ₁.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₁
      (Or.inl hα_ma₁) (Or.inr (hmb₁ ▸ Set.mem_singleton τ)) hax.symm hbx.symm
      (Or.inr (hmx₁ ▸ Set.mem_singleton τ))
  have hmb₂ := (φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xb₁).trans hmb₁
  have hmx₂ := missingColorSet_kempeSwap_singleton_right (.refl φ₁ α τ x) hmx₁
  have hmy₂ := missingColorSet_kempeSwap_singleton_ne (x := x) hα_ne_γ hτγ hmy₁
  have hma₂ := φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xa₁
  have hbu₂ : φ₂.get b u hH.adj_bu_del = α :=
    (φ₁.kempeSwap_get_of_not_areKempeLinked hnot_xb₁ hH.adj_bu_del).trans hbu₁
  have huy₂ : φ₂.get u y huy_ab = o :=
    (φ₁.kempeSwap_get_of_ne (huy₁ ▸ ho_ne_α) (huy₁ ▸ hτo.symm)).trans huy₁
  let φ₃ := φ₂.kempeSwap γ τ b
  have hlink_ab₂ := multifan_areKempeLinked hc2 hφ₂ (isMultifan_singleton_iff.mpr ⟨rfl, hab_adj⟩)
    (hma₂ ▸ hγ_ma₁) (by simp) (hmb₂ ▸ Set.mem_singleton τ)
  have hnot_by₂ : ¬ φ₂.AreKempeLinked γ τ b y := fun h ↦
    (hφ₂.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₂
      (Or.inl (hma₂ ▸ hγ_ma₁)) (Or.inr (hmb₂ ▸ Set.mem_singleton τ)) hay.symm hby.symm
      (Or.inl (hmy₂ ▸ Set.mem_singleton γ))).2 h.symm
  have ho_ma₃ : o ∈ φ₃.missingColorSet a := by
    rw [φ₂.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₂.symm,
      Equiv.swap_apply_of_ne_of_ne ho_ne_γ hτo.symm, hma₂,
      φ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₀.symm, Equiv.swap_apply_left]
    exact hτ_ma
  exact ⟨hφ₂.kempeSwap, hlink_ab₀, hnot_xa₁, hlink_ab₂,
    missingColorSet_kempeSwap_singleton_right (.refl φ₂ γ τ b) hmb₂,
    missingColorSet_kempeSwap_singleton_ne (x := b) hα_ne_γ.symm hα_ne_τ.symm hmx₂,
    (φ₂.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_by₂).trans hmy₂,
    ho_ma₃, hτ_ma, hα_ne_τ,
    (φ₂.kempeSwap_get_of_ne (hbu₂ ▸ hα_ne_γ) (hbu₂ ▸ hα_ne_τ)).trans hbu₂,
    (φ₂.kempeSwap_get_of_ne (huy₂ ▸ ho_ne_γ) (huy₂ ▸ hτo.symm)).trans huy₂⟩

private lemma claim4_five_swaps (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o τ γ : Fin G.maxDegree} (hτγ : τ ≠ γ) (hτo : τ ≠ o) (hmb : φ.missingColorSet b = {o})
    (hmc : φ.missingColorSet c = ∅) (hmu : φ.missingColorSet u = ∅)
    (hmx : φ.missingColorSet x = {τ}) (hmy : φ.missingColorSet y = {γ})
    {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y} (huy_col : φ.get u y huy_ab = o)
    (hlink_xu : φ.AreKempeLinked o τ x u) :
    ∃ ψ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree),
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring ψ ∧
      ψ.IsKiersteadPath G s(a, b) [a, b, u, x] ∧ ψ.IsKiersteadPath G s(a, b) [b, a, c, u, y] ∧
      ψ.missingColorSet x ∪ ψ.missingColorSet y ⊆ ψ.missingColorSet a ∪ ψ.missingColorSet b ∧
      ψ.missingColorSet b = {o} ∧ ψ.missingColorSet c = ∅ ∧ ψ.missingColorSet u = ∅ ∧
      ψ.missingColorSet x = {o} ∧ ψ.missingColorSet y = {γ} ∧ ψ.get u y huy_ab = o := by
  classical
  obtain ⟨hab, _, _, hax, hay, _, _, hbx, hby, _, _, _, _, _, _⟩ := hH.ne_six
  have hab_adj := (isShortKiteIn_iff.mp hH).2.1
  obtain ⟨hα_ma, _, hγ_ma, ho_ne_α, _, ho_ne_γ, _, _, hα_ne_γ⟩ :=
    shortKite_colors_props hc2 hH hφ hK hsub hmb hmx hmy huy_col
  obtain ⟨hφ₃, hlink_ab₀, hnot_xa₁, hlink_ab₂, hmb₃, hmx₃, hmy₃, ho_ma₃, hτ_ma, _, hbu₃, huy₃⟩ :=
    claim4_swaps_one_to_three hc2 hH hφ hK hsub hτγ hτo hmb hmx hmy huy_col hlink_xu
  set α := φ.get b u hH.adj_bu_del
  let φ₁ := φ.kempeSwap o τ b; let φ₂ := φ₁.kempeSwap α τ x; let φ₃ := φ₂.kempeSwap γ τ b
  have ho_b : o ∈ φ.missingColorSet b := hmb ▸ Set.mem_singleton o
  let φ₄ := φ₃.kempeSwap o γ b
  have hφ₄ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₄ := hφ₃.kempeSwap
  have hlink_ab₃ := multifan_areKempeLinked hc2 hφ₃ (isMultifan_singleton_iff.mpr ⟨rfl, hab_adj⟩)
    ho_ma₃ (by simp) (hmb₃ ▸ Set.mem_singleton γ)
  have hnot_by₃ : ¬ φ₃.AreKempeLinked o γ b y := fun h ↦
    (hφ₃.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₃
      (Or.inl ho_ma₃) (Or.inr (hmb₃ ▸ Set.mem_singleton γ)) hay.symm hby.symm
      (Or.inr (hmy₃ ▸ Set.mem_singleton γ))).2 h.symm
  have hnot_bu₃ : ¬ φ₃.AreKempeLinked o γ b u := fun h ↦ hnot_by₃
    (h.trans (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨huy_ab, Or.inl huy₃⟩).reachable))
  have hmb₄ := missingColorSet_kempeSwap_singleton_right (.refl φ₃ o γ b) hmb₃
  have hmx₄ := missingColorSet_kempeSwap_singleton_ne (x := b) ho_ne_α hα_ne_γ.symm hmx₃
  have hmy₄ := (φ₃.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_by₃).trans hmy₃
  have hbu₄ : φ₄.get b u hH.adj_bu_del = α :=
    (φ₃.kempeSwap_get_of_ne (hbu₃ ▸ ho_ne_α.symm) (hbu₃ ▸ hα_ne_γ)).trans hbu₃
  have huy₄ : φ₄.get u y huy_ab = o :=
    (φ₃.kempeSwap_get_of_not_areKempeLinked hnot_bu₃ huy_ab).trans huy₃
  have hma₄ : φ₄.missingColorSet a = φ.missingColorSet a := by
    ext k; rw [φ₃.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₃.symm,
      φ₂.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₂.symm,
      φ₁.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xa₁,
      φ.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₀.symm]
    by_cases hko : k = o
    · subst hko; rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hkγ : k = γ
      · subst hkγ; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ho_ne_γ hτo.symm,
          Equiv.swap_apply_left]; exact iff_of_true hτ_ma hγ_ma
      · by_cases hkτ : k = τ
        · subst hkτ; rw [Equiv.swap_apply_of_ne_of_ne hko hkγ, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne ho_ne_γ.symm hτγ.symm]; exact iff_of_true hγ_ma hτ_ma
        · rw [Equiv.swap_apply_of_ne_of_ne hko hkγ, Equiv.swap_apply_of_ne_of_ne hkγ hkτ,
            Equiv.swap_apply_of_ne_of_ne hko hkτ]
  let ψ := φ₄.kempeSwap o α x
  have hlink_ab₄ := areKempeLinked_ab hc2 hab_adj hφ₄ (hma₄ ▸ hα_ma) (hmb₄ ▸ Set.mem_singleton o)
  obtain ⟨hnot_xa₄, hnot_xb₄⟩ :=
    hφ₄.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₄
      (Or.inr (hma₄ ▸ hα_ma)) (Or.inl (hmb₄ ▸ Set.mem_singleton o)) hax.symm hbx.symm
      (Or.inr (hmx₄ ▸ Set.mem_singleton α))
  have hnot_xu₄ : ¬ φ₄.AreKempeLinked o α x u := fun h ↦ hnot_xb₄ (h.trans
    (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨hH.adj_bu_del, Or.inr hbu₄⟩).symm.reachable))
  have hma₅ := (φ₄.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xa₄).trans hma₄
  have hmb₅ := (φ₄.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xb₄).trans hmb₄
  have hmx₅ := missingColorSet_kempeSwap_singleton_right (.refl φ₄ o α x) hmx₄
  have hmy₅ := missingColorSet_kempeSwap_singleton_ne (x := x) ho_ne_γ hα_ne_γ hmy₄
  have h_empty : ∀ {v : V}, φ.missingColorSet v = ∅ → ψ.missingColorSet v = ∅ := fun hv ↦
    missingColorSet_kempeSwap_empty o α x (missingColorSet_kempeSwap_empty o γ b
      (missingColorSet_kempeSwap_empty γ τ b (missingColorSet_kempeSwap_empty α τ x
        (missingColorSet_kempeSwap_empty o τ b hv))))
  let S := φ.missingColorSet a ∪ φ.missingColorSet b
  have h_mem_S : ∀ {p q : V} (hpq : (G.deleteEdges {s(a, b)}).Adj p q),
      φ.get p q hpq ∈ S → ψ.get p q hpq ∈ S := fun hpq hm ↦
    mem_set_kempeSwap_of_mem_both hpq (Or.inr ho_b) (Or.inl hα_ma) <|
    mem_set_kempeSwap_of_mem_both hpq (Or.inr ho_b) (Or.inl hγ_ma) <|
    mem_set_kempeSwap_of_mem_both hpq (Or.inl hγ_ma) (Or.inl hτ_ma) <|
    mem_set_kempeSwap_of_mem_both hpq (Or.inl hα_ma) (Or.inl hτ_ma) <|
    mem_set_kempeSwap_of_mem_both hpq (Or.inr ho_b) (Or.inl hτ_ma) hm
  obtain ⟨_, hnod4, ha0, ha1, ha2, ⟨hbu_d, _⟩, ⟨hux_d, hmux⟩⟩ := isKiersteadPath_quad_iff.mp hK
  have hbu₅ := (φ₄.kempeSwap_get_of_not_areKempeLinked hnot_xb₄ hbu_d).trans hbu₄
  have huy₅ := (φ₄.kempeSwap_get_of_not_areKempeLinked hnot_xu₄ huy_ab).trans huy₄
  obtain ⟨he5, hnod5, hb0, hb1, hb2, hb3, ⟨hac_d, hmac⟩, ⟨hcu_d, hmcu⟩, ⟨huy_d, _⟩⟩ :=
    isKiersteadPath_quint_iff.mp hKstar
  have hac₅ : ψ.get a c hac_d = o := by
    rw [φ₄.kempeSwap_get_of_not_areKempeLinked hnot_xa₄ hac_d,
      φ₃.kempeSwap_get_of_areKempeLinked hlink_ab₃.symm hac_d,
      φ₂.kempeSwap_get_of_areKempeLinked hlink_ab₂.symm hac_d,
      φ₁.kempeSwap_get_of_not_areKempeLinked hnot_xa₁ hac_d,
      φ.kempeSwap_get_of_areKempeLinked hlink_ab₀.symm hac_d,
      (show φ.get a c hac_d = o from Set.mem_singleton_iff.mp (hmb ▸ hmac)),
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hsub₅ : ψ.missingColorSet x ∪ ψ.missingColorSet y ⊆
      ψ.missingColorSet a ∪ ψ.missingColorSet b := by
    rw [hmx₅, hmy₅, hma₅, hmb₅]
    exact Set.union_subset (Set.singleton_subset_iff.mpr (Or.inr (Set.mem_singleton o)))
      (Set.singleton_subset_iff.mpr (Or.inl hγ_ma))
  exact ⟨ψ, hφ₄.kempeSwap,
    isKiersteadPath_quad_iff.mpr ⟨rfl, hnod4, ha0, ha1, ha2,
      ⟨hbu_d, by rw [hbu₅, hma₅]; exact hα_ma⟩,
      ⟨hux_d, by rw [hma₅, hmb₅, ← hmb]; exact h_mem_S hux_d hmux⟩⟩,
    isKiersteadPath_quint_iff.mpr ⟨he5, hnod5, hb0, hb1, hb2, hb3,
      ⟨hac_d, by rw [hac₅, hmb₅]; exact Set.mem_singleton o⟩,
      ⟨hcu_d, by rw [hmb₅, hma₅, ← hmb, Set.union_comm]; exact h_mem_S hcu_d hmcu.symm⟩,
      ⟨huy_d, Or.inl (Or.inl (by
        change ψ.get u y huy_ab ∈ _; rw [huy₅, hmb₅]; exact Set.mem_singleton o))⟩⟩,
    hsub₅, hmb₅, h_empty hmc, h_empty hmu, hmx₅, hmy₅, huy₅⟩

/-- **Five-swap Kempe normalization of `missingColorSet x`.** In a finite Class 2 simple graph `G`
containing a short-kite `(a, b, c, u, x, y)`, if `φ` is a proper `G.maxDegree`-edge-coloring of
`G.deleteEdges {s(a, b)}` admitting Kierstead paths `[a, b, u, x]` and `[b, a, c, u, y]` with
`φ.missingColorSet b = {o}`, `φ.missingColorSet c = ∅`, `φ.missingColorSet u = ∅`,
`φ.missingColorSet x = {τ}`, `φ.missingColorSet y = {γ}` (`τ ≠ γ`), and `φ(u, y) = o`, then there
exists a proper `G.maxDegree`-edge-coloring `ψ` of `G.deleteEdges {s(a, b)}` preserving all
hypotheses and satisfying `ψ.missingColorSet x = {o}`. -/
theorem exists_shortKite_missingColorSet_x_eq
    (hc2 : G.IsClassTwo) {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o τ γ : Fin G.maxDegree} (hτγ : τ ≠ γ) (hmb : φ.missingColorSet b = {o})
    (hmc : φ.missingColorSet c = ∅) (hmu : φ.missingColorSet u = ∅)
    (hmx : φ.missingColorSet x = {τ}) (hmy : φ.missingColorSet y = {γ})
    {huy_ab : (G.deleteEdges {s(a, b)}).Adj u y} (huy_col : φ.get u y huy_ab = o) :
    ∃ ψ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree),
      (G.deleteEdges {s(a, b)}).IsProperEdgeColoring ψ ∧
      ψ.IsKiersteadPath G s(a, b) [a, b, u, x] ∧ ψ.IsKiersteadPath G s(a, b) [b, a, c, u, y] ∧
      ψ.missingColorSet x ∪ ψ.missingColorSet y ⊆ ψ.missingColorSet a ∪ ψ.missingColorSet b ∧
      ψ.missingColorSet b = {o} ∧ ψ.missingColorSet c = ∅ ∧ ψ.missingColorSet u = ∅ ∧
      ψ.missingColorSet x = {o} ∧ ψ.missingColorSet y = {γ} ∧ ψ.get u y huy_ab = o := by
  by_cases hτo : τ = o
  · exact ⟨φ, hφ, hK, hKstar, hsub, hmb, hmc, hmu, hτo ▸ hmx, hmy, huy_col⟩
  · by_cases hlink_xu : φ.AreKempeLinked o τ x u
    · exact claim4_five_swaps hc2 hH hφ hK hKstar hsub hτγ hτo hmb hmc hmu hmx hmy huy_col hlink_xu
    · obtain ⟨_, _, _, hax, _, _, _, hbx, _, _, _, _, _, _, _⟩ := hH.ne_six
      have hτ_ma := (hsub (Or.inl (hmx ▸ Set.mem_singleton τ))).resolve_right
        fun h ↦ hτo (Set.mem_singleton_iff.mp (hmb ▸ h))
      have hnot_xy : ¬ φ.AreKempeLinked o τ x y := fun h ↦ hlink_xu (h.trans
        (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨huy_ab, Or.inl huy_col⟩).symm.reachable))
      obtain ⟨hψ, hK', hKstar', hsub', _, hmb', hmc', hmu'⟩ :=
        shortKite_swap_outside_ab_preserves hc2 hH hax.symm hbx.symm hφ hK hKstar hsub
          hmb hmc hmu hτ_ma (Or.inr (hmx ▸ Set.mem_singleton τ))
      exact ⟨φ.kempeSwap o τ x, hψ, hK', hKstar', hsub', hmb', hmc', hmu',
        missingColorSet_kempeSwap_singleton_right (.refl φ o τ x) hmx,
        (φ.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_xy).trans hmy,
        (φ.kempeSwap_get_of_not_areKempeLinked hlink_xu huy_ab).trans huy_col⟩

private lemma multifan_ux_swap_at_a (hc2 : G.IsClassTwo) {a b u x y : V}
    (hau : a ≠ u) (hax : a ≠ x) (hay : a ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (hux_adj : G.Adj u x) (huy_adj : G.Adj u y)
    {ω : (G.deleteEdges {s(u, x)}).EdgeLabeling (Fin G.maxDegree)}
    (hω : (G.deleteEdges {s(u, x)}).IsProperEdgeColoring ω)
    (hF : ω.IsMultifan G s(u, x) u [x, y])
    {o α β γ μ : Fin G.maxDegree}
    (ho_ne_α : o ≠ α) (ho_ne_γ : o ≠ γ) (hα_ne_β : α ≠ β) (hα_ne_γ : α ≠ γ) (hβ_ne_γ : β ≠ γ)
    (hmu : ω.missingColorSet u = {α}) (hmx : ω.missingColorSet x = {β, o})
    (hmy : ω.missingColorSet y = {γ}) (hμ : μ = β ∨ μ = o ∨ μ = γ)
    (ha_miss : α ∈ ω.missingColorSet a ∨ μ ∈ ω.missingColorSet a)
    {huy_ux : (G.deleteEdges {s(u, x)}).Adj u y} (huy_col : ω.get u y huy_ux = o)
    {hbu_ux : (G.deleteEdges {s(u, x)}).Adj b u} (hbu_col : ω.get b u hbu_ux = β) :
    let ω' := ω.kempeSwap α μ a
    (G.deleteEdges {s(u, x)}).IsProperEdgeColoring ω' ∧ ω'.IsMultifan G s(u, x) u [x, y] ∧
    ω'.missingColorSet u = {α} ∧ ω'.missingColorSet x = {β, o} ∧ ω'.missingColorSet y = {γ} ∧
    ω'.get u y huy_ux = o ∧ ω'.get b u hbu_ux = β := by
  have hαu : α ∈ ω.missingColorSet u := hmu ▸ Set.mem_singleton α
  have hex : ∃ w ∈ ([x, y] : List V), a ≠ w ∧ u ≠ w ∧ μ ∈ ω.missingColorSet w ∧
      (ω.kempeSwap α μ a).missingColorSet x = {β, o} ∧
      (ω.kempeSwap α μ a).missingColorSet y = {γ} := by
    rcases hμ with hμ | hμ | hμ <;> subst μ
    · have hβx : β ∈ ω.missingColorSet x := hmx ▸ Set.mem_insert β {o}
      have hlink := multifan_areKempeLinked (w := x) hc2 hω hF hαu (by simp) hβx
      obtain ⟨_, hnot_ax⟩ := hω.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
        hux hlink (Or.inl hαu) (Or.inr hβx) hau hax ha_miss
      exact ⟨x, by simp, hax, hux, hβx,
        (ω.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ax).trans hmx,
        missingColorSet_kempeSwap_singleton_ne hα_ne_γ hβ_ne_γ hmy⟩
    · have hox : o ∈ ω.missingColorSet x := hmx ▸ Set.mem_insert_of_mem β (Set.mem_singleton o)
      have hlink := multifan_areKempeLinked (w := x) hc2 hω hF hαu (by simp) hox
      obtain ⟨_, hnot_ax⟩ := hω.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
        hux hlink (Or.inl hαu) (Or.inr hox) hau hax ha_miss
      exact ⟨x, by simp, hax, hux, hox,
        (ω.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ax).trans hmx,
        missingColorSet_kempeSwap_singleton_ne hα_ne_γ ho_ne_γ hmy⟩
    · have hγy : γ ∈ ω.missingColorSet y := hmy ▸ Set.mem_singleton γ
      have hlink := multifan_areKempeLinked (w := y) hc2 hω hF hαu (by simp) hγy
      obtain ⟨_, hnot_ay⟩ := hω.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet
        huy hlink (Or.inl hαu) (Or.inr hγy) hau hay ha_miss
      exact ⟨y, by simp, hay, huy, hγy,
        (missingColorSet_kempeSwap_eq_of_notMem (by rw [hmx]; simp [hα_ne_β, ho_ne_α.symm])
          (by rw [hmx]; simp [hβ_ne_γ.symm, ho_ne_γ.symm])).trans hmx,
        (ω.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_ay).trans hmy⟩
  obtain ⟨w, hw_mem, haw, huw, hμw, hmx', hmy'⟩ := hex
  obtain ⟨hnot_au, _⟩ := hω.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet huw
    (multifan_areKempeLinked hc2 hω hF hαu hw_mem hμw) (Or.inl hαu) (Or.inr hμw) hau haw ha_miss
  have huy' := (ω.kempeSwap_get_of_not_areKempeLinked hnot_au huy_ux).trans huy_col
  have hbu' : (ω.kempeSwap α μ a).get b u hbu_ux = β := by
    rw [EdgeLabeling.get_comm, ω.kempeSwap_get_of_not_areKempeLinked hnot_au hbu_ux.symm,
      EdgeLabeling.get_comm, hbu_col]
  exact ⟨hω.kempeSwap, isMultifan_pair_iff.mpr ⟨rfl, hxy, hux_adj, huy_adj, huy_ux,
      by rw [huy', hmx']; exact Set.mem_insert_of_mem β (Set.mem_singleton o)⟩,
    (ω.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_au).trans hmu, hmx', hmy', huy', hbu'⟩

private lemma case2_double_shift (hc2 : G.IsClassTwo) {a b c u x y : V}
    (hH : IsShortKiteIn G a b c u x y)
    {φ₀ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ₀ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ₀)
    (hK₀ : φ₀.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hsub₀ : φ₀.missingColorSet x ∪ φ₀.missingColorSet y ⊆
      φ₀.missingColorSet a ∪ φ₀.missingColorSet b)
    {o γ : Fin G.maxDegree} (hmb₀ : φ₀.missingColorSet b = {o}) (hmu₀ : φ₀.missingColorSet u = ∅)
    (hmx₀ : φ₀.missingColorSet x = {o}) (hmy₀ : φ₀.missingColorSet y = {γ})
    (huy₀_col : φ₀.get u y hH.adj_uy_del = o) :
    ∃ (ω : (G.deleteEdges {s(u, x)}).EdgeLabeling (Fin G.maxDegree)) (α β : Fin G.maxDegree)
      (huy_ux : (G.deleteEdges {s(u, x)}).Adj u y) (hbu_ux : (G.deleteEdges {s(u, x)}).Adj b u)
      (hab_ux : (G.deleteEdges {s(u, x)}).Adj a b),
      (G.deleteEdges {s(u, x)}).IsProperEdgeColoring ω ∧ ω.IsMultifan G s(u, x) u [x, y] ∧
      ω.missingColorSet u = {α} ∧ ω.missingColorSet x = {β, o} ∧ ω.missingColorSet y = {γ} ∧
      o ∈ ω.missingColorSet a ∧ γ ∈ ω.missingColorSet a ∧
      o ≠ α ∧ o ≠ β ∧ o ≠ γ ∧ α ≠ β ∧ α ≠ γ ∧ β ≠ γ ∧
      ω.get u y huy_ux = o ∧ ω.get b u hbu_ux = β ∧ ω.get a b hab_ux = α := by
  classical
  obtain ⟨hab, _, hau, hax, hay, _, _, hbx, hby, _, _, _, hux, huy, hxy⟩ := hH.ne_six
  obtain ⟨_, hab_adj, hbu_adj, _, _, hux_adj, huy_adj⟩ := isShortKiteIn_iff.mp hH
  obtain ⟨hα_ma₀, hβ_ma₀, hγ_ma₀, ho_ne_α, ho_ne_β, ho_ne_γ, hα_ne_β, _, hα_ne_γ⟩ :=
    shortKite_colors_props hc2 hH hφ₀ hK₀ hsub₀ hmb₀ hmx₀ hmy₀ huy₀_col
  set α := φ₀.get b u hH.adj_bu_del; set β := φ₀.get u x hH.adj_ux_del
  have ho_b₀ : o ∈ φ₀.missingColorSet b := hmb₀ ▸ Set.mem_singleton o
  have hlink_ab₀ := areKempeLinked_ab hc2 hab_adj hφ₀ hβ_ma₀ ho_b₀
  have hnot_bx₀ : ¬ φ₀.AreKempeLinked o β b x := fun h ↦
    (hφ₀.not_areKempeLinked_of_areKempeLinked_of_mem_missingColorSet hab hlink_ab₀
      (Or.inr hβ_ma₀) (Or.inl ho_b₀) hax.symm hbx.symm
      (Or.inl (hmx₀ ▸ Set.mem_singleton o))).2 h.symm
  have hnot_bu₀ : ¬ φ₀.AreKempeLinked o β b u := fun h ↦ hnot_bx₀
    (h.trans (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨hH.adj_ux_del, Or.inr rfl⟩).reachable))
  have hnot_by₀ : ¬ φ₀.AreKempeLinked o β b y := fun h ↦ hnot_bu₀ (h.trans
    (areKempeLinked_iff.mpr (kempeGraph_adj.mpr ⟨hH.adj_uy_del, Or.inl huy₀_col⟩).symm.reachable))
  let ψ₀ := φ₀.kempeSwap o β b
  have hα_ma_ψ := (φ₀.mem_missingColorSet_kempeSwap_of_ne b a ho_ne_α.symm hα_ne_β).mpr hα_ma₀
  have ho_ma_ψ : o ∈ ψ₀.missingColorSet a := by
    rw [φ₀.mem_missingColorSet_kempeSwap_of_areKempeLinked hlink_ab₀.symm, Equiv.swap_apply_left]
    exact hβ_ma₀
  have hmb_ψ := missingColorSet_kempeSwap_singleton_left (.refl φ₀ o β b) hmb₀
  have hmu_ψ := missingColorSet_kempeSwap_empty o β b hmu₀
  have hmx_ψ := (φ₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_bx₀).trans hmx₀
  have hmy_ψ := (φ₀.missingColorSet_kempeSwap_of_not_areKempeLinked hnot_by₀).trans hmy₀
  have hbu_ψ : ψ₀.get b u hH.adj_bu_del = α := by
    rw [EdgeLabeling.get_comm, φ₀.kempeSwap_get_of_not_areKempeLinked hnot_bu₀ hH.adj_bu_del.symm,
      EdgeLabeling.get_comm]
  have hux_ψ := φ₀.kempeSwap_get_of_not_areKempeLinked hnot_bu₀ hH.adj_ux_del
  have huy_ψ := (φ₀.kempeSwap_get_of_not_areKempeLinked hnot_bu₀ hH.adj_uy_del).trans huy₀_col
  let ω' := shiftUncoloredEdge hbu_adj hau ψ₀
  have hψ₀ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring ψ₀ := hφ₀.kempeSwap
  have hω' : (G.deleteEdges {s(b, u)}).IsProperEdgeColoring ω' :=
    hψ₀.shiftUncoloredEdge (hbu_ψ.symm ▸ hα_ma_ψ)
  have hux_bu := adj_deleteEdges_singleton_of_ne hux_adj hbx
  have hux_ω' :=
    (shiftUncoloredEdge_get_of_ne hbu_adj hau ψ₀ hux_bu (deleteEdges_adj.mp hH.adj_ux_del).2).trans
      hux_ψ
  have hmb_ω' := (missingColorSet_shiftUncoloredEdge_mid hab_adj hbu_adj hau ψ₀).trans hmb_ψ
  let ω := shiftUncoloredEdge hux_adj hbx ω'
  have hω : (G.deleteEdges {s(u, x)}).IsProperEdgeColoring ω :=
    hω'.shiftUncoloredEdge (hux_ω'.symm ▸ (hmb_ω' ▸ Set.mem_singleton β))
  have hmu_ω : ω.missingColorSet u = {α} := by
    rw [missingColorSet_shiftUncoloredEdge_mid hbu_adj hux_adj hbx ω',
      hψ₀.missingColorSet_shiftUncoloredEdge_right, hbu_ψ, hmu_ψ]; ext k; simp [α]
  have hmx_ω : ω.missingColorSet x = {β, o} := by
    rw [hω'.missingColorSet_shiftUncoloredEdge_right, hux_ω',
      missingColorSet_shiftUncoloredEdge_of_ne hbu_adj hau ψ₀ hax.symm hbx.symm hux.symm, hmx_ψ]
  have hmy_ω : ω.missingColorSet y = {γ} := by
    rw [missingColorSet_shiftUncoloredEdge_of_ne hux_adj hbx ω' hby.symm huy.symm hxy.symm,
      missingColorSet_shiftUncoloredEdge_of_ne hbu_adj hau ψ₀ hay.symm hby.symm huy.symm, hmy_ψ]
  have huy_ux := (adj_deleteEdges_singleton_left_of_ne huy_adj.symm hxy.symm).symm
  have huy_ω : ω.get u y huy_ux = o := by
    have huy_bu := adj_deleteEdges_singleton_of_ne huy_adj hby
    rw [shiftUncoloredEdge_get_of_ne hux_adj hbx ω' huy_ux (deleteEdges_adj.mp huy_bu).2,
      shiftUncoloredEdge_get_of_ne hbu_adj hau ψ₀ huy_bu (deleteEdges_adj.mp hH.adj_uy_del).2,
      huy_ψ]
  have hbu_ux := adj_deleteEdges_singleton_left_of_ne hbu_adj hbx
  have hbu_ω := (shiftUncoloredEdge_get_ab hux_adj hbx ω' hbu_ux).trans hux_ω'
  have hab_ux := adj_deleteEdges_of_notMem hab_adj hau hax
  have hab_ω : ω.get a b hab_ux = α := by
    have hab_bu := adj_deleteEdges_singleton_left_of_ne hab_adj hau
    rw [shiftUncoloredEdge_get_of_ne hux_adj hbx ω' hab_ux (deleteEdges_adj.mp hab_bu).2,
      shiftUncoloredEdge_get_ab hbu_adj hau ψ₀ hab_bu, hbu_ψ]
  have hF : ω.IsMultifan G s(u, x) u [x, y] :=
    isMultifan_pair_iff.mpr ⟨rfl, hxy, hux_adj, huy_adj, huy_ux,
      by rw [huy_ω, hmx_ω]; exact Set.mem_insert_of_mem β (Set.mem_singleton o)⟩
  have hβ_ne_γ : β ≠ γ := fun heq ↦ Set.disjoint_left.mp
    ((hF.isElementary hc2 hω) (by simp) (by simp) hxy)
    (hmx_ω ▸ Set.mem_insert β {o}) (heq ▸ (hmy_ω ▸ Set.mem_singleton γ))
  have hma_ω_eq : ω.missingColorSet a = ψ₀.missingColorSet a \ {α} := by
    rw [missingColorSet_shiftUncoloredEdge_of_ne hux_adj hbx ω' hab hau hax,
      missingColorSet_shiftUncoloredEdge_left hab_adj hbu_adj hau ψ₀, hbu_ψ]
  exact ⟨ω, α, β, huy_ux, hbu_ux, hab_ux, hω, hF, hmu_ω, hmx_ω, hmy_ω,
    hma_ω_eq ▸ ⟨ho_ma_ψ, ho_ne_α⟩,
    hma_ω_eq ▸ ⟨(φ₀.mem_missingColorSet_kempeSwap_of_ne b a ho_ne_γ.symm hβ_ne_γ.symm).mpr hγ_ma₀,
      hα_ne_γ.symm⟩,
    ho_ne_α, ho_ne_β, ho_ne_γ, hα_ne_β, hα_ne_γ, hβ_ne_γ, huy_ω, hbu_ω, hab_ω⟩

private lemma case2_absurd (hc2 : G.IsClassTwo) {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b)
    {o τ γ : Fin G.maxDegree} (hτγ : τ ≠ γ) (hmb : φ.missingColorSet b = {o})
    (hmc : φ.missingColorSet c = ∅) (hmu : φ.missingColorSet u = ∅)
    (hmx : φ.missingColorSet x = {τ}) (hmy : φ.missingColorSet y = {γ})
    (huy_col : φ.get u y hH.adj_uy_del = o) : False := by
  classical
  obtain ⟨φ₀, hφ₀, hK₀, _, hsub₀, hmb₀, _, hmu₀, hmx₀, hmy₀, huy₀_col⟩ :=
    exists_shortKite_missingColorSet_x_eq hc2 hH hφ hK hKstar hsub hτγ hmb hmc hmu hmx hmy huy_col
  obtain ⟨ω, α, β, huy_ux, hbu_ux, hab_ux, hω, hF, hmu_ω, hmx_ω, hmy_ω, ho_ma_ω, hγ_ma_ω,
    ho_ne_α, ho_ne_β, ho_ne_γ, hα_ne_β, hα_ne_γ, hβ_ne_γ, huy_ω, hbu_ω, hab_ω⟩ :=
    case2_double_shift hc2 hH hφ₀ hK₀ hsub₀ hmb₀ hmu₀ hmx₀ hmy₀ huy₀_col
  obtain ⟨_, _, hau, hax, hay, _, _, hbx, _, _, _, _, hux, huy, hxy⟩ := hH.ne_six
  obtain ⟨_, _, _, _, _, hux_adj, huy_adj⟩ := isShortKiteIn_iff.mp hH
  obtain ⟨hω₁, hF₁, hmu₁, hmx₁, hmy₁, huy₁, hbu₁⟩ :=
    multifan_ux_swap_at_a hc2 hau hax hay hux huy hxy hux_adj huy_adj hω hF
      ho_ne_α ho_ne_γ hα_ne_β hα_ne_γ hβ_ne_γ hmu_ω hmx_ω hmy_ω (Or.inr (Or.inr rfl))
      (Or.inr hγ_ma_ω) huy_ω hbu_ω
  let ω₁ := ω.kempeSwap α γ a
  have hα_ma₁ : α ∈ ω₁.missingColorSet a := by
    rw [ω.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl ω α γ a), Equiv.swap_apply_left]
    exact hγ_ma_ω
  have ho_ma₁ := (ω.mem_missingColorSet_kempeSwap_of_ne a a ho_ne_α ho_ne_γ).mpr ho_ma_ω
  have hab₁ : ω₁.get a b hab_ux = γ := by
    rw [ω.kempeSwap_get_of_areKempeLinked (.refl ω α γ a) hab_ux, hab_ω, Equiv.swap_apply_left]
  obtain ⟨hω₂, hF₂, hmu₂, hmx₂, hmy₂, huy₂, hbu₂⟩ :=
    multifan_ux_swap_at_a hc2 hau hax hay hux huy hxy hux_adj huy_adj hω₁ hF₁
      ho_ne_α ho_ne_γ hα_ne_β hα_ne_γ hβ_ne_γ hmu₁ hmx₁ hmy₁ (Or.inl rfl)
      (Or.inl hα_ma₁) huy₁ hbu₁
  let ω₂ := ω₁.kempeSwap α β a
  have hβ_ma₂ : β ∈ ω₂.missingColorSet a := by
    rw [ω₁.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl ω₁ α β a), Equiv.swap_apply_right]
    exact hα_ma₁
  have ho_ma₂ := (ω₁.mem_missingColorSet_kempeSwap_of_ne a a ho_ne_α ho_ne_β).mpr ho_ma₁
  have hab₂ : ω₂.get a b hab_ux = γ :=
    (ω₁.kempeSwap_get_of_ne (hab₁ ▸ hα_ne_γ.symm) (hab₁ ▸ hβ_ne_γ.symm)).trans hab₁
  obtain ⟨hω₃, hF₃, hmu₃, hmx₃, hmy₃, huy₃, hbu₃⟩ :=
    multifan_ux_swap_at_a hc2 hau hax hay hux huy hxy hux_adj huy_adj hω₂ hF₂
      ho_ne_α ho_ne_γ hα_ne_β hα_ne_γ hβ_ne_γ hmu₂ hmx₂ hmy₂ (Or.inr (Or.inl rfl))
      (Or.inr ho_ma₂) huy₂ hbu₂
  let ω₃ := ω₂.kempeSwap α o a
  have hα_ma₃ : α ∈ ω₃.missingColorSet a := by
    rw [ω₂.mem_missingColorSet_kempeSwap_of_areKempeLinked (.refl ω₂ α o a), Equiv.swap_apply_left]
    exact ho_ma₂
  have hβ_ma₃ := (ω₂.mem_missingColorSet_kempeSwap_of_ne a a hα_ne_β.symm ho_ne_β.symm).mpr hβ_ma₂
  have hab₃ : ω₃.get a b hab_ux = γ :=
    (ω₂.kempeSwap_get_of_ne (hab₂ ▸ hα_ne_γ.symm) (hab₂ ▸ ho_ne_γ.symm)).trans hab₂
  obtain ⟨hω₄, hF₄, hmu₄, hmx₄, _, _, hbu₄⟩ :=
    multifan_ux_swap_at_a hc2 hau hax hay hux huy hxy hux_adj huy_adj hω₃ hF₃
      ho_ne_α ho_ne_γ hα_ne_β hα_ne_γ hβ_ne_γ hmu₃ hmx₃ hmy₃ (Or.inr (Or.inr rfl))
      (Or.inl hα_ma₃) huy₃ hbu₃
  let ω₄ := ω₃.kempeSwap α γ a
  have hβ_ma₄ := (ω₃.mem_missingColorSet_kempeSwap_of_ne a a hα_ne_β.symm hβ_ne_γ).mpr hβ_ma₃
  have hab₄ : ω₄.get b a hab_ux.symm = α := by
    rw [EdgeLabeling.get_comm, ω₃.kempeSwap_get_of_areKempeLinked (.refl ω₃ α γ a) hab_ux, hab₃,
      Equiv.swap_apply_right]
  have hub₄ := (EdgeLabeling.get_comm b u hbu_ux.symm).trans hbu₄
  have hlink_ux₄ := multifan_areKempeLinked hc2 hω₄ hF₄ (hmu₄ ▸ Set.mem_singleton α) (by simp)
    (hmx₄ ▸ Set.mem_insert β {o})
  rcases (hω₄.areKempeLinked_iff_eq_or_eq_or_eq hbu_ux.symm hab_ux.symm
      (hmu₄ ▸ Set.mem_singleton α) hub₄ hab₄ hβ_ma₄ x).mp hlink_ux₄ with h | h | h
  exacts [hux h.symm, hbx h.symm, hax h.symm]

/-- **Short-Kite Kierstead-Path Adjacency Theorem.** Let `G` be a finite Class 2 simple graph
containing a `6`-vertex short-kite `(a, b, c, u, x, y)`. If `φ` is a proper
`G.maxDegree`-edge-coloring of `G.deleteEdges {s(a, b)}` admitting Kierstead paths `[a, b, u, x]`
and `[b, a, c, u, y]` with `φ.missingColorSet x ∪ φ.missingColorSet y ⊆ φ.missingColorSet a ∪
φ.missingColorSet b`, then `max (G.degree x) (G.degree y) = G.maxDegree`. -/
theorem max_degree_eq_of_shortKite_kierstead
    (hc2 : G.IsClassTwo)
    {a b c u x y : V} (hH : IsShortKiteIn G a b c u x y)
    {φ : (G.deleteEdges {s(a, b)}).EdgeLabeling (Fin G.maxDegree)}
    (hφ : (G.deleteEdges {s(a, b)}).IsProperEdgeColoring φ)
    (hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x])
    (hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y])
    (hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b) :
    max (G.degree x) (G.degree y) = G.maxDegree := by
  have hle : max (G.degree x) (G.degree y) ≤ G.maxDegree :=
    max_le (G.degree_le_maxDegree x) (G.degree_le_maxDegree y)
  by_contra hne
  obtain ⟨hdx, hdy⟩ := max_lt_iff.mp (lt_of_le_of_ne hle hne)
  obtain ⟨ψ, o, τ, γ, hψ, hK', hKstar', hsub', hmb, hmc, hmu, hmx, hmy, huy_col⟩ :=
    exists_shortKite_uy_eq_o hc2 hH hφ hK hKstar hsub hdx hdy
  by_cases hτγ : τ = γ
  · exact case1_absurd hc2 hH hψ hK' hKstar' hsub' hmb hmc hmu (hτγ ▸ hmx) hmy huy_col
  · exact case2_absurd hc2 hH hψ hK' hKstar' hsub' hτγ hmb hmc hmu hmx hmy huy_col

end MainProof

/-! ### Concrete joint non-vacuity witness on a vertex-splitting of `K_6` -/

section NonVacuityWitness
private def k6SplitProj : Option (Fin 6) → Fin 6 | none => 0 | some w => w
private def k6FactorColor (u v : Fin 6) : Fin 5 :=
  if u = 5 then ⟨2 * v.1 % 5, by omega⟩ else if v = 5 then ⟨2 * u.1 % 5, by omega⟩
  else ⟨(u.1 + v.1) % 5, by omega⟩
private lemma k6FactorColor_comm (u v : Fin 6) : k6FactorColor u v = k6FactorColor v u := by
  revert u v; decide
private lemma k6FactorColor_inj {z w₁ w₂ : Fin 6} (h₁ : z ≠ w₁) (h₂ : z ≠ w₂)
    (hc : k6FactorColor z w₁ = k6FactorColor z w₂) : w₁ = w₂ := by revert z w₁ w₂ h₁ h₂ hc; decide

/-- Concrete joint non-vacuity witness instantiating every hypothesis of
`max_degree_eq_of_shortKite_kierstead` simultaneously on
`Gs = (⊤ : SimpleGraph (Fin 6)).vertexSplitGraph 0 {1} {2, 3, 4, 5}` at the short-kite
`(none, some 0, some 1, some 2, some 3, some 4)`. -/
theorem witness_shortKite_kierstead_vertexSplit_top_fin_six :
    let Gs := (⊤ : SimpleGraph (Fin 6)).vertexSplitGraph 0 {1} {2, 3, 4, 5}
    ∃ φ : (Gs.deleteEdges {s((none : Option (Fin 6)), some 0)}).EdgeLabeling (Fin Gs.maxDegree),
      Gs.IsClassTwo ∧ IsShortKiteIn Gs none (some 0) (some 1) (some 2) (some 3) (some 4) ∧
      (Gs.deleteEdges {s(none, some 0)}).IsProperEdgeColoring φ ∧
      φ.IsKiersteadPath Gs s(none, some 0) [none, some 0, some 2, some 3] ∧
      φ.IsKiersteadPath Gs s(none, some 0) [some 0, none, some 1, some 2, some 4] ∧
      φ.missingColorSet (some 3) ∪ φ.missingColorSet (some 4) ⊆
        φ.missingColorSet none ∪ φ.missingColorSet (some 0) ∧
      max (Gs.degree (some 3)) (Gs.degree (some 4)) = Gs.maxDegree := by
  let Gs := (⊤ : SimpleGraph (Fin 6)).vertexSplitGraph 0 {1} {2, 3, 4, 5}
  let Gs' := Gs.deleteEdges {s((none : Option (Fin 6)), some 0)}
  have hsplit := isVertexSplitAt_top_fin_six.isVertexSplit_vertexSplitGraph
  have hc2 := hsplit.isClassTwo_of_isRegularOfDegree_of_isClassOne
    IsRegularOfDegree.top isClassOne_top_fin_six
  have hmax : Gs.maxDegree = 5 := hsplit.maxDegree_eq_of_isRegularOfDegree IsRegularOfDegree.top
  have hH : IsShortKiteIn Gs none (some 0) (some 1) (some 2) (some 3) (some 4) :=
    isShortKiteIn_iff.mpr ⟨by decide, by simp [Gs], by simp [Gs], by simp [Gs],
      by simp [Gs], by simp [Gs], by simp [Gs]⟩
  let φ : Gs'.EdgeLabeling (Fin Gs.maxDegree) := EdgeLabeling.mk
    (fun p q _ ↦ (k6FactorColor (k6SplitProj p) (k6SplitProj q)).cast hmax.symm)
    (fun _ _ _ ↦ congrArg (Fin.cast hmax.symm) (k6FactorColor_comm _ _))
  have hget : ∀ (p q : Option (Fin 6)) (h : Gs'.Adj p q),
      φ.get p q h = (k6FactorColor (k6SplitProj p) (k6SplitProj q)).cast hmax.symm := fun _ _ _ ↦
    EdgeLabeling.get_mk _ _ _ _ _
  have hproj_ne : ∀ {p q}, Gs'.Adj p q → k6SplitProj p ≠ k6SplitProj q := fun {p q} hadj ↦ by
    obtain ⟨hpq, hne⟩ := deleteEdges_adj.mp hadj; cases p <;> cases q
    · exact False.elim (Gs.loopless.irrefl none hpq)
    · intro h; change (0 : Fin 6) = _ at h; subst h; exact hne rfl
    · intro h; change _ = (0 : Fin 6) at h; subst h; exact hne Sym2.eq_swap
    · intro h; change _ = _ at h; subst h; exact Gs.loopless.irrefl _ hpq
  have hnot_both : ∀ {z}, Gs'.Adj z none → Gs'.Adj z (some 0) → False := fun {z} h₁ h₂ ↦ by
    cases z with
    | none => exact Gs'.loopless.irrefl none h₁
    | some k =>
      have ha₁ := (deleteEdges_adj.mp h₁).1; have ha₂ := (deleteEdges_adj.mp h₂).1
      fin_cases k; · exact (deleteEdges_adj.mp h₁).2 Sym2.eq_swap
      all_goals simp [Gs] at ha₁ ha₂
  have hφ : Gs'.IsProperEdgeColoring φ := isProperEdgeColoring_iff_forall_adj.mpr
    fun z w₁ w₂ h₁ h₂ hcol ↦ by
      have hc := (φ.get_eq z w₁ h₁).trans (hcol.trans (φ.get_eq z w₂ h₂).symm)
      rw [hget, hget] at hc
      have hp := k6FactorColor_inj (hproj_ne h₁) (hproj_ne h₂) (Fin.cast_injective hmax.symm hc)
      cases w₁ <;> cases w₂
      · rfl
      · change (0 : Fin 6) = _ at hp; subst hp; exact False.elim (hnot_both h₁ h₂)
      · change _ = (0 : Fin 6) at hp; subst hp; exact False.elim (hnot_both h₂ h₁)
      · exact congrArg some hp
  have hmn : ∀ {c : Fin 5}, c ≠ 1 → c.cast hmax.symm ∈ φ.missingColorSet none := fun hc ↦ by
    rw [mem_missingColorSet_iff, mem_incidentColorSet_iff]; rintro ⟨w, hnw, hcol⟩
    rw [hget] at hcol; obtain ⟨hnw_g, hne⟩ := deleteEdges_adj.mp hnw
    cases w with
    | none => exact Gs.loopless.irrefl none hnw_g
    | some k =>
      fin_cases k
      · exact hne rfl
      · exact hc (Fin.cast_injective hmax.symm hcol).symm
      all_goals simp [Gs] at hnw_g
  have hm01 : (1 : Fin 5).cast hmax.symm ∈ φ.missingColorSet (some 0) := by
    rw [mem_missingColorSet_iff, mem_incidentColorSet_iff]; rintro ⟨w, h0w, hcol⟩
    rw [hget] at hcol; obtain ⟨h0w_g, hne⟩ := deleteEdges_adj.mp h0w
    cases w with
    | none => exact hne Sym2.eq_swap
    | some k =>
      have hc' := Fin.cast_injective hmax.symm hcol
      fin_cases k <;> simp [Gs, k6SplitProj, k6FactorColor] at h0w_g hc'
  have hK : φ.IsKiersteadPath Gs s(none, some 0) [none, some 0, some 2, some 3] :=
    isKiersteadPath_quad_iff.mpr ⟨rfl, by decide, by simp [Gs], by simp [Gs], by simp [Gs],
      ⟨by simp [Gs], by rw [hget]; exact hmn (by decide)⟩,
      ⟨by simp [Gs], Or.inl (by rw [hget]; exact hmn (by decide))⟩⟩
  have hKstar : φ.IsKiersteadPath Gs s(none, some 0) [some 0, none, some 1, some 2, some 4] :=
    isKiersteadPath_quint_iff.mpr ⟨Sym2.eq_swap, by decide, by simp [Gs], by simp [Gs],
      by simp [Gs], by simp [Gs],
      ⟨by simp [Gs], by
        rw [hget]; dsimp [k6SplitProj]; rw [(show k6FactorColor 0 1 = 1 by decide)]; exact hm01⟩,
      ⟨by simp [Gs], Or.inr (by rw [hget]; exact hmn (by decide))⟩,
      ⟨by simp [Gs], Or.inl (Or.inl (by
        rw [hget]; dsimp [k6SplitProj]; rw [(show k6FactorColor 2 4 = 1 by decide)]; exact hm01))⟩⟩
  have hsub : φ.missingColorSet (some 3) ∪ φ.missingColorSet (some 4) ⊆
      φ.missingColorSet none ∪ φ.missingColorSet (some 0) := fun k _ ↦ by
    rw [show k = (k.cast hmax).cast hmax.symm from Fin.ext (by simp)]
    by_cases h1 : k.cast hmax = 1
    · right; rw [h1]; exact hm01
    · exact Or.inl (hmn h1)
  exact ⟨φ, hc2, hH, hφ, hK, hKstar, hsub,
    max_degree_eq_of_shortKite_kierstead hc2 hH hφ hK hKstar hsub⟩

end NonVacuityWitness
end Papers.arxiv_2103_05171
