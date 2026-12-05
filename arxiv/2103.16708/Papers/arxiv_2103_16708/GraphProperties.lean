module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.AsymptoticsAndCounts
public import Papers.arxiv_2103_16708.DegreeLowerBound
public import Papers.arxiv_2103_16708.GraphTransitions

/-!
# Asymptotically Almost Sure Graph Properties for Bootstrap Percolation

Formalizes condition `(L)`, scaling helpers `g`, `h`, graph observables, graph property families
`GraphProp1`..`GraphProp4` and `outbreakGraphs`, and Lemma 3.3–Lemma 3.6 plus
the all-times extension (`bootstrap.tex:293-306`) from Section 3 of Alves and Ribeiro
(`bootstrap.tex`, `arXiv:2103.16708v1`).

## Source correspondence

- Condition `(L)` (`bootstrap.tex:26-30`) and scaling functions `g, h` (`bootstrap.tex:43-52`):
  `SatisfiesCondL`, `scaleG`, `scaleH`, `tendsto_scaleH_atTop`.
- Property `𝒫_t^1` / Lemma 3.3 (`bootstrap.tex:75-97`), property `𝒫_{(r+1)t}^2` / Lemma 3.4
  (`bootstrap.tex:99-166`), Lemma 3.5 (`bootstrap.tex:168-244`), Lemma 3.6 & all-times
  (`bootstrap.tex:246-306`).

## Formalization notes

- `bootstrap.tex:112, 124, 142, 158, 162, 210, 214, 219-230, 264`: `lemma_p2` uses `G_{(r+1)t}`,
  uniform `1 / (4 s^2)`, `1 - f(s+1) ≥ 8/9`, and `k ∈ {2, ..., r+1}`; `lemma_p3` uses sequential
  Chernoff over `(r+1)t` steps with rate `1 / (128(r+1)^3)`; `lemma_p4` uses `G_{2(r+1)^2 t}`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Condition `(L)`, scaling helpers `g`, `h`, and graph observables -/

/-- Growth condition `(L)` on the initial infection rate sequence `(a_t)`. -/
def SatisfiesCondL (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  Tendsto (fun t : ℕ ↦ (t : ℝ) * f (t : ℝ) * f (a t) * Real.log (a t)) atTop atTop ∧
    (∀ᶠ t : ℕ in atTop, 1 ≤ a t ∧ a t ≤ (t : ℝ)) ∧
    (∀ᶠ t : ℕ in atTop, f (t : ℝ) * Real.log (t : ℝ) ≤ f (a t) * Real.log (a t))
/-- Definitional unfolding of `SatisfiesCondL`. -/
lemma satisfiesCondL_def (f : ℝ → ℝ) (a : ℕ → ℝ) : SatisfiesCondL f a = (Tendsto (fun t : ℕ ↦
    (t : ℝ) * f (t : ℝ) * f (a t) * Real.log (a t)) atTop atTop ∧ (∀ᶠ t : ℕ in atTop, 1 ≤ a t ∧
    a t ≤ (t : ℝ)) ∧ (∀ᶠ t : ℕ in atTop, f (t : ℝ) * Real.log (t : ℝ) ≤
    f (a t) * Real.log (a t))) := by unfold SatisfiesCondL; rfl
/-- Characterization of `SatisfiesCondL f a`. -/
@[simp, grind =] lemma satisfiesCondL_iff {f : ℝ → ℝ} {a : ℕ → ℝ} : SatisfiesCondL f a ↔
    Tendsto (fun t : ℕ ↦ (t : ℝ) * f (t : ℝ) * f (a t) * Real.log (a t)) atTop atTop ∧
      (∀ᶠ t : ℕ in atTop, 1 ≤ a t ∧ a t ≤ (t : ℝ)) ∧
      (∀ᶠ t : ℕ in atTop, f (t : ℝ) * Real.log (t : ℝ) ≤ f (a t) * Real.log (a t)) := Iff.rfl

/-- Scaling function `g(x) := (1 - γ) / f(x)`. -/
def scaleG (f : ℝ → ℝ) (γ x : ℝ) : ℝ := (1 - γ) / f x
/-- Definitional unfolding of `scaleG`. -/
lemma scaleG_def (f : ℝ → ℝ) (γ x : ℝ) : scaleG f γ x = (1 - γ) / f x := by unfold scaleG; rfl

/-- Scaling function `h(x) := C₁ / (6 (r + 1)^2 C₂) * (g(x) / log x)`. -/
def scaleH (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  C₁ / (6 * (((r : ℝ) + 1) ^ 2) * C₂) * (scaleG f γ x / Real.log x)
/-- Definitional unfolding of `scaleH`. -/
lemma scaleH_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (x : ℝ) : scaleH f γ C₁ C₂ r x =
    C₁ / (6 * (((r : ℝ) + 1) ^ 2) * C₂) * (scaleG f γ x / Real.log x) := by unfold scaleH; rfl

private lemma scaleG_pos {f : ℝ → ℝ} {γ : ℝ} (hγ1 : γ < 1) (hf : InRES f γ) {x : ℝ}
    (hx : 1 ≤ x) : 0 < scaleG f γ x := div_pos (sub_pos.mpr hγ1) (hf.pos_of_one_le hx)
private lemma scaleH_pos {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ1 : γ < 1) (hf : InRES f γ) (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (r : ℕ) {x : ℝ} (hx : 1 < x) : 0 < scaleH f γ C₁ C₂ r x :=
  mul_pos (div_pos hC₁ (by positivity)) (div_pos (scaleG_pos hγ1 hf hx.le) (Real.log_pos hx))

/-- Under `f ∈ RES(-γ)` (`0 ≤ γ < 1`) and condition `(S)`, `scaleH f γ C₁ C₂ r x → +∞`. -/
theorem tendsto_scaleH_atTop {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (r : ℕ) :
    Tendsto (scaleH f γ C₁ C₂ r) atTop atTop := by
  have hgt : Tendsto (fun x : ℝ ↦ f x * Real.log x) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_mul_log_nhds_zero hγ0 hγ1 hf hS, (eventually_gt_atTop (1 : ℝ)).mono fun _ hx ↦
      mul_pos (hf.pos_of_one_le hx.le) (Real.log_pos hx)⟩
  refine ((tendsto_inv_nhdsGT_zero.comp hgt).const_mul_atTop (div_pos (mul_pos hC₁
    (sub_pos.mpr hγ1)) (by positivity : 0 < 6 * (((r : ℝ) + 1) ^ 2) * C₂))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [scaleH_def, scaleG_def]; dsimp only [Function.comp_apply]
  field_simp [(hf.pos_of_one_le hx.le).ne', (Real.log_pos hx).ne']

/-- Graph-level degree of vertex `v` over edge set `E` (counting self-loops twice). -/
def graphDegree (G : Graph ℕ ℕ) (E : Finset ℕ) (v : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ ∃ u, G.IsLink e v u) (Classical.decPred _) E) +
    @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ G.IsLink e v v) (Classical.decPred _) E)
/-- Definitional unfolding of `graphDegree`. -/
lemma graphDegree_def (G : Graph ℕ ℕ) (E : Finset ℕ) (v : ℕ) : graphDegree G E v =
    @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ ∃ u, G.IsLink e v u) (Classical.decPred _) E) +
    @Finset.card ℕ (@Finset.filter ℕ (fun e ↦ G.IsLink e v v) (Classical.decPred _) E) := by
  unfold graphDegree; rfl

/-- Graph-level neighborhood cardinality of vertex `v` within vertex set `V`. -/
def graphNeighborCard (G : Graph ℕ ℕ) (V : Finset ℕ) (v : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ G.Adj v u) (Classical.decPred _) V)
/-- Definitional unfolding of `graphNeighborCard`. -/
lemma graphNeighborCard_def (G : Graph ℕ ℕ) (V : Finset ℕ) (v : ℕ) : graphNeighborCard G V v =
    @Finset.card ℕ (@Finset.filter ℕ (fun u ↦ G.Adj v u) (Classical.decPred _) V) := by
  unfold graphNeighborCard; rfl

/-- Every edge linking vertices in `paGraph t ω` (`t ≥ 1`) belongs to `Finset.Icc 1 t`. -/
lemma paGraph_link_mem_Icc {t e x y : ℕ} (_ht : 1 ≤ t) {ω : PAOmega}
    (hlink : (paGraph t ω).IsLink e x y) : e ∈ Finset.Icc 1 t := by
  rw [paGraph_def, PAState.toGraph_isLink] at hlink
  have := Nat.sub_add_cancel _ht; have := hlink.1; exact Finset.mem_Icc.mpr ⟨hlink.2.1, by omega⟩

/-- On `paGraph t ω` (`t ≥ 1`), `graphDegree` over `Finset.Icc 1 t` agrees with `paDegree`. -/
lemma graphDegree_paGraph {t : ℕ} (_ht : 1 ≤ t) (v : ℕ) (ω : PAOmega) :
    graphDegree (paGraph t ω) (Finset.Icc 1 t) v = paDegree t v ω := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [graphDegree_def, paDegree_def, hsub]
  simp_rw [show paGraph (n + 1) ω = (ω n).toGraph by rw [paGraph_def, hsub]]
  by_cases hv : 1 ≤ v ∧ v ≤ (ω n).vertexCount
  · have hvs : v - 1 < n + 1 := by have := (ω n).vertexCount_le; omega
    simp only [hvs, ↓reduceDIte, hv.1, hv.2, and_self, ↓reduceIte, PAState.degFin_def]
    let vFin : Fin (n + 1) := ⟨v - 1, hvs⟩
    have hv_eq : ∀ x : Fin (n + 1), v = x.1 + 1 ↔ x = vFin := fun x ↦ by
      rw [Fin.ext_iff]; change _ ↔ x.1 = v - 1; omega
    have hlk : ∀ (e : Fin (n + 1)) u, (ω n).toGraph.IsLink (e.1 + 1) v u ↔
        (v = ((ω n).edges e).1.1 + 1 ∧ u = ((ω n).edges e).2.1 + 1) ∨
        (v = ((ω n).edges e).2.1 + 1 ∧ u = ((ω n).edges e).1.1 + 1) := fun e u ↦ by
      have hfin : ∀ h, (⟨e.1 + 1 - 1, h⟩ : Fin (n + 1)) = e := fun _ ↦ Fin.ext (by simp)
      rw [PAState.toGraph_isLink]; exact ⟨fun ⟨he', _, h⟩ ↦ by simpa [hfin he'] using h,
        fun h ↦ ⟨by simp [e.2], by omega, by simpa [hfin (by simp [e.2])] using h⟩⟩
    have hIcc : Finset.Icc 1 (n + 1) = Finset.univ.image (fun e : Fin (n + 1) ↦ e.1 + 1) := by
      ext e; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨e - 1, by omega⟩, by simp; omega⟩,
        fun ⟨k, he⟩ ↦ ⟨by omega, by have := k.2; omega⟩⟩
    have hinj : Function.Injective (fun e : Fin (n + 1) ↦ e.1 + 1) :=
      fun a b h ↦ Fin.ext (by dsimp at h; omega)
    have hbij : ∀ (Q : ℕ → Prop) [DecidablePred Q] (R : Fin (n + 1) → Prop) [DecidablePred R],
        (∀ e : Fin (n + 1), Q (e.1 + 1) ↔ R e) → @Finset.card ℕ (@Finset.filter ℕ Q _
          (Finset.Icc 1 (n + 1))) = #(Finset.univ.filter R) := fun Q _ R _ hQR ↦ by
      rw [hIcc, Finset.filter_image, Finset.card_image_of_injective _ hinj]
      exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ hQR e)
    rw [hbij _ (fun e ↦ ((ω n).edges e).1 = vFin ∨ ((ω n).edges e).2 = vFin) (fun e ↦ by
        simp only [hlk, hv_eq]; exact ⟨fun ⟨_, h⟩ ↦ h.imp And.left And.left,
          fun h ↦ h.elim (fun h1 ↦ ⟨_, Or.inl ⟨h1, rfl⟩⟩) (fun h2 ↦ ⟨_, Or.inr ⟨h2, rfl⟩⟩)⟩),
      hbij _ (fun e ↦ ((ω n).edges e).1 = vFin ∧ ((ω n).edges e).2 = vFin) (fun e ↦ by
        simp only [hlk, hv_eq]; exact ⟨fun h ↦ h.elim id And.symm, fun h ↦ Or.inl h⟩),
      Finset.filter_or, Finset.filter_and, Finset.card_union_add_card_inter]
  · have hzero : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ e ∈ Finset.Icc 1 (n + 1), P e →
        v ∈ (ω n).toGraph.vertexSet) → @Finset.filter ℕ P _ (Finset.Icc 1 (n + 1)) = ∅ :=
      fun P _ hP ↦ Finset.filter_eq_empty_iff.mpr fun e he hp ↦
        hv (by simpa [PAState.toGraph_vertexSet] using hP e he hp)
    rw [hzero _ (fun _ _ ⟨_, h⟩ ↦ h.left_mem), hzero _ (fun _ _ h ↦ h.left_mem),
      Finset.card_empty, add_zero]
    by_cases hlt : v - 1 < n + 1 <;> simp only [hlt, ↓reduceDIte, hv, ↓reduceIte]

/-- On `paGraph t ω`, `graphNeighborCard` over `Finset.Icc 1 (paVertexCount t ω)` agrees with
`paNeighborCard`. -/
lemma graphNeighborCard_paGraph (t v : ℕ) (ω : PAOmega) :
    graphNeighborCard (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) v =
      paNeighborCard t v ω := by rw [graphNeighborCard_def, paNeighborCard_def, paVertexCount_def]

private lemma card_Icc_one_eq (n : ℕ) : #(Finset.Icc 1 n) = n := by rw [Nat.card_Icc]; omega
private lemma bpEdgeCount_le_graphDegree (G : Graph ℕ ℕ) (E J : Finset ℕ) (v : ℕ) :
    bpEdgeCount G E J v ≤ graphDegree G E v := by
  classical
  rw [bpEdgeCount_eq_card_filter, graphDegree_def]
  exact (Finset.card_le_card fun e he ↦ by
    rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.imp fun _ h ↦ h.2⟩).trans
    (Nat.le_add_right _ _)
private lemma paStepProb_sub_one_eq {f : ℝ → ℝ} (hf : IsEdgeStepFn f) {s : ℕ} (hs : 1 ≤ s) :
    paStepProb f (s - 1) = f ((s + 1 : ℕ) : ℝ) := by
  rw [paStepProb_eq_of_isEdgeStepFn hf, show ((s - 1 : ℕ) : ℝ) + 2 = ((s + 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub hs]; push_cast; ring]

/-! ### 2. Graph property families `GraphProp1`..`GraphProp4` and `outbreakGraphs` -/

/-- Graph property family `\mathcal{P}^1_t`: small vertex set and a star `v*` of high degree. -/
def GraphProp1 (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : Prop :=
  (#V : ℝ) ≤ 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ∧
    ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ)
/-- Definitional unfolding of `GraphProp1`. -/
lemma graphProp1_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (t : ℕ) (G : Graph ℕ ℕ)
    (V E : Finset ℕ) : GraphProp1 f γ C₁ C₂ r a t G V E = ((#V : ℝ) ≤ 15 * f (t : ℝ) * (t : ℝ) /
    (8 * (1 - γ)) ∧ ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤
    (graphDegree G E vStar : ℝ)) := by unfold GraphProp1; rfl
/-- Characterization of `GraphProp1`. -/
lemma graphProp1_iff {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} {r : ℕ} {a : ℕ → ℝ} {t : ℕ} {G : Graph ℕ ℕ}
    {V E : Finset ℕ} : GraphProp1 f γ C₁ C₂ r a t G V E ↔ (#V : ℝ) ≤ 15 * f (t : ℝ) * (t : ℝ) /
    (8 * (1 - γ)) ∧ ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤
    (graphDegree G E vStar : ℝ) := Iff.rfl

/-- Graph property family `\mathcal{P}^2_{(r+1)t}`: adds high-degree `H` `r`-linked to `v*`. -/
def GraphProp2 (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : Prop :=
  (#V : ℝ) ≤ 15 * f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧
    ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧
    ∃ H ⊆ V, (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧
    ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v
/-- Definitional unfolding of `GraphProp2`. -/
lemma graphProp2_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (t : ℕ) (G : Graph ℕ ℕ)
    (V E : Finset ℕ) : GraphProp2 f γ C₁ C₂ r a t G V E = ((#V : ℝ) ≤ 15 *
    f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧ ∃ vStar ∈ V,
    C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ ∃ H ⊆ V,
    (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧ ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) :=
  by unfold GraphProp2; rfl
/-- Characterization of `GraphProp2`. -/
lemma graphProp2_iff {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} {r : ℕ} {a : ℕ → ℝ} {t : ℕ} {G : Graph ℕ ℕ}
    {V E : Finset ℕ} : GraphProp2 f γ C₁ C₂ r a t G V E ↔ (#V : ℝ) ≤ 15 *
    f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧ ∃ vStar ∈ V,
    C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ ∃ H ⊆ V,
    (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧
    ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v := Iff.rfl

/-- Graph property family `\mathcal{P}^3_{(r+1)^2 t}(\zeta)`: adds large `S` `r`-linked to `H`. -/
def GraphProp3 (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ : ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : Prop :=
  (#V : ℝ) ≤ 15 * f (((r + 1) ^ 2 * t : ℕ) : ℝ) * (((r + 1) ^ 2 * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧
    ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧
    ∃ H ⊆ V, (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧
    (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v
/-- Definitional unfolding of `GraphProp3`. -/
lemma graphProp3_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ : ℝ) (t : ℕ) (G : Graph ℕ ℕ)
    (V E : Finset ℕ) : GraphProp3 f γ C₁ C₂ r a ζ t G V E = ((#V : ℝ) ≤ 15 *
    f (((r + 1) ^ 2 * t : ℕ) : ℝ) * (((r + 1) ^ 2 * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧ ∃ vStar ∈ V,
    C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ ∃ H ⊆ V,
    (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧ (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v) := by
  unfold GraphProp3; rfl
/-- Characterization of `GraphProp3`. -/
lemma graphProp3_iff {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} {r : ℕ} {a : ℕ → ℝ} {ζ : ℝ} {t : ℕ} {G : Graph ℕ ℕ}
    {V E : Finset ℕ} : GraphProp3 f γ C₁ C₂ r a ζ t G V E ↔ (#V : ℝ) ≤ 15 *
    f (((r + 1) ^ 2 * t : ℕ) : ℝ) * (((r + 1) ^ 2 * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧ ∃ vStar ∈ V,
    C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ ∃ H ⊆ V,
    (t : ℝ) / 8 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧ (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v := Iff.rfl

/-- Graph property family `\mathcal{P}^4_{2(r+1)^2 t}(\zeta, \kappa)`: adds distinct-neighbor
lower bound on `v*` and edge-set validity `∀ e x y, G.IsLink e x y → e ∈ E`. -/
def GraphProp4 (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ κ : ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : Prop :=
  (#V : ℝ) ≤ 15 * f ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) * ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) /
    (8 * (1 - γ)) ∧ (∀ e x y, G.IsLink e x y → e ∈ E) ∧ ∃ vStar ∈ V, C₁ * (t : ℝ) /
    (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ κ * f (t : ℝ) * (t : ℝ) /
    scaleH f γ C₁ C₂ r (a t) ≤ (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (t : ℝ) / 16 ≤
    ∑ v ∈ H, (graphDegree G E v : ℝ) ∧ (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧ ∃ S ⊆ V,
    ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v
/-- Definitional unfolding of `GraphProp4`. -/
lemma graphProp4_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ κ : ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : GraphProp4 f γ C₁ C₂ r a ζ κ t G V E = ((#V : ℝ) ≤ 15 *
    f ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) * ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧
    (∀ e x y, G.IsLink e x y → e ∈ E) ∧ ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r
    (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ κ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a t) ≤
    (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (t : ℝ) / 16 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧
    (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧ ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧
    ∀ v ∈ S, r ≤ bpEdgeCount G E H v) := by unfold GraphProp4; rfl
/-- Characterization of `GraphProp4`. -/
lemma graphProp4_iff {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} {r : ℕ} {a : ℕ → ℝ} {ζ κ : ℝ} {t : ℕ}
    {G : Graph ℕ ℕ} {V E : Finset ℕ} : GraphProp4 f γ C₁ C₂ r a ζ κ t G V E ↔ (#V : ℝ) ≤ 15 *
    f ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) * ((2 * (r + 1) ^ 2 * t : ℕ) : ℝ) / (8 * (1 - γ)) ∧
    (∀ e x y, G.IsLink e x y → e ∈ E) ∧ ∃ vStar ∈ V, C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r
    (a t)) ≤ (graphDegree G E vStar : ℝ) ∧ κ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a t) ≤
    (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (t : ℝ) / 16 ≤ ∑ v ∈ H, (graphDegree G E v : ℝ) ∧
    (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧ ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧
    ∀ v ∈ S, r ≤ bpEdgeCount G E H v := Iff.rfl

/-- Canonical all-times outbreak graph family `\mathcal{G}_t` supporting a 3-round cascade. -/
def outbreakGraphs (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ κ : ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : Prop :=
  (#V : ℝ) ≤ 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ∧ (∀ e x y, G.IsLink e x y → e ∈ E) ∧
    ∃ vStar ∈ V, κ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a (t / (2 * (r + 1) ^ 2))) ≤
    (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v
/-- Definitional unfolding of `outbreakGraphs`. -/
lemma outbreakGraphs_def (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (ζ κ : ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) : outbreakGraphs f γ C₁ C₂ r a ζ κ t G V E = ((#V : ℝ) ≤
    15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ∧ (∀ e x y, G.IsLink e x y → e ∈ E) ∧ ∃ vStar ∈ V,
    κ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a (t / (2 * (r + 1) ^ 2))) ≤
    (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v) := by
  unfold outbreakGraphs; rfl
/-- Characterization of `outbreakGraphs`. -/
lemma outbreakGraphs_iff {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} {r : ℕ} {a : ℕ → ℝ} {ζ κ : ℝ} {t : ℕ}
    {G : Graph ℕ ℕ} {V E : Finset ℕ} : outbreakGraphs f γ C₁ C₂ r a ζ κ t G V E ↔ (#V : ℝ) ≤
    15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ∧ (∀ e x y, G.IsLink e x y → e ∈ E) ∧ ∃ vStar ∈ V,
    κ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a (t / (2 * (r + 1) ^ 2))) ≤
    (graphNeighborCard G V vStar : ℝ) ∧ ∃ H ⊆ V, (∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) ∧
    ∃ S ⊆ V, ζ * f (t : ℝ) * (t : ℝ) ≤ (#S : ℝ) ∧ ∀ v ∈ S, r ≤ bpEdgeCount G E H v := Iff.rfl

/-! ### 3. Measurability, state-lifting, witness selection, and probability helpers -/

private def liftState {n : ℕ} (s : PAState n) : PAOmega :=
  fun k ↦ if h : k = n then h ▸ s else Classical.arbitrary (PAState k)
private lemma liftState_apply {n : ℕ} (s : PAState n) : liftState s n = s := by
  dsimp only [liftState]; simp only [↓reduceDIte]
private lemma paGraph_eq_liftState (t : ℕ) (ω : PAOmega) :
    paGraph t ω = paGraph t (liftState (ω (t - 1))) := by
  rw [paGraph_def, paGraph_def, liftState_apply]
private lemma paVertexCount_eq_liftState (t : ℕ) (ω : PAOmega) :
    paVertexCount t ω = paVertexCount t (liftState (ω (t - 1))) := by
  rw [paVertexCount_def, paVertexCount_def, liftState_apply]
private lemma paDegree_eq_liftState (t i : ℕ) (ω : PAOmega) :
    paDegree t i ω = paDegree t i (liftState (ω (t - 1))) := by
  rw [paDegree_def, paDegree_def, liftState_apply]
private lemma paNeighborCard_eq_liftState (t v : ℕ) (ω : PAOmega) :
    paNeighborCard t v ω = paNeighborCard t v (liftState (ω (t - 1))) := by
  rw [paNeighborCard_def, paNeighborCard_def, paGraph_def, paGraph_def, liftState_apply]

private lemma measurableSet_of_paState {k n : ℕ} (hkn : k ≤ n) (P : PAState k → Prop) :
    MeasurableSet[paFiltration n] {ω : PAOmega | P (ω k)} :=
  (measurable_paEval hkn) MeasurableSet.of_discrete
private lemma measurable_of_paState {α : Type*} [MeasurableSpace α]
    {k n : ℕ} (hkn : k ≤ n) (g : PAState k → α) :
    Measurable[paFiltration n] (fun ω : PAOmega ↦ g (ω k)) :=
  (Measurable.of_discrete (f := g)).comp (measurable_paEval hkn)
private lemma measurableSet_paGraphProp {t : ℕ} (Q : Graph ℕ ℕ → Finset ℕ → Finset ℕ → Prop) :
    MeasurableSet[paFiltration (t - 1)]
      {ω : PAOmega | Q (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)} :=
  (show {ω | Q (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)} =
      {ω | Q (paGraph t (liftState (ω (t - 1)))) (Finset.Icc 1 (paVertexCount t (liftState
        (ω (t - 1))))) (Finset.Icc 1 t)} by
    ext ω; simp only [Set.mem_ofPred_eq, ← paGraph_eq_liftState, ← paVertexCount_eq_liftState]) ▸
    measurableSet_of_paState le_rfl fun s ↦
      Q (paGraph t (liftState s)) (Finset.Icc 1 (paVertexCount t (liftState s))) (Finset.Icc 1 t)

private def paWitnessState {α : Type*} (m : ℕ) (dflt : α)
    (Q : Graph ℕ ℕ → Finset ℕ → Finset ℕ → α → Prop) (s : PAState (m - 1)) : α := by
  classical
  exact if h : ∃ x, Q (paGraph m (liftState s)) (Finset.Icc 1 (paVertexCount m (liftState s)))
    (Finset.Icc 1 m) x then Classical.choose h else dflt
private def paWitness {α : Type*} (m : ℕ) (dflt : α)
    (Q : Graph ℕ ℕ → Finset ℕ → Finset ℕ → α → Prop) (ω : PAOmega) : α :=
  paWitnessState m dflt Q (ω (m - 1))
private lemma paWitness_spec {α : Type*} {m : ℕ} (dflt : α)
    (Q : Graph ℕ ℕ → Finset ℕ → Finset ℕ → α → Prop) {ω : PAOmega}
    (hex : ∃ x, Q (paGraph m ω) (Finset.Icc 1 (paVertexCount m ω)) (Finset.Icc 1 m) x) :
    Q (paGraph m ω) (Finset.Icc 1 (paVertexCount m ω)) (Finset.Icc 1 m) (paWitness m dflt Q ω) := by
  classical
  dsimp only [paWitness, paWitnessState]; split_ifs with h
  · rw [paGraph_eq_liftState, paVertexCount_eq_liftState]; exact Classical.choose_spec h
  · rw [paGraph_eq_liftState, paVertexCount_eq_liftState] at hex; exact absurd hex h
private lemma paWitness_spec_or {α : Type*} (m : ℕ) (dflt : α)
    (Q : Graph ℕ ℕ → Finset ℕ → Finset ℕ → α → Prop) (ω : PAOmega) :
    Q (paGraph m ω) (Finset.Icc 1 (paVertexCount m ω)) (Finset.Icc 1 m) (paWitness m dflt Q ω) ∨
      paWitness m dflt Q ω = dflt := by
  classical
  by_cases hex : ∃ x, Q (paGraph m ω) (Finset.Icc 1 (paVertexCount m ω)) (Finset.Icc 1 m) x
  · exact Or.inl (paWitness_spec dflt Q hex)
  · right; dsimp only [paWitness, paWitnessState]
    exact dite_eq_right (by rwa [← paGraph_eq_liftState, ← paVertexCount_eq_liftState])

private lemma measurable_paIsLink_ite {s : ℕ} {a b : PAOmega → ℕ}
    (ha : Measurable[paFiltration s] a) (hb : Measurable[paFiltration s] b) :
    Measurable[paFiltration s] (fun ω ↦ @ite ℝ
      ((paGraph (s + 1) ω).IsLink (s + 1) (a ω) (b ω)) (Classical.propDecidable _) 1 0) := by
  rw [show (fun ω ↦ @ite ℝ ((paGraph (s + 1) ω).IsLink (s + 1) (a ω) (b ω))
        (Classical.propDecidable _) 1 0) =
      fun ω ↦ @ite ℝ ((ω s).toGraph.IsLink (s + 1) (a ω) (b ω))
        (Classical.propDecidable _) 1 0 by ext ω; rw [paGraph_def, Nat.add_sub_cancel]]
  exact (Measurable.of_discrete (f := fun p : PAState s × ℕ × ℕ ↦
    @ite ℝ (p.1.toGraph.IsLink (s + 1) p.2.1 p.2.2) (Classical.propDecidable _) 1 0)).comp
    ((measurable_paEval (le_rfl : s ≤ s)).prodMk (ha.prodMk hb))

private def stoppedEvent (B : ℕ → Set PAOmega) : ℕ → Set PAOmega
  | 0 => Set.univ | j + 1 => stoppedEvent B j ∩ B j
private lemma mem_stoppedEvent_iff {B : ℕ → Set PAOmega} {k : ℕ} {ω : PAOmega} :
    ω ∈ stoppedEvent B k ↔ ∀ j < k, ω ∈ B j := by
  induction k with
  | zero => simp [stoppedEvent]
  | succ k ih =>
    rw [stoppedEvent, Set.mem_inter_iff, ih]
    exact ⟨fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j) (fun e ↦ e ▸ h2),
      fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩⟩
private lemma measurableSet_stoppedEvent' {ℋ : ℕ → MeasurableSpace PAOmega}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {B : ℕ → Set PAOmega}
    (hB_meas : ∀ j, MeasurableSet[ℋ j] (B j)) : ∀ j, MeasurableSet[ℋ j] (stoppedEvent B (j + 1))
  | 0 => (@MeasurableSet.univ _ (ℋ 0)).inter (hB_meas 0)
  | k + 1 => (hℋ_mono k _ (measurableSet_stoppedEvent' hℋ_mono hB_meas k)).inter (hB_meas (k + 1))

private lemma measurable_card_finset_vc {m : MeasurableSpace PAOmega} {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {U : PAOmega → Finset ℕ} (hU_sub : ∀ ω, U ω ⊆ Finset.Icc 1 (paVertexCount m₀ ω))
    (hU_meas : ∀ v ∈ Finset.Icc 1 m₀, MeasurableSet[m] {ω | v ∈ U ω}) :
    Measurable[m] (fun ω ↦ (#(U ω) : ℝ)) :=
  (show (fun ω ↦ (#(U ω) : ℝ)) = fun ω ↦
      ∑ v ∈ Finset.Icc 1 m₀, {ω' | v ∈ U ω'}.indicator (fun _ ↦ (1 : ℝ)) ω by
    ext ω; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun v ↦
      ⟨fun hv ↦ let h := Finset.mem_Icc.mp (hU_sub ω hv); Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.trans (paVertexCount_le_of_pos hm₀ ω)⟩, hv⟩,
        fun hv ↦ (Finset.mem_filter.mp hv).2⟩))) ▸
    Finset.measurable_sum _ fun v hv ↦ measurable_const.indicator (hU_meas v hv)
private lemma measurableSet_filter_le_vc {U : PAOmega → Finset ℕ} {m n : ℕ} (hmn : m - 1 ≤ n)
    (v : ℕ) (hU : MeasurableSet[paFiltration n] {ω | v ∈ U ω}) :
    MeasurableSet[paFiltration n] {ω | v ∈ (U ω).filter (· ≤ paVertexCount m ω)} :=
  (show {ω | v ∈ (U ω).filter (· ≤ paVertexCount m ω)} = {ω | v ∈ U ω} ∩
    {ω | v ≤ paVertexCount m ω} by ext ω; simp) ▸ hU.inter ((measurable_paVertexCount hmn)
      (MeasurableSet.of_discrete (s := {u : ℕ | v ≤ u})))
private lemma mem_Icc_of_paDegOneSet {t v : ℕ} {ω : PAOmega} (hv : v ∈ paDegOneSet t ω) :
    v ∈ Finset.Icc 1 (paVertexCount t ω) :=
  Finset.mem_Icc.mpr ⟨((mem_paDegOneSet _ _ _).mp hv).1, ((mem_paDegOneSet _ _ _).mp hv).2.1⟩

private lemma measurable_paIsLink_disjoint_ite {s : ℕ} (A B : PAOmega → Finset ℕ)
    (hA : ∀ a ∈ Finset.Icc 1 (s + 1), MeasurableSet[paFiltration s] {ω | a ∈ A ω})
    (hB : ∀ b ∈ Finset.Icc 1 (s + 1), MeasurableSet[paFiltration s] {ω | b ∈ B ω}) :
    Measurable[paFiltration s] (fun ω ↦
      @ite ℝ (∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (s + 1) ω).IsLink (s + 1) a b)
        (@Finset.decidableExistsAndFinsetCoe _ (A ω) _ fun _ ↦
          @Finset.decidableExistsAndFinsetCoe _ (B ω) _ fun _ ↦
            Classical.propDecidable _) 1 0) := by
  classical
  let S : Set PAOmega := {ω | ∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (s + 1) ω).IsLink (s + 1) a b}
  have hS : MeasurableSet[paFiltration s] S := by
    rw [show S = ⋃ a ∈ Finset.Icc 1 (s + 1), ⋃ b ∈ Finset.Icc 1 (s + 1),
        {ω | a ∈ A ω} ∩ {ω | b ∈ B ω} ∩ {ω | (paGraph (s + 1) ω).IsLink (s + 1) a b} by
      ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Icc,
        exists_prop]
      refine ⟨fun ⟨a, ha, b, hb, hlk⟩ ↦ ?_, fun ⟨a, _, b, _, ⟨ha, hb⟩, hlk⟩ ↦ ⟨a, ha, b, hb, hlk⟩⟩
      have ha_m := hlk.left_mem; have hb_m := hlk.right_mem; rw [paGraph_vertexSet] at ha_m hb_m
      have := (ω (s + 1 - 1)).vertexCount_le
      exact ⟨a, ⟨ha_m.1, ha_m.2.trans (by omega)⟩, b, ⟨hb_m.1, hb_m.2.trans (by omega)⟩,
        ⟨ha, hb⟩, hlk⟩]
    exact Finset.measurableSet_biUnion _ fun a ha ↦ Finset.measurableSet_biUnion _ fun b hb ↦
      ((hA a ha).inter (hB b hb)).inter (measurableSet_paGraph_isLink le_rfl)
  rw [show (fun ω ↦ @ite ℝ (∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (s + 1) ω).IsLink (s + 1) a b)
      (@Finset.decidableExistsAndFinsetCoe _ (A ω) _ fun _ ↦
        @Finset.decidableExistsAndFinsetCoe _ (B ω) _ fun _ ↦ Classical.propDecidable _) 1 0) =
      S.indicator (fun _ ↦ (1 : ℝ)) by
    ext ω; by_cases h : ∃ a ∈ A ω, ∃ b ∈ B ω, (paGraph (s + 1) ω).IsLink (s + 1) a b <;>
      simp [S, h]]
  exact measurable_const.indicator hS

private lemma tendsto_measureReal_union_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {A B : ℕ → Set Ω} (hA : Tendsto (fun t ↦ P.real (A t)) atTop (𝓝 0))
    (hB : Tendsto (fun t ↦ P.real (B t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ P.real (A t ∪ B t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hA.add hB)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun _ ↦
      measureReal_union_le _ _)
private lemma tendsto_measureReal_one_of_sub_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G B E : ℕ → Set Ω}
    (hG : Tendsto (fun t ↦ P.real (G t)) atTop (𝓝 1))
    (hB : Tendsto (fun t ↦ P.real (B t)) atTop (𝓝 0))
    (hsub : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, ω ∈ G t → ω ∉ B t → ω ∈ E t) :
    Tendsto (fun t ↦ P.real (E t)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hG.sub hB)
    tendsto_const_nhds (hsub.mono fun t ht ↦ by
      have h1 := measureReal_mono (μ := P) (fun ω (hω : ω ∈ G t) ↦ (em (ω ∈ B t)).elim Or.inr
        (fun hb ↦ Or.inl ⟨hω, hb⟩) : G t ⊆ (G t ∩ (B t)ᶜ) ∪ B t)
      have h2 := ENNReal.toReal_mono (measure_ne_top P (E t))
        (measure_mono_ae (s := G t ∩ (B t)ᶜ) (t := E t) (ht.mono fun _ h h' ↦ h h'.1 h'.2))
      rw [← measureReal_def, ← measureReal_def] at h2
      linarith [measureReal_union_le (G t ∩ (B t)ᶜ) (B t) (μ := P)])
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
private lemma tendsto_exp_neg_expected_paVertexCount_div_four {f : ℝ → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun t : ℕ ↦ Real.exp (-(∫ ω, (paVertexCount (g t) ω : ℝ) ∂(paLaw f)) / 4))
      atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (((Filter.tendsto_neg_atTop_atBot.comp
    (((expected_paVertexCount_isEquivalent hγ0 hγ1 hf).symm.tendsto_atTop
      (((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (sub_pos.mpr hγ1))).comp hg)).atBot_div_const (by norm_num : (0 : ℝ) < 4)).congr
    fun _ ↦ rfl)
private lemma tendsto_measureReal_zero_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {E : ℕ → Set Ω} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hE : ∀ᶠ t in atTop, P.real (E t) ≤ u t) : Tendsto (fun t ↦ P.real (E t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hE
private lemma tendsto_measureReal_compl_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hm : ∀ᶠ t in atTop, MeasurableSet (E t)) (hE : Tendsto (fun t ↦ P.real (E t)) atTop (𝓝 1)) :
    Tendsto (fun t ↦ P.real (E t)ᶜ) atTop (𝓝 0) := by
  simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).congr'
    (hm.mono fun _ h ↦ by rw [measureReal_compl h, probReal_univ])
private lemma graphDegree_paGraph_mono {ω : PAOmega} (hω : IsValidPATraj ω)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (v : ℕ) :
    (graphDegree (paGraph t₁ ω) (Finset.Icc 1 t₁) v : ℝ) ≤
      (graphDegree (paGraph t₂ ω) (Finset.Icc 1 t₂) v : ℝ) := by
  rw [graphDegree_paGraph ht₁ v ω, graphDegree_paGraph (ht₁.trans ht) v ω]
  exact_mod_cast hω.paDegree_mono ht₁ ht v
private lemma measurableSet_exists_isLink_block {m₀ m j : ℕ} (hm₀ : 1 ≤ m₀) (hm : m₀ ≤ m)
    (H : PAOmega → Finset ℕ) (hH_sub : ∀ ω, H ω ⊆ Finset.Icc 1 (paVertexCount m₀ ω))
    (hH_meas : ∀ w ∈ Finset.Icc 1 m₀, MeasurableSet[paFiltration (m₀ - 1)] {ω | w ∈ H ω})
    (v : ℕ) : MeasurableSet[paFiltration (m + j - 1)]
      {ω | ∃ u ∈ Finset.range j, ∃ w ∈ H ω, (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w} := by
  rw [show {ω : PAOmega | ∃ u ∈ Finset.range j, ∃ w ∈ H ω,
        (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w} =
      ⋃ u ∈ Finset.range j, ⋃ w ∈ Finset.Icc 1 m₀,
        {ω | w ∈ H ω} ∩ {ω | (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
      Finset.mem_Icc, exists_prop]
    exact ⟨fun ⟨u, hu, w, hw, h⟩ ↦ let h' := Finset.mem_Icc.mp (hH_sub ω hw)
      ⟨u, hu, w, ⟨h'.1, h'.2.trans (paVertexCount_le_of_pos hm₀ ω)⟩, hw, h⟩,
      fun ⟨u, hu, w, _, hw, h⟩ ↦ ⟨u, hu, w, hw, h⟩⟩]
  refine Finset.measurableSet_biUnion _ fun u hu ↦ Finset.measurableSet_biUnion _ fun w hw ↦ ?_
  have : u < j := Finset.mem_range.mp hu
  exact (paFiltration.mono (Nat.sub_le_sub_right (hm.trans (Nat.le_add_right m j)) 1) _
    (hH_meas w hw)).inter (measurableSet_paGraph_isLink (by omega : m + u + 1 - 1 ≤ m + j - 1))
private lemma tendsto_measureReal_paVertexCount_bad_zero {f : ℝ → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun t : ℕ ↦ (paLaw f).real {ω | 15 * f ((g t : ℕ) : ℝ) * ((g t : ℕ) : ℝ) /
      (8 * (1 - γ)) ≤ (paVertexCount (g t) ω : ℝ)}) atTop (𝓝 0) :=
  tendsto_measureReal_zero_of_le (tendsto_exp_neg_expected_paVertexCount_div_four hγ0 hγ1 hf hg)
    (hg.eventually (eventually_measureReal_paVertexCount_ge_le hγ0 hγ1 hf))
private lemma inRES_anti_nat {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : f (b : ℝ) ≤ f (a : ℝ) :=
  (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).1 (Set.mem_Ici.mpr (by exact_mod_cast ha))
    (Set.mem_Ici.mpr (by exact_mod_cast (ha.trans hab))) (by exact_mod_cast hab)
private lemma tendsto_exp_neg_const_mul {α : Type*} {l : Filter α} {u : α → ℝ}
    (hu : Tendsto u l atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ Real.exp (-c * u x)) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp (hu.const_mul_atTop hc)).congr
    fun _ ↦ by dsimp only [Function.comp_apply]; ring)
private lemma tendsto_const_mul_nat {c : ℕ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ c * t) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ht ↦ ht.trans (Nat.le_mul_of_pos_left _ hc)⟩

/-! ### 4. Asymptotically almost sure graph properties -/

/-- Quantitative lower bound on the probability that `G_t(f)` satisfies `GraphProp1`. -/
theorem lemma_p1 {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ)
    (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ)) :
    ∃ C_f > 0, ∀ (r : ℕ), 2 ≤ r → ∀ {a : ℕ → ℝ}, Tendsto a atTop atTop →
      ∀ᶠ t : ℕ in atTop,
        1 - Real.exp (-C_f * scaleH f γ C₁ C₂ r (a t)) -
            Real.exp (-(∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4) ≤
          (paLaw f).real {ω | GraphProp1 f γ C₁ C₂ r a t (paGraph t ω)
            (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)} := by
  have hC₂ := hC₁.trans_le hC₁₂; have hf_edge := (inRES_iff.mp hf).1
  obtain ⟨C_deg, hCdeg_pos, hdeg⟩ :=
    deg_lower_bound_all_times hf_edge (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).2
  refine ⟨C_deg / 2, half_pos hCdeg_pos, fun r _hr {a} ha_top ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_scaleH_atTop hγ0 hγ1 hf hS hC₁ hC₂ r).comp ha_top).eventually_ge_atTop 2,
    eventually_measureReal_paVertexCount_ge_le hγ0 hγ1 hf] with t ht1 hH2 hV_tail
  let H := scaleH f γ C₁ C₂ r (a t); let N := ⌊H⌋₊; change 2 ≤ H at hH2
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  let A₁ := {ω : PAOmega | ∃ i ∈ Finset.Icc 1 N, phi f t / phi f N ≤ (paDegree t i ω : ℝ)}
  let A₂ := {ω : PAOmega | (paVertexCount t ω : ℝ) < 15 * f (t : ℝ) * t / (8 * (1 - γ))}
  have hA₁_meas : MeasurableSet A₁ := (show A₁ = ⋃ i ∈ Finset.Icc 1 N,
      {ω | phi f t / phi f N ≤ (paDegree t i ω : ℝ)} by ext ω; simp [A₁]) ▸
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_le measurable_const
      ((stronglyMeasurable_paDegree_real le_rfl).mono (paFiltration.le (t - 1))).measurable
  have hA₂_meas : MeasurableSet A₂ := measurableSet_lt ((stronglyMeasurable_paVertexCount_real
    le_rfl).mono (paFiltration.le (t - 1))).measurable measurable_const
  have hA₁_compl : (paLaw f).real A₁ᶜ ≤ Real.exp (-(C_deg / 2) * H) := by
    rw [measureReal_compl hA₁_meas, probReal_univ]
    linarith [(hdeg N hN1).trans (measureReal_mono fun _ h ↦ h t ht1),
      Real.exp_le_exp.mpr (by nlinarith [Nat.lt_floor_add_one H] : -C_deg * N ≤ -(C_deg / 2) * H)]
  have hA₂_compl : (paLaw f).real A₂ᶜ ≤
      Real.exp (-(∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4) := by
    rwa [show A₂ᶜ = {ω | 15 * f (t : ℝ) * t / (8 * (1 - γ)) ≤ (paVertexCount t ω : ℝ)} by
      ext ω; simp [A₂, not_lt]]
  have hsub : A₁ ∩ A₂ ⊆ {ω | GraphProp1 f γ C₁ C₂ r a t (paGraph t ω)
      (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)} := by
    rintro ω ⟨⟨vStar, hv_mem, hv_deg⟩, hω₂⟩; rw [Set.mem_ofPred_eq, graphProp1_iff]
    have hv_le : vStar ≤ paVertexCount t ω := by_contra fun hnot ↦ by
      have hp : (0 : ℝ) < paDegree t vStar ω :=
        (div_pos (phi_pos hf_edge ht1) (phi_pos hf_edge hN1)).trans_le hv_deg
      simp [paDegree_eq_zero_of_lt ω (Or.inr (lt_of_not_ge hnot))] at hp
    refine ⟨(card_Icc_one_eq _).symm ▸ hω₂.le, vStar, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hv_mem).1, hv_le⟩, graphDegree_paGraph ht1 vStar ω ▸ (div_le_div₀
        (phi_pos hf_edge ht1).le (hC_bnd t ht1).1 (phi_pos hf_edge hN1) ((hC_bnd N hN1).2.trans
          (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hC₂.le))).trans hv_deg⟩
  have hcompl := measureReal_compl (hA₁_meas.inter hA₂_meas) (μ := paLaw f)
  rw [probReal_univ, Set.compl_inter] at hcompl
  exact (by linarith [measureReal_union_le A₁ᶜ A₂ᶜ (μ := paLaw f)] :
    1 - Real.exp (-(C_deg / 2) * H) - Real.exp (-(∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4)
      ≤ (paLaw f).real (A₁ ∩ A₂)).trans (measureReal_mono hsub)

/-- `G_t(f)` satisfies `GraphProp1` with probability tending to `1` as `t → ∞`. -/
theorem tendsto_measureReal_graphProp1_one {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ))
    (r : ℕ) (hr : 2 ≤ r) {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop) :
    Tendsto (fun t : ℕ ↦ (paLaw f).real {ω | GraphProp1 f γ C₁ C₂ r a t (paGraph t ω)
      (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)}) atTop (𝓝 1) := by
  obtain ⟨C_f, hCf, hbound⟩ := lemma_p1 hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds (hbound r hr ha_top)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  simpa only [sub_zero, Function.comp_apply, id_eq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_exp_neg_const_mul ((tendsto_scaleH_atTop hγ0 hγ1 hf hS hC₁
      (hC₁.trans_le hC₁₂) r).comp ha_top) hCf)).sub
    (tendsto_exp_neg_expected_paVertexCount_div_four hγ0 hγ1 hf tendsto_id)

private lemma prob_no_link_block_le (f : ℝ → ℝ) {t m j : ℕ} (ht : 1 ≤ t) (htm : t ≤ m)
    (hj : 1 ≤ j) (vStarFn : PAOmega → ℕ) (hv_meas : Measurable[paFiltration (m - 1)] vStarFn)
    (hv_bnd : ∀ ω, 1 ≤ vStarFn ω ∧ vStarFn ω ≤ paVertexCount t ω) (E_good : Set PAOmega)
    (hE_meas : MeasurableSet[paFiltration (m - 1)] E_good)
    (hE_sub : E_good ⊆ {ω | j ≤ paVertexCount t ω}) {p_link : ℝ} (hp1 : p_link ≤ 1)
    (hstep_p : ∀ u < t, ∀ᵐ ω ∂(paLaw f), ω ∈ E_good → IsValidPATraj ω →
      p_link ≤ (1 - paStepProb f (m + u - 1)) * ((paDegree (m + u) j ω : ℝ) *
        (paDegree (m + u) (vStarFn ω) ω : ℝ) / (4 * ((m + u : ℕ) : ℝ) ^ 2))) :
    (paLaw f).real (E_good ∩ {ω | ∀ u ∈ Finset.range t,
        ¬ (paGraph (m + u + 1) ω).IsLink (m + u + 1) j (vStarFn ω)}) ≤ (1 - p_link) ^ t := by
  classical
  let linkInd : ℕ → PAOmega → ℝ := fun u ω ↦ @ite ℝ
    ((paGraph (m + u + 1) ω).IsLink (m + u + 1) j (vStarFn ω)) (Classical.propDecidable _) 1 0
  let Z : ℕ → PAOmega → ℝ :=
    Nat.rec (E_good.indicator (fun _ ↦ (1 : ℝ))) (fun u z ω ↦ z ω * (1 - linkInd u ω))
  have hlink_meas : ∀ u, Measurable[paFiltration (m + u)] (linkInd u) := fun u ↦
    measurable_paIsLink_ite measurable_const (hv_meas.mono (paFiltration.mono (by omega)) le_rfl)
  have hZ_ok : ∀ u, StronglyMeasurable[paFiltration (m + u - 1)] (Z u) ∧
      (∀ ω, 0 ≤ Z u ω ∧ Z u ω ≤ 1) ∧ (∀ ω, ω ∉ E_good → Z u ω = 0) :=
    Nat.rec ⟨(measurable_const.indicator hE_meas).stronglyMeasurable,
        fun ω ↦ by by_cases h : ω ∈ E_good <;> simp [Z, h], fun ω h ↦ Set.indicator_of_notMem h _⟩
      fun u ih ↦ by
        have h01 : ∀ ω, 0 ≤ 1 - linkInd u ω ∧ 1 - linkInd u ω ≤ 1 := fun ω ↦ by
          dsimp only [linkInd]; split_ifs <;> norm_num
        exact ⟨(ih.1.mono (paFiltration.mono (by omega : m + u - 1 ≤ m + u))).mul
            (measurable_const.sub (hlink_meas u)).stronglyMeasurable,
          fun ω ↦ ⟨mul_nonneg (ih.2.1 ω).1 (h01 ω).1, (mul_le_mul (ih.2.1 ω).2 (h01 ω).2
            (h01 ω).1 zero_le_one).trans_eq (one_mul 1)⟩,
          fun ω hω ↦ by change Z u ω * (1 - linkInd u ω) = 0; rw [ih.2.2 ω hω, zero_mul]⟩
  have hZ_int : ∀ u, Integrable (Z u) (paLaw f) := fun u ↦ Integrable.of_bound
    ((hZ_ok u).1.mono (paFiltration.le _)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg ((hZ_ok u).2.1 ω).1]; exact ((hZ_ok u).2.1 ω).2)
  have hZ_exp : ∀ u ≤ t, ∫ ω, Z u ω ∂(paLaw f) ≤ (1 - p_link) ^ u := Nat.rec (fun _ ↦ by
      rw [pow_zero]; exact (integral_indicator_one (paFiltration.le (m - 1) _ hE_meas) :
        ∫ ω, Z 0 ω ∂(paLaw f) = (paLaw f).real E_good) ▸ measureReal_le_one) fun u ih hu ↦ by
    let s := m + u; have hs : 1 ≤ s := by omega
    let jC ω := min j (paVertexCount s ω); let vC ω := min (vStarFn ω) (paVertexCount s ω)
    have hjC_m : Measurable[paFiltration (s - 1)] jC :=
      measurable_const.min (measurable_paVertexCount le_rfl)
    have hvC_m : Measurable[paFiltration (s - 1)] vC := (hv_meas.mono (paFiltration.mono
      (by omega : m - 1 ≤ s - 1)) le_rfl).min (measurable_paVertexCount le_rfl)
    let linkIndC : PAOmega → ℝ := fun ω ↦
      @ite ℝ ((paGraph (s + 1) ω).IsLink (s + 1) (jC ω) (vC ω)) (Classical.propDecidable _) 1 0
    have hlinkC_int : Integrable linkIndC (paLaw f) := Integrable.of_bound
      ((measurable_paIsLink_ite (hjC_m.mono (paFiltration.mono (by omega : s - 1 ≤ s)) le_rfl)
        (hvC_m.mono (paFiltration.mono (by omega : s - 1 ≤ s)) le_rfl)).mono (paFiltration.le s)
          le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        dsimp only [linkIndC]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hC_eq : ∀ {ω}, IsValidPATraj ω → ω ∈ E_good → jC ω = j ∧ vC ω = vStarFn ω :=
      fun {ω} hω hE ↦ ⟨min_eq_left ((hE_sub hE).trans (hω.paVertexCount_mono ht (by omega :
        t ≤ s))), min_eq_left ((hv_bnd ω).2.trans (hω.paVertexCount_mono ht (by omega : t ≤ s)))⟩
    have hZ_ae : Z (u + 1) =ᵐ[paLaw f] fun ω ↦ Z u ω * (1 - linkIndC ω) :=
      (paLaw_validTraj f).mono fun ω hω ↦ by
        change Z u ω * (1 - linkInd u ω) = Z u ω * (1 - linkIndC ω)
        by_cases hE : ω ∈ E_good
        · dsimp only [linkInd, linkIndC]; rw [(hC_eq hω hE).1, (hC_eq hω hE).2]
        · rw [(hZ_ok u).2.2 ω hE, zero_mul, zero_mul]
    have hce_le : (paLaw f)[fun ω ↦ Z u ω * (1 - linkIndC ω) | paFiltration (s - 1)] ≤ᵐ[paLaw f]
        fun ω ↦ (1 - p_link) * Z u ω := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hZ_ok u).1
          ((hZ_int (u + 1)).congr hZ_ae) ((integrable_const 1).sub hlinkC_int),
        condExp_sub (integrable_const (μ := paLaw f) (1 : ℝ)) hlinkC_int (paFiltration (s - 1)),
        condExp_paGraph_isLink_singleton_ge f hs jC vC hjC_m hvC_m
          (fun ω ↦ ⟨le_min hj (paVertexCount_pos s ω), min_le_right _ _⟩)
          (fun ω ↦ ⟨le_min (hv_bnd ω).1 (paVertexCount_pos s ω), min_le_right _ _⟩),
        hstep_p u hu, paLaw_validTraj f] with ω h1 h2 h3 h4 hω
      change (paLaw f)[Z u * fun ω ↦ 1 - linkIndC ω | paFiltration (s - 1)] ω ≤ _
      rw [h1, Pi.mul_apply, show (fun ω ↦ 1 - linkIndC ω) = (fun _ ↦ 1) - linkIndC from rfl,
        h2, Pi.sub_apply, condExp_const (paFiltration.le (s - 1)) 1]; dsimp only [s] at h3 ⊢
      by_cases hE : ω ∈ E_good
      · rw [(hC_eq hω hE).1, (hC_eq hω hE).2] at h3
        exact (mul_le_mul_of_nonneg_left (by linarith [(h4 hE hω).trans h3])
          ((hZ_ok u).2.1 ω).1).trans_eq (mul_comm _ _)
      · rw [(hZ_ok u).2.2 ω hE, zero_mul, mul_zero]
    exact (integral_congr_ae hZ_ae).trans_le (((integral_condExp
      (paFiltration.le (s - 1))).symm.trans_le (integral_mono_ae integrable_condExp
        ((hZ_int u).const_mul _) hce_le)).trans_eq (integral_const_mul _ _) |>.trans
        ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hu)) (sub_nonneg.mpr hp1)).trans_eq
          (pow_succ' _ _).symm))
  let B := E_good ∩
    {ω | ∀ u ∈ Finset.range t, ¬ (paGraph (m + u + 1) ω).IsLink (m + u + 1) j (vStarFn ω)}
  have hB_meas : MeasurableSet B := (paFiltration.le (m - 1) _ hE_meas).inter ((show
      {ω | ∀ u ∈ Finset.range t, ¬ (paGraph (m + u + 1) ω).IsLink (m + u + 1) j (vStarFn ω)} =
      ⋂ u ∈ Finset.range t, (fun ω ↦ linkInd u ω) ⁻¹' {0} by ext ω; simp [linkInd]) ▸
    Finset.measurableSet_biInter _ fun u _ ↦
      ((hlink_meas u).mono (paFiltration.le (m + u)) le_rfl) (measurableSet_singleton 0))
  have hB_le : B.indicator (fun _ ↦ (1 : ℝ)) ≤ Z t := fun ω ↦ by
    by_cases hω : ω ∈ B
    · have hZ_eq : ∀ u ≤ t, Z u ω = 1 := Nat.rec (fun _ ↦ Set.indicator_of_mem hω.1 _)
        fun u ih hu ↦ by
          change Z u ω * (1 - linkInd u ω) = 1; dsimp only [linkInd]
          rw [ih (Nat.le_of_lt hu), ite_eq_right_iff.mpr fun hp ↦
            absurd hp (hω.2 u (Finset.mem_range.mpr hu)), sub_zero, mul_one]
      rw [Set.indicator_of_mem hω, hZ_eq t le_rfl]
    · rw [Set.indicator_of_notMem hω]; exact ((hZ_ok t).2.1 ω).1
  exact ((integral_indicator_one hB_meas).symm.trans_le (integral_mono
    ((integrable_const 1).indicator hB_meas) (hZ_int t) hB_le)).trans (hZ_exp t le_rfl)

private lemma bpEdgeCount_ge_of_block_hits {ω : PAOmega} (hω : IsValidPATraj ω)
    {r L m : ℕ} (hm : (r + 1) * L ≤ m) {H : Finset ℕ} {v : ℕ}
    (hhit : ∀ k < r, ∃ u < L, ∃ w ∈ H,
      (paGraph ((k + 1) * L + u + 1) ω).IsLink ((k + 1) * L + u + 1) v w) :
    r ≤ bpEdgeCount (paGraph m ω) (Finset.Icc 1 m) H v := by
  classical
  choose u_fn hu_fn w_fn hw using hhit; rw [bpEdgeCount_eq_card_filter]
  let fEdge : {k // k ∈ Finset.range r} → ℕ :=
    fun k ↦ (k.1 + 1) * L + u_fn k.1 (Finset.mem_range.mp k.2) + 1
  have hf_sub : (Finset.range r).attach.image fEdge ⊆
      (Finset.Icc 1 m).filter (fun e ↦ ∃ w ∈ H, (paGraph m ω).IsLink e v w) := by
    intro e he; obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp he
    have hk_lt := Finset.mem_range.mp hk; have hu_lt := hu_fn k hk_lt; have hspec := hw k hk_lt
    have he_le : fEdge ⟨k, hk⟩ ≤ m := by dsimp only [fEdge]; nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [fEdge]; omega, he_le⟩,
      w_fn k hk_lt, hspec.1, hω.paGraph_isLink_mono (by dsimp only [fEdge]; omega) he_le hspec.2⟩
  have hinj : Function.Injective fEdge := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq ↦ by
    have := hu_fn k₁ (Finset.mem_range.mp hk₁); have := hu_fn k₂ (Finset.mem_range.mp hk₂)
    dsimp only [fEdge] at heq; rcases lt_trichotomy k₁ k₂ with h | rfl | h <;>
      first | rfl | (have := Nat.mul_le_mul_right L (Nat.succ_le_succ h); nlinarith)
  exact ((Finset.card_image_of_injective _ hinj).trans
    (by rw [Finset.card_attach, Finset.card_range])).symm.trans_le (Finset.card_le_card hf_sub)

/-- `G_{(r+1)t}(f)` satisfies `GraphProp2` with probability tending to `1`. -/
theorem lemma_p2 {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ)
    (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ))
    (r : ℕ) (hr : 2 ≤ r) {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (haL : SatisfiesCondL f a) :
    Tendsto (fun t : ℕ ↦ (paLaw f).real
      {ω | GraphProp2 f γ C₁ C₂ r a t (paGraph ((r + 1) * t) ω)
        (Finset.Icc 1 (paVertexCount ((r + 1) * t) ω)) (Finset.Icc 1 ((r + 1) * t))})
      atTop (𝓝 1) := by
  have hC₂ := hC₁.trans_le hC₁₂; have hf_edge := (inRES_iff.mp hf).1
  have hf_lim := (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).2
  let Q₁ : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → ℕ → Prop := fun t G V E v ↦
    v ∈ V ∧ C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E v : ℝ)
  let vStarFn : ℕ → PAOmega → ℕ := fun t ↦ paWitness t 1 (Q₁ t)
  let p1HState : (t : ℕ) → PAState (t - 1) → Finset ℕ := fun t s ↦ (Finset.Icc 1
    (paVertexCount t (liftState s))).filter (fun j ↦ scaleG f γ (t : ℝ) ≤ (paDegree t j
    (liftState s) : ℝ))
  let p1High : ℕ → PAOmega → Finset ℕ := fun t ω ↦ p1HState t (ω (t - 1))
  have hp1High_eq : ∀ t ω, p1High t ω = (Finset.Icc 1 (paVertexCount t ω)).filter
      (fun j ↦ scaleG f γ (t : ℝ) ≤ (paDegree t j ω : ℝ)) := fun t ω ↦ by
    ext j; simp only [p1High, p1HState, Finset.mem_filter, Finset.mem_Icc,
      ← paVertexCount_eq_liftState, ← paDegree_eq_liftState]
  let E₁ : ℕ → Set PAOmega := fun t ↦ {ω | GraphProp1 f γ C₁ C₂ r a t (paGraph t ω)
    (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)}
  let noBlk : ℕ → ℕ → ℕ → Set PAOmega := fun t j k ↦ E₁ t ∩ {ω | j ∈ p1High t ω} ∩ {ω | ∀ u ∈
    Finset.range t, ¬ (paGraph (k * t + u + 1) ω).IsLink (k * t + u + 1) j (vStarFn t ω)}
  let LinkBad : ℕ → Set PAOmega := fun t ↦
    ⋃ j ∈ Finset.Icc 1 t, ⋃ k ∈ Finset.Ico 1 (r + 1), noBlk t j k
  have hLinkBad_le : ∀ᶠ t : ℕ in atTop,
      (paLaw f).real (LinkBad t) ≤ (r : ℝ) * (t : ℝ) ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 64, ha_top.eventually_ge_atTop 2,
      (hf_lim.comp tendsto_natCast_atTop_atTop).eventually
        ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9)).mono fun _ h ↦ h.le),
      haL.2.1.and haL.2.2] with t ht64 ha2 hft hL
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    let p_link : ℝ := (4 / 3 : ℝ) * Real.log (t : ℝ) / (t : ℝ)
    have hp1 : p_link ≤ 1 := (div_le_one ht_pos).mpr <| by
      have hu8 := Real.le_sqrt_of_sq_le (by exact_mod_cast ht64 : (8 : ℝ) ^ 2 ≤ t)
      have hsq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt ht_pos.le
      have hlt := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt (t : ℝ))
      have hlog_u : Real.log (t : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
        conv_lhs => rw [← hsq, Real.log_pow]
        push_cast; linarith
      nlinarith
    have hsingle_le : ∀ j ∈ Finset.Icc 1 t, ∀ k ∈ Finset.Ico 1 (r + 1),
        (paLaw f).real (noBlk t j k) ≤ (t : ℝ) ^ (-(4 / 3 : ℝ)) := fun j hj k hk ↦ by
      have htm : t ≤ k * t := Nat.le_mul_of_pos_left t (Finset.mem_Ico.mp hk).1
      have htk_sub : t - 1 ≤ k * t - 1 := Nat.sub_le_sub_right htm 1
      have hstep : ∀ u < t, ∀ᵐ ω ∂(paLaw f), ω ∈ E₁ t ∩ {ω | j ∈ p1High t ω} → IsValidPATraj ω →
          p_link ≤ (1 - paStepProb f (k * t + u - 1)) * ((paDegree (k * t + u) j ω : ℝ) *
            (paDegree (k * t + u) (vStarFn t ω) ω : ℝ) / (4 * ((k * t + u : ℕ) : ℝ) ^ 2)) :=
        fun u _ ↦ ae_of_all _ fun ω ⟨hE1, hjH⟩ hω ↦ by
          rw [Set.mem_ofPred_eq, hp1High_eq] at hjH
          let s := k * t + u; have hts : t ≤ s := htm.trans (Nat.le_add_right _ _)
          have hsr : s ≤ (r + 1) * t := by
            have := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2; dsimp only [s]; nlinarith
          have hf_step : (8 / 9 : ℝ) ≤ 1 - paStepProb f (s - 1) := by
            rw [paStepProb_sub_one_eq hf_edge (ht1.trans hts)]
            linarith [inRES_anti_nat hf ht1 (by omega : t ≤ s + 1), show f (t : ℝ) ≤ 1 / 9 from hft]
          have hdj_ge : scaleG f γ (t : ℝ) ≤ (paDegree s j ω : ℝ) :=
            (Finset.mem_filter.mp hjH).2.trans (by exact_mod_cast hω.paDegree_mono ht1 hts j)
          have hdv_ge : C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤
              (paDegree s (vStarFn t ω) ω : ℝ) :=
            (graphDegree_paGraph ht1 _ ω ▸ (paWitness_spec 1 (Q₁ t)
              (graphProp1_iff.mp hE1).2).2).trans (by exact_mod_cast hω.paDegree_mono ht1 hts _)
          have hs_sq : 4 * ((s : ℝ) ^ 2) ≤ 4 * (((r + 1 : ℝ) ^ 2) * (t : ℝ) ^ 2) := by
            have : (s : ℝ) ≤ ((r : ℝ) + 1) * t := by exact_mod_cast hsr
            nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ _)]
          have ha1 : 1 < a t := by linarith
          have hft_pos := hf.pos_of_one_le (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)
          have hsg := scaleG_pos hγ1 hf (x := (t : ℝ)) (by exact_mod_cast ht1)
          have hsh := scaleH_pos hγ1 hf hC₁ hC₂ r ha1
          have hdiv_ge := div_le_div₀ (by positivity) (mul_le_mul hf_step (mul_le_mul hdj_ge
            hdv_ge (by positivity) (by positivity)) (by positivity) (by linarith))
            (mul_pos (by norm_num) (sq_pos_of_pos (by exact_mod_cast (ht1.trans hts)))) hs_sq
          have hid : (8 / 9 : ℝ) * (scaleG f γ (t : ℝ) * (C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂
              r (a t)))) / (4 * (((r + 1 : ℝ) ^ 2) * (t : ℝ) ^ 2)) =
              (4 / 3 : ℝ) * (f (a t) * Real.log (a t)) / (f (t : ℝ) * (t : ℝ)) := by
            simp only [scaleH_def, scaleG_def]
            field_simp [hft_pos.ne', ht_pos.ne', hC₁.ne', hC₂.ne', (sub_pos.mpr hγ1).ne',
              (hf.pos_of_one_le hL.1.1).ne', (Real.log_pos ha1).ne',
              (by positivity : (r : ℝ) + 1 ≠ 0)]; ring
          exact ((show p_link ≤ (4 / 3 : ℝ) * (f (a t) * Real.log (a t)) / (f (t : ℝ) * t) by
            dsimp only [p_link]; rw [div_le_div_iff₀ ht_pos (mul_pos hft_pos ht_pos)]
            nlinarith [hL.2]).trans hid.symm.le).trans (hdiv_ge.trans_eq (by ring))
      have hblk := prob_no_link_block_le f ht1 htm (Finset.mem_Icc.mp hj).1 (vStarFn t)
        (measurable_of_paState htk_sub (paWitnessState t 1 (Q₁ t)))
        (fun ω ↦ (paWitness_spec_or t 1 (Q₁ t) ω).elim (fun h ↦ Finset.mem_Icc.mp h.1)
          (fun h ↦ by dsimp only [vStarFn]; rw [h]; exact ⟨le_rfl, paVertexCount_pos t ω⟩))
        (E₁ t ∩ {ω | j ∈ p1High t ω}) ((paFiltration.mono htk_sub _
          (measurableSet_paGraphProp _)).inter (measurableSet_of_paState htk_sub fun s ↦ j ∈
            p1HState t s)) (fun ω hω ↦ by
              have h2 := hω.2; rw [Set.mem_ofPred_eq, hp1High_eq] at h2
              exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2) hp1 hstep
      exact hblk.trans ((pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by
        linarith [Real.add_one_le_exp (-p_link)] : 1 - p_link ≤ Real.exp (-p_link)) t).trans_eq
        (by rw [← Real.exp_nat_mul, Real.rpow_def_of_pos ht_pos]; dsimp only [p_link]
            congr 1; field_simp [ht_pos.ne']))
    refine (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun j hj ↦
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk ↦
        hsingle_le j hj k hk)).trans_eq ?_
    simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, Nat.card_Icc, nsmul_eq_mul]
    rw [mul_left_comm]; congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add ht_pos]; norm_num
  have hLinkBad_lim := tendsto_measureReal_zero_of_le (by simpa only [mul_zero] using
    (((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop).congr fun t ↦ by
        dsimp only [Pi.inv_apply, Function.comp_apply]
        rw [← Real.rpow_neg (Nat.cast_nonneg t)]).const_mul (r : ℝ))) hLinkBad_le
  refine tendsto_measureReal_one_of_sub_ae
    (tendsto_measureReal_graphProp1_one hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd r hr ha_top)
    (tendsto_measureReal_union_zero (tendsto_measureReal_paVertexCount_bad_zero hγ0 hγ1 hf
      (tendsto_const_mul_nat (Nat.succ_pos r))) hLinkBad_lim) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht1
  filter_upwards [paLaw_validTraj f] with ω hω hE1 hnotBad
  let m := (r + 1) * t; have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
  have htm : t ≤ m := Nat.le_mul_of_pos_left t (Nat.succ_pos r)
  let vStar := vStarFn t ω; let H := p1High t ω
  have hv1 := paWitness_spec 1 (Q₁ t) (graphProp1_iff.mp hE1).2
  have hH_sub_t : H ⊆ Finset.Icc 1 (paVertexCount t ω) := by
    dsimp only [H]; rw [hp1High_eq]; exact Finset.filter_subset _ _
  have hV_mono := Finset.Icc_subset_Icc_right (a := 1) (hω.paVertexCount_mono ht1 htm)
  rw [graphProp2_iff]
  refine ⟨(card_Icc_one_eq _).symm ▸ le_of_not_ge fun hv ↦ hnotBad (Or.inl hv), vStar,
    hV_mono hv1.1, hv1.2.trans (graphDegree_paGraph_mono hω ht1 htm vStar),
    H, hH_sub_t.trans hV_mono, ?_, ?_⟩
  · let Vt := Finset.Icc 1 (paVertexCount t ω)
    have hsum_split : ∑ v ∈ Vt \ H, (paDegree t v ω : ℝ) + ∑ v ∈ H, (paDegree t v ω : ℝ) =
        2 * (t : ℝ) := by
      rw [← (by exact_mod_cast sum_paDegree_eq ht1 ω : ∑ v ∈ Vt, (paDegree t v ω : ℝ) = 2 * t)]
      exact_mod_cast Finset.sum_sdiff hH_sub_t
    have hrest_le : ∑ v ∈ Vt \ H, (paDegree t v ω : ℝ) ≤ 15 * (t : ℝ) / 8 := by
      have hterm : ∀ v ∈ Vt \ H, (paDegree t v ω : ℝ) ≤ scaleG f γ (t : ℝ) := fun v hv ↦
        le_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hv).2 (by
          dsimp only [H]; rw [hp1High_eq]
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hle⟩)
      have hft_ne := (hf.pos_of_one_le (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)).ne'
      have hcard_le : (#(Vt \ H) : ℝ) ≤ 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans (graphProp1_iff.mp hE1).1
      exact ((Finset.sum_le_sum hterm).trans_eq (by simp)).trans ((mul_le_mul_of_nonneg_right
        hcard_le (scaleG_pos hγ1 hf (x := (t : ℝ)) (by exact_mod_cast ht1)).le).trans_eq
        (by rw [scaleG_def]; field_simp [hft_ne, (sub_pos.mpr hγ1).ne']))
    refine (by linarith : (t : ℝ) / 8 ≤ ∑ v ∈ H, (paDegree t v ω : ℝ)).trans
      (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [graphDegree_paGraph hm1 v ω]; exact_mod_cast hω.paDegree_mono ht1 htm v
  · intro j hj; have hj_mem := Finset.mem_Icc.mp (hH_sub_t hj)
    refine bpEdgeCount_ge_of_block_hits hω le_rfl fun k _ ↦ by_contra fun hnone ↦ by
      push Not at hnone; apply hnotBad ∘ Or.inr
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_mem.1,
        hj_mem.2.trans (paVertexCount_le_of_pos ht1 ω)⟩, Set.mem_iUnion₂.mpr ⟨k + 1,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨⟨hE1, hj⟩, fun u hu hlk ↦
            hnone u (Finset.mem_range.mp hu) vStar (Finset.mem_singleton_self _) hlk⟩⟩⟩

private def P2Pred (f : ℝ → ℝ) (γ C₁ C₂ : ℝ) (r : ℕ) (a : ℕ → ℝ) (t : ℕ)
    (G : Graph ℕ ℕ) (V E : Finset ℕ) (p : ℕ × Finset ℕ) : Prop :=
  p.1 ∈ V ∧ C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E p.1 : ℝ) ∧
    p.2 ⊆ V ∧ (t : ℝ) / 8 ≤ ∑ v ∈ p.2, (graphDegree G E v : ℝ) ∧
    ∀ v ∈ p.2, r ≤ bpEdgeCount G E {p.1} v

private lemma block_edge_gain_step {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ)
    {t r m : ℕ} (ht1 : 1 ≤ t) (hr2 : 2 ≤ r) (hm₀ : (r + 1) * t ≤ m)
    (hmL : m + (r + 1) * t ≤ (r + 1) ^ 2 * t) (hft : f (t : ℝ) ≤ 1 / 2)
    (H : PAOmega → Finset ℕ) (hH_sub : ∀ ω, H ω ⊆ Finset.Icc 1 (paVertexCount ((r + 1) * t) ω))
    (hH_meas : ∀ b, MeasurableSet[paFiltration ((r + 1) * t - 1)] {ω | b ∈ H ω})
    (hH_disj : ∀ ω, Disjoint (paDegOneSet ((r + 1) * t) ω) (H ω)) (B₀ B₁ : PAOmega → Finset ℕ)
    (hB₀_sub : ∀ ω, B₀ ω ⊆ paDegOneSet ((r + 1) * t) ω)
    (hB₀_meas : ∀ a, MeasurableSet[paFiltration (m - 1)] {ω | a ∈ B₀ ω})
    (hB₁_eq : ∀ ω v, v ∈ B₁ ω ↔ v ∈ B₀ ω ∧ ∃ u ∈ Finset.range ((r + 1) * t), ∃ w ∈ H ω,
      (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w)
    (G_prev : Set PAOmega) (hG_meas : MeasurableSet[paFiltration (m - 1)] G_prev)
    (hG_Hdeg : ∀ ω ∈ G_prev, (t : ℝ) / 8 ≤ ∑ v ∈ H ω, (paDegree ((r + 1) * t) v ω : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hG_B₀ : ∀ ω ∈ G_prev, θ * f (t : ℝ) * t ≤ (#(B₀ ω) : ℝ)) :
    (paLaw f).real (G_prev ∩
      {ω | (#(B₁ ω) : ℝ) < (θ / (128 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t}) ≤
      Real.exp (-(θ / (512 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t) := by
  classical
  have hf_edge := (inRES_iff.mp hf).1; let m₀ := (r + 1) * t
  have hm₀1 : 1 ≤ m₀ := Nat.mul_pos (Nat.succ_pos r) ht1
  have htm : t ≤ m := (Nat.le_mul_of_pos_left t (Nat.succ_pos r)).trans hm₀
  have hB₀_Icc : ∀ ω, B₀ ω ⊆ Finset.Icc 1 (paVertexCount m₀ ω) :=
    fun ω _ hv ↦ mem_Icc_of_paDegOneSet (hB₀_sub ω hv)
  let ℋ : ℕ → MeasurableSpace PAOmega := fun j ↦ paFiltration (m + j - 1)
  have hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1) := fun j ↦ paFiltration.mono (by omega)
  let A_avail : ℕ → PAOmega → Finset ℕ := fun j ω ↦ (B₀ ω).filter fun v ↦
    ∀ u ∈ Finset.range j, ¬ ∃ w ∈ H ω, (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w
  have hAv_meas : ∀ j v, MeasurableSet[ℋ j] {ω | v ∈ A_avail j ω} := fun j v ↦
    (show {ω | v ∈ A_avail j ω} = {ω | v ∈ B₀ ω} ∩ {ω | ∃ u ∈ Finset.range j, ∃ w ∈ H ω,
        (paGraph (m + u + 1) ω).IsLink (m + u + 1) v w}ᶜ by ext ω; simp [A_avail]) ▸
      (paFiltration.mono (by omega : m - 1 ≤ m + j - 1) _ (hB₀_meas v)).inter
        (measurableSet_exists_isLink_block hm₀1 hm₀ H hH_sub (fun w _ ↦ hH_meas w) v).compl
  let StepGood : ℕ → Set PAOmega := fun j ↦
    G_prev ∩ {ω | (θ / 2) * f (t : ℝ) * t ≤ (#(A_avail j ω) : ℝ)}
  have hStep_meas : ∀ j, MeasurableSet[ℋ j] (StepGood j) := fun j ↦
    (paFiltration.mono (by omega : m - 1 ≤ m + j - 1) _ hG_meas).inter (measurableSet_le
      measurable_const (measurable_card_finset_vc hm₀1
        (fun ω ↦ (Finset.filter_subset _ _).trans (hB₀_Icc ω)) (fun v _ ↦ hAv_meas j v)))
  let A := stoppedEvent StepGood
  let A_c : ℕ → PAOmega → Finset ℕ := fun j ω ↦ (A_avail j ω).filter (· ≤ paVertexCount (m + j) ω)
  let H_c : ℕ → PAOmega → Finset ℕ := fun j ω ↦ (H ω).filter (· ≤ paVertexCount (m + j) ω)
  let J : ℕ → PAOmega → ℝ := fun j ω ↦
    @ite ℝ (∃ a ∈ A_c j ω, ∃ b ∈ H_c j ω, (paGraph (m + j + 1) ω).IsLink (m + j + 1) a b)
      (@Finset.decidableExistsAndFinsetCoe _ (A_c j ω) _ fun _ ↦
        @Finset.decidableExistsAndFinsetCoe _ (H_c j ω) _ fun _ ↦ Classical.propDecidable _) 1 0
  have hAc_m : ∀ j {n}, m + j - 1 ≤ n → ∀ a, MeasurableSet[paFiltration n] {ω | a ∈ A_c j ω} :=
    fun j _ hjn a ↦ measurableSet_filter_le_vc hjn a (paFiltration.mono hjn _ (hAv_meas j a))
  have hHc_m : ∀ j {n}, m + j - 1 ≤ n → ∀ b, MeasurableSet[paFiltration n] {ω | b ∈ H_c j ω} :=
    fun _ _ hjn b ↦ measurableSet_filter_le_vc hjn b (paFiltration.mono
      ((Nat.sub_le_sub_right (hm₀.trans (by omega)) 1).trans hjn) _ (hH_meas b))
  have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := fun j ↦ by
    rw [show ℋ (j + 1) = paFiltration (m + j) from congrArg paFiltration (by omega)]
    exact (measurable_paIsLink_disjoint_ite (A_c j) (H_c j) (fun a _ ↦ hAc_m j (by omega) a)
      (fun b _ ↦ hHc_m j (by omega) b)).stronglyMeasurable
  have hJ01 : ∀ j, ∀ᵐ ω ∂(paLaw f), J j ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ ae_of_all _ fun ω ↦ by dsimp only [J]; split_ifs <;> norm_num
  have ht_pos : (0 : ℝ) < t := by positivity
  have hft_pos := hf.pos_of_one_le (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)
  let p := θ * f (t : ℝ) / (64 * ((r : ℝ) + 1) ^ 4); let ε := p / 2
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr <| by
    have := pow_le_pow_left₀ zero_le_three (by exact_mod_cast Nat.succ_le_succ hr2 :
      (3 : ℝ) ≤ r + 1) 4
    norm_num at this; nlinarith
  have hcond : ∀ j < m₀, ∀ᵐ ω ∂(paLaw f), ω ∈ A (j + 1) → p ≤ (paLaw f)[J j | ℋ j] ω := by
    intro j _; have hmj1 : 1 ≤ m + j := by omega
    filter_upwards [condExp_paGraph_isLink_disjoint_ge f hmj1 (A_c j) (H_c j)
      (fun a _ ↦ hAc_m j le_rfl a) (fun b _ ↦ hHc_m j le_rfl b)
      (fun ω a ha ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hB₀_Icc ω (Finset.mem_filter.mp
        (Finset.mem_filter.mp ha).1).1)).1, (Finset.mem_filter.mp ha).2⟩)
      (fun ω b hb ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hH_sub ω
        (Finset.mem_filter.mp hb).1)).1, (Finset.mem_filter.mp hb).2⟩)
      (fun ω ↦ Finset.disjoint_left.mpr fun v hA hH ↦ Finset.disjoint_left.mp (hH_disj ω)
        (hB₀_sub ω (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1)
        (Finset.mem_filter.mp hH).1), paLaw_validTraj f] with ω hce hω hωA
    have hωS := mem_stoppedEvent_iff.mp hωA j (Nat.lt_succ_self j)
    have hV_mono := hω.paVertexCount_mono hm₀1 (hm₀.trans (Nat.le_add_right m j))
    have hsumA : (θ / 2) * f (t : ℝ) * t ≤ ∑ a ∈ A_c j ω, (paDegree (m + j) a ω : ℝ) := by
      dsimp only [A_c]; rw [Finset.filter_eq_self.mpr fun v hv ↦
        (Finset.mem_Icc.mp (hB₀_Icc ω (Finset.mem_filter.mp hv).1)).2.trans hV_mono]
      refine hωS.2.trans ((by simp : (#(A_avail j ω) : ℝ) = ∑ _ ∈ A_avail j ω, (1 : ℝ)).symm ▸
        Finset.sum_le_sum fun a ha ↦ ?_)
      exact_mod_cast ((mem_paDegOneSet _ _ _).mp
        (hB₀_sub ω (Finset.mem_filter.mp ha).1)).2.2.symm.le.trans
        (hω.paDegree_mono hm₀1 (hm₀.trans (Nat.le_add_right m j)) a)
    have hsumH : (t : ℝ) / 8 ≤ ∑ b ∈ H_c j ω, (paDegree (m + j) b ω : ℝ) := by
      dsimp only [H_c]; rw [Finset.filter_eq_self.mpr fun v hv ↦
        (Finset.mem_Icc.mp (hH_sub ω hv)).2.trans hV_mono]
      exact (hG_Hdeg ω hωS.1).trans (Finset.sum_le_sum fun b _ ↦ by
        exact_mod_cast hω.paDegree_mono hm₀1 (hm₀.trans (Nat.le_add_right m j)) b)
    have hf_step : (1 / 2 : ℝ) ≤ 1 - paStepProb f (m + j - 1) := by
      rw [paStepProb_sub_one_eq hf_edge hmj1]
      linarith [inRES_anti_nat hf ht1 (htm.trans (by omega : m ≤ m + j + 1))]
    have hden_le : 2 * ((m + j : ℕ) : ℝ) ^ 2 ≤ 2 * (((r : ℝ) + 1) ^ 4 * (t : ℝ) ^ 2) := by
      have : ((m + j : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 * t := by
        exact_mod_cast (by omega : m + j ≤ m + m₀).trans hmL
      nlinarith [(Nat.cast_nonneg (m + j) : (0 : ℝ) ≤ _)]
    have hid : (1 / 2 : ℝ) * (((θ / 2) * f (t : ℝ) * t) * (t / 8)) /
        (2 * (((r : ℝ) + 1) ^ 4 * (t : ℝ) ^ 2)) = p := by
      dsimp only [p]; field_simp [ht_pos.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]; ring
    exact (hid.symm.le.trans (div_le_div₀ (by positivity) (mul_le_mul hf_step (mul_le_mul hsumA
      hsumH (by positivity) (by positivity)) (by positivity) (by linarith)) (by positivity)
      hden_le)).trans hce
  have hch := measureReal_stopped_sum_range_le_le_exp hℋ_mono (fun j ↦ paFiltration.le _) rfl
    (fun _ ↦ Set.inter_subset_left) (measurableSet_stoppedEvent' hℋ_mono hStep_meas) hJ_meas
    hJ01 hp0 hp1 (half_pos hp0).le m₀ hcond
  have hsub_ae : ∀ᵐ ω ∂(paLaw f), ω ∈ G_prev ∩
      {ω | (#(B₁ ω) : ℝ) < (θ / (128 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t} →
      ω ∈ A m₀ ∩ {ω | ∑ j ∈ Finset.range m₀, J j ω ≤ (p - ε) * m₀} := by
    filter_upwards [paLaw_validTraj f] with ω _ ⟨hωG, hB₁_lt⟩
    change (#(B₁ ω) : ℝ) < (θ / (128 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t at hB₁_lt
    have hcard_eq : (#(B₁ ω) : ℝ) + (#(A_avail m₀ ω) : ℝ) = (#(B₀ ω) : ℝ) := by
      rw [show B₁ ω = B₀ ω \ A_avail m₀ ω by
        ext v; simp only [Finset.mem_sdiff, hB₁_eq, A_avail, Finset.mem_filter, m₀]
        push Not; tauto]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hAv_anti : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → A_avail j₂ ω ⊆ A_avail j₁ ω := fun hij v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, fun u hu ↦ hv.2 u (Finset.mem_range.mpr ((Finset.mem_range.mp hu).trans_le hij))⟩
    have hAL_mem : ω ∈ A m₀ := mem_stoppedEvent_iff.mpr fun j hj ↦ ⟨hωG, by
      have hle := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (hAv_anti hj.le))
      have hr1 : (1 : ℝ) ≤ r + 1 := by exact_mod_cast Nat.succ_pos r
      have hθ_cmp : θ / (128 * ((r : ℝ) + 1) ^ 3) ≤ θ / 2 :=
        div_le_div_of_nonneg_left hθ0.le (by positivity) (by nlinarith [sq_nonneg ((r : ℝ) + 1)])
      change (θ / 2) * f (t : ℝ) * t ≤ (#(A_avail j ω) : ℝ)
      linarith [hG_B₀ ω hωG,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_cmp hft_pos.le) ht_pos.le]⟩
    have hinv : ∀ n, (#(A_avail n ω) : ℝ) + ∑ j ∈ Finset.range n, J j ω ≤ (#(B₀ ω) : ℝ) :=
      Nat.rec (by simp [A_avail]) fun n ih ↦ by
        rw [Finset.sum_range_succ]; dsimp only [J]; split_ifs with h
        · obtain ⟨a, ha_c, b, hb_c, hlink⟩ := h
          have hlt : (#(A_avail (n + 1) ω) : ℝ) + 1 ≤ (#(A_avail n ω) : ℝ) := by
            exact_mod_cast Finset.card_lt_card ((Finset.ssubset_iff_of_subset
              (hAv_anti (Nat.le_succ n))).mpr ⟨a, (Finset.mem_filter.mp ha_c).1, fun ha1 ↦
                (Finset.mem_filter.mp ha1).2 n (Finset.mem_range.mpr (Nat.lt_succ_self n))
                  ⟨b, (Finset.mem_filter.mp hb_c).1, hlink⟩⟩)
          linarith
        · have := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card (hAv_anti (Nat.le_succ n)))
          linarith
    refine ⟨hAL_mem, ?_⟩
    change ∑ j ∈ Finset.range m₀, J j ω ≤ (p - ε) * m₀
    linarith [hinv m₀, show (p - ε) * m₀ = (θ / (128 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t by
      dsimp only [p, ε, m₀]; push_cast; field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]; ring]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans (hch.trans_eq
    (congrArg Real.exp (by
      dsimp only [p, ε, m₀]; push_cast; field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]; ring)))

/-- `G_{(r+1)^2 t}(f)` satisfies `GraphProp3` with parameter `ζ₀ > 0` w.h.p. -/
theorem lemma_p3 {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ)
    (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ ζ₀ > 0, ∀ {a : ℕ → ℝ}, Tendsto a atTop atTop → SatisfiesCondL f a →
      Tendsto (fun t : ℕ ↦ (paLaw f).real
        {ω | GraphProp3 f γ C₁ C₂ r a ζ₀ t (paGraph ((r + 1) ^ 2 * t) ω)
          (Finset.Icc 1 (paVertexCount ((r + 1) ^ 2 * t) ω))
          (Finset.Icc 1 ((r + 1) ^ 2 * t))})
        atTop (𝓝 1) := by
  classical
  have hf_lim := (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).2
  let c₀ := 1 / (128 * ((r : ℝ) + 1) ^ 3); have hc₀_pos : 0 < c₀ := by positivity
  have hc₀1 : c₀ ≤ 1 := div_le_one_of_le₀ (by
    have : (1 : ℝ) ≤ r + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
    nlinarith [sq_nonneg ((r : ℝ) + 1)]) (by positivity)
  let θ : ℕ → ℝ := fun k ↦ (1 / 64 : ℝ) * c₀ ^ k
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by dsimp only [θ]; positivity
  have hθ_anti : ∀ k ≤ r, θ r ≤ θ k := fun k hk ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc₀_pos.le hc₀1 hk) (by norm_num)
  let ζ₀ := θ r; refine ⟨ζ₀, hθ_pos r, fun {a} ha_top haL ↦ ?_⟩
  let p2W := fun t ↦ paWitness ((r + 1) * t) (1, ∅) (P2Pred f γ C₁ C₂ r a t)
  let p2H : ℕ → PAOmega → Finset ℕ := fun t ω ↦ (p2W t ω).2
  have hp2H_sub : ∀ t ω, p2H t ω ⊆ Finset.Icc 1 (paVertexCount ((r + 1) * t) ω) := fun t ω ↦
    (paWitness_spec_or ((r + 1) * t) (1, ∅) (P2Pred f γ C₁ C₂ r a t) ω).elim (fun h ↦ h.2.2.1)
      (fun h ↦ by dsimp only [p2H, p2W]; rw [h]; exact Finset.empty_subset _)
  have hp2H_meas : ∀ t b, MeasurableSet[paFiltration ((r + 1) * t - 1)] {ω | b ∈ p2H t ω} :=
    fun t b ↦ measurableSet_of_paState le_rfl
      fun s ↦ b ∈ (paWitnessState ((r + 1) * t) (1, ∅) (P2Pred f γ C₁ C₂ r a t) s).2
  have hp2H_disj : ∀ t, 1 ≤ t → ∀ ω, Disjoint (paDegOneSet ((r + 1) * t) ω) (p2H t ω) :=
    fun t ht1 ω ↦ (paWitness_spec_or ((r + 1) * t) (1, ∅) (P2Pred f γ C₁ C₂ r a t) ω).elim
      (fun hp ↦ Finset.disjoint_left.mpr fun v hv₁ hvH ↦ by
        have h1 := ((mem_paDegOneSet _ _ _).mp hv₁).2.2
        have h2 : 2 ≤ paDegree ((r + 1) * t) v ω :=
          graphDegree_paGraph (by nlinarith : 1 ≤ (r + 1) * t) v ω ▸
            hr.trans ((hp.2.2.2.2 v hvH).trans (bpEdgeCount_le_graphDegree _ _ _ v))
        omega)
      (fun h ↦ by dsimp only [p2H, p2W]; rw [h]; exact Finset.disjoint_empty_right _)
  let E₂ : ℕ → Set PAOmega := fun t ↦ {ω | GraphProp2 f γ C₁ C₂ r a t (paGraph ((r + 1) * t) ω)
    (Finset.Icc 1 (paVertexCount ((r + 1) * t) ω)) (Finset.Icc 1 ((r + 1) * t))}
  let hex2 : ∀ {t ω}, ω ∈ E₂ t → ∃ p, P2Pred f γ C₁ C₂ r a t (paGraph ((r + 1) * t) ω)
      (Finset.Icc 1 (paVertexCount ((r + 1) * t) ω)) (Finset.Icc 1 ((r + 1) * t)) p := fun h ↦
    let ⟨v, hv, hd, H, h1, h2, h3⟩ := (graphProp2_iff.mp h).2; ⟨(v, H), hv, hd, h1, h2, h3⟩
  let Deg1 : ℕ → Set PAOmega := fun t ↦
    {ω | (1 / 64 : ℝ) * f (t : ℝ) * t ≤ (paDegOneCard ((r + 1) * t) ω : ℝ)}
  have hDeg1_meas : ∀ t, MeasurableSet[paFiltration ((r + 1) * t - 1)] (Deg1 t) := fun t ↦
    measurableSet_le measurable_const ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_paDegOneCard le_rfl))
  have hG₀_lim : Tendsto (fun t ↦ (paLaw f).real (E₂ t ∩ Deg1 t)) atTop (𝓝 1) :=
    tendsto_measureReal_one_of_sub_ae (lemma_p2 hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd r hr ha_top haL)
      (tendsto_measureReal_compl_zero (Eventually.of_forall fun t ↦ paFiltration.le _ _
        (hDeg1_meas t)) (by simpa [Deg1] using
          tendsto_measureReal_paDegOneCard_mul_ge_one hγ0 hγ1 hf r))
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ hE hD ↦ ⟨hE, not_not.mp hD⟩)
  let B_seq : ℕ → ℕ → PAOmega → Finset ℕ := fun t ↦
    Nat.rec (paDegOneSet ((r + 1) * t)) fun k B ω ↦ B ω |>.filter fun v ↦
      ∃ u ∈ Finset.range ((r + 1) * t), ∃ w ∈ p2H t ω,
        (paGraph ((k + 1) * ((r + 1) * t) + u + 1) ω).IsLink ((k + 1) * ((r + 1) * t) + u + 1) v w
  have hB_sub : ∀ t k ω, B_seq t k ω ⊆ paDegOneSet ((r + 1) * t) ω := fun t k ω ↦
    Nat.recOn k Finset.Subset.rfl fun _ ih ↦ (Finset.filter_subset _ _).trans ih
  have hB_meas : ∀ t k v, 1 ≤ t →
      MeasurableSet[paFiltration ((k + 1) * ((r + 1) * t) - 1)] {ω | v ∈ B_seq t k ω} := by
    intro t k v ht1; let L := (r + 1) * t; have hL1 : 1 ≤ L := Nat.mul_pos (Nat.succ_pos r) ht1
    induction k with
    | zero => simpa [B_seq] using measurableSet_mem_paDegOneSet (by omega : L - 1 ≤ 1 * L - 1)
    | succ k ih =>
      rw [show {ω | v ∈ B_seq t (k + 1) ω} = {ω | v ∈ B_seq t k ω} ∩ {ω | ∃ u ∈ Finset.range L,
          ∃ w ∈ p2H t ω, (paGraph ((k + 1) * L + u + 1) ω).IsLink ((k + 1) * L + u + 1) v w} by
        ext ω; simp [B_seq, L], show (k + 1 + 1) * L - 1 = (k + 1) * L + L - 1 by ring_nf]
      exact (paFiltration.mono (Nat.sub_le_sub_right (Nat.le_add_right _ L) 1) _ ih).inter
        (measurableSet_exists_isLink_block hL1 (Nat.le_mul_of_pos_left L (Nat.succ_pos k))
          (p2H t) (hp2H_sub t) (fun w _ ↦ hp2H_meas t w) v)
  let G_seq : ℕ → ℕ → Set PAOmega := fun t ↦ Nat.rec (E₂ t ∩ Deg1 t) fun k G ↦
    G ∩ {ω | θ (k + 1) * f (t : ℝ) * t ≤ (#(B_seq t (k + 1) ω) : ℝ)}
  have hG_meas : ∀ t k, 1 ≤ t →
      MeasurableSet[paFiltration ((k + 1) * ((r + 1) * t) - 1)] (G_seq t k) := fun t k ht1 ↦ by
    induction k with
    | zero => rw [show (0 + 1) * ((r + 1) * t) - 1 = (r + 1) * t - 1 by ring_nf]
              exact (measurableSet_paGraphProp _).inter (hDeg1_meas t)
    | succ k ih =>
      exact (paFiltration.mono (Nat.sub_le_sub_right (Nat.mul_le_mul_right ((r + 1) * t)
        (by omega)) 1) _ ih).inter (measurableSet_le measurable_const (measurable_card_finset_vc
        (Nat.mul_pos (Nat.succ_pos r) ht1)
        (fun ω _ hv ↦ mem_Icc_of_paDegOneSet (hB_sub t (k + 1) ω hv))
        (fun v _ ↦ hB_meas t (k + 1) v ht1)))
  have hG_sub0 : ∀ t k, G_seq t k ⊆ G_seq t 0 := fun t k ↦
    Nat.recOn k Set.Subset.rfl fun _ ih ↦ Set.inter_subset_left.trans ih
  have hG_card : ∀ t k ω, ω ∈ G_seq t k → θ k * f (t : ℝ) * t ≤ (#(B_seq t k ω) : ℝ) :=
    fun t k ω hω ↦ match k with
    | 0 => by simpa [θ, B_seq, Deg1, paDegOneCard_def] using hω.2
    | _ + 1 => hω.2
  let BadBlk : ℕ → ℕ → Set PAOmega := fun t k ↦
    G_seq t k ∩ {ω | (#(B_seq t (k + 1) ω) : ℝ) < θ (k + 1) * f (t : ℝ) * t}
  have hBad_lim : Tendsto (fun t ↦ (paLaw f).real (⋃ k ∈ Finset.range r, BadBlk t k))
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ t : ℕ in atTop, (paLaw f).real (⋃ k ∈ Finset.range r, BadBlk t k) ≤
        (r : ℝ) * Real.exp (-(ζ₀ / (512 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t) := by
      filter_upwards [eventually_ge_atTop 1, (hf_lim.comp tendsto_natCast_atTop_atTop).eventually
        ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le)] with t ht1 hft
      refine (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (-(ζ₀ / (512 * ((r : ℝ) + 1) ^ 3)) * f (t : ℝ) * t)) fun k hk ↦ ?_).trans_eq
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hkr : k + 1 ≤ r := Finset.mem_range.mp hk
      have hstep := block_edge_gain_step hf ht1 hr (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
        (by rw [show (k + 1) * ((r + 1) * t) + (r + 1) * t = (k + 2) * ((r + 1) * t) by ring,
              show (r + 1) ^ 2 * t = (r + 1) * ((r + 1) * t) by ring]
            exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hkr))
        hft (p2H t) (hp2H_sub t) (hp2H_meas t) (hp2H_disj t ht1)
        (B_seq t k) (B_seq t (k + 1)) (hB_sub t k) (fun a ↦ hB_meas t k a ht1)
        (fun _ _ ↦ Finset.mem_filter) (G_seq t k) (hG_meas t k ht1)
        (fun ω hω ↦ (paWitness_spec (1, ∅) (P2Pred f γ C₁ C₂ r a t)
          (hex2 (hG_sub0 t k hω).1)).2.2.2.1.trans (Finset.sum_le_sum fun v _ ↦ by
            rw [graphDegree_paGraph (Nat.mul_pos (Nat.succ_pos r) ht1) v ω]))
        (hθ_pos k) ((mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hc₀_pos.le hc₀1)).trans
          (by norm_num)) (hG_card t k)
      dsimp only [BadBlk]; rw [show θ (k + 1) = θ k / (128 * ((r : ℝ) + 1) ^ 3) by
        dsimp only [θ, c₀]; rw [pow_succ]; ring]
      have hft0 := mul_nonneg (hf.pos_of_one_le (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)).le
        (Nat.cast_nonneg t)
      have hdiv := div_le_div_of_nonneg_right (hθ_anti k (Nat.le_of_succ_le hkr))
        (by positivity : (0 : ℝ) ≤ 512 * ((r : ℝ) + 1) ^ 3)
      exact hstep.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact tendsto_measureReal_zero_of_le (by simpa only [mul_zero] using
      ((tendsto_exp_neg_const_mul ((tendsto_mul_self_atTop hγ1 hf).comp
        tendsto_natCast_atTop_atTop) (by positivity : 0 < ζ₀ / (512 * ((r : ℝ) + 1) ^ 3))).congr
          fun _ ↦ congrArg Real.exp (mul_assoc _ _ _).symm).const_mul (r : ℝ)) hbound
  refine tendsto_measureReal_one_of_sub_ae hG₀_lim (tendsto_measureReal_union_zero hBad_lim
    (tendsto_measureReal_paVertexCount_bad_zero hγ0 hγ1 hf
      (tendsto_const_mul_nat (by positivity : 0 < (r + 1) ^ 2)))) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht1
  filter_upwards [paLaw_validTraj f] with ω hω hG₀ hnotBad
  have hall : ∀ k ≤ r, ω ∈ G_seq t k := Nat.rec (fun _ ↦ hG₀) fun k ih hk ↦
    ⟨ih (Nat.le_of_succ_le hk), Set.mem_ofPred_eq.mpr (not_lt.mp fun hlt ↦ hnotBad (Or.inl
      (Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨ih (Nat.le_of_succ_le hk), hlt⟩)))⟩
  have hGr := hall r le_rfl; let m₀ := (r + 1) * t; let m₂ := (r + 1) ^ 2 * t
  have hm₀1 : 1 ≤ m₀ := Nat.mul_pos (Nat.succ_pos r) ht1
  have hm₀₂ : m₀ ≤ m₂ := by
    dsimp only [m₀, m₂]; rw [pow_two, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
  have hp2 := paWitness_spec (1, ∅) (P2Pred f γ C₁ C₂ r a t) (hex2 (hG_sub0 t r hGr).1)
  rw [graphProp3_iff]; let vStar := (p2W t ω).1; let H := p2H t ω; let S := B_seq t r ω
  have hV_mono := Finset.Icc_subset_Icc_right (a := 1) (hω.paVertexCount_mono hm₀1 hm₀₂)
  refine ⟨(card_Icc_one_eq _).symm ▸ le_of_not_ge (fun hv ↦ hnotBad (Or.inr hv)),
    vStar, hV_mono hp2.1, hp2.2.1.trans (graphDegree_paGraph_mono hω hm₀1 hm₀₂ vStar),
    H, hp2.2.2.1.trans hV_mono,
    hp2.2.2.2.1.trans (Finset.sum_le_sum fun v _ ↦ graphDegree_paGraph_mono hω hm₀1 hm₀₂ v),
    fun v hv ↦ (hp2.2.2.2.2 v hv).trans (hω.bpEdgeCount_paGraph_mono hm₀1 hm₀₂ le_rfl v),
    S, Finset.Subset.trans (fun v hv ↦ mem_Icc_of_paDegOneSet (hB_sub t r ω hv)) hV_mono,
    hG_card t r ω hGr, fun v hv ↦ ?_⟩
  have hind : ∀ j ≤ r, v ∈ B_seq t j ω → ∀ k < j, ∃ u < m₀, ∃ w ∈ H,
      (paGraph ((k + 1) * m₀ + u + 1) ω).IsLink ((k + 1) * m₀ + u + 1) v w :=
    Nat.rec (fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)) fun j ih hj hvj k hk ↦ by
      obtain ⟨hmem, u, hu, w, hw, hlk⟩ : v ∈ B_seq t j ω ∧ ∃ u ∈ Finset.range m₀, ∃ w ∈ H,
          (paGraph ((j + 1) * m₀ + u + 1) ω).IsLink ((j + 1) * m₀ + u + 1) v w := by
        simpa [B_seq] using hvj
      exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih (Nat.le_of_lt hj) hmem k)
        fun e ↦ e ▸ ⟨u, Finset.mem_range.mp hu, w, hw, hlk⟩
  exact bpEdgeCount_ge_of_block_hits hω (by dsimp only [m₀, m₂]; exact le_of_eq (by ring))
    (hind r le_rfl hv)


/-! ### 5. Distinct-neighbor lower bound (Lemma 3.6) and all-times family -/

private lemma measurable_paNeighborCard_comp {s n : ℕ} (hsn : s - 1 ≤ n) {v : PAOmega → ℕ}
    (hv : Measurable[paFiltration n] v) :
    Measurable[paFiltration n] (fun ω ↦ (paNeighborCard s (v ω) ω : ℝ)) :=
  (show (fun ω ↦ (paNeighborCard s (v ω) ω : ℝ)) = fun ω ↦ (paNeighborCard s (v ω)
      (liftState (ω (s - 1))) : ℝ) by ext ω; rw [paNeighborCard_eq_liftState]) ▸
    (Measurable.of_discrete (f := fun q : PAState (s - 1) × ℕ ↦
      (paNeighborCard s q.2 (liftState q.1) : ℝ))).comp ((measurable_paEval hsn).prodMk hv)

/-- `G_{2(r+1)^2 t}(f)` satisfies `GraphProp4` with parameters `ζ₀, κ₀ > 0` w.h.p. -/
theorem lemma_p4 {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ)
    (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ ζ₀ > 0, ∃ κ₀ > 0, ∀ {a : ℕ → ℝ}, Tendsto a atTop atTop → SatisfiesCondL f a →
      Tendsto (fun t : ℕ ↦ (paLaw f).real
        {ω | GraphProp4 f γ C₁ C₂ r a ζ₀ κ₀ t (paGraph (2 * (r + 1) ^ 2 * t) ω)
          (Finset.Icc 1 (paVertexCount (2 * (r + 1) ^ 2 * t) ω))
          (Finset.Icc 1 (2 * (r + 1) ^ 2 * t))}) atTop (𝓝 1) := by
  have hC₂ := hC₁.trans_le hC₁₂; have hf_edge := (inRES_iff.mp hf).1
  have hf_lim := (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).2
  obtain ⟨ζ₀, hζ₀, hP3⟩ := lemma_p3 hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd r hr
  let κ₀ := C₁ / (16 * ((r : ℝ) + 1) ^ 2 * C₂)
  refine ⟨ζ₀, hζ₀, κ₀, by positivity, fun {a} ha_top haL ↦ ?_⟩
  let m_fn : ℕ → ℕ := fun t ↦ (r + 1) ^ 2 * t
  let Q₃ : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → ℕ × Finset ℕ × Finset ℕ → Prop := fun t G V E q ↦
    q.1 ∈ V ∧ C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤ (graphDegree G E q.1 : ℝ) ∧
      q.2.1 ⊆ V ∧ (t : ℝ) / 8 ≤ ∑ v ∈ q.2.1, (graphDegree G E v : ℝ) ∧ (∀ v ∈ q.2.1, r ≤
      bpEdgeCount G E {q.1} v) ∧ q.2.2 ⊆ V ∧ ζ₀ * f (t : ℝ) * t ≤ (#q.2.2 : ℝ) ∧
      ∀ v ∈ q.2.2, r ≤ bpEdgeCount G E q.2.1 v
  let p3W : ℕ → PAOmega → ℕ × Finset ℕ × Finset ℕ := fun t ↦ paWitness (m_fn t) (1, ∅, ∅) (Q₃ t)
  let p3V : ℕ → PAOmega → ℕ := fun t ω ↦ (p3W t ω).1
  have hp3V_meas : ∀ {t n}, m_fn t - 1 ≤ n → Measurable[paFiltration n] (p3V t) := fun hle ↦
    measurable_of_paState hle fun s ↦ (paWitnessState (m_fn _) (1, ∅, ∅) (Q₃ _) s).1
  have hp3V_bnd : ∀ t ω, 1 ≤ p3V t ω ∧ p3V t ω ≤ paVertexCount (m_fn t) ω := fun t ω ↦
    (paWitness_spec_or (m_fn t) (1, ∅, ∅) (Q₃ t) ω).elim (fun h ↦ Finset.mem_Icc.mp h.1)
      (fun h ↦ by dsimp only [p3V, p3W]; rw [h]; exact ⟨le_rfl, paVertexCount_pos _ ω⟩)
  let G₃ : ℕ → Set PAOmega := fun t ↦ {ω | GraphProp3 f γ C₁ C₂ r a ζ₀ t (paGraph (m_fn t) ω)
    (Finset.Icc 1 (paVertexCount (m_fn t) ω)) (Finset.Icc 1 (m_fn t))}
  let hex3 : ∀ {t ω}, ω ∈ G₃ t → ∃ q, Q₃ t (paGraph (m_fn t) ω) (Finset.Icc 1
      (paVertexCount (m_fn t) ω)) (Finset.Icc 1 (m_fn t)) q := fun h ↦
    let ⟨v, hv, hd, H, h1, h2, h3, S, s1, s2, s3⟩ := (graphProp3_iff.mp h).2
    ⟨(v, H, S), hv, hd, h1, h2, h3, s1, s2, s3⟩
  let N_bad : ℕ → Set PAOmega := fun t ↦ G₃ t ∩ {ω | (paNeighborCard (2 * m_fn t)
    (p3V t ω) ω : ℝ) < κ₀ * f (t : ℝ) * t / scaleH f γ C₁ C₂ r (a t)}
  have hratio_ev : ∀ᶠ t : ℕ in atTop,
      1 / (2 * ((r : ℝ) + 1) ^ 2) ≤ f ((2 * m_fn t : ℕ) : ℝ) / f (t : ℝ) := by
    have hlt : 1 / (2 * ((r : ℝ) + 1) ^ 2) < (2 * ((r : ℝ) + 1) ^ 2) ^ (-γ) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt
        (by nlinarith [(by exact_mod_cast hr : (2 : ℝ) ≤ r)]) (by linarith)
    refine ((((inRES_iff.mp hf).2.2.tendsto_div (by positivity : (0 : ℝ) <
      2 * ((r : ℝ) + 1) ^ 2)).comp tendsto_natCast_atTop_atTop).eventually
        (lt_mem_nhds hlt)).mono fun t ht ↦ ?_
    rw [show ((2 * m_fn t : ℕ) : ℝ) = 2 * ((r : ℝ) + 1) ^ 2 * t by
      dsimp only [m_fn]; push_cast; ring]; exact ht.le
  let p_fn : ℕ → ℝ := fun t ↦
    (C₁ / (8 * ((r : ℝ) + 1) ^ 4 * C₂)) * (f (t : ℝ) / scaleH f γ C₁ C₂ r (a t))
  have hp_lim : Tendsto p_fn atTop (𝓝 0) :=
    (show Tendsto (fun t : ℕ ↦ (C₁ / (8 * ((r : ℝ) + 1) ^ 4 * C₂)) *
        (f (t : ℝ) * (scaleH f γ C₁ C₂ r (a t))⁻¹)) atTop (𝓝 0) by
      simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
        ((hf_lim.comp tendsto_natCast_atTop_atTop).mul (tendsto_inv_atTop_zero.comp
          ((tendsto_scaleH_atTop hγ0 hγ1 hf hS hC₁ hC₂ r).comp ha_top)))).congr
      fun _ ↦ by dsimp only [p_fn]; rw [div_eq_mul_inv (f _)]
  have hN_bad_le : ∀ᶠ t : ℕ in atTop, (paLaw f).real (N_bad t) ≤
      Real.exp (-(3 / (32 * (1 - γ))) * ((t : ℝ) * f (t : ℝ) * f (a t) * Real.log (a t))) := by
    filter_upwards [eventually_ge_atTop 1, ha_top.eventually_gt_atTop 1, hratio_ev,
      hp_lim.eventually (gt_mem_nhds zero_lt_one)] with t ht1 ha1 hratio hp_lt1
    let m := m_fn t; have hm1 : 1 ≤ m := Nat.mul_pos (pow_pos (Nat.succ_pos r) 2) ht1
    let vStar := p3V t; let ℋ : ℕ → MeasurableSpace PAOmega := fun j ↦ paFiltration (m + j - 1)
    let A : ℕ → Set PAOmega := Nat.rec Set.univ (fun _ _ ↦ G₃ t)
    let J : ℕ → PAOmega → ℝ := fun j ω ↦
      (paNeighborCard (m + j + 1) (vStar ω) ω : ℝ) - (paNeighborCard (m + j) (vStar ω) ω : ℝ)
    have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := fun j ↦ by
      rw [show ℋ (j + 1) = paFiltration (m + j) from congrArg paFiltration (by omega)]
      have hv := hp3V_meas (t := t) (by omega : m - 1 ≤ m + j)
      exact ((measurable_paNeighborCard_comp (by omega : m + j + 1 - 1 ≤ m + j) hv).sub
        (measurable_paNeighborCard_comp (by omega : m + j - 1 ≤ m + j) hv)).stronglyMeasurable
    have hJ01 : ∀ j, ∀ᵐ ω ∂(paLaw f), J j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      (paLaw_validTraj f).mono fun ω hω ↦
        let hb := hω.paNeighborCard_step_bound (by omega : 1 ≤ m + j) (vStar ω)
        ⟨sub_nonneg.mpr (Nat.cast_le.mpr hb.1), sub_le_iff_le_add.mpr (by exact_mod_cast
          (by omega : paNeighborCard (m + j + 1) (vStar ω) ω ≤ 1 + paNeighborCard (m + j) _ ω))⟩
    have hft_pos := hf.pos_of_one_le (by exact_mod_cast ht1 : (1 : ℝ) ≤ t)
    have hH_pos := scaleH_pos hγ1 hf hC₁ hC₂ r ha1
    let p := p_fn t; let ε := p / 2; have hp0 : 0 < p := by dsimp only [p, p_fn]; positivity
    have hcond : ∀ j < m, ∀ᵐ ω ∂(paLaw f), ω ∈ A (j + 1) → p ≤ (paLaw f)[J j | ℋ j] ω := by
      intro j _; have hmj1 : 1 ≤ m + j := by omega
      let vC : PAOmega → ℕ := fun ω ↦ min (vStar ω) (paVertexCount (m + j) ω)
      have hv_eq : ∀ ω, IsValidPATraj ω → vC ω = vStar ω := fun ω hω ↦
        min_eq_left ((hp3V_bnd t ω).2.trans (hω.paVertexCount_mono hm1 (Nat.le_add_right m j)))
      have hJ_ae : J j =ᵐ[paLaw f] fun ω ↦ (paNeighborCard (m + j + 1) (vC ω) ω : ℝ) -
          (paNeighborCard (m + j) (vC ω) ω : ℝ) :=
        (paLaw_validTraj f).mono fun ω hω ↦ by dsimp only [J]; rw [hv_eq ω hω]
      filter_upwards [condExp_congr_ae (m := ℋ j) hJ_ae, condExp_paNeighborCard_inc_ge f hmj1 vC
          ((hp3V_meas (t := t) (by omega : m - 1 ≤ m + j - 1)).min
            (measurable_paVertexCount le_rfl))
          (fun ω ↦ ⟨le_min (hp3V_bnd t ω).1 (paVertexCount_pos _ ω), min_le_right _ _⟩),
        paLaw_validTraj f] with ω hce_eq hce hω hωG
      rw [hce_eq]; change ω ∈ G₃ t at hωG
      have hf_step : (1 / (2 * ((r : ℝ) + 1) ^ 2)) * f (t : ℝ) ≤ paStepProb f (m + j - 1) :=
        (paStepProb_sub_one_eq hf_edge hmj1).symm ▸
          ((le_div_iff₀ hft_pos).mp hratio).trans (inRES_anti_nat hf (by omega) (by omega))
      have hdeg_ge : C₁ * (t : ℝ) / (C₂ * scaleH f γ C₁ C₂ r (a t)) ≤
          (paDegree (m + j) (vC ω) ω : ℝ) := by
        rw [hv_eq ω hω, ← graphDegree_paGraph hmj1 (vStar ω) ω]
        exact (paWitness_spec (1, ∅, ∅) (Q₃ t) (hex3 hωG)).2.1.trans
          (graphDegree_paGraph_mono hω hm1 (Nat.le_add_right m j) _)
      have hden_le : 2 * ((m + j : ℕ) : ℝ) ≤ 4 * ((r : ℝ) + 1) ^ 2 * t := by
        rw [mul_assoc]; exact_mod_cast (by
          change 2 * (m_fn t + j) ≤ 4 * m_fn t; omega : 2 * (m + j) ≤ 4 * ((r + 1) ^ 2 * t))
      have hid : (1 / (2 * ((r : ℝ) + 1) ^ 2)) * f (t : ℝ) * ((C₁ * t /
          (C₂ * scaleH f γ C₁ C₂ r (a t))) / (4 * ((r : ℝ) + 1) ^ 2 * t)) = p := by
        dsimp only [p, p_fn]; field_simp [(by positivity : (t : ℝ) ≠ 0),
          (by positivity : (r : ℝ) + 1 ≠ 0), hC₂.ne', hH_pos.ne']; ring
      exact (hid ▸ mul_le_mul hf_step (div_le_div₀ (by positivity) hdeg_ge (by positivity)
        hden_le) (by positivity) (le_trans (by positivity) hf_step)).trans hce
    have hch := measureReal_stopped_sum_range_le_le_exp (ℋ := ℋ)
      (fun _ ↦ paFiltration.mono (by omega)) (fun _ ↦ paFiltration.le _) rfl
      (fun j ↦ match j with | 0 => Set.subset_univ _ | _ + 1 => Set.Subset.rfl)
      (fun j ↦ paFiltration.mono (by omega : m - 1 ≤ m + j - 1) _ (measurableSet_paGraphProp _))
      hJ_meas hJ01 hp0 hp_lt1.le (half_pos hp0).le m hcond
    have hsub : N_bad t ⊆ A m ∩ {ω | ∑ j ∈ Finset.range m, J j ω ≤ (p - ε) * (m : ℝ)} :=
      fun ω ⟨hωG, hlt⟩ ↦ by
        have hsum : ∑ j ∈ Finset.range m, J j ω =
            (paNeighborCard (2 * m) (vStar ω) ω : ℝ) - (paNeighborCard m (vStar ω) ω : ℝ) := by
          simpa only [J, add_assoc, add_zero, two_mul] using
            Finset.sum_range_sub (fun j ↦ (paNeighborCard (m + j) (vStar ω) ω : ℝ)) m
        refine ⟨by rw [← Nat.sub_add_cancel hm1]; exact hωG, ?_⟩
        change ∑ j ∈ Finset.range m, J j ω ≤ (p - ε) * m
        change (paNeighborCard (2 * m) (vStar ω) ω : ℝ) < _ at hlt
        rw [hsum, show (p - ε) * (m : ℝ) = κ₀ * f (t : ℝ) * t / scaleH f γ C₁ C₂ r (a t) by
          dsimp only [p, ε, p_fn, κ₀, m, m_fn]; push_cast
          field_simp [(by positivity : (r : ℝ) + 1 ≠ 0), hC₂.ne', hH_pos.ne']; ring]
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (paNeighborCard m (vStar ω) ω : ℝ))]
    refine (measureReal_mono hsub).trans (hch.trans_eq (congrArg Real.exp ?_))
    dsimp only [p, ε, p_fn, m, m_fn]; rw [scaleH_def, scaleG_def]; push_cast
    field_simp [hC₁.ne', hC₂.ne', (by positivity : (r : ℝ) + 1 ≠ 0), (sub_pos.mpr hγ1).ne',
      (hf.pos_of_one_le ha1.le).ne', (Real.log_pos ha1).ne', hft_pos.ne']; ring
  refine tendsto_measureReal_one_of_sub_ae (hP3 ha_top haL) (tendsto_measureReal_union_zero
    (tendsto_measureReal_paVertexCount_bad_zero hγ0 hγ1 hf ((tendsto_const_mul_nat
      (by positivity : 0 < 2 * (r + 1) ^ 2)).congr fun _ ↦ mul_assoc _ _ _))
    (tendsto_measureReal_zero_of_le (tendsto_exp_neg_const_mul haL.1 (by positivity))
      hN_bad_le)) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht1
  filter_upwards [paLaw_validTraj f] with ω hω hG₃ hnotBad
  have hm1 : 1 ≤ m_fn t := Nat.mul_pos (pow_pos (Nat.succ_pos r) 2) ht1
  have hmm2 : m_fn t ≤ 2 * m_fn t := by omega
  have hp3 := paWitness_spec (1, ∅, ∅) (Q₃ t) (hex3 hG₃)
  let vStar := p3V t ω; let H := (p3W t ω).2.1; let S := (p3W t ω).2.2
  rw [graphProp4_iff, show 2 * (r + 1) ^ 2 * t = 2 * m_fn t by dsimp only [m_fn]; ring]
  have hV_mono := Finset.Icc_subset_Icc_right (a := 1) (hω.paVertexCount_mono hm1 hmm2)
  refine ⟨(card_Icc_one_eq _).symm ▸ le_of_not_ge fun hv ↦ hnotBad (Or.inl hv),
    fun _ _ _ hlk ↦ paGraph_link_mem_Icc (by omega) hlk, vStar, hV_mono hp3.1,
    hp3.2.1.trans (graphDegree_paGraph_mono hω hm1 hmm2 vStar),
    by rw [graphNeighborCard_paGraph]; exact le_of_not_gt fun hn ↦ hnotBad (Or.inr ⟨hG₃, hn⟩),
    H, hp3.2.2.1.trans hV_mono, (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)] : (t : ℝ) / 16 ≤
      t / 8).trans (hp3.2.2.2.1.trans (Finset.sum_le_sum fun v _ ↦ graphDegree_paGraph_mono hω
        hm1 hmm2 v)),
    fun v hv ↦ (hp3.2.2.2.2.1 v hv).trans (hω.bpEdgeCount_paGraph_mono hm1 hmm2 le_rfl v),
    S, hp3.2.2.2.2.2.1.trans hV_mono, hp3.2.2.2.2.2.2.1,
    fun v hv ↦ (hp3.2.2.2.2.2.2.2 v hv).trans (hω.bpEdgeCount_paGraph_mono hm1 hmm2 le_rfl v)⟩

/-- All-times version of `lemma_p4`: `G_t(f)` belongs to `outbreakGraphs` w.h.p. as `t → ∞`. -/
theorem exists_all_times_outbreak_family {f : ℝ → ℝ} {γ C₁ C₂ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hC_bnd : ∀ s : ℕ, 1 ≤ s → C₁ * (s : ℝ) ≤ phi f s ∧ phi f s ≤ C₂ * (s : ℝ))
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ ζ₀ > 0, ∃ κ₀ > 0, ∀ {a : ℕ → ℝ}, Tendsto a atTop atTop → SatisfiesCondL f a →
      Tendsto (fun t : ℕ ↦ (paLaw f).real
        {ω | outbreakGraphs f γ C₁ C₂ r a ζ₀ κ₀ t (paGraph t ω)
          (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)}) atTop (𝓝 1) := by
  have hC₂ := hC₁.trans_le hC₁₂
  obtain ⟨ζ₀, hζ₀, κ₀, hκ₀, hP4⟩ := lemma_p4 hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd r hr
  let D := 2 * (r + 1) ^ 2; have hD_pos : 0 < D := by positivity
  refine ⟨ζ₀ / (2 * (D : ℝ)), by positivity, κ₀ / (2 * (D : ℝ)), by positivity,
    fun {a} ha_top haL ↦ ?_⟩
  have hdiv_top : Tendsto (fun t : ℕ ↦ t / D) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨D * b, fun t ht ↦ (Nat.le_div_iff_mul_le hD_pos).mpr (by simpa [mul_comm] using ht)⟩
  refine tendsto_measureReal_one_of_sub_ae ((hP4 ha_top haL).comp hdiv_top)
    (tendsto_measureReal_paVertexCount_bad_zero hγ0 hγ1 hf tendsto_id) ?_
  filter_upwards [eventually_ge_atTop D, (ha_top.comp hdiv_top).eventually_gt_atTop 1] with
    t htD ha1
  filter_upwards [paLaw_validTraj f] with ω hω hG₄ hnotV
  let m : ℕ := t / D; have hm1 : 1 ≤ m := Nat.div_pos htD hD_pos
  have hDm_pos : 1 ≤ D * m := Nat.mul_pos hD_pos hm1; have hDm_le : D * m ≤ t := Nat.mul_div_le t D
  have hprod_le : f (t : ℝ) * t / (2 * D) ≤ f (m : ℝ) * m := (div_le_iff₀ (by positivity)).mpr <| by
    have hlt : t < D * (m + 1) := Nat.lt_mul_div_succ t hD_pos
    have := mul_le_mul (inRES_anti_nat hf hm1 (Nat.div_le_self t D)) (by exact_mod_cast
      (by nlinarith : t ≤ 2 * D * m) : (t : ℝ) ≤ 2 * D * m) (Nat.cast_nonneg t)
      ((inRES_iff.mp hf).1.nonneg (by exact_mod_cast hm1))
    linarith
  have hscale : ∀ {c : ℝ}, 0 ≤ c →
      c / (2 * (D : ℝ)) * f (t : ℝ) * t ≤ c * f (m : ℝ) * m := fun {c} hc ↦ by
    rw [show c / (2 * (D : ℝ)) * f (t : ℝ) * t = c * (f (t : ℝ) * t / (2 * D)) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod_le hc
  obtain ⟨_, _, vStar, hv_mem, _, hv_nb, H, hH_sub, _, hH_links, S, hS_sub, hS_card, hS_links⟩ :=
    graphProp4_iff.mp (hG₄ : GraphProp4 f γ C₁ C₂ r a ζ₀ κ₀ m (paGraph (D * m) ω)
      (Finset.Icc 1 (paVertexCount (D * m) ω)) (Finset.Icc 1 (D * m)))
  have hV_mono := Finset.Icc_subset_Icc_right (a := 1) (hω.paVertexCount_mono hDm_pos hDm_le)
  rw [outbreakGraphs_iff]
  refine ⟨(card_Icc_one_eq _).symm ▸ le_of_not_ge hnotV,
    fun _ _ _ hlk ↦ paGraph_link_mem_Icc (hDm_pos.trans hDm_le) hlk, vStar, hV_mono hv_mem, ?_,
    H, hH_sub.trans hV_mono, fun v hv ↦ (hH_links v hv).trans (hω.bpEdgeCount_paGraph_mono hDm_pos
      hDm_le le_rfl v), S, hS_sub.trans hV_mono, (hscale hζ₀.le).trans hS_card,
    fun v hv ↦ (hS_links v hv).trans (hω.bpEdgeCount_paGraph_mono hDm_pos hDm_le le_rfl v)⟩
  rw [graphNeighborCard_paGraph] at hv_nb ⊢
  change _ ≤ (paNeighborCard (D * m) vStar ω : ℝ) at hv_nb
  exact (div_le_div_of_nonneg_right (hscale hκ₀.le) (scaleH_pos hγ1 hf hC₁ hC₂ r ha1).le).trans
    (hv_nb.trans (by exact_mod_cast hω.paNeighborCard_mono hDm_pos hDm_le vStar))

end Papers.arxiv_2103_16708
