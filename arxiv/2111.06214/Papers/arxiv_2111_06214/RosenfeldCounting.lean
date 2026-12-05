module
/- Source paper attribution (adapted work): "A simplified proof of the Johansson-Molloy
   Theorem using the Rosenfeld counting method" by Anders Martinsson (2021),
   https://arxiv.org/abs/2111.06214.
   Copyright (c) 2021 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2111_06214.CouponCollector

/-!
# The Rosenfeld Inductive Counting Method on Triangle-Free Graphs

This module formalizes the core graph-theoretic and inductive counting arguments of
`main.tex:139-159` and `main.tex:172`:

1. **Expectation identity (`main.tex:149`)**:
   `𝔼_{c ∈ 𝒞(G - v)}[|L_c(v)|] = (∑_{c ∈ 𝒞(G - v)} |L_c(v)|) / |𝒞(G - v)| = |𝒞(G)| / |𝒞(G - v)|`.
2. **Rare small-list bound and Markov inequality (`main.tex:152-154`)**:
   `ℙ(|L_c(u)| ≤ t) ≤ t * |𝒞(G - v - u)| / |𝒞(G - v)| ≤ t / ℓ`, so the expected number of
   neighbors of `v` with `|L_c(u)| ≤ t` is at most `t * Δ / ℓ`.
3. **Triangle-free neighborhood independence and conditional product uniformity (`main.tex:158`)**:
   for triangle-free `G`, `N(v)` is an independent set, `L_c(u) = L_{c₀}(u)` for `u ∈ N(v)` where
   `c₀ = c|_{G₀}` (`G₀ = G - v - N(v)`), and conditioned on `c|_{G₀} = c₀` the neighbor colors are
   independent and uniform on `(L_{c₀}(u))_{u ∈ N(v)}`.
4. **Master Rosenfeld inductive counting claim (`main.tex:139`, Claim 1.2)** and quantitative
   high-probability concentration of `|L_c(v)|` (`main.tex:150, 162`).
-/

public section

namespace Papers.arxiv_2111_06214

open Finset SimpleGraph
open scoped BigOperators

universe u

/-! ### Base-case empty coloring count and vertex-extension bijection (`main.tex:144-150`) -/

/-- The empty vertex subset `∅` admits a unique (vacuous) proper list coloring. -/
theorem card_properListColoringsOn_empty {V : Type u} {α : Type*}
    (G : SimpleGraph V) (L : V → Finset α) :
    #(properListColoringsOn G L ∅) = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨fun x ↦ False.elim (Finset.notMem_empty x.1 x.2), ?_⟩
  ext c
  simp only [mem_properListColoringsOn, Finset.mem_singleton]
  constructor
  · intro _
    ext x
    exact False.elim (Finset.notMem_empty x.1 x.2)
  · intro _
    exact ⟨fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
      fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩

/-- Exact fiber decomposition of `properListColoringsOn G L S` over `S.erase v` when `v ∈ S`:
every proper coloring on `S` is uniquely determined by its restriction to `S.erase v` together
with a choice of available color for `v`. -/
theorem card_properListColoringsOn_eq_sum_erase {V : Type u} {α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset α) {S : Finset V} {v : V} (hv : v ∈ S) :
    #(properListColoringsOn G L S) =
      ∑ c' ∈ properListColoringsOn G L (S.erase v),
        #(availableListColorsOn G L (S.erase v) c' v) := by
  classical
  let S₁ := S.erase v
  have hsub : S₁ ⊆ S := Finset.erase_subset v S
  let sigmaSet : Finset (Σ c' : ↥S₁ → α, α) :=
    (properListColoringsOn G L S₁).sigma (fun c' ↦ availableListColorsOn G L S₁ c' v)
  rw [← Finset.card_sigma]
  let extCol : (Σ c' : ↥S₁ → α, α) → (↥S → α) := fun p x ↦
    if hxv : x.1 = v then p.2 else p.1 ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩
  have hext_mem : ∀ p ∈ sigmaSet, extCol p ∈ properListColoringsOn G L S := by
    intro p hp
    rw [Finset.mem_sigma, mem_properListColoringsOn, mem_availableListColorsOn] at hp
    obtain ⟨⟨hc'_mem, hc'_adj⟩, hcol_L, hcol_avail⟩ := hp
    rw [mem_properListColoringsOn]
    refine ⟨?_, ?_⟩
    · intro x
      dsimp only [extCol]
      by_cases hxv : x.1 = v
      · simp only [hxv, ↓reduceDIte]
        exact hcol_L
      · simp only [hxv, ↓reduceDIte]
        exact hc'_mem ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩
    · intro x y hxy
      dsimp only [extCol]
      by_cases hxv : x.1 = v
      · by_cases hyv : y.1 = v
        · exfalso
          rw [hxv, hyv] at hxy
          exact G.loopless.irrefl v hxy
        · simp only [hxv, hyv, ↓reduceDIte]
          rw [hxv] at hxy
          intro hEq
          exact hcol_avail ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩ hxy hEq.symm
      · by_cases hyv : y.1 = v
        · simp only [hxv, hyv, ↓reduceDIte]
          rw [hyv] at hxy
          exact hcol_avail ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩ hxy.symm
        · simp only [hxv, hyv, ↓reduceDIte]
          exact hc'_adj ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩
            ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩ hxy
  have hext_inj : ∀ p₁ ∈ sigmaSet, ∀ p₂ ∈ sigmaSet, extCol p₁ = extCol p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ hEq
    have hvEq : p₁.2 = p₂.2 := by
      have h := congrFun hEq ⟨v, hv⟩
      simpa [extCol] using h
    have hcEq : p₁.1 = p₂.1 := by
      ext x
      have hxne : x.1 ≠ v := (Finset.mem_erase.mp x.2).1
      have h := congrFun hEq ⟨x.1, hsub x.2⟩
      simpa [extCol, hxne] using h
    cases p₁
    cases p₂
    dsimp only at hvEq hcEq
    subst hvEq hcEq
    rfl
  have hext_surj : ∀ c ∈ properListColoringsOn G L S,
      ∃ p, ∃ (_ : p ∈ sigmaSet), extCol p = c := by
    intro c hc
    let c' : ↥S₁ → α := restrictColoringOn hsub c
    have hc' : c' ∈ properListColoringsOn G L S₁ := restrictColoringOn_mem G L hsub hc
    rw [mem_properListColoringsOn] at hc
    have hcol : c ⟨v, hv⟩ ∈ availableListColorsOn G L S₁ c' v := by
      rw [mem_availableListColorsOn]
      refine ⟨hc.1 ⟨v, hv⟩, ?_⟩
      intro x hvx
      exact hc.2 ⟨x.1, hsub x.2⟩ ⟨v, hv⟩ hvx.symm
    refine ⟨⟨c', c ⟨v, hv⟩⟩, Finset.mem_sigma.mpr ⟨hc', hcol⟩, ?_⟩
    ext x
    dsimp only [extCol, c']
    split_ifs with hxv
    · congr 1
      exact Subtype.ext hxv.symm
    · rw [restrictColoringOn_apply]
  symm
  exact Finset.card_bij (fun p _ ↦ extCol p) hext_mem hext_inj hext_surj

/-- Expectation identity for list colorings on `S`:
`𝔼_{c ∈ 𝒞_L(S \ {v})}[|L_c(v)|] = |𝒞_L(S)| / |𝒞_L(S \ {v})|` (`main.tex:149`). -/
theorem expect_card_availableListColorsOn_eq_ratio {V : Type u} {α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset α) {S : Finset V} {v : V} (hv : v ∈ S) :
    uniformExpect (properListColoringsOn G L (S.erase v))
        (fun c ↦ (#(availableListColorsOn G L (S.erase v) c v) : ℝ)) =
      (#(properListColoringsOn G L S) : ℝ) /
        (#(properListColoringsOn G L (S.erase v)) : ℝ) := by
  change (∑ c ∈ properListColoringsOn G L (S.erase v),
      (#(availableListColorsOn G L (S.erase v) c v) : ℝ)) /
    (#(properListColoringsOn G L (S.erase v)) : ℝ) = _
  rw [card_properListColoringsOn_eq_sum_erase G L hv]
  push_cast
  rfl

/-- Exact paper expectation identity (`main.tex:149`):
`𝔼[|L_𝐜(v)|] = (∑_{c ∈ 𝒞(G - v)} |L_c(v)|) / |𝒞(G - v)| = |𝒞(G)| / |𝒞(G - v)|`. -/
theorem expect_card_availableColors_eq_ratio {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (k : ℕ) :
    uniformExpect (properColorings (deleteVertex G v) k)
        (fun c ↦ (#(availableColors G c v) : ℝ)) =
      (∑ c ∈ properColorings (deleteVertex G v) k, (#(availableColors G c v) : ℝ)) /
        (#(properColorings (deleteVertex G v) k) : ℝ) ∧
    (∑ c ∈ properColorings (deleteVertex G v) k, (#(availableColors G c v) : ℝ)) /
        (#(properColorings (deleteVertex G v) k) : ℝ) =
      (#(properColorings G k) : ℝ) / (#(properColorings (deleteVertex G v) k) : ℝ) := by
  refine ⟨rfl, ?_⟩
  let Lconst : V → Finset (Fin k) := fun _ ↦ Finset.univ
  let S₁ : Finset V := Finset.univ.erase v
  let e := properListColoringsOnEraseEquiv G v k
  have hsum_eq :
      (∑ c ∈ properColorings (deleteVertex G v) k, (#(availableColors G c v) : ℝ)) =
        ∑ c' ∈ properListColoringsOn G Lconst S₁,
          (#(availableListColorsOn G Lconst S₁ c' v) : ℝ) := by
    symm
    refine Finset.sum_bij (fun c' hc' ↦ e ⟨c', hc'⟩)
      (fun _ _ ↦ mem_properColorings _ _ _)
      (fun c₁ _ c₂ _ hEq ↦ congrArg Subtype.val (e.injective hEq))
      (fun C _ ↦ ⟨(e.symm C).1, (e.symm C).2, e.apply_symm_apply C⟩) ?_
    intro c' hc'
    have hav := availableColors_properListColoringsOnEraseEquiv G v ⟨c', hc'⟩ v
    change (#(availableListColorsOn G Lconst S₁ c' v) : ℝ) =
      (#(availableColors G (e ⟨c', hc'⟩) v) : ℝ)
    rw [hav]
  rw [hsum_eq, card_properColorings_eq_listOn_univ G k,
    card_properColorings_deleteVertex_eq_listOn_erase G v k]
  rw [card_properListColoringsOn_eq_sum_erase G Lconst (Finset.mem_univ v)]
  push_cast
  rfl

/-! ### First observation: rare small-list bound and Markov inequality (`main.tex:152-154`) -/

/-- Because `G` is loopless, `L_c(u)` on `S₁` coincides with `L_{c|_{S₁ \ {u}}}(u)` (`main.tex:146,
152`). -/
theorem availableListColorsOn_erase_self {V : Type u} {α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset α) (S₁ : Finset V) (c : ↥S₁ → α) (u : V) :
    availableListColorsOn G L S₁ c u =
      availableListColorsOn G L (S₁.erase u)
        (restrictColoringOn (Finset.erase_subset u S₁) c) u := by
  ext col
  simp only [mem_availableListColorsOn, restrictColoringOn_apply, and_congr_right_iff]
  intro _
  constructor
  · intro h x hux
    exact h ⟨x.1, Finset.erase_subset u S₁ x.2⟩ hux
  · intro h x hux
    have hxu : x.1 ≠ u := G.ne_of_adj hux |>.symm
    exact h ⟨x.1, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩ hux

/-- Counting proper colorings on `S₁` in which `u ∈ S₁` has at most `t` available colors:
at most `t * |𝒞_L(S₁ \ {u})|` such colorings exist (`main.tex:152-153`). -/
theorem card_filter_availableListColorsOn_le {V : Type u} {α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset α) {S₁ : Finset V} {u : V} (hu : u ∈ S₁)
    {t : ℝ} (ht : 0 ≤ t)
    [DecidablePred (fun c : ↥S₁ → α ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t)] :
    (#((properListColoringsOn G L S₁).filter
        (fun c ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t)) : ℝ) ≤
      t * (#(properListColoringsOn G L (S₁.erase u)) : ℝ) := by
  classical
  let Ω₁ := properListColoringsOn G L S₁
  let S₂ := S₁.erase u
  have hsub : S₂ ⊆ S₁ := Finset.erase_subset u S₁
  let smallSet := Ω₁.filter (fun c ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t)
  let sigmaBound : Finset (Σ c' : ↥S₂ → α, α) :=
    ((properListColoringsOn G L S₂).filter
      (fun c' ↦ (#(availableListColorsOn G L S₂ c' u) : ℝ) ≤ t)).sigma
      (fun c' ↦ availableListColorsOn G L S₂ c' u)
  let toSigma : (↥S₁ → α) → (Σ c' : ↥S₂ → α, α) :=
    fun c ↦ ⟨restrictColoringOn hsub c, c ⟨u, hu⟩⟩
  have hto_mem : ∀ c ∈ smallSet, toSigma c ∈ sigmaBound := by
    intro c hc
    obtain ⟨hcΩ, hct⟩ := Finset.mem_filter.mp hc
    have hc' : restrictColoringOn hsub c ∈ properListColoringsOn G L S₂ :=
      restrictColoringOn_mem G L hsub hcΩ
    have hav_eq := availableListColorsOn_erase_self G L S₁ c u
    rw [hav_eq] at hct
    rw [Finset.mem_sigma, Finset.mem_filter]
    refine ⟨⟨hc', hct⟩, ?_⟩
    rw [mem_properListColoringsOn] at hcΩ
    rw [mem_availableListColorsOn]
    refine ⟨hcΩ.1 ⟨u, hu⟩, ?_⟩
    intro x hux
    exact hcΩ.2 ⟨x.1, hsub x.2⟩ ⟨u, hu⟩ hux.symm
  have hto_inj : ∀ c₁ ∈ smallSet, ∀ c₂ ∈ smallSet, toSigma c₁ = toSigma c₂ → c₁ = c₂ := by
    intro c₁ _ c₂ _ hEq
    have hfst : restrictColoringOn hsub c₁ = restrictColoringOn hsub c₂ :=
      congrArg Sigma.fst hEq
    have hsnd : c₁ ⟨u, hu⟩ = c₂ ⟨u, hu⟩ := by
      have h : (toSigma c₁).2 = (toSigma c₂).2 := by
        rw [hEq]
      exact h
    ext x
    by_cases hxu : x.1 = u
    · have hx_eq : x = ⟨u, hu⟩ := Subtype.ext hxu
      rw [hx_eq]
      exact hsnd
    · have hx₂ : x.1 ∈ S₂ := Finset.mem_erase.mpr ⟨hxu, x.2⟩
      exact congrFun hfst ⟨x.1, hx₂⟩
  have hcard_le_sigma : #smallSet ≤ #sigmaBound :=
    Finset.card_le_card_of_injOn toSigma hto_mem hto_inj
  have hsigma_cast :
      (#sigmaBound : ℝ) ≤ t * (#(properListColoringsOn G L S₂) : ℝ) := by
    rw [Finset.card_sigma]
    push_cast
    calc
      (∑ c' ∈ (properListColoringsOn G L S₂).filter
            (fun c' ↦ (#(availableListColorsOn G L S₂ c' u) : ℝ) ≤ t),
          (#(availableListColorsOn G L S₂ c' u) : ℝ))
          ≤ ∑ _c' ∈ (properListColoringsOn G L S₂).filter
              (fun c' ↦ (#(availableListColorsOn G L S₂ c' u) : ℝ) ≤ t), t := by
            apply Finset.sum_le_sum
            intro c' hc'
            exact (Finset.mem_filter.mp hc').2
      _ = (#((properListColoringsOn G L S₂).filter
              (fun c' ↦ (#(availableListColorsOn G L S₂ c' u) : ℝ) ≤ t)) : ℝ) * t := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#(properListColoringsOn G L S₂) : ℝ) * t := by
            gcongr
            exact Finset.filter_subset _ _
      _ = t * (#(properListColoringsOn G L S₂) : ℝ) := mul_comm _ _
  have hsmall_cast : (#smallSet : ℝ) ≤ (#sigmaBound : ℝ) := by
    exact_mod_cast hcard_le_sigma
  exact le_trans hsmall_cast hsigma_cast

/-- Probability bound on `S₁` that a vertex `u ∈ S₁` has `≤ t` available colors (`main.tex:153`). -/
theorem prob_availableListColorsOn_le {V : Type u} {α : Type*} [DecidableEq V]
    (G : SimpleGraph V) (L : V → Finset α) {S₁ : Finset V} {u : V} (hu : u ∈ S₁)
    {t ℓ : ℝ} (ht : 0 ≤ t) (hℓ_pos : 0 < ℓ)
    (hIH : ℓ * (#(properListColoringsOn G L (S₁.erase u)) : ℝ) ≤
      (#(properListColoringsOn G L S₁) : ℝ)) :
    uniformProb (properListColoringsOn G L S₁)
        (fun c ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t) ≤
      t * (#(properListColoringsOn G L (S₁.erase u)) : ℝ) /
        (#(properListColoringsOn G L S₁) : ℝ) ∧
    t * (#(properListColoringsOn G L (S₁.erase u)) : ℝ) /
        (#(properListColoringsOn G L S₁) : ℝ) ≤ t / ℓ := by
  classical
  rw [uniformProb_eq_card_filter_div]
  have h1 :
      (#((properListColoringsOn G L S₁).filter
          (fun c ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t)) : ℝ) /
        (#(properListColoringsOn G L S₁) : ℝ) ≤
      t * (#(properListColoringsOn G L (S₁.erase u)) : ℝ) /
        (#(properListColoringsOn G L S₁) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact card_filter_availableListColorsOn_le G L hu ht
  refine ⟨h1, ?_⟩
  by_cases h0 : #(properListColoringsOn G L S₁) = 0
  · simp only [h0, Nat.cast_zero, div_zero]
    positivity
  · have hpos : (0 : ℝ) < (#(properListColoringsOn G L S₁) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_div_iff₀ hpos hℓ_pos]
    nlinarith

/-- Direct `SimpleGraph.Coloring` version of the two-step inequality on `main.tex:153`:
`ℙ(|L_𝐜(u)| ≤ t) ≤ t * |𝒞(G - v - u)| / |𝒞(G - v)| ≤ t / ℓ`. -/
theorem prob_availableColors_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (u : {x : V // x ≠ v}) (k : ℕ)
    {t ℓ : ℝ} (ht : 0 ≤ t) (hℓ_pos : 0 < ℓ)
    (hIH : ℓ * (#(properColorings (deleteTwoVertices G v u.1) k) : ℝ) ≤
      (#(properColorings (deleteVertex G v) k) : ℝ)) :
    uniformProb (properColorings (deleteVertex G v) k)
        (fun c ↦ (#(availableColors G c u.1) : ℝ) ≤ t) ≤
      t * (#(properColorings (deleteTwoVertices G v u.1) k) : ℝ) /
        (#(properColorings (deleteVertex G v) k) : ℝ) ∧
    t * (#(properColorings (deleteTwoVertices G v u.1) k) : ℝ) /
        (#(properColorings (deleteVertex G v) k) : ℝ) ≤ t / ℓ := by
  classical
  let Lconst : V → Finset (Fin k) := fun _ ↦ Finset.univ
  let S₁ : Finset V := Finset.univ.erase v
  have huS₁ : u.1 ∈ S₁ := Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩
  let e := properListColoringsOnEraseEquiv G v k
  have hIH' :
      ℓ * (#(properListColoringsOn G Lconst (S₁.erase u.1)) : ℝ) ≤
        (#(properListColoringsOn G Lconst S₁) : ℝ) := by
    rwa [card_properColorings_deleteTwoVertices_eq_listOn G v u.1 k,
      card_properColorings_deleteVertex_eq_listOn_erase G v k] at hIH
  have hprob_eq :
      uniformProb (properColorings (deleteVertex G v) k)
          (fun c ↦ (#(availableColors G c u.1) : ℝ) ≤ t) =
        uniformProb (properListColoringsOn G Lconst S₁)
          (fun c' ↦ (#(availableListColorsOn G Lconst S₁ c' u.1) : ℝ) ≤ t) := by
    rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div,
      card_properColorings_deleteVertex_eq_listOn_erase G v k]
    congr 2
    symm
    refine Finset.card_bij (fun c' hc' ↦ e ⟨c', (Finset.mem_filter.mp hc').1⟩)
      (fun c' hc' ↦ ?_)
      (fun c₁ _ c₂ _ hEq ↦ congrArg Subtype.val (e.injective hEq))
      (fun C hC ↦ ?_)
    · obtain ⟨hc'mem, hc't⟩ := Finset.mem_filter.mp hc'
      rw [Finset.mem_filter]
      refine ⟨mem_properColorings _ _ _, ?_⟩
      have hav := availableColors_properListColoringsOnEraseEquiv G v ⟨c', hc'mem⟩ u.1
      change (#(availableColors G (e ⟨c', hc'mem⟩) u.1) : ℝ) ≤ t
      rw [hav]
      exact hc't
    · obtain ⟨_, hCt⟩ := Finset.mem_filter.mp hC
      refine ⟨(e.symm C).1, Finset.mem_filter.mpr ⟨(e.symm C).2, ?_⟩, e.apply_symm_apply C⟩
      have hav := availableColors_properListColoringsOnEraseEquiv G v (e.symm C) u.1
      change (#(availableListColorsOn G Lconst S₁ (e.symm C).1 u.1) : ℝ) ≤ t
      rw [← hav]
      change (#(availableColors G (e (e.symm C)) u.1) : ℝ) ≤ t
      rw [e.apply_symm_apply C]
      exact hCt
  rw [hprob_eq, card_properColorings_deleteTwoVertices_eq_listOn G v u.1 k,
    card_properColorings_deleteVertex_eq_listOn_erase G v k]
  exact prob_availableListColorsOn_le G Lconst huS₁ ht hℓ_pos hIH'

/-! ### Second observation: triangle-free conditional independence (`main.tex:158`) -/

/-- In a triangle-free graph (`G.CliqueFree 3`), the neighborhood of any vertex `v` is an
independent set: no two neighbors `u, w` of `v` can be adjacent (`main.tex:158`). -/
theorem not_adj_of_adj_of_cliqueFree_three {V : Type u} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {v u w : V} (hvu : G.Adj v u) (hvw : G.Adj v w) :
    ¬ G.Adj u w := by
  classical
  intro huw
  have hvu_ne : v ≠ u := G.ne_of_adj hvu
  have hvw_ne : v ≠ w := G.ne_of_adj hvw
  have huw_ne : u ≠ w := G.ne_of_adj huw
  have hclique : G.IsNClique 3 ({v, u, w} : Finset V) := by
    rw [isNClique_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl
      · rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hvu
        · exact hvw
      · rcases hb with rfl | rfl | rfl
        · exact hvu.symm
        · exact absurd rfl hab
        · exact huw
      · rcases hb with rfl | rfl | rfl
        · exact hvw.symm
        · exact huw.symm
        · exact absurd rfl hab
    · have hnotin1 : v ∉ ({u, w} : Finset V) := by
        simp [hvu_ne, hvw_ne]
      rw [Finset.card_insert_of_notMem hnotin1, Finset.card_pair huw_ne]
  exact hcf {v, u, w} hclique

/-- In a triangle-free graph, for every neighbor `u ∈ N_G(v) ∩ S₁` (`S₁ = S \ {v}`), `L_c(u)`
depends only on the restriction `c₀ = c|_{S₁ \ N_G(v)}` (`main.tex:158`). -/
theorem availableListColorsOn_eq_of_adj_of_cliqueFree_three {V : Type u} {α : Type*}
    [DecidableEq V] {G : SimpleGraph V} (hcf : G.CliqueFree 3) (L : V → Finset α)
    {S : Finset V} {v u : V} (hvu : G.Adj v u)
    (N : Finset V) (hN : ∀ w ∈ S.erase v, G.Adj v w ↔ w ∈ N)
    (c : ↥(S.erase v) → α) :
    availableListColorsOn G L (S.erase v) c u =
      availableListColorsOn G L ((S.erase v) \ N)
        (restrictColoringOn Finset.sdiff_subset c) u := by
  ext col
  simp only [mem_availableListColorsOn, restrictColoringOn_apply, and_congr_right_iff]
  intro _
  constructor
  · intro h x hux
    exact h ⟨x.1, Finset.sdiff_subset x.2⟩ hux
  · intro h x hux
    have hnot_vw : ¬ G.Adj v x.1 := fun hvw ↦
      not_adj_of_adj_of_cliqueFree_three hcf hvu hvw hux
    have hx_notN : x.1 ∉ N := fun hxN ↦ hnot_vw ((hN x.1 x.2).mpr hxN)
    exact h ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx_notN⟩⟩ hux

/-- Direct `SimpleGraph.Coloring` version of `main.tex:158`: for `G` triangle-free and `u ∈ N(v)`,
`L_c(u) = L_{c|_{G₀}}(u)` where `G₀ = G - v - N(v)`. -/
theorem availableColors_eq_on_deleteClosedNeighborhood {V : Type u}
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) {v u : V} (hvu : G.Adj v u)
    [Fintype {x : V // x ≠ v}] [Fintype {x : V // x ∉ G.closedNeighborSet v}]
    {k : ℕ} (c : (deleteVertex G v).Coloring (Fin k)) :
    let emb₀ : deleteClosedNeighborhood G v →g deleteVertex G v :=
      { toFun := fun x ↦ ⟨x.1, fun hxv ↦ x.2 ((G.mem_closedNeighborSet v x.1).mpr (Or.inl hxv))⟩
        map_rel' := fun h ↦ h }
    availableColors G c u = availableColors G (c.comap emb₀) u := by
  intro emb₀
  ext col
  refine (mem_availableColors_deleteVertex G v c u col).trans
    (Iff.trans ?_ (mem_availableColors_deleteClosedNeighborhood G v (c.comap emb₀) u col).symm)
  constructor
  · intro h w huw
    exact h ⟨w.1, fun hwv ↦ w.2 ((G.mem_closedNeighborSet v w.1).mpr (Or.inl hwv))⟩ huw
  · intro h w huw
    have hnot_vw : w.1 ∉ G.closedNeighborSet v := by
      rw [G.mem_closedNeighborSet]
      rintro (hwv | hvw)
      · exact w.2 hwv
      · exact not_adj_of_adj_of_cliqueFree_three hcf hvu hvw huw
    exact h ⟨w.1, hnot_vw⟩ huw

/-- Fiber equivalence (`main.tex:158`): for a triangle-free graph `G` and any fixed base coloring
`c₀` on `S₀ = (S \ {v}) \ N(v)`, proper extensions of `c₀` to `S₁ = S \ {v}` correspond
bijectively to the product sample space `∏_{u ∈ N(v) ∩ S₁} L_{c₀}(u)`, and under this bijection
`L_c(v) = unblockedColors (L v) N x` for any observable `g : Finset α → ℝ`. -/
theorem fiber_deleteClosedNeighborhood_expect_fn_eq {V : Type u} {α : Type*}
    [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (L : V → Finset α) (S : Finset V) (v : V) (g : Finset α → ℝ)
    (c₀ : ↥((S.erase v) \ (S.erase v).filter (G.Adj v)) → α)
    (hc₀ : c₀ ∈ properListColoringsOn G L ((S.erase v) \ (S.erase v).filter (G.Adj v))) :
    let S₁ := S.erase v
    let N := S₁.filter (G.Adj v)
    let S₀ := S₁ \ N
    let proj₀ : (↥S₁ → α) → (↥S₀ → α) := restrictColoringOn Finset.sdiff_subset
    let fib := (properListColoringsOn G L S₁).filter (fun c ↦ proj₀ c = c₀)
    let prodSpace := productSampleSpace N (fun u ↦ availableListColorsOn G L S₀ c₀ u)
    #fib = #prodSpace ∧
      uniformExpect fib (fun c ↦ g (availableListColorsOn G L S₁ c v)) =
        uniformExpect prodSpace (fun x ↦ g (unblockedColors (L v) N x)) := by
  classical
  intro S₁ N S₀ proj₀ fib prodSpace
  let merge : (↥N → α) → (↥S₁ → α) := fun x w ↦
    if hwN : w.1 ∈ N then
      x ⟨w.1, hwN⟩
    else
      c₀ ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hwN⟩⟩
  have hmerge_mem : ∀ x ∈ prodSpace, merge x ∈ fib := by
    intro x hx
    dsimp only [fib, prodSpace] at hx ⊢
    rw [mem_productSampleSpace] at hx
    rw [mem_properListColoringsOn] at hc₀
    rw [Finset.mem_filter, mem_properListColoringsOn]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro w
      dsimp only [merge]
      split_ifs with hwN
      · exact (mem_availableListColorsOn G L S₀ c₀ w.1 (x ⟨w.1, hwN⟩)).mp (hx ⟨w.1, hwN⟩) |>.1
      · exact hc₀.1 ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hwN⟩⟩
    · intro w₁ w₂ hw₁₂
      dsimp only [merge]
      by_cases hw₁N : w₁.1 ∈ N
      · by_cases hw₂N : w₂.1 ∈ N
        · exfalso
          have hvw₁ : G.Adj v w₁.1 := (Finset.mem_filter.mp hw₁N).2
          have hvw₂ : G.Adj v w₂.1 := (Finset.mem_filter.mp hw₂N).2
          exact not_adj_of_adj_of_cliqueFree_three hcf hvw₁ hvw₂ hw₁₂
        · simp only [hw₁N, hw₂N, ↓reduceDIte]
          have hav := (mem_availableListColorsOn G L S₀ c₀ w₁.1 (x ⟨w₁.1, hw₁N⟩)).mp
            (hx ⟨w₁.1, hw₁N⟩) |>.2
          intro hEq
          exact hav ⟨w₂.1, Finset.mem_sdiff.mpr ⟨w₂.2, hw₂N⟩⟩ hw₁₂ hEq.symm
      · by_cases hw₂N : w₂.1 ∈ N
        · simp only [hw₁N, hw₂N, ↓reduceDIte]
          have hav := (mem_availableListColorsOn G L S₀ c₀ w₂.1 (x ⟨w₂.1, hw₂N⟩)).mp
            (hx ⟨w₂.1, hw₂N⟩) |>.2
          exact hav ⟨w₁.1, Finset.mem_sdiff.mpr ⟨w₁.2, hw₁N⟩⟩ hw₁₂.symm
        · simp only [hw₁N, hw₂N, ↓reduceDIte]
          exact hc₀.2 ⟨w₁.1, Finset.mem_sdiff.mpr ⟨w₁.2, hw₁N⟩⟩
            ⟨w₂.1, Finset.mem_sdiff.mpr ⟨w₂.2, hw₂N⟩⟩ hw₁₂
    · ext w
      have hw_notN : w.1 ∉ N := (Finset.mem_sdiff.mp w.2).2
      simp only [proj₀, restrictColoringOn_apply, merge, hw_notN, ↓reduceDIte]
      rfl
  have hmerge_inj : ∀ x₁ ∈ prodSpace, ∀ x₂ ∈ prodSpace, merge x₁ = merge x₂ → x₁ = x₂ := by
    intro x₁ _ x₂ _ hEq
    ext u
    have huS₁ : u.1 ∈ S₁ := (Finset.mem_filter.mp u.2).1
    have h := congrFun hEq ⟨u.1, huS₁⟩
    simpa [merge, u.2] using h
  have hmerge_surj : ∀ c ∈ fib, ∃ x, ∃ (_ : x ∈ prodSpace), merge x = c := by
    intro c hc
    dsimp only [fib, prodSpace] at hc ⊢
    obtain ⟨hcΩ, hcproj⟩ := Finset.mem_filter.mp hc
    rw [mem_properListColoringsOn] at hcΩ
    refine ⟨fun u ↦ c ⟨u.1, (Finset.mem_filter.mp u.2).1⟩, ?_, ?_⟩
    · rw [mem_productSampleSpace]
      intro u
      rw [mem_availableListColorsOn]
      refine ⟨hcΩ.1 ⟨u.1, (Finset.mem_filter.mp u.2).1⟩, ?_⟩
      intro w huw
      have hw_eq : c₀ w = c ⟨w.1, Finset.sdiff_subset w.2⟩ := by
        rw [← hcproj]
        rfl
      rw [hw_eq]
      exact hcΩ.2 ⟨w.1, Finset.sdiff_subset w.2⟩ ⟨u.1, (Finset.mem_filter.mp u.2).1⟩ huw.symm
    · ext w
      dsimp only [merge]
      split_ifs with hwN
      · rfl
      · rw [← hcproj]
        rfl
  have havail_eq : ∀ x ∈ prodSpace,
      availableListColorsOn G L S₁ (merge x) v = unblockedColors (L v) N x := by
    intro x _
    ext col
    simp only [mem_availableListColorsOn, mem_unblockedColors, and_congr_right_iff]
    intro _
    constructor
    · intro h u
      have huS₁ : u.1 ∈ S₁ := (Finset.mem_filter.mp u.2).1
      have hvu : G.Adj v u.1 := (Finset.mem_filter.mp u.2).2
      have hm := h ⟨u.1, huS₁⟩ hvu
      simpa [merge, u.2] using hm
    · intro h w hvw
      have hwN : w.1 ∈ N := Finset.mem_filter.mpr ⟨w.2, hvw⟩
      simpa [merge, hwN] using h ⟨w.1, hwN⟩
  have hcard : #fib = #prodSpace := by
    symm
    exact Finset.card_bij (fun x _ ↦ merge x) hmerge_mem hmerge_inj hmerge_surj
  refine ⟨hcard, ?_⟩
  change (∑ c ∈ fib, g (availableListColorsOn G L S₁ c v)) / (#fib : ℝ) =
    (∑ x ∈ prodSpace, g (unblockedColors (L v) N x)) / (#prodSpace : ℝ)
  have hsum :
      (∑ c ∈ fib, g (availableListColorsOn G L S₁ c v)) =
        ∑ x ∈ prodSpace, g (unblockedColors (L v) N x) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ merge x) hmerge_mem hmerge_inj hmerge_surj ?_
    intro x hx
    rw [havail_eq x hx]
  rw [hcard, hsum]

/-- Specialization of `fiber_deleteClosedNeighborhood_expect_fn_eq` to cardinality `|L_c(v)|`. -/
theorem fiber_deleteClosedNeighborhood_expect_eq {V : Type u} {α : Type*}
    [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (L : V → Finset α) (S : Finset V) (v : V)
    (c₀ : ↥((S.erase v) \ (S.erase v).filter (G.Adj v)) → α)
    (hc₀ : c₀ ∈ properListColoringsOn G L ((S.erase v) \ (S.erase v).filter (G.Adj v))) :
    let S₁ := S.erase v
    let N := S₁.filter (G.Adj v)
    let S₀ := S₁ \ N
    let proj₀ : (↥S₁ → α) → (↥S₀ → α) := restrictColoringOn Finset.sdiff_subset
    let fib := (properListColoringsOn G L S₁).filter (fun c ↦ proj₀ c = c₀)
    let prodSpace := productSampleSpace N (fun u ↦ availableListColorsOn G L S₀ c₀ u)
    #fib = #prodSpace ∧
      uniformExpect fib (fun c ↦ (#(availableListColorsOn G L S₁ c v) : ℝ)) =
        uniformExpect prodSpace (fun x ↦ (#(unblockedColors (L v) N x) : ℝ)) :=
  fiber_deleteClosedNeighborhood_expect_fn_eq hcf L S v (fun A ↦ (#A : ℝ)) c₀ hc₀

/-! ### Master Inductive Rosenfeld Counting Theorem (`main.tex:139-170`) -/

/-- Inductive step for Rosenfeld counting on a vertex subset `S` (`main.tex:148-170`):
assuming `G` is triangle-free, `v` has at most `Δ` neighbors in `S \ {v}`, `k ≤ #(L v)`, and the
inductive growth bound holds on `S₁ = S.erase v`, the number of proper list colorings grows by at
least the factor `ℓ`. -/
theorem rosenfeld_list_inductive_step {V : Type u} {α : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {L : V → Finset α} {S : Finset V} {v : V} (hv : v ∈ S)
    {k Δ : ℕ} {ℓ t b : ℝ}
    (hk : k ≤ #(L v))
    (hdeg : #((S.erase v).filter (G.Adj v)) ≤ Δ)
    (hℓ_pos : 0 < ℓ) (hkℓ : ℓ ≤ (k : ℝ))
    (ht : 1 < t) (hb_pos : 0 < b) (hbk : b < (k : ℝ))
    (hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)))
    (hS₁_ne : (properListColoringsOn G L (S.erase v)).Nonempty)
    (hIH : ∀ u ∈ S.erase v,
      ℓ * (#(properListColoringsOn G L ((S.erase v).erase u)) : ℝ) ≤
        (#(properListColoringsOn G L (S.erase v)) : ℝ)) :
    ℓ * (#(properListColoringsOn G L (S.erase v)) : ℝ) ≤
      (#(properListColoringsOn G L S) : ℝ) := by
  classical
  let S₁ := S.erase v
  by_cases hS₁_empty : S₁ = ∅
  · have hc1 : #(properListColoringsOn G L S₁) = 1 := by
      dsimp only [S₁] at hS₁_empty ⊢
      rw [hS₁_empty]
      exact card_properListColoringsOn_empty G L
    rw [card_properListColoringsOn_eq_sum_erase G L hv]
    change (ℓ * (#(properListColoringsOn G L S₁) : ℝ)) ≤
      ((∑ c' ∈ properListColoringsOn G L S₁,
        #(availableListColorsOn G L S₁ c' v) : ℕ) : ℝ)
    have h_avail_eq : ∀ c' ∈ properListColoringsOn G L S₁,
        availableListColorsOn G L S₁ c' v = L v := by
      intro c' _
      ext col
      simp only [mem_availableListColorsOn, and_iff_left_iff_imp]
      intro _ x
      exfalso
      have hx_empty : x.1 ∈ (∅ : Finset V) := hS₁_empty ▸ x.2
      exact Finset.notMem_empty x.1 hx_empty
    rw [Finset.sum_congr rfl (fun c' hc' ↦ congrArg Finset.card (h_avail_eq c' hc')),
      Finset.sum_const, smul_eq_mul, hc1, one_mul, Nat.cast_one, mul_one]
    have hkr : (k : ℝ) ≤ (#(L v) : ℝ) := by exact_mod_cast hk
    exact le_trans hkℓ hkr
  · let Ω₁ := properListColoringsOn G L S₁
    have hΩ₁_pos : (0 : ℝ) < (#Ω₁ : ℝ) := Nat.cast_pos.mpr hS₁_ne.card_pos
    suffices hexp_ge :
        ℓ ≤ uniformExpect Ω₁ (fun c ↦ (#(availableListColorsOn G L S₁ c v) : ℝ)) by
      rw [expect_card_availableListColorsOn_eq_ratio G L hv] at hexp_ge
      exact (le_div_iff₀ hΩ₁_pos).mp hexp_ge
    let N := S₁.filter (G.Adj v)
    let S₀ := S₁ \ N
    let proj₀ : (↥S₁ → α) → (↥S₀ → α) := restrictColoringOn Finset.sdiff_subset
    let Y : (↥S₁ → α) → ℝ :=
      fun c ↦ (#(N.filter (fun u ↦ (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t)) : ℝ)
    have hY_nonneg : ∀ c ∈ Ω₁, 0 ≤ Y c := fun _ _ ↦ Nat.cast_nonneg _
    have ht_nonneg : 0 ≤ t := by linarith
    have hEY_le : uniformExpect Ω₁ Y ≤ t * (Δ : ℝ) / ℓ := by
      have hY_fn : Y = fun c ↦ ∑ u ∈ N,
          if (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t then (1 : ℝ) else 0 := by
        ext c
        dsimp only [Y]
        rw [Finset.sum_boole]
      rw [hY_fn, uniformExpect_sum]
      calc
        (∑ u ∈ N, uniformExpect Ω₁
            (fun c ↦ if (#(availableListColorsOn G L S₁ c u) : ℝ) ≤ t then (1 : ℝ) else 0))
            ≤ ∑ _u ∈ N, (t / ℓ) := by
              apply Finset.sum_le_sum
              intro u huN
              rw [← uniformProb_eq_uniformExpect_indicator]
              have huS₁ : u ∈ S₁ := (Finset.mem_filter.mp huN).1
              have hpr := prob_availableListColorsOn_le G L huS₁ ht_nonneg hℓ_pos (hIH u huS₁)
              exact le_trans hpr.1 hpr.2
        _ = (#N : ℝ) * (t / ℓ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Δ : ℝ) * (t / ℓ) := by
              have hNΔ : (#N : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg
              exact mul_le_mul_of_nonneg_right hNΔ (div_nonneg ht_nonneg hℓ_pos.le)
        _ = t * (Δ : ℝ) / ℓ := by ring
    have hprob_bad : uniformProb Ω₁ (fun c ↦ b ≤ Y c) ≤ t * (Δ : ℝ) / (ℓ * b) := by
      calc
        uniformProb Ω₁ (fun c ↦ b ≤ Y c)
            ≤ uniformExpect Ω₁ Y / b := uniformProb_markov hS₁_ne hY_nonneg hb_pos
        _ ≤ (t * (Δ : ℝ) / ℓ) / b := div_le_div_of_nonneg_right hEY_le hb_pos.le
        _ = t * (Δ : ℝ) / (ℓ * b) := div_div _ _ _
    have hprob_good :
        1 - t * (Δ : ℝ) / (ℓ * b) ≤ uniformProb Ω₁ (fun c ↦ Y c < b) := by
      have heq_ev : (fun c ↦ Y c < b) = (fun c ↦ ¬ b ≤ Y c) := by
        ext c
        exact lt_iff_not_ge
      rw [heq_ev, uniformProb_compl hS₁_ne]
      linarith
    let M : ℝ := ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))
    have hM_nonneg : 0 ≤ M := by
      dsimp only [M]
      have hkb : 0 ≤ (k : ℝ) - b := by linarith
      positivity
    rw [← uniformExpect_fiber_decomp Ω₁ proj₀
      (fun c ↦ (#(availableListColorsOn G L S₁ c v) : ℝ))]
    let Y₀ : (↥S₀ → α) → ℝ :=
      fun c₀ ↦ (#(N.filter (fun u ↦ (#(availableListColorsOn G L S₀ c₀ u) : ℝ) ≤ t)) : ℝ)
    have hY_eq_Y₀ : ∀ c : ↥S₁ → α, Y c = Y₀ (proj₀ c) := by
      intro c
      dsimp only [Y, Y₀, proj₀]
      congr 2
      apply Finset.filter_congr
      intro u huN
      have hvu : G.Adj v u := (Finset.mem_filter.mp huN).2
      have hav := availableListColorsOn_eq_of_adj_of_cliqueFree_three hcf L hvu N
        (fun w hw ↦ ⟨fun hvw ↦ Finset.mem_filter.mpr ⟨hw, hvw⟩,
          fun hwN ↦ (Finset.mem_filter.mp hwN).2⟩) c
      rw [hav]
    have hfiber_bound : ∀ c₀ ∈ Ω₁.image proj₀,
        (if Y₀ c₀ < b then
          uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) * M
        else 0) ≤
          uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) *
            uniformExpect (Ω₁.filter (fun c ↦ proj₀ c = c₀))
              (fun c ↦ (#(availableListColorsOn G L S₁ c v) : ℝ)) := by
      intro c₀ hc₀_img
      split_ifs with hgood
      · apply mul_le_mul_of_nonneg_left _ (uniformProb_nonneg _ _)
        obtain ⟨c_rep, hc_rep, rfl⟩ := Finset.mem_image.mp hc₀_img
        have hc₀_mem : proj₀ c_rep ∈ properListColoringsOn G L S₀ :=
          restrictColoringOn_mem G L Finset.sdiff_subset hc_rep
        have hfib_eq := fiber_deleteClosedNeighborhood_expect_eq hcf L S v (proj₀ c_rep) hc₀_mem
        dsimp only at hfib_eq
        rw [hfib_eq.2]
        have hfib_ne : (Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep)).Nonempty :=
          ⟨c_rep, Finset.mem_filter.mpr ⟨hc_rep, rfl⟩⟩
        have hprod_pos :
            0 < #(productSampleSpace N
              (fun u ↦ availableListColorsOn G L S₀ (proj₀ c_rep) u)) := by
          rw [← hfib_eq.1]
          exact hfib_ne.card_pos
        have hL_ne : ∀ u ∈ N, (availableListColorsOn G L S₀ (proj₀ c_rep) u).Nonempty := by
          intro u huN
          rw [card_productSampleSpace] at hprod_pos
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hzero : ∏ w ∈ N, #(availableListColorsOn G L S₀ (proj₀ c_rep) w) = 0 :=
            Finset.prod_eq_zero huN (by simp [hempty])
          omega
        exact expect_card_unblockedColors_ge hL_ne hk hdeg ht hbk hgood.le
      · exact mul_nonneg (uniformProb_nonneg _ _)
          (uniformExpect_nonneg (fun _ _ ↦ Nat.cast_nonneg _))
    have hgood_prob_sum :
        (∑ c₀ ∈ Ω₁.image proj₀,
          if Y₀ c₀ < b then uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) else 0) =
          uniformProb Ω₁ (fun c ↦ Y c < b) := by
      have hdecomp := uniformExpect_fiber_decomp Ω₁ proj₀
        (fun c ↦ if Y c < b then (1 : ℝ) else 0)
      rw [← uniformProb_eq_uniformExpect_indicator] at hdecomp
      rw [← hdecomp]
      apply Finset.sum_congr rfl
      intro c₀ hc₀_img
      obtain ⟨c_rep, hc_rep, rfl⟩ := Finset.mem_image.mp hc₀_img
      have hfib_ne : (Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep)).Nonempty :=
        ⟨c_rep, Finset.mem_filter.mpr ⟨hc_rep, rfl⟩⟩
      have hconst_on_fib :
          uniformExpect (Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep))
            (fun c ↦ if Y c < b then (1 : ℝ) else 0) =
          if Y₀ (proj₀ c_rep) < b then (1 : ℝ) else 0 := by
        have heq_fn :
            ∑ c ∈ Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep),
              (if Y c < b then (1 : ℝ) else 0) =
            ∑ _c ∈ Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep),
              (if Y₀ (proj₀ c_rep) < b then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [hY_eq_Y₀ c, (Finset.mem_filter.mp hc).2]
        change (∑ c ∈ Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep),
            if Y c < b then (1 : ℝ) else 0) /
            (#(Ω₁.filter (fun c ↦ proj₀ c = proj₀ c_rep)) : ℝ) = _
        rw [heq_fn]
        exact uniformExpect_const hfib_ne _
      rw [hconst_on_fib]
      split_ifs
      · ring
      · ring
    calc
      ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * M := by
            dsimp only [M]
            linarith [hstep]
      _ ≤ uniformProb Ω₁ (fun c ↦ Y c < b) * M :=
            mul_le_mul_of_nonneg_right hprob_good hM_nonneg
      _ = (∑ c₀ ∈ Ω₁.image proj₀,
            if Y₀ c₀ < b then uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) else 0) * M := by
            rw [hgood_prob_sum]
      _ = ∑ c₀ ∈ Ω₁.image proj₀,
            (if Y₀ c₀ < b then
              uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) * M
            else 0) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro c₀ _
            split_ifs
            · rfl
            · ring
      _ ≤ ∑ c₀ ∈ Ω₁.image proj₀,
            uniformProb Ω₁ (fun c ↦ proj₀ c = c₀) *
              uniformExpect (Ω₁.filter (fun c ↦ proj₀ c = c₀))
                (fun c ↦ (#(availableListColorsOn G L S₁ c v) : ℝ)) :=
            Finset.sum_le_sum hfiber_bound

/-- Master Rosenfeld Counting Theorem for list colorings on any finite subset `S ⊆ V`:
under the explicit numerical inequalities `(H1)-(H3)`, `(ℓ ^ #S : ℝ) ≤ |𝒞_L(S)|` and for every
`v ∈ S`, `ℓ * |𝒞_L(S \ {v})| ≤ |𝒞_L(S)|` (`main.tex:139, 142`). -/
theorem rosenfeld_list_counting_on_finset {V : Type u} {α : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {L : V → Finset α} (S : Finset V)
    {k Δ : ℕ} {ℓ t b : ℝ}
    (hLk : ∀ w ∈ S, k ≤ #(L w))
    (hdeg : ∀ w ∈ S, #((S.erase w).filter (G.Adj w)) ≤ Δ)
    (hℓ_pos : 0 < ℓ) (hkℓ : ℓ ≤ (k : ℝ))
    (ht : 1 < t) (hb_pos : 0 < b) (hbk : b < (k : ℝ))
    (hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))) :
    ℓ ^ #S ≤ (#(properListColoringsOn G L S) : ℝ) ∧
      ∀ v ∈ S,
        ℓ * (#(properListColoringsOn G L (S.erase v)) : ℝ) ≤
          (#(properListColoringsOn G L S) : ℝ) := by
  classical
  have hind : ∀ n : ℕ, ∀ T : Finset V, #T = n →
      (∀ w ∈ T, k ≤ #(L w)) →
      (∀ w ∈ T, #((T.erase w).filter (G.Adj w)) ≤ Δ) →
      ℓ ^ #T ≤ (#(properListColoringsOn G L T) : ℝ) ∧
        ∀ v ∈ T,
          ℓ * (#(properListColoringsOn G L (T.erase v)) : ℝ) ≤
            (#(properListColoringsOn G L T) : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hTcard hTLk hTdeg
      by_cases hT : T.Nonempty
      · have hratio : ∀ v ∈ T,
            ℓ * (#(properListColoringsOn G L (T.erase v)) : ℝ) ≤
              (#(properListColoringsOn G L T) : ℝ) := by
          intro v hv
          have hcard_lt : #(T.erase v) < n := by
            rw [← hTcard]
            exact Finset.card_erase_lt_of_mem hv
          have hsub_Lk : ∀ w ∈ T.erase v, k ≤ #(L w) :=
            fun w hw ↦ hTLk w (Finset.erase_subset v T hw)
          have hsub_deg : ∀ w ∈ T.erase v,
              #(((T.erase v).erase w).filter (G.Adj w)) ≤ Δ := by
            intro w hw
            have hwT : w ∈ T := Finset.erase_subset v T hw
            have hsub_flt : ((T.erase v).erase w).filter (G.Adj w) ⊆
                (T.erase w).filter (G.Adj w) := by
              intro z hz
              obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
              obtain ⟨hzw, hzv⟩ := Finset.mem_erase.mp hz1
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hzw, Finset.erase_subset v T hzv⟩, hz2⟩
            exact (Finset.card_le_card hsub_flt).trans (hTdeg w hwT)
          have hIH_sub := ih #(T.erase v) hcard_lt (T.erase v) rfl hsub_Lk hsub_deg
          have hpos_pow : 0 < ℓ ^ #(T.erase v) := pow_pos hℓ_pos _
          have hne_sub : (properListColoringsOn G L (T.erase v)).Nonempty := by
            apply Finset.card_pos.mp
            exact_mod_cast lt_of_lt_of_le hpos_pow hIH_sub.1
          exact rosenfeld_list_inductive_step hcf hv (hTLk v hv) (hTdeg v hv)
            hℓ_pos hkℓ ht hb_pos hbk hstep hne_sub hIH_sub.2
        refine ⟨?_, hratio⟩
        obtain ⟨v₀, hv₀⟩ := hT
        have hcard_lt : #(T.erase v₀) < n := by
          rw [← hTcard]
          exact Finset.card_erase_lt_of_mem hv₀
        have hsub_Lk : ∀ w ∈ T.erase v₀, k ≤ #(L w) :=
          fun w hw ↦ hTLk w (Finset.erase_subset v₀ T hw)
        have hsub_deg : ∀ w ∈ T.erase v₀,
            #(((T.erase v₀).erase w).filter (G.Adj w)) ≤ Δ := by
          intro w hw
          have hwT : w ∈ T := Finset.erase_subset v₀ T hw
          have hsub_flt : ((T.erase v₀).erase w).filter (G.Adj w) ⊆
              (T.erase w).filter (G.Adj w) := by
            intro z hz
            obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzw, hzv⟩ := Finset.mem_erase.mp hz1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hzw, Finset.erase_subset v₀ T hzv⟩, hz2⟩
          exact (Finset.card_le_card hsub_flt).trans (hTdeg w hwT)
        have hIH_v₀ := ih #(T.erase v₀) hcard_lt (T.erase v₀) rfl hsub_Lk hsub_deg
        have hcard_succ : #(T.erase v₀) + 1 = #T := Finset.card_erase_add_one hv₀
        calc
          ℓ ^ #T = ℓ * ℓ ^ #(T.erase v₀) := by
            rw [← hcard_succ, pow_succ, mul_comm]
          _ ≤ ℓ * (#(properListColoringsOn G L (T.erase v₀)) : ℝ) :=
            mul_le_mul_of_nonneg_left hIH_v₀.1 hℓ_pos.le
          _ ≤ (#(properListColoringsOn G L T) : ℝ) := hratio v₀ hv₀
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        rw [card_properListColoringsOn_empty G L]
        simp
  exact hind #S S rfl hLk hdeg

/-- Master Rosenfeld Claim 1.2 (`main.tex:139, 142`) on `SimpleGraph.Coloring`:
under `(H1)-(H3)`, any finite triangle-free graph `G` with `G.maxDegree ≤ Δ` satisfies
`#(properColorings G k) / #(properColorings (deleteVertex G v) k) ≥ ℓ` for every `v : V` and
`#(properColorings G k) ≥ ℓ ^ |V(G)| > 0`. -/
theorem rosenfeld_counting_claim {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {k Δ : ℕ} {ℓ t b : ℝ}
    (hΔ : G.maxDegree ≤ Δ)
    (hℓ_pos : 0 < ℓ) (hkℓ : ℓ ≤ (k : ℝ))
    (ht : 1 < t) (hb_pos : 0 < b) (hbk : b < (k : ℝ))
    (hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))) :
    ℓ ^ Fintype.card V ≤ (#(properColorings G k) : ℝ) ∧
      ∀ v : V,
        ℓ ≤ (#(properColorings G k) : ℝ) / (#(properColorings (deleteVertex G v) k) : ℝ) := by
  let Lconst : V → Finset (Fin k) := fun _ ↦ Finset.univ
  have hLk : ∀ w ∈ (Finset.univ : Finset V), k ≤ #(Lconst w) := by
    intro w _
    simp [Lconst]
  have hdeg : ∀ w ∈ (Finset.univ : Finset V),
      #(((Finset.univ : Finset V).erase w).filter (G.Adj w)) ≤ Δ := by
    intro w _
    have hsub : ((Finset.univ : Finset V).erase w).filter (G.Adj w) ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G w).le.trans ((G.degree_le_maxDegree w).trans hΔ))
  have hmain := rosenfeld_list_counting_on_finset hcf (Finset.univ : Finset V)
    hLk hdeg hℓ_pos hkℓ ht hb_pos hbk hstep
  refine ⟨?_, ?_⟩
  · rw [card_properColorings_eq_listOn_univ G k, ← Finset.card_univ]
    exact hmain.1
  · intro v
    have hdel_deg : ∀ w ∈ (Finset.univ : Finset V).erase v,
        #((((Finset.univ : Finset V).erase v).erase w).filter (G.Adj w)) ≤ Δ := by
      intro w _
      have hsub : (((Finset.univ : Finset V).erase v).erase w).filter (G.Adj w) ⊆
          G.neighborFinset w := by
        intro z hz
        rw [mem_neighborFinset]
        exact (Finset.mem_filter.mp hz).2
      exact (Finset.card_le_card hsub).trans
        ((card_neighborFinset_eq_degree G w).le.trans ((G.degree_le_maxDegree w).trans hΔ))
    have hdel := rosenfeld_list_counting_on_finset (L := Lconst) hcf
      ((Finset.univ : Finset V).erase v)
      (fun w _ ↦ by simp [Lconst]) hdel_deg hℓ_pos hkℓ ht hb_pos hbk hstep
    have hdel_pos : (0 : ℝ) < (#(properColorings (deleteVertex G v) k) : ℝ) := by
      rw [card_properColorings_deleteVertex_eq_listOn_erase G v k]
      exact lt_of_lt_of_le (pow_pos hℓ_pos _) hdel.1
    rw [le_div_iff₀ hdel_pos, card_properColorings_eq_listOn_univ G k,
      card_properColorings_deleteVertex_eq_listOn_erase G v k]
    exact hmain.2 v (Finset.mem_univ v)

/-- Under the Rosenfeld counting conditions `(H1)-(H3)`, every finite triangle-free graph `G` with
`G.maxDegree ≤ Δ` is `k`-choosable (hence also `k`-colorable). -/
theorem isChoosable_of_rosenfeld_bounds {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {k Δ : ℕ} {ℓ t b : ℝ}
    (hΔ : G.maxDegree ≤ Δ)
    (hℓ_pos : 0 < ℓ) (hkℓ : ℓ ≤ (k : ℝ))
    (ht : 1 < t) (hb_pos : 0 < b) (hbk : b < (k : ℝ))
    (hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))) :
    IsChoosable G k := by
  classical
  intro α _ L hL
  have hdeg : ∀ w ∈ (Finset.univ : Finset V),
      #(((Finset.univ : Finset V).erase w).filter (G.Adj w)) ≤ Δ := by
    intro w _
    have hsub : ((Finset.univ : Finset V).erase w).filter (G.Adj w) ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G w).le.trans ((G.degree_le_maxDegree w).trans hΔ))
  have hmain := rosenfeld_list_counting_on_finset hcf (Finset.univ : Finset V)
    (fun w _ ↦ hL w) hdeg hℓ_pos hkℓ ht hb_pos hbk hstep
  have hne : (properListColoringsOn G L Finset.univ).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (pow_pos hℓ_pos _) hmain.1
  obtain ⟨c, hc⟩ := hne
  rw [mem_properListColoringsOn] at hc
  refine ⟨fun x ↦ c ⟨x, Finset.mem_univ x⟩, ?_, ?_⟩
  · intro x
    exact hc.1 ⟨x, Finset.mem_univ x⟩
  · intro x y hxy
    exact hc.2 ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hxy

/-! ### High-probability concentration of `|L_𝐜(v)|` (`main.tex:150, 162, 172`) -/

/-- Quantitative high-probability bound for `|L_𝐜(v)|` (`main.tex:150, 162`):
combining Markov's inequality on small-list neighbors (`t * Δ / (ℓ * b)`) with conditional
Chebyshev concentration on `G₀`-fibers (`4 / M`), for uniformly chosen `𝐜 ∈ 𝒞(G - v)`,
`ℙ(|L_𝐜(v)| ≤ M / 2) ≤ t * Δ / (ℓ * b) + 4 / M`, where
`M = (k - b) * exp(-(t / (t - 1)) * Δ / (k - b))`. -/
theorem prob_availableColors_le_half_bound {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v : V) {k Δ : ℕ} {ℓ t b : ℝ}
    (hΔ : G.maxDegree ≤ Δ)
    (hℓ_pos : 0 < ℓ) (hkℓ : ℓ ≤ (k : ℝ))
    (ht : 1 < t) (hb_pos : 0 < b) (hbk : b < (k : ℝ))
    (hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))) :
    let M := ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))
    uniformProb (properColorings (deleteVertex G v) k)
        (fun c ↦ (#(availableColors G c v) : ℝ) ≤ M / 2) ≤
      t * (Δ : ℝ) / (ℓ * b) + 4 / M := by
  classical
  intro M
  let Lconst : V → Finset (Fin k) := fun _ ↦ Finset.univ
  let S : Finset V := Finset.univ
  let S₁ : Finset V := S.erase v
  let Ω₁ := properListColoringsOn G Lconst S₁
  have hdeg_all : ∀ w ∈ S₁, #((S₁.erase w).filter (G.Adj w)) ≤ Δ := by
    intro w _
    have hsub : (S₁.erase w).filter (G.Adj w) ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G w).le.trans ((G.degree_le_maxDegree w).trans hΔ))
  have hIH_S₁ := rosenfeld_list_counting_on_finset (L := Lconst) hcf S₁
    (fun _ _ ↦ by simp [Lconst])
    hdeg_all hℓ_pos hkℓ ht hb_pos hbk hstep
  have hΩ₁_ne : Ω₁.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (pow_pos hℓ_pos _) hIH_S₁.1
  let e := properListColoringsOnEraseEquiv G v k
  have hprob_tr :
      uniformProb (properColorings (deleteVertex G v) k)
          (fun c ↦ (#(availableColors G c v) : ℝ) ≤ M / 2) =
        uniformProb Ω₁
          (fun c' ↦ (#(availableListColorsOn G Lconst S₁ c' v) : ℝ) ≤ M / 2) := by
    rw [uniformProb_eq_card_filter_div, uniformProb_eq_card_filter_div,
      card_properColorings_deleteVertex_eq_listOn_erase G v k]
    congr 2
    symm
    refine Finset.card_bij (fun c' hc' ↦ e ⟨c', (Finset.mem_filter.mp hc').1⟩)
      (fun c' hc' ↦ ?_)
      (fun c₁ _ c₂ _ hEq ↦ congrArg Subtype.val (e.injective hEq))
      (fun C hC ↦ ?_)
    · obtain ⟨hc'mem, hc'M⟩ := Finset.mem_filter.mp hc'
      rw [Finset.mem_filter]
      refine ⟨mem_properColorings _ _ _, ?_⟩
      have hav := availableColors_properListColoringsOnEraseEquiv G v ⟨c', hc'mem⟩ v
      change (#(availableColors G (e ⟨c', hc'mem⟩) v) : ℝ) ≤ M / 2
      rw [hav]
      exact hc'M
    · obtain ⟨_, hCM⟩ := Finset.mem_filter.mp hC
      refine ⟨(e.symm C).1, Finset.mem_filter.mpr ⟨(e.symm C).2, ?_⟩, e.apply_symm_apply C⟩
      have hav := availableColors_properListColoringsOnEraseEquiv G v (e.symm C) v
      change (#(availableListColorsOn G Lconst S₁ (e.symm C).1 v) : ℝ) ≤ M / 2
      rw [← hav]
      change (#(availableColors G (e (e.symm C)) v) : ℝ) ≤ M / 2
      rw [e.apply_symm_apply C]
      exact hCM
  rw [hprob_tr]
  let N := S₁.filter (G.Adj v)
  let S₀ := S₁ \ N
  let p₀ : (↥S₁ → Fin k) → (↥S₀ → Fin k) := restrictColoringOn Finset.sdiff_subset
  let Y : (↥S₁ → Fin k) → ℝ :=
    fun c ↦ (#(N.filter (fun u ↦ (#(availableListColorsOn G Lconst S₁ c u) : ℝ) ≤ t)) : ℝ)
  have hN_deg : #N ≤ Δ := by
    have hsub : N ⊆ G.neighborFinset v := by
      intro z hz
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G v).le.trans ((G.degree_le_maxDegree v).trans hΔ))
  have ht_nonneg : 0 ≤ t := by linarith
  have hEY_le : uniformExpect Ω₁ Y ≤ t * (Δ : ℝ) / ℓ := by
    have hY_fn : Y = fun c ↦ ∑ u ∈ N,
        if (#(availableListColorsOn G Lconst S₁ c u) : ℝ) ≤ t then (1 : ℝ) else 0 := by
      ext c
      dsimp only [Y]
      rw [Finset.sum_boole]
    rw [hY_fn, uniformExpect_sum]
    calc
      (∑ u ∈ N, uniformExpect Ω₁
          (fun c ↦ if (#(availableListColorsOn G Lconst S₁ c u) : ℝ) ≤ t then (1 : ℝ) else 0))
          ≤ ∑ _u ∈ N, (t / ℓ) := by
            apply Finset.sum_le_sum
            intro u huN
            rw [← uniformProb_eq_uniformExpect_indicator]
            have huS₁ : u ∈ S₁ := (Finset.mem_filter.mp huN).1
            have hpr := prob_availableListColorsOn_le G Lconst huS₁ ht_nonneg hℓ_pos
              (hIH_S₁.2 u huS₁)
            exact le_trans hpr.1 hpr.2
      _ = (#N : ℝ) * (t / ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * (t / ℓ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hN_deg)
              (div_nonneg ht_nonneg hℓ_pos.le)
      _ = t * (Δ : ℝ) / ℓ := by ring
  have hprob_bad : uniformProb Ω₁ (fun c ↦ b ≤ Y c) ≤ t * (Δ : ℝ) / (ℓ * b) := by
    calc
      uniformProb Ω₁ (fun c ↦ b ≤ Y c)
          ≤ uniformExpect Ω₁ Y / b :=
            uniformProb_markov hΩ₁_ne (fun _ _ ↦ Nat.cast_nonneg _) hb_pos
      _ ≤ (t * (Δ : ℝ) / ℓ) / b := div_le_div_of_nonneg_right hEY_le hb_pos.le
      _ = t * (Δ : ℝ) / (ℓ * b) := div_div _ _ _
  have hunion_bound :
      uniformProb Ω₁ (fun c ↦ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2) ≤
        uniformProb Ω₁ (fun c ↦ b ≤ Y c) +
          uniformProb Ω₁
            (fun c ↦ Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2) := by
    rw [uniformProb_eq_uniformExpect_indicator, uniformProb_eq_uniformExpect_indicator,
      uniformProb_eq_uniformExpect_indicator, ← uniformExpect_add]
    apply uniformExpect_mono
    intro c _
    by_cases h1 : (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
    · by_cases h2 : b ≤ Y c
      · have hnotlt : ¬ Y c < b := not_lt.mpr h2
        simp [h1, h2, hnotlt]
      · have hlt : Y c < b := lt_of_not_ge h2
        simp [h1, h2, hlt]
    · by_cases h2 : b ≤ Y c
      · simp [h1, h2]
      · simp [h1, h2]
  have hM_pos : 0 < M := by
    dsimp only [M]
    have hkb : 0 < (k : ℝ) - b := by linarith
    positivity
  let Y₀ : (↥S₀ → Fin k) → ℝ :=
    fun c₀ ↦ (#(N.filter (fun u ↦ (#(availableListColorsOn G Lconst S₀ c₀ u) : ℝ) ≤ t)) : ℝ)
  have hY_eq_Y₀ : ∀ c : ↥S₁ → Fin k, Y c = Y₀ (p₀ c) := by
    intro c
    dsimp only [Y, Y₀, p₀]
    congr 2
    apply Finset.filter_congr
    intro u huN
    have hvu : G.Adj v u := (Finset.mem_filter.mp huN).2
    have hav := availableListColorsOn_eq_of_adj_of_cliqueFree_three hcf Lconst hvu N
      (fun w hw ↦ ⟨fun hvw ↦ Finset.mem_filter.mpr ⟨hw, hvw⟩,
        fun hwN ↦ (Finset.mem_filter.mp hwN).2⟩) c
    rw [hav]
  have hcheb_good :
      uniformProb Ω₁
          (fun c ↦ Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2) ≤
        4 / M := by
    rw [uniformProb_eq_uniformExpect_indicator, ← uniformExpect_fiber_decomp Ω₁ p₀]
    have hfib_le : ∀ c₀ ∈ Ω₁.image p₀,
        uniformProb Ω₁ (fun c ↦ p₀ c = c₀) *
          uniformExpect (Ω₁.filter (fun c ↦ p₀ c = c₀))
            (fun c ↦
              if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
              then (1 : ℝ) else 0) ≤
        uniformProb Ω₁ (fun c ↦ p₀ c = c₀) * (4 / M) := by
      intro c₀ hc₀_img
      apply mul_le_mul_of_nonneg_left _ (uniformProb_nonneg _ _)
      obtain ⟨c_rep, hc_rep, rfl⟩ := Finset.mem_image.mp hc₀_img
      by_cases hgood : Y₀ (p₀ c_rep) < b
      · have hc₀_mem : p₀ c_rep ∈ properListColoringsOn G Lconst S₀ :=
          restrictColoringOn_mem G Lconst Finset.sdiff_subset hc_rep
        have hfib_eq := fiber_deleteClosedNeighborhood_expect_eq hcf Lconst S v (p₀ c_rep) hc₀_mem
        dsimp only at hfib_eq
        let prodSp := productSampleSpace N
          (fun u ↦ availableListColorsOn G Lconst S₀ (p₀ c_rep) u)
        have hfib_ne : (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep)).Nonempty :=
          ⟨c_rep, Finset.mem_filter.mpr ⟨hc_rep, rfl⟩⟩
        have hprod_pos : 0 < #prodSp := by
          rw [← hfib_eq.1]
          exact hfib_ne.card_pos
        have hL_ne : ∀ u ∈ N, (availableListColorsOn G Lconst S₀ (p₀ c_rep) u).Nonempty := by
          intro u huN
          change 0 < #(productSampleSpace N _) at hprod_pos
          rw [card_productSampleSpace] at hprod_pos
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hzero : ∏ w ∈ N, #(availableListColorsOn G Lconst S₀ (p₀ c_rep) w) = 0 :=
            Finset.prod_eq_zero huN (by simp [hempty])
          omega
        have hk_Lv : k ≤ #(Lconst v) := by simp [Lconst]
        have hμ_ge : M ≤ uniformExpect prodSp
            (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ)) :=
          expect_card_unblockedColors_ge hL_ne hk_Lv hN_deg ht hbk hgood.le
        have hμ_pos : 0 < uniformExpect prodSp
            (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ)) :=
          lt_of_lt_of_le hM_pos hμ_ge
        have hfib_prob_le :
            uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
              (fun c ↦
                if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                then (1 : ℝ) else 0) ≤
            uniformProb prodSp
              (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ) ≤
                uniformExpect prodSp (fun y ↦ (#(unblockedColors (Lconst v) N y) : ℝ)) / 2) := by
          have h1 :
              uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
                (fun c ↦
                  if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                  then (1 : ℝ) else 0) ≤
              uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
                (fun c ↦
                  if (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                  then (1 : ℝ) else 0) := by
            apply uniformExpect_mono
            intro c _
            by_cases hA : (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
            · by_cases hB : Y c < b
              · simp [hA, hB]
              · simp [hA, hB]
            · simp [hA]
          have hfib_ind := fiber_deleteClosedNeighborhood_expect_fn_eq hcf Lconst S v
            (fun A ↦ if (#A : ℝ) ≤ M / 2 then (1 : ℝ) else 0) (p₀ c_rep) hc₀_mem
          dsimp only at hfib_ind
          have h2 :
              uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
                (fun c ↦
                  if (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                  then (1 : ℝ) else 0) =
              uniformProb prodSp
                (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ) ≤ M / 2) := by
            rw [uniformProb_eq_uniformExpect_indicator]
            exact hfib_ind.2
          have h3 :
              uniformProb prodSp
                (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ) ≤ M / 2) ≤
              uniformProb prodSp
                (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ) ≤
                  uniformExpect prodSp (fun y ↦ (#(unblockedColors (Lconst v) N y) : ℝ)) / 2) := by
            apply uniformProb_mono
            intro x _ hx
            linarith
          exact le_trans h1 (h2 ▸ h3)
        calc
          uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
              (fun c ↦
                if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                then (1 : ℝ) else 0)
              ≤ uniformProb prodSp
                  (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ) ≤
                    uniformExpect prodSp
                      (fun y ↦ (#(unblockedColors (Lconst v) N y) : ℝ)) / 2) := hfib_prob_le
          _ ≤ 4 / uniformExpect prodSp
                (fun x ↦ (#(unblockedColors (Lconst v) N x) : ℝ)) :=
              prob_card_unblockedColors_le_half_expect hL_ne (Lconst v) hμ_pos
          _ ≤ 4 / M := div_le_div_of_nonneg_left (by norm_num) hM_pos hμ_ge
      · have hzero :
            uniformExpect (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep))
              (fun c ↦
                if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                then (1 : ℝ) else 0) = 0 := by
          have hsum0 :
              ∑ c ∈ Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep),
                (if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro c hc
            have hYc : ¬ Y c < b := by
              rw [hY_eq_Y₀ c, (Finset.mem_filter.mp hc).2]
              exact hgood
            simp [hYc]
          change (∑ c ∈ Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep),
              if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
              then (1 : ℝ) else 0) /
            (#(Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep)) : ℝ) = 0
          rw [hsum0, zero_div]
        rw [hzero]
        positivity
    have hprob_sum : ∑ c₀ ∈ Ω₁.image p₀,
        uniformProb Ω₁ (fun c ↦ p₀ c = c₀) = 1 := by
      have h1 := uniformExpect_fiber_decomp Ω₁ p₀ (fun _ ↦ (1 : ℝ))
      rw [uniformExpect_const hΩ₁_ne] at h1
      have hterm : ∀ c₀ ∈ Ω₁.image p₀,
          uniformProb Ω₁ (fun c ↦ p₀ c = c₀) *
            uniformExpect (Ω₁.filter (fun c ↦ p₀ c = c₀)) (fun _ ↦ (1 : ℝ)) =
          uniformProb Ω₁ (fun c ↦ p₀ c = c₀) := by
        intro c₀ hc₀
        obtain ⟨c_rep, hc_rep, rfl⟩ := Finset.mem_image.mp hc₀
        have hne : (Ω₁.filter (fun c ↦ p₀ c = p₀ c_rep)).Nonempty :=
          ⟨c_rep, Finset.mem_filter.mpr ⟨hc_rep, rfl⟩⟩
        rw [uniformExpect_const hne, mul_one]
      rw [Finset.sum_congr rfl hterm] at h1
      exact h1
    calc
      (∑ c₀ ∈ Ω₁.image p₀,
          uniformProb Ω₁ (fun c ↦ p₀ c = c₀) *
            uniformExpect (Ω₁.filter (fun c ↦ p₀ c = c₀))
              (fun c ↦
                if Y c < b ∧ (#(availableListColorsOn G Lconst S₁ c v) : ℝ) ≤ M / 2
                then (1 : ℝ) else 0))
          ≤ ∑ c₀ ∈ Ω₁.image p₀, uniformProb Ω₁ (fun c ↦ p₀ c = c₀) * (4 / M) :=
            Finset.sum_le_sum hfib_le
      _ = (∑ c₀ ∈ Ω₁.image p₀, uniformProb Ω₁ (fun c ↦ p₀ c = c₀)) * (4 / M) := by
            rw [← Finset.sum_mul]
      _ = 4 / M := by
            rw [hprob_sum, one_mul]
  linarith

end Papers.arxiv_2111_06214
