module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.RationalPlanar

/-!
# Freedom-Preserving Face Subdivision and Local Self-Stresses (Section 4, Figure 11)

This module formalizes Section 4 (``, lines 1956--2261) and Figure 11
(``) of Schulze, Millar, Mazurek, and Baker (`arXiv:2108.06620v1`):

* **General freedom-number and local self-stress lemmas**:
  - `freedomNumber_sub_eq`, `freedomNumber_le_of_le`, `freedomNumber_strictAnti_addEdges`:
    inserting bars on a fixed finite vertex set strictly decreases the freedom number
    $k = 2v - e - 3$.
  - `freedomNumber_preserved_of_quadCubeSubdivision`: subdividing $f$ quadrilateral faces with
    cube-graph gadgets (adding $4f$ vertices and $8f$ bars) preserves $k$.
  - `linearIndependent_localSelfStresses`: a finite family of self-stresses with distinguishing
    bars is linearly independent and lower-bounds `selfStressDim`.
* **Figure 11(a) (`(a)`, lines 1960--2039)**:
  - Certified planar 3x3 square grid (`fig11aGraph`, `fig11aConfig`) on `Fin 4 × Fin 4` with
    exact TikZ coordinates $x \in \{-1, 1, 3, 5\}$, $y \in \{0, -2, -4, -6\}$ ($v = 16$, $e = 24$,
    $k = 5$, $s = 0$, $m = 5$).
* **Figure 11(b) (`(b)`, lines 2041--2261)**:
  - Certified planar cube-subdivided 3x3 grid (`fig11bGraph`, `fig11bConfig`) on `Fig11bVert`
    with exact TikZ coordinates ($v = 52$, $e = 96$, $k = 5$).
  - Nine explicit local face self-stresses (`fig11bFaceStress`), each strictly supported on the
    12-bar cube of its face, spanning the entire self-stress space
    (`fig11b_selfStressSubmodule_eq_span`), giving $s = 9$ and $m = 14$ (`fig11b_summary`).

## Source correspondence

* `stresses_symmetry_gridshells_arxiv.tex` (`arXiv:2108.06620v1`), Section 4 (lines 1956--2261):
  - Bar insertion and freedom-number decrease (line 1956): `freedomNumber_sub_eq`,
    `freedomNumber_strictAnti_addEdges`.
  - Freedom-preserving cube subdivision (lines 1956, 2260):
    `freedomNumber_preserved_of_quadCubeSubdivision`.
  - Linear independence of local face self-stresses (lines 1956, 2260):
    `linearIndependent_localSelfStresses`.
  - Figure 11(a) (lines 1960--2039): `fig11aGraph`, `fig11aConfig`, `fig11a_isPlanarFramework`,
    `fig11a_counts`, `fig11a_selfStressDim_eq_zero`.
  - Figure 11(b) (lines 2041--2261): `Fig11bVert`, `fig11bGraph`, `fig11bConfig`,
    `fig11b_isPlanarFramework`, `fig11b_counts`, `fig11bFaceStress`,
    `fig11bFaceStress_isSelfStress`, `fig11bFaceStress_linearIndependent`,
    `fig11b_selfStressSubmodule_eq_span`, `fig11b_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### General freedom-number and disjoint local self-stress lemmas -/

section GeneralLemmas

/-- On a fixed vertex set, changing the edge set shifts `freedomNumber` by the negative of the
change in bar count. -/
theorem freedomNumber_sub_eq {V : Type*} (G G' : SimpleGraph V) :
    freedomNumber G' =
      freedomNumber G - ((Nat.card G'.edgeSet : ℤ) - Nat.card G.edgeSet) := by
  rw [freedomNumber_def, freedomNumber_def]; ring

/-- Adding bars to a graph on a finite vertex set does not increase `freedomNumber`. -/
theorem freedomNumber_le_of_le {V : Type*} [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    freedomNumber G' ≤ freedomNumber G := by
  have hcard : Nat.card G.edgeSet ≤ Nat.card G'.edgeSet :=
    Nat.card_mono (Set.toFinite G'.edgeSet) (SimpleGraph.edgeSet_mono h)
  rw [freedomNumber_sub_eq G G']; omega

/-- Strictly adding at least one bar on a finite vertex set strictly decreases `freedomNumber`. -/
theorem freedomNumber_strictAnti_addEdges {V : Type*} [Finite V] {G G' : SimpleGraph V}
    (h : G < G') : freedomNumber G' < freedomNumber G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
  have hssub : G.edgeSet ⊂ G'.edgeSet :=
    ⟨SimpleGraph.edgeSet_mono h.le, fun hsub ↦
      h.not_ge fun u v huv ↦ G.mem_edgeSet.mp (hsub (G'.mem_edgeSet.mpr huv))⟩
  have hfin : G.edgeFinset ⊂ G'.edgeFinset := by simpa [SimpleGraph.coe_edgeFinset] using hssub
  have hlt : Nat.card G.edgeSet < Nat.card G'.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [SimpleGraph.edgeFinset_card] using Finset.card_lt_card hfin
  rw [freedomNumber_sub_eq G G']; omega

/-- Subdividing $f$ quadrilateral faces by inserting cube-graph gadgets (adding $4f$ vertices and
$8f$ bars) preserves `freedomNumber`. -/
theorem freedomNumber_preserved_of_quadCubeSubdivision {V V' : Type*}
    (G : SimpleGraph V) (G' : SimpleGraph V') (f : ℕ)
    (hv : Nat.card V' = Nat.card V + 4 * f)
    (he : Nat.card G'.edgeSet = Nat.card G.edgeSet + 8 * f) :
    freedomNumber G' = freedomNumber G := by
  rw [freedomNumber_def, freedomNumber_def, hv, he]; push_cast; ring

/-- A finite family of self-stresses with distinguishing bars (each stress nonzero on its own bar
and zero on all other distinguishing bars) is linearly independent and lower-bounds
`selfStressDim`. -/
theorem linearIndependent_localSelfStresses {V ι : Type*} [Fintype V] [Finite ι]
    {G : SimpleGraph V} {p : V → Plane} {ω : ι → G.edgeSet → ℝ} {e : ι → G.edgeSet}
    (hω : ∀ i, IsSelfStress G p (ω i))
    (hdiag : ∀ i, ω i (e i) ≠ 0)
    (hoff : ∀ i j, j ≠ i → ω j (e i) = 0) :
    LinearIndependent ℝ ω ∧ Nat.card ι ≤ selfStressDim G p := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hli : LinearIndependent ℝ ω := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have heval := congr_fun hg (e i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff i j hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at heval
    exact (mul_eq_zero.mp heval).resolve_right (hdiag i)
  refine ⟨hli, ?_⟩
  let f : ι → selfStressSubmodule G p := fun i ↦ ⟨ω i, mem_selfStressSubmodule_iff.mpr (hω i)⟩
  have hf : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (selfStressSubmodule G p).subtype hli
  rw [selfStressDim_def, Nat.card_eq_fintype_card]
  exact hf.fintype_card_le_finrank

end GeneralLemmas

/-! ### Private geometry helpers -/

section GeometryHelpers

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by decide +revert

private theorem mem_openSegment_plane {a b x : Plane} (hx : x ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      x 0 = (1 - t) * a 0 + t * b 0 ∧
      x 1 = (1 - t) * a 1 + t * b 1 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨t, ht0, ht1, ?_, ?_⟩ <;> simp [AffineMap.lineMap_apply_module]

private theorem affineSpan_eq_top_of_three_points {V : Type*} (p : V → Plane)
    {v₀ v₁ v₂ : V} (hdet : (p v₁ 0 - p v₀ 0) * (p v₂ 1 - p v₀ 1) -
      (p v₁ 1 - p v₀ 1) * (p v₂ 0 - p v₀ 0) ≠ 0) :
    affineSpan ℝ (Set.range p) = ⊤ := by
  rw [eq_top_iff]; intro w _
  set D : ℝ := (p v₁ 0 - p v₀ 0) * (p v₂ 1 - p v₀ 1) -
    (p v₁ 1 - p v₀ 1) * (p v₂ 0 - p v₀ 0)
  set α : ℝ := ((w 0 - p v₀ 0) * (p v₂ 1 - p v₀ 1) -
    (w 1 - p v₀ 1) * (p v₂ 0 - p v₀ 0)) / D
  set β : ℝ := ((p v₁ 0 - p v₀ 0) * (w 1 - p v₀ 1) -
    (p v₁ 1 - p v₀ 1) * (w 0 - p v₀ 0)) / D
  let idx : Fin 3 → V := fun | 0 => v₀ | 1 => v₁ | 2 => v₂
  let wts : Fin 3 → ℝ := fun | 0 => 1 - α - β | 1 => α | 2 => β
  have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
  have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p v₀)]
    ext c
    rcases fin2_cases c with rfl | rfl <;>
      simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
        vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        idx, wts, α, β] <;>
      (field_simp [hdet]; simp only [D]; ring)
  rw [← hw_eq]
  exact affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
    (affineCombination_mem_affineSpan hw_sum (p ∘ idx))

end GeometryHelpers

/-! ### Certified planar 3x3 square grid (Figure 11(a)) -/

section Fig11a

/-- Graph of the 3x3 square grid on `Fin 4 × Fin 4` (16 vertices, 24 bars). -/
def fig11aGraph : SimpleGraph (Fin 4 × Fin 4) where
  Adj u v :=
    (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) ∨
    (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hy, h1 | h2⟩ | ⟨hx, h1 | h2⟩
    · exact Or.inl ⟨hy.symm, Or.inr h1⟩
    · exact Or.inl ⟨hy.symm, Or.inl h2⟩
    · exact Or.inr ⟨hx.symm, Or.inr h1⟩
    · exact Or.inr ⟨hx.symm, Or.inl h2⟩⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩ <;> omega⟩

@[simp]
theorem fig11aGraph_adj (u v : Fin 4 × Fin 4) :
    fig11aGraph.Adj u v ↔
      (u.2 = v.2 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)) ∨
      (u.1 = v.1 ∧ (u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1)) := by
  rfl

private instance instDecidableRelFig11aGraph : DecidableRel fig11aGraph.Adj := fun u v ↦
  decidable_of_iff' _ (fig11aGraph_adj u v)

/-- Exact planar coordinates for the 3x3 square grid: $(2i - 1, -2j)$ for
$(i, j) \in \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
noncomputable def fig11aConfig (v : Fin 4 × Fin 4) : Plane :=
  ratPoint (2 * (v.1 : ℚ) - 1, -2 * (v.2 : ℚ))

theorem fig11aConfig_def (v : Fin 4 × Fin 4) :
    fig11aConfig v = ratPoint (2 * (v.1 : ℚ) - 1, -2 * (v.2 : ℚ)) := by rfl

@[simp]
theorem fig11aConfig_apply_zero (v : Fin 4 × Fin 4) :
    fig11aConfig v 0 = 2 * (v.1.1 : ℝ) - 1 := by simp [fig11aConfig_def]

@[simp]
theorem fig11aConfig_apply_one (v : Fin 4 × Fin 4) :
    fig11aConfig v 1 = -2 * (v.2.1 : ℝ) := by simp [fig11aConfig_def]

private theorem fig11aConfig_injective : Function.Injective fig11aConfig := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 : (2 : ℝ) * (i₁.1 : ℝ) - 1 = 2 * (i₂.1 : ℝ) - 1 := by simpa using congr_arg (· 0) h
  have h1 : (-2 : ℝ) * (j₁.1 : ℝ) = -2 * (j₂.1 : ℝ) := by simpa using congr_arg (· 1) h
  exact Prod.ext (Fin.ext (Nat.cast_injective (by linarith : (i₁.1 : ℝ) = i₂.1)))
    (Fin.ext (Nat.cast_injective (by linarith : (j₁.1 : ℝ) = j₂.1)))

private theorem fig11a_openSegment_coords {u v : Fin 4 × Fin 4} (h : fig11aGraph.Adj u v)
    {x : Plane} (hx : x ∈ openSegment ℝ (fig11aConfig u) (fig11aConfig v)) :
    (∃ (i : Fin 3) (j : Fin 4), s(u, v) = s((i.castSucc, j), (i.succ, j)) ∧
      x 1 = -2 * (j.1 : ℝ) ∧ 2 * (i.1 : ℝ) - 1 < x 0 ∧ x 0 < 2 * (i.1 : ℝ) + 1) ∨
    (∃ (i : Fin 4) (j : Fin 3), s(u, v) = s((i, j.castSucc), (i, j.succ)) ∧
      x 0 = 2 * (i.1 : ℝ) - 1 ∧ -2 * (j.1 : ℝ) - 2 < x 1 ∧ x 1 < -2 * (j.1 : ℝ)) := by
  have hH : ∀ {i : Fin 3} {j : Fin 4},
      x ∈ openSegment ℝ (fig11aConfig (i.castSucc, j)) (fig11aConfig (i.succ, j)) →
      x 1 = -2 * (j.1 : ℝ) ∧ 2 * (i.1 : ℝ) - 1 < x 0 ∧ x 0 < 2 * (i.1 : ℝ) + 1 := by
    intro i j hx'
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_plane hx'
    simp only [fig11aConfig_apply_zero, fig11aConfig_apply_one, Fin.val_castSucc,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx0 hx1
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  have hV : ∀ {i : Fin 4} {j : Fin 3},
      x ∈ openSegment ℝ (fig11aConfig (i, j.castSucc)) (fig11aConfig (i, j.succ)) →
      x 0 = 2 * (i.1 : ℝ) - 1 ∧ -2 * (j.1 : ℝ) - 2 < x 1 ∧ x 1 < -2 * (j.1 : ℝ) := by
    intro i j hx'
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_plane hx'
    simp only [fig11aConfig_apply_zero, fig11aConfig_apply_one, Fin.val_castSucc,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] at hx0 hx1
    exact ⟨by linarith, by nlinarith, by nlinarith⟩
  rcases h with ⟨hy, h1 | h2⟩ | ⟨hx_eq, h1 | h2⟩
  · let i : Fin 3 := ⟨u.1.1, by omega⟩
    have hu : u = (i.castSucc, u.2) := Prod.ext (Fin.ext rfl) rfl
    have hv : v = (i.succ, u.2) := Prod.ext (Fin.ext (by simp [i, h1])) hy.symm
    rw [hu, hv] at hx ⊢
    exact Or.inl ⟨i, u.2, rfl, hH hx⟩
  · let i : Fin 3 := ⟨v.1.1, by omega⟩
    have hv : v = (i.castSucc, v.2) := Prod.ext (Fin.ext rfl) rfl
    have hu : u = (i.succ, v.2) := Prod.ext (Fin.ext (by simp [i, h2])) hy
    rw [hu, hv, openSegment_symm] at hx
    exact Or.inl ⟨i, v.2, by rw [hu, hv, Sym2.eq_swap], hH hx⟩
  · let j : Fin 3 := ⟨u.2.1, by omega⟩
    have hu : u = (u.1, j.castSucc) := Prod.ext rfl (Fin.ext rfl)
    have hv : v = (u.1, j.succ) := Prod.ext hx_eq.symm (Fin.ext (by simp [j, h1]))
    rw [hu, hv] at hx ⊢
    exact Or.inr ⟨u.1, j, rfl, hV hx⟩
  · let j : Fin 3 := ⟨v.2.1, by omega⟩
    have hv : v = (v.1, j.castSucc) := Prod.ext rfl (Fin.ext rfl)
    have hu : u = (v.1, j.succ) := Prod.ext hx_eq (Fin.ext (by simp [j, h2]))
    rw [hu, hv, openSegment_symm] at hx
    exact Or.inr ⟨v.1, j, by rw [hu, hv, Sym2.eq_swap], hV hx⟩

/-- The 3x3 square grid is a valid planar bar-joint framework. -/
theorem fig11a_isPlanarFramework : IsPlanarFramework fig11aGraph fig11aConfig := by
  rw [isPlanarFramework_iff]
  refine ⟨fig11aConfig_injective,
    affineSpan_eq_top_of_three_points fig11aConfig (v₀ := (0, 0)) (v₁ := (1, 0)) (v₂ := (0, 1))
      (by norm_num), ?_⟩
  rw [isNonCrossingBars_iff]
  refine ⟨fun {u₁ v₁ u₂ v₂} h₁ h₂ hne ↦ ?_, fun {u v} k huv hk ↦ ?_⟩
  · rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases fig11a_openSegment_coords h₁ hx₁ with
      ⟨i₁, j₁, hs₁, hy₁, hl₁, hr₁⟩ | ⟨i₁, j₁, hs₁, hx_eq₁, hl₁, hr₁⟩ <;>
    rcases fig11a_openSegment_coords h₂ hx₂ with
      ⟨i₂, j₂, hs₂, hy₂, hl₂, hr₂⟩ | ⟨i₂, j₂, hs₂, hx_eq₂, hl₂, hr₂⟩
    · have hj : j₁ = j₂ := Fin.ext (Nat.cast_injective (by linarith : (j₁.1 : ℝ) = j₂.1))
      have hi₁ : i₁.1 < i₂.1 + 1 := by exact_mod_cast (by linarith : (i₁.1 : ℝ) < i₂.1 + 1)
      have hi₂ : i₂.1 < i₁.1 + 1 := by exact_mod_cast (by linarith : (i₂.1 : ℝ) < i₁.1 + 1)
      exact hne (by rw [hs₁, hs₂, Fin.ext (by omega : i₁.1 = i₂.1), hj])
    · have h1 : i₁.1 < i₂.1 := by exact_mod_cast (by linarith : (i₁.1 : ℝ) < i₂.1)
      have h2 : i₂.1 < i₁.1 + 1 := by exact_mod_cast (by linarith : (i₂.1 : ℝ) < i₁.1 + 1)
      omega
    · have h1 : i₂.1 < i₁.1 := by exact_mod_cast (by linarith : (i₂.1 : ℝ) < i₁.1)
      have h2 : i₁.1 < i₂.1 + 1 := by exact_mod_cast (by linarith : (i₁.1 : ℝ) < i₂.1 + 1)
      omega
    · have hi : i₁ = i₂ := Fin.ext (Nat.cast_injective (by linarith : (i₁.1 : ℝ) = i₂.1))
      have hj₁ : j₁.1 < j₂.1 + 1 := by exact_mod_cast (by linarith : (j₁.1 : ℝ) < j₂.1 + 1)
      have hj₂ : j₂.1 < j₁.1 + 1 := by exact_mod_cast (by linarith : (j₂.1 : ℝ) < j₁.1 + 1)
      exact hne (by rw [hs₁, hs₂, hi, Fin.ext (by omega : j₁.1 = j₂.1)])
  · rcases fig11a_openSegment_coords huv hk with
      ⟨i, _, _, _, hl, hr⟩ | ⟨_, j, _, _, hl, hr⟩
    · simp only [fig11aConfig_apply_zero] at hl hr
      have h1 : i.1 < k.1.1 := by exact_mod_cast (by linarith : (i.1 : ℝ) < k.1.1)
      have h2 : k.1.1 < i.1 + 1 := by exact_mod_cast (by linarith : (k.1.1 : ℝ) < i.1 + 1)
      omega
    · simp only [fig11aConfig_apply_one] at hl hr
      have h1 : j.1 < k.2.1 := by exact_mod_cast (by linarith : (j.1 : ℝ) < k.2.1)
      have h2 : k.2.1 < j.1 + 1 := by exact_mod_cast (by linarith : (k.2.1 : ℝ) < j.1 + 1)
      omega

private def fig11aHorizEdge (i : Fin 3) (j : Fin 4) : fig11aGraph.edgeSet :=
  ⟨s((i.castSucc, j), (i.succ, j)), by simp⟩

private def fig11aVertEdge (i : Fin 4) (j : Fin 3) : fig11aGraph.edgeSet :=
  ⟨s((i, j.castSucc), (i, j.succ)), by simp⟩

private noncomputable def fig11aEdgeEquiv :
    (Fin 3 × Fin 4) ⊕ (Fin 4 × Fin 3) ≃ fig11aGraph.edgeSet :=
  Equiv.ofBijective
    (Sum.elim (fun p ↦ fig11aHorizEdge p.1 p.2) (fun p ↦ fig11aVertEdge p.1 p.2))
    ⟨by
      rintro (⟨i₁, j₁⟩ | ⟨i₁, j₁⟩) (⟨i₂, j₂⟩ | ⟨i₂, j₂⟩) h
      · have hs := congr_arg Subtype.val h
        simp only [Sum.elim_inl, fig11aHorizEdge, Sym2.eq_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨⟨hi, hj⟩, _⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        · exact congr_arg Sum.inl (Prod.ext (Fin.ext (by simpa using congr_arg Fin.val hi)) hj)
        · have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; simp at *; omega
      · have hs := congr_arg Subtype.val h
        simp only [Sum.elim_inl, Sum.elim_inr, fig11aHorizEdge, fig11aVertEdge,
          Sym2.eq_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
          (have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; simp at *; omega)
      · have hs := congr_arg Subtype.val h
        simp only [Sum.elim_inl, Sum.elim_inr, fig11aHorizEdge, fig11aVertEdge,
          Sym2.eq_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ <;>
          (have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; simp at *; omega)
      · have hs := congr_arg Subtype.val h
        simp only [Sum.elim_inr, fig11aVertEdge, Sym2.eq_iff, Prod.mk.injEq] at hs
        rcases hs with ⟨⟨hi, hj⟩, _⟩ | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
        · exact congr_arg Sum.inr (Prod.ext hi (Fin.ext (by simpa using congr_arg Fin.val hj)))
        · have := congr_arg Fin.val h1; have := congr_arg Fin.val h2; simp at *; omega,
    by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases fig11aGraph.mem_edgeSet.mp he with ⟨hy, h1 | h2⟩ | ⟨hx, h1 | h2⟩
        · let i : Fin 3 := ⟨u.1.1, by omega⟩
          refine ⟨.inl (i, u.2), Subtype.ext ?_⟩
          change s((i.castSucc, u.2), (i.succ, u.2)) = s(u, v)
          exact congrArg₂ (fun a b ↦ s(a, b))
            (Prod.ext (Fin.ext rfl) rfl)
            (Prod.ext (Fin.ext (by simp [i, h1])) hy)
        · let i : Fin 3 := ⟨v.1.1, by omega⟩
          refine ⟨.inl (i, v.2), Subtype.ext ?_⟩
          have hv : (i.castSucc, v.2) = v := Prod.ext (Fin.ext rfl) rfl
          have hu : (i.succ, v.2) = u := Prod.ext (Fin.ext (by simp [i, h2])) hy.symm
          change s((i.castSucc, v.2), (i.succ, v.2)) = s(u, v)
          rw [hv, hu, Sym2.eq_swap]
        · let j : Fin 3 := ⟨u.2.1, by omega⟩
          refine ⟨.inr (u.1, j), Subtype.ext ?_⟩
          change s((u.1, j.castSucc), (u.1, j.succ)) = s(u, v)
          exact congrArg₂ (fun a b ↦ s(a, b))
            (Prod.ext rfl (Fin.ext rfl))
            (Prod.ext hx (Fin.ext (by simp [j, h1])))
        · let j : Fin 3 := ⟨v.2.1, by omega⟩
          refine ⟨.inr (v.1, j), Subtype.ext ?_⟩
          have hv : (v.1, j.castSucc) = v := Prod.ext rfl (Fin.ext rfl)
          have hu : (v.1, j.succ) = u := Prod.ext hx.symm (Fin.ext (by simp [j, h2]))
          change s((v.1, j.castSucc), (v.1, j.succ)) = s(u, v)
          rw [hv, hu, Sym2.eq_swap]⟩

/-- Vertex count ($16$), bar count ($24$), and freedom number ($k = 5$) of the 3x3 square grid. -/
theorem fig11a_counts :
    Nat.card (Fin 4 × Fin 4) = 16 ∧
    Nat.card fig11aGraph.edgeSet = 24 ∧
    freedomNumber fig11aGraph = 5 := by
  have hv : Nat.card (Fin 4 × Fin 4) = 16 := by simp
  have he : Nat.card fig11aGraph.edgeSet = 24 := by
    rw [← Nat.card_congr fig11aEdgeEquiv]; simp [Nat.card_eq_fintype_card]
  exact ⟨hv, he, by rw [freedomNumber_def, hv, he]; norm_num⟩

private theorem fig11a_eq_zero_at_coord0 {ω : fig11aGraph.edgeSet → ℝ}
    (hω : IsSelfStress fig11aGraph fig11aConfig ω) (i j : Fin 4) :
    ∑ i' : Fin 4,
      (if h : fig11aGraph.Adj (i, j) (i', j) then
        ω ⟨s((i, j), (i', j)), fig11aGraph.mem_edgeSet.mpr h⟩ else 0) *
      (2 * (i.1 : ℝ) - 2 * (i'.1 : ℝ)) = 0 := by
  have h0 := congr_arg (fun x : Plane ↦ x 0) ((isSelfStress_iff.mp hω) (i, j))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, fig11aConfig_apply_zero] at h0
  rw [Fintype.sum_prod_type] at h0
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · ring
  · intro j' _ hj'
    split_ifs with hadj
    · rcases (fig11aGraph_adj _ _).mp hadj with ⟨hy, _⟩ | ⟨hx, _⟩
      · exact (hj' hy.symm).elim
      · dsimp at hx
        have hzero : 2 * (i.1 : ℝ) - 1 - (2 * ((i', j').1.1 : ℝ) - 1) = 0 := by
          dsimp; rw [hx]; ring
        rw [hzero, mul_zero]
    · ring
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private theorem fig11a_eq_zero_at_coord1 {ω : fig11aGraph.edgeSet → ℝ}
    (hω : IsSelfStress fig11aGraph fig11aConfig ω) (i j : Fin 4) :
    ∑ j' : Fin 4,
      (if h : fig11aGraph.Adj (i, j) (i, j') then
        ω ⟨s((i, j), (i, j')), fig11aGraph.mem_edgeSet.mpr h⟩ else 0) *
      (-2 * (j.1 : ℝ) + 2 * (j'.1 : ℝ)) = 0 := by
  have h1 := congr_arg (fun x : Plane ↦ x 1) ((isSelfStress_iff.mp hω) (i, j))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, fig11aConfig_apply_one] at h1
  rw [Fintype.sum_prod_type_right] at h1
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro i' _ hi'
    split_ifs with hadj
    · rcases (fig11aGraph_adj _ _).mp hadj with ⟨hy, _⟩ | ⟨hx, _⟩
      · dsimp at hy
        have hzero : -2 * (j.1 : ℝ) - -2 * ((i', j').2.1 : ℝ) = 0 := by
          dsimp; rw [hy]; ring
        rw [hzero, mul_zero]
      · exact (hi' hx.symm).elim
    · ring
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem fig11a_selfStress_eq_zero {ω : fig11aGraph.edgeSet → ℝ}
    (hω : IsSelfStress fig11aGraph fig11aConfig ω) : ω = 0 := by
  have hHoriz : ∀ (i : Fin 3) (j : Fin 4), ω (fig11aHorizEdge i j) = 0 := by
    intro i j
    have h0 := fig11a_eq_zero_at_coord0 hω 0 j
    have h1 := fig11a_eq_zero_at_coord0 hω 1 j
    have h2 := fig11a_eq_zero_at_coord0 hω 2 j
    simp only [Fin.sum_univ_four, fig11aGraph_adj] at h0 h1 h2
    have hw0 : ω (fig11aHorizEdge 0 j) = 0 := by
      have h0' : ω (fig11aHorizEdge 0 j) * (2 * (0 : ℝ) - 2 * 1) = 0 := by
        simpa [fig11aHorizEdge] using h0
      linarith
    have hw1 : ω (fig11aHorizEdge 1 j) = 0 := by
      have h1' : ω ⟨s((1, j), (0, j)), by simp⟩ * (2 * (1 : ℝ) - 2 * 0) +
          ω (fig11aHorizEdge 1 j) * (2 * (1 : ℝ) - 2 * 2) = 0 := by
        simpa [fig11aHorizEdge] using h1
      rw [show (⟨s((1, j), (0, j)), by simp⟩ : fig11aGraph.edgeSet) =
        fig11aHorizEdge 0 j from Subtype.ext Sym2.eq_swap, hw0] at h1'
      linarith
    have hw2 : ω (fig11aHorizEdge 2 j) = 0 := by
      have h2' : ω ⟨s((2, j), (1, j)), by simp⟩ * (2 * (2 : ℝ) - 2 * 1) +
          ω (fig11aHorizEdge 2 j) * (2 * (2 : ℝ) - 2 * 3) = 0 := by
        simpa [fig11aHorizEdge] using h2
      rw [show (⟨s((2, j), (1, j)), by simp⟩ : fig11aGraph.edgeSet) =
        fig11aHorizEdge 1 j from Subtype.ext Sym2.eq_swap, hw1] at h2'
      linarith
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  have hVert : ∀ (i : Fin 4) (j : Fin 3), ω (fig11aVertEdge i j) = 0 := by
    intro i j
    have h0 := fig11a_eq_zero_at_coord1 hω i 0
    have h1 := fig11a_eq_zero_at_coord1 hω i 1
    have h2 := fig11a_eq_zero_at_coord1 hω i 2
    simp only [Fin.sum_univ_four, fig11aGraph_adj] at h0 h1 h2
    have hw0 : ω (fig11aVertEdge i 0) = 0 := by
      have h0' : ω (fig11aVertEdge i 0) * (-2 * (0 : ℝ) + 2 * 1) = 0 := by
        simpa [fig11aVertEdge] using h0
      linarith
    have hw1 : ω (fig11aVertEdge i 1) = 0 := by
      have h1' : ω ⟨s((i, 1), (i, 0)), by simp⟩ * (-2 * (1 : ℝ) + 2 * 0) +
          ω (fig11aVertEdge i 1) * (-2 * (1 : ℝ) + 2 * 2) = 0 := by
        simpa [fig11aVertEdge] using h1
      rw [show (⟨s((i, 1), (i, 0)), by simp⟩ : fig11aGraph.edgeSet) =
        fig11aVertEdge i 0 from Subtype.ext Sym2.eq_swap, hw0] at h1'
      linarith
    have hw2 : ω (fig11aVertEdge i 2) = 0 := by
      have h2' : ω ⟨s((i, 2), (i, 1)), by simp⟩ * (-2 * (2 : ℝ) + 2 * 1) +
          ω (fig11aVertEdge i 2) * (-2 * (2 : ℝ) + 2 * 3) = 0 := by
        simpa [fig11aVertEdge] using h2
      rw [show (⟨s((i, 2), (i, 1)), by simp⟩ : fig11aGraph.edgeSet) =
        fig11aVertEdge i 1 from Subtype.ext Sym2.eq_swap, hw1] at h2'
      linarith
    fin_cases j
    · exact hw0
    · exact hw1
    · exact hw2
  ext e
  obtain ⟨x, rfl⟩ := fig11aEdgeEquiv.surjective e
  rcases x with ⟨i, j⟩ | ⟨i, j⟩
  · exact hHoriz i j
  · exact hVert i j

/-- The 3x3 square grid has no nonzero self-stresses ($s = 0$) and exactly $m = 5$ mechanisms. -/
theorem fig11a_selfStressDim_eq_zero :
    selfStressSubmodule fig11aGraph fig11aConfig = ⊥ ∧
    selfStressDim fig11aGraph fig11aConfig = 0 ∧
    mechanismDim fig11aGraph fig11aConfig = 5 := by
  have hbot : selfStressSubmodule fig11aGraph fig11aConfig = ⊥ := by
    rw [eq_bot_iff]
    intro ω hω
    exact (Submodule.mem_bot ℝ).mpr (fig11a_selfStress_eq_zero (mem_selfStressSubmodule_iff.mp hω))
  have hs : selfStressDim fig11aGraph fig11aConfig = 0 := by
    rw [selfStressDim_def, hbot, finrank_bot]
  have hm : mechanismDim fig11aGraph fig11aConfig = 5 := by
    have hmax := maxwell_rule fig11aGraph fig11a_isPlanarFramework.affineSpan_eq_top
    rw [hs, fig11a_counts.2.2] at hmax; omega
  exact ⟨hbot, hs, hm⟩

end Fig11a

/-! ### Certified cube-subdivided 3x3 grid and nine local face self-stresses (Figure 11(b)) -/

section Fig11b

/-- Vertex set of the cube-subdivided 3x3 grid: 16 outer grid vertices plus 9 faces $\times$ 4
inner square vertices (52 vertices total). -/
abbrev Fig11bVert : Type := (Fin 4 × Fin 4) ⊕ ((Fin 3 × Fin 3) × (Fin 2 × Fin 2))

/-- Outer corner of quadrilateral face `f` indexed by `(a, b) : Fin 2 × Fin 2`. -/
def fig11bCellCorner (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) : Fin 4 × Fin 4 :=
  (⟨f.1.1 + ab.1.1, by omega⟩, ⟨f.2.1 + ab.2.1, by omega⟩)

@[simp]
theorem fig11bCellCorner_fst (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) :
    (fig11bCellCorner f ab).1.1 = f.1.1 + ab.1.1 := by rfl

@[simp]
theorem fig11bCellCorner_snd (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) :
    (fig11bCellCorner f ab).2.1 = f.2.1 + ab.2.1 := by rfl

private def flipFin2 (x : Fin 2) : Fin 2 := ⟨1 - x.1, by omega⟩

private theorem flipFin2_ne (x : Fin 2) : flipFin2 x ≠ x := by fin_cases x <;> decide

private theorem eq_flipFin2_of_ne {x y : Fin 2} (h : y ≠ x) : y = flipFin2 x := by
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;>
    simp_all [flipFin2]

/-- Graph of the cube-subdivided 3x3 grid on `Fig11bVert` (52 vertices, 96 bars). -/
def fig11bGraph : SimpleGraph Fig11bVert where
  Adj u v :=
    match u, v with
    | .inl p, .inl q => fig11aGraph.Adj p q
    | .inr (f₁, (a₁, b₁)), .inr (f₂, (a₂, b₂)) =>
        f₁ = f₂ ∧ ((a₁ ≠ a₂ ∧ b₁ = b₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂))
    | .inl p, .inr (f, ab) => p = fig11bCellCorner f ab
    | .inr (f, ab), .inl p => p = fig11bCellCorner f ab
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact fig11aGraph.symm.symm _ _ h
    · exact h
    · exact h
    · rcases h with ⟨hf, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨hf.symm, Or.inl ⟨ha.symm, hb.symm⟩⟩
      · exact ⟨hf.symm, Or.inr ⟨ha.symm, hb.symm⟩⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl p => exact fig11aGraph.loopless.irrefl p h
    | inr q =>
      rcases h with ⟨_, ⟨ha, _⟩ | ⟨_, hb⟩⟩
      · exact ha rfl
      · exact hb rfl⟩

@[simp]
theorem fig11bGraph_adj_inl_inl (p q : Fin 4 × Fin 4) :
    fig11bGraph.Adj (.inl p) (.inl q) ↔ fig11aGraph.Adj p q := by rfl

@[simp]
theorem fig11bGraph_adj_inr_inr (f₁ f₂ : Fin 3 × Fin 3) (a₁ b₁ a₂ b₂ : Fin 2) :
    fig11bGraph.Adj (.inr (f₁, (a₁, b₁))) (.inr (f₂, (a₂, b₂))) ↔
      f₁ = f₂ ∧ ((a₁ ≠ a₂ ∧ b₁ = b₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂)) := by rfl

@[simp]
theorem fig11bGraph_adj_inl_inr (p : Fin 4 × Fin 4) (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) :
    fig11bGraph.Adj (.inl p) (.inr (f, ab)) ↔ p = fig11bCellCorner f ab := by rfl

@[simp]
theorem fig11bGraph_adj_inr_inl (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) (p : Fin 4 × Fin 4) :
    fig11bGraph.Adj (.inr (f, ab)) (.inl p) ↔ p = fig11bCellCorner f ab := by rfl

private instance instDecidableRelFig11bGraph : DecidableRel fig11bGraph.Adj
  | .inl p, .inl q => decidable_of_iff' _ (fig11bGraph_adj_inl_inl p q)
  | .inl p, .inr (f, ab) => decidable_of_iff' _ (fig11bGraph_adj_inl_inr p f ab)
  | .inr (f, ab), .inl p => decidable_of_iff' _ (fig11bGraph_adj_inr_inl f ab p)
  | .inr (f₁, (a₁, b₁)), .inr (f₂, (a₂, b₂)) =>
      decidable_of_iff' _ (fig11bGraph_adj_inr_inr f₁ f₂ a₁ b₁ a₂ b₂)

/-- Exact planar coordinates for the cube-subdivided 3x3 grid: outer vertices match
`fig11aConfig`, and inner vertices of cell $(r, c)$ lie at $(2r - \frac{1}{2} + a,
-2c - \frac{1}{2} - b)$. -/
noncomputable def fig11bConfig : Fig11bVert → Plane
  | .inl v => fig11aConfig v
  | .inr ((r, c), (a, b)) =>
      ratPoint (2 * (r : ℚ) - 1 / 2 + (a : ℚ), -2 * (c : ℚ) - 1 / 2 - (b : ℚ))

theorem fig11bConfig_def (v : Fig11bVert) :
    fig11bConfig v = match v with
      | .inl p => fig11aConfig p
      | .inr ((r, c), (a, b)) =>
          ratPoint (2 * (r : ℚ) - 1 / 2 + (a : ℚ), -2 * (c : ℚ) - 1 / 2 - (b : ℚ)) := by
  cases v <;> rfl

@[simp]
theorem fig11bConfig_inl (v : Fin 4 × Fin 4) : fig11bConfig (.inl v) = fig11aConfig v := by rfl

@[simp]
theorem fig11bConfig_inr_zero (r c : Fin 3) (a b : Fin 2) :
    fig11bConfig (.inr ((r, c), (a, b))) 0 = 2 * (r.1 : ℝ) - 1 / 2 + (a.1 : ℝ) := by
  simp [fig11bConfig_def]

@[simp]
theorem fig11bConfig_inr_one (r c : Fin 3) (a b : Fin 2) :
    fig11bConfig (.inr ((r, c), (a, b))) 1 = -2 * (c.1 : ℝ) - 1 / 2 - (b.1 : ℝ) := by
  simp [fig11bConfig_def]

private theorem fig11bConfig_injective : Function.Injective fig11bConfig := by
  rintro (p | ⟨⟨r₁, c₁⟩, ⟨a₁, b₁⟩⟩) (q | ⟨⟨r₂, c₂⟩, ⟨a₂, b₂⟩⟩) h
  · exact congr_arg Sum.inl (fig11aConfig_injective h)
  · have h0 := congr_arg (· 0) h
    simp only [fig11bConfig_inl, fig11aConfig_apply_zero, fig11bConfig_inr_zero] at h0
    have hnat : 4 * p.1.1 = 4 * r₂.1 + 2 * a₂.1 + 1 := by
      exact_mod_cast (by linarith : (4 * p.1.1 : ℝ) = (4 * r₂.1 + 2 * a₂.1 + 1 : ℝ))
    omega
  · have h0 := congr_arg (· 0) h
    simp only [fig11bConfig_inl, fig11aConfig_apply_zero, fig11bConfig_inr_zero] at h0
    have hnat : 4 * q.1.1 = 4 * r₁.1 + 2 * a₁.1 + 1 := by
      exact_mod_cast (by linarith : (4 * q.1.1 : ℝ) = (4 * r₁.1 + 2 * a₁.1 + 1 : ℝ))
    omega
  · have h0 := congr_arg (· 0) h; have h1 := congr_arg (· 1) h
    simp only [fig11bConfig_inr_zero, fig11bConfig_inr_one] at h0 h1
    have hx : 2 * r₁.1 + a₁.1 = 2 * r₂.1 + a₂.1 := by
      exact_mod_cast (by linarith : (2 * r₁.1 + a₁.1 : ℝ) = 2 * r₂.1 + a₂.1)
    have hy : 2 * c₁.1 + b₁.1 = 2 * c₂.1 + b₂.1 := by
      exact_mod_cast (by linarith : (2 * c₁.1 + b₁.1 : ℝ) = 2 * c₂.1 + b₂.1)
    have ha₁ := a₁.2; have ha₂ := a₂.2; have hb₁ := b₁.2; have hb₂ := b₂.2
    have hr : r₁ = r₂ := Fin.ext (by omega)
    have hc : c₁ = c₂ := Fin.ext (by omega)
    have ha : a₁ = a₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hr hc ha hb; rfl

private def InOpenCell (f : Fin 3 × Fin 3) (x : Plane) : Prop :=
  2 * (f.1.1 : ℝ) - 1 < x 0 ∧ x 0 < 2 * (f.1.1 : ℝ) + 1 ∧
  -2 * (f.2.1 : ℝ) - 2 < x 1 ∧ x 1 < -2 * (f.2.1 : ℝ)

private theorem inOpenCell_unique {f₁ f₂ : Fin 3 × Fin 3} {x : Plane}
    (h₁ : InOpenCell f₁ x) (h₂ : InOpenCell f₂ x) : f₁ = f₂ := by
  have hr₁ : f₁.1.1 < f₂.1.1 + 1 := by
    exact_mod_cast (by linarith [h₁.1, h₂.2.1] : (f₁.1.1 : ℝ) < f₂.1.1 + 1)
  have hr₂ : f₂.1.1 < f₁.1.1 + 1 := by
    exact_mod_cast (by linarith [h₂.1, h₁.2.1] : (f₂.1.1 : ℝ) < f₁.1.1 + 1)
  have hc₁ : f₂.2.1 < f₁.2.1 + 1 := by
    exact_mod_cast (by linarith [h₁.2.2.1, h₂.2.2.2] : (f₂.2.1 : ℝ) < f₁.2.1 + 1)
  have hc₂ : f₁.2.1 < f₂.2.1 + 1 := by
    exact_mod_cast (by linarith [h₂.2.2.1, h₁.2.2.2] : (f₁.2.1 : ℝ) < f₂.2.1 + 1)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem not_inOpenCell_of_outer_seg {p q : Fin 4 × Fin 4} (h : fig11aGraph.Adj p q)
    {x : Plane} (hx : x ∈ openSegment ℝ (fig11aConfig p) (fig11aConfig q)) (f : Fin 3 × Fin 3) :
    ¬ InOpenCell f x := by
  intro hc
  rcases fig11a_openSegment_coords h hx with ⟨_, j, _, hy, _, _⟩ | ⟨i, _, _, hx', _, _⟩
  · have h1 : f.2.1 < j.1 := by exact_mod_cast (by linarith [hc.2.2.2, hy] : (f.2.1 : ℝ) < j.1)
    have h2 : j.1 < f.2.1 + 1 := by
      exact_mod_cast (by linarith [hc.2.2.1, hy] : (j.1 : ℝ) < f.2.1 + 1)
    omega
  · have h1 : f.1.1 < i.1 := by exact_mod_cast (by linarith [hc.1, hx'] : (f.1.1 : ℝ) < i.1)
    have h2 : i.1 < f.1.1 + 1 := by
      exact_mod_cast (by linarith [hc.2.1, hx'] : (i.1 : ℝ) < f.1.1 + 1)
    omega

private theorem not_inOpenCell_of_outer_vert (p : Fin 4 × Fin 4) (f : Fin 3 × Fin 3) :
    ¬ InOpenCell f (fig11aConfig p) := by
  intro hc
  have h1 : f.1.1 < p.1.1 := by
    exact_mod_cast (by linarith [hc.1, fig11aConfig_apply_zero p] : (f.1.1 : ℝ) < p.1.1)
  have h2 : p.1.1 < f.1.1 + 1 := by
    exact_mod_cast (by linarith [hc.2.1, fig11aConfig_apply_zero p] : (p.1.1 : ℝ) < f.1.1 + 1)
  omega

private theorem inner_vert_inOpenCell (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) :
    InOpenCell f (fig11bConfig (.inr (f, ab))) := by
  rcases f with ⟨r, c⟩; rcases ab with ⟨a, b⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [fig11bConfig_inr_zero, fig11bConfig_inr_one,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; linarith)

/-- The eight interior bars of a single cube-subdivided quadrilateral face. -/
private inductive LocalBar : Type
  | h0 | h1 | v0 | v1 | s00 | s10 | s01 | s11
deriving DecidableEq

private def localBarEquiv : LocalBar ≃ Fin 8 where
  toFun | .h0 => 0 | .h1 => 1 | .v0 => 2 | .v1 => 3
        | .s00 => 4 | .s10 => 5 | .s01 => 6 | .s11 => 7
  invFun | 0 => .h0 | 1 => .h1 | 2 => .v0 | 3 => .v1
         | 4 => .s00 | 5 => .s10 | 6 => .s01 | 7 => .s11
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def LocalBar.region : LocalBar → ℝ → ℝ → Prop
  | .h0, u, v => -1 / 2 < u ∧ u < 1 / 2 ∧ v = 1 / 2
  | .h1, u, v => -1 / 2 < u ∧ u < 1 / 2 ∧ v = -1 / 2
  | .v0, u, v => u = -1 / 2 ∧ -1 / 2 < v ∧ v < 1 / 2
  | .v1, u, v => u = 1 / 2 ∧ -1 / 2 < v ∧ v < 1 / 2
  | .s00, u, v => -1 < u ∧ u < -1 / 2 ∧ 1 / 2 < v ∧ v < 1
  | .s10, u, v => 1 / 2 < u ∧ u < 1 ∧ 1 / 2 < v ∧ v < 1
  | .s01, u, v => -1 < u ∧ u < -1 / 2 ∧ -1 < v ∧ v < -1 / 2
  | .s11, u, v => 1 / 2 < u ∧ u < 1 ∧ -1 < v ∧ v < -1 / 2

private theorem localBar_region_inOpenCell {f : Fin 3 × Fin 3} {b : LocalBar} {x : Plane}
    (h : b.region (x 0 - 2 * f.1.1) (x 1 + 2 * f.2.1 + 1)) : InOpenCell f x := by
  cases b <;> simp only [LocalBar.region] at h <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem localBar_region_unique {b₁ b₂ : LocalBar} {u v : ℝ}
    (h₁ : b₁.region u v) (h₂ : b₂.region u v) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [LocalBar.region] at h₁ h₂ <;> first | rfl | linarith

private theorem not_localBar_region_innerVert (f : Fin 3 × Fin 3) (b : LocalBar)
    (ab : Fin 2 × Fin 2) :
    ¬ b.region (fig11bConfig (.inr (f, ab)) 0 - 2 * f.1.1)
      (fig11bConfig (.inr (f, ab)) 1 + 2 * f.2.1 + 1) := by
  rcases f with ⟨r, c⟩; rcases ab with ⟨a, c'⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl <;>
    cases b <;> simp only [LocalBar.region, fig11bConfig_inr_zero, fig11bConfig_inr_one,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;> intro h <;> linarith

private def fig11bOuterEdge (e : fig11aGraph.edgeSet) : fig11bGraph.edgeSet :=
  ⟨Sym2.map Sum.inl e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ p q => exact fig11bGraph.mem_edgeSet.mpr (fig11aGraph.mem_edgeSet.mp he)⟩

private def fig11bInnerHorizEdge (f : Fin 3 × Fin 3) (b : Fin 2) : fig11bGraph.edgeSet :=
  ⟨s(.inr (f, (0, b)), .inr (f, (1, b))), by simp⟩

private def fig11bInnerVertEdge (f : Fin 3 × Fin 3) (a : Fin 2) : fig11bGraph.edgeSet :=
  ⟨s(.inr (f, (a, 0)), .inr (f, (a, 1))), by simp⟩

private def fig11bSpokeEdge (f : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) : fig11bGraph.edgeSet :=
  ⟨s(.inl (fig11bCellCorner f ab), .inr (f, ab)), by simp⟩

private def fig11bLocalEdge (f : Fin 3 × Fin 3) : LocalBar → fig11bGraph.edgeSet
  | .h0 => fig11bInnerHorizEdge f 0
  | .h1 => fig11bInnerHorizEdge f 1
  | .v0 => fig11bInnerVertEdge f 0
  | .v1 => fig11bInnerVertEdge f 1
  | .s00 => fig11bSpokeEdge f (0, 0)
  | .s10 => fig11bSpokeEdge f (1, 0)
  | .s01 => fig11bSpokeEdge f (0, 1)
  | .s11 => fig11bSpokeEdge f (1, 1)

private theorem fig11b_openSegment_classify {u v : Fig11bVert} (h : fig11bGraph.Adj u v)
    {x : Plane} (hx : x ∈ openSegment ℝ (fig11bConfig u) (fig11bConfig v)) :
    (∃ p q : Fin 4 × Fin 4, fig11aGraph.Adj p q ∧
      s(u, v) = s(.inl p, .inl q) ∧ x ∈ openSegment ℝ (fig11aConfig p) (fig11aConfig q)) ∨
    (∃ (f : Fin 3 × Fin 3) (b : LocalBar), s(u, v) = (fig11bLocalEdge f b).1 ∧
      b.region (x 0 - 2 * f.1.1) (x 1 + 2 * f.2.1 + 1)) := by
  have hSpoke : ∀ (f : Fin 3 × Fin 3) (a c' : Fin 2),
      x ∈ openSegment ℝ (fig11bConfig (.inl (fig11bCellCorner f (a, c'))))
        (fig11bConfig (.inr (f, (a, c')))) →
      ∃ b : LocalBar, s(.inl (fig11bCellCorner f (a, c')), .inr (f, (a, c'))) =
        (fig11bLocalEdge f b).1 ∧ b.region (x 0 - 2 * f.1.1) (x 1 + 2 * f.2.1 + 1) := by
    intro ⟨r, c⟩ a c' hx'
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_plane hx'
    simp only [fig11bConfig_inl, fig11aConfig_apply_zero, fig11aConfig_apply_one,
      fig11bConfig_inr_zero, fig11bConfig_inr_one, fig11bCellCorner_fst,
      fig11bCellCorner_snd] at hx0 hx1
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl
    · refine ⟨.s00, rfl, ?_⟩
      simp only [LocalBar.region, Fin.val_zero, Nat.cast_add, Nat.cast_zero] at hx0 hx1 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨.s01, rfl, ?_⟩
      simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one] at hx0 hx1 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨.s10, rfl, ?_⟩
      simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one] at hx0 hx1 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · refine ⟨.s11, rfl, ?_⟩
      simp only [LocalBar.region, Fin.val_one, Nat.cast_add, Nat.cast_one] at hx0 hx1 ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  cases u with
  | inl p =>
    cases v with
    | inl q => exact Or.inl ⟨p, q, h, rfl, hx⟩
    | inr q =>
      rcases q with ⟨f, ⟨a, c'⟩⟩
      simp only [fig11bGraph_adj_inl_inr] at h; subst h
      obtain ⟨b, hs, hr⟩ := hSpoke f a c' hx
      exact Or.inr ⟨f, b, hs, hr⟩
  | inr p =>
    cases v with
    | inl q =>
      rcases p with ⟨f, ⟨a, c'⟩⟩
      simp only [fig11bGraph_adj_inr_inl] at h; subst h
      rw [openSegment_symm] at hx
      obtain ⟨b, hs, hr⟩ := hSpoke f a c' hx
      exact Or.inr ⟨f, b, Sym2.eq_swap.trans hs, hr⟩
    | inr q =>
      rcases p with ⟨⟨r₁, c₁⟩, ⟨a₁, b₁⟩⟩; rcases q with ⟨⟨r₂, c₂⟩, ⟨a₂, b₂⟩⟩
      simp only [fig11bGraph_adj_inr_inr] at h
      rcases h with ⟨hf, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩
      · cases hf
        obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_plane hx
        simp only [fig11bConfig_inr_zero, fig11bConfig_inr_one] at hx0 hx1
        right
        rcases fin2_cases a₁ with rfl | rfl <;> rcases fin2_cases a₂ with rfl | rfl
        · exact (ha rfl).elim
        · rcases fin2_cases b₁ with rfl | rfl
          · exact ⟨(r₁, c₁), .h0, rfl, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by nlinarith, by nlinarith, by linarith⟩⟩
          · exact ⟨(r₁, c₁), .h1, rfl, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by nlinarith, by nlinarith, by linarith⟩⟩
        · rcases fin2_cases b₁ with rfl | rfl
          · exact ⟨(r₁, c₁), .h0, Sym2.eq_swap, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by nlinarith, by nlinarith, by linarith⟩⟩
          · exact ⟨(r₁, c₁), .h1, Sym2.eq_swap, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by nlinarith, by nlinarith, by linarith⟩⟩
        · exact (ha rfl).elim
      · cases hf
        obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSegment_plane hx
        simp only [fig11bConfig_inr_zero, fig11bConfig_inr_one] at hx0 hx1
        right
        rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
        · exact (hb rfl).elim
        · rcases fin2_cases a₁ with rfl | rfl
          · exact ⟨(r₁, c₁), .v0, rfl, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by linarith, by nlinarith, by nlinarith⟩⟩
          · exact ⟨(r₁, c₁), .v1, rfl, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by linarith, by nlinarith, by nlinarith⟩⟩
        · rcases fin2_cases a₁ with rfl | rfl
          · exact ⟨(r₁, c₁), .v0, Sym2.eq_swap, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by linarith, by nlinarith, by nlinarith⟩⟩
          · exact ⟨(r₁, c₁), .v1, Sym2.eq_swap, by
              simp only [LocalBar.region, Fin.val_zero, Fin.val_one, Nat.cast_zero,
                Nat.cast_one] at hx0 hx1 ⊢
              exact ⟨by linarith, by nlinarith, by nlinarith⟩⟩
        · exact (hb rfl).elim

/-- The cube-subdivided 3x3 grid is a valid planar bar-joint framework. -/
theorem fig11b_isPlanarFramework : IsPlanarFramework fig11bGraph fig11bConfig := by
  rw [isPlanarFramework_iff]
  refine ⟨fig11bConfig_injective, ?_, ?_⟩
  · have hsub : Set.range fig11aConfig ⊆ Set.range fig11bConfig := by
      rintro x ⟨v, rfl⟩; exact ⟨.inl v, rfl⟩
    rw [eq_top_iff, ← fig11a_isPlanarFramework.affineSpan_eq_top]
    exact affineSpan_mono ℝ hsub
  · have hnc := isNonCrossingBars_iff.mp fig11a_isPlanarFramework.isNonCrossingBars
    rw [isNonCrossingBars_iff]
    refine ⟨fun {u₁ v₁ u₂ v₂} h₁ h₂ hne ↦ ?_, fun {u v} k huv hk ↦ ?_⟩
    · rw [Set.disjoint_left]; intro x hx₁ hx₂
      rcases fig11b_openSegment_classify h₁ hx₁ with
        ⟨p₁, q₁, ha₁, hs₁, hseg₁⟩ | ⟨f₁, b₁, hs₁, hr₁⟩ <;>
      rcases fig11b_openSegment_classify h₂ hx₂ with
        ⟨p₂, q₂, ha₂, hs₂, hseg₂⟩ | ⟨f₂, b₂, hs₂, hr₂⟩
      · have hne' : (s(p₁, q₁) : Sym2 (Fin 4 × Fin 4)) ≠ s(p₂, q₂) := by
          intro heq; apply hne; rw [hs₁, hs₂]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact Set.disjoint_left.mp (hnc.1 ha₁ ha₂ hne') hseg₁ hseg₂
      · exact not_inOpenCell_of_outer_seg ha₁ hseg₁ f₂ (localBar_region_inOpenCell hr₂)
      · exact not_inOpenCell_of_outer_seg ha₂ hseg₂ f₁ (localBar_region_inOpenCell hr₁)
      · have hf : f₁ = f₂ :=
          inOpenCell_unique (localBar_region_inOpenCell hr₁) (localBar_region_inOpenCell hr₂)
        subst hf
        have hb : b₁ = b₂ := localBar_region_unique hr₁ hr₂
        subst hb
        exact hne (hs₁.trans hs₂.symm)
    · rcases fig11b_openSegment_classify huv hk with
        ⟨p, q, ha, _, hseg⟩ | ⟨f, b, _, hr⟩
      · cases k with
        | inl w => exact hnc.2 w ha hseg
        | inr w => exact not_inOpenCell_of_outer_seg ha hseg w.1 (inner_vert_inOpenCell w.1 w.2)
      · cases k with
        | inl w => exact not_inOpenCell_of_outer_vert w f (localBar_region_inOpenCell hr)
        | inr w =>
          rcases w with ⟨fw, ab⟩
          have hf : fw = f :=
            inOpenCell_unique (inner_vert_inOpenCell fw ab) (localBar_region_inOpenCell hr)
          subst hf
          exact not_localBar_region_innerVert fw b ab hr

private noncomputable def fig11bEdgeEquiv :
    fig11aGraph.edgeSet ⊕ ((Fin 3 × Fin 3) × LocalBar) ≃ fig11bGraph.edgeSet :=
  Equiv.ofBijective
    (Sum.elim fig11bOuterEdge fun ⟨f, b⟩ ↦ fig11bLocalEdge f b)
    ⟨by
      have hmap_inj : Function.Injective (Sym2.map (Sum.inl : (Fin 4 × Fin 4) → Fig11bVert)) :=
        Sym2.map.injective Sum.inl_injective
      rintro (e₁ | ⟨f₁, b₁⟩) (e₂ | ⟨f₂, b₂⟩) h
      · exact congr_arg Sum.inl (Subtype.ext (hmap_inj (congr_arg Subtype.val h)))
      · exfalso; rcases e₁ with ⟨s₁, _⟩
        induction s₁ using Sym2.ind with
        | _ p q =>
          have hv := congr_arg Subtype.val h
          cases b₂ <;> simp [fig11bOuterEdge, fig11bLocalEdge, fig11bInnerHorizEdge,
            fig11bInnerVertEdge, fig11bSpokeEdge] at hv
      · exfalso; rcases e₂ with ⟨s₂, _⟩
        induction s₂ using Sym2.ind with
        | _ p q =>
          have hv := congr_arg Subtype.val h
          cases b₁ <;> simp [fig11bOuterEdge, fig11bLocalEdge, fig11bInnerHorizEdge,
            fig11bInnerVertEdge, fig11bSpokeEdge] at hv
      · have hv := congr_arg Subtype.val h
        cases b₁ <;> cases b₂ <;>
          simp_all [fig11bLocalEdge, fig11bInnerHorizEdge, fig11bInnerVertEdge,
            fig11bSpokeEdge],
    by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : fig11bGraph.Adj u v := fig11bGraph.mem_edgeSet.mp he
        cases u with
        | inl p =>
          cases v with
          | inl q => exact ⟨.inl ⟨s(p, q), fig11aGraph.mem_edgeSet.mpr hadj⟩, rfl⟩
          | inr q =>
            rcases q with ⟨f, ⟨a, c'⟩⟩
            simp only [fig11bGraph_adj_inl_inr] at hadj; subst hadj
            rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl
            · exact ⟨.inr (f, .s00), rfl⟩
            · exact ⟨.inr (f, .s01), rfl⟩
            · exact ⟨.inr (f, .s10), rfl⟩
            · exact ⟨.inr (f, .s11), rfl⟩
        | inr p =>
          cases v with
          | inl q =>
            rcases p with ⟨f, ⟨a, c'⟩⟩
            simp only [fig11bGraph_adj_inr_inl] at hadj; subst hadj
            rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl
            · exact ⟨.inr (f, .s00), Subtype.ext Sym2.eq_swap⟩
            · exact ⟨.inr (f, .s01), Subtype.ext Sym2.eq_swap⟩
            · exact ⟨.inr (f, .s10), Subtype.ext Sym2.eq_swap⟩
            · exact ⟨.inr (f, .s11), Subtype.ext Sym2.eq_swap⟩
          | inr q =>
            rcases p with ⟨f₁, ⟨a₁, b₁⟩⟩; rcases q with ⟨f₂, ⟨a₂, b₂⟩⟩
            simp only [fig11bGraph_adj_inr_inr] at hadj
            rcases hadj with ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩
            · rcases fin2_cases a₁ with rfl | rfl <;> rcases fin2_cases a₂ with rfl | rfl
              · exact (ha rfl).elim
              · rcases fin2_cases b₁ with rfl | rfl
                · exact ⟨.inr (f₁, .h0), rfl⟩
                · exact ⟨.inr (f₁, .h1), rfl⟩
              · rcases fin2_cases b₁ with rfl | rfl
                · exact ⟨.inr (f₁, .h0), Subtype.ext Sym2.eq_swap⟩
                · exact ⟨.inr (f₁, .h1), Subtype.ext Sym2.eq_swap⟩
              · exact (ha rfl).elim
            · rcases fin2_cases b₁ with rfl | rfl <;> rcases fin2_cases b₂ with rfl | rfl
              · exact (hb rfl).elim
              · rcases fin2_cases a₁ with rfl | rfl
                · exact ⟨.inr (f₁, .v0), rfl⟩
                · exact ⟨.inr (f₁, .v1), rfl⟩
              · rcases fin2_cases a₁ with rfl | rfl
                · exact ⟨.inr (f₁, .v0), Subtype.ext Sym2.eq_swap⟩
                · exact ⟨.inr (f₁, .v1), Subtype.ext Sym2.eq_swap⟩
              · exact (hb rfl).elim⟩

/-- Vertex count ($52$), bar count ($96$), and unchanged freedom number ($k = 5$) of the
cube-subdivided 3x3 grid. -/
theorem fig11b_counts :
    Nat.card Fig11bVert = 52 ∧
    Nat.card fig11bGraph.edgeSet = 96 ∧
    freedomNumber fig11bGraph = 5 := by
  have hv : Nat.card Fig11bVert = 52 := by simp [Fig11bVert, Nat.card_eq_fintype_card]
  have _ : Finite LocalBar := Finite.of_equiv _ localBarEquiv.symm
  have hloc : Nat.card LocalBar = 8 := by
    rw [Nat.card_congr localBarEquiv]; simp [Nat.card_eq_fintype_card]
  have he : Nat.card fig11bGraph.edgeSet = 96 := by
    rw [← Nat.card_congr fig11bEdgeEquiv, Nat.card_sum, fig11a_counts.2.1, Nat.card_prod, hloc]
    norm_num [Nat.card_eq_fintype_card]
  have hk : freedomNumber fig11bGraph = freedomNumber fig11aGraph :=
    freedomNumber_preserved_of_quadCubeSubdivision fig11aGraph fig11bGraph 9
      (by rw [hv, fig11a_counts.1]) (by rw [he, fig11a_counts.2.1])
  exact ⟨hv, he, hk.trans fig11a_counts.2.2⟩

private def fig11bFaceOuterAdj (f : Fin 3 × Fin 3) (p q : Fin 4 × Fin 4) : Prop :=
  ((p.2 = f.2.castSucc ∨ p.2 = f.2.succ) ∧ p.2 = q.2 ∧
    ((p.1 = f.1.castSucc ∧ q.1 = f.1.succ) ∨ (p.1 = f.1.succ ∧ q.1 = f.1.castSucc))) ∨
  ((p.1 = f.1.castSucc ∨ p.1 = f.1.succ) ∧ p.1 = q.1 ∧
    ((p.2 = f.2.castSucc ∧ q.2 = f.2.succ) ∨ (p.2 = f.2.succ ∧ q.2 = f.2.castSucc)))

private instance instDecidableFaceOuterAdj (f : Fin 3 × Fin 3) (p q : Fin 4 × Fin 4) :
    Decidable (fig11bFaceOuterAdj f p q) := by unfold fig11bFaceOuterAdj; infer_instance

private theorem fig11bFaceOuterAdj_symm (f : Fin 3 × Fin 3) (p q : Fin 4 × Fin 4) :
    fig11bFaceOuterAdj f p q ↔ fig11bFaceOuterAdj f q p := by
  constructor <;> intro h <;> rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
  · exact Or.inl ⟨h2 ▸ h1, h2.symm, Or.inr ⟨h3.2, h3.1⟩⟩
  · exact Or.inl ⟨h2 ▸ h1, h2.symm, Or.inl ⟨h3.2, h3.1⟩⟩
  · exact Or.inr ⟨h2 ▸ h1, h2.symm, Or.inr ⟨h3.2, h3.1⟩⟩
  · exact Or.inr ⟨h2 ▸ h1, h2.symm, Or.inl ⟨h3.2, h3.1⟩⟩
  · exact Or.inl ⟨h2 ▸ h1, h2.symm, Or.inr ⟨h3.2, h3.1⟩⟩
  · exact Or.inl ⟨h2 ▸ h1, h2.symm, Or.inl ⟨h3.2, h3.1⟩⟩
  · exact Or.inr ⟨h2 ▸ h1, h2.symm, Or.inr ⟨h3.2, h3.1⟩⟩
  · exact Or.inr ⟨h2 ▸ h1, h2.symm, Or.inl ⟨h3.2, h3.1⟩⟩

private def fig11bFaceAdj (f : Fin 3 × Fin 3) : Fig11bVert → Fig11bVert → Prop
  | .inl p, .inl q => fig11bFaceOuterAdj f p q
  | .inr (f₁, (a₁, b₁)), .inr (f₂, (a₂, b₂)) =>
      f₁ = f ∧ f₂ = f ∧ ((a₁ ≠ a₂ ∧ b₁ = b₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂))
  | .inl p, .inr (f₂, ab) => f₂ = f ∧ p = fig11bCellCorner f ab
  | .inr (f₁, ab), .inl q => f₁ = f ∧ q = fig11bCellCorner f ab

private theorem fig11bFaceAdj_symm (f : Fin 3 × Fin 3) (u v : Fig11bVert) :
    fig11bFaceAdj f u v = fig11bFaceAdj f v u := by
  apply propext; cases u <;> cases v
  · exact fig11bFaceOuterAdj_symm f _ _
  · rfl
  · rfl
  · constructor <;> rintro ⟨h1, h2, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨ha.symm, hb.symm⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨ha.symm, hb.symm⟩⟩
    · exact ⟨h2, h1, Or.inl ⟨ha.symm, hb.symm⟩⟩
    · exact ⟨h2, h1, Or.inr ⟨ha.symm, hb.symm⟩⟩

private def fig11bFaceWeight (f : Fin 3 × Fin 3) : Fig11bVert → Fig11bVert → ℝ
  | .inl p, .inl q => if fig11bFaceOuterAdj f p q then -1 else 0
  | .inr (f₁, (a₁, b₁)), .inr (f₂, (a₂, b₂)) =>
      if f₁ = f ∧ f₂ = f ∧ ((a₁ ≠ a₂ ∧ b₁ = b₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂)) then 2 else 0
  | .inl p, .inr (f₂, ab) => if f₂ = f ∧ p = fig11bCellCorner f ab then 4 else 0
  | .inr (f₁, ab), .inl q => if f₁ = f ∧ q = fig11bCellCorner f ab then 4 else 0

private theorem fig11bFaceWeight_symm (f : Fin 3 × Fin 3) (u v : Fig11bVert) :
    fig11bFaceWeight f u v = fig11bFaceWeight f v u := by
  cases u <;> cases v
  · simp only [fig11bFaceWeight, fig11bFaceOuterAdj_symm]
  · rfl
  · rfl
  · simp only [fig11bFaceWeight]; congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.elim (fun ⟨ha, hb⟩ ↦ Or.inl ⟨ha.symm, hb.symm⟩)
      (fun ⟨ha, hb⟩ ↦ Or.inr ⟨ha.symm, hb.symm⟩)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.elim (fun ⟨ha, hb⟩ ↦ Or.inl ⟨ha.symm, hb.symm⟩)
      (fun ⟨ha, hb⟩ ↦ Or.inr ⟨ha.symm, hb.symm⟩)⟩⟩

/-- Predicate identifying the 12 bars of the cube subgraph inserted into quadrilateral face `f`. -/
def IsFig11bFaceEdge (f : Fin 3 × Fin 3) (e : fig11bGraph.edgeSet) : Prop :=
  Sym2.lift ⟨fig11bFaceAdj f, fig11bFaceAdj_symm f⟩ e.1

/-- Local face self-stress on quadrilateral cell `f`: weight $-1$ on the 4 outer boundary bars,
$2$ on the 4 inner square bars, $4$ on the 4 radial spoke bars, and $0$ elsewhere. -/
def fig11bFaceStress (f : Fin 3 × Fin 3) (e : fig11bGraph.edgeSet) : ℝ :=
  Sym2.lift ⟨fig11bFaceWeight f, fig11bFaceWeight_symm f⟩ e.1

private theorem fig11bFaceStress_innerHoriz (f f₀ : Fin 3 × Fin 3) (b : Fin 2) :
    fig11bFaceStress f (fig11bInnerHorizEdge f₀ b) = if f₀ = f then 2 else 0 := by
  change fig11bFaceWeight f (.inr (f₀, (0, b))) (.inr (f₀, (1, b))) = _
  by_cases h : f₀ = f <;> simp [fig11bFaceWeight, h]

private theorem fig11bFaceStress_innerVert (f f₀ : Fin 3 × Fin 3) (a : Fin 2) :
    fig11bFaceStress f (fig11bInnerVertEdge f₀ a) = if f₀ = f then 2 else 0 := by
  change fig11bFaceWeight f (.inr (f₀, (a, 0))) (.inr (f₀, (a, 1))) = _
  by_cases h : f₀ = f <;> simp [fig11bFaceWeight, h]

private theorem fig11bFaceStress_spoke (f f₀ : Fin 3 × Fin 3) (ab : Fin 2 × Fin 2) :
    fig11bFaceStress f (fig11bSpokeEdge f₀ ab) = if f₀ = f then 4 else 0 := by
  change fig11bFaceWeight f (.inl (fig11bCellCorner f₀ ab)) (.inr (f₀, ab)) = _
  by_cases h : f₀ = f <;> simp [fig11bFaceWeight, h]

private theorem fig11b_inner_equilibrium_sum (ω : fig11bGraph.edgeSet → ℝ)
    (f₀ : Fin 3 × Fin 3) (a b : Fin 2) :
    (∑ v : Fig11bVert,
      (if h : fig11bGraph.Adj (.inr (f₀, (a, b))) v then
        ω ⟨s(.inr (f₀, (a, b)), v), fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig v)) =
    ω (fig11bSpokeEdge f₀ (a, b)) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inl (fig11bCellCorner f₀ (a, b)))) +
    ω (fig11bInnerHorizEdge f₀ b) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inr (f₀, (flipFin2 a, b)))) +
    ω (fig11bInnerVertEdge f₀ a) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inr (f₀, (a, flipFin2 b)))) := by
  rw [Fintype.sum_sum_type]
  have hL : (∑ p : Fin 4 × Fin 4,
      (if h : fig11bGraph.Adj (.inr (f₀, (a, b))) (.inl p) then
        ω ⟨s(.inr (f₀, (a, b)), .inl p), fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inl p))) =
    ω (fig11bSpokeEdge f₀ (a, b)) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inl (fig11bCellCorner f₀ (a, b)))) := by
    rw [Finset.sum_eq_single (fig11bCellCorner f₀ (a, b))]
    · split_ifs with hadj
      · congr 2; exact Subtype.ext Sym2.eq_swap
      · exact (hadj rfl).elim
    · intro p _ hp; simp [show ¬ fig11bGraph.Adj (.inr (f₀, (a, b))) (.inl p) from hp]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : (∑ q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2),
      (if h : fig11bGraph.Adj (.inr (f₀, (a, b))) (.inr q) then
        ω ⟨s(.inr (f₀, (a, b)), .inr q), fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inr q))) =
    ω (fig11bInnerHorizEdge f₀ b) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inr (f₀, (flipFin2 a, b)))) +
    ω (fig11bInnerVertEdge f₀ a) •
      (fig11bConfig (.inr (f₀, (a, b))) - fig11bConfig (.inr (f₀, (a, flipFin2 b)))) := by
    let qH : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) := (f₀, (flipFin2 a, b))
    let qV : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) := (f₀, (a, flipFin2 b))
    have hne : qH ≠ qV := fun h ↦ flipFin2_ne a (congr_arg (fun x ↦ x.2.1) h)
    rw [Finset.sum_eq_add qH qV hne]
    · have hH : fig11bGraph.Adj (.inr (f₀, (a, b))) (.inr qH) :=
        ⟨rfl, Or.inl ⟨(flipFin2_ne a).symm, rfl⟩⟩
      have hV : fig11bGraph.Adj (.inr (f₀, (a, b))) (.inr qV) :=
        ⟨rfl, Or.inr ⟨rfl, (flipFin2_ne b).symm⟩⟩
      simp only [hH, hV, ↓reduceDIte]
      have heH : (⟨s(.inr (f₀, (a, b)), .inr qH), fig11bGraph.mem_edgeSet.mpr hH⟩ :
          fig11bGraph.edgeSet) = fig11bInnerHorizEdge f₀ b := by
        rcases fin2_cases a with rfl | rfl
        · rfl
        · exact Subtype.ext Sym2.eq_swap
      have heV : (⟨s(.inr (f₀, (a, b)), .inr qV), fig11bGraph.mem_edgeSet.mpr hV⟩ :
          fig11bGraph.edgeSet) = fig11bInnerVertEdge f₀ a := by
        rcases fin2_cases b with rfl | rfl
        · rfl
        · exact Subtype.ext Sym2.eq_swap
      rw [heH, heV]
    · intro q _ hq
      by_cases hadj : fig11bGraph.Adj (.inr (f₀, (a, b))) (.inr q)
      · rcases q with ⟨f', ⟨a', b'⟩⟩
        rcases hadj with ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩
        · exact (hq.1 (by simp [qH, eq_flipFin2_of_ne ha.symm])).elim
        · exact (hq.2 (by simp [qV, eq_flipFin2_of_ne hb.symm])).elim
      · simp [hadj]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR, add_assoc]

private theorem fig11bFaceOuterAdj_cellCorner_iff (f : Fin 3 × Fin 3) (a b : Fin 2)
    (q : Fin 4 × Fin 4) :
    fig11bFaceOuterAdj f (fig11bCellCorner f (a, b)) q ↔
      q = fig11bCellCorner f (flipFin2 a, b) ∨ q = fig11bCellCorner f (a, flipFin2 b) := by
  rcases f with ⟨r, c⟩; rcases q with ⟨i, j⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp only [fig11bFaceOuterAdj, fig11bCellCorner, flipFin2, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one] <;>
    (constructor <;> (intro h; rcases h with h | h <;> grind))

/-- Every `fig11bFaceStress f` is a valid self-stress of `fig11bGraph` strictly supported on the
12-bar cube of face `f`. -/
theorem fig11bFaceStress_isSelfStress (f : Fin 3 × Fin 3) :
    fig11bFaceStress f ∈ selfStressSubmodule fig11bGraph fig11bConfig ∧
    (∀ e : fig11bGraph.edgeSet, fig11bFaceStress f e ≠ 0 ↔ IsFig11bFaceEdge f e) ∧
    Nat.card {e : fig11bGraph.edgeSet // IsFig11bFaceEdge f e} = 12 := by
  have hmem : IsSelfStress fig11bGraph fig11bConfig (fig11bFaceStress f) := by
    rw [isSelfStress_iff]; intro u
    cases u with
    | inr q =>
      rcases q with ⟨f₀, ⟨a, b⟩⟩
      rw [fig11b_inner_equilibrium_sum]
      simp only [fig11bFaceStress_spoke, fig11bFaceStress_innerHoriz, fig11bFaceStress_innerVert]
      by_cases hf : f₀ = f
      · subst hf; rcases f₀ with ⟨r, c⟩; simp only [↓reduceIte]
        ext k
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          rcases fin2_cases k with rfl | rfl <;> simp [flipFin2] <;> ring
      · simp [hf]
    | inl p =>
      rw [Fintype.sum_sum_type]
      by_cases hp : ∃ ab : Fin 2 × Fin 2, p = fig11bCellCorner f ab
      · rcases hp with ⟨⟨a, b⟩, rfl⟩
        let qH := fig11bCellCorner f (flipFin2 a, b)
        let qV := fig11bCellCorner f (a, flipFin2 b)
        have hne : qH ≠ qV := fun h ↦ by
          have h1 : (fig11bCellCorner f (flipFin2 a, b)).1.1 =
              (fig11bCellCorner f (a, flipFin2 b)).1.1 := congr_arg (fun x ↦ x.1.1) h
          simp only [fig11bCellCorner_fst] at h1
          exact flipFin2_ne a (Fin.ext (by omega))
        have hL : (∑ q : Fin 4 × Fin 4,
            (if h : fig11bGraph.Adj (.inl (fig11bCellCorner f (a, b))) (.inl q) then
              fig11bFaceStress f ⟨s(.inl (fig11bCellCorner f (a, b)), .inl q),
                fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
            (fig11bConfig (.inl (fig11bCellCorner f (a, b))) - fig11bConfig (.inl q))) =
          (-1 : ℝ) •
            (fig11bConfig (.inl (fig11bCellCorner f (a, b))) - fig11bConfig (.inl qH)) +
          (-1 : ℝ) •
            (fig11bConfig (.inl (fig11bCellCorner f (a, b))) - fig11bConfig (.inl qV)) := by
          rw [Finset.sum_eq_add qH qV hne]
          · have hqH : fig11bGraph.Adj (.inl (fig11bCellCorner f (a, b))) (.inl qH) := by
              rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
                simp [qH, fig11bCellCorner, flipFin2]
            have hqV : fig11bGraph.Adj (.inl (fig11bCellCorner f (a, b))) (.inl qV) := by
              rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
                simp [qV, fig11bCellCorner, flipFin2]
            simp only [hqH, hqV, ↓reduceDIte]
            have hwH : fig11bFaceStress f ⟨s(.inl (fig11bCellCorner f (a, b)), .inl qH),
                fig11bGraph.mem_edgeSet.mpr hqH⟩ = -1 := by
              change fig11bFaceWeight f (.inl (fig11bCellCorner f (a, b))) (.inl qH) = -1
              simp [fig11bFaceWeight, fig11bFaceOuterAdj_cellCorner_iff, qH]
            have hwV : fig11bFaceStress f ⟨s(.inl (fig11bCellCorner f (a, b)), .inl qV),
                fig11bGraph.mem_edgeSet.mpr hqV⟩ = -1 := by
              change fig11bFaceWeight f (.inl (fig11bCellCorner f (a, b))) (.inl qV) = -1
              simp [fig11bFaceWeight, fig11bFaceOuterAdj_cellCorner_iff, qV]
            rw [hwH, hwV]
          · intro q _ hq
            split_ifs with hadj
            · change (fig11bFaceWeight f (.inl (fig11bCellCorner f (a, b))) (.inl q)) • _ = 0
              have hnot : ¬ fig11bFaceOuterAdj f (fig11bCellCorner f (a, b)) q := by
                rw [fig11bFaceOuterAdj_cellCorner_iff]; rintro (rfl | rfl)
                · exact hq.1 rfl
                · exact hq.2 rfl
              simp [fig11bFaceWeight, hnot]
            · simp
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hR : (∑ q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2),
            (if h : fig11bGraph.Adj (.inl (fig11bCellCorner f (a, b))) (.inr q) then
              fig11bFaceStress f ⟨s(.inl (fig11bCellCorner f (a, b)), .inr q),
                fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
            (fig11bConfig (.inl (fig11bCellCorner f (a, b))) - fig11bConfig (.inr q))) =
          (4 : ℝ) • (fig11bConfig (.inl (fig11bCellCorner f (a, b))) -
            fig11bConfig (.inr (f, (a, b)))) := by
          rw [Finset.sum_eq_single (f, (a, b))]
          · split_ifs with hadj
            · have hw : fig11bFaceStress f ⟨s(.inl (fig11bCellCorner f (a, b)), .inr (f, (a, b))),
                  fig11bGraph.mem_edgeSet.mpr hadj⟩ = 4 := by
                change fig11bFaceWeight f (.inl (fig11bCellCorner f (a, b))) (.inr (f, (a, b))) = 4
                simp [fig11bFaceWeight]
              rw [hw]
            · exact (hadj rfl).elim
          · intro q _ hq
            split_ifs with hadj
            · rcases q with ⟨f', ⟨a', b'⟩⟩
              change (fig11bFaceWeight f (.inl (fig11bCellCorner f (a, b)))
                (.inr (f', (a', b')))) • _ = 0
              have hnot :
                  ¬ (f' = f ∧ fig11bCellCorner f (a, b) = fig11bCellCorner f (a', b')) := by
                rintro ⟨rfl, hcc⟩
                have h1 := congr_arg (fun x ↦ x.1.1) hcc
                have h2 := congr_arg (fun x ↦ x.2.1) hcc
                simp only [fig11bCellCorner_fst, fig11bCellCorner_snd] at h1 h2
                have ha' : a' = a := Fin.ext (by omega)
                have hb' : b' = b := Fin.ext (by omega)
                subst ha' hb'
                exact hq rfl
              simp [fig11bFaceWeight, hnot]
            · simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hL, hR]; rcases f with ⟨r, c⟩; ext k
        rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          rcases fin2_cases k with rfl | rfl <;> simp [qH, qV, flipFin2] <;> ring
      · have hL : (∑ q : Fin 4 × Fin 4,
            (if h : fig11bGraph.Adj (.inl p) (.inl q) then
              fig11bFaceStress f ⟨s(.inl p, .inl q),
                fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
            (fig11bConfig (.inl p) - fig11bConfig (.inl q))) = 0 := by
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          split_ifs with hadj
          · change (fig11bFaceWeight f (.inl p) (.inl q)) • _ = 0
            have hnot : ¬ fig11bFaceOuterAdj f p q := fun hfo ↦ by
              apply hp
              rcases hfo with ⟨hj | hj, _, ⟨hi, _⟩ | ⟨hi, _⟩⟩ | ⟨hi | hi, _, ⟨hj, _⟩ | ⟨hj, _⟩⟩
              · exact ⟨(0, 0), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(1, 0), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(0, 1), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(1, 1), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(0, 0), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(0, 1), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(1, 0), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
              · exact ⟨(1, 1), Prod.ext (Fin.ext (by simp [hi])) (Fin.ext (by simp [hj]))⟩
            simp [fig11bFaceWeight, hnot]
          · simp
        have hR : (∑ q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2),
            (if h : fig11bGraph.Adj (.inl p) (.inr q) then
              fig11bFaceStress f ⟨s(.inl p, .inr q),
                fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
            (fig11bConfig (.inl p) - fig11bConfig (.inr q))) = 0 := by
          refine Finset.sum_eq_zero fun ⟨f', ab⟩ _ ↦ ?_
          split_ifs with hadj
          · change (fig11bFaceWeight f (.inl p) (.inr (f', ab))) • _ = 0
            simp [fig11bFaceWeight, show ¬ (f' = f ∧ p = fig11bCellCorner f ab) from
              fun ⟨_, h⟩ ↦ hp ⟨ab, h⟩]
          · simp
        rw [hL, hR, add_zero]
  have hsupp : ∀ e : fig11bGraph.edgeSet, fig11bFaceStress f e ≠ 0 ↔ IsFig11bFaceEdge f e := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change fig11bFaceWeight f u v ≠ 0 ↔ fig11bFaceAdj f u v
      cases u <;> cases v <;> simp only [fig11bFaceWeight, fig11bFaceAdj] <;>
        (split_ifs with h <;> simp [h])
  have hcard : Nat.card {e : fig11bGraph.edgeSet // IsFig11bFaceEdge f e} = 12 := by
    let eOuter : Fin 4 → fig11aGraph.edgeSet := ![
      fig11aHorizEdge f.1 f.2.castSucc, fig11aHorizEdge f.1 f.2.succ,
      fig11aVertEdge f.1.castSucc f.2, fig11aVertEdge f.1.succ f.2]
    let eOuterIdx : Fin 4 → (Fin 3 × Fin 4) ⊕ (Fin 4 × Fin 3) := ![
      .inl (f.1, f.2.castSucc), .inl (f.1, f.2.succ),
      .inr (f.1.castSucc, f.2), .inr (f.1.succ, f.2)]
    let ψ : Fin 4 ⊕ LocalBar → fig11aGraph.edgeSet ⊕ ((Fin 3 × Fin 3) × LocalBar)
      | .inl k => .inl (eOuter k)
      | .inr b => .inr (f, b)
    let φ : Fin 4 ⊕ LocalBar → {e : fig11bGraph.edgeSet // IsFig11bFaceEdge f e}
      | .inl k => ⟨fig11bOuterEdge (eOuter k), by
          fin_cases k <;>
            change fig11bFaceOuterAdj f _ _ <;> simp [fig11bFaceOuterAdj]⟩
      | .inr b => ⟨fig11bLocalEdge f b, by
          cases b <;>
            simp [IsFig11bFaceEdge, fig11bLocalEdge, fig11bInnerHorizEdge,
              fig11bInnerVertEdge, fig11bSpokeEdge, fig11bFaceAdj]⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨e, hfe⟩ ↦ ?_⟩
      · have hval : fig11bEdgeEquiv (ψ x) = fig11bEdgeEquiv (ψ y) := by
          have hv := congr_arg Subtype.val hxy
          rcases x with kx | bx <;> rcases y with ky | by' <;> exact hv
        have hEq : ψ x = ψ y := fig11bEdgeEquiv.injective hval
        rcases x with kx | bx <;> rcases y with ky | by'
        · have heA : fig11aEdgeEquiv (eOuterIdx kx) = fig11aEdgeEquiv (eOuterIdx ky) := by
            have h1 : eOuter kx = eOuter ky := Sum.inl.inj hEq
            fin_cases kx <;> fin_cases ky <;> exact h1
          have heA' := fig11aEdgeEquiv.injective heA
          fin_cases kx <;> fin_cases ky <;> simp [eOuterIdx, Fin.ext_iff] at heA' ⊢
        · cases hEq
        · cases hEq
        · exact congr_arg Sum.inr (Prod.mk.inj (Sum.inr.inj hEq)).2
      · obtain ⟨x, rfl⟩ := fig11bEdgeEquiv.surjective e
        rcases x with eA | ⟨f', b⟩
        · obtain ⟨y, rfl⟩ := fig11aEdgeEquiv.surjective eA
          rcases y with ⟨i, j⟩ | ⟨i, j⟩
          · have hfo : fig11bFaceOuterAdj f (i.castSucc, j) (i.succ, j) := hfe
            simp only [fig11bFaceOuterAdj, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hfo
            have hi : i = f.1 := Fin.ext (by omega)
            subst hi
            have hj : j = f.2.castSucc ∨ j = f.2.succ := by
              rw [Fin.ext_iff, Fin.ext_iff]; simp; omega
            rcases hj with rfl | rfl
            · exact ⟨.inl 0, rfl⟩
            · exact ⟨.inl 1, rfl⟩
          · have hfo : fig11bFaceOuterAdj f (i, j.castSucc) (i, j.succ) := hfe
            simp only [fig11bFaceOuterAdj, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hfo
            have hj : j = f.2 := Fin.ext (by omega)
            subst hj
            have hi : i = f.1.castSucc ∨ i = f.1.succ := by
              rw [Fin.ext_iff, Fin.ext_iff]; simp; omega
            rcases hi with rfl | rfl
            · exact ⟨.inl 2, rfl⟩
            · exact ⟨.inl 3, rfl⟩
        · have hf' : f' = f := by cases b <;> exact hfe.1
          subst hf'; exact ⟨.inr b, rfl⟩
    have _ : Finite LocalBar := Finite.of_equiv _ localBarEquiv.symm
    have hloc : Nat.card LocalBar = 8 := by
      rw [Nat.card_congr localBarEquiv]; simp [Nat.card_eq_fintype_card]
    rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_sum, hloc]
    simp
  exact ⟨mem_selfStressSubmodule_iff.mpr hmem, hsupp, hcard⟩

/-- The nine local face self-stresses are linearly independent, so `selfStressDim ≥ 9`. -/
theorem fig11bFaceStress_linearIndependent :
    LinearIndependent ℝ fig11bFaceStress ∧
    9 ≤ selfStressDim fig11bGraph fig11bConfig := by
  have h := linearIndependent_localSelfStresses
    (ω := fig11bFaceStress) (e := fun f ↦ fig11bInnerHorizEdge f 0)
    (fun f ↦ mem_selfStressSubmodule_iff.mp (fig11bFaceStress_isSelfStress f).1)
    (fun f ↦ by simp [fig11bFaceStress_innerHoriz])
    (fun f f' hne ↦ by simp [fig11bFaceStress_innerHoriz, Ne.symm hne])
  exact ⟨h.1, by simpa [Nat.card_eq_fintype_card] using h.2⟩

/-- Exact characterization of the self-stress space of the cube-subdivided 3x3 grid: every
self-stress is a linear combination of the nine local face self-stresses. -/
theorem fig11b_selfStressSubmodule_eq_span :
    selfStressSubmodule fig11bGraph fig11bConfig =
      Submodule.span ℝ (Set.range fig11bFaceStress) := by
  refine le_antisymm ?_ ?_
  · intro ω hω
    let lam : Fin 3 × Fin 3 → ℝ := fun f ↦ ω (fig11bInnerHorizEdge f 0) / 2
    let ω' : fig11bGraph.edgeSet → ℝ := ω - ∑ f : Fin 3 × Fin 3, lam f • fig11bFaceStress f
    have hω'_mem : ω' ∈ selfStressSubmodule fig11bGraph fig11bConfig :=
      Submodule.sub_mem _ hω (Submodule.sum_mem _ fun f _ ↦
        Submodule.smul_mem _ _ (fig11bFaceStress_isSelfStress f).1)
    have hcell : ∀ f : Fin 3 × Fin 3,
        ω (fig11bInnerHorizEdge f 0) = 2 * lam f ∧ ω (fig11bInnerHorizEdge f 1) = 2 * lam f ∧
        ω (fig11bInnerVertEdge f 0) = 2 * lam f ∧ ω (fig11bInnerVertEdge f 1) = 2 * lam f ∧
        ω (fig11bSpokeEdge f (0, 0)) = 4 * lam f ∧ ω (fig11bSpokeEdge f (1, 0)) = 4 * lam f ∧
        ω (fig11bSpokeEdge f (0, 1)) = 4 * lam f ∧ ω (fig11bSpokeEdge f (1, 1)) = 4 * lam f := by
      intro f
      have hωs := isSelfStress_iff.mp (mem_selfStressSubmodule_iff.mp hω)
      have eq00 := hωs (.inr (f, (0, 0))); have eq10 := hωs (.inr (f, (1, 0)))
      have eq01 := hωs (.inr (f, (0, 1))); have eq11 := hωs (.inr (f, (1, 1)))
      rw [fig11b_inner_equilibrium_sum] at eq00 eq10 eq01 eq11
      have h00x := congr_arg (· 0) eq00; have h00y := congr_arg (· 1) eq00
      have h10x := congr_arg (· 0) eq10; have h10y := congr_arg (· 1) eq10
      have h01x := congr_arg (· 0) eq01; have h01y := congr_arg (· 1) eq01
      have h11x := congr_arg (· 0) eq11
      rcases f with ⟨r, c⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply,
        fig11bConfig_inl, fig11aConfig_apply_zero, fig11aConfig_apply_one,
        fig11bConfig_inr_zero, fig11bConfig_inr_one, fig11bCellCorner_fst, fig11bCellCorner_snd,
        flipFin2, Fin.val_zero, Fin.val_one, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
        at h00x h00y h10x h10y h01x h01y h11x
      have hlam : ω (fig11bInnerHorizEdge (r, c) 0) = 2 * lam (r, c) := by dsimp [lam]; ring
      exact ⟨hlam, by linarith, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    have hω'_local : ∀ f b, ω' (fig11bLocalEdge f b) = 0 := by
      intro f b
      rcases hcell f with ⟨hH0, hH1, hV0, hV1, hS00, hS10, hS01, hS11⟩
      cases b <;>
        simp only [ω', fig11bLocalEdge, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          fig11bFaceStress_innerHoriz, fig11bFaceStress_innerVert, fig11bFaceStress_spoke] <;>
        rw [Finset.sum_eq_single f (fun f' _ hf' ↦ by simp [Ne.symm hf']) (by simp)] <;>
        simp [hH0, hH1, hV0, hV1, hS00, hS10, hS01, hS11] <;> ring
    let ωOuter : fig11aGraph.edgeSet → ℝ := fun e ↦ ω' (fig11bOuterEdge e)
    have hωOuter : IsSelfStress fig11aGraph fig11aConfig ωOuter := by
      rw [isSelfStress_iff]; intro p
      have hp := (isSelfStress_iff.mp (mem_selfStressSubmodule_iff.mp hω'_mem)) (.inl p)
      rw [Fintype.sum_sum_type] at hp
      have hR : (∑ q : (Fin 3 × Fin 3) × (Fin 2 × Fin 2),
          (if h : fig11bGraph.Adj (.inl p) (.inr q) then
            ω' ⟨s(.inl p, .inr q), fig11bGraph.mem_edgeSet.mpr h⟩ else 0) •
          (fig11bConfig (.inl p) - fig11bConfig (.inr q))) = 0 := by
        refine Finset.sum_eq_zero fun ⟨f, ⟨a, c'⟩⟩ _ ↦ ?_
        split_ifs with hadj
        · have hp_eq : p = fig11bCellCorner f (a, c') := hadj
          subst hp_eq
          have hval : ω' ⟨s(.inl (fig11bCellCorner f (a, c')), .inr (f, (a, c'))),
              fig11bGraph.mem_edgeSet.mpr hadj⟩ = 0 := by
            rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases c' with rfl | rfl
            · exact hω'_local f .s00
            · exact hω'_local f .s01
            · exact hω'_local f .s10
            · exact hω'_local f .s11
          rw [hval, zero_smul]
        · simp
      rw [hR, add_zero] at hp; exact hp
    have hωOuter_zero : ωOuter = 0 := fig11a_selfStress_eq_zero hωOuter
    have hω'_zero : ω' = 0 := by
      ext e
      obtain ⟨x, rfl⟩ := fig11bEdgeEquiv.surjective e
      rcases x with eA | ⟨f, b⟩
      · exact congr_fun hωOuter_zero eA
      · exact hω'_local f b
    rw [sub_eq_zero.mp hω'_zero]
    exact Submodule.sum_mem _ fun f _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self f))
  · rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact (fig11bFaceStress_isSelfStress f).1

/-- Summary of the cube-subdivided 3x3 grid: freedom number $k = 5$ is preserved, the self-stress
space has exact dimension $s = 9$, and the mechanism space has dimension $m = 14$. -/
theorem fig11b_summary :
    freedomNumber fig11bGraph = freedomNumber fig11aGraph ∧
    freedomNumber fig11bGraph = 5 ∧
    selfStressDim fig11bGraph fig11bConfig = 9 ∧
    mechanismDim fig11bGraph fig11bConfig = 14 := by
  have hs : selfStressDim fig11bGraph fig11bConfig = 9 := by
    rw [selfStressDim_def, fig11b_selfStressSubmodule_eq_span,
      finrank_span_eq_card fig11bFaceStress_linearIndependent.1]
    simp
  have hm : mechanismDim fig11bGraph fig11bConfig = 14 := by
    have hmax := maxwell_rule fig11bGraph fig11b_isPlanarFramework.affineSpan_eq_top
    rw [hs, fig11b_counts.2.2] at hmax; omega
  exact ⟨fig11b_counts.2.2.trans fig11a_counts.2.2.symm, fig11b_counts.2.2, hs, hm⟩

end Fig11b

end Papers.arxiv_2108_06620
