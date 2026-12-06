module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.LocalExtensibility
public import Papers.arxiv_2103_04414.RectangleExtension

/-!
# Mixing Properties and Frozen Colorings of Graph-Coloring Subshifts on $\mathrm{BS}(1, N)$

This module formalizes the mixing and rigidity theory of proper `n`-coloring subshifts
`gcsSubshift N n` on $\mathrm{BS}(1, N)$ (`2 ≤ N`) under standard Lean axioms, from Eduardo Silva,
*Subshifts and colorings on ascending HNN-extensions of finitely generated abelian groups*
(`arXiv:2103.04414v3`):
1. **Strong irreducibility (`5 ≤ n`) and `n = 2` non-mixing**: simultaneous extension of separated
   patterns, strong irreducibility, and `n = 2` non-gluing.
2. **Frozen colorings exclude strong irreducibility**: rigidity obstruction on $\mathrm{BS}(1, N)$.
3. **Frozen `3`-colorings (`2 ≤ N`)**: constructive frozen `3`-colorings for all `2 ≤ N` alongside
   the reduced-normal-form counterexample on `BS(1, 2)` (`N ≡ 2 mod 3`).
4. **Nonexistence (`4 ≤ n`) and summary equivalence**: degree-isoperimetric non-frozenness and the
   exact `n = 3` characterization among `3 ≤ n`.

## Main declarations

* `Papers.arxiv_2103_04414.exists_mem_gcsSubshift_extend_disjoint`,
  `Papers.arxiv_2103_04414.isStronglyIrreducible_gcsSubshift_of_five_le`
* `Papers.arxiv_2103_04414.gcs_two_ne_mul_a_odd_zpow`,
  `Papers.arxiv_2103_04414.not_isStronglyIrreducible_gcsSubshift_two_of_odd`,
  `Papers.arxiv_2103_04414.not_isStronglyIrreducible_of_exists_isFrozenGCS`
* `Papers.arxiv_2103_04414.not_mem_gcsSubshift_reduced_formula_mod_two_case`,
  `Papers.arxiv_2103_04414.exists_isFrozenGCS_three`,
  `Papers.arxiv_2103_04414.not_isStronglyIrreducible_gcsSubshift_three`
* `Papers.arxiv_2103_04414.not_isFinitelyFrozen_of_degree_isoperimetric`,
  `Papers.arxiv_2103_04414.not_isFrozenGCS_of_four_le`,
  `Papers.arxiv_2103_04414.exists_isFrozenGCS_iff_eq_three`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Theorem 4.5: `exists_mem_gcsSubshift_extend_disjoint`,
    `isStronglyIrreducible_gcsSubshift_of_five_le`.
  - Section 4.2 (`n = 2` non-gluing) & Proposition 4.6:
    `gcs_two_ne_mul_a_odd_zpow`, `not_isStronglyIrreducible_gcsSubshift_two_of_odd`,
    `not_isStronglyIrreducible_of_exists_isFrozenGCS`.
  - Theorem 4.7 (lines 672–688 for `N ≡ 2 mod 3`):
    `not_mem_gcsSubshift_reduced_formula_mod_two_case`,
    `exists_isFrozenGCS_three`, `not_isStronglyIrreducible_gcsSubshift_three`.
  - Proposition 4.8, Theorem 4.9, and Theorem 1.2:
    `not_isFinitelyFrozen_of_degree_isoperimetric`, `not_isFrozenGCS_of_four_le`,
    `exists_isFrozenGCS_iff_eq_three`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Strong Irreducibility for `5 ≤ n`, Display Counterexample, and `n = 2` Non-Mixing -/

section MixingAndTwoColors

/-- Counterexample to the literal separation set `{1, a, a⁻¹, t⁻¹}` (which omits `t`): taking
`F₁ = {1}` and `F₂ = {t}`, the set `F₁ * {1, a, a⁻¹, t⁻¹}` is disjoint from `F₂` and the
constant-`0` patterns on `F₁` and `F₂` are locally admissible, yet no configuration in
`gcsSubshift N n` extends both simultaneously. -/
theorem not_gluing_of_duplicate_a_set {N n : ℕ} (hN : 2 ≤ N) (hn : 5 ≤ n) :
    let F₁ : Finset (BaumslagSolitar 1 (N : ℤ)) := {1}
    let F₂ : Finset (BaumslagSolitar 1 (N : ℤ)) := {t 1 (N : ℤ)}
    let p₁ : F₁ → Fin n := fun _ ↦ ⟨0, by omega⟩
    let p₂ : F₂ → Fin n := fun _ ↦ ⟨0, by omega⟩
    Disjoint ((F₁ : Set (BaumslagSolitar 1 (N : ℤ))) *
        ({1, a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, (t 1 (N : ℤ))⁻¹} : Set (BaumslagSolitar 1 (N : ℤ))))
      (F₂ : Set (BaumslagSolitar 1 (N : ℤ))) ∧
      IsLocallyAdmissibleGCS N n F₁ p₁ ∧ IsLocallyAdmissibleGCS N n F₂ p₂ ∧
      ¬ ∃ x ∈ gcsSubshift N n, (∀ u : F₁, x u.1 = p₁ u) ∧ (∀ v : F₂, x v.1 = p₂ v) := by
  dsimp only
  rcases bs_generators_pairwise_distinct hN with ⟨_, hb1, _, hb_inv, hab, _, ha_inv_b, _⟩
  have hsing (g : BaumslagSolitar 1 (N : ℤ)) :
      IsLocallyAdmissibleGCS N n {g} (fun _ ↦ ⟨0, by omega⟩) :=
    (isLocallyAdmissibleGCS_iff N n).mpr fun u v huv ↦
      ((bsCayley N).irrefl ((Finset.mem_singleton.mp u.2) ▸
        (Finset.mem_singleton.mp v.2) ▸ huv)).elim
  refine ⟨Set.disjoint_left.mpr ?_, hsing 1, hsing (t 1 (N : ℤ)), ?_⟩
  · rintro _ ⟨u, hu, s, hs, rfl⟩ hv
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    rw [hu, one_mul] at hv
    rcases hs with rfl | rfl | rfl | rfl <;>
      first | exact hb1 hv.symm | exact hab hv | exact ha_inv_b hv | exact hb_inv hv.symm
  · rintro ⟨x, hx, hx1, hx2⟩
    have h1 : x 1 = ⟨0, by omega⟩ := hx1 ⟨1, Finset.mem_singleton_self 1⟩
    have ht : x (1 * t 1 (N : ℤ)) = ⟨0, by omega⟩ := by
      simpa using hx2 ⟨t 1 (N : ℤ), Finset.mem_singleton_self _⟩
    exact ((mem_gcsSubshift_iff N n).mp hx 1).2 (h1.trans ht.symm)

/-- For `2 ≤ N` and `5 ≤ n`, if `F₁ * {1, a, a⁻¹, t, t⁻¹}` is disjoint from `F₂`, then any two
locally admissible `Fin n`-patterns on `F₁` and `F₂` can be simultaneously extended to a proper
coloring in `gcsSubshift N n`. -/
theorem exists_mem_gcsSubshift_extend_disjoint {N n : ℕ} (hN : 2 ≤ N) (hn : 5 ≤ n)
    {F₁ F₂ : Finset (BaumslagSolitar 1 (N : ℤ))}
    (hdisj : Disjoint ((F₁ : Set (BaumslagSolitar 1 (N : ℤ))) *
        ({1, a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹} :
          Set (BaumslagSolitar 1 (N : ℤ))))
      (F₂ : Set (BaumslagSolitar 1 (N : ℤ))))
    {p₁ : F₁ → Fin n} {p₂ : F₂ → Fin n}
    (hp₁ : IsLocallyAdmissibleGCS N n F₁ p₁) (hp₂ : IsLocallyAdmissibleGCS N n F₂ p₂) :
    ∃ x ∈ gcsSubshift N n, (∀ u : F₁, x u.1 = p₁ u) ∧ (∀ v : F₂, x v.1 = p₂ v) := by
  classical
  let S : Set (BaumslagSolitar 1 (N : ℤ)) :=
    {1, a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹}
  have hsep : ∀ u ∈ F₁, ∀ s ∈ S, u * s ∉ F₂ := fun u hu s hs hmem ↦
    Set.disjoint_left.mp hdisj ⟨u, Finset.mem_coe.mpr hu, s, hs, rfl⟩ (Finset.mem_coe.mpr hmem)
  let p : ↥(F₁ ∪ F₂) → Fin n := fun w ↦
    if hw : w.1 ∈ F₁ then p₁ ⟨w.1, hw⟩
    else p₂ ⟨w.1, (Finset.mem_union.mp w.2).resolve_left hw⟩
  have hp : IsLocallyAdmissibleGCS N n (F₁ ∪ F₂) p := by
    rw [isLocallyAdmissibleGCS_iff]
    intro u v huv
    have hadj_sep : ∀ (x y : BaumslagSolitar 1 (N : ℤ)),
        x ∈ F₁ → y ∈ F₂ → ¬ (bsCayley N).Adj x y := fun x y hx hy hxy ↦ by
      rcases (bsCayley_adj_iff_signed (by omega) x y).mp hxy with rfl | rfl | rfl | rfl <;>
        exact hsep x hx _ (by simp [S]) hy
    by_cases hu : u.1 ∈ F₁ <;> by_cases hv : v.1 ∈ F₁
    · simpa [p, hu, hv] using (isLocallyAdmissibleGCS_iff N n).mp hp₁ ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
    · exact (hadj_sep u.1 v.1 hu ((Finset.mem_union.mp v.2).resolve_left hv) huv).elim
    · exact (hadj_sep v.1 u.1 hv ((Finset.mem_union.mp u.2).resolve_left hu) huv.symm).elim
    · simpa [p, hu, hv] using (isLocallyAdmissibleGCS_iff N n).mp hp₂
        ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
        ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩ huv
  obtain ⟨x, hx, hxp⟩ := mem_admissibleBlocks_iff.mp
    (globallyAdmissible_of_locallyAdmissible_five_le hN hn hp)
  refine ⟨x, hx, fun u ↦ by simpa [p, u.2] using congrFun hxp ⟨u.1, Finset.mem_union_left F₂ u.2⟩,
    fun v ↦ ?_⟩
  have hv₁ : v.1 ∉ F₁ := fun hv₁ ↦ hsep v.1 hv₁ 1 (by simp [S]) (by simp)
  simpa [p, hv₁] using congrFun hxp ⟨v.1, Finset.mem_union_right F₁ v.2⟩

/-- For `2 ≤ N` and `5 ≤ n`, the graph-coloring subshift `gcsSubshift N n` is strongly
irreducible. -/
theorem isStronglyIrreducible_gcsSubshift_of_five_le {N n : ℕ} (hN : 2 ≤ N) (hn : 5 ≤ n) :
    (gcsSubshift N n).IsStronglyIrreducible := by
  classical
  let F : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {1, a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹}
  refine MulSubshift.isStronglyIrreducible_iff_disjoint_mul.mpr ⟨F, fun U V x y hx hy hdisj ↦ ?_⟩
  have hpV : IsLocallyAdmissibleGCS N n V (fun v : V ↦ y v.1) :=
    isLocallyAdmissibleGCS_of_mem_admissibleBlocks (by omega)
      (mem_admissibleBlocks_iff.mpr ⟨y, hy, rfl⟩)
  have hpU : IsLocallyAdmissibleGCS N n U (fun u : U ↦ x u.1) :=
    isLocallyAdmissibleGCS_of_mem_admissibleBlocks (by omega)
      (mem_admissibleBlocks_iff.mpr ⟨x, hx, rfl⟩)
  obtain ⟨z, hz, hzV, hzU⟩ := exists_mem_gcsSubshift_extend_disjoint hN hn
    (by simpa [F] using hdisj.symm) hpV hpU
  exact ⟨z, hz, fun u hu ↦ hzU ⟨u, hu⟩, fun v hv ↦ hzV ⟨v, hv⟩⟩

private lemma gcs_two_mul_a_pow {N : ℕ} {x : BaumslagSolitar 1 (N : ℤ) → Fin 2}
    (hx : x ∈ gcsSubshift N 2) (u : BaumslagSolitar 1 (N : ℤ)) (k : ℕ) :
    x (u * (a 1 (N : ℤ)) ^ k) = if Even k then x u else x u + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne := ((mem_gcsSubshift_iff N 2).mp hx (u * (a 1 (N : ℤ)) ^ k)).1
    rw [pow_succ, ← mul_assoc, (show ∀ c d : Fin 2, c ≠ d → d = c + 1 by decide) _ _ hne, ih]
    simp only [Nat.even_add_one]; split_ifs
    · rfl
    · exact (show ∀ c : Fin 2, c + 1 + 1 = c by decide) (x u)

/-- In any proper `2`-coloring `x ∈ gcsSubshift N 2`, two group elements differing on the right by
an odd power `(a 1 N) ^ (2 * m + 1)` must receive distinct colors. -/
theorem gcs_two_ne_mul_a_odd_zpow {N : ℕ} {x : BaumslagSolitar 1 (N : ℤ) → Fin 2}
    (hx : x ∈ gcsSubshift N 2) (g : BaumslagSolitar 1 (N : ℤ)) (m : ℤ) :
    x g ≠ x (g * (a 1 (N : ℤ)) ^ (2 * m + 1)) := by
  have hne_succ : ∀ c : Fin 2, c ≠ c + 1 := by decide
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show (2 * (k : ℤ) + 1 : ℤ) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      gcs_two_mul_a_pow hx g (2 * k + 1), ite_eq_right (by simp)]
    exact hne_succ (x g)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
    have hcol := gcs_two_mul_a_pow hx (g * (a 1 (N : ℤ)) ^ (2 * m + 1)) (2 * k + 1)
    rw [mul_assoc, ← zpow_natCast, ← zpow_add,
      show (2 * m + 1) + ((2 * k + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero, mul_one,
      ite_eq_right (by simp)] at hcol
    exact hcol ▸ (hne_succ _).symm

/-- For every odd `N : ℕ`, the `2`-coloring subshift `gcsSubshift N 2` is not strongly
irreducible. -/
theorem not_isStronglyIrreducible_gcsSubshift_two_of_odd {N : ℕ} (hodd : Odd N) :
    ¬ (gcsSubshift N 2).IsStronglyIrreducible := by
  intro hsi
  obtain ⟨F, hF⟩ := MulSubshift.isStronglyIrreducible_iff_disjoint_mul.mp hsi
  have hN0 : (N : ℤ) ≠ 0 := by rcases hodd with ⟨r, rfl⟩; omega
  have hinj : Function.Injective (fun m : ℤ ↦ ((a 1 (N : ℤ)) ^ (2 * m + 1))⁻¹) := fun _ _ h ↦ by
    have := injective_a_zpow hN0 (inv_injective h); omega
  obtain ⟨_, ⟨m, rfl⟩, hmF⟩ :=
    ((Set.infinite_range_of_injective hinj).sdiff (Finset.finite_toSet F)).nonempty
  let h : BaumslagSolitar 1 (N : ℤ) := (a 1 (N : ℤ)) ^ (2 * m + 1)
  have hinv_notMem : h⁻¹ ∉ F := Finset.mem_coe.not.mp hmF
  have hdisj : Disjoint (({1} : Finset (BaumslagSolitar 1 (N : ℤ))) : Set _)
      ((({h} : Finset (BaumslagSolitar 1 (N : ℤ))) : Set _) *
        (F : Set (BaumslagSolitar 1 (N : ℤ)))) := by
    refine Set.disjoint_left.mpr ?_; rintro _ hu ⟨v, hv, s, hs, rfl⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact hinv_notMem (eq_inv_of_mul_eq_one_right (hv ▸ hu) ▸ Finset.mem_coe.mp hs)
  obtain ⟨z, hz, hz1, hzh⟩ := hF {1} {h} (oddTwoColoring hodd 0) (oddTwoColoring hodd 1)
    (oddTwoColoring_mem hodd 0) (oddTwoColoring_mem hodd 1) hdisj
  have hx1 : z 1 = 0 := by simpa using hz1 1 (Finset.mem_singleton_self 1)
  have hyh : oddTwoColoring hodd 1 h = 0 := by
    have hne := gcs_two_ne_mul_a_odd_zpow (oddTwoColoring_mem hodd 1) 1 m
    rw [oddTwoColoring_one, one_mul] at hne
    exact (show ∀ c : Fin 2, 1 ≠ c → c = 0 by decide) _ hne
  have hzh0 : z (1 * h) = 0 := by rw [one_mul, hzh h (Finset.mem_singleton_self h), hyh]
  exact gcs_two_ne_mul_a_odd_zpow hz 1 m (hx1.trans hzh0.symm)

end MixingAndTwoColors

/-! ### 2. Frozen Colorings Exclude Strong Irreducibility -/

section FrozenExcludesStrongIrreducibility

/-- For `2 ≤ N`, if `gcsSubshift N n` admits a frozen coloring, then `gcsSubshift N n` is not
strongly irreducible. -/
theorem not_isStronglyIrreducible_of_exists_isFrozenGCS {N n : ℕ} (hN : 2 ≤ N) :
    (∃ x, IsFrozenGCS N n x) → ¬ (gcsSubshift N n).IsStronglyIrreducible := by
  rintro ⟨x, hfx⟩ hsi
  classical
  rcases (isFrozenGCS_iff N n).mp hfx with ⟨hx, hfrozen⟩
  have hne1 : x 1 ≠ x (1 * a 1 (N : ℤ)) := ((mem_gcsSubshift_iff N n).mp hx 1).1
  let σ : Equiv.Perm (Fin n) := Equiv.swap (x 1) (x (1 * a 1 (N : ℤ)))
  let y : BaumslagSolitar 1 (N : ℤ) → Fin n := fun g ↦ σ (x g)
  have hy : y ∈ gcsSubshift N n := (mem_gcsSubshift_iff N n).mpr fun g ↦
    ⟨fun h ↦ ((mem_gcsSubshift_iff N n).mp hx g).1 (σ.injective h),
     fun h ↦ ((mem_gcsSubshift_iff N n).mp hx g).2 (σ.injective h)⟩
  have hyx1 : y 1 ≠ x 1 := by dsimp only [y, σ]; rw [Equiv.swap_apply_left]; exact hne1.symm
  obtain ⟨F, hF⟩ := MulSubshift.isStronglyIrreducible_iff_disjoint_mul.mp hsi
  let K : Finset (BaumslagSolitar 1 (N : ℤ)) := insert 1 (F ∪ F.image (·⁻¹))
  let B : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    (K.biUnion fun u ↦ (bsCayley N).neighborFinset u) \ K
  have hdisj : Disjoint (({1} : Finset (BaumslagSolitar 1 (N : ℤ))) : Set _)
      ((B : Set (BaumslagSolitar 1 (N : ℤ))) * (F : Set (BaumslagSolitar 1 (N : ℤ)))) := by
    refine Set.disjoint_left.mpr ?_; rintro _ hu ⟨b, hb, f, hf, rfl⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2 (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨f, Finset.mem_coe.mp hf, (eq_inv_of_mul_eq_one_left hu).symm⟩)))
  obtain ⟨z, hz, hz1, hzB⟩ := hF {1} B y x hy hx hdisj
  let w : BaumslagSolitar 1 (N : ℤ) → Fin n := fun g ↦ if g ∈ K then z g else x g
  have hw : w ∈ gcsSubshift N n := by
    rw [mem_gcsSubshift_iff_forall_adj (by omega) n]; intro u v huv
    have hzx := (mem_gcsSubshift_iff_forall_adj (by omega) n).mp hz
    have hxx := (mem_gcsSubshift_iff_forall_adj (by omega) n).mp hx
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
    · simpa [w, hu, hv] using hzx u v huv
    · have hvB : v ∈ B := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨u, hu, (SimpleGraph.mem_neighborFinset _ u v).mpr huv⟩, hv⟩
      simpa [w, hu, hv, ← hzB v hvB] using hzx u v huv
    · have huB : u ∈ B := Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨v, hv, (SimpleGraph.mem_neighborFinset _ v u).mpr huv.symm⟩, hu⟩
      simpa [w, hu, hv, ← hzB u huB] using hzx u v huv
    · simpa [w, hu, hv] using hxx u v huv
  have hxw : x = w := hfrozen w hw ⟨K, Finset.insert_nonempty 1 _, fun g hg ↦ by simp [w, hg]⟩
  have hw1 : w 1 = y 1 := by simp [w, K, hz1 1 (Finset.mem_singleton_self 1)]
  exact hyx1 (hw1.symm.trans (congrFun hxw 1).symm)

end FrozenExcludesStrongIrreducibility

/-! ### 3. Constructive Frozen `3`-Colorings for All `2 ≤ N` and Errata Counterexamples -/

section FrozenThreeColorings

private def toFinThree (z : ZMod 3) : Fin 3 := ⟨z.val, ZMod.val_lt z⟩

private lemma toFinThree_injective : Function.Injective toFinThree := fun _ _ h ↦
  ZMod.val_injective 3 (congrArg Fin.val h)

private lemma eq_toFinThree_of_ne_add : ∀ (w : Fin 3) (c : ZMod 3),
    w ≠ toFinThree (c + 1) → w ≠ toFinThree (c + 2) → w = toFinThree c := by decide

private lemma zmod_three_eq_one_or_two {d : ZMod 3} (h : d ≠ 0) : d = 1 ∨ d = 2 := by
  revert d h; decide

private lemma zmod_three_sub_one (c : ZMod 3) : c - 1 = c + 2 := by revert c; decide

/-- Counterexample on `BS(1, 2)` (`N = 2 ≡ 2 (mod 3)`) showing that the literal formula
`i - j + k (mod 3)` on the reduced normal form `(j, k, i)` does not define a proper coloring in
`gcsSubshift 2 3`, since `t⁻¹ a²` (normal form `(1, 2, 0)`) and `t⁻¹ a² t = a` (normal form
`(0, 1, 0)`) both evaluate to `1`. -/
theorem not_mem_gcsSubshift_reduced_formula_mod_two_case :
    let nf : BaumslagSolitar 1 (2 : ℕ) → ℕ × ℤ × ℕ :=
      fun g ↦ (exists_unique_normalForm (by decide) g).choose
    (fun g : BaumslagSolitar 1 (2 : ℕ) ↦
      (⟨(((((nf g).2.2 : ℤ) - ((nf g).1 : ℤ) + (nf g).2.1 : ℤ) : ZMod 3)).val,
        ZMod.val_lt _⟩ : Fin 3)) ∉ gcsSubshift 2 3 := by
  dsimp only; intro hx
  let nf (g : BaumslagSolitar 1 (2 : ℕ)) := (exists_unique_normalForm (by decide) g).choose
  let evalPt (p : ℕ × ℤ × ℕ) : Fin 3 := toFinThree (((p.2.2 : ℤ) - (p.1 : ℤ) + p.2.1 : ℤ) : ZMod 3)
  let u : BaumslagSolitar 1 (2 : ℕ) := (t 1 (2 : ℕ))⁻¹ * (a 1 (2 : ℕ)) ^ (2 : ℤ)
  have hu_nf : nf u = (1, 2, 0) := ((exists_unique_normalForm (by decide) u).choose_spec.2
    (1, 2, 0) ⟨fun _ ↦ Or.inl rfl, by simp [u]⟩).symm
  have hut_eq : u * t 1 (2 : ℕ) = a 1 (2 : ℕ) := by simpa [u] using conj_t_inv_a_zpow 1 2
  have hut_nf : nf (u * t 1 (2 : ℕ)) = (0, 1, 0) :=
    ((exists_unique_normalForm (by decide) (u * t 1 (2 : ℕ))).choose_spec.2 (0, 1, 0)
      ⟨fun _ ↦ Or.inl rfl, by simpa using hut_eq⟩).symm
  have hbad : evalPt (nf u) ≠ evalPt (nf (u * t 1 (2 : ℕ))) := ((mem_gcsSubshift_iff 2 3).mp hx u).2
  rw [hu_nf, hut_nf] at hbad; exact hbad (by decide)

/-- Counterexample on `BS(1, 6)` (`N = 6 ≡ 0 (mod 3)`) showing that the literal formula
`(k mod 2) + 2(i - j) (mod 3)` on the reduced normal form `(j, k, i)` does not define a proper
coloring in `gcsSubshift 6 3`, since `t` (normal form `(0, 0, 1)`) and `t a = a⁶ t` (normal form
`(0, 6, 1)`) both evaluate to `2`. -/
theorem not_mem_gcsSubshift_mod_two_formula_six :
    let nf : BaumslagSolitar 1 (6 : ℕ) → ℕ × ℤ × ℕ :=
      fun g ↦ (exists_unique_normalForm (by decide) g).choose
    (fun g : BaumslagSolitar 1 (6 : ℕ) ↦
      (⟨((((nf g).2.1 % 2 + 2 * (((nf g).2.2 : ℤ) - ((nf g).1 : ℤ)) : ℤ) : ZMod 3)).val,
        ZMod.val_lt _⟩ : Fin 3)) ∉ gcsSubshift 6 3 := by
  dsimp only; intro hx
  let nf (g : BaumslagSolitar 1 (6 : ℕ)) := (exists_unique_normalForm (by decide) g).choose
  let evalPt (p : ℕ × ℤ × ℕ) : Fin 3 :=
    toFinThree ((p.2.1 % 2 + 2 * ((p.2.2 : ℤ) - (p.1 : ℤ)) : ℤ) : ZMod 3)
  let u : BaumslagSolitar 1 (6 : ℕ) := t 1 (6 : ℕ)
  have hu_nf : nf u = (0, 0, 1) := ((exists_unique_normalForm (by decide) u).choose_spec.2
    (0, 0, 1) ⟨fun _ ↦ Or.inr rfl, by simp [u]⟩).symm
  have hua_eq : u * a 1 (6 : ℕ) = (a 1 (6 : ℕ)) ^ (6 : ℤ) * t 1 (6 : ℕ) := by
    simpa [u] using bs_t_mul_a 6
  have hua_nf : nf (u * a 1 (6 : ℕ)) = (0, 6, 1) :=
    ((exists_unique_normalForm (by decide) (u * a 1 (6 : ℕ))).choose_spec.2 (0, 6, 1)
      ⟨fun _ ↦ Or.inr rfl, by simpa using hua_eq⟩).symm
  have hbad : evalPt (nf u) ≠ evalPt (nf (u * a 1 (6 : ℕ))) := ((mem_gcsSubshift_iff 6 3).mp hx u).1
  rw [hu_nf, hua_nf] at hbad; exact hbad (by decide)

private noncomputable def bsGridPt (N j : ℕ) (k l : ℤ) : BaumslagSolitar 1 (N : ℤ) :=
  (t 1 (N : ℤ) ^ j)⁻¹ * (a 1 (N : ℤ)) ^ k * (t 1 (N : ℤ)) ^ (l + (j : ℤ))

private lemma bsGridPt_injective {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    Function.Injective (fun p : ℤ × ℤ ↦ bsGridPt N j p.1 p.2) := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hlev := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) x)) h
  simp only [bsGridPt, map_mul, map_inv, map_pow, map_zpow, exponentHom_t, exponentHom_a,
    one_zpow, mul_one, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
    nsmul_eq_mul, Int.cast_id] at hlev
  have hl : l₁ = l₂ := by
    have h' : -(j : ℤ) + (l₁ + (j : ℤ)) = -(j : ℤ) + (l₂ + (j : ℤ)) := by
      simpa only [toAdd_one, add_zero, zero_add, mul_one] using hlev
    omega
  subst hl
  exact Prod.ext (injective_a_zpow (by omega) (mul_left_cancel (mul_right_cancel h))) rfl

private lemma bsGridPt_refine (N j : ℕ) (k l : ℤ) :
    bsGridPt N (j + 1) ((N : ℤ) * k) l = bsGridPt N j k l := by
  have hc := map_zpow (MulAut.conj (t 1 (N : ℤ))⁻¹).toMonoidHom ((a 1 (N : ℤ)) ^ (N : ℤ)) k
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hc
  rw [show (t 1 (N : ℤ))⁻¹ * (a 1 (N : ℤ)) ^ (N : ℤ) * t 1 (N : ℤ) = a 1 (N : ℤ) by
    simpa using conj_t_inv_a_zpow 1 (N : ℤ), ← zpow_mul] at hc
  calc bsGridPt N (j + 1) ((N : ℤ) * k) l
      = (t 1 (N : ℤ) ^ j)⁻¹ * ((t 1 (N : ℤ))⁻¹ * (a 1 (N : ℤ)) ^ ((N : ℤ) * k) * t 1 (N : ℤ)) *
          (t 1 (N : ℤ)) ^ (l + (j : ℤ)) := by
            simp only [bsGridPt, pow_succ, mul_inv_rev,
              show l + ((j + 1 : ℕ) : ℤ) = 1 + (l + (j : ℤ)) by omega, zpow_add, zpow_one]; group
    _ = bsGridPt N j k l := by rw [hc, bsGridPt]

private lemma bsGridPt_refine_pow (N j d : ℕ) (k l : ℤ) :
    bsGridPt N (j + d) ((N : ℤ) ^ d * k) l = bsGridPt N j k l := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, ← add_assoc, bsGridPt_refine, ih]

private lemma bsGridPt_mul_t (N j : ℕ) (k l : ℤ) :
    bsGridPt N j k l * t 1 (N : ℤ) = bsGridPt N j k (l + 1) := by
  simp only [bsGridPt, show l + 1 + (j : ℤ) = (l + (j : ℤ)) + 1 by omega, zpow_add, zpow_one,
    mul_assoc]

private lemma bsGridPt_mul_t_inv (N j : ℕ) (k l : ℤ) :
    bsGridPt N j k l * (t 1 (N : ℤ))⁻¹ = bsGridPt N j k (l - 1) :=
  (eq_mul_inv_of_mul_eq (by rw [bsGridPt_mul_t, sub_add_cancel])).symm

private lemma bsGridPt_mul_a (N j : ℕ) (k l : ℤ) (hl : 0 ≤ l + (j : ℤ)) :
    bsGridPt N j k l * a 1 (N : ℤ) = bsGridPt N j (k + (N : ℤ) ^ (l + (j : ℤ)).toNat) l := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hl
  rw [show (l + (j : ℤ)).toNat = m by omega]; simp only [bsGridPt, hm, zpow_natCast]
  rw [mul_assoc (_ * _), bs_t_pow_mul_a, ← mul_assoc _ _ ((t 1 (N : ℤ)) ^ m),
    mul_assoc (t 1 (N : ℤ) ^ j)⁻¹, ← zpow_add]

private lemma bsGridPt_mul_a_inv (N j : ℕ) (k l : ℤ) (hl : 0 ≤ l + (j : ℤ)) :
    bsGridPt N j k l * (a 1 (N : ℤ))⁻¹ = bsGridPt N j (k - (N : ℤ) ^ (l + (j : ℤ)).toNat) l :=
  (eq_mul_inv_of_mul_eq (by rw [bsGridPt_mul_a N j _ l hl, sub_add_cancel])).symm

private lemma exists_bsGridPt_coords_finset {N : ℕ} (hN : 2 ≤ N)
    (F : Finset (BaumslagSolitar 1 (N : ℤ))) :
    ∃ (J : ℕ) (coords : F → ℤ × ℤ),
      ∀ u : F, 0 ≤ (coords u).2 + (J : ℤ) ∧ u.1 = bsGridPt N J (coords u).1 (coords u).2 := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  let nf (g : BaumslagSolitar 1 (N : ℤ)) := (exists_unique_normalForm hN0 g).choose
  let J : ℕ := F.sup fun g ↦ (nf g).1
  refine ⟨J, fun u ↦ ((N : ℤ) ^ (J - (nf u.1).1) * (nf u.1).2.1,
      ((nf u.1).2.2 : ℤ) - ((nf u.1).1 : ℤ)), fun u ↦ ?_⟩
  have hjg : (nf u.1).1 ≤ J := Finset.le_sup (f := fun g ↦ (nf g).1) u.2
  let d := J - (nf u.1).1
  refine ⟨by dsimp only; omega, ?_⟩
  change u.1 = bsGridPt N J ((N : ℤ) ^ d * (nf u.1).2.1) (((nf u.1).2.2 : ℤ) - ((nf u.1).1 : ℤ))
  rw [show J = (nf u.1).1 + d by omega, bsGridPt_refine_pow N (nf u.1).1 d]
  simp only [bsGridPt, show ((nf u.1).2.2 : ℤ) - ((nf u.1).1 : ℤ) + ((nf u.1).1 : ℤ) =
    ((nf u.1).2.2 : ℤ) by omega, zpow_natCast]
  exact (exists_unique_normalForm hN0 u.1).choose_spec.1.2

private lemma bsGridPt_notMem_of_coords_ne {N J : ℕ} (hN : 1 ≤ N)
    {D : Finset (BaumslagSolitar 1 (N : ℤ))} {coords : D → ℤ × ℤ}
    (hcoords : ∀ v : D, v.1 = bsGridPt N J (coords v).1 (coords v).2)
    {k l : ℤ} (hne : ∀ v : D, (coords v).1 ≠ k ∨ (coords v).2 ≠ l) :
    bsGridPt N J k l ∉ D := fun hmem ↦ by
  have hp := bsGridPt_injective hN J (a₁ := coords ⟨_, hmem⟩) (a₂ := (k, l))
    (hcoords ⟨_, hmem⟩).symm
  rcases Prod.mk.injEq _ _ _ _ |>.mp hp with ⟨hk, hl⟩
  exact (hne ⟨_, hmem⟩).elim (fun h ↦ h hk) (fun h ↦ h hl)

private lemma isFrozenGCS_of_exists_two_outside_neighbors {N : ℕ} (hN : 2 ≤ N)
    (c : BaumslagSolitar 1 (N : ℤ) → ZMod 3)
    (ha : ∀ g, c (g * a 1 (N : ℤ)) ≠ c g) (ht : ∀ g, c (g * t 1 (N : ℤ)) ≠ c g)
    (hex : ∀ D : Finset (BaumslagSolitar 1 (N : ℤ)), D.Nonempty →
      ∃ u ∈ D, ∃ v₁ ∉ D, ∃ v₂ ∉ D,
        (bsCayley N).Adj u v₁ ∧ (bsCayley N).Adj u v₂ ∧ c v₁ = c u + 1 ∧ c v₂ = c u + 2) :
    IsFrozenGCS N 3 (fun g ↦ toFinThree (c g)) := by
  classical
  let x : BaumslagSolitar 1 (N : ℤ) → Fin 3 := fun g ↦ toFinThree (c g)
  have hx : x ∈ gcsSubshift N 3 := (mem_gcsSubshift_iff N 3).mpr fun g ↦
    ⟨fun h ↦ ha g (toFinThree_injective h).symm, fun h ↦ ht g (toFinThree_injective h).symm⟩
  refine (isFrozenGCS_iff_finset N 3).mpr ⟨hx, fun y hy ⟨F, hF⟩ ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
  let D : Finset (BaumslagSolitar 1 (N : ℤ)) := F.filter fun g ↦ x g ≠ y g
  have hD_ne : D.Nonempty := ⟨g₀, Finset.mem_filter.mpr
    ⟨by by_contra hgF; exact hg₀ (hF g₀ hgF), hg₀⟩⟩
  have hout : ∀ g ∉ D, y g = x g := fun g hgD ↦
    if hgF : g ∈ F then not_ne_iff.mp (fun h ↦ hgD (Finset.mem_filter.mpr ⟨hgF, h.symm⟩))
    else (hF g hgF).symm
  obtain ⟨u, huD, v₁, hv₁D, v₂, hv₂D, hadj₁, hadj₂, hc₁, hc₂⟩ := hex D hD_ne
  have hy_adj := (mem_gcsSubshift_iff_forall_adj (by omega) 3).mp hy
  have hy₁ : y u ≠ toFinThree (c u + 1) := by simpa [hout v₁ hv₁D, x, hc₁] using hy_adj u v₁ hadj₁
  have hy₂ : y u ≠ toFinThree (c u + 2) := by simpa [hout v₂ hv₂D, x, hc₂] using hy_adj u v₂ hadj₂
  exact (Finset.mem_filter.mp huD).2 (eq_toFinThree_of_ne_add (y u) (c u) hy₁ hy₂).symm

private def permMulTwoZModThree : Equiv.Perm (ZMod 3) :=
  ⟨fun z ↦ 2 * z, fun z ↦ 2 * z, by decide, by decide⟩

private def psiTwo : BaumslagSolitar 1 (2 : ℕ) →* Equiv.Perm (ZMod 3) :=
  lift (Equiv.addRight (1 : ZMod 3)) permMulTwoZModThree (by ext z; revert z; decide)

private def permSlopeZModThree : Equiv.Perm (ZMod 3) →* (ZMod 3)ˣ where
  toFun f := ⟨f 1 - f 0, f 1 - f 0, by revert f; decide, by revert f; decide⟩
  map_one' := by decide
  map_mul' := by decide

private def unitTwoZModThree : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

private def linTwo : BaumslagSolitar 1 (2 : ℕ) →* (ZMod 3)ˣ := permSlopeZModThree.comp psiTwo

private lemma psiTwo_apply (g : BaumslagSolitar 1 (2 : ℕ)) (z : ZMod 3) :
    psiTwo g z = psiTwo g 0 + (linTwo g : ZMod 3) * z := by
  change psiTwo g z = psiTwo g 0 + (permSlopeZModThree (psiTwo g) : ZMod 3) * z
  generalize psiTwo g = f; revert f z; decide

private lemma linTwo_a : linTwo (a 1 (2 : ℕ)) = 1 := by
  simp only [linTwo, MonoidHom.comp_apply, psiTwo, lift_a]; decide

private def colorZModTwo (g : BaumslagSolitar 1 (2 : ℕ)) : ZMod 3 :=
  ((Multiplicative.toAdd (exponentHom 1 ((2 : ℕ) : ℤ) g) : ℤ) : ZMod 3) + psiTwo g 0

private lemma colorZModTwo_mul_t (g : BaumslagSolitar 1 (2 : ℕ)) :
    colorZModTwo (g * t 1 (2 : ℕ)) = colorZModTwo g + 1 := by
  have ht0 : psiTwo (t 1 (2 : ℕ)) 0 = 0 := by simp only [psiTwo, lift_t]; decide
  simp only [colorZModTwo, map_mul, exponentHom_t, toAdd_mul, toAdd_ofAdd, Int.cast_add,
    Int.cast_one, Equiv.Perm.mul_apply, ht0]; ring

private lemma colorZModTwo_mul_a (g : BaumslagSolitar 1 (2 : ℕ)) :
    colorZModTwo (g * a 1 (2 : ℕ)) = colorZModTwo g + (linTwo g : ZMod 3) := by
  have ha0 : psiTwo (a 1 (2 : ℕ)) 0 = 1 := by simp only [psiTwo, lift_a]; decide
  simp only [colorZModTwo, map_mul, exponentHom_a, mul_one, Equiv.Perm.mul_apply, ha0,
    psiTwo_apply g 1]; ring

private lemma colorZModTwo_mul_a_inv (g : BaumslagSolitar 1 (2 : ℕ)) :
    colorZModTwo (g * (a 1 (2 : ℕ))⁻¹) = colorZModTwo g - (linTwo g : ZMod 3) := by
  have h := colorZModTwo_mul_a (g * (a 1 (2 : ℕ))⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one, map_mul, map_inv, linTwo_a, inv_one, mul_one] at h
  change colorZModTwo g = colorZModTwo (g * (a 1 (2 : ℕ))⁻¹) + (linTwo g : ZMod 3) at h
  linear_combination -h

private lemma linTwo_bsGridPt (J : ℕ) (k l : ℤ) :
    linTwo (bsGridPt 2 J k l) = unitTwoZModThree ^ l := by
  have ht2 : linTwo (t 1 (2 : ℕ)) = unitTwoZModThree := by
    simp only [linTwo, MonoidHom.comp_apply, psiTwo, lift_t]; decide
  simp only [bsGridPt, ← zpow_natCast, ← zpow_neg, map_mul, map_zpow, linTwo_a, ht2,
    one_zpow, mul_one, ← zpow_add]
  congr 1; omega

private lemma isFrozenGCS_two :
    IsFrozenGCS 2 3 (fun g ↦ toFinThree (colorZModTwo g)) := by
  classical
  refine isFrozenGCS_of_exists_two_outside_neighbors (by decide) colorZModTwo
    (fun g h ↦ (linTwo g).ne_zero (by rw [colorZModTwo_mul_a] at h; linear_combination h))
    (fun g h ↦ one_ne_zero (α := ZMod 3) (by rw [colorZModTwo_mul_t] at h; linear_combination h))
    fun D hD_ne ↦ ?_
  obtain ⟨J, coords, hcoords⟩ := exists_bsGridPt_coords_finset (N := 2) (by decide) D
  obtain ⟨u₀, _, hu₀_max⟩ := D.attach.exists_max_image (fun u ↦ (coords u).2)
    (D.attach_nonempty_iff.mpr hD_ne)
  let lmax : ℤ := (coords u₀).2
  let Dtop : Finset {x // x ∈ D} := D.attach.filter fun u ↦ (coords u).2 = lmax
  have hDtop_ne : Dtop.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ u₀, rfl⟩⟩
  have hpow : (0 : ℤ) < ((2 : ℕ) : ℤ) ^ (lmax + (J : ℤ)).toNat := by positivity
  have hut_out (u : D) (hul : (coords u).2 = lmax) : u.1 * t 1 (2 : ℕ) ∉ D := by
    rw [(hcoords u).2, bsGridPt_mul_t, hul]
    exact bsGridPt_notMem_of_coords_ne (by decide) (fun v ↦ (hcoords v).2) fun v ↦
      Or.inr (by have := hu₀_max v (Finset.mem_attach D v); omega)
  have htop_out (k' : ℤ) (hk' : ∀ v ∈ Dtop, (coords v).1 ≠ k') : bsGridPt 2 J k' lmax ∉ D :=
    bsGridPt_notMem_of_coords_ne (by decide) (fun v ↦ (hcoords v).2) fun v ↦
      if hvl : (coords v).2 = lmax then
        Or.inl (hk' v (Finset.mem_filter.mpr ⟨Finset.mem_attach D v, hvl⟩))
      else Or.inr hvl
  rcases zmod_three_eq_one_or_two (unitTwoZModThree ^ lmax).ne_zero with hδ | hδ
  · obtain ⟨u, hu_top, hu_min⟩ := Dtop.exists_min_image (fun v ↦ (coords v).1) hDtop_ne
    have hul : (coords u).2 = lmax := (Finset.mem_filter.mp hu_top).2
    rcases hcoords u with ⟨hpos, hu_eq⟩
    refine ⟨u.1, u.2, u.1 * t 1 (2 : ℕ), hut_out u hul, u.1 * (a 1 (2 : ℕ))⁻¹, ?_,
      (bsCayley_adj_iff_signed (by decide) _ _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (bsCayley_adj_iff_signed (by decide) _ _).mpr (Or.inr (Or.inl rfl)), colorZModTwo_mul_t u.1,
      by rw [colorZModTwo_mul_a_inv, hu_eq, linTwo_bsGridPt, hul, hδ, zmod_three_sub_one]⟩
    rw [hu_eq, bsGridPt_mul_a_inv 2 J _ _ hpos, hul]
    exact htop_out _ fun v hv ↦ by have := hu_min v hv; omega
  · obtain ⟨u, hu_top, hu_max⟩ := Dtop.exists_max_image (fun v ↦ (coords v).1) hDtop_ne
    have hul : (coords u).2 = lmax := (Finset.mem_filter.mp hu_top).2
    rcases hcoords u with ⟨hpos, hu_eq⟩
    refine ⟨u.1, u.2, u.1 * t 1 (2 : ℕ), hut_out u hul, u.1 * a 1 (2 : ℕ), ?_,
      (bsCayley_adj_iff_signed (by decide) _ _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (bsCayley_adj_iff_signed (by decide) _ _).mpr (Or.inl rfl), colorZModTwo_mul_t u.1,
      by rw [colorZModTwo_mul_a, hu_eq, linTwo_bsGridPt, hul, hδ]⟩
    rw [hu_eq, bsGridPt_mul_a 2 J _ _ hpos, hul]
    exact htop_out _ fun v hv ↦ by have := hu_max v hv; omega

private def cycleThreeColor (M : ℕ) (c : ZMod M) : ZMod 3 :=
  if M % 2 = 1 ∧ c.val = M - 1 then 2 else if c.val % 2 = 0 then 0 else 1

private lemma cycleThreeColor_succ_ne {M : ℕ} (hM : 2 ≤ M) (c : ZMod M) :
    cycleThreeColor M (c + 1) ≠ cycleThreeColor M c := by
  have : NeZero M := ⟨by omega⟩; have hlt : c.val < M := ZMod.val_lt c
  have hval_succ : (c + 1).val = (c.val + 1) % M := by
    rw [show c + 1 = ((c.val + 1 : ℕ) : ZMod M) by push_cast; rw [ZMod.natCast_zmod_val],
      ZMod.val_natCast]
  by_cases hlast : c.val = M - 1
  · have h0 : (c + 1).val = 0 := by rw [hval_succ, show c.val + 1 = M by omega, Nat.mod_self]
    rw [show cycleThreeColor M (c + 1) = 0 by simp [cycleThreeColor, h0, show 0 ≠ M - 1 by omega]]
    by_cases hodd : M % 2 = 1
    · rw [show cycleThreeColor M c = 2 by simp [cycleThreeColor, hodd, hlast]]; decide
    · simp [cycleThreeColor, hodd, hlast, show (M - 1) % 2 = 1 by omega]
  · have h1 : (c + 1).val = c.val + 1 := by rw [hval_succ, Nat.mod_eq_of_lt (by omega)]
    rw [show cycleThreeColor M c = if c.val % 2 = 0 then 0 else 1 by simp [cycleThreeColor, hlast]]
    by_cases htop : M % 2 = 1 ∧ c.val + 1 = M - 1
    · rw [show cycleThreeColor M (c + 1) = 2 by simp [cycleThreeColor, h1, htop.1, htop.2]]
      split_ifs <;> decide
    · rw [show cycleThreeColor M (c + 1) = if (c.val + 1) % 2 = 0 then 0 else 1 by
        simp [cycleThreeColor, h1, htop]]
      by_cases hp : c.val % 2 = 0 <;>
        simp [hp, show ((c.val + 1) % 2 = 0) ↔ ¬ (c.val % 2 = 0) by omega]

private def modPredHom {N : ℕ} (hN : 3 ≤ N) :
    BaumslagSolitar 1 (N : ℤ) →* Multiplicative (ZMod (N - 1)) :=
  lift (Multiplicative.ofAdd (1 : ZMod (N - 1))) (Multiplicative.ofAdd (0 : ZMod (N - 1))) <| by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, mul_one, zero_add,
      neg_zero, add_zero, show (N : ℤ) = (((N - 1) + 1 : ℕ) : ℤ) by omega]
    push_cast; rw [ZMod.natCast_self, zero_add]

private lemma toAdd_modPredHom_bsGridPt {N : ℕ} (hN : 3 ≤ N) (J : ℕ) (k l : ℤ) :
    Multiplicative.toAdd (modPredHom hN (bsGridPt N J k l)) = (k : ZMod (N - 1)) := by
  simp [bsGridPt, modPredHom, lift_t, lift_a, zsmul_eq_mul]

private def colorZModGeThree {N : ℕ} (hN : 3 ≤ N) (g : BaumslagSolitar 1 (N : ℤ)) : ZMod 3 :=
  cycleThreeColor (N - 1) (Multiplicative.toAdd (modPredHom hN g)) +
    2 * ((Multiplicative.toAdd (exponentHom 1 (N : ℤ) g) : ℤ) : ZMod 3)

private lemma colorZModGeThree_mul_t {N : ℕ} (hN : 3 ≤ N) (g : BaumslagSolitar 1 (N : ℤ)) :
    colorZModGeThree hN (g * t 1 (N : ℤ)) = colorZModGeThree hN g + 2 := by
  simp only [colorZModGeThree, map_mul, modPredHom, lift_t, exponentHom_t, toAdd_mul, toAdd_ofAdd,
    add_zero, Int.cast_add, Int.cast_one]; ring

private lemma colorZModGeThree_mul_t_inv {N : ℕ} (hN : 3 ≤ N) (g : BaumslagSolitar 1 (N : ℤ)) :
    colorZModGeThree hN (g * (t 1 (N : ℤ))⁻¹) = colorZModGeThree hN g + 1 := by
  have h := colorZModGeThree_mul_t hN (g * (t 1 (N : ℤ))⁻¹)
  rw [mul_assoc, inv_mul_cancel, mul_one] at h
  exact (show ∀ a b : ZMod 3, a = b + 2 → b = a + 1 by decide) _ _ h

private lemma colorZModGeThree_mul_a {N : ℕ} (hN : 3 ≤ N) (g : BaumslagSolitar 1 (N : ℤ)) :
    colorZModGeThree hN (g * a 1 (N : ℤ)) = colorZModGeThree hN g +
      (cycleThreeColor (N - 1) (Multiplicative.toAdd (modPredHom hN g) + 1) -
        cycleThreeColor (N - 1) (Multiplicative.toAdd (modPredHom hN g))) := by
  have hmod : Multiplicative.toAdd (modPredHom hN (g * a 1 (N : ℤ))) =
      Multiplicative.toAdd (modPredHom hN g) + 1 := by simp [modPredHom, lift_a]
  simp only [colorZModGeThree]; rw [hmod, map_mul, exponentHom_a, mul_one]; ring

private lemma isFrozenGCS_ge_three {N : ℕ} (hN : 3 ≤ N) :
    IsFrozenGCS N 3 (fun g ↦ toFinThree (colorZModGeThree hN g)) := by
  classical
  refine isFrozenGCS_of_exists_two_outside_neighbors (by omega) (colorZModGeThree hN)
    (fun g h ↦ cycleThreeColor_succ_ne (by omega) (Multiplicative.toAdd (modPredHom hN g))
      (by rw [colorZModGeThree_mul_a] at h; linear_combination h))
    (fun g h ↦ (show (2 : ZMod 3) ≠ 0 by decide)
      (by rw [colorZModGeThree_mul_t] at h; linear_combination h))
    fun D hD_ne ↦ ?_
  obtain ⟨J, coords, hcoords⟩ := exists_bsGridPt_coords_finset (by omega) D
  obtain ⟨u₀, _, hu₀_max⟩ := D.attach.exists_max_image (fun u ↦ (coords u).1)
    (D.attach_nonempty_iff.mpr hD_ne)
  let kmax : ℤ := (coords u₀).1
  let Dright : Finset {x // x ∈ D} := D.attach.filter fun u ↦ (coords u).1 = kmax
  have hDright_ne : Dright.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ u₀, rfl⟩⟩
  let r₀ : ZMod (N - 1) := (kmax : ZMod (N - 1))
  have hua_out (u : D) (huk : (coords u).1 = kmax) : u.1 * a 1 (N : ℤ) ∉ D := by
    rw [(hcoords u).2, bsGridPt_mul_a N J _ _ (hcoords u).1, huk]
    refine bsGridPt_notMem_of_coords_ne (by omega) (fun v ↦ (hcoords v).2) fun v ↦ Or.inl ?_
    have hk_le : (coords v).1 ≤ kmax := hu₀_max v (Finset.mem_attach D v)
    have hpow : (0 : ℤ) < (N : ℤ) ^ ((coords u).2 + (J : ℤ)).toNat := by positivity
    omega
  have hrt_out (l' : ℤ) (hl' : ∀ v ∈ Dright, (coords v).2 ≠ l') : bsGridPt N J kmax l' ∉ D :=
    bsGridPt_notMem_of_coords_ne (by omega) (fun v ↦ (hcoords v).2) fun v ↦
      if hvk : (coords v).1 = kmax then
        Or.inr (hl' v (Finset.mem_filter.mpr ⟨Finset.mem_attach D v, hvk⟩))
      else Or.inl hvk
  have hcol_a (u : D) (huk : (coords u).1 = kmax) :
      colorZModGeThree hN (u.1 * a 1 (N : ℤ)) =
        colorZModGeThree hN u.1 + (cycleThreeColor (N - 1) (r₀ + 1) - cycleThreeColor (N - 1) r₀) :=
    by rw [colorZModGeThree_mul_a, (hcoords u).2, toAdd_modPredHom_bsGridPt, huk]
  rcases zmod_three_eq_one_or_two
    (sub_ne_zero.mpr (cycleThreeColor_succ_ne (by omega) r₀)) with hΔ | hΔ
  · obtain ⟨u, hu_rt, hu_max⟩ := Dright.exists_max_image (fun v ↦ (coords v).2) hDright_ne
    have huk : (coords u).1 = kmax := (Finset.mem_filter.mp hu_rt).2
    refine ⟨u.1, u.2, u.1 * a 1 (N : ℤ), hua_out u huk, u.1 * t 1 (N : ℤ), ?_,
      (bsCayley_adj_iff_signed (by omega) _ _).mpr (Or.inl rfl),
      (bsCayley_adj_iff_signed (by omega) _ _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      by rw [hcol_a u huk, hΔ], colorZModGeThree_mul_t hN u.1⟩
    rw [(hcoords u).2, bsGridPt_mul_t, huk]
    exact hrt_out _ fun v hv ↦ by have := hu_max v hv; omega
  · obtain ⟨u, hu_rt, hu_min⟩ := Dright.exists_min_image (fun v ↦ (coords v).2) hDright_ne
    have huk : (coords u).1 = kmax := (Finset.mem_filter.mp hu_rt).2
    refine ⟨u.1, u.2, u.1 * (t 1 (N : ℤ))⁻¹, ?_, u.1 * a 1 (N : ℤ), hua_out u huk,
      (bsCayley_adj_iff_signed (by omega) _ _).mpr (Or.inr (Or.inr (Or.inr rfl))),
      (bsCayley_adj_iff_signed (by omega) _ _).mpr (Or.inl rfl),
      colorZModGeThree_mul_t_inv hN u.1, by rw [hcol_a u huk, hΔ]⟩
    rw [(hcoords u).2, bsGridPt_mul_t_inv, huk]
    exact hrt_out _ fun v hv ↦ by have := hu_min v hv; omega

/-- For every `2 ≤ N`, the `3`-coloring subshift `gcsSubshift N 3` admits a frozen coloring. -/
theorem exists_isFrozenGCS_three {N : ℕ} (hN : 2 ≤ N) : ∃ x, IsFrozenGCS N 3 x := by
  by_cases h2 : N = 2
  · subst h2; exact ⟨_, isFrozenGCS_two⟩
  · exact ⟨_, isFrozenGCS_ge_three (by omega)⟩

/-- For every `2 ≤ N`, the `3`-coloring subshift `gcsSubshift N 3` is not strongly irreducible. -/
theorem not_isStronglyIrreducible_gcsSubshift_three {N : ℕ} (hN : 2 ≤ N) :
    ¬ (gcsSubshift N 3).IsStronglyIrreducible :=
  not_isStronglyIrreducible_of_exists_isFrozenGCS hN (exists_isFrozenGCS_three hN)

end FrozenThreeColorings

/-! ### 4. Nonexistence of Frozen `n`-Colorings for `4 ≤ n` and Summary Equivalence -/

section NonexistenceAndSummary

/-- On a nonempty locally finite simple graph `G` with maximum degree at most `Δ`, if
`Δ / 2 + G.infEdgeIsoperimetricConst / 2 + 1 < n`, then no proper `Fin n`-coloring of `G` is
finitely frozen. -/
theorem not_isFinitelyFrozen_of_degree_isoperimetric {V : Type*}
    (G : SimpleGraph V) [Nonempty V] [G.LocallyFinite] {Δ n : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (hn : (Δ : ℝ) / 2 + G.infEdgeIsoperimetricConst / 2 + 1 < (n : ℝ))
    (c : G.Coloring (Fin n)) : ¬ c.IsFinitelyFrozen :=
  G.not_isFinitelyFrozen_of_gt_half_degree_add_isoperimetric hΔ hn c

/-- For `2 ≤ N` and `4 ≤ n`, no configuration in `gcsSubshift N n` is a frozen coloring. -/
theorem not_isFrozenGCS_of_four_le {N n : ℕ} (hN : 2 ≤ N) (hn : 4 ≤ n)
    (x : BaumslagSolitar 1 (N : ℤ) → Fin n) : ¬ IsFrozenGCS N n x := fun hfx ↦ by
  rcases (isFrozenGCS_iff_isFinitelyFrozen (by omega) n).mp hfx with ⟨hx, hff⟩
  refine not_isFinitelyFrozen_of_degree_isoperimetric (bsCayley N)
    (fun v ↦ (degree_bsCayley hN v).le) ?_ (gcsSubshiftEquivColoring (by omega) n ⟨x, hx⟩) hff
  rw [infEdgeIsoperimetricConst_bsCayley_eq_zero hN]
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Complete characterization of frozen colorings in `gcsSubshift N n` for `2 ≤ N` and `3 ≤ n`:
`gcsSubshift N n` contains a frozen coloring if and only if `n = 3`. -/
theorem exists_isFrozenGCS_iff_eq_three {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    (∃ x, IsFrozenGCS N n x) ↔ n = 3 :=
  ⟨fun ⟨x, hfx⟩ ↦ by_contra fun hne ↦ not_isFrozenGCS_of_four_le hN (by omega) x hfx,
   fun h ↦ h ▸ exists_isFrozenGCS_three hN⟩

end NonexistenceAndSummary

end Papers.arxiv_2103_04414
