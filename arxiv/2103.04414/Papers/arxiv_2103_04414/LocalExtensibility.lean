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

public import Papers.arxiv_2103_04414.Preliminaries

/-!
# 2-Coloring Classification, 5-Color Extensibility, and Connected Gap Counterexamples

This module formalizes the `2`-coloring classification, `5`-color global extensibility of locally
admissible patterns, and the `3`- and `4`-color non-extensible locally admissible counterexamples
(including the connected `14`-vertex pattern surrounding the identity in $\mathrm{BS}(1, 2)$) from
Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated abelian
groups* (`arXiv:2103.04414v3`):

1. **`2`-coloring classification**: `gcsSubshift N 2 = ⊥` when `N` is even
   (`gcsSubshift_two_eq_bot_of_even`), and `Nat.card (gcsSubshift N 2) = 2` (hence nonempty) when
   `N` is odd (`natCard_gcsSubshift_two_of_odd`, `nonempty_gcsSubshift_two_of_odd`).
2. **`5`-color global extensibility**: for `2 ≤ N` and `5 ≤ n`, every locally admissible finite
   pattern for `gcsSubshift N n` is globally admissible
   (`globallyAdmissible_of_locallyAdmissible_five_le`).
3. **Obstructions for `n ∈ {3, 4}` and connected gap counterexample**: locally admissible patterns
   in `gcsSubshift N 3` and `gcsSubshift N 4` that are not globally admissible for every `2 ≤ N`
   (`exists_locallyAdmissible_not_globallyAdmissible_three`,
   `exists_locallyAdmissible_not_globallyAdmissible_four`), together with the exact connected
   `14`-vertex diagram witness in $\mathrm{BS}(1, 2)$
   (`exists_connected_locallyAdmissible_not_globallyAdmissible_four_bs_two`).

## Main declarations

* `Papers.arxiv_2103_04414.gcsSubshift_two_eq_bot_of_even`
* `Papers.arxiv_2103_04414.oddTwoColoring`, `Papers.arxiv_2103_04414.oddTwoColoring_mem`
* `Papers.arxiv_2103_04414.natCard_gcsSubshift_two_of_odd`
* `Papers.arxiv_2103_04414.nonempty_gcsSubshift_two_of_odd`
* `Papers.arxiv_2103_04414.globallyAdmissible_of_locallyAdmissible_five_le`
* `Papers.arxiv_2103_04414.exists_locallyAdmissible_not_globallyAdmissible_three`
* `Papers.arxiv_2103_04414.exists_locallyAdmissible_not_globallyAdmissible_four`
* `Papers.arxiv_2103_04414.exists_connected_locallyAdmissible_not_globallyAdmissible_four_bs_two`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Proposition 4.1 (`n = 2` part):
    `gcsSubshift_two_eq_bot_of_even`, `oddTwoColoring`, `natCard_gcsSubshift_two_of_odd`,
    `nonempty_gcsSubshift_two_of_odd`.
  - Proposition 4.2: `globallyAdmissible_of_locallyAdmissible_five_le`.
  - Section 4.1, Remark 2:
    `exists_locallyAdmissible_not_globallyAdmissible_three`,
    `exists_locallyAdmissible_not_globallyAdmissible_four`,
    `exists_connected_locallyAdmissible_not_globallyAdmissible_four_bs_two`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Set SymbolicDynamics.FullShift

/-! ### 1. `2`-Coloring Classification of `gcsSubshift N 2` -/

section TwoColorings

private lemma fin_two_eq_add_one_of_ne {c d : Fin 2} (h : c ≠ d) : d = c + 1 := by
  fin_cases c <;> fin_cases d <;> simp_all

private lemma gcs_two_a_pow {N : ℕ} {x : BaumslagSolitar 1 (N : ℤ) → Fin 2}
    (hx : x ∈ gcsSubshift N 2) (k : ℕ) :
    x ((a 1 (N : ℤ)) ^ k) = if Even k then x 1 else x 1 + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hne : x ((a 1 (N : ℤ)) ^ k) ≠ x ((a 1 (N : ℤ)) ^ k * a 1 (N : ℤ)) :=
      ((mem_gcsSubshift_iff N 2).mp hx _).1
    rw [fin_two_eq_add_one_of_ne hne, ih]
    simp only [Nat.even_add_one]
    split_ifs with hk
    · rfl
    · have h2 : ∀ c : Fin 2, c + 1 + 1 = c := fun c ↦ by fin_cases c <;> decide
      exact h2 (x 1)

/-- For every even `N : ℕ`, `gcsSubshift N 2` is empty (`⊥`). -/
theorem gcsSubshift_two_eq_bot_of_even {N : ℕ} (heven : Even N) :
    gcsSubshift N 2 = ⊥ := by
  rw [← MulSubshift.coe_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have haN : x ((a 1 (N : ℤ)) ^ N) = x 1 := by rw [gcs_two_a_pow hx N, ite_eq_left heven]
  have ht1 : x (t 1 (N : ℤ)) = x 1 + 1 := by
    have h := ((mem_gcsSubshift_iff N 2).mp hx 1).2
    rw [one_mul] at h
    exact fin_two_eq_add_one_of_ne h
  have haNt : x ((a 1 (N : ℤ)) ^ N * t 1 (N : ℤ)) = x 1 + 1 := by
    have h := ((mem_gcsSubshift_iff N 2).mp hx ((a 1 (N : ℤ)) ^ N)).2
    rw [haN] at h
    exact fin_two_eq_add_one_of_ne h
  have hrel : t 1 (N : ℤ) * a 1 (N : ℤ) = (a 1 (N : ℤ)) ^ N * t 1 (N : ℤ) := by
    simpa [zpow_natCast] using bs_t_mul_a N
  have hbad := ((mem_gcsSubshift_iff N 2).mp hx (t 1 (N : ℤ))).1
  rw [hrel, ht1, haNt] at hbad
  exact hbad rfl

private lemma eq_of_walk_gcs_two {N : ℕ} (hN : 1 ≤ N)
    {x y : BaumslagSolitar 1 (N : ℤ) → Fin 2} (hx : x ∈ gcsSubshift N 2)
    (hy : y ∈ gcsSubshift N 2) :
    ∀ {u v : BaumslagSolitar 1 (N : ℤ)}, (bsCayley N).Walk u v → x u = y u → x v = y v
  | _, _, .nil, h => h
  | _, _, .cons hadj q, h => by
    apply eq_of_walk_gcs_two hN hx hy q
    have h1 := (mem_gcsSubshift_iff_forall_adj hN 2).mp hx _ _ hadj
    have h2 := (mem_gcsSubshift_iff_forall_adj hN 2).mp hy _ _ hadj
    rw [fin_two_eq_add_one_of_ne h1, fin_two_eq_add_one_of_ne h2, h]

private def oddParityHom {N : ℕ} (hodd : Odd N) :
    BaumslagSolitar 1 (N : ℤ) →* Multiplicative (ZMod 2) :=
  lift (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) <| by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, mul_one,
      add_neg_cancel_comm]
    rcases hodd with ⟨r, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]

/-- The two proper `2`-colorings of `bsCayley N` for odd `N`, indexed by the color `c₀ : Fin 2` at
the identity element `1`. -/
def oddTwoColoring {N : ℕ} (hodd : Odd N) (c₀ : Fin 2) :
    BaumslagSolitar 1 (N : ℤ) → Fin 2 :=
  fun g ↦ c₀ + ⟨(Multiplicative.toAdd (oddParityHom hodd g)).val, ZMod.val_lt _⟩

/-- At the identity `1`, `oddTwoColoring hodd c₀` takes color `c₀`. -/
@[simp]
theorem oddTwoColoring_one {N : ℕ} (hodd : Odd N) (c₀ : Fin 2) :
    oddTwoColoring hodd c₀ 1 = c₀ := by
  simp [oddTwoColoring, oddParityHom]

/-- For odd `N` and any `c₀ : Fin 2`, `oddTwoColoring hodd c₀` belongs to `gcsSubshift N 2`. -/
theorem oddTwoColoring_mem {N : ℕ} (hodd : Odd N) (c₀ : Fin 2) :
    oddTwoColoring hodd c₀ ∈ gcsSubshift N 2 := by
  rw [mem_gcsSubshift_iff]
  intro g
  have hstep : ∀ s : BaumslagSolitar 1 (N : ℤ),
      oddParityHom hodd s = Multiplicative.ofAdd 1 →
      oddTwoColoring hodd c₀ g ≠ oddTwoColoring hodd c₀ (g * s) := by
    intro s hs heq
    have hval := congrArg Fin.val (add_left_cancel heq)
    simp only [map_mul, hs, toAdd_mul, toAdd_ofAdd] at hval
    have hzeq := ZMod.val_injective 2 hval
    have h01 : (0 : ZMod 2) = 1 := by simp at hzeq
    exact zero_ne_one h01
  exact ⟨hstep _ (lift_a _ _ _), hstep _ (lift_t _ _ _)⟩

/-- For every odd `N : ℕ`, `gcsSubshift N 2` has exact cardinality `2` (and every element equals
`oddTwoColoring hodd (x 1)`). -/
theorem natCard_gcsSubshift_two_of_odd {N : ℕ} (hodd : Odd N) :
    Nat.card (gcsSubshift N 2) = 2 := by
  have hN1 : 1 ≤ N := by rcases hodd with ⟨r, rfl⟩; omega
  let e : (gcsSubshift N 2 : Type) ≃ Fin 2 :=
    { toFun := fun x ↦ x.1 1
      invFun := fun c₀ ↦ ⟨oddTwoColoring hodd c₀, oddTwoColoring_mem hodd c₀⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun g ↦ by
        obtain ⟨w⟩ := connected_bsCayley N 1 g
        exact eq_of_walk_gcs_two hN1 (oddTwoColoring_mem hodd (x.1 1)) x.2 w
          (oddTwoColoring_one hodd (x.1 1))
      right_inv := fun c₀ ↦ oddTwoColoring_one hodd c₀ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every odd `N : ℕ`, `gcsSubshift N 2` is nonempty. -/
theorem nonempty_gcsSubshift_two_of_odd {N : ℕ} (hodd : Odd N) :
    (gcsSubshift N 2 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 2)).Nonempty :=
  ⟨oddTwoColoring hodd 0, oddTwoColoring_mem hodd 0⟩

end TwoColorings

/-! ### 2. Global Extensibility for `5 ≤ n` and Obstructions for `n ∈ {3, 4}` -/

section FiveColorsAndObstructions

/-- For `2 ≤ N` and `5 ≤ n`, every locally admissible finite pattern for `gcsSubshift N n` is
globally admissible. -/
theorem globallyAdmissible_of_locallyAdmissible_five_le {N n : ℕ} (hN : 2 ≤ N) (hn : 5 ≤ n)
    {F : Finset (BaumslagSolitar 1 (N : ℤ))} {p : F → Fin n}
    (hp : IsLocallyAdmissibleGCS N n F p) :
    p ∈ admissibleBlocks (gcsSubshift N n : Set (BaumslagSolitar 1 (N : ℤ) → Fin n)) F := by
  classical
  have : NeZero n := ⟨by omega⟩
  let p₀ : BaumslagSolitar 1 (N : ℤ) → Fin n := fun g ↦ if hg : g ∈ F then p ⟨g, hg⟩ else 0
  have hp₀ : ∀ u ∈ F, ∀ v ∈ F, (bsCayley N).Adj u v → p₀ u ≠ p₀ v := fun u hu v hv huv ↦ by
    simpa [p₀, hu, hv] using (isLocallyAdmissibleGCS_iff N n).mp hp ⟨u, hu⟩ ⟨v, hv⟩ huv
  obtain ⟨c, hc⟩ := SimpleGraph.exists_coloring_extend_of_degree_le (G := bsCayley N) (Δ := 4)
    (fun u ↦ (degree_bsCayley hN u).le) (by omega) F p₀ hp₀
  refine mem_admissibleBlocks_iff.mpr
    ⟨c, (mem_gcsSubshift_iff_forall_adj (by omega) n).mpr fun _ _ huv ↦ c.valid huv, ?_⟩
  funext u
  simpa [p₀, u.2] using hc u.1 u.2

private lemma bs_not_adj_among_neighbors {N : ℕ} (hN : 2 ≤ N) :
    let ga := a 1 (N : ℤ)
    let gb := t 1 (N : ℤ)
    ¬ (bsCayley N).Adj ga ga⁻¹ ∧ ¬ (bsCayley N).Adj ga gb ∧ ¬ (bsCayley N).Adj ga gb⁻¹ ∧
      ¬ (bsCayley N).Adj ga⁻¹ gb ∧ ¬ (bsCayley N).Adj ga⁻¹ gb⁻¹ ∧ ¬ (bsCayley N).Adj gb gb⁻¹ := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have ha1 := a_ne_one_of_ne_zero hN0
  have hlev {x y : BaumslagSolitar 1 (N : ℤ)} (h : x = y) :
      Multiplicative.toAdd (exponentHom 1 (N : ℤ) x) =
        Multiplicative.toAdd (exponentHom 1 (N : ℤ) y) :=
    congrArg (fun z ↦ Multiplicative.toAdd (exponentHom 1 (N : ℤ) z)) h
  have h1 : ¬ (bsCayley N).Adj (a 1 (N : ℤ)) (a 1 (N : ℤ))⁻¹ := by
    rw [bsCayley_adj_iff_signed (by omega)]
    rintro (h | h | h | h)
    · have hp : (a 1 (N : ℤ)) ^ (-1 : ℤ) = (a 1 (N : ℤ)) ^ (2 : ℤ) := by
        rw [zpow_neg_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]
        exact h
      have := injective_a_zpow hN0 hp
      omega
    · have := injective_a_zpow hN0 (show (a 1 (N : ℤ)) ^ (-1 : ℤ) = (a 1 (N : ℤ)) ^ (0 : ℤ) by
        simpa using h)
      omega
    · have := hlev h
      simp at this
    · have := hlev h
      simp at this
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [bsCayley_adj_iff_signed (by omega)] <;>
    rintro (h | h | h | h) <;>
    first | (have := hlev h; simp at this; done) | exact ha1 (by simpa using h.symm)

/-- For `2 ≤ N`, there exists a locally admissible pattern on `{a, a⁻¹, t}` in `gcsSubshift N 3`
that is not globally admissible. -/
theorem exists_locallyAdmissible_not_globallyAdmissible_three {N : ℕ} (hN : 2 ≤ N) :
    ∃ (F : Finset (BaumslagSolitar 1 (N : ℤ))) (p : F → Fin 3),
      IsLocallyAdmissibleGCS N 3 F p ∧
        p ∉ admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3)) F := by
  classical
  have hdist := bs_generators_pairwise_distinct hN
  have hnadj := bs_not_adj_among_neighbors hN
  dsimp only at hdist hnadj
  rcases hdist with ⟨_, _, ha_inv, _, hab, _, ha_inv_b, _⟩
  rcases hnadj with ⟨h1, h2, _, h4, _, _⟩
  let F : Finset (BaumslagSolitar 1 (N : ℤ)) := {a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ)}
  let p : F → Fin 3 := fun u ↦
    if u.1 = a 1 (N : ℤ) then 0 else if u.1 = (a 1 (N : ℤ))⁻¹ then 1 else 2
  refine ⟨F, p, (isLocallyAdmissibleGCS_iff N 3).mpr fun u v huv ↦ ?_, fun hglob ↦ ?_⟩
  · have hu := u.2
    have hv := v.2
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv <;>
      first
      | exact ((bsCayley N).irrefl huv).elim | exact (h1 huv).elim | exact (h1 huv.symm).elim
      | exact (h2 huv).elim | exact (h2 huv.symm).elim | exact (h4 huv).elim
      | exact (h4 huv.symm).elim
  · rcases mem_admissibleBlocks_iff.mp hglob with ⟨x, hx, hxp⟩
    have hxadj := (mem_gcsSubshift_iff_forall_adj (by omega) 3).mp hx
    have hxa : x (a 1 (N : ℤ)) = 0 := by simpa [p] using congrFun hxp ⟨a 1 (N : ℤ), by simp [F]⟩
    have hxai : x (a 1 (N : ℤ))⁻¹ = 1 := by
      simpa [p, ha_inv.symm] using congrFun hxp ⟨(a 1 (N : ℤ))⁻¹, by simp [F]⟩
    have hxt : x (t 1 (N : ℤ)) = 2 := by
      simpa [p, hab.symm, ha_inv_b.symm] using congrFun hxp ⟨t 1 (N : ℤ), by simp [F]⟩
    have hne : ∀ (g : BaumslagSolitar 1 (N : ℤ)) (c : Fin 3),
        (bsCayley N).Adj 1 g → x g = c → (x 1).val ≠ c.val := fun g c hadj hxc hv ↦
      hxadj 1 g hadj ((Fin.ext hv).trans hxc.symm)
    have hadj1 (s : BaumslagSolitar 1 (N : ℤ))
        (hs : s = a 1 (N : ℤ) ∨ s = (a 1 (N : ℤ))⁻¹ ∨ s = t 1 (N : ℤ) ∨ s = (t 1 (N : ℤ))⁻¹) :
        (bsCayley N).Adj 1 s := by
      rw [bsCayley_adj_iff_signed (by omega)]
      simpa [one_mul] using hs
    have h0' := hne _ 0 (hadj1 _ (Or.inl rfl)) hxa
    have h1' := hne _ 1 (hadj1 _ (Or.inr (Or.inl rfl))) hxai
    have h2' := hne _ 2 (hadj1 _ (Or.inr (Or.inr (Or.inl rfl)))) hxt
    have := (x 1).isLt
    omega

/-- For `2 ≤ N`, there exists a locally admissible pattern on `{a, a⁻¹, t, t⁻¹}` in
`gcsSubshift N 4` that is not globally admissible. -/
theorem exists_locallyAdmissible_not_globallyAdmissible_four {N : ℕ} (hN : 2 ≤ N) :
    ∃ (F : Finset (BaumslagSolitar 1 (N : ℤ))) (p : F → Fin 4),
      IsLocallyAdmissibleGCS N 4 F p ∧
        p ∉ admissibleBlocks (gcsSubshift N 4 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 4)) F := by
  classical
  have hdist := bs_generators_pairwise_distinct hN
  have hnadj := bs_not_adj_among_neighbors hN
  dsimp only at hdist hnadj
  rcases hdist with ⟨_, _, ha_inv, hb_inv, hab, hab_inv, ha_inv_b, ha_inv_b_inv⟩
  rcases hnadj with ⟨h1, h2, h3, h4, h5, h6⟩
  let F : Finset (BaumslagSolitar 1 (N : ℤ)) :=
    {a 1 (N : ℤ), (a 1 (N : ℤ))⁻¹, t 1 (N : ℤ), (t 1 (N : ℤ))⁻¹}
  let p : F → Fin 4 := fun u ↦
    if u.1 = a 1 (N : ℤ) then 0 else if u.1 = (a 1 (N : ℤ))⁻¹ then 1
    else if u.1 = t 1 (N : ℤ) then 2 else 3
  refine ⟨F, p, (isLocallyAdmissibleGCS_iff N 4).mpr fun u v huv ↦ ?_, fun hglob ↦ ?_⟩
  · have hu := u.2
    have hv := v.2
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;> rw [hu, hv] at huv <;>
      first
      | exact ((bsCayley N).irrefl huv).elim | exact (h1 huv).elim | exact (h1 huv.symm).elim
      | exact (h2 huv).elim | exact (h2 huv.symm).elim | exact (h3 huv).elim
      | exact (h3 huv.symm).elim | exact (h4 huv).elim | exact (h4 huv.symm).elim
      | exact (h5 huv).elim | exact (h5 huv.symm).elim | exact (h6 huv).elim
      | exact (h6 huv.symm).elim
  · rcases mem_admissibleBlocks_iff.mp hglob with ⟨x, hx, hxp⟩
    have hxadj := (mem_gcsSubshift_iff_forall_adj (by omega) 4).mp hx
    have hxa : x (a 1 (N : ℤ)) = 0 := by simpa [p] using congrFun hxp ⟨a 1 (N : ℤ), by simp [F]⟩
    have hxai : x (a 1 (N : ℤ))⁻¹ = 1 := by
      simpa [p, ha_inv.symm] using congrFun hxp ⟨(a 1 (N : ℤ))⁻¹, by simp [F]⟩
    have hxt : x (t 1 (N : ℤ)) = 2 := by
      simpa [p, hab.symm, ha_inv_b.symm] using congrFun hxp ⟨t 1 (N : ℤ), by simp [F]⟩
    have hxti : x (t 1 (N : ℤ))⁻¹ = 3 := by
      simpa [p, hab_inv.symm, ha_inv_b_inv.symm, hb_inv.symm] using
        congrFun hxp ⟨(t 1 (N : ℤ))⁻¹, by simp [F]⟩
    have hne : ∀ (g : BaumslagSolitar 1 (N : ℤ)) (c : Fin 4),
        (bsCayley N).Adj 1 g → x g = c → (x 1).val ≠ c.val := fun g c hadj hxc hv ↦
      hxadj 1 g hadj ((Fin.ext hv).trans hxc.symm)
    have hadj1 (s : BaumslagSolitar 1 (N : ℤ))
        (hs : s = a 1 (N : ℤ) ∨ s = (a 1 (N : ℤ))⁻¹ ∨ s = t 1 (N : ℤ) ∨ s = (t 1 (N : ℤ))⁻¹) :
        (bsCayley N).Adj 1 s := by
      rw [bsCayley_adj_iff_signed (by omega)]
      simpa [one_mul] using hs
    have h0' := hne _ 0 (hadj1 _ (Or.inl rfl)) hxa
    have h1' := hne _ 1 (hadj1 _ (Or.inr (Or.inl rfl))) hxai
    have h2' := hne _ 2 (hadj1 _ (Or.inr (Or.inr (Or.inl rfl)))) hxt
    have h3' := hne _ 3 (hadj1 _ (Or.inr (Or.inr (Or.inr rfl)))) hxti
    have := (x 1).isLt
    omega

/-! ### 3. Connected 14-Vertex Gap Counterexample in $\mathrm{BS}(1, 2)$ -/

private noncomputable def bsTwoGrid1 (q : ℤ × ℤ) : BaumslagSolitar 1 2 :=
  (t 1 2)⁻¹ * (a 1 2) ^ q.1 * (t 1 2) ^ (q.2 + 1)

private lemma bsTwoGrid1_injective : Function.Injective bsTwoGrid1 := by
  intro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
  have hlev := congrArg (fun x ↦ Multiplicative.toAdd (exponentHom 1 2 x)) h
  simp only [bsTwoGrid1, map_mul, map_inv, map_zpow, exponentHom_t, exponentHom_a, one_zpow,
    mul_one, toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id] at hlev
  have hl : l₁ = l₂ := by omega
  subst hl
  exact Prod.ext (injective_a_zpow (by decide) (mul_left_cancel (mul_right_cancel h))) rfl

private lemma bsTwoGrid1_mul_t (k l : ℤ) :
    bsTwoGrid1 (k, l) * t 1 2 = bsTwoGrid1 (k, l + 1) := by
  simp only [bsTwoGrid1, zpow_add, zpow_one, mul_assoc]

private lemma bsTwoGrid1_mul_a (k l : ℤ) (hl : -1 ≤ l) :
    bsTwoGrid1 (k, l) * a 1 2 = bsTwoGrid1 (k + (2 : ℤ) ^ (l + 1).toNat, l) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l + 1 by omega)
  rw [show (l + 1).toNat = m by omega]
  simp only [bsTwoGrid1, hm, zpow_natCast]
  calc (t 1 2)⁻¹ * (a 1 2) ^ k * (t 1 2) ^ m * a 1 2
      = (t 1 2)⁻¹ * (a 1 2) ^ k * ((t 1 2) ^ m * a 1 2) := by simp only [mul_assoc]
    _ = (t 1 2)⁻¹ * ((a 1 2) ^ k * (a 1 2) ^ ((2 : ℤ) ^ m)) * (t 1 2) ^ m := by
          rw [show (a 1 2) = a 1 (2 : ℕ) from rfl, show (t 1 2) = t 1 (2 : ℕ) from rfl,
            bs_t_pow_mul_a 2 m]
          simp only [Nat.cast_ofNat, mul_assoc]
    _ = (t 1 2)⁻¹ * (a 1 2) ^ (k + (2 : ℤ) ^ m) * (t 1 2) ^ m := by rw [← zpow_add]

private def figFourCoords : Finset (ℤ × ℤ) :=
  {(-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1),
    (-4, 0), (-2, 0), (2, 0), (-4, 1), (-2, 1), (0, 1), (2, 1)}

private def figFourColor : ℤ × ℤ → Fin 4
  | (-4, -1) => 0
  | (-3, -1) => 2
  | (-2, -1) => 3
  | (-1, -1) => 1
  | (0, -1) => 2
  | (1, -1) => 3
  | (2, -1) => 0
  | (-4, 0) => 1
  | (-2, 0) => 0
  | (2, 0) => 1
  | (-4, 1) => 2
  | (-2, 1) => 3
  | (0, 1) => 3
  | (2, 1) => 0
  | _ => 0

private lemma figFourCoords_valid :
    ∀ q ∈ figFourCoords, -1 ≤ q.2 ∧
      ((q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) ∈ figFourCoords →
        figFourColor q ≠ figFourColor (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2)) ∧
      ((q.1, q.2 + 1) ∈ figFourCoords →
        figFourColor q ≠ figFourColor (q.1, q.2 + 1)) := by
  decide

/-- Exact formalization of the `14`-vertex connected gap diagram in $\mathrm{BS}(1, 2)$: there
exists a `14`-element subset `F` whose induced subgraph in `bsCayley 2` is connected and a locally
admissible `4`-coloring `p : F → Fin 4` that cannot be extended to any configuration in
`gcsSubshift 2 4`. -/
theorem exists_connected_locallyAdmissible_not_globallyAdmissible_four_bs_two :
    ∃ (F : Finset (BaumslagSolitar 1 (2 : ℕ))) (p : F → Fin 4),
      F.card = 14 ∧
        ((bsCayley 2).induce (F : Set (BaumslagSolitar 1 (2 : ℕ)))).Connected ∧
        IsLocallyAdmissibleGCS 2 4 F p ∧
        p ∉ admissibleBlocks (gcsSubshift 2 4 : Set (BaumslagSolitar 1 (2 : ℕ) → Fin 4)) F := by
  classical
  let emb : (ℤ × ℤ) ↪ BaumslagSolitar 1 (2 : ℕ) := ⟨bsTwoGrid1, bsTwoGrid1_injective⟩
  let F : Finset (BaumslagSolitar 1 (2 : ℕ)) := figFourCoords.map emb
  have hcard : F.card = 14 := by
    rw [Finset.card_map]
    decide
  let invCoord (u : F) : ℤ × ℤ := (Finset.mem_map.mp u.2).choose
  have hinv_mem (u : F) : invCoord u ∈ figFourCoords := (Finset.mem_map.mp u.2).choose_spec.1
  have hinv_eq (u : F) : bsTwoGrid1 (invCoord u) = u.1 := (Finset.mem_map.mp u.2).choose_spec.2
  have hinv_emb (q : ℤ × ℤ) (hq : q ∈ figFourCoords) :
      invCoord ⟨bsTwoGrid1 q, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩ = q :=
    bsTwoGrid1_injective (hinv_eq ⟨bsTwoGrid1 q, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩)
  let p : F → Fin 4 := fun u ↦ figFourColor (invCoord u)
  have hp_loc : IsLocallyAdmissibleGCS 2 4 F p := by
    rw [isLocallyAdmissibleGCS_iff_gens (by decide)]
    intro u hu s hs hus
    let uF : F := ⟨u, hu⟩
    let q := invCoord uF
    have hq : q ∈ figFourCoords := hinv_mem uF
    have hqu : bsTwoGrid1 q = u := hinv_eq uF
    have hval := figFourCoords_valid q hq
    rcases (mem_bsGenSet_iff 2).mp hs with rfl | rfl
    · have hmul : u * a 1 2 = bsTwoGrid1 (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) := by
        rw [← hqu]
        exact bsTwoGrid1_mul_a q.1 q.2 hval.1
      have hmem' : (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) ∈ figFourCoords := by
        rcases Finset.mem_map.mp hus with ⟨q', hq', hq'eq⟩
        rwa [← bsTwoGrid1_injective (hq'eq.trans hmul)]
      have hus_eq : invCoord ⟨u * a 1 2, hus⟩ = (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) :=
        bsTwoGrid1_injective ((hinv_eq ⟨u * a 1 2, hus⟩).trans hmul)
      dsimp only [p]
      rw [hus_eq]
      exact hval.2.1 hmem'
    · have hmul : u * t 1 2 = bsTwoGrid1 (q.1, q.2 + 1) := by
        rw [← hqu]
        exact bsTwoGrid1_mul_t q.1 q.2
      have hmem' : (q.1, q.2 + 1) ∈ figFourCoords := by
        rcases Finset.mem_map.mp hus with ⟨q', hq', hq'eq⟩
        rwa [← bsTwoGrid1_injective (hq'eq.trans hmul)]
      have hus_eq : invCoord ⟨u * t 1 2, hus⟩ = (q.1, q.2 + 1) :=
        bsTwoGrid1_injective ((hinv_eq ⟨u * t 1 2, hus⟩).trans hmul)
      dsimp only [p]
      rw [hus_eq]
      exact hval.2.2 hmem'
  have hconn : ((bsCayley 2).induce (F : Set (BaumslagSolitar 1 (2 : ℕ)))).Connected := by
    let mkV (q : ℤ × ℤ) (hq : q ∈ figFourCoords) : (F : Set (BaumslagSolitar 1 (2 : ℕ))) :=
      ⟨bsTwoGrid1 q, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨q, hq, rfl⟩)⟩
    have hadj_a (q : ℤ × ℤ) (hq : q ∈ figFourCoords)
        (hq' : (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) ∈ figFourCoords) :
        ((bsCayley 2).induce (F : Set (BaumslagSolitar 1 (2 : ℕ)))).Reachable
          (mkV q hq) (mkV (q.1 + (2 : ℤ) ^ (q.2 + 1).toNat, q.2) hq') :=
      SimpleGraph.Adj.reachable <| (bsCayley_adj_iff_signed (N := 2) (by decide) _ _).mpr
        (Or.inl (bsTwoGrid1_mul_a q.1 q.2 (figFourCoords_valid q hq).1).symm)
    have hadj_t (q : ℤ × ℤ) (hq : q ∈ figFourCoords) (hq' : (q.1, q.2 + 1) ∈ figFourCoords) :
        ((bsCayley 2).induce (F : Set (BaumslagSolitar 1 (2 : ℕ)))).Reachable
          (mkV q hq) (mkV (q.1, q.2 + 1) hq') :=
      SimpleGraph.Adj.reachable <| (bsCayley_adj_iff_signed (N := 2) (by decide) _ _).mpr
        (Or.inr (Or.inr (Or.inl (bsTwoGrid1_mul_t q.1 q.2).symm)))
    let base := mkV (-4, -1) (by decide)
    have hr1 : ((bsCayley 2).induce _).Reachable base (mkV (-3, -1) (by decide)) :=
      hadj_a (-4, -1) (by decide) (by decide)
    have hr2 : ((bsCayley 2).induce _).Reachable base (mkV (-2, -1) (by decide)) :=
      hr1.trans (hadj_a (-3, -1) (by decide) (by decide))
    have hr3 : ((bsCayley 2).induce _).Reachable base (mkV (-1, -1) (by decide)) :=
      hr2.trans (hadj_a (-2, -1) (by decide) (by decide))
    have hr4 : ((bsCayley 2).induce _).Reachable base (mkV (0, -1) (by decide)) :=
      hr3.trans (hadj_a (-1, -1) (by decide) (by decide))
    have hr5 : ((bsCayley 2).induce _).Reachable base (mkV (1, -1) (by decide)) :=
      hr4.trans (hadj_a (0, -1) (by decide) (by decide))
    have hr6 : ((bsCayley 2).induce _).Reachable base (mkV (2, -1) (by decide)) :=
      hr5.trans (hadj_a (1, -1) (by decide) (by decide))
    have hr7 : ((bsCayley 2).induce _).Reachable base (mkV (-4, 0) (by decide)) :=
      hadj_t (-4, -1) (by decide) (by decide)
    have hr8 : ((bsCayley 2).induce _).Reachable base (mkV (-2, 0) (by decide)) :=
      hr2.trans (hadj_t (-2, -1) (by decide) (by decide))
    have hr9 : ((bsCayley 2).induce _).Reachable base (mkV (2, 0) (by decide)) :=
      hr6.trans (hadj_t (2, -1) (by decide) (by decide))
    have hr10 : ((bsCayley 2).induce _).Reachable base (mkV (-4, 1) (by decide)) :=
      hr7.trans (hadj_t (-4, 0) (by decide) (by decide))
    have hr11 : ((bsCayley 2).induce _).Reachable base (mkV (-2, 1) (by decide)) :=
      hr8.trans (hadj_t (-2, 0) (by decide) (by decide))
    have hr12 : ((bsCayley 2).induce _).Reachable base (mkV (0, 1) (by decide)) :=
      hr10.trans (hadj_a (-4, 1) (by decide) (by decide))
    have hr13 : ((bsCayley 2).induce _).Reachable base (mkV (2, 1) (by decide)) :=
      hr9.trans (hadj_t (2, 0) (by decide) (by decide))
    have hall : ∀ v : (F : Set (BaumslagSolitar 1 (2 : ℕ))),
        ((bsCayley 2).induce _).Reachable base v := by
      rintro ⟨u, hu⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨q, hq, rfl⟩
      change ((bsCayley 2).induce _).Reachable base (mkV q hq)
      fin_cases hq
      · exact SimpleGraph.Reachable.refl base
      · exact hr1
      · exact hr2
      · exact hr3
      · exact hr4
      · exact hr5
      · exact hr6
      · exact hr7
      · exact hr8
      · exact hr9
      · exact hr10
      · exact hr11
      · exact hr12
      · exact hr13
    have : Nonempty ↥(F : Set (BaumslagSolitar 1 (2 : ℕ))) := ⟨base⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hall u).symm.trans (hall v)
  have hnot_glob :
      p ∉ admissibleBlocks (gcsSubshift 2 4 : Set (BaumslagSolitar 1 (2 : ℕ) → Fin 4)) F := by
    rintro hglob
    rcases mem_admissibleBlocks_iff.mp hglob with ⟨x, hx, hxp⟩
    have hxadj := (mem_gcsSubshift_iff_forall_adj (N := 2) (by decide) 4).mp hx
    have hval_at (q : ℤ × ℤ) (hq : q ∈ figFourCoords) :
        x (bsTwoGrid1 q) = figFourColor q := by
      have h := congrFun hxp ⟨bsTwoGrid1 q, Finset.mem_map.mpr ⟨q, hq, rfl⟩⟩
      simpa [p, hinv_emb q hq] using h
    have heq_ai : bsTwoGrid1 (-2, 0) = (a 1 2)⁻¹ := by
      have h1 : (t 1 2)⁻¹ * (a 1 2) ^ (2 : ℤ) * t 1 2 = a 1 2 := by
        simpa using conj_t_inv_a_zpow 1 (2 : ℤ)
      have h2 := congrArg (·⁻¹) h1
      simpa [bsTwoGrid1, mul_inv_rev, mul_assoc, zpow_neg] using h2
    have heq_a : bsTwoGrid1 (2, 0) = a 1 2 := by
      simpa [bsTwoGrid1] using conj_t_inv_a_zpow 1 (2 : ℤ)
    have heq_ti : bsTwoGrid1 (0, -1) = (t 1 2)⁻¹ := by simp [bsTwoGrid1]
    have heq_t : bsTwoGrid1 (0, 1) = t 1 2 := by
      simp [bsTwoGrid1, show (1 : ℤ) + 1 = (2 : ℕ) from rfl, sq, ← mul_assoc]
    have hx0 : x (a 1 2)⁻¹ = 0 := heq_ai ▸ hval_at (-2, 0) (by decide)
    have hx1 : x (a 1 2) = 1 := heq_a ▸ hval_at (2, 0) (by decide)
    have hx2 : x (t 1 2)⁻¹ = 2 := heq_ti ▸ hval_at (0, -1) (by decide)
    have hx3 : x (t 1 2) = 3 := heq_t ▸ hval_at (0, 1) (by decide)
    have hne : ∀ (g : BaumslagSolitar 1 (2 : ℕ)) (c : Fin 4),
        (bsCayley 2).Adj 1 g → x g = c → (x 1).val ≠ c.val := fun g c hadj hxc hv ↦
      hxadj 1 g hadj ((Fin.ext hv).trans hxc.symm)
    have hadj1 (s : BaumslagSolitar 1 (2 : ℕ))
        (hs : s = a 1 2 ∨ s = (a 1 2)⁻¹ ∨ s = t 1 2 ∨ s = (t 1 2)⁻¹) :
        (bsCayley 2).Adj 1 s := by
      rw [bsCayley_adj_iff_signed (by decide)]
      simpa [one_mul] using hs
    have h0' := hne _ 0 (hadj1 _ (Or.inr (Or.inl rfl))) hx0
    have h1' := hne _ 1 (hadj1 _ (Or.inl rfl)) hx1
    have h2' := hne _ 2 (hadj1 _ (Or.inr (Or.inr (Or.inr rfl)))) hx2
    have h3' := hne _ 3 (hadj1 _ (Or.inr (Or.inr (Or.inl rfl)))) hx3
    have := (x 1).isLt
    omega
  exact ⟨F, p, hcard, hconn, hp_loc, hnot_glob⟩

end FiveColorsAndObstructions

end Papers.arxiv_2103_04414
