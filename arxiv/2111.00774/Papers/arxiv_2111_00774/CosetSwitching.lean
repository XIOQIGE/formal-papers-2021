module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00774.TripleSubspace

/-!
# Section 3 (Part 2A): Cosets of $\mathcal{R}_i$ and General Coset-Switched Codes

This module develops the coset infrastructure for Section 3 (*Switching construction*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Cosets and shifted cosets of $\mathcal{R}_i$**:
   - `tripleCoset F m P_i x` ($\mathcal{R}_i + \mathbf{x}$) and `shiftedTripleCoset F m P_i x lam`
     ($\mathcal{R}_i + \mathbf{x} + \lambda \mathbf{e}_{P_i}$).
   - Inter-coset distance bound `three_le_hammingDist_shiftedTripleCoset_of_notMem`.
2. **General coset-switched codes**:
   - `IsCosetInvariantShift F m P_i Λ` and `cosetSwitchedCode F m P_i Λ`
     ($\{\mathbf{c} + \Lambda(\mathbf{c})\mathbf{e}_{P_i} \mid \mathbf{c} \in
     {RM}_q((q-1)m-2, m)\}$).
   - Exact parameters and quasi-perfectness: `ncard_cosetSwitchedCode` ($q^{q^m - m - 1}$),
     `hammingMinDist_cosetSwitchedCode` ($d = 3$), `coveringRadius_cosetSwitchedCode` ($\rho = 2$),
     and `isQuasiPerfectCode_cosetSwitchedCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

variable (F : Type*) [Field F] [Fintype F]

/-! ### 1. Cosets of $\mathcal{R}_i$ and Inter-Coset Distance Bound -/

/-- The coset translate $\mathcal{R}_i + \mathbf{x}$ of `tripleSubspace F m P_i` by a word `x`
(Section 3, p. 4). -/
def tripleCoset [DecidableEq F] (m : ℕ) (P_i : Fin m → F) (x : (Fin m → F) → F) :
    Set ((Fin m → F) → F) :=
  {y : (Fin m → F) → F | y - x ∈ tripleSubspace F m P_i}

/-- Definitional expansion of `tripleCoset`. -/
theorem tripleCoset_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F) (x : (Fin m → F) → F) :
    tripleCoset F m P_i x = {y : (Fin m → F) → F | y - x ∈ tripleSubspace F m P_i} := by
  rfl

@[simp]
theorem mem_tripleCoset_iff [DecidableEq F] {m : ℕ} {P_i : Fin m → F} {x y : (Fin m → F) → F} :
    y ∈ tripleCoset F m P_i x ↔ y - x ∈ tripleSubspace F m P_i :=
  Iff.rfl

/-- `tripleCoset F m P_i x` equals the additive translate
`{r + x | r ∈ tripleSubspace F m P_i}`. -/
theorem tripleCoset_eq_image [DecidableEq F] (m : ℕ) (P_i : Fin m → F) (x : (Fin m → F) → F) :
    tripleCoset F m P_i x =
      (fun r ↦ r + x) '' (tripleSubspace F m P_i : Set ((Fin m → F) → F)) := by
  ext y
  simp only [mem_tripleCoset_iff, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩, by rintro ⟨r, hr, rfl⟩; simpa using hr⟩

theorem self_mem_tripleCoset [DecidableEq F] (m : ℕ) (P_i : Fin m → F) (x : (Fin m → F) → F) :
    x ∈ tripleCoset F m P_i x := by
  simp

theorem tripleCoset_subset_rmCodimTwo [DecidableEq F] {m : ℕ} (P_i : Fin m → F)
    {x : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m) :
    tripleCoset F m P_i x ⊆ (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  intro y hy
  have hsub : y - x ∈ rmCodimTwo F m :=
    tripleSubspace_le_rmCodimTwo F m P_i ((mem_tripleCoset_iff F).mp hy)
  simpa using Submodule.add_mem _ hsub hx

/-- The cardinality of any coset $\mathcal{R}_i + \mathbf{x}$ is $q^{q^m - [m]_q - 1}$. -/
@[simp]
theorem ncard_tripleCoset [DecidableEq F] (m : ℕ) (P_i : Fin m → F) (x : (Fin m → F) → F) :
    (tripleCoset F m P_i x).ncard =
      Fintype.card F ^ (Fintype.card F ^ m - QAnalogue.qInt (Fintype.card F) m - 1) := by
  rw [tripleCoset_eq_image, Set.ncard_image_of_injective _ (add_left_injective x),
    ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card, finrank_tripleSubspace]

/-- The shifted coset translate $\mathcal{R}_i + \mathbf{x} + \lambda \mathbf{e}_{P_i}$
(Section 3, p. 4). -/
def shiftedTripleCoset [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) : Set ((Fin m → F) → F) :=
  {y : (Fin m → F) → F |
    y - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ tripleCoset F m P_i x}

/-- Definitional expansion of `shiftedTripleCoset`. -/
theorem shiftedTripleCoset_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) :
    shiftedTripleCoset F m P_i x lam =
      {y : (Fin m → F) → F |
        y - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈ tripleCoset F m P_i x} := by
  rfl

@[simp]
theorem mem_shiftedTripleCoset_iff [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {x y : (Fin m → F) → F} {lam : F} :
    y ∈ shiftedTripleCoset F m P_i x lam ↔
      y - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F) - x ∈ tripleSubspace F m P_i :=
  Iff.rfl

/-- `shiftedTripleCoset F m P_i x lam` equals the translate of `tripleCoset F m P_i x` by
`lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)`. -/
theorem shiftedTripleCoset_eq_image [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (x : (Fin m → F) → F) (lam : F) :
    shiftedTripleCoset F m P_i x lam =
      (fun y ↦ y + lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ''
        tripleCoset F m P_i x := by
  ext y
  simp only [shiftedTripleCoset_def, Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun h ↦ ⟨y - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F), h, sub_add_cancel y _⟩,
    by rintro ⟨z, hz, rfl⟩; simpa using hz⟩

/-- **Key inter-coset distance bound** (Section 3, proofs of Theorems 6 and 7, pp. 4–5): if
$\mathbf{y} \in \mathcal{R}_i + \mathbf{x}$ with $\mathbf{x} \in {RM}_q((q - 1)m - 2, m)$ and
$\mathbf{z} \in {RM}_q((q - 1)m - 2, m) \setminus (\mathcal{R}_i + \mathbf{x})$, then for any
scalar $\lambda \in F$,
$$d(\mathbf{y} + \lambda \mathbf{e}_{P_i}, \mathbf{z}) \ge 3.$$ -/
theorem three_le_hammingDist_shiftedTripleCoset_of_notMem [DecidableEq F] {m : ℕ}
    {P_i : Fin m → F} {x y z : (Fin m → F) → F} (hx : x ∈ rmCodimTwo F m)
    (hy : y ∈ tripleCoset F m P_i x) (hz_rm : z ∈ rmCodimTwo F m)
    (hz_not : z ∉ tripleCoset F m P_i x) (lam : F) :
    3 ≤ hammingDist (y + lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) z := by
  have hy_rm : y ∈ rmCodimTwo F m := tripleCoset_subset_rmCodimTwo F P_i hx hy
  let w : (Fin m → F) → F := z - y
  have hw_rm : w ∈ rmCodimTwo F m := Submodule.sub_mem _ hz_rm hy_rm
  have hw_not_R : w ∉ tripleSubspace F m P_i := by
    intro hwR
    apply hz_not
    rw [mem_tripleCoset_iff]
    have hdecomp : z - x = (z - y) + (y - x) := by abel
    rw [hdecomp]
    exact Submodule.add_mem _ hwR ((mem_tripleCoset_iff F).mp hy)
  have hw_ne0 : w ≠ 0 := fun h0 ↦ hw_not_R (h0 ▸ Submodule.zero_mem _)
  have hw_wt : 3 ≤ hammingNorm w := three_le_hammingNorm_of_mem_rmCodimTwo F hw_rm hw_ne0
  have hdist_eq : hammingDist (y + lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) z =
      hammingNorm (w - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) := by
    rw [hammingDist_eq_hammingNorm]
    congr 1
    dsimp [w]
    abel
  rw [hdist_eq]
  by_cases hlam0 : lam = 0
  · subst hlam0; simpa using hw_wt
  · by_cases hwPi : w P_i = lam
    · have hw_ne3 : hammingNorm w ≠ 3 := by
        intro h3
        apply hw_not_R
        refine mem_tripleSubspace_of_isTriple F ((isTriple_iff F).mpr ⟨hw_rm, h3⟩) ?_
        rw [hwPi]
        exact hlam0
      have hw_ge4 : 4 ≤ hammingNorm w := by omega
      have hsupp_eq :
          wordSupport (w - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) =
            (wordSupport w).erase P_i := by
        ext Q
        simp only [mem_wordSupport, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mem_erase]
        by_cases hQ : Q = P_i
        · subst hQ; simp [hwPi]
        · simp [hQ]
      have hPi_mem : P_i ∈ wordSupport w := by
        rw [mem_wordSupport, hwPi]; exact hlam0
      rw [← card_wordSupport, hsupp_eq, Finset.card_erase_of_mem hPi_mem, card_wordSupport]
      omega
    · have hsub : wordSupport w ⊆
          wordSupport (w - lam • (Pi.single P_i (1 : F) : (Fin m → F) → F)) := by
        intro Q hQ
        rw [mem_wordSupport] at hQ ⊢
        by_cases hQPi : Q = P_i
        · subst hQPi
          simp [sub_ne_zero.mpr hwPi]
        · simp [Pi.single_eq_of_ne hQPi, hQ]
      rw [← card_wordSupport] at hw_wt ⊢
      exact hw_wt.trans (Finset.card_le_card hsub)

/-! ### 2. General Coset-Switched Codes -/

/-- A function `Λ : ((Fin m → F) → F) → F` is *$\mathcal{R}_i$-coset invariant* on
`rmCodimTwo F m` if `Λ c₁ = Λ c₂` whenever `c₁ - c₂ ∈ tripleSubspace F m P_i`. -/
def IsCosetInvariantShift [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (Λ : ((Fin m → F) → F) → F) : Prop :=
  ∀ ⦃c₁ c₂⦄, c₁ ∈ rmCodimTwo F m → c₂ ∈ rmCodimTwo F m →
    c₁ - c₂ ∈ tripleSubspace F m P_i → Λ c₁ = Λ c₂

/-- Definitional expansion of `IsCosetInvariantShift`. -/
theorem isCosetInvariantShift_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (Λ : ((Fin m → F) → F) → F) :
    IsCosetInvariantShift F m P_i Λ ↔
      ∀ ⦃c₁ c₂⦄, c₁ ∈ rmCodimTwo F m → c₂ ∈ rmCodimTwo F m →
        c₁ - c₂ ∈ tripleSubspace F m P_i → Λ c₁ = Λ c₂ :=
  Iff.rfl

/-- The code `{c + Λ c • e_{P_i} | c ∈ RM_q((q - 1)m - 2, m)}` obtained by shifting each codeword
`c ∈ rmCodimTwo F m` along coordinate `P_i` by `Λ c`. -/
def cosetSwitchedCode [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (Λ : ((Fin m → F) → F) → F) : Set ((Fin m → F) → F) :=
  (fun c ↦ c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ''
    (rmCodimTwo F m : Set ((Fin m → F) → F))

/-- Definitional expansion of `cosetSwitchedCode`. -/
theorem cosetSwitchedCode_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F)
    (Λ : ((Fin m → F) → F) → F) :
    cosetSwitchedCode F m P_i Λ =
      (fun c ↦ c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ''
        (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  rfl

/-- Membership characterization for `cosetSwitchedCode`. -/
theorem mem_cosetSwitchedCode_iff [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} {y : (Fin m → F) → F} :
    y ∈ cosetSwitchedCode F m P_i Λ ↔
      ∃ c ∈ rmCodimTwo F m, c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) = y :=
  Iff.rfl

/-- Any two distinct codewords `c₁ ≠ c₂` in `rmCodimTwo F m` map under `c ↦ c + Λ c • e_{P_i}` to
words at Hamming distance at least `3`. -/
theorem three_le_hammingDist_cosetSwitchedCode [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ)
    {c₁ c₂ : (Fin m → F) → F} (hc₁ : c₁ ∈ rmCodimTwo F m) (hc₂ : c₂ ∈ rmCodimTwo F m)
    (hne : c₁ ≠ c₂) :
    3 ≤ hammingDist (c₁ + Λ c₁ • (Pi.single P_i (1 : F) : (Fin m → F) → F))
      (c₂ + Λ c₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) := by
  by_cases hcoset : c₁ - c₂ ∈ tripleSubspace F m P_i
  · have hΛeq : Λ c₁ = Λ c₂ := hΛ hc₁ hc₂ hcoset
    rw [hΛeq, hammingDist_eq_hammingNorm]
    have hsub :
        -(c₁ + Λ c₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) +
          (c₂ + Λ c₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) = c₂ - c₁ := by
      abel
    rw [hsub]
    exact three_le_hammingNorm_of_mem_rmCodimTwo F (Submodule.sub_mem _ hc₂ hc₁)
      (sub_ne_zero.mpr hne.symm)
  · have hc₂_not : c₂ ∉ tripleCoset F m P_i c₁ := by
      rw [mem_tripleCoset_iff]
      intro h
      apply hcoset
      simpa using Submodule.neg_mem _ h
    have hshift :
        hammingDist (c₁ + Λ c₁ • (Pi.single P_i (1 : F) : (Fin m → F) → F))
            (c₂ + Λ c₂ • (Pi.single P_i (1 : F) : (Fin m → F) → F)) =
          hammingDist (c₁ + (Λ c₁ - Λ c₂) • (Pi.single P_i (1 : F) : (Fin m → F) → F)) c₂ := by
      rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
      congr 1
      rw [sub_smul]
      abel
    rw [hshift]
    exact three_le_hammingDist_shiftedTripleCoset_of_notMem F hc₁
      (self_mem_tripleCoset F m P_i c₁) hc₂ hc₂_not (Λ c₁ - Λ c₂)

/-- The coset-shift map `c ↦ c + Λ c • e_{P_i}` is injective on `rmCodimTwo F m`. -/
theorem injOn_cosetShift [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ) :
    Set.InjOn (fun c ↦ c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F))
      (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  intro c₁ hc₁ c₂ hc₂ heq
  dsimp only at heq
  by_contra hne
  have h3 := three_le_hammingDist_cosetSwitchedCode F hΛ hc₁ hc₂ hne
  rw [heq, hammingDist_self] at h3
  omega

/-- The cardinality of `cosetSwitchedCode F m P_i Λ` is $q^{q^m - m - 1}$. -/
@[simp]
theorem ncard_cosetSwitchedCode [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ) :
    (cosetSwitchedCode F m P_i Λ).ncard =
      Fintype.card F ^ (Fintype.card F ^ m - m - 1) := by
  rw [cosetSwitchedCode_def, (injOn_cosetShift F hΛ).ncard_image, ncard_rmCodimTwo]

/-- The minimum distance of `cosetSwitchedCode F m P_i Λ` is `3` for $q \ge 3$ and $m \ge 1$. -/
@[simp]
theorem hammingMinDist_cosetSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ) :
    (cosetSwitchedCode F m P_i Λ).hammingMinDist = 3 := by
  obtain ⟨r, hr_mem, hr_trip, _⟩ := exists_isTriple_mem_tripleSubspace F hq hm P_i
  have hr_rm : r ∈ rmCodimTwo F m := ((isTriple_iff F).mp hr_trip).1
  have h0_rm : (0 : (Fin m → F) → F) ∈ rmCodimTwo F m := Submodule.zero_mem _
  have hΛr : Λ r = Λ 0 := hΛ hr_rm h0_rm (by simpa using hr_mem)
  let u₀ := (0 : (Fin m → F) → F) + Λ 0 • (Pi.single P_i (1 : F) : (Fin m → F) → F)
  let u₁ := r + Λ r • (Pi.single P_i (1 : F) : (Fin m → F) → F)
  have hu₀ : u₀ ∈ cosetSwitchedCode F m P_i Λ := (mem_cosetSwitchedCode_iff F).mpr ⟨0, h0_rm, rfl⟩
  have hu₁ : u₁ ∈ cosetSwitchedCode F m P_i Λ := (mem_cosetSwitchedCode_iff F).mpr ⟨r, hr_rm, rfl⟩
  have hdist01 : hammingDist u₀ u₁ = 3 := by
    rw [hammingDist_eq_hammingNorm]
    have hsub : -u₀ + u₁ = r := by dsimp [u₀, u₁]; rw [hΛr]; abel
    rw [hsub, ((isTriple_iff F).mp hr_trip).2]
  have hne01 : u₀ ≠ u₁ := by
    intro h; rw [h, hammingDist_self] at hdist01; omega
  have hnt : (cosetSwitchedCode F m P_i Λ).Nontrivial := ⟨u₀, hu₀, u₁, hu₁, hne01⟩
  refine le_antisymm ?_ ?_
  · rw [← hdist01]
    exact Set.hammingMinDist_le hu₀ hu₁ hne01
  · rw [Set.le_hammingMinDist_iff hnt]
    simp only [cosetSwitchedCode_def, Set.mem_image, SetLike.mem_coe]
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
    exact three_le_hammingDist_cosetSwitchedCode F hΛ hc₁ hc₂ hc_ne

omit [Field F] in
/-- Sphere-packing lower bound on covering radius: any code `C ⊆ (Fin m → F) → F` of cardinality
$q^{q^m - m - 1}$ with $q \ge 3$ and $m \ge 1$ has covering radius at least $2$. -/
theorem two_le_coveringRadius_of_ncard_eq [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) {C : Set ((Fin m → F) → F)}
    (hcard : C.ncard = Fintype.card F ^ (Fintype.card F ^ m - m - 1)) :
    2 ≤ coveringRadius C := by
  let q := Fintype.card F
  let n := q ^ m
  have hn_pos : 1 < n := by
    calc
      1 < 3 ^ 1 := by decide
      _ ≤ q ^ m := Nat.pow_le_pow_left hq m |> le_trans (Nat.pow_le_pow_right (by omega) hm)
  have hcard_pos : 0 < C.ncard := by
    rw [hcard]; exact Nat.pow_pos (by omega)
  have hne : C.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  by_contra hlt
  push Not at hlt
  have hle1 : coveringRadius C ≤ 1 := by omega
  have hcov := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hne hle1
  rw [Nat.card_coe_set_eq, hcard, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hcov
  have hvol : hammingBallVolume q n 1 = 1 + n * (q - 1) := by
    rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def,
      Nat.choose_one_right, pow_one]
  rw [hvol] at hcov
  have hvol_lt : 1 + n * (q - 1) < q ^ (m + 1) := by
    have hmul : n + n * (q - 1) = q ^ (m + 1) := by
      dsimp [n]
      rw [pow_succ]
      calc
        q ^ m + q ^ m * (q - 1) = q ^ m * (1 + (q - 1)) := by ring
        _ = q ^ m * q := by rw [Nat.add_sub_of_le (by omega)]
    omega
  have hpow_ge : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ q ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp; omega
    | succ k _ ih =>
      rw [pow_succ]
      calc
        k + 1 + 1 ≤ (k + 1) * 3 := by omega
        _ ≤ q ^ k * q := Nat.mul_le_mul ih hq
  have hm_le_n : m + 1 ≤ n := hpow_ge m hm
  have hpow_eq : q ^ (n - m - 1) * q ^ (m + 1) = q ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hstrict :
      q ^ (n - m - 1) * (1 + n * (q - 1)) < q ^ n := by
    rw [← hpow_eq]
    exact Nat.mul_lt_mul_of_pos_left hvol_lt (Nat.pow_pos (by omega))
  exact not_le_of_gt hstrict hcov

/-- Every word `y : (Fin m → F) → F` has Hamming distance at most `2` to
`cosetSwitchedCode F m P_i Λ`. -/
theorem hammingDistInf_cosetSwitchedCode_le_two [DecidableEq F] {m : ℕ} (P_i : Fin m → F)
    (Λ : ((Fin m → F) → F) → F) (y : (Fin m → F) → F) :
    hammingDistInf y (cosetSwitchedCode F m P_i Λ) ≤ 2 := by
  by_cases hsum0 : ∑ P : Fin m → F, y P = 0
  · by_cases hsumP : ∑ P : Fin m → F, y P • P = 0
    · have hy_rm : y ∈ rmCodimTwo F m := (mem_rmCodimTwo_iff F).mpr ⟨hsum0, hsumP⟩
      have hmem : y + Λ y • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈
          cosetSwitchedCode F m P_i Λ :=
        (mem_cosetSwitchedCode_iff F).mpr ⟨y, hy_rm, rfl⟩
      refine (hammingDistInf_le hmem).trans ?_
      rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, ← card_wordSupport]
      have hsub : wordSupport (Λ y • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ⊆ {P_i} := by
        intro Q hQ
        rw [mem_wordSupport] at hQ
        by_contra hne
        rw [Finset.mem_singleton] at hne
        exact hQ (by simp [Pi.single_eq_of_ne hne])
      exact (Finset.card_le_card hsub).trans (by simp)
    · obtain ⟨P_k, c, _, hc_rm, hyc⟩ :=
        exists_mem_rmCodimTwo_sub_eq_pair F hsum0 hsumP P_i one_ne_zero
      have hmem : c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈
          cosetSwitchedCode F m P_i Λ :=
        (mem_cosetSwitchedCode_iff F).mpr ⟨c, hc_rm, rfl⟩
      refine (hammingDistInf_le hmem).trans ?_
      rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
      have hdiff :
          y - (c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) =
            (1 - Λ c) • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
              (1 : F) • (Pi.single P_k (1 : F) : (Fin m → F) → F) := by
        calc
          y - (c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) =
              (y - c) - Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) := by abel
          _ = (1 : F) • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
                (1 : F) • (Pi.single P_k (1 : F) : (Fin m → F) → F) -
                Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) := by rw [hyc]
          _ = (1 - Λ c) • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
                (1 : F) • (Pi.single P_k (1 : F) : (Fin m → F) → F) := by
                rw [sub_smul]; abel
      rw [hdiff, ← card_wordSupport]
      have hsub :
          wordSupport ((1 - Λ c) • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
            (1 : F) • (Pi.single P_k (1 : F) : (Fin m → F) → F)) ⊆ {P_i, P_k} := by
        intro Q hQ
        rw [mem_wordSupport] at hQ
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hQ (by simp [hnot.1, hnot.2])
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hdist1 := hammingDistInf_rmCodimTwo_eq_one_of_sum_ne_zero F hsum0
    obtain ⟨c, hc_rm, hdist_yc⟩ :=
      exists_mem_hammingDist_eq_hammingDistInf y ⟨0, Submodule.zero_mem (rmCodimTwo F m)⟩
    have hmem : c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F) ∈
        cosetSwitchedCode F m P_i Λ :=
      (mem_cosetSwitchedCode_iff F).mpr ⟨c, hc_rm, rfl⟩
    refine (hammingDistInf_le hmem).trans ?_
    refine (hammingDist_triangle y c (c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F))).trans ?_
    rw [hdist_yc, hdist1]
    have hle1 : hammingDist c (c + Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ≤ 1 := by
      rw [hammingDist_eq_hammingNorm, neg_add_cancel_left, ← card_wordSupport]
      have hsub : wordSupport (Λ c • (Pi.single P_i (1 : F) : (Fin m → F) → F)) ⊆ {P_i} := by
        intro Q hQ
        rw [mem_wordSupport] at hQ
        by_contra hne
        rw [Finset.mem_singleton] at hne
        exact hQ (by simp [Pi.single_eq_of_ne hne])
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

/-- The covering radius of `cosetSwitchedCode F m P_i Λ` is `2` for $q \ge 3$ and $m \ge 1$. -/
@[simp]
theorem coveringRadius_cosetSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ) :
    coveringRadius (cosetSwitchedCode F m P_i Λ) = 2 := by
  classical
  have hne : (cosetSwitchedCode F m P_i Λ).Nonempty :=
    ⟨0 + Λ 0 • (Pi.single P_i (1 : F) : (Fin m → F) → F),
      (mem_cosetSwitchedCode_iff F).mpr ⟨0, Submodule.zero_mem _, rfl⟩⟩
  refine le_antisymm ?_ (two_le_coveringRadius_of_ncard_eq F hq hm (ncard_cosetSwitchedCode F hΛ))
  rw [coveringRadius_def, ite_eq_left hne]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact hammingDistInf_cosetSwitchedCode_le_two F P_i Λ y

/-- Every `cosetSwitchedCode F m P_i Λ` is a quasi-perfect code with parameters
$(q^m, q^{q^m - m - 1}, 3; 2)_q$ for $q \ge 3$ and $m \ge 1$. -/
theorem isQuasiPerfectCode_cosetSwitchedCode [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) {P_i : Fin m → F}
    {Λ : ((Fin m → F) → F) → F} (hΛ : IsCosetInvariantShift F m P_i Λ) :
    IsQuasiPerfectCode (cosetSwitchedCode F m P_i Λ) ∧
      HasCodeParameters F (cosetSwitchedCode F m P_i Λ)
        (Fintype.card F ^ m) (Fintype.card F ^ (Fintype.card F ^ m - m - 1)) 3 2 := by
  have hmin := hammingMinDist_cosetSwitchedCode F hq hm hΛ
  have hcov := coveringRadius_cosetSwitchedCode F hq hm hΛ
  have hcard := ncard_cosetSwitchedCode F hΛ
  refine ⟨?_, ⟨by simp, hcard, hmin, hcov⟩⟩
  rw [isQuasiPerfectCode_iff, hcov, packingRadius_def, hmin]

end Papers.arxiv_2111_00774

end
