module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10388.RightCanonicalPerms

/-!
# Counting Admissible Pinnacle Sets and Agreement of the Lattice-Path Bijection

Enumeration of admissible pinnacle sets `\mathcal{A}_n` on `Equiv.Perm (Fin n)` via the equality
`\mathcal{C}_n = \mathcal{I}_n` of right canonical and interleaved permutations, together with the
identity `φ = ψ` between the Davis–Nelson–Petersen–Tenner up-down lattice-path bijection `φ` and
the interleaving bijection `ψ`, under standard Lean axioms (re-exporting `InterleavedPerms` and
`RightCanonicalPerms`):

- Equality `\mathcal{C}_n = \mathcal{I}_n`
  (`Papers.arxiv_2105_10388.rightCanonicalPerms_eq_interleavedPerms`,
  `Papers.arxiv_2105_10388.isRightCanonicalPerm_iff_isInterleavedPerm`) and unconditional
  binomial-coefficient count `(admissiblePinnacleSets n).card = (n - 1).choose ((n - 1) / 2)` for
  every `n : ℕ` (`Papers.arxiv_2105_10388.card_admissiblePinnacleSets`).
- Up-down lattice-path heights (`Papers.arxiv_2105_10388.latticePathHeight`), the lattice-path
  map `φ` (`Papers.arxiv_2105_10388.phiSet`, `Papers.arxiv_2105_10388.phiMap`), the
  interleaving bijection `ψ` (`Papers.arxiv_2105_10388.psiMap`), and their agreement `φ = ψ`
  (`Papers.arxiv_2105_10388.phiSet_eq_psiMap`, `Papers.arxiv_2105_10388.phiMap_eq_psiMap`).
- Concrete `n = 9` benchmarks (`Papers.arxiv_2105_10388.perm124357698`,
  `Papers.arxiv_2105_10388.interleavedPerm_benchmark_nine`,
  `Papers.arxiv_2105_10388.rightCanonicalPerm_benchmark_nine`,
  `Papers.arxiv_2105_10388.phiSet_benchmark_nine`).

## Main declarations

- `Papers.arxiv_2105_10388.rightCanonicalPerms_eq_interleavedPerms`,
  `Papers.arxiv_2105_10388.isRightCanonicalPerm_iff_isInterleavedPerm`,
  `Papers.arxiv_2105_10388.card_admissiblePinnacleSets`.
- `Papers.arxiv_2105_10388.latticePathHeight`,
  `Papers.arxiv_2105_10388.phiSet`,
  `Papers.arxiv_2105_10388.psiMap`,
  `Papers.arxiv_2105_10388.phiSet_eq_psiMap`,
  `Papers.arxiv_2105_10388.phiMap`,
  `Papers.arxiv_2105_10388.phiMap_eq_psiMap`.
- `Papers.arxiv_2105_10388.perm124357698`,
  `Papers.arxiv_2105_10388.interleavedPerm_benchmark_nine`,
  `Papers.arxiv_2105_10388.rightCanonicalPerm_benchmark_nine`,
  `Papers.arxiv_2105_10388.phiSet_benchmark_nine`.

## Source correspondence

`main.tex`:
- Section 1 (``, lines 645–654) and Section 2 (lines 768–794):
  `rightCanonicalPerms_eq_interleavedPerms`, `isRightCanonicalPerm_iff_isInterleavedPerm`, and
  `card_admissiblePinnacleSets`.
- Section 2 (``, lines 796–877): `psiMap`, `latticePathHeight`, `phiSet`,
  `phiSet_eq_psiMap`, `phiMap`, `phiMap_eq_psiMap`, and `n = 9` benchmarks (``,
  lines 690–698; `C1`–`C3` table, lines 715–724; ``, lines 806–860).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_10388

section BijectionsAndMainTheorems

private lemma card_filter_lt_orderEmbOfFin_eq {F : Finset ℕ} (i : Fin F.card) :
    (F.filter (· < F.orderEmbOfFin rfl i)).card = i.val := by
  have himg : (Finset.Iio i).image (F.orderEmbOfFin rfl) =
      F.filter (· < F.orderEmbOfFin rfl i) := by
    ext x; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
    refine ⟨fun ⟨j, hji, hx⟩ ↦ hx ▸ ⟨Finset.orderEmbOfFin_mem F rfl j,
      (F.orderEmbOfFin rfl).lt_iff_lt.mpr hji⟩, fun ⟨hxF, hlt⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (F.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    exact ⟨j, (F.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (F.orderEmbOfFin rfl).injective, Fin.card_Iio]

private lemma card_filter_le_orderEmbOfFin_eq {F : Finset ℕ} (i : Fin F.card) :
    (F.filter (· ≤ F.orderEmbOfFin rfl i)).card = i.val + 1 := by
  have hins : F.filter (· ≤ F.orderEmbOfFin rfl i) =
      insert (F.orderEmbOfFin rfl i) (F.filter (· < F.orderEmbOfFin rfl i)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl (fun h ↦ Or.inr ⟨hx, h⟩),
      fun h ↦ h.elim (fun e ↦ ⟨e ▸ Finset.orderEmbOfFin_mem F rfl i, e.le⟩)
        fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
  rw [hins, Finset.card_insert_of_notMem (by simp), card_filter_lt_orderEmbOfFin_eq]

private lemma orderEmbOfFin_lt_iff_le_card_filter_lt {F : Finset ℕ} (i : Fin F.card) (z : ℕ) :
    F.orderEmbOfFin rfl i < z ↔ i.val + 1 ≤ (F.filter (· < z)).card := by
  refine ⟨fun hlt ↦ ?_, fun hcard ↦ by_contra fun hnot ↦ ?_⟩
  · have hsub : (Finset.Iic i).image (F.orderEmbOfFin rfl) ⊆ F.filter (· < z) := fun x hx ↦ by
      obtain ⟨j, hji, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem F rfl j,
        lt_of_le_of_lt ((F.orderEmbOfFin rfl).map_rel_iff.mpr (Finset.mem_Iic.mp hji)) hlt⟩
    simpa [Finset.card_image_of_injective _ (F.orderEmbOfFin rfl).injective] using
      Finset.card_le_card hsub
  · have hsub : F.filter (· < z) ⊆ (Finset.Iio i).image (F.orderEmbOfFin rfl) := fun x hx ↦ by
      obtain ⟨hxF, hxlt⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, rfl⟩ : x ∈ Set.range (F.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr
        ((F.orderEmbOfFin rfl).lt_iff_lt.mp (lt_of_lt_of_le hxlt (le_of_not_gt hnot))), rfl⟩
    have hle := (Finset.card_le_card hsub).trans_eq
      (by rw [Finset.card_image_of_injective _ (F.orderEmbOfFin rfl).injective, Fin.card_Iio])
    omega

private lemma card_sdiff_filter_lt {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    ((Finset.Icc 1 n \ A).filter (· < x)).card = (x - 1) - (A.filter (· < x)).card := by
  have heq : (Finset.Icc 1 n \ A).filter (· < x) = Finset.Icc 1 (x - 1) \ A.filter (· < x) := by
    ext y; by_cases hyA : y ∈ A <;> simp [hyA] <;> omega
  have hsub : A.filter (· < x) ⊆ Finset.Icc 1 (x - 1) := fun y hy ↦ by
    obtain ⟨hyA, _⟩ := Finset.mem_filter.mp hy
    have := (Finset.mem_Icc.mp (hA hyA)).1; rw [Finset.mem_Icc]; omega
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.card_Icc]; omega

/-- Height after `k` steps of the up-down lattice path associated with `A ⊆ [2, n]`, starting at
`0` for `k = 0` and stepping `-1` (`i ∈ A`) or `+1` (`i ∉ A`) for `i = 2, …, k + 1`. -/
def latticePathHeight (A : Finset ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => latticePathHeight A k + if k + 2 ∈ A then -1 else 1

@[simp, grind =] theorem latticePathHeight_zero (A : Finset ℕ) : latticePathHeight A 0 = 0 := rfl

@[simp, grind =] theorem latticePathHeight_succ (A : Finset ℕ) (k : ℕ) :
    latticePathHeight A (k + 1) = latticePathHeight A k + if k + 2 ∈ A then -1 else 1 := rfl

theorem latticePathHeight_def (A : Finset ℕ) (k : ℕ) :
    latticePathHeight A k = ∑ i ∈ Finset.Icc 2 (k + 1), if i ∈ A then (-1 : ℤ) else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [latticePathHeight_succ, ih, hIcc, Finset.sum_insert (by simp)]; omega

private lemma latticePathHeight_eq_sub_two_mul {A : Finset ℕ} (hA2 : ∀ x ∈ A, 2 ≤ x) (k : ℕ) :
    latticePathHeight A k = (k : ℤ) - 2 * ((A.filter (· ≤ k + 1)).card : ℤ) := by
  induction k with
  | zero =>
    simp [Finset.filter_eq_empty_iff.mpr fun x hx (_ : x ≤ 1) ↦ by have := hA2 x hx; omega]
  | succ k ih =>
    rw [latticePathHeight_succ, ih]
    by_cases hk2 : k + 2 ∈ A
    · have hfilt : A.filter (· ≤ k + 2) = insert (k + 2) (A.filter (· ≤ k + 1)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hx, _⟩ ↦ if hx2 : x = k + 2 then Or.inl hx2 else Or.inr ⟨hx, by omega⟩,
          fun h ↦ h.elim (fun e ↦ ⟨e ▸ hk2, by omega⟩) fun ⟨hx, _⟩ ↦ ⟨hx, by omega⟩⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp)]; simp only [hk2, ↓reduceIte]; omega
    · have hfilt : A.filter (· ≤ k + 2) = A.filter (· ≤ k + 1) := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, _⟩ ↦ ⟨hx, by have : x ≠ k + 2 := fun e ↦ hk2 (e ▸ hx); omega⟩,
          fun ⟨hx, _⟩ ↦ ⟨hx, by omega⟩⟩
      rw [hfilt]; simp only [hk2, ↓reduceIte]; omega

/-- The Davis–Nelson–Petersen–Tenner lattice-path subset `φ(A) ⊆ [2, n]`, consisting of step
indices `i ∈ [2, n]` where either `i ∉ A` ends strictly below the `x`-axis or `i ∈ A` ends weakly
above the `x`-axis. -/
def phiSet (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun i ↦
    (i ∉ A ∧ latticePathHeight A (i - 1) < 0) ∨ (i ∈ A ∧ 0 ≤ latticePathHeight A (i - 1))

theorem phiSet_def (n : ℕ) (A : Finset ℕ) :
    phiSet n A = (Finset.Icc 2 n).filter fun i ↦
      (i ∉ A ∧ latticePathHeight A (i - 1) < 0) ∨ (i ∈ A ∧ 0 ≤ latticePathHeight A (i - 1)) := rfl

@[simp, grind =] theorem mem_phiSet_iff {n : ℕ} {A : Finset ℕ} {i : ℕ} :
    i ∈ phiSet n A ↔ i ∈ Finset.Icc 2 n ∧
      ((i ∉ A ∧ latticePathHeight A (i - 1) < 0) ∨
        (i ∈ A ∧ 0 ≤ latticePathHeight A (i - 1))) := by simp [phiSet_def]

private lemma phiSet_eq_pinnacleSet_interleavedPerm {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 2 n) (hA_card : A.card = (n - 1) / 2) :
    phiSet n A = pinnacleSet (interleavedPerm hn A hA_sub hA_card) := by
  have hA_sub1 : A ⊆ Finset.Icc 1 n := hA_sub.trans (Finset.Icc_subset_Icc_left (by decide))
  set π := interleavedPerm hn A hA_sub hA_card
  obtain ⟨hnot_ge, hpeak_lt⟩ :=
    interleaved_peak_iff hn (Or.inr ⟨hn, A, hA_sub, hA_card, rfl⟩ : IsInterleavedPerm π)
  set Ac := Finset.Icc 1 n \ A
  have hAc_card : Ac.card = n - (n - 1) / 2 := by
    rw [Finset.card_sdiff_of_subset hA_sub1, Nat.card_Icc]; omega
  have hA2 : ∀ y ∈ A, 2 ≤ y := fun y hy ↦ (Finset.mem_Icc.mp (hA_sub hy)).1
  have hodd_val : ∀ (r : ℕ) (hr : r < (n - 1) / 2),
      (π ⟨2 * r + 1, by omega⟩).val + 1 = A.orderEmbOfFin rfl ⟨r, by omega⟩ := fun r hr ↦ by
    rw [val_interleavedPerm_odd hn A hA_sub hA_card ⟨2 * r + 1, by omega⟩
      ⟨by dsimp; omega, by dsimp; omega⟩]
    have hdiv : (2 * r + 1) / 2 = r := by omega
    simp [Finset.orderEmbOfFin_apply, hdiv]
  ext x
  by_cases hx_Icc : x ∈ Finset.Icc 2 n
  · obtain ⟨hx2, hxn⟩ := Finset.mem_Icc.mp hx_Icc
    rw [mem_phiSet_iff, and_iff_right hx_Icc, latticePathHeight_eq_sub_two_mul hA2 (x - 1),
      show x - 1 + 1 = x by omega]
    by_cases hxA : x ∈ A
    · simp only [hxA, not_true_eq_false, false_and, true_and, false_or]
      obtain ⟨k, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      have hk_lt : k.val < (n - 1) / 2 := by omega
      rw [card_filter_le_orderEmbOfFin_eq k]
      let j : Fin n := ⟨2 * k.val + 1, by omega⟩
      have hπj : (π j).val + 1 = A.orderEmbOfFin rfl k := hodd_val k.val hk_lt
      obtain ⟨_, hvR⟩ := val_interleavedPerm_compl hn A hA_sub hA_card
        ⟨j.val + 1, by dsimp [j]; omega⟩ (by dsimp [j]; omega)
      have hvR' : (π ⟨j.val + 1, by dsimp [j]; omega⟩).val + 1 =
          Ac.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩ := by
        rw [hvR]; congr 1; ext; dsimp [j]; split_ifs <;> omega
      rw [← hπj, hpeak_lt j (by dsimp [j]; omega), Fin.lt_def,
        ← Nat.add_lt_add_iff_right (k := 1), hvR', hπj, orderEmbOfFin_lt_iff_le_card_filter_lt,
        card_sdiff_filter_lt hA_sub1 (by omega) hxn, card_filter_lt_orderEmbOfFin_eq k]
      dsimp only; omega
    · simp only [hxA, not_false_eq_true, true_and, false_and, or_false]
      have hxAc : x ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxn⟩, hxA⟩
      obtain ⟨m, rfl⟩ : x ∈ Set.range (Ac.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      have hm_lt : m.val < n - (n - 1) / 2 := by omega
      have hm_pos : 1 ≤ m.val := by_contra fun hm0 ↦ by
        have h1Ac : 1 ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩,
          fun h1 ↦ by have := hA2 1 h1; omega⟩
        have hm0' : m = ⟨0, Finset.card_pos.mpr ⟨1, h1Ac⟩⟩ := Fin.ext (by dsimp; omega)
        have hle1 : Ac.orderEmbOfFin rfl m ≤ 1 := by
          rw [hm0', Finset.orderEmbOfFin_zero]; exact Finset.min'_le Ac 1 h1Ac
        omega
      have hAc_sdiff : Finset.Icc 1 n \ Ac = A := Finset.sdiff_sdiff_eq_self hA_sub1
      have hcardA_lt : (A.filter (· < Ac.orderEmbOfFin rfl m)).card =
          (Ac.orderEmbOfFin rfl m - 1) - m.val := by
        rw [← hAc_sdiff, card_sdiff_filter_lt Finset.sdiff_subset (by omega) hxn,
          card_filter_lt_orderEmbOfFin_eq m]
      have hm_le_xm1 : m.val ≤ Ac.orderEmbOfFin rfl m - 1 := by
        rw [← card_filter_lt_orderEmbOfFin_eq m]
        have hs : Ac.filter (· < Ac.orderEmbOfFin rfl m) ⊆
            Finset.Icc 1 (Ac.orderEmbOfFin rfl m - 1) := fun y hy ↦ by
          obtain ⟨hyAc, _⟩ := Finset.mem_filter.mp hy
          have := (Finset.mem_Icc.mp (Finset.sdiff_subset hyAc)).1; rw [Finset.mem_Icc]; omega
        simpa using Finset.card_le_card hs
      have hle_eq_lt : A.filter (· ≤ Ac.orderEmbOfFin rfl m) =
          A.filter (· < Ac.orderEmbOfFin rfl m) := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, lt_of_le_of_ne hle fun e ↦ hxA (e ▸ hy)⟩,
          fun ⟨hy, hlt⟩ ↦ ⟨hy, hlt.le⟩⟩
      rw [hle_eq_lt, hcardA_lt]
      by_cases hml : m.val < (n - 1) / 2
      · let j : Fin n := ⟨2 * m.val, by omega⟩
        obtain ⟨_, hvj⟩ := val_interleavedPerm_compl hn A hA_sub hA_card j (by dsimp [j]; omega)
        have hπj : (π j).val + 1 = Ac.orderEmbOfFin rfl m := by
          rw [hvj]; congr 1; ext; dsimp [j]; split_ifs <;> omega
        rw [← hπj, hpeak_lt j (by dsimp [j]; omega), Fin.lt_def,
          ← Nat.add_lt_add_iff_right (k := 1), hodd_val m.val hml, hπj,
          orderEmbOfFin_lt_iff_le_card_filter_lt, hcardA_lt]
        dsimp only; omega
      · have hxm_le : Ac.orderEmbOfFin rfl m ≤ 2 * m.val + 1 := by
          by_cases hm_eq : m.val = (n - 1) / 2 <;> [by_cases hev : n % 2 = 0; omega]
          · have hm1_lt : m.val + 1 < Ac.card := by omega
            have hlt_next : Ac.orderEmbOfFin rfl m < Ac.orderEmbOfFin rfl ⟨m.val + 1, hm1_lt⟩ :=
              (Ac.orderEmbOfFin rfl).lt_iff_lt.mpr (by rw [Fin.lt_def]; dsimp; omega)
            have hnext_le := (Finset.mem_Icc.mp
              (Finset.sdiff_subset (Finset.orderEmbOfFin_mem Ac rfl ⟨m.val + 1, hm1_lt⟩))).2
            omega
          · omega
        let j : Fin n := ⟨m.val + (n - 1) / 2, by omega⟩
        obtain ⟨_, hvj⟩ := val_interleavedPerm_compl hn A hA_sub hA_card j (by dsimp [j]; omega)
        have hπj : (π j).val + 1 = Ac.orderEmbOfFin rfl m := by
          rw [hvj]; congr 1; ext; dsimp [j]; split_ifs <;> omega
        exact iff_of_false (by omega) (hπj ▸ hnot_ge j (by dsimp [j]; omega))
  · exact iff_of_false (fun hm ↦ hx_Icc (mem_phiSet_iff.mp hm).1) fun hm ↦
      hx_Icc (((pinnacleSet_subset_Icc π).trans (Finset.Icc_subset_Icc_left (by decide))) hm)

private lemma phiSet_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (phiSet n) ((Finset.Icc 2 n).powersetCard ((n - 1) / 2)) := by
  intro A₁ hA₁ A₂ hA₂ hphi
  obtain ⟨hsub₁, hcard₁⟩ := Finset.mem_powersetCard.mp hA₁
  obtain ⟨hsub₂, hcard₂⟩ := Finset.mem_powersetCard.mp hA₂
  have htop : ∀ A : Finset ℕ, A ⊆ Finset.Icc 2 n → A.card = (n - 1) / 2 →
      latticePathHeight A (n - 1) = ((n - 1 : ℕ) : ℤ) - 2 * (((n - 1) / 2 : ℕ) : ℤ) :=
    fun A hs hc ↦ by
      rw [latticePathHeight_eq_sub_two_mul (fun x hx ↦ (Finset.mem_Icc.mp (hs hx)).1) (n - 1),
        show n - 1 + 1 = n by omega,
        Finset.filter_eq_self.mpr fun x hx ↦ (Finset.mem_Icc.mp (hs hx)).2, hc]
  have hrec : ∀ d ≤ n - 1,
      latticePathHeight A₁ (n - 1 - d) = latticePathHeight A₂ (n - 1 - d) ∧
        ∀ i ∈ Finset.Icc (n + 1 - d) n, (i ∈ A₁ ↔ i ∈ A₂) := fun d hd ↦ by
    induction d with
    | zero =>
      simp only [Nat.sub_zero, htop A₁ hsub₁ hcard₁, htop A₂ hsub₂ hcard₂, true_and]
      intro i hi; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; omega
    | succ d ih =>
      obtain ⟨hh, hmem⟩ := ih (by omega); set k := n - 1 - (d + 1)
      rw [show n - 1 - d = k + 1 by omega] at hh
      have hi_mem : k + 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq_phi := Finset.ext_iff.mp hphi (k + 2)
      rw [mem_phiSet_iff, mem_phiSet_iff, and_iff_right hi_mem, and_iff_right hi_mem,
        show k + 2 - 1 = k + 1 by omega, hh] at heq_phi
      have hi_iff : k + 2 ∈ A₁ ↔ k + 2 ∈ A₂ := by
        by_cases h0 : 0 ≤ latticePathHeight A₂ (k + 1)
        · have hneg : ¬ (latticePathHeight A₂ (k + 1) < 0) := not_lt.mpr h0
          simp only [h0, hneg, and_false, and_true, false_or] at heq_phi; exact heq_phi
        · have hlt : latticePathHeight A₂ (k + 1) < 0 := not_le.mp h0
          simp only [h0, hlt, and_false, and_true, or_false, not_iff_not] at heq_phi; exact heq_phi
      have hstep₁ := latticePathHeight_succ A₁ k; have hstep₂ := latticePathHeight_succ A₂ k
      have hite : (if k + 2 ∈ A₁ then (-1 : ℤ) else 1) = if k + 2 ∈ A₂ then -1 else 1 := by
        simp [hi_iff]
      refine ⟨by omega, fun i hi ↦ if hieq : i = k + 2 then hieq ▸ hi_iff else hmem i
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          (Finset.mem_Icc.mp hi).2⟩)⟩
  have hall := (hrec (n - 1) le_rfl).2
  rw [show n + 1 - (n - 1) = 2 by omega] at hall
  ext x; exact ⟨fun hx ↦ (hall x (hsub₁ hx)).mp hx, fun hx ↦ (hall x (hsub₂ hx)).mpr hx⟩

/-- For every `n : ℕ`, `\mathcal{C}_n = \mathcal{I}_n`. -/
theorem rightCanonicalPerms_eq_interleavedPerms (n : ℕ) :
    rightCanonicalPerms n = interleavedPerms n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext π; simp [isRightCanonicalPerm_def, isInterleavedPerm_def]
  · refine Finset.eq_of_subset_of_card_le (fun π hπ ↦ ?_) ?_
    · rw [mem_rightCanonicalPerms_iff, isRightCanonicalPerm_iff_of_one_le hn] at hπ
      rw [mem_interleavedPerms_iff, ← hπ]; exact isInterleavedPerm_rightCanonicalPerm hn _
    · rw [card_rightCanonicalPerms, card_interleavedPerms n,
        ← show ((Finset.Icc 2 n).powersetCard ((n - 1) / 2)).card =
          (n - 1).choose ((n - 1) / 2) by
          rw [Finset.card_powersetCard, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega],
        ← Finset.card_image_of_injOn (phiSet_injOn hn)]
      refine Finset.card_le_card fun S hS ↦ ?_
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
      rw [phiSet_eq_pinnacleSet_interleavedPerm hn (Finset.mem_powersetCard.mp hA).1
        (Finset.mem_powersetCard.mp hA).2]
      exact mem_admissiblePinnacleSets_iff.mpr ⟨_, rfl⟩

/-- A permutation `π : Equiv.Perm (Fin n)` is right canonical if and only if it is interleaved. -/
theorem isRightCanonicalPerm_iff_isInterleavedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsRightCanonicalPerm π ↔ IsInterleavedPerm π := by
  rw [← mem_rightCanonicalPerms_iff, rightCanonicalPerms_eq_interleavedPerms,
    mem_interleavedPerms_iff]

/-- For every `n : ℕ`, `|\mathcal{A}_n| = \binom{n - 1}{\lfloor (n - 1) / 2 \rfloor}`. -/
theorem card_admissiblePinnacleSets (n : ℕ) :
    (admissiblePinnacleSets n).card = (n - 1).choose ((n - 1) / 2) := by
  rw [← card_rightCanonicalPerms, rightCanonicalPerms_eq_interleavedPerms,
    card_interleavedPerms]

/-- The interleaving bijection `ψ` sending each `(n - 1) / 2`-element subset `A ⊆ [2, n]` (`1 ≤ n`)
to the pinnacle set of its interleaved permutation in `admissiblePinnacleSets n`. -/
def psiMap {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 2 n).powersetCard ((n - 1) / 2) ≃ admissiblePinnacleSets n :=
  (interleavedSubsetsEquiv hn).trans
    ((Equiv.subtypeEquivRight fun _ ↦ by rw [← rightCanonicalPerms_eq_interleavedPerms]).trans
      (admissiblePinnacleSetsEquivRightCanonicalPerms hn).symm)

theorem psiMap_def {n : ℕ} (hn : 1 ≤ n) (A : (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    (psiMap hn A).1 = pinnacleSet (interleavedPerm hn A.1 (Finset.mem_powersetCard.mp A.2).1
      (Finset.mem_powersetCard.mp A.2).2) := rfl

@[simp, grind =] theorem val_psiMap_apply {n : ℕ} (hn : 1 ≤ n)
    (A : (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    (psiMap hn A).1 = pinnacleSet (interleavedPerm hn A.1 (Finset.mem_powersetCard.mp A.2).1
      (Finset.mem_powersetCard.mp A.2).2) := rfl

@[simp, grind =] theorem val_psiMap_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (S : admissiblePinnacleSets n) :
    ((psiMap hn).symm S).1 = interleavedSubset (rightCanonicalPerm hn S.1 S.2) := rfl

/-- For every `A ∈ (Finset.Icc 2 n).powersetCard ((n - 1) / 2)` (`1 ≤ n`), `phiSet n A` coincides
with `(psiMap hn ⟨A, hA⟩).1`. -/
theorem phiSet_eq_psiMap {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ}
    (hA : A ∈ (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    phiSet n A = (psiMap hn ⟨A, hA⟩).1 :=
  phiSet_eq_pinnacleSet_interleavedPerm hn (Finset.mem_powersetCard.mp hA).1
    (Finset.mem_powersetCard.mp hA).2

/-- The Davis–Nelson–Petersen–Tenner lattice-path bijection `φ` between `(n - 1) / 2`-element
subsets of `[2, n]` and `admissiblePinnacleSets n` (`1 ≤ n`). -/
def phiMap {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 2 n).powersetCard ((n - 1) / 2) ≃ admissiblePinnacleSets n where
  toFun A := ⟨phiSet n A.1, by rw [phiSet_eq_psiMap hn A.2]; exact (psiMap hn A).2⟩
  invFun := (psiMap hn).symm
  left_inv A := by
    have heq : (⟨phiSet n A.1, by rw [phiSet_eq_psiMap hn A.2]; exact (psiMap hn A).2⟩ :
        admissiblePinnacleSets n) = psiMap hn A := Subtype.ext (phiSet_eq_psiMap hn A.2)
    exact (congrArg (psiMap hn).symm heq).trans ((psiMap hn).symm_apply_apply A)
  right_inv S := Subtype.ext <|
    (phiSet_eq_psiMap hn ((psiMap hn).symm S).2).trans
      (congrArg Subtype.val ((psiMap hn).apply_symm_apply S))

theorem phiMap_def {n : ℕ} (hn : 1 ≤ n) (A : (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    (phiMap hn A).1 = phiSet n A.1 := rfl

@[simp, grind =] theorem val_phiMap_apply {n : ℕ} (hn : 1 ≤ n)
    (A : (Finset.Icc 2 n).powersetCard ((n - 1) / 2)) :
    (phiMap hn A).1 = phiSet n A.1 := rfl

/-- The lattice-path bijection `φ` and the interleaving bijection `ψ` coincide on every `1 ≤ n`. -/
theorem phiMap_eq_psiMap {n : ℕ} (hn : 1 ≤ n) : phiMap hn = psiMap hn :=
  Equiv.ext fun A ↦ Subtype.ext (phiSet_eq_psiMap hn A.2)

end BijectionsAndMainTheorems

/-! ### Concrete benchmark witnesses -/

section BenchmarkWitnesses

/-- The benchmark permutation `π = 124357698` in `Equiv.Perm (Fin 9)` (0-based word
`[0, 1, 3, 2, 4, 6, 5, 8, 7]`). -/
def perm124357698 : Equiv.Perm (Fin 9) :=
  Equiv.Perm.ofWord [0, 1, 3, 2, 4, 6, 5, 8, 7] (by decide)

/-- For `n = 9` and `A = {2, 3, 7, 9}`, `interleavedPerm` has 1-based one-line word
`[1, 2, 4, 3, 5, 7, 6, 9, 8]`, coinciding with `perm124357698` and pinnacle set `{4, 7, 9}`. -/
theorem interleavedPerm_benchmark_nine :
    interleavedPerm (by decide : 1 ≤ 9) {2, 3, 7, 9} (by decide) (by decide) = perm124357698 ∧
      (interleavedPerm (by decide : 1 ≤ 9) {2, 3, 7, 9} (by decide) (by decide)).toWord.map
        (fun v ↦ v.val + 1) = [1, 2, 4, 3, 5, 7, 6, 9, 8] ∧
      pinnacleSet perm124357698 = {4, 7, 9} := by
  have heq : interleavedPerm (by decide : 1 ≤ 9) {2, 3, 7, 9} (by decide) (by decide) =
      perm124357698 :=
    interleavedPerm_eq_of_subset_eq (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨heq, ?_, by decide⟩; rw [heq]; decide

/-- For `n = 9` and `S = {4, 7, 9}`, the right-to-left suffixes match the 9-stage table
`[8], [9, 8], …, [1, 2, 4, 3, 5, 7, 6, 9, 8]` and `rightCanonicalPerm` produces `perm124357698`. -/
theorem rightCanonicalPerm_benchmark_nine :
    ∃ hS : ({4, 7, 9} : Finset ℕ) ∈ admissiblePinnacleSets 9,
      ((List.range 9).map fun k ↦ rightCanonicalSuffix 9 {4, 7, 9} (k + 1)) =
        [[8], [9, 8], [6, 9, 8], [7, 6, 9, 8], [5, 7, 6, 9, 8], [3, 5, 7, 6, 9, 8],
          [4, 3, 5, 7, 6, 9, 8], [2, 4, 3, 5, 7, 6, 9, 8], [1, 2, 4, 3, 5, 7, 6, 9, 8]] ∧
      rightCanonicalPerm (by decide : 1 ≤ 9) {4, 7, 9} hS = perm124357698 := by
  have hS : ({4, 7, 9} : Finset ℕ) ∈ admissiblePinnacleSets 9 :=
    mem_admissiblePinnacleSets_iff.mpr ⟨perm124357698, by decide⟩
  exact ⟨hS, by decide, rightCanonicalPerm_eq_of_pinnacleSet_eq (by decide)
    ((isRightCanonicalPerm_iff_isInterleavedPerm perm124357698).mpr (by decide)) hS (by decide)⟩

/-- For `n = 9` and `A = {2, 3, 7, 9}`, the up-down lattice path has heights
`[0, -1, -2, -1, 0, 1, 0, 1, 0]` and `phiSet 9 {2, 3, 7, 9} = {4, 7, 9}`. -/
theorem phiSet_benchmark_nine :
    (List.range 9).map (latticePathHeight {2, 3, 7, 9}) = [0, -1, -2, -1, 0, 1, 0, 1, 0] ∧
      phiSet 9 {2, 3, 7, 9} = {4, 7, 9} := by decide

end BenchmarkWitnesses

end Papers.arxiv_2105_10388
