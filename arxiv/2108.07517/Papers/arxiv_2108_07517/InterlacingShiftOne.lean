module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07517.Defs
public import Papers.arxiv_2108_07517.Polynomials
public import Papers.arxiv_2108_07517.Zeros
public import Papers.arxiv_2108_07517.Interlacing

/-!
# Degree-2 Separation and Shift-1 Interlacing for Quasi-Orthogonal $q$-Laguerre Polynomials

Formalization of Theorems 2 and 3 (``, ``) of Kar and Gochhayat,
"Zeros of quasi-orthogonal $q$-Laguerre polynomials" (`arXiv:2108.07517v1`), establishing Stieltjes
non-interlacing and interlacing with `qLaguerreRecA` / `qLaguerreParamB` for degree `n` against
`n - 2` at shifts `0` and `1`. All proofs are under standard Lean axioms.

## Main declarations

- `eval_mul_neg_sub_one_at_pos_zeros`, `eval_mul_pos_sub_one_at_first_two_zeros`: sign changes of
  `monicQLaguerre (m + 2) δ q` at consecutive zeros of `monicQLaguerre (m + 3) δ q`.
- Theorem 2 (``): `not_stieltjesInterlaces_monicQLaguerre_sub_two`,
  `monicQLaguerre_s2t2_Ioi`, `monicQLaguerre_s2t2`.
- Theorem 3 (``): `monicQLaguerre_s2t3`.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - `main.tex:191-232` (``): `not_stieltjesInterlaces_monicQLaguerre_sub_two`,
    `monicQLaguerre_s2t2_Ioi`, `monicQLaguerre_s2t2`.
  - `main.tex:243-296` (``): `monicQLaguerre_s2t3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Private combinatorial and polynomial helpers -/

section Helpers

private lemma eval_ne_zero_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) {r : ℝ}
    (hf : f.eval r = 0) : g.eval r ≠ 0 := fun hg ↦ by
  rcases hcop with ⟨u, v, huv⟩; have h1 := congrArg (eval r) huv; simp [hf, hg] at h1

private lemma z_mono {n : ℕ} {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {i j : Fin n} (h : i.val ≤ j.val) :
    monicQLaguerreZero n δ q i ≤ monicQLaguerreZero n δ q j :=
  (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).monotone h

private lemma X_sub_C_mul_props {f : ℝ[X]} {c : ℝ}
    (hf0 : f ≠ 0) (hf_sp : f.Splits) (hf_nd : f.roots.Nodup) (hc : c ∉ f.roots) :
    (X - C c) * f ≠ 0 ∧ ((X - C c) * f).Splits ∧ ((X - C c) * f).roots.Nodup ∧
      ((X - C c) * f).roots.toFinset = insert c f.roots.toFinset := by
  have hne : (X - C c) * f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero c) hf0
  have hroots : ((X - C c) * f).roots = c ::ₘ f.roots := by
    rw [roots_mul hne, roots_X_sub_C, Multiset.singleton_add]
  exact ⟨hne, (Splits.X_sub_C c).mul hf_sp, hroots ▸ Multiset.nodup_cons.mpr ⟨hc, hf_nd⟩,
    by ext x; simp [hroots]⟩

private lemma X_mul_props {f : ℝ[X]}
    (hf0 : f ≠ 0) (hf_sp : f.Splits) (hf_nd : f.roots.Nodup) (h0 : (0 : ℝ) ∉ f.roots) :
    X * f ≠ 0 ∧ (X * f).Splits ∧ (X * f).roots.Nodup ∧
      (X * f).roots.toFinset = insert 0 f.roots.toFinset := by
  simpa only [C_0, sub_zero] using X_sub_C_mul_props hf0 hf_sp hf_nd h0

private lemma rootsIn_Ioi_X_sub_C_mul {f : ℝ[X]} {c : ℝ} (hf0 : f ≠ 0) (hc : 0 < c) :
    rootsIn (Set.Ioi 0) ((X - C c) * f) = insert c (rootsIn (Set.Ioi 0) f) := by
  have hne : (X - C c) * f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero c) hf0
  ext x; simp only [mem_rootsIn_iff, roots_mul hne, Multiset.mem_add, roots_X_sub_C,
    Multiset.mem_singleton, Finset.mem_insert, Set.mem_Ioi]
  exact ⟨fun ⟨hx, hpos⟩ ↦ hx.elim Or.inl fun h ↦ Or.inr ⟨h, hpos⟩,
    fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ hc⟩) fun ⟨h, hpos⟩ ↦ ⟨Or.inr h, hpos⟩⟩

private lemma sub_mul_sub_pos_of_notMem_Ioo {u v : ℝ} (c : ℝ) (huv : u < v) (hcu : c ≠ u)
    (hcv : c ≠ v) (hnot : c ∉ Set.Ioo u v) : 0 < (u - c) * (v - c) := by
  by_cases h : c < u
  · exact mul_pos (by linarith) (by linarith)
  · have hvc : v < c := lt_of_le_of_ne (by_contra fun hv ↦
      hnot ⟨lt_of_le_of_ne (not_lt.mp h) hcu.symm, not_le.mp hv⟩) hcv.symm
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma disjoint_Ioo_strictMono {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) (hne : i ≠ j) :
    Disjoint (Set.Ioo (r ⟨i, by omega⟩) (r ⟨i + 1, hi⟩))
      (Set.Ioo (r ⟨j, by omega⟩) (r ⟨j + 1, hj⟩)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : r ⟨i + 1, hi⟩ ≤ r ⟨j, by omega⟩ := hr.monotone (show i + 1 ≤ j by omega)
    linarith [hx₁.2, hx₂.1]
  · have hle : r ⟨j + 1, hj⟩ ≤ r ⟨i, by omega⟩ := hr.monotone (show j + 1 ≤ i by omega)
    linarith [hx₂.2, hx₁.1]

private lemma card_le_of_disjoint_sets_nonempty {ι : Type*}
    {S : Finset ℝ} {T : Finset ι} {I : ι → Set ℝ}
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I i) (I j))
    (hmem : ∀ i ∈ T, ∃ r ∈ S, r ∈ I i) : T.card ≤ S.card := by
  classical
  let pick : ι → ℝ := fun i ↦ if hi : i ∈ T then (hmem i hi).choose else 0
  have hsub : T.image pick ⊆ S := Finset.image_subset_iff.mpr fun i hi ↦ by
    simp only [pick, hi, ↓reduceDIte]; exact (hmem i hi).choose_spec.1
  have hinj : Set.InjOn pick (T : Set ι) := fun i hi j hj hij ↦ by
    by_contra hne
    have hri : pick i ∈ I i := by
      simp only [pick, Finset.mem_coe.mp hi, ↓reduceDIte]
      exact (hmem i (Finset.mem_coe.mp hi)).choose_spec.2
    have hrj : pick j ∈ I j := by
      simp only [pick, Finset.mem_coe.mp hj, ↓reduceDIte]
      exact (hmem j (Finset.mem_coe.mp hj)).choose_spec.2
    exact Set.disjoint_left.mp (hdisj i hi j hj hne) hri (hij ▸ hrj)
  calc T.card = (T.image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma pigeonhole_disjoint_sets {ι : Type*}
    {S : Finset ℝ} {T : Finset ι} {I : ι → Set ℝ} (hcard : T.card = S.card)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I i) (I j))
    (hmem : ∀ i ∈ T, ∃ r ∈ S, r ∈ I i) :
    (∀ i ∈ T, ∃! r, r ∈ S ∧ r ∈ I i) ∧ ∀ r ∈ S, ∃ i ∈ T, r ∈ I i := by
  classical
  let pick : ι → ℝ := fun i ↦ if hi : i ∈ T then (hmem i hi).choose else 0
  have hspec : ∀ i ∈ T, pick i ∈ S ∧ pick i ∈ I i := fun i hi ↦ by
    simp only [pick, hi, ↓reduceDIte]; exact (hmem i hi).choose_spec
  have hinj : Set.InjOn pick (T : Set ι) := fun i hi j hj hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i hi j hj hne) (hspec i hi).2 (hij ▸ (hspec j hj).2)
  have himg_eq : T.image pick = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi ↦ (hspec i hi).1)
      (by rw [Finset.card_image_of_injOn hinj, hcard])
  refine ⟨fun i hi ↦ ⟨pick i, hspec i hi, fun r ⟨hrS, hrI⟩ ↦ ?_⟩, fun r hrS ↦ ?_⟩
  · rcases Finset.mem_image.mp (himg_eq.symm ▸ hrS) with ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · rw [hji]
    · exact absurd (hspec j hj).2 (Set.disjoint_left.mp (hdisj i hi j hj (Ne.symm hji)) hrI)
  · rcases Finset.mem_image.mp (himg_eq.symm ▸ hrS) with ⟨i, hi, rfl⟩
    exact ⟨i, hi, (hspec i hi).2⟩

private lemma existsUnique_insert_of_mem {ι : Type*}
    {S : Finset ℝ} {c : ℝ} {I : ι → Set ℝ} {j₀ : ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hc : c ∈ I j₀)
    (hno : ∀ r ∈ S, r ∉ I j₀) (huniq : ∀ j, j ≠ j₀ → ∃! r, r ∈ S ∧ r ∈ I j) :
    ∀ j, ∃! x, x ∈ insert c S ∧ x ∈ I j := fun j ↦ by
  by_cases hjj0 : j = j₀
  · subst hjj0
    refine ⟨c, ⟨Finset.mem_insert_self c S, hc⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rfl
    · exact absurd hxI (hno x hxS)
  · rcases huniq j hjj0 with ⟨r, ⟨hrS, hrI⟩, hruniq⟩
    refine ⟨r, ⟨Finset.mem_insert_of_mem hrS, hrI⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact absurd hxI (Set.disjoint_right.mp (hdisj j j₀ hjj0) hc)
    · exact hruniq x ⟨hxS, hxI⟩

end Helpers

/-! ### Theorem 2 (``): Degree-`2` separation and failure of Stieltjes interlacing -/

section Theorem2

/-- Sign change of `monicQLaguerre (m + 2) δ q` between consecutive positive zeros of
`monicQLaguerre (m + 3) δ q` when `-2 < δ < -1` and `0 < q < 1`. -/
theorem eval_mul_neg_sub_one_at_pos_zeros {m : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (j : Fin (m + 1)) :
    (monicQLaguerre (m + 2) δ q).eval (monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩) *
      (monicQLaguerre (m + 2) δ q).eval (monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩) <
      0 := by
  have ht1 := monicQLaguerreZero_s2t1 (n := m + 2) (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hcop := isCoprime_monicQLaguerre_succ (n := m + 2) (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hnot : ∀ k : Fin (m + 3),
      monicQLaguerreZero (m + 3) δ q k ∉ (monicQLaguerre (m + 2) δ q).roots := fun k hk ↦
    eval_ne_zero_of_isCoprime hcop.symm (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ k)
      ((mem_roots (monicQLaguerre_ne_zero (m + 2) δ q)).mp hk).eq_zero
  refine eval_mul_neg_of_existsUnique_root_mem_Ioo (monic_monicQLaguerre (m + 2) δ q)
    (splits_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁) (hnot _) (hnot _)
    ⟨monicQLaguerreZero (m + 2) δ q ⟨j.val + 1, by omega⟩,
      ⟨monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _,
        ht1.2.2.2 ⟨j.val + 1, by omega⟩ (Nat.succ_pos j.val)⟩, fun r ⟨hr, hrI⟩ ↦ ?_⟩
  rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp hr with ⟨k, rfl⟩
  by_cases hk0 : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0] at hrI
    linarith [monicQLaguerreZero_zero_lt_zero (by omega : 1 ≤ m + 2) hδ₀ hδ₁ hq₀ hq₁,
      monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁
        (i := (⟨j.val + 1, by omega⟩ : Fin (m + 3))) (Nat.succ_pos j.val), hrI.1]
  · have hkb := ht1.2.2.2 k (Nat.pos_of_ne_zero hk0)
    by_cases hlt : k.val < j.val + 1
    · have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := k.succ) (j := ⟨j.val + 1, by omega⟩)
        (by simp [Fin.val_succ]; omega)
      linarith [hkb.2, hrI.1]
    · by_cases hgt : j.val + 1 < k.val
      · have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := ⟨j.val + 2, by omega⟩) (j := k.castSucc)
          (by simp [Fin.val_castSucc]; omega)
        linarith [hkb.1, hrI.2]
      · exact congrArg _ (Fin.ext (by dsimp; omega))

/-- Positivity of the product of evaluations of `monicQLaguerre (m + 2) δ q` at the first two
zeros `z_{1, m+3}` and `z_{2, m+3}` of `monicQLaguerre (m + 3) δ q`. -/
theorem eval_mul_pos_sub_one_at_first_two_zeros {m : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < (monicQLaguerre (m + 2) δ q).eval (monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩) *
      (monicQLaguerre (m + 2) δ q).eval (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩) := by
  have ht1 := monicQLaguerreZero_s2t1 (n := m + 2) (by omega) hδ₀ hδ₁ hq₀ hq₁
  refine eval_mul_pos_of_forall_root_notMem_Icc (monic_monicQLaguerre (m + 2) δ q)
    (splits_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁)
    (z_mono hδ₀ hδ₁ hq₀ hq₁ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by dsimp; omega))
    fun r hr hrI ↦ ?_
  rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp hr with ⟨k, rfl⟩
  by_cases hk0 : k.val = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0] at hrI; linarith [ht1.1, hrI.1]
  · have h1 := (ht1.2.2.2 ⟨1, by omega⟩ Nat.zero_lt_one).1
    simp only [Fin.castSucc_mk] at h1
    have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := ⟨1, by omega⟩) (j := k) (show 1 ≤ k.val by omega)
    linarith [hrI.2]

/-- Failure of Stieltjes interlacing (``): for `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`,
`monicQLaguerre (n - 2) δ q` does not Stieltjes-interlace `monicQLaguerre n δ q`. -/
theorem not_stieltjesInterlaces_monicQLaguerre_sub_two {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ StieltjesInterlaces (monicQLaguerre (n - 2) δ q) (monicQLaguerre n δ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 := (monicQLaguerreZero_s2t1 (n := m + 1) (by omega) hδ₀ hδ₁ hq₀ hq₁).1
  have h2 := (monicQLaguerreZero_s2t1 (n := m + 2) (by omega) hδ₀ hδ₁ hq₀ hq₁).1
  refine not_stieltjesInterlaces_of_root_notMem_Ioo
    (r := monicQLaguerreZero (m + 1) δ q ⟨0, by omega⟩)
    (b_min := monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩)
    (b_max := monicQLaguerreZero (m + 3) δ q ⟨m + 2, by omega⟩)
    (monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _) (fun x hx ↦ ?_)
    (fun hI ↦ by linarith [hI.1])
  rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp hx with ⟨i, rfl⟩
  exact ⟨z_mono hδ₀ hδ₁ hq₀ hq₁ (Nat.zero_le _),
    z_mono hδ₀ hδ₁ hq₀ hq₁ (i := i) (j := ⟨m + 2, by omega⟩) (by have := i.isLt; dsimp; omega)⟩

private lemma s2t2_core {m : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre (m + 3) δ q) (monicQLaguerre (m + 1) δ q)) :
    qLaguerreRecA (m + 3) δ q ∉ (monicQLaguerre (m + 3) δ q).roots ∧
      qLaguerreRecA (m + 3) δ q ∉ (monicQLaguerre (m + 1) δ q).roots ∧
      ∃ j₀ : Fin (m + 1),
        qLaguerreRecA (m + 3) δ q ∈ Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j₀.val + 1, by omega⟩)
            (monicQLaguerreZero (m + 3) δ q ⟨j₀.val + 2, by omega⟩) ∧
          (∀ j : Fin (m + 1), j ≠ j₀ →
            ∃! r, r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q) ∧
              r ∈ Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩)
                (monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩)) ∧
          ∀ r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q),
            ∃ j : Fin (m + 1), j ≠ j₀ ∧
              r ∈ Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩)
                (monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩) := by
  have hb_pos := qLaguerreRecB_pos_of_gt_neg_two (n := m + 3) (by omega) hδ₀ hq₀ hq₁
  have hrec := monicQLaguerre_rec (n := m + 3) (by omega) δ q
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at hrec
  have ha_not_n : qLaguerreRecA (m + 3) δ q ∉ (monicQLaguerre (m + 3) δ q).roots := fun h ↦ by
    have h0 := ((mem_roots (monicQLaguerre_ne_zero (m + 3) δ q)).mp h).eq_zero
    have hev := congrArg (eval (qLaguerreRecA (m + 3) δ q)) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, h0] at hev
    exact eval_ne_zero_of_isCoprime hcop h0 (by nlinarith)
  have ha_not_m2 : qLaguerreRecA (m + 3) δ q ∉ (monicQLaguerre (m + 1) δ q).roots := fun h ↦ by
    have h0 := ((mem_roots (monicQLaguerre_ne_zero (m + 1) δ q)).mp h).eq_zero
    have hev := congrArg (eval (qLaguerreRecA (m + 3) δ q)) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, h0, mul_zero,
      sub_self] at hev
    exact eval_ne_zero_of_isCoprime hcop hev h0
  let I : Fin (m + 1) → Set ℝ := fun j ↦
    Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩)
      (monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩)
  have hI_disj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := fun j₁ j₂ hne ↦
    disjoint_Ioo_strictMono (strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (by omega) (by omega) (by intro h; exact hne (Fin.ext (by omega)))
  have hroot_of_notMem : ∀ j : Fin (m + 1), qLaguerreRecA (m + 3) δ q ∉ I j →
      ∃ r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q), r ∈ I j := fun j ha_nin ↦ by
    let u := monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩
    let v := monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩
    have huv : u < v := strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁
      (Fin.lt_def.mpr (by dsimp; omega))
    have hu_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
      (i := ⟨j.val + 1, by omega⟩) (Nat.succ_pos j.val)
    have heu := congrArg (eval u) hrec
    have hev := congrArg (eval v) hrec
    have hu0 : (monicQLaguerre (m + 3) δ q).eval u = 0 :=
      eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _
    have hv0 : (monicQLaguerre (m + 3) δ q).eval v = 0 :=
      eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _
    simp only [eval_sub, eval_mul, eval_X, eval_C, hu0, hv0] at heu hev
    have hfac_pos := sub_mul_sub_pos_of_notMem_Ioo (qLaguerreRecA (m + 3) δ q) huv
      (fun h ↦ ha_not_n (h ▸ monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _))
      (fun h ↦ ha_not_n (h ▸ monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)) ha_nin
    have hprod_eq : (qLaguerreRecB (m + 3) δ q) ^ 2 * ((monicQLaguerre (m + 1) δ q).eval u *
          (monicQLaguerre (m + 1) δ q).eval v) =
        (u - qLaguerreRecA (m + 3) δ q) * (v - qLaguerreRecA (m + 3) δ q) *
          ((monicQLaguerre (m + 2) δ q).eval u * (monicQLaguerre (m + 2) δ q).eval v) := by
      have h1 : qLaguerreRecB (m + 3) δ q * (monicQLaguerre (m + 1) δ q).eval u =
          (u - qLaguerreRecA (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval u := by linarith
      have h2 : qLaguerreRecB (m + 3) δ q * (monicQLaguerre (m + 1) δ q).eval v =
          (v - qLaguerreRecA (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval v := by linarith
      linear_combination (qLaguerreRecB (m + 3) δ q * (monicQLaguerre (m + 1) δ q).eval v) * h1 +
        ((u - qLaguerreRecA (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval u) * h2
    have hsign_m2 : (monicQLaguerre (m + 1) δ q).eval u *
        (monicQLaguerre (m + 1) δ q).eval v < 0 := by
      have hneg := mul_neg_of_pos_of_neg hfac_pos
        (eval_mul_neg_sub_one_at_pos_zeros hδ₀ hδ₁ hq₀ hq₁ j)
      nlinarith [sq_pos_of_pos hb_pos]
    rcases exists_root_mem_Ioo_of_eval_mul_neg huv hsign_m2 with ⟨r, hrI, hrr⟩
    exact ⟨r, mem_rootsIn_iff.mpr ⟨hrr, hu_pos.trans hrI.1⟩, hrI⟩
  have hex : ∃ j₀ : Fin (m + 1), qLaguerreRecA (m + 3) δ q ∈ I j₀ := by
    by_contra hall; push Not at hall
    have hle := card_le_of_disjoint_sets_nonempty
      (S := rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q)) (T := Finset.univ) (I := I)
      (fun i _ j _ hne ↦ hI_disj i j hne) (fun j _ ↦ hroot_of_notMem j (hall j))
    rw [Finset.card_univ, Fintype.card_fin,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁] at hle; omega
  rcases hex with ⟨j₀, hj₀⟩
  have hT_card : (Finset.univ.erase j₀).card =
      (rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]
  have hpig := pigeonhole_disjoint_sets hT_card (fun i _ j _ hne ↦ hI_disj i j hne)
    (fun j hj ↦ hroot_of_notMem j fun ha_in ↦
      Set.disjoint_left.mp (hI_disj j j₀ (Finset.ne_of_mem_erase hj)) ha_in hj₀)
  refine ⟨ha_not_n, ha_not_m2, j₀, hj₀,
    fun j hne ↦ hpig.1 j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩), fun r hr ↦ ?_⟩
  rcases hpig.2 r hr with ⟨j, hjT, hrI⟩; exact ⟨j, Finset.ne_of_mem_erase hjT, hrI⟩

/-- Positive-half-line interlacing in Theorem 2 (``): for `3 ≤ n`, `-2 < δ < -1`,
`0 < q < 1`, if `monicQLaguerre n δ q` and `monicQLaguerre (n - 2) δ q` are coprime, then
`(X - C (qLaguerreRecA n δ q)) * monicQLaguerre (n - 2) δ q` and `monicQLaguerre n δ q` strictly
interlace on `(0, ∞)`. -/
theorem monicQLaguerre_s2t2_Ioi {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) δ q)) :
    StrictInterlacesOn (Set.Ioi 0)
      ((X - C (qLaguerreRecA n δ q)) * monicQLaguerre (n - 2) δ q) (monicQLaguerre n δ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 2 = m + 1 by omega] at hcop ⊢
  have ha_pos := qLaguerreRecA_pos (n := m + 3) (by omega) hδ₀ hq₀ hq₁
  rcases s2t2_core hδ₀ hδ₁ hq₀ hq₁ hcop with ⟨_, ha_m2, j₀, hj₀, huniq, hcov⟩
  rcases X_sub_C_mul_props (monicQLaguerre_ne_zero (m + 1) δ q)
    (splits_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁) ha_m2 with
    ⟨hf0, hfsp, hfnd, _⟩
  have hA_eq := rootsIn_Ioi_X_sub_C_mul (monicQLaguerre_ne_zero (m + 1) δ q) ha_pos
  have ha_notIn : qLaguerreRecA (m + 3) δ q ∉ rootsIn (Set.Ioi 0) (monicQLaguerre (m + 1) δ q) :=
    fun h ↦ ha_m2 (mem_rootsIn_iff.mp h).1
  have hcard : (rootsIn (Set.Ioi 0) (monicQLaguerre (m + 3) δ q)).card =
      (rootsIn (Set.Ioi 0) ((X - C (qLaguerreRecA (m + 3) δ q)) *
        monicQLaguerre (m + 1) δ q)).card + 1 := by
    rw [hA_eq, Finset.card_insert_of_notMem ha_notIn,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]; omega
  have hI_disj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
      Disjoint (Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j₁.val + 1, by omega⟩)
          (monicQLaguerreZero (m + 3) δ q ⟨j₁.val + 2, by omega⟩))
        (Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j₂.val + 1, by omega⟩)
          (monicQLaguerreZero (m + 3) δ q ⟨j₂.val + 2, by omega⟩)) := fun j₁ j₂ hne ↦
    disjoint_Ioo_strictMono (strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (by omega) (by omega) (by intro h; exact hne (Fin.ext (by omega)))
  have hall := existsUnique_insert_of_mem hI_disj hj₀ (fun r hr hrI ↦ by
    rcases hcov r hr with ⟨k, hkne, hkI⟩; exact Set.disjoint_left.mp (hI_disj k j₀ hkne) hkI hrI)
    huniq
  rw [strictInterlacesOn_iff]
  refine ⟨hf0, monicQLaguerre_ne_zero (m + 3) δ q, hfsp,
    splits_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁, hfnd,
    nodup_roots_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁, ?_⟩
  rw [strictInterlacesSets_iff_existsUnique_of_card_succ hcard]
  intro i hi
  have hsort := sort_rootsIn_Ioi_monicQLaguerre (by omega : 1 ≤ m + 3) hδ₀ hδ₁ hq₀ hq₁
  have hi' : i < m + 1 := by rw [hsort, List.length_ofFn] at hi; omega
  simpa only [hsort, List.getElem_ofFn, hA_eq, Set.mem_Ioo] using hall ⟨i, hi'⟩

/-- Theorem 2 (``): for `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, if
`monicQLaguerre n δ q` and `monicQLaguerre (n - 2) δ q` are coprime, then
`X * (X - C (qLaguerreRecA n δ q)) * monicQLaguerre (n - 2) δ q` strictly interlaces
`monicQLaguerre n δ q`, whereas Stieltjes interlacing fails between `monicQLaguerre (n - 2) δ q`
and `monicQLaguerre n δ q`. -/
theorem monicQLaguerre_s2t2 {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) δ q)) :
    StrictInterlaces (X * (X - C (qLaguerreRecA n δ q)) * monicQLaguerre (n - 2) δ q)
        (monicQLaguerre n δ q) ∧
      ¬ StieltjesInterlaces (monicQLaguerre (n - 2) δ q) (monicQLaguerre n δ q) := by
  refine ⟨?_, not_stieltjesInterlaces_monicQLaguerre_sub_two hn hδ₀ hδ₁ hq₀ hq₁⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 2 = m + 1 by omega] at hcop ⊢
  have ha_pos := qLaguerreRecA_pos (n := m + 3) (by omega) hδ₀ hq₀ hq₁
  rcases s2t2_core hδ₀ hδ₁ hq₀ hq₁ hcop with ⟨ha_n, ha_m2, j₀, hj₀, huniq, hcov⟩
  rcases X_sub_C_mul_props (monicQLaguerre_ne_zero (m + 1) δ q)
    (splits_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁) ha_m2 with
    ⟨h10, h1sp, h1nd, h1fin⟩
  have h0_not1 : (0 : ℝ) ∉ ((X - C (qLaguerreRecA (m + 3) δ q)) *
      monicQLaguerre (m + 1) δ q).roots := fun h ↦ by
    rw [← Multiset.mem_toFinset, h1fin, Finset.mem_insert, Multiset.mem_toFinset] at h
    rcases h with h0a | h0m2
    · linarith
    · exact zero_notMem_roots_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁ h0m2
  rcases X_mul_props h10 h1sp h1nd h0_not1 with ⟨h20, h2sp, h2nd, h2fin⟩
  rw [h1fin] at h2fin
  have hneg_lt : monicQLaguerreZero (m + 1) δ q ⟨0, by omega⟩ <
      monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩ :=
    (monicQLaguerreZero_s2t1 (n := m + 1) (by omega) hδ₀ hδ₁ hq₀ hq₁).1.trans
      (monicQLaguerreZero_s2t1 (n := m + 2) (by omega) hδ₀ hδ₁ hq₀ hq₁).1
  have hcard_eq : (monicQLaguerre (m + 3) δ q).roots.toFinset.card =
      (X * ((X - C (qLaguerreRecA (m + 3) δ q)) *
        monicQLaguerre (m + 1) δ q)).roots.toFinset.card := by
    rw [card_roots_toFinset_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁,
      Multiset.toFinset_card_of_nodup h2nd, ← h2sp.natDegree_eq_card_roots,
      natDegree_mul X_ne_zero h10, natDegree_X,
      natDegree_mul (X_sub_C_ne_zero _) (monicQLaguerre_ne_zero (m + 1) δ q),
      natDegree_X_sub_C, natDegree_monicQLaguerre]; omega
  have hdisj : Disjoint (monicQLaguerre (m + 3) δ q).roots.toFinset
      (X * ((X - C (qLaguerreRecA (m + 3) δ q)) *
        monicQLaguerre (m + 1) δ q)).roots.toFinset := by
    refine Finset.disjoint_left.mpr fun r hrn hrf ↦ ?_
    rw [h2fin, Finset.mem_insert, Finset.mem_insert, Multiset.mem_toFinset] at hrf
    rw [Multiset.mem_toFinset] at hrn
    rcases hrf with rfl | rfl | hrm2
    · exact zero_notMem_roots_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁ hrn
    · exact ha_n hrn
    · exact eval_ne_zero_of_isCoprime hcop
        ((mem_roots (monicQLaguerre_ne_zero (m + 3) δ q)).mp hrn).eq_zero
        ((mem_roots (monicQLaguerre_ne_zero (m + 1) δ q)).mp hrm2).eq_zero
  have hI_disj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ →
      Disjoint (Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j₁.val + 1, by omega⟩)
          (monicQLaguerreZero (m + 3) δ q ⟨j₁.val + 2, by omega⟩))
        (Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j₂.val + 1, by omega⟩)
          (monicQLaguerreZero (m + 3) δ q ⟨j₂.val + 2, by omega⟩)) := fun j₁ j₂ hne ↦
    disjoint_Ioo_strictMono (strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (by omega) (by omega) (by intro h; exact hne (Fin.ext (by omega)))
  have hpos_uniq := existsUnique_insert_of_mem hI_disj hj₀ (fun r hr hrI ↦ by
    rcases hcov r hr with ⟨k, hkne, hkI⟩; exact Set.disjoint_left.mp (hI_disj k j₀ hkne) hkI hrI)
    huniq
  have hsets : StrictInterlacesSets (monicQLaguerre (m + 3) δ q).roots.toFinset
      (X * ((X - C (qLaguerreRecA (m + 3) δ q)) *
        monicQLaguerre (m + 1) δ q)).roots.toFinset := by
    rw [strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq]
    refine ⟨hdisj, fun i hi ↦ ?_⟩
    have hsort := sort_roots_monicQLaguerre_of_card
      (card_roots_toFinset_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
    have hi' : i + 1 < m + 3 := by rw [hsort, List.length_ofFn] at hi; omega
    simp only [hsort, List.getElem_ofFn, h2fin, Finset.mem_insert, Multiset.mem_toFinset]
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨0, ⟨Or.inl rfl, monicQLaguerreZero_zero_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁,
        monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁
          (i := (⟨1, by omega⟩ : Fin (m + 3))) Nat.zero_lt_one⟩,
        fun y ⟨hy, h1, h2⟩ ↦ ?_⟩
      rcases hy with rfl | rfl | hym2
      · rfl
      · linarith [hj₀.1, z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin (m + 3)))
          (j := ⟨j₀.val + 1, by omega⟩) (show 1 ≤ j₀.val + 1 by omega)]
      · rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp hym2 with ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0] at h1; linarith
        · rcases hcov _ (mem_rootsIn_iff.mpr ⟨hym2,
            monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (Nat.pos_of_ne_zero hk0)⟩) with
            ⟨k', _, hk'I⟩
          linarith [hk'I.1, z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin (m + 3)))
            (j := ⟨k'.val + 1, by omega⟩) (show 1 ≤ k'.val + 1 by omega)]
    · let j : Fin (m + 1) := ⟨i - 1, by omega⟩
      have hidx1 : (⟨i, by omega⟩ : Fin (m + 3)) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      have hidx2 : (⟨i + 1, hi'⟩ : Fin (m + 3)) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [hidx1, hidx2]
      have hlo_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
        (i := ⟨j.val + 1, by omega⟩) (Nat.succ_pos j.val)
      rcases hpos_uniq j with ⟨r, ⟨hr, hrI⟩, hruniq⟩
      refine ⟨r, ⟨Or.inr ((Finset.mem_insert.mp hr).imp id fun h ↦ (mem_rootsIn_iff.mp h).1),
        hrI.1, hrI.2⟩, fun y ⟨hy, h1, h2⟩ ↦ ?_⟩
      rcases hy with rfl | hy1
      · linarith
      · exact hruniq y ⟨Finset.mem_insert.mpr (hy1.imp id fun h ↦
          mem_rootsIn_iff.mpr ⟨h, hlo_pos.trans h1⟩), h1, h2⟩
  rw [mul_assoc, strictInterlaces_iff]
  exact ⟨h20, monicQLaguerre_ne_zero (m + 3) δ q, h2sp,
    splits_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁, h2nd,
    nodup_roots_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁,
    StrictInterlacesSets.symm hsets⟩

end Theorem2

/-! ### Theorem 3 (``): Interlacing with `b_n` and shift-`1` lower degree -/

section Theorem3

/-- Theorem 3 (``): for `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, if
`monicQLaguerre n δ q` and `monicQLaguerre (n - 2) (δ + 1) q` are coprime, then
`(X - C (qLaguerreParamB n δ q)) * monicQLaguerre (n - 2) (δ + 1) q` and `monicQLaguerre n δ q`
strictly interlace on `(0, ∞)`. -/
theorem monicQLaguerre_s2t3 {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) (δ + 1) q)) :
    StrictInterlacesOn (Set.Ioi 0)
      ((X - C (qLaguerreParamB n δ q)) * monicQLaguerre (n - 2) (δ + 1) q)
      (monicQLaguerre n δ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 2 = m + 1 by omega] at hcop ⊢
  have hα : -1 < δ + 1 := by linarith
  have hb_pos := qLaguerreParamB_pos (n := m + 3) (by omega) hδ₀ hq₀ hq₁
  let K := (1 - q ^ (m + 2)) / q ^ (δ + 2 * ((m + 3 : ℕ) : ℝ) - 2)
  have hK_pos : 0 < K := div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega)))
    (Real.rpow_pos_of_pos hq₀ _)
  have hcont := monicQLaguerre_contiguous_s2t3e1 (n := m + 3) (by omega) δ hq₀
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at hcont
  have hb_not_n : qLaguerreParamB (m + 3) δ q ∉ (monicQLaguerre (m + 3) δ q).roots := fun h ↦ by
    have h0 := ((mem_roots (monicQLaguerre_ne_zero (m + 3) δ q)).mp h).eq_zero
    have hev := congrArg (eval (qLaguerreParamB (m + 3) δ q)) hcont
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, h0] at hev
    have hm2 : (monicQLaguerre (m + 1) (δ + 1) q).eval (qLaguerreParamB (m + 3) δ q) = 0 :=
      (mul_eq_zero.mp (by change K * qLaguerreParamB (m + 3) δ q * _ = 0; linarith)).resolve_left
        (mul_pos hK_pos hb_pos).ne'
    exact eval_ne_zero_of_isCoprime hcop h0 hm2
  have hb_not_m2 : qLaguerreParamB (m + 3) δ q ∉
      (monicQLaguerre (m + 1) (δ + 1) q).roots := fun h ↦ by
    have h0 := ((mem_roots (monicQLaguerre_ne_zero (m + 1) (δ + 1) q)).mp h).eq_zero
    have hev := congrArg (eval (qLaguerreParamB (m + 3) δ q)) hcont
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, h0, mul_zero,
      sub_self] at hev
    exact eval_ne_zero_of_isCoprime hcop hev h0
  rcases X_sub_C_mul_props (monicQLaguerre_ne_zero (m + 1) (δ + 1) q)
    (splits_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁) hb_not_m2 with
    ⟨hf0, hfsp, hfnd, _⟩
  have hA_eq : rootsIn (Set.Ioi 0) ((X - C (qLaguerreParamB (m + 3) δ q)) *
      monicQLaguerre (m + 1) (δ + 1) q) =
      insert (qLaguerreParamB (m + 3) δ q) (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset := by
    rw [rootsIn_Ioi_X_sub_C_mul (monicQLaguerre_ne_zero (m + 1) (δ + 1) q) hb_pos,
      rootsIn_Ioi_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁]
  have hcard_eq : (rootsIn (Set.Ioi 0) (monicQLaguerre (m + 3) δ q)).card =
      (rootsIn (Set.Ioi 0) ((X - C (qLaguerreParamB (m + 3) δ q)) *
        monicQLaguerre (m + 1) (δ + 1) q)).card := by
    rw [hA_eq, Finset.card_insert_of_notMem (by rwa [Multiset.mem_toFinset]),
      card_roots_toFinset_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]; omega
  have hdisj : Disjoint (rootsIn (Set.Ioi 0) (monicQLaguerre (m + 3) δ q))
      (rootsIn (Set.Ioi 0) ((X - C (qLaguerreParamB (m + 3) δ q)) *
        monicQLaguerre (m + 1) (δ + 1) q)) := by
    refine Finset.disjoint_left.mpr fun r hrn hrf ↦ ?_
    rw [hA_eq, Finset.mem_insert, Multiset.mem_toFinset] at hrf
    have hrn' := (mem_rootsIn_iff.mp hrn).1
    rcases hrf with rfl | hrm2
    · exact hb_not_n hrn'
    · exact eval_ne_zero_of_isCoprime hcop
        ((mem_roots (monicQLaguerre_ne_zero (m + 3) δ q)).mp hrn').eq_zero
        ((mem_roots (monicQLaguerre_ne_zero (m + 1) (δ + 1) q)).mp hrm2).eq_zero
  let I : Fin (m + 1) → Set ℝ := fun j ↦
    Set.Ioo (monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩)
      (monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩)
  have hI_disj : ∀ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := fun j₁ j₂ hne ↦
    disjoint_Ioo_strictMono (strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (by omega) (by omega) (by intro h; exact hne (Fin.ext (by omega)))
  have hprod_rel : ∀ u v : ℝ, (monicQLaguerre (m + 3) δ q).eval u = 0 →
      (monicQLaguerre (m + 3) δ q).eval v = 0 →
      K ^ 2 * (u * v) * ((monicQLaguerre (m + 1) (δ + 1) q).eval u *
          (monicQLaguerre (m + 1) (δ + 1) q).eval v) =
        (u - qLaguerreParamB (m + 3) δ q) * (v - qLaguerreParamB (m + 3) δ q) *
          ((monicQLaguerre (m + 2) δ q).eval u * (monicQLaguerre (m + 2) δ q).eval v) := by
    intro u v hu hv
    have heu := congrArg (eval u) hcont; have hev := congrArg (eval v) hcont
    simp only [eval_sub, eval_mul, eval_X, eval_C, hu, hv] at heu hev
    have h1 : K * u * (monicQLaguerre (m + 1) (δ + 1) q).eval u =
        (u - qLaguerreParamB (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval u := by
      dsimp only [K]; linarith
    have h2 : K * v * (monicQLaguerre (m + 1) (δ + 1) q).eval v =
        (v - qLaguerreParamB (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval v := by
      dsimp only [K]; linarith
    linear_combination (K * v * (monicQLaguerre (m + 1) (δ + 1) q).eval v) * h1 +
      ((u - qLaguerreParamB (m + 3) δ q) * (monicQLaguerre (m + 2) δ q).eval u) * h2
  have hroot_of_notMem : ∀ j : Fin (m + 1), qLaguerreParamB (m + 3) δ q ∉ I j →
      ∃ r ∈ (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset, r ∈ I j := fun j hb_nin ↦ by
    let u := monicQLaguerreZero (m + 3) δ q ⟨j.val + 1, by omega⟩
    let v := monicQLaguerreZero (m + 3) δ q ⟨j.val + 2, by omega⟩
    have huv : u < v := strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁
      (Fin.lt_def.mpr (by dsimp; omega))
    have hu_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
      (i := ⟨j.val + 1, by omega⟩) (Nat.succ_pos j.val)
    have hfac_pos := sub_mul_sub_pos_of_notMem_Ioo (qLaguerreParamB (m + 3) δ q) huv
      (fun h ↦ hb_not_n (h ▸ monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _))
      (fun h ↦ hb_not_n (h ▸ monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)) hb_nin
    have hpeq := hprod_rel u v (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
      (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
    have hneg : (monicQLaguerre (m + 1) (δ + 1) q).eval u *
        (monicQLaguerre (m + 1) (δ + 1) q).eval v < 0 := by
      have h1 := mul_neg_of_pos_of_neg hfac_pos
        (eval_mul_neg_sub_one_at_pos_zeros hδ₀ hδ₁ hq₀ hq₁ j)
      have h2 : 0 < K ^ 2 * (u * v) := mul_pos (sq_pos_of_pos hK_pos)
        (mul_pos hu_pos (hu_pos.trans huv))
      nlinarith
    rcases exists_root_mem_Ioo_of_eval_mul_neg huv hneg with ⟨r, hrI, hrr⟩
    exact ⟨r, Multiset.mem_toFinset.mpr hrr, hrI⟩
  have huniq_all : ∀ j : Fin (m + 1),
      ∃! x, x ∈ insert (qLaguerreParamB (m + 3) δ q)
        (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset ∧ x ∈ I j := by
    by_cases hex : ∃ j₀ : Fin (m + 1), qLaguerreParamB (m + 3) δ q ∈ I j₀
    · rcases hex with ⟨j₀, hj₀⟩
      have hlow : ∃ r ∈ (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset,
          r ∈ Set.Ioo (0 : ℝ) (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩) := by
        let u := monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩
        let v := monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩
        have hu_neg := monicQLaguerreZero_zero_lt_zero (n := m + 3) (by omega) hδ₀ hδ₁ hq₀ hq₁
        have hv_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
          (i := (⟨1, by omega⟩ : Fin (m + 3))) Nat.zero_lt_one
        have hvb : v < qLaguerreParamB (m + 3) δ q :=
          (z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin (m + 3)))
            (j := ⟨j₀.val + 1, by omega⟩) (show 1 ≤ j₀.val + 1 by omega)).trans_lt hj₀.1
        have hpeq := hprod_rel u v (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
          (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
        have hneg : (monicQLaguerre (m + 1) (δ + 1) q).eval u *
            (monicQLaguerre (m + 1) (δ + 1) q).eval v < 0 := by
          have hub : u - qLaguerreParamB (m + 3) δ q < 0 := by linarith
          have hvb' : v - qLaguerreParamB (m + 3) δ q < 0 := by linarith
          have h1 := mul_pos (mul_pos_of_neg_of_neg hub hvb')
            (eval_mul_pos_sub_one_at_first_two_zeros (m := m) hδ₀ hδ₁ hq₀ hq₁)
          have h2 : K ^ 2 * (u * v) < 0 :=
            mul_neg_of_pos_of_neg (sq_pos_of_pos hK_pos) (mul_neg_of_neg_of_pos hu_neg hv_pos)
          nlinarith
        rcases exists_root_mem_Ioo_of_eval_mul_neg (hu_neg.trans hv_pos) hneg with ⟨r, hrI, hrr⟩
        exact ⟨r, Multiset.mem_toFinset.mpr hrr,
          pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα hq₀ hq₁ hrr, hrI.2⟩
      let J : Option (Fin (m + 1)) → Set ℝ
        | none => Set.Ioo (0 : ℝ) (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩)
        | some k => I k
      let T : Finset (Option (Fin (m + 1))) := insert none ((Finset.univ.erase j₀).image some)
      have hT_card : T.card = (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset.card := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
            (Option.some_injective _), Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, Fintype.card_fin,
          card_roots_toFinset_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁]; omega
      have hJ_disj : ∀ o₁ ∈ T, ∀ o₂ ∈ T, o₁ ≠ o₂ → Disjoint (J o₁) (J o₂) := by
        intro o₁ _ o₂ _ hne
        cases o₁ with
        | none =>
          · cases o₂ with
            | none => exact absurd rfl hne
            | some k =>
              exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                linarith [hx₁.2, hx₂.1, z_mono hδ₀ hδ₁ hq₀ hq₁
                  (i := (⟨1, by omega⟩ : Fin (m + 3))) (j := ⟨k.val + 1, by omega⟩)
                  (show 1 ≤ k.val + 1 by omega)]
        | some k₁ =>
          · cases o₂ with
            | none =>
              exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                linarith [hx₁.1, hx₂.2, z_mono hδ₀ hδ₁ hq₀ hq₁
                  (i := (⟨1, by omega⟩ : Fin (m + 3))) (j := ⟨k₁.val + 1, by omega⟩)
                  (show 1 ≤ k₁.val + 1 by omega)]
            | some k₂ => exact hI_disj k₁ k₂ fun h ↦ hne (congrArg some h)
      have hpig := pigeonhole_disjoint_sets hT_card hJ_disj fun o ho ↦ by
        rcases Finset.mem_insert.mp ho with rfl | hsome
        · exact hlow
        · rcases Finset.mem_image.mp hsome with ⟨k, hk, rfl⟩
          exact hroot_of_notMem k fun hb_in ↦
            Set.disjoint_left.mp (hI_disj k j₀ (Finset.ne_of_mem_erase hk)) hb_in hj₀
      refine existsUnique_insert_of_mem hI_disj hj₀ (fun r hr hrI ↦ ?_) fun j hne ↦
        hpig.1 (some j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)))
      rcases hpig.2 r hr with ⟨o, hoT, hro⟩
      rcases Finset.mem_insert.mp hoT with rfl | hsome
      · linarith [hro.2, hrI.1, z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin (m + 3)))
          (j := ⟨j₀.val + 1, by omega⟩) (show 1 ≤ j₀.val + 1 by omega)]
      · rcases Finset.mem_image.mp hsome with ⟨k, hk, rfl⟩
        exact Set.disjoint_left.mp (hI_disj k j₀ (Finset.ne_of_mem_erase hk)) hro hrI
    · push Not at hex
      have hcard_univ : (Finset.univ : Finset (Fin (m + 1))).card =
          (monicQLaguerre (m + 1) (δ + 1) q).roots.toFinset.card := by
        rw [Finset.card_univ, Fintype.card_fin,
          card_roots_toFinset_monicQLaguerre_of_gt_neg_one (m + 1) hα hq₀ hq₁]
      have hpig := pigeonhole_disjoint_sets hcard_univ (fun i _ k _ hne ↦ hI_disj i k hne)
        (fun k _ ↦ hroot_of_notMem k (hex k))
      intro j
      rcases hpig.1 j (Finset.mem_univ j) with ⟨r, ⟨hr, hrI⟩, hruniq⟩
      refine ⟨r, ⟨Finset.mem_insert_of_mem hr, hrI⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact absurd hxI (hex j)
      · exact hruniq x ⟨hxS, hxI⟩
  have hsets : StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre (m + 3) δ q))
      (rootsIn (Set.Ioi 0) ((X - C (qLaguerreParamB (m + 3) δ q)) *
        monicQLaguerre (m + 1) (δ + 1) q)) := by
    rw [strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq]
    refine ⟨hdisj, fun i hi ↦ ?_⟩
    have hsort := sort_rootsIn_Ioi_monicQLaguerre (by omega : 1 ≤ m + 3) hδ₀ hδ₁ hq₀ hq₁
    have hi' : i < m + 1 := by rw [hsort, List.length_ofFn] at hi; omega
    simpa only [hsort, List.getElem_ofFn, hA_eq, I, Set.mem_Ioo] using huniq_all ⟨i, hi'⟩
  rw [strictInterlacesOn_iff]
  exact ⟨hf0, monicQLaguerre_ne_zero (m + 3) δ q, hfsp,
    splits_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁, hfnd,
    nodup_roots_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁,
    StrictInterlacesSets.symm hsets⟩

end Theorem3

end Papers.arxiv_2108_07517
