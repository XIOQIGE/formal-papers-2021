module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.PeriodicLift

/-!
# Zigzag Polygonal Chains and $\mathbb{Q}_\pi$-Grids (`arXiv:2104.03999`)

Construction of $\mathbb{Q}_\pi$-valued meshes and monotone zigzag vertex chains avoiding
preimages of critical/zero values with distinct adjacent slopes (`Lemma l:7` and Figure `Fig1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03999».segSlope`: secant slope between two planar points.
- `Papers.«arxiv-2104.03999».exists_qPiSet_grid`: evenly spaced parity-alternating mesh in
  `qPiSet ∩ (0, 1)` of mesh `< δ / 2`.
- `Papers.«arxiv-2104.03999».l7_build_chain`: monotone chain construction inserting `qPiSet`
  interior preimages of `S₀` with unequal adjacent slopes.

## Source correspondence

- `main.tex`:
  - Section 3.2 (`\label{l:7}`, Figure `Fig1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_03999

open Set

section ZigzagChainHelpers

/-- Secant slope `(q.2 - p.2) / (q.1 - p.1)` between two planar points `p, q : ℝ × ℝ`. -/
noncomputable def segSlope (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- Definitional equality for `segSlope`. -/
lemma segSlope_def (p q : ℝ × ℝ) : segSlope p q = (q.2 - p.2) / (q.1 - p.1) := by rfl

private def HasUnequalAdjSlopes (L : List (ℝ × ℝ)) : Prop :=
  ∀ i (hi : i + 2 < L.length), segSlope L[i] L[i + 1] ≠ segSlope L[i + 1] L[i + 2]

private lemma pairwise_of_isChain_trans {α : Type*} {R : α → α → Prop}
    {L : List α} (hL : L.IsChain R) (ht : ∀ {a b c}, R a b → R b c → R a c) : L.Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => exact List.pairwise_singleton _ _
    | cons b u =>
      rw [List.isChain_cons_cons] at hL; have hp := ih hL.2; rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hp⟩
      rcases List.mem_cons.mp hx with rfl | hxu
      exacts [hL.1, ht hL.1 ((List.pairwise_cons.mp hp).1 x hxu)]

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} :
    ∀ {L₁ L₂ : List α} {b : α},
      (L₁ ++ [b]).IsChain R → (b :: L₂).IsChain R → (L₁ ++ b :: L₂).IsChain R
  | [], _, _, _, h2 => h2
  | [_], _, _, h1, h2 => by
    simp only [List.singleton_append, List.isChain_cons_cons] at h1
    exact List.IsChain.cons_cons h1.1 h2
  | _ :: c :: t, _, _, h1, h2 => by
    simp only [List.cons_append, List.isChain_cons_cons] at h1 ⊢
    exact ⟨h1.1, isChain_append_singleton (L₁ := c :: t) h1.2 h2⟩

private lemma hasUnequalAdjSlopes_cons {p q : ℝ × ℝ} {t : List (ℝ × ℝ)}
    (hhead : ∀ r ∈ t.head?, segSlope p q ≠ segSlope q r)
    (htail : HasUnequalAdjSlopes (q :: t)) : HasUnequalAdjSlopes (p :: q :: t) := fun i hi ↦ by
  cases i with
  | zero => cases t with | nil => simp at hi | cons r _ => exact hhead r rfl
  | succ j => exact htail j (by simpa using hi)

private lemma hasUnequalAdjSlopes_map_neg {L : List (ℝ × ℝ)} (h : HasUnequalAdjSlopes L) :
    HasUnequalAdjSlopes (L.map fun p : ℝ × ℝ ↦ (p.1, -p.2)) := fun i hi heq ↦ by
  simp only [List.length_map] at hi; simp only [List.getElem_map] at heq
  have hs1 : segSlope (L[i].1, -L[i].2) (L[i + 1].1, -L[i + 1].2) = -segSlope L[i] L[i + 1] := by
    dsimp only [segSlope]; ring
  have hs2 : segSlope (L[i + 1].1, -L[i + 1].2) (L[i + 2].1, -L[i + 2].2) =
      -segSlope L[i + 1] L[i + 2] := by dsimp only [segSlope]; ring
  rw [hs1, hs2] at heq; exact h i hi (by linarith)

private lemma exists_chooseSeg_inc :
    ∀ (ys : List ℝ) {a b y₀ y_last : ℝ} (m_prev : Option ℝ),
      a < b → (y₀ :: ys ++ [y_last]).IsChain (· < ·) → (ys = [] → m_prev = none) →
      (∀ m, m_prev = some m → m ≠ 0) →
      ∃ seg : List (ℝ × ℝ),
        seg.map Prod.snd = ys ∧ (∀ p ∈ seg, p.1 ∈ qPiSet) ∧
        ((a, y₀) :: seg ++ [(b, y_last)]).IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ p.2 < q.2) ∧
        HasUnequalAdjSlopes ((a, y₀) :: seg ++ [(b, y_last)]) ∧
        ∀ m, m_prev = some m → ∀ q ∈ (seg ++ [(b, y_last)]).head?, segSlope (a, y₀) q ≠ m
  | [], a, b, y₀, y_last, m_prev, hab, hchain, hne, _ => by
    obtain rfl := hne rfl
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hchain
    exact ⟨[], rfl, fun _ h ↦ by simp at h, by simp [hab, hchain],
      fun _ hi ↦ by simp at hi, fun _ h _ _ ↦ by cases h⟩
  | [y₁], a, b, y₀, y_last, m_prev, hab, hchain, _, hmne => by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true] at hchain
    rcases hchain with ⟨hy01, hy1l⟩
    let c₀ : ℝ := ((y_last - y₁) * a + (y₁ - y₀) * b) / (y_last - y₀)
    let bad : Finset ℝ := insert c₀ (Option.elim m_prev ∅ fun m ↦ {a + (y₁ - y₀) / m})
    obtain ⟨u, huIoo, huq, hunot⟩ := exists_qPiSet_mem_Ioo_avoiding hab bad
    have hne_prev : ∀ m, m_prev = some m → segSlope (a, y₀) (u, y₁) ≠ m := fun m hm heq ↦ by
      have hmul : y₁ - y₀ = m * (u - a) := (div_eq_iff (sub_ne_zero.mpr huIoo.1.ne')).mp heq
      have hdiv : (y₁ - y₀) / m = u - a := (div_eq_iff (hmne m hm)).mpr (by linarith)
      exact hunot ((show u = a + (y₁ - y₀) / m by linarith) ▸ by simp [bad, hm])
    have hne_col : segSlope (a, y₀) (u, y₁) ≠ segSlope (u, y₁) (b, y_last) := fun heq ↦ by
      dsimp only [segSlope] at heq
      rw [div_eq_div_iff (sub_ne_zero.mpr huIoo.1.ne') (sub_ne_zero.mpr huIoo.2.ne')] at heq
      have huc : u = c₀ := by dsimp only [c₀]; rw [eq_div_iff (by linarith)]; linarith
      exact hunot (huc ▸ Finset.mem_insert_self _ _)
    refine ⟨[(u, y₁)], rfl, fun p hp ↦ (List.mem_singleton.mp hp) ▸ huq,
      by simp [huIoo.1, huIoo.2, hy01, hy1l], fun i hi ↦ ?_, fun m hm q hq ↦ ?_⟩
    · obtain rfl : i = 0 := by simp at hi; omega
      exact hne_col
    · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      exact hq ▸ hne_prev m hm
  | y₁ :: y₂ :: rest, a, b, y₀, y_last, m_prev, hab, hchain, _, hmne => by
    simp only [List.cons_append, List.isChain_cons_cons] at hchain
    let bad : Finset ℝ := Option.elim m_prev ∅ fun m ↦ {a + (y₁ - y₀) / m}
    obtain ⟨u, huIoo, huq, hunot⟩ := exists_qPiSet_mem_Ioo_avoiding hab bad
    have hne_prev : ∀ m, m_prev = some m → segSlope (a, y₀) (u, y₁) ≠ m := fun m hm heq ↦ by
      have hmul : y₁ - y₀ = m * (u - a) := (div_eq_iff (sub_ne_zero.mpr huIoo.1.ne')).mp heq
      have hdiv : (y₁ - y₀) / m = u - a := (div_eq_iff (hmne m hm)).mpr (by linarith)
      exact hunot ((show u = a + (y₁ - y₀) / m by linarith) ▸ by simp [bad, hm])
    let m₁ : ℝ := segSlope (a, y₀) (u, y₁)
    have hm₁ : m₁ ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hchain.1.ne') (sub_ne_zero.mpr huIoo.1.ne')
    obtain ⟨seg', hmap', hq', hchain', hslopes', hhead'⟩ :=
      exists_chooseSeg_inc (y₂ :: rest) (a := u) (b := b) (y₀ := y₁) (y_last := y_last)
        (some m₁) huIoo.2 (by simpa using hchain.2) (by simp) (fun m hm ↦ by cases hm; exact hm₁)
    refine ⟨(u, y₁) :: seg', by simp [hmap'], fun p hp ↦ ?_,
      List.IsChain.cons_cons ⟨huIoo.1, hchain.1⟩ hchain',
      hasUnequalAdjSlopes_cons (fun r hr ↦ (hhead' m₁ rfl r hr).symm) hslopes',
      fun m hm q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'; exacts [huq, hq' p hp']
    · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      exact hq ▸ hne_prev m hm

private lemma exists_chooseSeg_mono {ys : List ℝ} {a b : ℝ × ℝ} {pos : Bool}
    (hx : a.1 < b.1) (hdir : if pos then a.2 < b.2 else b.2 < a.2)
    (hinc : if pos then (a.2 :: ys ++ [b.2]).IsChain (· < ·)
            else (a.2 :: ys ++ [b.2]).IsChain (· > ·)) :
    ∃ seg : List (ℝ × ℝ),
      seg.map Prod.snd = ys ∧ (∀ p ∈ seg, p.1 ∈ qPiSet) ∧
      ((a :: seg ++ [b]).IsChain fun p q : ℝ × ℝ ↦
        p.1 < q.1 ∧ (if pos then p.2 < q.2 else q.2 < p.2)) ∧
      HasUnequalAdjSlopes (a :: seg ++ [b]) := by
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdir hinc ⊢
    have hpm : ((-a.2) :: ys.map (-·) ++ [-b.2]) = (a.2 :: ys ++ [b.2]).map (-·) := by
      simp [List.map_append]
    have hneg_chain : ((-a.2) :: ys.map (-·) ++ [-b.2]).IsChain (· < ·) := by
      rw [hpm, List.isChain_map]; exact hinc.imp fun {_ _} h ↦ neg_lt_neg h
    obtain ⟨seg_n, hmap_n, hq_n, hch_n, hsl_n, _⟩ :=
      exists_chooseSeg_inc (ys.map (-·)) none hx hneg_chain (fun _ ↦ rfl) (fun _ h ↦ by cases h)
    let seg := seg_n.map (fun p : ℝ × ℝ ↦ (p.1, -p.2))
    have hmap_s : seg.map Prod.snd = ys := by
      dsimp only [seg]
      rw [List.map_map, show (Prod.snd ∘ fun p : ℝ × ℝ ↦ (p.1, -p.2)) = ((-·) ∘ Prod.snd) from rfl,
        ← List.map_map, hmap_n, List.map_map]; simp
    have hmap_eq : (a :: seg ++ [b]) =
        ((a.1, -a.2) :: seg_n ++ [(b.1, -b.2)]).map (fun p : ℝ × ℝ ↦ (p.1, -p.2)) := by
      simp [seg, List.map_append]
    have hch_s : (a :: seg ++ [b]).IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ q.2 < p.2) := by
      rw [hmap_eq, List.isChain_map]; exact hch_n.imp fun {_ _} hpq ↦ ⟨hpq.1, neg_lt_neg hpq.2⟩
    refine ⟨seg, hmap_s, fun p hp ↦ ?_, hch_s, hmap_eq ▸ hasUnequalAdjSlopes_map_neg hsl_n⟩
    rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩; exact hq_n p' hp'
  · simp only [↓reduceIte] at hdir hinc ⊢
    obtain ⟨seg, hmap, hq, hch, hsl, _⟩ :=
      exists_chooseSeg_inc ys none hx hinc (fun _ ↦ rfl) (fun _ h ↦ by cases h)
    exact ⟨seg, hmap, hq, hch, hsl⟩

/-- Construct an evenly spaced `qPiSet`-grid in `(0, 1)` of size `2 * N + 2` with step `< δ / 2`.
-/
theorem exists_qPiSet_grid (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (p : Fin (2 * N + 2) → ℝ), 0 < N ∧ StrictMono p ∧
      (∀ i, p i ∈ qPiSet) ∧ 0 < p 0 ∧ p (Fin.last (2 * N + 1)) < 1 ∧
      p 0 < δ / 2 ∧ 1 - p (Fin.last (2 * N + 1)) < δ / 2 ∧
      ∀ i : Fin (2 * N + 1), p i.succ - p i.castSucc < δ / 2 := by
  let N : ℕ := Nat.ceil (2 / δ) + 1
  have hNge : 2 / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let step : ℝ := 1 / ((2 * N + 3 : ℕ) : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ / 4 := by
    have h4 : 4 / δ < ((2 * N + 3 : ℕ) : ℝ) := by
      push_cast; linarith [show (4 : ℝ) / δ = 2 * (2 / δ) by ring]
    rw [div_lt_iff₀ hδ] at h4
    dsimp only [step]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let f : Fin (2 * N + 2) → ℝ := fun i ↦
    Classical.choose (exists_qPiSet_mem_Ioo_avoiding
      (a := ((i.val : ℝ) + 1 / 4) * step) (b := ((i.val : ℝ) + 3 / 4) * step) (by nlinarith) ∅)
  have hf_spec (i : Fin (2 * N + 2)) :
      f i ∈ Set.Ioo (((i.val : ℝ) + 1 / 4) * step) (((i.val : ℝ) + 3 / 4) * step) ∧
        f i ∈ qPiSet :=
    let h := Classical.choose_spec (exists_qPiSet_mem_Ioo_avoiding
      (a := ((i.val : ℝ) + 1 / 4) * step) (b := ((i.val : ℝ) + 3 / 4) * step) (by nlinarith) ∅)
    ⟨h.1, h.2.1⟩
  have hstrict : StrictMono f := fun i j hij ↦ by
    have hij' : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast Fin.lt_def.mp hij
    nlinarith [(hf_spec i).1.2, (hf_spec j).1.1]
  have hfull : ((2 * N + 3 : ℕ) : ℝ) * step = 1 := mul_one_div_cancel (by positivity)
  have hle23 : ((2 * N + 1 : ℕ) : ℝ) + 3 / 4 < ((2 * N + 3 : ℕ) : ℝ) := by
    push_cast; linarith
  refine ⟨N, f, Nat.succ_pos _, hstrict, fun i ↦ (hf_spec i).2, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := (hf_spec 0).1.1; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add] at h0
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hstep_pos]
  · have hlast := (hf_spec (Fin.last (2 * N + 1))).1.2; simp only [Fin.val_last] at hlast
    exact hlast.trans (by nlinarith [hfull, hstep_pos, hle23])
  · have h0 := (hf_spec 0).1.2; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add] at h0
    linarith
  · have hlast := (hf_spec (Fin.last (2 * N + 1))).1.1; simp only [Fin.val_last] at hlast
    have hsub : 1 - (((2 * N + 1 : ℕ) : ℝ) + 1 / 4) * step = (7 / 4) * step := by
      nth_rw 1 [← hfull]; push_cast; ring
    linarith
  · intro i
    have h1 := (hf_spec i.castSucc).1.1; have h2 := (hf_spec i.succ).1.2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    have hdiff : (((i.val : ℝ) + 1 + 3 / 4) * step) - (((i.val : ℝ) + 1 / 4) * step) =
        (3 / 2) * step := by ring
    linarith

private def BlockGood (S₀ : Set ℝ) (a : ℝ × ℝ) (seg : List (ℝ × ℝ))
    (b : ℝ × ℝ) (pos : Bool) : Prop :=
  ((a :: seg ++ [b]).IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ (if pos then p.2 < q.2 else q.2 < p.2)))
  ∧ HasUnequalAdjSlopes (a :: seg ++ [b])
  ∧ (∀ p ∈ seg, p.1 ∈ qPiSet ∧ Int.fract p.2 ∈ S₀)
  ∧ (∀ i (hi : i + 1 < (a :: seg ++ [b]).length),
      ∀ y ∈ Set.uIoo (a :: seg ++ [b])[i].2 (a :: seg ++ [b])[i + 1].2, Int.fract y ∉ S₀)
  ∧ ∀ p ∈ a :: seg ++ [b], p.1 ∈ Set.Icc a.1 b.1 ∧ p.2 ∈ Set.uIcc a.2 b.2

private lemma exists_buildMonoBlock (S₀ : Finset ℝ) (hS₀ : ∀ s ∈ S₀, s ∈ Set.Ico (0 : ℝ) 1)
    {a b : ℝ × ℝ} {pos : Bool} (hx : a.1 < b.1)
    (hdir : if pos then a.2 < b.2 else b.2 < a.2) :
    ∃ seg : List (ℝ × ℝ), BlockGood (S₀ : Set ℝ) a seg b pos := by
  classical
  let YFin : Finset ℝ :=
    ((S₀ ×ˢ (Finset.Icc ⌊min a.2 b.2⌋ ⌈max a.2 b.2⌉)).image
      (fun p ↦ p.1 + (p.2 : ℝ))).filter (· ∈ Set.uIoo a.2 b.2)
  have hY_mem (y : ℝ) : y ∈ YFin ↔ y ∈ Set.uIoo a.2 b.2 ∧ Int.fract y ∈ (S₀ : Set ℝ) := by
    simp only [YFin, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_coe, Set.uIoo, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨s, n⟩, ⟨hs, _, _⟩, rfl⟩, hyu⟩
      have hs01 := hS₀ s hs
      refine ⟨hyu, ?_⟩
      rwa [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith [hs01.1], by linarith [hs01.2]⟩,
        add_sub_cancel_right]
    · rintro ⟨hyu, hyS⟩
      have hceil : ⌊y⌋ ≤ ⌈max a.2 b.2⌉ := by
        exact_mod_cast (Int.floor_le y).trans (hyu.2.le.trans (Int.le_ceil _))
      exact ⟨⟨(Int.fract y, ⌊y⌋), ⟨hyS, Int.floor_mono hyu.1.le, hceil⟩,
        Int.fract_add_floor y⟩, hyu⟩
  let ys : List ℝ := if pos then YFin.sort (· ≤ ·) else YFin.sort (· ≥ ·)
  have hys_mem (y : ℝ) : y ∈ ys ↔ y ∈ YFin := by dsimp only [ys]; cases pos <;> simp
  have hchain : if pos then (a.2 :: ys ++ [b.2]).IsChain (· < ·)
                else (a.2 :: ys ++ [b.2]).IsChain (· > ·) := by
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdir ⊢
      have hbnd : ∀ y ∈ ys, b.2 < y ∧ y < a.2 := fun y hy ↦ by
        simpa [Set.uIoo_of_gt hdir] using ((hY_mem y).mp ((hys_mem y).mp hy)).1
      refine (List.pairwise_cons.mpr ⟨fun y hy' ↦ ?_,
        List.pairwise_append.mpr ⟨(show ys = YFin.sort (· ≥ ·) from rfl) ▸
          YFin.sortedGT_sort.pairwise, List.pairwise_singleton _ _,
          fun y hy z hz ↦ (List.mem_singleton.mp hz) ▸ (hbnd y hy).1⟩⟩).isChain
      rcases List.mem_append.mp hy' with hy' | hy'
      exacts [(hbnd y hy').2, (List.mem_singleton.mp hy') ▸ hdir]
    · simp only [↓reduceIte] at hdir ⊢
      have hbnd : ∀ y ∈ ys, a.2 < y ∧ y < b.2 := fun y hy ↦ by
        simpa [Set.uIoo_of_lt hdir] using ((hY_mem y).mp ((hys_mem y).mp hy)).1
      refine (List.pairwise_cons.mpr ⟨fun y hy' ↦ ?_,
        List.pairwise_append.mpr ⟨(show ys = YFin.sort (· ≤ ·) from rfl) ▸
          YFin.sortedLT_sort.pairwise, List.pairwise_singleton _ _,
          fun y hy z hz ↦ (List.mem_singleton.mp hz) ▸ (hbnd y hy).2⟩⟩).isChain
      rcases List.mem_append.mp hy' with hy' | hy'
      exacts [(hbnd y hy').1, (List.mem_singleton.mp hy') ▸ hdir]
  obtain ⟨seg, hmap, hq, hch, hsl⟩ := exists_chooseSeg_mono hx hdir hchain
  let L := a :: seg ++ [b]
  have hpair := pairwise_of_isChain_trans hch (fun {p q r} hpq hqr ↦ ⟨hpq.1.trans hqr.1, by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpq hqr ⊢
    exacts [hqr.2.trans hpq.2, hpq.2.trans hqr.2]⟩)
  have hget := List.pairwise_iff_getElem.mp hpair
  have hget_le : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      L[i].1 ≤ L[j].1 ∧ (if pos then L[i].2 ≤ L[j].2 else L[j].2 ≤ L[i].2) := fun hi hj hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨le_rfl, by cases pos <;> simp⟩
    · have h := hget _ _ hi hj hlt
      refine ⟨h.1.le, ?_⟩
      cases hp_b : pos <;> simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h.2.le
  have hlen : L.length = seg.length + 2 := by simp [L]
  have hmem_bounds : ∀ p ∈ L, p.1 ∈ Set.Icc a.1 b.1 ∧ p.2 ∈ Set.uIcc a.2 b.2 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have h0 : L[0]'(by omega) = a := rfl
    have hl : L[seg.length + 1]'(by omega) = b := by simp [L]
    have hlo := hget_le (by omega : 0 < L.length) hj (Nat.zero_le j)
    have hhi := hget_le hj (by omega : seg.length + 1 < L.length) (by omega)
    rw [h0] at hlo; rw [hl] at hhi
    refine ⟨⟨hlo.1, hhi.1⟩, ?_⟩
    cases hp_b : pos <;> simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at hdir hlo hhi
    · rw [Set.uIcc_of_gt hdir]; exact ⟨hhi.2, hlo.2⟩
    · rw [Set.uIcc_of_lt hdir]; exact ⟨hlo.2, hhi.2⟩
  refine ⟨seg, hch, hsl, fun p hp ↦ ⟨hq p hp, ?_⟩, fun i hi y hy hyS ↦ ?_, hmem_bounds⟩
  · exact ((hY_mem p.2).mp ((hys_mem p.2).mp (hmap ▸ List.mem_map_of_mem hp))).2
  · have hi_lt : i < L.length := by change i + 1 < L.length at hi; omega
    have hi1_lt : i + 1 < L.length := hi
    have hi_edge := (hget i (i + 1) hi_lt hi1_lt (Nat.lt_succ_self i)).2
    have hlo0 := (hget_le (by omega : 0 < L.length) hi_lt (Nat.zero_le i)).2
    have hhi1 := (hget_le hi1_lt (by omega : seg.length + 1 < L.length) (by omega)).2
    have h0 : L[0]'(by omega) = a := rfl
    have hl : L[seg.length + 1]'(by omega) = b := by simp [L]
    rw [h0] at hlo0; rw [hl] at hhi1
    have hy_u : y ∈ Set.uIoo a.2 b.2 := by
      cases hp_b : pos <;>
        simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at hdir hi_edge hlo0 hhi1
      · rw [Set.uIoo_of_gt hi_edge] at hy; rw [Set.uIoo_of_gt hdir]
        exact ⟨lt_of_le_of_lt hhi1 hy.1, lt_of_lt_of_le hy.2 hlo0⟩
      · rw [Set.uIoo_of_lt hi_edge] at hy; rw [Set.uIoo_of_lt hdir]
        exact ⟨lt_of_le_of_lt hlo0 hy.1, lt_of_lt_of_le hy.2 hhi1⟩
    obtain ⟨q, hq_mem, hqy⟩ :=
      List.mem_map.mp (hmap ▸ (hys_mem y).mpr ((hY_mem y).mpr ⟨hy_u, hyS⟩))
    obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq_mem
    have hLj : L[k + 1]'(by omega) = seg[k] := by dsimp only [L]; simp [List.getElem_append_left hk]
    have hseg_y : L[k + 1].2 = y := by rw [hLj, hqk, hqy]
    rcases le_or_gt (k + 1) i with hki | hik
    · have h1 := (hget_le (by omega : k + 1 < L.length) hi_lt hki).2
      rw [hseg_y] at h1
      cases hp_b : pos <;> simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at hi_edge h1
      · rw [Set.uIoo_of_gt hi_edge] at hy; linarith [hy.2]
      · rw [Set.uIoo_of_lt hi_edge] at hy; linarith [hy.1]
    · have h1 := (hget_le hi1_lt (by omega : k + 1 < L.length) (by omega)).2
      rw [hseg_y] at h1
      cases hp_b : pos <;> simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at hi_edge h1
      · rw [Set.uIoo_of_gt hi_edge] at hy; linarith [hy.1]
      · rw [Set.uIoo_of_lt hi_edge] at hy; linarith [hy.2]

private lemma segSlope_prod {p q r : ℝ × ℝ} {pos₁ pos₂ : Bool}
    (hpq : p.1 < q.1 ∧ (if pos₁ then p.2 < q.2 else q.2 < p.2))
    (hqr : q.1 < r.1 ∧ (if pos₂ then q.2 < r.2 else r.2 < q.2)) (hne : pos₁ ≠ pos₂) :
    segSlope p q * segSlope q r < 0 ∧ segSlope p q ≠ segSlope q r := by
  have h1 : 0 < q.1 - p.1 := sub_pos.mpr hpq.1
  have h2 : 0 < r.1 - q.1 := sub_pos.mpr hqr.1
  dsimp only [segSlope]
  have hprod : ((q.2 - p.2) / (q.1 - p.1)) * ((r.2 - q.2) / (r.1 - q.1)) < 0 := by
    cases pos₁ <;> cases pos₂ <;> simp only [ne_eq, not_true_eq_false] at hne
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpq hqr
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hpq.2) h1)
        (div_pos (sub_pos.mpr hqr.2) h2)
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpq hqr
      exact mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hpq.2) h1)
        (div_neg_of_neg_of_pos (sub_neg.mpr hqr.2) h2)
  exact ⟨hprod, fun heq ↦ (mul_self_nonneg ((r.2 - q.2) / (r.1 - q.1))).not_gt (heq ▸ hprod)⟩

private def ChainPrefixProp (S₀ : Set ℝ) (sk : ℕ → ℝ × ℝ) (pos : ℕ → Bool)
    (k : ℕ) (L : List (ℝ × ℝ)) : Prop :=
  ∃ hlen : 2 ≤ L.length,
    L[0] = sk 0 ∧ L[1] = sk 1 ∧ L[L.length - 1] = sk (k + 1) ∧
    (L[L.length - 2].1 < L[L.length - 1].1 ∧
      if pos k then L[L.length - 2].2 < L[L.length - 1].2
      else L[L.length - 1].2 < L[L.length - 2].2) ∧
    L.IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ p.2 ≠ q.2 ∧
      (∀ y ∈ Set.uIoo p.2 q.2, Int.fract y ∉ S₀) ∧
      ∃ r ≤ k, p.1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧ q.1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
        p.2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 ∧ q.2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2) ∧
    (∀ i (hi : i + 2 < L.length),
      L[i + 1].1 ∈ qPiSet ∧ Int.fract L[i + 1].2 ∈ S₀ ∧
        segSlope L[i] L[i + 1] ≠ segSlope L[i + 1] L[i + 2]) ∧
    ∀ r, 1 ≤ r → r ≤ k → ∃ i, ∃ hi : i + 2 < L.length,
      L[i + 1] = sk r ∧ segSlope L[i] L[i + 1] * segSlope L[i + 1] L[i + 2] < 0

private lemma l7_append_block {S₀ : Set ℝ} {sk : ℕ → ℝ × ℝ} {pos : ℕ → Bool} {k : ℕ}
    {L seg : List (ℝ × ℝ)} (hL : ChainPrefixProp S₀ sk pos k L)
    (hbg : BlockGood S₀ (sk (k + 1)) seg (sk (k + 2)) (pos (k + 1)))
    (hpos : pos (k + 1) ≠ pos k) (hqPi : (sk (k + 1)).1 ∈ qPiSet)
    (hS0 : Int.fract (sk (k + 1)).2 ∈ S₀) :
    ChainPrefixProp S₀ sk pos (k + 1) (L ++ seg ++ [sk (k + 2)]) := by
  obtain ⟨hLlen, hL0, hL1, hLlast, hLdir, hLch, hLtrip, hLbnd⟩ := hL
  let L₀ := L.dropLast; let B := sk (k + 1) :: seg ++ [sk (k + 2)]
  have hL_eq : L = L₀ ++ [sk (k + 1)] := by
    have hne : L ≠ [] := fun h ↦ by simp [h] at hLlen
    calc L = L₀ ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
      _ = L₀ ++ [sk (k + 1)] := by rw [List.getLast_eq_getElem, hLlast]
  have hL0_len : L₀.length = L.length - 1 := by simp [L₀]
  have hB_len : B.length = seg.length + 2 := by simp [B]
  let L' := L ++ seg ++ [sk (k + 2)]
  have hL'_eq : L' = L₀ ++ B := by simp [L', B, hL_eq, List.append_assoc]
  have hL'_len : L'.length = L₀.length + B.length := by rw [hL'_eq, List.length_append]
  have hL'_len2 : L'.length = L.length + seg.length + 1 := by
    simp only [L', List.length_append, List.length_singleton]
  change ChainPrefixProp S₀ sk pos (k + 1) L'
  have hL'_L : ∀ i (hi : i < L.length), L'[i]'(by omega) = L[i]'hi := fun i hi ↦ by
    have h1 : L' = L ++ (seg ++ [sk (k + 2)]) := List.append_assoc L seg [sk (k + 2)]
    exact (List.getElem_of_eq h1 (by omega : i < L'.length)).trans (List.getElem_append_left hi)
  have hL'_B : ∀ j (hj : j < B.length), L'[L₀.length + j]'(by omega) = B[j]'hj := fun j hj ↦
    (List.getElem_of_eq hL'_eq (by omega : L₀.length + j < L'.length)).trans
      (by rw [List.getElem_append_right (Nat.le_add_right L₀.length j)]; simp)
  have hL_ch_mono : (L₀ ++ [sk (k + 1)]).IsChain
      (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ p.2 ≠ q.2 ∧
        (∀ y ∈ Set.uIoo p.2 q.2, Int.fract y ∉ S₀) ∧
        ∃ r ≤ k + 1, p.1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          q.1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          p.2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 ∧
          q.2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2) := by
    rw [← hL_eq]
    exact hLch.imp fun {_ _} h ↦
      ⟨h.1, h.2.1, h.2.2.1, let ⟨r, hr, h4⟩ := h.2.2.2; ⟨r, by omega, h4⟩⟩
  have hB_edge : ∀ i (hi : i + 1 < B.length),
      B[i].1 < B[i + 1].1 ∧ B[i].2 ≠ B[i + 1].2 ∧
        (∀ y ∈ Set.uIoo B[i].2 B[i + 1].2, Int.fract y ∉ S₀) ∧
        ∃ r ≤ k + 1, B[i].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          B[i + 1].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          B[i].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 ∧
          B[i + 1].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 := fun i hi ↦ by
    have hi0 : i < B.length := Nat.lt_of_succ_lt hi
    have h0 := hbg.1.getElem i hi
    refine ⟨h0.1, ?_, hbg.2.2.2.1 i hi, k + 1, le_rfl,
      (hbg.2.2.2.2 B[i] (List.getElem_mem hi0)).1, (hbg.2.2.2.2 B[i + 1] (List.getElem_mem hi)).1,
      (hbg.2.2.2.2 B[i] (List.getElem_mem hi0)).2, (hbg.2.2.2.2 B[i + 1] (List.getElem_mem hi)).2⟩
    cases hp_b : pos (k + 1) <;> simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at h0
    exacts [h0.2.ne', h0.2.ne]
  have hL'_ch : L'.IsChain _ :=
    hL'_eq ▸ isChain_append_singleton (L₁ := L₀) hL_ch_mono (List.isChain_iff_getElem.mpr hB_edge)
  have hsp_mid := segSlope_prod (by simpa [hLlast] using hLdir)
    (by simpa using hbg.1.getElem 0 (by simp)) hpos.symm
  have hL'_dir : L'[L'.length - 2].1 < L'[L'.length - 1].1 ∧
      if pos (k + 1) then L'[L'.length - 2].2 < L'[L'.length - 1].2
      else L'[L'.length - 1].2 < L'[L'.length - 2].2 := by
    have heq1 : L'[L'.length - 2]'(by omega) = B[seg.length]'(by omega) := by
      simpa [show L₀.length + seg.length = L'.length - 2 by omega] using hL'_B seg.length (by omega)
    have heq2 : L'[L'.length - 1]'(by omega) = B[seg.length + 1]'(by omega) := by
      simpa [show L₀.length + (seg.length + 1) = L'.length - 1 by omega] using
        hL'_B (seg.length + 1) (by omega)
    rw [heq1, heq2]; exact hbg.1.getElem seg.length (by simp)
  have hL'_trip : ∀ i (hi : i + 2 < L'.length), L'[i + 1].1 ∈ qPiSet ∧ Int.fract L'[i + 1].2 ∈ S₀ ∧
      segSlope L'[i] L'[i + 1] ≠ segSlope L'[i + 1] L'[i + 2] := fun i hi ↦ by
    rcases lt_trichotomy (i + 2) L.length with hlt | heq | hgt
    · rw [hL'_L i (by omega), hL'_L (i + 1) (by omega), hL'_L (i + 2) hlt]; exact hLtrip i hlt
    · have hi0 : i = L.length - 2 := by omega
      have h0 : L'[i]'(by omega) = L[L.length - 2] := by rw [hL'_L i (by omega)]; simp [hi0]
      have h1 : L'[i + 1]'(by omega) = sk (k + 1) := by
        rw [hL'_L (i + 1) (by omega)]
        simp [hi0, show L.length - 2 + 1 = L.length - 1 by omega, hLlast]
      have h2 : L'[i + 2]'(by omega) = B[1] := by
        simpa [show L₀.length + 1 = i + 2 by omega] using hL'_B 1 (by omega)
      rw [h0, h1, h2]; exact ⟨hqPi, hS0, hsp_mid.2⟩
    · have hj : L₀.length ≤ i := by omega
      have hsub_lt : i - L₀.length < seg.length := by omega
      have he0 : L'[i]'(by omega) = B[i - L₀.length]'(by omega) := by
        simpa [Nat.add_sub_of_le hj] using hL'_B (i - L₀.length) (by omega)
      have he1 : L'[i + 1]'(by omega) = B[i - L₀.length + 1]'(by omega) := by
        simpa [show L₀.length + (i - L₀.length + 1) = i + 1 by omega] using
          hL'_B (i - L₀.length + 1) (by omega)
      have he2 : L'[i + 2]'(by omega) = B[i - L₀.length + 2]'(by omega) := by
        simpa [show L₀.length + (i - L₀.length + 2) = i + 2 by omega] using
          hL'_B (i - L₀.length + 2) (by omega)
      rw [he0, he1, he2]
      have hmem : B[i - L₀.length + 1]'(by omega) ∈ seg := by simp [B, hsub_lt]
      exact ⟨(hbg.2.2.1 _ hmem).1, (hbg.2.2.1 _ hmem).2,
        hbg.2.1 (i - L₀.length) (by simp; omega)⟩
  refine ⟨by omega, hL'_L 0 (by omega) ▸ hL0, hL'_L 1 (by omega) ▸ hL1, ?_, hL'_dir, hL'_ch,
    hL'_trip, fun r hr1 hr2 ↦ ?_⟩
  · have hB_last : B[B.length - 1]'(by omega) = sk (k + 2) := by simp [B, List.getElem_append_right]
    have hget := hL'_B (B.length - 1) (by omega)
    simp only [show L'.length - 1 = L₀.length + (B.length - 1) by omega]
    exact hget.trans hB_last
  · rcases eq_or_lt_of_le hr2 with rfl | hlt
    · refine ⟨L.length - 2, by omega, ?_, ?_⟩
      · rw [hL'_L (L.length - 2 + 1) (by omega)]
        simp [show L.length - 2 + 1 = L.length - 1 by omega, hLlast]
      · have h0 : L'[L.length - 2]'(by omega) = L[L.length - 2] := hL'_L _ (by omega)
        have h1 : L'[L.length - 2 + 1]'(by omega) = sk (k + 1) := by
          rw [hL'_L _ (by omega)]; simp [show L.length - 2 + 1 = L.length - 1 by omega, hLlast]
        have h2 : L'[L.length - 2 + 2]'(by omega) = B[1] := by
          simpa [show L₀.length + 1 = L.length - 2 + 2 by omega] using hL'_B 1 (by omega)
        rw [h0, h1, h2]; exact hsp_mid.1
    · obtain ⟨i, hi, heq, hneg⟩ := hLbnd r hr1 (Nat.lt_succ_iff.mp hlt)
      refine ⟨i, by omega, (hL'_L (i + 1) (by omega)).trans heq, ?_⟩
      rwa [hL'_L i (by omega), hL'_L (i + 1) (by omega), hL'_L (i + 2) hi]

/-- Build a monotone piecewise-linear skeleton `L` joining `(sk 0), ..., (sk (K + 1))` while
inserting `qPiSet`-abscissa preimages of `S₀` with unequal adjacent slopes (`Lemma l:7`). -/
theorem l7_build_chain (S₀ : Finset ℝ) (hS₀ : ∀ s ∈ S₀, s ∈ Set.Ico (0 : ℝ) 1)
    {K : ℕ} (hK : 1 ≤ K) (sk : ℕ → ℝ × ℝ) (pos : ℕ → Bool)
    (hsk_step : ∀ k ≤ K, (sk k).1 < (sk (k + 1)).1 ∧
      if pos k then (sk k).2 < (sk (k + 1)).2 else (sk (k + 1)).2 < (sk k).2)
    (hpos_alt : ∀ k < K, pos (k + 1) ≠ pos k) (hsk_qPi : ∀ k < K, (sk (k + 1)).1 ∈ qPiSet)
    (hsk_S0 : ∀ k < K, Int.fract (sk (k + 1)).2 ∈ (S₀ : Set ℝ))
    (havoid_first : ∀ y ∈ Set.uIoo (sk 0).2 (sk 1).2, Int.fract y ∉ (S₀ : Set ℝ))
    (havoid_last : ∀ y ∈ Set.uIoo (sk K).2 (sk (K + 1)).2, Int.fract y ∉ (S₀ : Set ℝ)) :
    ∃ (L : List (ℝ × ℝ)) (_ : 3 ≤ L.length),
      L[0] = sk 0 ∧ L[1] = sk 1 ∧ L[L.length - 2] = sk K ∧ L[L.length - 1] = sk (K + 1) ∧
      L.IsChain (fun p q : ℝ × ℝ ↦ p.1 < q.1 ∧ p.2 ≠ q.2) ∧
      (∀ i (hi : i + 1 < L.length),
        (∀ y ∈ Set.uIoo L[i].2 L[i + 1].2, Int.fract y ∉ (S₀ : Set ℝ)) ∧
        ∃ r ≤ K, L[i].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          L[i + 1].1 ∈ Set.Icc (sk r).1 (sk (r + 1)).1 ∧
          L[i].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2 ∧
          L[i + 1].2 ∈ Set.uIcc (sk r).2 (sk (r + 1)).2) ∧
      (∀ i (hi : i + 2 < L.length), L[i + 1].1 ∈ qPiSet ∧ Int.fract L[i + 1].2 ∈ (S₀ : Set ℝ) ∧
        segSlope L[i] L[i + 1] ≠ segSlope L[i + 1] L[i + 2]) ∧
      ∀ r, 1 ≤ r → r ≤ K → ∃ i, ∃ hi : i + 2 < L.length,
        L[i + 1] = sk r ∧ segSlope L[i] L[i + 1] * segSlope L[i + 1] L[i + 2] < 0 := by
  have hbase : ChainPrefixProp (S₀ : Set ℝ) sk pos 0 [sk 0, sk 1] := by
    have hk0 := hsk_step 0 (Nat.zero_le K)
    refine ⟨le_rfl, rfl, rfl, rfl, hk0, ?_, fun i hi ↦ by simp at hi, fun r hr1 hr2 ↦ by omega⟩
    refine List.IsChain.cons_cons ⟨hk0.1, ?_, havoid_first, 0, le_rfl,
      ⟨le_rfl, hk0.1.le⟩, ⟨hk0.1.le, le_rfl⟩, Set.left_mem_uIcc, Set.right_mem_uIcc⟩
      (List.isChain_singleton _)
    cases hp : pos 0 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hk0
    exacts [hk0.2.ne', hk0.2.ne]
  have hsuff : ∀ k ≤ K - 1, ∃ L : List (ℝ × ℝ), ChainPrefixProp (S₀ : Set ℝ) sk pos k L := by
    intro k; induction k with
    | zero => intro _; exact ⟨[sk 0, sk 1], hbase⟩
    | succ k ih =>
      intro hk; obtain ⟨L, hL⟩ := ih (Nat.le_of_succ_le hk)
      have hst := hsk_step (k + 1) (by omega)
      obtain ⟨seg, hbg⟩ := exists_buildMonoBlock S₀ hS₀ hst.1 hst.2
      exact ⟨L ++ seg ++ [sk (k + 2)],
        l7_append_block hL hbg (hpos_alt k (by omega)) (hsk_qPi k (by omega)) (hsk_S0 k (by omega))⟩
  obtain ⟨L₀, hL₀⟩ := hsuff (K - 1) le_rfl
  have hKeq : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have hKeq2 : K - 1 + 2 = K + 1 := by omega
  have hkK := hsk_step K le_rfl
  have hbgK : BlockGood (S₀ : Set ℝ) (sk (K - 1 + 1)) [] (sk (K - 1 + 2)) (pos (K - 1 + 1)) := by
    rw [hKeq, hKeq2]
    refine ⟨by simp [hkK.1, hkK.2], fun i hi ↦ by simp at hi, fun _ h ↦ by simp at h,
      fun i hi y hy ↦ ?_, fun p hp ↦ ?_⟩
    · obtain rfl : i = 0 := by simp at hi; omega
      exact havoid_last y hy
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      exacts [⟨⟨le_rfl, hkK.1.le⟩, Set.left_mem_uIcc⟩, ⟨⟨hkK.1.le, le_rfl⟩, Set.right_mem_uIcc⟩]
  have hL' := l7_append_block hL₀ hbgK (hKeq ▸ hpos_alt (K - 1) (by omega))
    (hKeq ▸ hsk_qPi (K - 1) (by omega)) (hKeq ▸ hsk_S0 (K - 1) (by omega))
  rw [hKeq, hKeq2] at hL'
  obtain ⟨hLlen, hL0, hL1, hLlast, _, hLch, hLtrip, hLbnd⟩ := hL'
  let L := L₀ ++ [] ++ [sk (K + 1)]
  have hLlen3 : 3 ≤ L.length := by
    have := hL₀.1; simp only [L, List.length_append, List.length_nil, List.length_singleton]; omega
  have hLm2 : L[L.length - 2]'(by omega) = sk K := by
    have hL02 : 2 ≤ L₀.length := hL₀.1
    have hlt : L.length - 2 < L.length := by
      simp only [L, List.length_append, List.length_nil, List.length_singleton]; omega
    have hget := List.getElem_of_eq (show L = L₀ ++ [sk (K + 1)] by simp [L]) hlt
    rw [hget]
    simpa [show L.length - 2 = L₀.length - 1 by simp [L],
      List.getElem_append_left (show L₀.length - 1 < L₀.length by omega), hKeq] using hL₀.2.2.2.1
  refine ⟨L, hLlen3, hL0, hL1, hLm2, hLlast, hLch.imp fun {_ _} h ↦ ⟨h.1, h.2.1⟩, fun i hi ↦ ?_,
    hLtrip, hLbnd⟩
  have hget := (List.isChain_iff_getElem.mp hLch) i hi; exact ⟨hget.2.2.1, hget.2.2.2⟩

end ZigzagChainHelpers

end Papers.arxiv_2104_03999
