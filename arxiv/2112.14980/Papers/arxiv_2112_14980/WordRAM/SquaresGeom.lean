module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.Combinatorics
public import Papers.arxiv_2112_14980.WordRAM.PointEncoding
public import Papers.arxiv_2112_14980.WordRAM.BatchLookup

/-!
# Geometric Correctness, Deduplication, and Row-Size Bound for Square Enumeration

Pure mathematical bridge between the two-stage short-column / long-column-row pair streams of
Section 2 (`main.tex:189–206`) and the canonical set `squaresIn (embedIntSet P.toFinset)`.

## Main definitions

* `sqColCard`, `sqIsShortCol`: column cardinality and short-column predicate `≤ ⌊√n⌋`.
* `squareOfVerts`: canonical 4-vertex axis-parallel square `{pt2 x y, …, pt2 (x+δ) (y+δ)}`.
* `stage0DecodedPair`, `stage1DecodedPair`: decoded square list emitted per Stage 0 / Stage 1 pair.

## Main results

* `squareOfVerts_injective`, `mem_squaresIn_iff_squareOfVerts`: exact vertex characterization.
* `squares_decoded_nodup_and_eq`: `Nodup` and exact set equality with `squaresIn`.
* `stage1_row_card_le_sqrt`: every row of long-column points has cardinality `≤ ⌊√n⌋`.
* `allPairsFrom_nodup_and_mem`: `Nodup` and exact pair membership for `allPairsFrom`.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Column Cardinality and Canonical Integer Squares -/

/-- Number of points of `P` lying on the vertical column `X = x`. -/
@[expose] def sqColCard (P : List (Fin 2 → ℤ)) (x : ℤ) : ℕ :=
  (Finset.univ.filter (fun p : Fin P.length ↦ P[p.1] 0 = x)).card

/-- Short-column predicate (`main.tex:193`): column size `≤ ⌊√n⌋`. -/
@[expose] def sqIsShortCol (P : List (Fin 2 → ℤ)) (x : ℤ) : Prop :=
  sqColCard P x ≤ Nat.sqrt P.length

theorem sqColCard_eq (P : List (Fin 2 → ℤ)) (x : ℤ) :
    sqColCard P x = (Finset.univ.filter (fun p : Fin P.length ↦ P[p.1] 0 = x)).card := rfl

theorem sqIsShortCol_iff (P : List (Fin 2 → ℤ)) (x : ℤ) :
    sqIsShortCol P x ↔ sqColCard P x ≤ Nat.sqrt P.length := Iff.rfl

instance (P : List (Fin 2 → ℤ)) (x : ℤ) : Decidable (sqIsShortCol P x) := by
  unfold sqIsShortCol; infer_instance

/-- Canonical 4-vertex axis-parallel square with bottom-left `(x, y)` and side length `δ`. -/
@[expose] noncomputable def squareOfVerts (x y δ : ℤ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {pt2 (x : ℝ) (y : ℝ), pt2 (x : ℝ) ((y + δ : ℤ) : ℝ),
   pt2 ((x + δ : ℤ) : ℝ) (y : ℝ), pt2 ((x + δ : ℤ) : ℝ) ((y + δ : ℤ) : ℝ)}

theorem squareOfVerts_eq (x y δ : ℤ) :
    squareOfVerts x y δ =
      {pt2 (x : ℝ) (y : ℝ), pt2 (x : ℝ) ((y + δ : ℤ) : ℝ),
       pt2 ((x + δ : ℤ) : ℝ) (y : ℝ), pt2 ((x + δ : ℤ) : ℝ) ((y + δ : ℤ) : ℝ)} := rfl

theorem embedInt_eq_pt2 (p : Fin 2 → ℤ) :
    embedInt p = pt2 (p 0 : ℝ) (p 1 : ℝ) := by
  ext i; fin_cases i <;> simp

theorem squareOfVerts_eq_image (x y δ : ℤ) :
    squareOfVerts x y δ =
      (unitHypercubeVertices 2).image (fun q ↦ (δ : ℝ) • q + pt2 (x : ℝ) (y : ℝ)) := by
  ext v
  simp only [squareOfVerts, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    mem_unitHypercubeVertices_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨embedRat (fun _ ↦ 0), ⟨fun _ ↦ false, by congr 1⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · refine ⟨embedRat ![0, 1], ⟨![false, true], by congr 1; funext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp [add_comm]
    · refine ⟨embedRat ![1, 0], ⟨![true, false], by congr 1; funext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp [add_comm]
    · refine ⟨embedRat ![1, 1], ⟨![true, true], by congr 1; funext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp [add_comm]
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    cases h0 : b 0 <;> cases h1 : b 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, add_comm]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, add_comm]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1, add_comm]

theorem squareOfVerts_injective {x₁ y₁ δ₁ x₂ y₂ δ₂ : ℤ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (heq : squareOfVerts x₁ y₁ δ₁ = squareOfVerts x₂ y₂ δ₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ δ₁ = δ₂ := by
  rw [squareOfVerts_eq_image, squareOfVerts_eq_image] at heq
  have hcard : 2 ≤ (unitHypercubeVertices 2).card := by
    rw [card_unitHypercubeVertices]; decide
  have h1 : (0 : ℝ) < (δ₁ : ℝ) := Int.cast_pos.mpr hδ₁
  have h2 : (0 : ℝ) < (δ₂ : ℝ) := Int.cast_pos.mpr hδ₂
  obtain ⟨hδr, htr⟩ := IsScaledCopy.unique_scale_translate hcard h1 h2 heq
  have hδ : δ₁ = δ₂ := Int.cast_injective hδr
  have hx : x₁ = x₂ := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) htr
    simp only [pt2_zero] at h0; exact Int.cast_injective h0
  have hy : y₁ = y₂ := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) htr
    simp only [pt2_one] at h1; exact Int.cast_injective h1
  exact ⟨hx, hy, hδ⟩

private theorem mem_embedIntSet_toFinset_iff {d : ℕ} {P : List (Fin d → ℤ)}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ embedIntSet P.toFinset ↔ ∃ i : Fin P.length, embedInt P[i.1] = v := by
  simp only [mem_embedIntSet_iff, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨P[i.1], ⟨i.1, i.2, rfl⟩, rfl⟩

theorem mem_squaresIn_iff_squareOfVerts {P : List (Fin 2 → ℤ)}
    {S : Finset (EuclideanSpace ℝ (Fin 2))} :
    S ∈ squaresIn (embedIntSet P.toFinset) ↔
      ∃ x y δ : ℤ, 0 < δ ∧ S = squareOfVerts x y δ ∧
        (∃ a : Fin P.length, P[a.1] 0 = x ∧ P[a.1] 1 = y) ∧
        (∃ b : Fin P.length, P[b.1] 0 = x ∧ P[b.1] 1 = y + δ) ∧
        (∃ c : Fin P.length, P[c.1] 0 = x + δ ∧ P[c.1] 1 = y) ∧
        (∃ e : Fin P.length, P[e.1] 0 = x + δ ∧ P[e.1] 1 = y + δ) := by
  rw [mem_squaresIn_iff]
  constructor
  · rintro ⟨hsub, c, t, hc, rfl⟩
    have h0 : t ∈ embedIntSet P.toFinset := hsub (by
      rw [Finset.mem_image]
      refine ⟨embedRat (fun _ ↦ 0), ?_, by ext i; fin_cases i <;> simp⟩
      rw [mem_unitHypercubeVertices_iff]
      exact ⟨fun _ ↦ false, by congr 1⟩)
    have h01 : c • embedRat ![0, 1] + t ∈ embedIntSet P.toFinset := hsub (by
      rw [Finset.mem_image]
      refine ⟨embedRat ![0, 1], ?_, rfl⟩
      rw [mem_unitHypercubeVertices_iff]
      exact ⟨![false, true], by congr 1; funext i; fin_cases i <;> simp⟩)
    have h10 : c • embedRat ![1, 0] + t ∈ embedIntSet P.toFinset := hsub (by
      rw [Finset.mem_image]
      refine ⟨embedRat ![1, 0], ?_, rfl⟩
      rw [mem_unitHypercubeVertices_iff]
      exact ⟨![true, false], by congr 1; funext i; fin_cases i <;> simp⟩)
    have h11 : c • embedRat ![1, 1] + t ∈ embedIntSet P.toFinset := hsub (by
      rw [Finset.mem_image]
      refine ⟨embedRat ![1, 1], ?_, rfl⟩
      rw [mem_unitHypercubeVertices_iff]
      exact ⟨![true, true], by congr 1; funext i; fin_cases i <;> simp⟩)
    obtain ⟨a, hae⟩ := mem_embedIntSet_toFinset_iff.mp h0
    obtain ⟨b, hbe⟩ := mem_embedIntSet_toFinset_iff.mp h01
    obtain ⟨ci, hce⟩ := mem_embedIntSet_toFinset_iff.mp h10
    obtain ⟨e, hee⟩ := mem_embedIntSet_toFinset_iff.mp h11
    let x := P[a.1] 0
    let y := P[a.1] 1
    let δ := P[ci.1] 0 - x
    have htx : t 0 = (x : ℝ) := by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hae.symm
      simpa [x] using h
    have hty : t 1 = (y : ℝ) := by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hae.symm
      simpa [y] using h
    have hc_eq : c = (δ : ℝ) := by
      have h1 : (P[ci.1] 0 : ℝ) = c + (x : ℝ) := by
        have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hce
        simpa [htx] using h
      simp only [δ, Int.cast_sub]; linarith
    have hδ_pos : 0 < δ := by
      have : (0 : ℝ) < (δ : ℝ) := hc_eq ▸ hc
      exact Int.cast_pos.mp this
    have ht_eq : t = pt2 (x : ℝ) (y : ℝ) := by
      ext i; fin_cases i <;> simp [htx, hty]
    refine ⟨x, y, δ, hδ_pos, ?_, ⟨a, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [squareOfVerts_eq_image, hc_eq, ht_eq]
    · refine ⟨b, ?_, ?_⟩
      · have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hbe
        simpa [htx] using h
      · have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hbe
        simp [hty, hc_eq] at h
        exact @Int.cast_injective ℝ _ _ _ _ (by push_cast; linarith)
    · refine ⟨ci, by omega, ?_⟩
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hce
      simpa [hty] using h
    · refine ⟨e, ?_, ?_⟩
      · have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hee
        simp [htx, hc_eq] at h
        exact @Int.cast_injective ℝ _ _ _ _ (by push_cast; linarith)
      · have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hee
        simp [hty, hc_eq] at h
        exact @Int.cast_injective ℝ _ _ _ _ (by push_cast; linarith)
  · rintro ⟨x, y, δ, hδ, rfl, ⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩,
      ⟨ci, hc0, hc1⟩, ⟨e, he0, he1⟩⟩
    refine ⟨?_, (δ : ℝ), pt2 (x : ℝ) (y : ℝ), Int.cast_pos.mpr hδ, squareOfVerts_eq_image x y δ⟩
    intro v hv
    simp only [squareOfVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rw [mem_embedIntSet_toFinset_iff]
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨a, by rw [embedInt_eq_pt2, ha0, ha1]⟩
    · exact ⟨b, by rw [embedInt_eq_pt2, hb0, hb1]⟩
    · exact ⟨ci, by rw [embedInt_eq_pt2, hc0, hc1]⟩
    · exact ⟨e, by rw [embedInt_eq_pt2, he0, he1]⟩

/-! ### Decoded Pair Outputs, `Nodup`, and Exact Completeness -/

/-- Decoded axis-parallel squares emitted by Stage 0 for a vertical short-column pair `(a, b)`. -/
@[expose] noncomputable def stage0DecodedPair (P : List (Fin 2 → ℤ)) (ab : ℕ × ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin 2))) :=
  if ha : ab.1 < P.length then
    if hb : ab.2 < P.length then
      let x := P[ab.1] 0
      let y₁ := P[ab.1] 1
      let y₂ := P[ab.2] 1
      let δ := y₂ - y₁
      (if (∃ r1 : Fin P.length, P[r1.1] 0 = x + δ ∧ P[r1.1] 1 = y₁) ∧
          (∃ r2 : Fin P.length, P[r2.1] 0 = x + δ ∧ P[r2.1] 1 = y₂) then
        [squareOfVerts x y₁ δ] else []) ++
      (if (∃ l1 : Fin P.length, P[l1.1] 0 = x - δ ∧ P[l1.1] 1 = y₁ ∧
            ¬ sqIsShortCol P (P[l1.1] 0)) ∧
          (∃ l2 : Fin P.length, P[l2.1] 0 = x - δ ∧ P[l2.1] 1 = y₂) then
        [squareOfVerts (x - δ) y₁ δ] else [])
    else []
  else []

/-- Decoded axis-parallel squares emitted by Stage 1 for a horizontal long-column pair `(bl, br)`.
-/
@[expose] noncomputable def stage1DecodedPair (P : List (Fin 2 → ℤ)) (ab : ℕ × ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin 2))) :=
  if ha : ab.1 < P.length then
    if hb : ab.2 < P.length then
      let x₁ := P[ab.1] 0
      let x₂ := P[ab.2] 0
      let y := P[ab.1] 1
      let δ := x₂ - x₁
      if (∃ tl : Fin P.length, P[tl.1] 0 = x₁ ∧ P[tl.1] 1 = y + δ) ∧
         (∃ tr : Fin P.length, P[tr.1] 0 = x₂ ∧ P[tr.1] 1 = y + δ) then
        [squareOfVerts x₁ y δ] else []
    else []
  else []

theorem stage0DecodedPair_eq_of_lt (P : List (Fin 2 → ℤ)) {ab : ℕ × ℕ}
    (ha : ab.1 < P.length) (hb : ab.2 < P.length) :
    stage0DecodedPair P ab =
      let x := P[ab.1] 0
      let y₁ := P[ab.1] 1
      let y₂ := P[ab.2] 1
      let δ := y₂ - y₁
      (if (∃ r1 : Fin P.length, P[r1.1] 0 = x + δ ∧ P[r1.1] 1 = y₁) ∧
          (∃ r2 : Fin P.length, P[r2.1] 0 = x + δ ∧ P[r2.1] 1 = y₂) then
        [squareOfVerts x y₁ δ] else []) ++
      (if (∃ l1 : Fin P.length, P[l1.1] 0 = x - δ ∧ P[l1.1] 1 = y₁ ∧
            ¬ sqIsShortCol P (P[l1.1] 0)) ∧
          (∃ l2 : Fin P.length, P[l2.1] 0 = x - δ ∧ P[l2.1] 1 = y₂) then
        [squareOfVerts (x - δ) y₁ δ] else []) := by
  simp only [stage0DecodedPair, ha, hb, ↓reduceDIte]

theorem stage1DecodedPair_eq_of_lt (P : List (Fin 2 → ℤ)) {ab : ℕ × ℕ}
    (ha : ab.1 < P.length) (hb : ab.2 < P.length) :
    stage1DecodedPair P ab =
      let x₁ := P[ab.1] 0
      let x₂ := P[ab.2] 0
      let y := P[ab.1] 1
      let δ := x₂ - x₁
      if (∃ tl : Fin P.length, P[tl.1] 0 = x₁ ∧ P[tl.1] 1 = y + δ) ∧
         (∃ tr : Fin P.length, P[tr.1] 0 = x₂ ∧ P[tr.1] 1 = y + δ) then
        [squareOfVerts x₁ y δ] else [] := by
  simp only [stage1DecodedPair, ha, hb, ↓reduceDIte]

private theorem getElem_eq_of_coords {P : List (Fin 2 → ℤ)} (hnd : P.Nodup)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (h0 : P[i] 0 = P[j] 0) (h1 : P[i] 1 = P[j] 1) : i = j := by
  have heq : P[i] = P[j] := by funext k; fin_cases k <;> assumption
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem flatMap_nodup_of_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf_nd : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf_nd a (by simp),
      ih hl.2 (fun b hb ↦ hf_nd b (by simp [hb]))
        (fun b hb c hc hne ↦ hdisj b (by simp [hb]) c (by simp [hc]) hne), ?_⟩
    intro x hxa y hyt hxy
    subst hxy
    rw [List.mem_flatMap] at hyt
    rcases hyt with ⟨b, hbt, hxb⟩
    have hne : a ≠ b := fun heq ↦ hl.1 (heq ▸ hbt)
    exact hdisj a (by simp) b (by simp [hbt]) hne x hxa hxb

/-- Main pure-math correctness & deduplication theorem: Stage 0 and Stage 1 streams together emit
every axis-parallel square in `embedIntSet P.toFinset` with zero duplicates. -/
theorem squares_decoded_nodup_and_eq {P : List (Fin 2 → ℤ)} (hnd : P.Nodup)
    {pairs₀ pairs₁ : List (ℕ × ℕ)}
    (hnd₀ : pairs₀.Nodup) (hnd₁ : pairs₁.Nodup)
    (hmem₀ : ∀ ab, ab ∈ pairs₀ ↔
      ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
        P[ab.1] 0 = P[ab.2] 0 ∧ P[ab.1] 1 < P[ab.2] 1 ∧ sqIsShortCol P (P[ab.1] 0))
    (hmem₁ : ∀ ab, ab ∈ pairs₁ ↔
      ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
        P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0 ∧
        ¬ sqIsShortCol P (P[ab.1] 0) ∧ ¬ sqIsShortCol P (P[ab.2] 0)) :
    let decoded := pairs₀.flatMap (stage0DecodedPair P) ++ pairs₁.flatMap (stage1DecodedPair P)
    decoded.Nodup ∧ decoded.toFinset = squaresIn (embedIntSet P.toFinset) := by
  intro decoded
  have hs0_mem : ∀ ab ∈ pairs₀, ∀ S ∈ stage0DecodedPair P ab,
      ∃ ha : ab.1 < P.length, ∃ hb : ab.2 < P.length,
        let x := P[ab.1] 0
        let y₁ := P[ab.1] 1
        let y₂ := P[ab.2] 1
        let δ := y₂ - y₁
        0 < δ ∧
        ((S = squareOfVerts x y₁ δ ∧ sqIsShortCol P x) ∨
         (S = squareOfVerts (x - δ) y₁ δ ∧ ¬ sqIsShortCol P (x - δ) ∧ sqIsShortCol P x)) := by
    intro ab hab S hS
    obtain ⟨ha, hb, hx, hy, hsh⟩ := (hmem₀ ab).mp hab
    simp only [stage0DecodedPair, ha, hb, ↓reduceDIte, List.mem_append] at hS
    refine ⟨ha, hb, by omega, ?_⟩
    rcases hS with hR | hL
    · split_ifs at hR with hcR
      · simp only [List.mem_singleton] at hR; exact Or.inl ⟨hR, hsh⟩
      · simp at hR
    · split_ifs at hL with hcL
      · simp only [List.mem_singleton] at hL
        obtain ⟨⟨l1, hl1x, _, hl1n⟩, _⟩ := hcL
        exact Or.inr ⟨hL, hl1x ▸ hl1n, hsh⟩
      · simp at hL
  have hs1_mem : ∀ ab ∈ pairs₁, ∀ S ∈ stage1DecodedPair P ab,
      ∃ ha : ab.1 < P.length, ∃ hb : ab.2 < P.length,
        let x₁ := P[ab.1] 0
        let x₂ := P[ab.2] 0
        let y := P[ab.1] 1
        let δ := x₂ - x₁
        0 < δ ∧ S = squareOfVerts x₁ y δ ∧ ¬ sqIsShortCol P x₁ ∧ ¬ sqIsShortCol P (x₁ + δ) := by
    intro ab hab S hS
    obtain ⟨ha, hb, hy, hx, hns1, hns2⟩ := (hmem₁ ab).mp hab
    simp only [stage1DecodedPair, ha, hb, ↓reduceDIte] at hS
    split_ifs at hS with hc
    · simp only [List.mem_singleton] at hS
      refine ⟨ha, hb, by omega, hS, hns1, ?_⟩
      have heq : P[ab.1] 0 + (P[ab.2] 0 - P[ab.1] 0) = P[ab.2] 0 := by omega
      rw [heq]; exact hns2
    · simp at hS
  have hnd_s0 : (pairs₀.flatMap (stage0DecodedPair P)).Nodup := by
    apply flatMap_nodup_of_disjoint hnd₀
    · intro ab hab
      obtain ⟨ha, hb, _, hy, hsh⟩ := (hmem₀ ab).mp hab
      simp only [stage0DecodedPair, ha, hb, ↓reduceDIte]
      split_ifs with hR hL
      · rw [List.nodup_append]
        refine ⟨by simp, by simp, fun S hSR T hSL hST ↦ ?_⟩
        subst hST
        simp only [List.mem_singleton] at hSR hSL
        subst hSR
        obtain ⟨hxeq, _, _⟩ := squareOfVerts_injective (by omega) (by omega) hSL
        omega
      · simp
      · simp
      · simp
    · intro ab₁ hab₁ ab₂ hab₂ hne S hS₁ hS₂
      obtain ⟨ha₁, hb₁, hδ₁, hC₁⟩ := hs0_mem ab₁ hab₁ S hS₁
      obtain ⟨ha₂, hb₂, hδ₂, hC₂⟩ := hs0_mem ab₂ hab₂ S hS₂
      obtain ⟨_, _, hx₁, _, _⟩ := (hmem₀ ab₁).mp hab₁
      obtain ⟨_, _, hx₂, _, _⟩ := (hmem₀ ab₂).mp hab₂
      rcases hC₁ with ⟨rfl, hsh₁⟩ | ⟨rfl, hnsh₁, hsh₁⟩ <;>
        rcases hC₂ with ⟨heq, hsh₂⟩ | ⟨heq, hnsh₂, hsh₂⟩
      · obtain ⟨hx, hy, hδ⟩ := squareOfVerts_injective hδ₁ hδ₂ heq
        have h1 : ab₁.1 = ab₂.1 := getElem_eq_of_coords hnd ha₁ ha₂ hx hy
        have h2 : ab₁.2 = ab₂.2 := getElem_eq_of_coords hnd hb₁ hb₂ (by omega) (by omega)
        exact hne (Prod.ext h1 h2)
      · obtain ⟨hx, _, _⟩ := squareOfVerts_injective hδ₁ hδ₂ heq
        exact hnsh₂ (hx ▸ hsh₁)
      · obtain ⟨hx, _, _⟩ := squareOfVerts_injective hδ₁ hδ₂ heq
        exact hnsh₁ (hx.symm ▸ hsh₂)
      · obtain ⟨hx, hy, hδ⟩ := squareOfVerts_injective hδ₁ hδ₂ heq
        have h1 : ab₁.1 = ab₂.1 := getElem_eq_of_coords hnd ha₁ ha₂ (by omega) hy
        have h2 : ab₁.2 = ab₂.2 := getElem_eq_of_coords hnd hb₁ hb₂ (by omega) (by omega)
        exact hne (Prod.ext h1 h2)
  have hnd_s1 : (pairs₁.flatMap (stage1DecodedPair P)).Nodup := by
    apply flatMap_nodup_of_disjoint hnd₁
    · intro ab hab
      obtain ⟨ha, hb, _, _, _, _⟩ := (hmem₁ ab).mp hab
      simp only [stage1DecodedPair, ha, hb, ↓reduceDIte]
      split_ifs <;> simp
    · intro ab₁ hab₁ ab₂ hab₂ hne S hS₁ hS₂
      obtain ⟨ha₁, hb₁, hδ₁, rfl, _, _⟩ := hs1_mem ab₁ hab₁ S hS₁
      obtain ⟨ha₂, hb₂, hδ₂, heq, _, _⟩ := hs1_mem ab₂ hab₂ _ hS₂
      obtain ⟨_, _, hy₁, _, _, _⟩ := (hmem₁ ab₁).mp hab₁
      obtain ⟨_, _, hy₂, _, _, _⟩ := (hmem₁ ab₂).mp hab₂
      obtain ⟨hx, hy, hδ⟩ := squareOfVerts_injective hδ₁ hδ₂ heq
      have h1 : ab₁.1 = ab₂.1 := getElem_eq_of_coords hnd ha₁ ha₂ hx hy
      have h2 : ab₁.2 = ab₂.2 := getElem_eq_of_coords hnd hb₁ hb₂ (by omega) (by omega)
      exact hne (Prod.ext h1 h2)
  have hdisj01 : ∀ S ∈ pairs₀.flatMap (stage0DecodedPair P),
      ∀ T ∈ pairs₁.flatMap (stage1DecodedPair P), S ≠ T := by
    intro S h0 T h1 hST
    rw [← hST] at h1
    rw [List.mem_flatMap] at h0 h1
    rcases h0 with ⟨ab₀, hab₀, hS₀⟩
    rcases h1 with ⟨ab₁, hab₁, hS₁⟩
    obtain ⟨_, _, hδ₀, hC₀⟩ := hs0_mem ab₀ hab₀ S hS₀
    obtain ⟨_, _, hδ₁, heq, hnsL, hnsR⟩ := hs1_mem ab₁ hab₁ S hS₁
    rcases hC₀ with ⟨rfl, hsh⟩ | ⟨rfl, _, hsh⟩
    · obtain ⟨hx, _, _⟩ := squareOfVerts_injective hδ₀ hδ₁ heq
      exact hnsL (hx ▸ hsh)
    · obtain ⟨hx, _, hδ⟩ := squareOfVerts_injective hδ₀ hδ₁ heq
      have hrx : P[ab₀.1] 0 = P[ab₁.1] 0 + (P[ab₁.2] 0 - P[ab₁.1] 0) := by omega
      exact hnsR (hrx ▸ hsh)
  refine ⟨List.nodup_append.mpr ⟨hnd_s0, hnd_s1, hdisj01⟩, ?_⟩
  ext S
  simp only [decoded, List.mem_toFinset, List.mem_append, List.mem_flatMap,
    mem_squaresIn_iff_squareOfVerts]
  constructor
  · rintro (⟨ab, hab, hS⟩ | ⟨ab, hab, hS⟩)
    · obtain ⟨ha, hb, hx, hy, _⟩ := (hmem₀ ab).mp hab
      simp only [stage0DecodedPair, ha, hb, ↓reduceDIte, List.mem_append] at hS
      rcases hS with hR | hL
      · split_ifs at hR with hcR
        · simp only [List.mem_singleton] at hR
          obtain ⟨⟨r1, hr1x, hr1y⟩, ⟨r2, hr2x, hr2y⟩⟩ := hcR
          refine ⟨P[ab.1] 0, P[ab.1] 1, P[ab.2] 1 - P[ab.1] 1, by omega, hR,
            ⟨⟨ab.1, ha⟩, rfl, rfl⟩, ⟨⟨ab.2, hb⟩, hx.symm, by dsimp only; omega⟩,
            ⟨r1, hr1x, hr1y⟩, ⟨r2, hr2x, by omega⟩⟩
        · simp at hR
      · split_ifs at hL with hcL
        · simp only [List.mem_singleton] at hL
          obtain ⟨⟨l1, hl1x, hl1y, _⟩, ⟨l2, hl2x, hl2y⟩⟩ := hcL
          refine ⟨P[ab.1] 0 - (P[ab.2] 1 - P[ab.1] 1), P[ab.1] 1, P[ab.2] 1 - P[ab.1] 1,
            by omega, hL, ⟨l1, hl1x, hl1y⟩, ⟨l2, hl2x, by omega⟩,
            ⟨⟨ab.1, ha⟩, by dsimp only; omega, rfl⟩,
            ⟨⟨ab.2, hb⟩, by dsimp only; omega, by dsimp only; omega⟩⟩
        · simp at hL
    · obtain ⟨ha, hb, hy, hx, _, _⟩ := (hmem₁ ab).mp hab
      simp only [stage1DecodedPair, ha, hb, ↓reduceDIte] at hS
      split_ifs at hS with hc
      · simp only [List.mem_singleton] at hS
        obtain ⟨⟨tl, htlx, htly⟩, ⟨tr, htrx, htry⟩⟩ := hc
        refine ⟨P[ab.1] 0, P[ab.1] 1, P[ab.2] 0 - P[ab.1] 0, by omega, hS,
          ⟨⟨ab.1, ha⟩, rfl, rfl⟩, ⟨tl, htlx, htly⟩,
          ⟨⟨ab.2, hb⟩, by dsimp only; omega, hy.symm⟩, ⟨tr, by omega, htry⟩⟩
      · simp at hS
  · rintro ⟨x, y, δ, hδ, rfl, ⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩,
      ⟨ci, hc0, hc1⟩, ⟨e, he0, he1⟩⟩
    by_cases hshL : sqIsShortCol P x
    · left
      refine ⟨(a.1, b.1), (hmem₀ (a.1, b.1)).mpr
        ⟨a.2, b.2, by dsimp only; omega, by dsimp only; omega, ha0.symm ▸ hshL⟩, ?_⟩
      simp only [stage0DecodedPair, a.2, b.2, ↓reduceDIte, List.mem_append]
      left
      have hδeq : P[b.1] 1 - P[a.1] 1 = δ := by omega
      rw [hδeq, ha0, ha1]
      have hcR : (∃ r1 : Fin P.length, P[r1.1] 0 = x + δ ∧ P[r1.1] 1 = y) ∧
          (∃ r2 : Fin P.length, P[r2.1] 0 = x + δ ∧ P[r2.1] 1 = P[b.1] 1) :=
        ⟨⟨ci, hc0, hc1⟩, ⟨e, he0, by omega⟩⟩
      simp [hcR]
    · by_cases hshR : sqIsShortCol P (x + δ)
      · left
        refine ⟨(ci.1, e.1), (hmem₀ (ci.1, e.1)).mpr
          ⟨ci.2, e.2, by dsimp only; omega, by dsimp only; omega, hc0.symm ▸ hshR⟩, ?_⟩
        simp only [stage0DecodedPair, ci.2, e.2, ↓reduceDIte, List.mem_append]
        right
        have hδeq : P[e.1] 1 - P[ci.1] 1 = δ := by omega
        rw [hδeq, hc1, show P[ci.1] 0 - δ = x by omega]
        have hcL : (∃ l1 : Fin P.length, P[l1.1] 0 = x ∧ P[l1.1] 1 = y ∧
              ¬ sqIsShortCol P (P[l1.1] 0)) ∧
            (∃ l2 : Fin P.length, P[l2.1] 0 = x ∧ P[l2.1] 1 = P[e.1] 1) :=
          ⟨⟨a, ha0, ha1, ha0.symm ▸ hshL⟩, ⟨b, hb0, by omega⟩⟩
        simp [hcL]
      · right
        refine ⟨(a.1, ci.1), (hmem₁ (a.1, ci.1)).mpr
          ⟨a.2, ci.2, by dsimp only; omega, by dsimp only; omega,
            ha0.symm ▸ hshL, hc0.symm ▸ hshR⟩, ?_⟩
        simp only [stage1DecodedPair, a.2, ci.2, ↓reduceDIte]
        have hδeq : P[ci.1] 0 - P[a.1] 0 = δ := by omega
        rw [hδeq, ha0, ha1]
        have hcU : (∃ tl : Fin P.length, P[tl.1] 0 = x ∧ P[tl.1] 1 = y + δ) ∧
            (∃ tr : Fin P.length, P[tr.1] 0 = P[ci.1] 0 ∧ P[tr.1] 1 = y + δ) :=
          ⟨⟨b, hb0, hb1⟩, ⟨e, by omega, he1⟩⟩
        simp [hcU]

/-! ### Stage 1 Row-Cardinality Bound (`≤ ⌊√n⌋`) -/

/-- Every horizontal row restricted to points on long columns (`size > ⌊√n⌋`) has at most `⌊√n⌋`
points (`main.tex:203–204`). -/
theorem stage1_row_card_le_sqrt {P : List (Fin 2 → ℤ)} (hnd : P.Nodup) (y₀ : ℤ) :
    (Finset.univ.filter (fun p : Fin P.length ↦
      P[p.1] 1 = y₀ ∧ ¬ sqIsShortCol P (P[p.1] 0))).card ≤ Nat.sqrt P.length := by
  let R : Finset (Fin P.length) :=
    Finset.univ.filter (fun p : Fin P.length ↦ P[p.1] 1 = y₀ ∧ ¬ sqIsShortCol P (P[p.1] 0))
  let col : Fin P.length → Finset (Fin P.length) :=
    fun p ↦ Finset.univ.filter (fun q : Fin P.length ↦ P[q.1] 0 = P[p.1] 0)
  have hdisj : Set.PairwiseDisjoint (R : Set (Fin P.length)) col := by
    intro p hp q hq hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hup huq
    have hp1 : P[p.1] 1 = y₀ := (Finset.mem_filter.mp hp).2.1
    have hq1 : P[q.1] 1 = y₀ := (Finset.mem_filter.mp hq).2.1
    have hu1 : P[u.1] 0 = P[p.1] 0 := (Finset.mem_filter.mp hup).2
    have hu2 : P[u.1] 0 = P[q.1] 0 := (Finset.mem_filter.mp huq).2
    have hidx : p.1 = q.1 := getElem_eq_of_coords hnd p.2 q.2 (by omega) (by omega)
    exact hne (Fin.ext hidx)
  have hmul : R.card * (Nat.sqrt P.length + 1) ≤ (R.biUnion col).card := by
    rw [Finset.card_biUnion hdisj]
    calc R.card * (Nat.sqrt P.length + 1)
        = ∑ _p ∈ R, (Nat.sqrt P.length + 1) := by simp
      _ ≤ ∑ p ∈ R, (col p).card := by
          apply Finset.sum_le_sum
          intro p hp
          have hns : ¬ sqColCard P (P[p.1] 0) ≤ Nat.sqrt P.length := (Finset.mem_filter.mp hp).2.2
          change Nat.sqrt P.length + 1 ≤ sqColCard P (P[p.1] 0)
          omega
  have hle_n : (R.biUnion col).card ≤ P.length := by
    calc (R.biUnion col).card ≤ (Finset.univ : Finset (Fin P.length)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = P.length := by simp
  have hlt_sq : P.length < (Nat.sqrt P.length + 1) * (Nat.sqrt P.length + 1) :=
    Nat.lt_succ_sqrt P.length
  have hlt : R.card * (Nat.sqrt P.length + 1) < (Nat.sqrt P.length + 1) * (Nat.sqrt P.length + 1) :=
    lt_of_le_of_lt (hmul.trans hle_n) hlt_sq
  have hrc : R.card < Nat.sqrt P.length + 1 :=
    Nat.lt_of_mul_lt_mul_right hlt
  change R.card ≤ Nat.sqrt P.length
  omega

/-! ### `Nodup` and Membership of `allPairsFrom` -/

private theorem pairsFromRow_nodup {ord runEnd : ℕ → ℕ} {m i j : ℕ}
    (hinj : ∀ a < m, ∀ b < m, ord a = ord b → a = b)
    (hre : runEnd i ≤ m) :
    (pairsFromRow ord runEnd i j).Nodup := by
  rw [pairsFromRow_eq_map, List.nodup_map_iff_inj_on List.nodup_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [List.mem_range] at ht₁ ht₂
  have h2 : ord (j + t₁) = ord (j + t₂) := congrArg Prod.snd heq
  have := hinj (j + t₁) (by omega) (j + t₂) (by omega) h2
  omega

private theorem pairsFromRow_mem {ord runEnd : ℕ → ℕ} {i j : ℕ} {p : ℕ × ℕ} :
    p ∈ pairsFromRow ord runEnd i j ↔ ∃ k, j ≤ k ∧ k < runEnd i ∧ p = (ord i, ord k) := by
  simp only [pairsFromRow_eq_map, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨j + t, by omega, by omega, rfl⟩
  · rintro ⟨k, hjk, hkr, rfl⟩; exact ⟨k - j, by omega, by rw [Nat.add_sub_of_le hjk]⟩

/-- Exact `Nodup` and pair-membership characterization of `allPairsFrom ord runEnd m 0 1`. -/
theorem allPairsFrom_nodup_and_mem {ord runEnd : ℕ → ℕ} {m : ℕ}
    (hinj : ∀ a < m, ∀ b < m, ord a = ord b → a = b)
    (hre : ∀ i < m, i + 1 ≤ runEnd i ∧ runEnd i ≤ m) :
    (allPairsFrom ord runEnd m 0 1).Nodup ∧
    ∀ p, p ∈ allPairsFrom ord runEnd m 0 1 ↔
      ∃ i < m, ∃ j, i < j ∧ j < runEnd i ∧ p = (ord i, ord j) := by
  have hflat : ∀ k i₀, i₀ + k = m →
      ((List.range k).flatMap (fun d ↦ pairsFromRow ord runEnd (i₀ + d) (i₀ + 1 + d))).Nodup ∧
      ∀ p, p ∈ (List.range k).flatMap (fun d ↦ pairsFromRow ord runEnd (i₀ + d) (i₀ + 1 + d)) ↔
        ∃ i, i₀ ≤ i ∧ i < m ∧ ∃ j, i < j ∧ j < runEnd i ∧ p = (ord i, ord j) := by
    intro k
    induction k with
    | zero =>
      intro i₀ hik
      refine ⟨by simp, fun p ↦ ⟨by simp, by rintro ⟨i, hi1, hi2, _⟩; omega⟩⟩
    | succ k ih =>
      intro i₀ hik
      have hi₀ : i₀ < m := by omega
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hcongr : (List.range k).flatMap
          (fun d ↦ pairsFromRow ord runEnd (i₀ + (d + 1)) (i₀ + 1 + (d + 1))) =
          (List.range k).flatMap
            (fun d ↦ pairsFromRow ord runEnd ((i₀ + 1) + d) ((i₀ + 1) + 1 + d)) := by
        apply List.flatMap_congr; intro d _
        rw [show i₀ + (d + 1) = i₀ + 1 + d by omega,
          show i₀ + 1 + (d + 1) = i₀ + 1 + 1 + d by omega]
      change (pairsFromRow ord runEnd (i₀ + 0) (i₀ + 1 + 0) ++
          (List.range k).flatMap
            (fun d ↦ pairsFromRow ord runEnd (i₀ + (d + 1)) (i₀ + 1 + (d + 1)))).Nodup ∧ _
      rw [Nat.add_zero, Nat.add_zero, hcongr]
      obtain ⟨hnd_t, hmem_t⟩ := ih (i₀ + 1) (by omega)
      refine ⟨List.nodup_append.mpr ⟨pairsFromRow_nodup hinj (hre i₀ hi₀).2, hnd_t, ?_⟩, ?_⟩
      · intro p hp1 q hp2 hpq
        subst hpq
        obtain ⟨j1, _, _, rfl⟩ := pairsFromRow_mem.mp hp1
        obtain ⟨i2, hi2_ge, hi2_lt, j2, _, _, heq⟩ := (hmem_t _).mp hp2
        have := hinj i₀ hi₀ i2 hi2_lt (congrArg Prod.fst heq)
        omega
      · intro p
        rw [List.mem_append, pairsFromRow_mem, hmem_t]
        constructor
        · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨i, hi1, hi2, j, hj1, hj2, rfl⟩)
          · exact ⟨i₀, le_rfl, hi₀, j, by omega, hj2, rfl⟩
          · exact ⟨i, by omega, hi2, j, hj1, hj2, rfl⟩
        · rintro ⟨i, hi1, hi2, j, hj1, hj2, rfl⟩
          rcases eq_or_lt_of_le hi1 with rfl | hgt
          · exact Or.inl ⟨j, by omega, hj2, rfl⟩
          · exact Or.inr ⟨i, by omega, hi2, j, hj1, hj2, rfl⟩
  by_cases hm : 0 < m
  · rw [allPairsFrom_eq_ite]; simp only [hm, ↓reduceIte]
    have hcongr : (List.range (m - 1)).flatMap
        (fun d ↦ pairsFromRow ord runEnd (0 + 1 + d) (0 + 2 + d)) =
        (List.range (m - 1)).flatMap (fun d ↦ pairsFromRow ord runEnd (1 + d) (1 + 1 + d)) := by
      apply List.flatMap_congr; intro d _
      rw [show 0 + 1 + d = 1 + d by omega, show 0 + 2 + d = 1 + 1 + d by omega]
    rw [hcongr]
    obtain ⟨hnd_t, hmem_t⟩ := hflat (m - 1) 1 (by omega)
    refine ⟨List.nodup_append.mpr ⟨pairsFromRow_nodup hinj (hre 0 hm).2, hnd_t, ?_⟩, ?_⟩
    · intro p hp1 q hp2 hpq
      subst hpq
      obtain ⟨j1, _, _, rfl⟩ := pairsFromRow_mem.mp hp1
      obtain ⟨i2, hi2_ge, hi2_lt, _, _, _, heq⟩ := (hmem_t _).mp hp2
      have := hinj 0 hm i2 hi2_lt (congrArg Prod.fst heq)
      omega
    · intro p
      rw [List.mem_append, pairsFromRow_mem, hmem_t]
      constructor
      · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨i, _, hi2, j, hj1, hj2, rfl⟩)
        · exact ⟨0, hm, j, by omega, hj2, rfl⟩
        · exact ⟨i, hi2, j, hj1, hj2, rfl⟩
      · rintro ⟨i, hi, j, hj1, hj2, rfl⟩
        cases i with
        | zero => exact Or.inl ⟨j, by omega, hj2, rfl⟩
        | succ i => exact Or.inr ⟨i + 1, by omega, hi, j, hj1, hj2, rfl⟩
  · rw [allPairsFrom_eq_nil_of_ge (by omega)]
    exact ⟨by simp, fun p ↦ ⟨by simp, by rintro ⟨i, hi, _⟩; omega⟩⟩

end Papers.arxiv_2112_14980
