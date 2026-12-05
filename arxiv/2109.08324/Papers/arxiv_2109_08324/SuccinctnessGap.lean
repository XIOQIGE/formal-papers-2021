module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.FiniteLanguageBound
public import Papers.arxiv_2109_08324.WordFOEval

/-!
# Correctness of $\varphi_n$ and the Non-Elementary Succinctness Gap

This module proves that the first-order sentences $\varphi_n$ (`WordFO.phi n`) define the
cumulative-hierarchy languages $L_n = \bigcup_{X \in V_{n+1}} \mathrm{enc}(X)$
(`CumulativeSet.lang n`) and establishes **Theorem 4.2 (`\label{cor:gap}`)** of
Miikka Vilander, *Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`):
first-order logic $\mathrm{FO}(<, P)$ is non-elementarily more succinct than regular
expressions on words.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `WordFO.realize_phi_iff_mem_lang`: `WordModel w ⊨ WordFO.phi n ↔ w ∈ CumulativeSet.lang n`.
- `WordFO.sentenceLang_phi`: `WordFO.sentenceLang (WordFO.phi n) = CumulativeSet.lang n`.
- `WordFO.fo_nonElementarily_more_succinct_than_re`: **Theorem 4.2 (`\label{cor:gap}`)**.

## Source correspondence

Corresponds to Section 4 of `regame.tex` (lines 363–390).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability
open FirstOrder FirstOrder.Language

/-! ### Left-to-right decomposition and top-level block characterization -/

private structure BlockPair where
  a : ℕ
  b : ℕ

private lemma isChain_pairwise_lt :
    ∀ {bs : List BlockPair},
      bs.IsChain (fun p q => p.b + 1 = q.a) →
      (∀ p ∈ bs, p.a < p.b) →
      bs.Pairwise (fun p q => p.a < q.a)
  | [], _, _ => List.Pairwise.nil
  | _ :: [], _, _ => List.pairwise_singleton _ _
  | p :: q :: rs, hchain, hlt => by
    rw [List.isChain_cons_cons] at hchain
    rcases hchain with ⟨hpq, hrest⟩
    have ih := isChain_pairwise_lt hrest fun r hr => hlt r (List.mem_cons_of_mem _ hr)
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.Pairwise.cons ih.1 ih.2⟩
    have hpab := hlt p List.mem_cons_self
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · omega
    · have hqr := ih.1 r hr'
      omega

private lemma exists_partition_blocks {w : List Paren} {i : ℕ} {x₁ x₂ : WordModel w}
    (hp_iff : ∀ u v : WordModel w,
      (WordFO.pairFormula i).Realize ![u, v] ↔
        u.val < v.val ∧ subword w u.val v.val ∈ CumulativeSet.lang i)
    (hx₁₂ : x₁.val < x₂.val)
    (hcover : ∀ u : ℕ, x₁.val < u → u < x₂.val →
      ∃ a b : ℕ, x₁.val < a ∧ a < b ∧ b < x₂.val ∧ (u = a ∨ u = b) ∧
        subword w a b ∈ CumulativeSet.lang i) :
    ∀ (d : ℕ) (pos : ℕ), x₂.val - pos = d → x₁.val < pos → pos ≤ x₂.val →
      (∀ a b : ℕ, x₁.val < a → a < pos → b < x₂.val →
        subword w a b ∈ CumulativeSet.lang i → b < pos) →
      (∃ blocks : List BlockPair,
        blocks.IsChain (fun p q => p.b + 1 = q.a) ∧
        (∀ hne : blocks ≠ [], (blocks.head hne).a = pos ∧ (blocks.getLast hne).b + 1 = x₂.val) ∧
        (blocks = [] → pos = x₂.val) ∧
        (∀ p ∈ blocks,
          ∃ (pa pb : WordModel w), pa.val = p.a ∧ pb.val = p.b ∧
            (WordFO.inFormula i).Realize ![pa, pb, x₁, x₂]) ∧
        subword w pos (x₂.val - 1) = (blocks.map fun p => subword w p.a p.b).flatten) := by
  have hx₂_len : x₂.val < w.length := x₂.isLt
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro pos hd hpos_gt hpos_le hno_cross
    by_cases hend : pos = x₂.val
    · subst hend
      refine ⟨([] : List BlockPair), List.IsChain.nil, ?_, ?_, ?_, ?_⟩
      · intro h; exact absurd rfl h
      · intro _; rfl
      · intro _ hm; exact nomatch hm
      · rw [subword_of_gt (by omega)]; rfl
    · have hpos_lt : pos < x₂.val := Nat.lt_of_le_of_ne hpos_le hend
      have hpos_is_left : ∃ b : ℕ, pos < b ∧ b < x₂.val ∧
          subword w pos b ∈ CumulativeSet.lang i := by
        rcases hcover pos hpos_gt hpos_lt with ⟨a, b, ha1, hab, hb2, rfl | rfl, hlang⟩
        · exact ⟨b, hab, hb2, hlang⟩
        · have hlt := hno_cross a pos ha1 hab hb2 hlang
          omega
      classical
      let S : Finset ℕ := (Finset.range x₂.val).filter fun b =>
        pos < b ∧ subword w pos b ∈ CumulativeSet.lang i
      have hSne : S.Nonempty := by
        rcases hpos_is_left with ⟨b, hpb, hbx, hl⟩
        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbx, hpb, hl⟩
        exact ⟨b, hbS⟩
      let b := S.max' hSne
      have hb_mem := Finset.mem_filter.mp (S.max'_mem hSne)
      have hb_lt_x₂ : b < x₂.val := Finset.mem_range.mp hb_mem.1
      have hpos_lt_b : pos < b := hb_mem.2.1
      have hb_lang : subword w pos b ∈ CumulativeSet.lang i := hb_mem.2.2
      have hb_pb : IsPrimeBalanced (subword w pos b) := by
        rcases hb_lang with ⟨Xb, hXb⟩
        exact CumulativeSet.enc_isPrimeBalanced hXb
      let pa0 : WordModel w := ⟨pos, by omega⟩
      let pb0 : WordModel w := ⟨b, by omega⟩
      have htop : (WordFO.inFormula i).Realize ![pa0, pb0, x₁, x₂] := by
        rw [WordFO.inFormula_def, WordFO.realize_inOfPair]
        refine ⟨hpos_gt, hpos_lt_b, hb_lt_x₂, (hp_iff _ _).mpr ⟨hpos_lt_b, hb_lang⟩, ?_⟩
        rintro ⟨u₁, u₂, hxu1, hu1pos, hbu2, hu2x2, hpairU⟩
        dsimp [pa0, pb0] at hu1pos hbu2
        rcases (hp_iff _ _).mp hpairU with ⟨hu12, huLang⟩
        rcases huLang with ⟨Xu, hXu⟩
        have hupb := CumulativeSet.enc_isPrimeBalanced hXu
        have hlt := hno_cross u₁.val u₂.val hxu1 hu1pos hu2x2 ⟨Xu, hXu⟩
        omega
      have hno_cross_next : ∀ ca cb : ℕ, x₁.val < ca → ca < b + 1 → cb < x₂.val →
          subword w ca cb ∈ CumulativeSet.lang i → cb < b + 1 := by
        intro ca cb hca1 hca_lt hcb2 hclang
        rcases hclang with ⟨Xc, hXc⟩
        have hcpb := CumulativeSet.enc_isPrimeBalanced hXc
        have hcab : ca < cb := by
          rcases CumulativeSet.enc_isPrimeBalanced hXc with ⟨mm, hmm, _⟩
          have hl := congrArg List.length hmm
          rw [length_subword (by
            by_contra hgt
            rw [subword_of_gt (by omega)] at hmm
            simp at hmm) (by omega)] at hl
          simp at hl
          omega
        by_cases hca_pos : ca < pos
        · have := hno_cross ca cb hca1 hca_pos hcb2 ⟨Xc, hXc⟩
          omega
        · by_cases hca_eq : ca = pos
          · subst hca_eq
            have hcb_mem : cb ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcb2, hcab, ⟨Xc, hXc⟩⟩
            have hle := Finset.le_max' S cb hcb_mem
            omega
          · rcases primeBalanced_subword_dichotomy hpos_lt_b (by omega) hcab (by omega)
              hb_pb hcpb with ⟨h1, _⟩ | _ | _ | ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      rcases ih (x₂.val - (b + 1)) (by omega) (b + 1) rfl (by omega) (by omega) hno_cross_next with
        ⟨rest, hchain, hbounds, hnil_eq, hmem_top, hflat⟩
      refine ⟨((⟨pos, b⟩ : BlockPair) :: rest), ?_, ?_, ?_, ?_, ?_⟩
      · cases rest with
        | nil => exact List.IsChain.singleton _
        | cons r rs =>
          rw [List.isChain_cons_cons]
          have hh := (hbounds (List.cons_ne_nil r rs)).1
          exact ⟨hh.symm, hchain⟩
      · intro _
        refine ⟨rfl, ?_⟩
        cases rest with
        | nil => exact hnil_eq rfl
        | cons r rs => exact (hbounds (List.cons_ne_nil r rs)).2
      · intro h; exact nomatch h
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨pa0, pb0, rfl, rfl, htop⟩
        · exact hmem_top p hp'
      · simp only [List.map_cons, List.flatten_cons]
        by_cases hb_end : b = x₂.val - 1
        · have hrest_nil : rest = [] := by
            by_contra hne
            have hh := (hbounds hne).1
            rcases hmem_top (rest.head hne) (List.head_mem hne) with
              ⟨pa, pb, ha_eq, hb_eq, htop_r⟩
            rw [WordFO.inFormula_def, WordFO.realize_inOfPair] at htop_r
            dsimp [b] at hb_end hh
            omega
          subst hrest_nil
          simp [hb_end]
        · rw [← hflat]
          exact subword_split_mid (by dsimp [b]; omega) (by dsimp [b]; omega)

/-- Elements of `X : CumulativeSet (i + 2)` correspond 1-to-1 with top-level `inFormula i`
intervals inside any encoding of `X`, and distinct top-level intervals encode distinct sets. -/
private lemma inFormula_characterizes_elements {w : List Paren} {i : ℕ}
    (hp_iff : ∀ u v : WordModel w,
      (WordFO.pairFormula i).Realize ![u, v] ↔
        u.val < v.val ∧ subword w u.val v.val ∈ CumulativeSet.lang i)
    {x₁ x₂ : WordModel w} {X : CumulativeSet (i + 2)}
    (hx₁₂ : x₁.val < x₂.val) (henc : subword w x₁.val x₂.val ∈ CumulativeSet.enc X) :
    (∀ y : CumulativeSet (i + 1), CumulativeSet.mem y X →
      ∃ a b : WordModel w,
        (WordFO.inFormula i).Realize ![a, b, x₁, x₂] ∧
        subword w a.val b.val ∈ CumulativeSet.enc y) ∧
    (∀ a b : WordModel w,
      (WordFO.inFormula i).Realize ![a, b, x₁, x₂] →
      ∃ y : CumulativeSet (i + 1),
        CumulativeSet.mem y X ∧
        subword w a.val b.val ∈ CumulativeSet.enc y) ∧
    (∀ a₁ a₂ b₁ b₂ : WordModel w,
      (WordFO.inFormula i).Realize ![a₁, a₂, x₁, x₂] →
      (WordFO.inFormula i).Realize ![b₁, b₂, x₁, x₂] →
      a₁ ≠ b₁ →
      ∀ y : CumulativeSet (i + 1),
        subword w a₁.val a₂.val ∈ CumulativeSet.enc y →
        subword w b₁.val b₂.val ∈ CumulativeSet.enc y → False) := by
  have hx₂_len : x₂.val < w.length := x₂.isLt
  rw [CumulativeSet.enc_succ] at henc
  rcases henc with ⟨xs, es, hnd, hmemX, hrel, hsub_eq⟩
  have houter := subword_outer (w := w) hx₁₂ hx₂_len
  rw [houter] at hsub_eq
  have hhead : w[x₁.val] = Paren.lparen := by
    have hh := congrArg List.head? hsub_eq
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hh
  have hlast : w[x₂.val] = Paren.rparen := by
    have hl := congrArg (fun l => l.reverse.head?) hsub_eq
    simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_append,
      List.reverse_nil, List.head?_cons, Option.some.injEq] at hl
    exact hl
  rw [hhead, hlast] at hsub_eq
  have hflat_eq : es.flatten = subword w (x₁.val + 1) (x₂.val - 1) :=
    List.append_cancel_left (List.append_cancel_right hsub_eq.symm)
  have hblocks : ∀ {ys : List (CumulativeSet (i + 1))} {fs : List (List Paren)} {off : ℕ},
      List.Forall₂ (fun y e => e ∈ CumulativeSet.enc y) ys fs →
      off + fs.flatten.length = x₂.val →
      subword w off (x₂.val - 1) = fs.flatten →
      ∃ ivs : List (CumulativeSet (i + 1) × BlockPair),
        ivs.map Prod.fst = ys ∧
        (∀ p ∈ ivs,
          off ≤ p.2.a ∧ p.2.a < p.2.b ∧ p.2.b < x₂.val ∧
          subword w p.2.a p.2.b ∈ CumulativeSet.enc p.1) ∧
        (∀ y ∈ ys, ∃ p ∈ ivs, p.1 = y) ∧
        (∀ p ∈ ivs, p.1 ∈ ys) ∧
        (∀ u : ℕ, off ≤ u → u < x₂.val → ∃ p ∈ ivs, p.2.a ≤ u ∧ u ≤ p.2.b) ∧
        (∀ p ∈ ivs, ∀ q ∈ ivs, p.2.a < q.2.a → p.2.b < q.2.a) := by
    intro ys
    induction ys with
    | nil =>
      intro fs off hrel0 hoff _
      cases hrel0
      refine ⟨([] : List (CumulativeSet (i + 1) × BlockPair)), rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ hm; exact nomatch hm
      · intro _ hm; exact nomatch hm
      · intro _ hm; exact nomatch hm
      · intro u hu1 hu2
        simp at hoff
        omega
      · intro _ hm; exact nomatch hm
    | cons y ys ih =>
      intro fs off hrel1 hoff hflat1
      cases hrel1 with
      | cons hy hrest =>
        rename_i e fs'
        have he_pb := CumulativeSet.enc_isPrimeBalanced hy
        rcases he_pb with ⟨m, rfl, _⟩
        have he_len : ([Paren.lparen] ++ m ++ [Paren.rparen]).length = m.length + 2 := by simp
        let b := off + m.length + 1
        have hb_lt : b < x₂.val := by
          simp only [List.flatten_cons, List.length_append] at hoff
          dsimp [b] at hoff ⊢; omega
        have he_sub : subword w off b = [Paren.lparen] ++ m ++ [Paren.rparen] := by
          by_cases hfs_nil : fs'.flatten = []
          · simp only [List.flatten_cons, hfs_nil, List.append_nil,
              List.length_append, List.length_singleton] at hflat1 hoff
            have hb_eq : b = x₂.val - 1 := by dsimp [b] at hoff ⊢; omega
            rw [hb_eq]
            exact hflat1
          · have hsplit := subword_split_mid (w := w) (i := off) (m := b) (j := x₂.val - 1)
              (by dsimp [b]; omega) (by
                have hpos : 0 < fs'.flatten.length := List.length_pos_of_ne_nil hfs_nil
                simp only [List.flatten_cons, List.length_append] at hoff
                dsimp [b] at hoff ⊢; omega)
            rw [hsplit] at hflat1
            simp only [List.flatten_cons] at hflat1
            have hlen1 : (subword w off b).length =
                ([Paren.lparen] ++ m ++ [Paren.rparen]).length := by
              rw [length_subword (by dsimp [b]; omega) (by omega : b < w.length), he_len]
              dsimp [b]; omega
            exact List.append_inj_left hflat1 hlen1
        have htail_flat : subword w (b + 1) (x₂.val - 1) = fs'.flatten := by
          by_cases hfs_nil : fs'.flatten = []
          · simp only [List.flatten_cons, hfs_nil, List.append_nil,
              List.length_append, List.length_singleton] at hoff
            have hb1_eq : b + 1 = x₂.val := by dsimp [b] at hoff ⊢; omega
            rw [subword_of_gt (by omega), hfs_nil]
          · have hsplit := subword_split_mid (w := w) (i := off) (m := b) (j := x₂.val - 1)
              (by dsimp [b]; omega) (by
                have hpos : 0 < fs'.flatten.length := List.length_pos_of_ne_nil hfs_nil
                simp only [List.flatten_cons, List.length_append] at hoff
                dsimp [b] at hoff ⊢; omega)
            rw [hsplit] at hflat1
            simp only [List.flatten_cons] at hflat1
            have hlen1 : (subword w off b).length =
                ([Paren.lparen] ++ m ++ [Paren.rparen]).length := by
              rw [length_subword (by dsimp [b]; omega) (by omega : b < w.length), he_len]
              dsimp [b]; omega
            exact List.append_inj_right hflat1 hlen1
        rcases ih hrest (by
            simp only [List.flatten_cons, List.length_append] at hoff
            dsimp [b] at hoff ⊢; omega) htail_flat with
          ⟨ivs', hmap', hinv', hmem_y', hmem_ys', hcov', hdisj'⟩
        refine ⟨(y, ⟨off, b⟩) :: ivs', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hmap']
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨le_rfl, by dsimp [b]; omega, hb_lt, ?_⟩
            rw [he_sub]; exact hy
          · rcases hinv' p hp' with ⟨h1, h2, h3, h4⟩
            exact ⟨by dsimp [b] at h1; omega, h2, h3, h4⟩
        · intro y' hy'
          rcases List.mem_cons.mp hy' with rfl | hy''
          · exact ⟨(y', ⟨off, b⟩), List.mem_cons_self, rfl⟩
          · rcases hmem_y' y' hy'' with ⟨p, hp, hp_eq⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hp_eq⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem_ys' p hp')
        · intro u hu1 hu2
          by_cases hub : u ≤ b
          · exact ⟨(y, ⟨off, b⟩), List.mem_cons_self, hu1, hub⟩
          · rcases hcov' u (by omega) hu2 with ⟨p, hp, hpa, hpb⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hpa, hpb⟩
        · intro p hp q hq hpqa
          rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
          · omega
          · have hq1 := (hinv' q hq').1
            dsimp at hpqa hq1 ⊢; omega
          · have hp1 := (hinv' p hp').1
            dsimp at hpqa hp1; omega
          · exact hdisj' p hp' q hq' hpqa
  have hlen_flat : (x₁.val + 1) + es.flatten.length = x₂.val := by
    by_cases hadj : x₂.val = x₁.val + 1
    · have hemp : subword w (x₁.val + 1) (x₂.val - 1) = [] := subword_of_gt (by omega)
      rw [hemp] at hflat_eq
      have hlen0 : es.flatten.length = 0 := by simp [hflat_eq]
      omega
    · have hl := congrArg List.length hflat_eq
      rw [length_subword (by omega) (by omega : x₂.val - 1 < w.length)] at hl
      omega
  rcases hblocks hrel hlen_flat hflat_eq.symm with ⟨ivs, hmap, hinv, hmem_y, hmem_ys, hcov, hdisj⟩
  have hiv_top : ∀ p ∈ ivs,
      ∃ a b : WordModel w, a.val = p.2.a ∧ b.val = p.2.b ∧
        (WordFO.inFormula i).Realize ![a, b, x₁, x₂] := by
    intro p hp
    rcases hinv p hp with ⟨ha_ge, hab, hb_lt, hpenc⟩
    have hpb_p := CumulativeSet.enc_isPrimeBalanced hpenc
    let pa : WordModel w := ⟨p.2.a, by omega⟩
    let pb : WordModel w := ⟨p.2.b, by omega⟩
    refine ⟨pa, pb, rfl, rfl, ?_⟩
    rw [WordFO.inFormula_def, WordFO.realize_inOfPair]
    refine ⟨by dsimp [pa]; omega, hab, hb_lt, (hp_iff _ _).mpr ⟨hab, ⟨p.1, hpenc⟩⟩, ?_⟩
    rintro ⟨u₁, u₂, hxu1, hu1a, hbu2, hu2x2, hpairU⟩
    dsimp [pa, pb] at hu1a hbu2
    rcases (hp_iff _ _).mp hpairU with ⟨hu12, ⟨Xu, hXu⟩⟩
    have hpb_u := CumulativeSet.enc_isPrimeBalanced hXu
    rcases hcov u₁.val (by omega) (by omega) with ⟨q, hq, hqa, hqb⟩
    rcases hinv q hq with ⟨_, hqab, hqb_lt, hqenc⟩
    have hpb_q := CumulativeSet.enc_isPrimeBalanced hqenc
    rcases primeBalanced_subword_dichotomy hqab (by omega) hu12 u₂.isLt hpb_q hpb_u with
      ⟨_, h2⟩ | h | h | ⟨_, h2⟩ | ⟨_, h2⟩
    · have hqp := hdisj q hq p hp (by omega)
      omega
    · omega
    · omega
    · have hqp := hdisj q hq p hp (by omega)
      omega
    · omega
  have hmatch_iv : ∀ a b : WordModel w,
      (WordFO.inFormula i).Realize ![a, b, x₁, x₂] →
      ∃ p ∈ ivs, p.2.a = a.val ∧ p.2.b = b.val := by
    intro a b hin
    rw [WordFO.inFormula_def, WordFO.realize_inOfPair] at hin
    rcases hin with ⟨hxa, hab, hbx, hpairA, hnoU⟩
    rcases (hp_iff _ _).mp hpairA with ⟨_, ⟨Ya, hYa⟩⟩
    have hpb_a := CumulativeSet.enc_isPrimeBalanced hYa
    rcases hcov a.val (by omega) (by omega) with ⟨p, hp, hpa, hpb⟩
    rcases hinv p hp with ⟨_, hpab, hpb_lt, hpenc⟩
    have hpb_p := CumulativeSet.enc_isPrimeBalanced hpenc
    rcases primeBalanced_subword_dichotomy (w := w) hab b.isLt hpab (by omega) hpb_a hpb_p with
      ⟨h1, h2⟩ | h | h | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact ⟨p, hp, h1.symm, h2.symm⟩
    · omega
    · omega
    · omega
    · exfalso
      let u₁ : WordModel w := ⟨p.2.a, by omega⟩
      let u₂ : WordModel w := ⟨p.2.b, by omega⟩
      exact hnoU ⟨u₁, u₂, by dsimp [u₁]; omega, h1, h2, by dsimp [u₂]; omega,
        (hp_iff _ _).mpr ⟨hpab, ⟨p.1, hpenc⟩⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y hyX
    rcases hmem_y y ((hmemX y).mpr hyX) with ⟨p, hp, rfl⟩
    rcases hiv_top p hp with ⟨a, b, ha_eq, hb_eq, htop⟩
    rcases hinv p hp with ⟨_, _, _, hpenc⟩
    refine ⟨a, b, htop, ?_⟩
    rw [ha_eq, hb_eq]
    exact hpenc
  · intro a b hin
    rcases hmatch_iv a b hin with ⟨p, hp, ha_eq, hb_eq⟩
    rcases hinv p hp with ⟨_, _, _, hpenc⟩
    refine ⟨p.1, (hmemX p.1).mp (hmem_ys p hp), ?_⟩
    rw [← ha_eq, ← hb_eq]
    exact hpenc
  · intro a₁ a₂ b₁ b₂ ha_in hb_in hab_ne y hya hyb
    rcases hmatch_iv a₁ a₂ ha_in with ⟨p, hp, hpa, hpb⟩
    rcases hmatch_iv b₁ b₂ hb_in with ⟨q, hq, hqa, hqb⟩
    rcases hinv p hp with ⟨_, _, _, hpenc⟩
    rcases hinv q hq with ⟨_, _, _, hqenc⟩
    rw [← hpa, ← hpb] at hya
    rw [← hqa, ← hqb] at hyb
    have hpy : p.1 = y := CumulativeSet.enc_disjoint hpenc hya
    have hqy : q.1 = y := CumulativeSet.enc_disjoint hqenc hyb
    have hpq_fst : p.1 = q.1 := hpy.trans hqy.symm
    have hnd_ivs : (ivs.map Prod.fst).Nodup := by rwa [hmap]
    have hpq : p = q := by
      clear hiv_top hmatch_iv hmap hinv hmem_y hmem_ys hcov hdisj hrel hsub_eq houter hhead hlast
        hflat_eq hlen_flat
      induction ivs with
      | nil => nomatch hp
      | cons r rs ihr =>
        rw [List.map_cons, List.nodup_cons] at hnd_ivs
        rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
        · rfl
        · exfalso; exact hnd_ivs.1 (hpq_fst ▸ List.mem_map_of_mem hq')
        · exfalso; exact hnd_ivs.1 (hpq_fst.symm ▸ List.mem_map_of_mem hp')
        · exact ihr hp' hq' hnd_ivs.2
    subst hpq
    exact hab_ne (Fin.ext (hpa.symm.trans hqa))

/-! ### Mutual induction on `pairFormula i` and `eqFormula i` -/

namespace WordFO

/-- Exact semantic characterization of `pairFormula i` and `eqFormula i` in `WordModel w`. -/
theorem pair_and_eq_iff (i : ℕ) :
    (∀ (w : List Paren) (x₁ x₂ : WordModel w),
      (pairFormula i).Realize ![x₁, x₂] ↔
        x₁.val < x₂.val ∧ subword w x₁.val x₂.val ∈ CumulativeSet.lang i) ∧
    (∀ (w : List Paren) (x₁ x₂ y₁ y₂ : WordModel w)
      (X Y : CumulativeSet (i + 1)),
      x₁.val < x₂.val → subword w x₁.val x₂.val ∈ CumulativeSet.enc X →
      y₁.val < y₂.val → subword w y₁.val y₂.val ∈ CumulativeSet.enc Y →
      ((eqFormula i).Realize ![x₁, x₂, y₁, y₂] ↔ X = Y)) := by
  induction i with
  | zero =>
    refine ⟨fun w x₁ x₂ => realize_pairZero x₁ x₂, ?_⟩
    intro w x₁ x₂ y₁ y₂ X Y _ _ _ _
    have heq0 : (eqFormula 0).Realize ![x₁, x₂, y₁, y₂] := by
      change (BoundedFormula.not .falsum).Realize ![x₁, x₂, y₁, y₂] default
      simp [BoundedFormula.Realize]
    refine ⟨fun _ => ?_, fun _ => heq0⟩
    let X' : Finset Empty := X
    let Y' : Finset Empty := Y
    suffices X' = Y' from this
    ext z
    exact Empty.elim z
  | succ i ih =>
    rcases ih with ⟨ih_pair, ih_eq⟩
    have hpair_succ : ∀ (w : List Paren) (x₁ x₂ : WordModel w),
        (pairFormula (i + 1)).Realize ![x₁, x₂] ↔
          x₁.val < x₂.val ∧ subword w x₁.val x₂.val ∈ CumulativeSet.lang (i + 1) := by
      intro w x₁ x₂
      change (pairStep (pairFormula i) (eqFormula i)).Realize ![x₁, x₂] ↔ _
      constructor
      · intro hstep
        rw [realize_pairStep] at hstep
        rcases hstep with ⟨⟨hx₁₂, hwL, hwR⟩, hcover, hdist⟩
        have hcov_nat : ∀ u : ℕ, x₁.val < u → u < x₂.val →
            ∃ a b : ℕ, x₁.val < a ∧ a < b ∧ b < x₂.val ∧ (u = a ∨ u = b) ∧
              subword w a b ∈ CumulativeSet.lang i := by
          intro u hu1 hu2
          rcases hcover ⟨u, by omega⟩ hu1 hu2 with ⟨⟨v, hv⟩, hv1, hv2, hpuv | hpvu⟩
          · rcases (ih_pair w ⟨u, by omega⟩ ⟨v, hv⟩).mp hpuv with ⟨huv, hlang⟩
            exact ⟨u, v, hu1, huv, hv2, Or.inl rfl, hlang⟩
          · rcases (ih_pair w ⟨v, hv⟩ ⟨u, by omega⟩).mp hpvu with ⟨hvu, hlang⟩
            exact ⟨v, u, hv1, hvu, hu2, Or.inr rfl, hlang⟩
        rcases exists_partition_blocks (ih_pair w) hx₁₂ hcov_nat
          (x₂.val - (x₁.val + 1)) (x₁.val + 1) rfl (by omega) (by omega)
          (fun _ _ _ hca _ _ => by omega) with
          ⟨blocks, hchain, _, _, hmem_top, hflat⟩
        classical
        have hblock_set : ∀ p ∈ blocks,
            ∃ y : CumulativeSet (i + 1), subword w p.a p.b ∈ CumulativeSet.enc y := by
          intro p hp
          rcases hmem_top p hp with ⟨pa, pb, ha_eq, hb_eq, htop⟩
          rw [inFormula_def, realize_inOfPair] at htop
          rcases (ih_pair w pa pb).mp htop.2.2.2.1 with ⟨_, ⟨y, hy⟩⟩
          rw [ha_eq, hb_eq] at hy
          exact ⟨y, hy⟩
        let getY : BlockPair → CumulativeSet (i + 1) :=
          fun p => if h : ∃ y, subword w p.a p.b ∈ CumulativeSet.enc y then h.choose else
            (Nonempty.some ⟨(∅ : Finset (CumulativeSet i))⟩)
        have hgetY_spec : ∀ p ∈ blocks, subword w p.a p.b ∈ CumulativeSet.enc (getY p) := by
          intro p hp
          have h := hblock_set p hp
          simp [getY, h, h.choose_spec]
        let ys : List (CumulativeSet (i + 1)) := blocks.map getY
        let es : List (List Paren) := blocks.map fun p => subword w p.a p.b
        have ha_lt_pb : ∀ p ∈ blocks, p.a < p.b := by
          intro p hp
          rcases hmem_top p hp with ⟨pa, pb, ha_eq, hb_eq, htop⟩
          rw [inFormula_def, realize_inOfPair] at htop
          have hlt := htop.2.1
          omega
        have hchain_lt : blocks.Pairwise (fun p q => p.a < q.a) :=
          isChain_pairwise_lt hchain ha_lt_pb
        have hys_nodup : ys.Nodup := by
          refine List.Pairwise.map getY (fun {p q} hpq => hpq) ?_
          refine hchain_lt.imp_of_mem fun {p q} hp hq hpq hyeq => ?_
          rcases hmem_top p hp with ⟨pa, pb, ha_eq, hb_eq, htop_p⟩
          rcases hmem_top q hq with ⟨qa, qb, ha_eq', hb_eq', htop_q⟩
          have hne_a : pa ≠ qa := fun h => by
            have := congrArg Fin.val h
            omega
          have hneq := hdist pa pb qa qb htop_p htop_q hne_a
          have hyp := hgetY_spec p hp
          have hyq := hgetY_spec q hq
          rw [← ha_eq, ← hb_eq] at hyp
          rw [← ha_eq', ← hb_eq', ← hyeq] at hyq
          have hpa_lt : pa.val < pb.val := by
            have := ha_lt_pb p hp; omega
          have hqa_lt : qa.val < qb.val := by
            have := ha_lt_pb q hq; omega
          exact hneq ((ih_eq w pa pb qa qb (getY p) (getY p)
            hpa_lt hyp hqa_lt hyq).mpr rfl)
        let _ := instDecidableEqCumulativeSet (i + 1)
        let X : CumulativeSet (i + 2) := ys.toFinset
        refine ⟨hx₁₂, ⟨X, ?_⟩⟩
        rw [CumulativeSet.enc_succ]
        refine ⟨ys, es, hys_nodup, ?_, ?_, ?_⟩
        · intro y
          change y ∈ ys ↔ y ∈ ys.toFinset
          exact List.mem_toFinset.symm
        · simp only [ys, es, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          exact List.forall₂_same.mpr fun p hp => hgetY_spec p hp
        · have hwR' : w[x₂.val] = Paren.rparen := by
            cases hc : w[x₂.val]
            · exact absurd hc hwR
            · rfl
          rw [subword_outer (w := w) hx₁₂ x₂.isLt, hwL, hwR', hflat]
      · suffices hback : ∀ (span : ℕ) (a₁ a₂ : WordModel w),
            a₂.val - a₁.val = span → a₁.val < a₂.val →
            subword w a₁.val a₂.val ∈ CumulativeSet.lang (i + 1) →
            (pairStep (pairFormula i) (eqFormula i)).Realize ![a₁, a₂] from
          fun ⟨hx₁₂, hlang⟩ => hback (x₂.val - x₁.val) x₁ x₂ rfl hx₁₂ hlang
        intro span
        induction span using Nat.strong_induction_on with
        | ind span ih_span =>
          intro a₁ a₂ hspan ha₁₂ ⟨X, hX⟩
          have ha₂_len : a₂.val < w.length := a₂.isLt
          rw [realize_pairStep]
          have hpb := CumulativeSet.enc_isPrimeBalanced hX
          rcases hpb with ⟨m, hm_eq, _⟩
          have hwL : w[a₁.val] = Paren.lparen := by
            have h0 : (subword w a₁.val a₂.val)[0]'(by rw [hm_eq]; simp) = Paren.lparen := by
              simp [hm_eq]
            have hw0 := subword_getElem (w := w) (by omega : a₁.val ≤ a₂.val) ha₂_len
              (k := 0) (by omega)
            rw [h0] at hw0
            exact hw0.symm
          have hwR : w[a₂.val] ≠ Paren.lparen := by
            have hlast : (subword w a₁.val a₂.val)[a₂.val - a₁.val]'(by
                rw [length_subword (by omega) ha₂_len]; omega) = Paren.rparen := by
              have hlen_m : a₂.val - a₁.val = m.length + 1 := by
                have hl := congrArg List.length hm_eq
                rw [length_subword (by omega) ha₂_len] at hl
                simp at hl
                omega
              simp only [hm_eq, hlen_m, List.append_assoc]
              rw [List.getElem_append_right (by simp)]
              simp
            have hw1 := subword_getElem (w := w) (by omega : a₁.val ≤ a₂.val) ha₂_len
              (k := a₂.val - a₁.val) (by omega)
            rw [hlast] at hw1
            have hw1' : w[a₂.val] = Paren.rparen := by
              convert hw1.symm using 2; omega
            simp [hw1']
          refine ⟨⟨ha₁₂, hwL, hwR⟩, ?_, ?_⟩
          · intro u hu1 hu2
            have hX' := hX
            rw [CumulativeSet.enc_succ] at hX'
            rcases hX' with ⟨xs, es, _, _, hrel, hsub_eq⟩
            rw [subword_outer (w := w) ha₁₂ ha₂_len, hwL] at hsub_eq
            have hwR' : w[a₂.val] = Paren.rparen := by
              cases hc : w[a₂.val]
              · exact absurd hc hwR
              · rfl
            rw [hwR'] at hsub_eq
            have hflat_eq : es.flatten = subword w (a₁.val + 1) (a₂.val - 1) :=
              List.append_cancel_left (List.append_cancel_right hsub_eq.symm)
            have hex_blk : ∃ p₁ p₂ : WordModel w,
                a₁.val < p₁.val ∧ p₁.val ≤ u.val ∧ u.val ≤ p₂.val ∧ p₂.val < a₂.val ∧
                subword w p₁.val p₂.val ∈ CumulativeSet.lang i := by
              have hlen_flat : (a₁.val + 1) + es.flatten.length = a₂.val := by
                have hl := congrArg List.length hflat_eq
                rw [length_subword (by omega) (by omega : a₂.val - 1 < w.length)] at hl
                omega
              suffices hscan : ∀ {ys : List (CumulativeSet (i + 1))} {fs : List (List Paren)}
                  {off : ℕ},
                  List.Forall₂ (fun y e => e ∈ CumulativeSet.enc y) ys fs →
                  a₁.val < off → off + fs.flatten.length = a₂.val →
                  subword w off (a₂.val - 1) = fs.flatten →
                  off ≤ u.val →
                  ∃ p₁ p₂ : WordModel w,
                    a₁.val < p₁.val ∧ p₁.val ≤ u.val ∧ u.val ≤ p₂.val ∧ p₂.val < a₂.val ∧
                    subword w p₁.val p₂.val ∈ CumulativeSet.lang i from
                hscan hrel (by omega) hlen_flat hflat_eq.symm (by omega)
              intro ys
              induction ys with
              | nil =>
                intro fs off h0 _ hoff _ hu_ge
                cases h0
                simp at hoff
                omega
              | cons y ys ihy =>
                intro fs off h1 hoff_gt hoff_eq hflat_cur hu_ge
                cases h1 with
                | cons hy hrest =>
                  rename_i e fs'
                  rcases CumulativeSet.enc_isPrimeBalanced hy with ⟨mm, rfl, _⟩
                  let b := off + mm.length + 1
                  have hb_lt : b < a₂.val := by
                    simp only [List.flatten_cons, List.length_append] at hoff_eq
                    dsimp [b] at hoff_eq ⊢; omega
                  have he_sub : subword w off b = [Paren.lparen] ++ mm ++ [Paren.rparen] := by
                    by_cases hfs_nil : fs'.flatten = []
                    · simp only [List.flatten_cons, hfs_nil, List.append_nil,
                        List.length_append, List.length_singleton] at hflat_cur hoff_eq
                      have hb_eq : b = a₂.val - 1 := by dsimp [b] at hoff_eq ⊢; omega
                      rw [hb_eq]; exact hflat_cur
                    · have hsp := subword_split_mid (w := w) (i := off) (m := b) (j := a₂.val - 1)
                        (by dsimp [b]; omega) (by
                          have hpos : 0 < fs'.flatten.length := List.length_pos_of_ne_nil hfs_nil
                          simp only [List.flatten_cons, List.length_append] at hoff_eq
                          dsimp [b] at hoff_eq ⊢; omega)
                      rw [hsp] at hflat_cur
                      simp only [List.flatten_cons] at hflat_cur
                      have hl1 : (subword w off b).length =
                          ([Paren.lparen] ++ mm ++ [Paren.rparen]).length := by
                        rw [length_subword (by dsimp [b]; omega) (by omega : b < w.length)]
                        simp [b]; omega
                      exact List.append_inj_left hflat_cur hl1
                  by_cases hub : u.val ≤ b
                  · refine ⟨⟨off, by omega⟩, ⟨b, by omega⟩, hoff_gt, hu_ge, hub, hb_lt, ⟨y, ?_⟩⟩
                    rw [he_sub]; exact hy
                  · have htail : subword w (b + 1) (a₂.val - 1) = fs'.flatten := by
                      by_cases hfs_nil : fs'.flatten = []
                      · simp only [List.flatten_cons, hfs_nil, List.append_nil,
                          List.length_append, List.length_singleton] at hoff_eq
                        have hb1 : b + 1 = a₂.val := by dsimp [b] at hoff_eq ⊢; omega
                        rw [subword_of_gt (by omega), hfs_nil]
                      · have hsp := subword_split_mid (w := w) (i := off) (m := b)
                          (j := a₂.val - 1) (by dsimp [b]; omega) (by
                            have hpos : 0 < fs'.flatten.length := List.length_pos_of_ne_nil hfs_nil
                            simp only [List.flatten_cons, List.length_append] at hoff_eq
                            dsimp [b] at hoff_eq ⊢; omega)
                        rw [hsp] at hflat_cur
                        simp only [List.flatten_cons] at hflat_cur
                        have hl1 : (subword w off b).length =
                            ([Paren.lparen] ++ mm ++ [Paren.rparen]).length := by
                          rw [length_subword (by dsimp [b]; omega) (by omega : b < w.length)]
                          simp [b]; omega
                        exact List.append_inj_right hflat_cur hl1
                    exact ihy hrest (by omega) (by
                        simp only [List.flatten_cons, List.length_append] at hoff_eq
                        dsimp [b] at hoff_eq ⊢; omega) htail (by omega)
            rcases hex_blk with ⟨p₁, p₂, hp1a, hp1u, hup2, hp2a, hp_lang⟩
            have hp12 : p₁.val < p₂.val := by
              rcases hp_lang with ⟨Yp, hYp⟩
              rcases CumulativeSet.enc_isPrimeBalanced hYp with ⟨mm, hmm, _⟩
              have hl := congrArg List.length hmm
              rw [length_subword (by omega) p₂.isLt] at hl
              simp at hl
              omega
            by_cases hu_eq1 : u = p₁
            · subst hu_eq1
              exact ⟨p₂, by omega, hp2a, Or.inl ((ih_pair w u p₂).mpr ⟨hp12, hp_lang⟩)⟩
            · by_cases hu_eq2 : u = p₂
              · subst hu_eq2
                exact ⟨p₁, hp1a, by omega, Or.inr ((ih_pair w p₁ u).mpr ⟨hp12, hp_lang⟩)⟩
              · have hp_lang' : subword w p₁.val p₂.val ∈ CumulativeSet.lang (i + 1) := by
                  rcases hp_lang with ⟨Yp, hYp⟩
                  exact ⟨embedCumulative Yp, by rw [enc_embedCumulative]; exact hYp⟩
                have hstep_p := ih_span (p₂.val - p₁.val) (by omega) p₁ p₂ rfl hp12 hp_lang'
                rw [realize_pairStep] at hstep_p
                have hu1' : p₁.val < u.val := by
                  have : u.val ≠ p₁.val := fun h => hu_eq1 (Fin.ext h)
                  omega
                have hu2' : u.val < p₂.val := by
                  have : u.val ≠ p₂.val := fun h => hu_eq2 (Fin.ext h)
                  omega
                rcases hstep_p.2.1 u hu1' hu2' with ⟨v, hv1, hv2, hpair_uv⟩
                exact ⟨v, by omega, by omega, hpair_uv⟩
          · intro b₁ b₂ c₁ c₂ hb_in hc_in hbc_ne heq_bc
            have hchar := inFormula_characterizes_elements (ih_pair w) ha₁₂ hX
            rcases hchar.2.1 b₁ b₂ hb_in with ⟨Yb, _, hYb_enc⟩
            rcases hchar.2.1 c₁ c₂ hc_in with ⟨Yc, _, hYc_enc⟩
            have hb12 : b₁.val < b₂.val := by
              rw [realize_inOfPair] at hb_in; exact hb_in.2.1
            have hc12 : c₁.val < c₂.val := by
              rw [realize_inOfPair] at hc_in; exact hc_in.2.1
            have hY_eq : Yb = Yc :=
              (ih_eq w b₁ b₂ c₁ c₂ Yb Yc hb12 hYb_enc hc12 hYc_enc).mp heq_bc
            subst hY_eq
            exact hchar.2.2 b₁ b₂ c₁ c₂ hb_in hc_in hbc_ne Yb hYb_enc hYc_enc
    refine ⟨hpair_succ, ?_⟩
    intro w x₁ x₂ y₁ y₂ X Y hx₁₂ hX hy₁₂ hY
    change (eqStep (pairFormula i) (eqFormula i)).Realize ![x₁, x₂, y₁, y₂] ↔ X = Y
    rw [realize_eqStep]
    have hcharX := inFormula_characterizes_elements (ih_pair w) hx₁₂ hX
    have hcharY := inFormula_characterizes_elements (ih_pair w) hy₁₂ hY
    constructor
    · rintro ⟨hfwd, hbwd⟩
      let X' : Finset (CumulativeSet (i + 1)) := X
      let Y' : Finset (CumulativeSet (i + 1)) := Y
      suffices X' = Y' from this
      ext z
      change CumulativeSet.mem z X ↔ CumulativeSet.mem z Y
      constructor
      · intro hzX
        rcases hcharX.1 z hzX with ⟨a₁, a₂, ha_in, ha_enc⟩
        rcases hfwd a₁ a₂ ha_in with ⟨b₁, b₂, hb_in, heq_ab⟩
        rcases hcharY.2.1 b₁ b₂ hb_in with ⟨z', hz'Y, hb_enc⟩
        have ha12 : a₁.val < a₂.val := by
          rw [inFormula_def, realize_inOfPair] at ha_in; exact ha_in.2.1
        have hb12 : b₁.val < b₂.val := by
          rw [realize_inOfPair] at hb_in; exact hb_in.2.1
        have hzz' : z = z' := (ih_eq w a₁ a₂ b₁ b₂ z z' ha12 ha_enc hb12 hb_enc).mp heq_ab
        rwa [hzz']
      · intro hzY
        rcases hcharY.1 z hzY with ⟨b₁, b₂, hb_in, hb_enc⟩
        rcases hbwd b₁ b₂ hb_in with ⟨a₁, a₂, ha_in, heq_ab⟩
        rcases hcharX.2.1 a₁ a₂ ha_in with ⟨z', hz'X, ha_enc⟩
        have ha12 : a₁.val < a₂.val := by
          rw [realize_inOfPair] at ha_in; exact ha_in.2.1
        have hb12 : b₁.val < b₂.val := by
          rw [inFormula_def, realize_inOfPair] at hb_in; exact hb_in.2.1
        have hzz' : z' = z := (ih_eq w a₁ a₂ b₁ b₂ z' z ha12 ha_enc hb12 hb_enc).mp heq_ab
        rwa [← hzz']
    · rintro rfl
      refine ⟨?_, ?_⟩
      · intro a₁ a₂ ha_in
        rcases hcharX.2.1 a₁ a₂ ha_in with ⟨z, hzX, ha_enc⟩
        rcases hcharY.1 z hzX with ⟨b₁, b₂, hb_in, hb_enc⟩
        have ha12 : a₁.val < a₂.val := by
          rw [realize_inOfPair] at ha_in; exact ha_in.2.1
        have hb12 : b₁.val < b₂.val := by
          rw [inFormula_def, realize_inOfPair] at hb_in; exact hb_in.2.1
        exact ⟨b₁, b₂, hb_in, (ih_eq w a₁ a₂ b₁ b₂ z z ha12 ha_enc hb12 hb_enc).mpr rfl⟩
      · intro b₁ b₂ hb_in
        rcases hcharY.2.1 b₁ b₂ hb_in with ⟨z, hzY, hb_enc⟩
        rcases hcharX.1 z hzY with ⟨a₁, a₂, ha_in, ha_enc⟩
        have ha12 : a₁.val < a₂.val := by
          rw [inFormula_def, realize_inOfPair] at ha_in; exact ha_in.2.1
        have hb12 : b₁.val < b₂.val := by
          rw [realize_inOfPair] at hb_in; exact hb_in.2.1
        exact ⟨a₁, a₂, ha_in, (ih_eq w a₁ a₂ b₁ b₂ z z ha12 ha_enc hb12 hb_enc).mpr rfl⟩

/-- Correctness of $\varphi_n$ (`regame.tex` line 379):
`WordModel w ⊨ WordFO.phi n ↔ w ∈ CumulativeSet.lang n`. -/
theorem realize_phi_iff_mem_lang (n : ℕ) (w : List Paren) :
    WordModel w ⊨ phi n ↔ w ∈ CumulativeSet.lang n := by
  rw [realize_phi_iff]
  constructor
  · rintro ⟨x₁, x₂, hbounds, hp⟩
    rcases ((pair_and_eq_iff n).1 w x₁ x₂).mp hp with ⟨hx₁₂, hlang⟩
    have hwpos : 0 < w.length := by omega
    have hx1_zero : x₁.val = 0 := by
      have h0 : x₁.val ≤ (⟨0, hwpos⟩ : WordModel w).val := (hbounds ⟨0, hwpos⟩).1
      dsimp at h0
      omega
    have hx2_last : x₂.val = w.length - 1 := by
      have hlast : (⟨w.length - 1, by omega⟩ : WordModel w).val ≤ x₂.val :=
        (hbounds ⟨w.length - 1, by omega⟩).2
      dsimp at hlast
      omega
    rw [hx1_zero, hx2_last, subword_zero_last hwpos] at hlang
    exact hlang
  · intro hlang
    rcases hlang with ⟨X, hX⟩
    rcases CumulativeSet.enc_isPrimeBalanced hX with ⟨m, hm, _⟩
    have hw_len : 2 ≤ w.length := by simp [hm]
    refine ⟨⟨0, by omega⟩, ⟨w.length - 1, by omega⟩, ?_, ?_⟩
    · intro z
      have hzlt : z.val < w.length := z.isLt
      dsimp
      omega
    · refine ((pair_and_eq_iff n).1 w ⟨0, by omega⟩ ⟨w.length - 1, by omega⟩).mpr
        ⟨by dsimp; omega, ?_⟩
      dsimp only
      rw [subword_zero_last (by omega)]
      exact ⟨X, hX⟩

/-- The sentence $\varphi_n$ defines the finite language $L_n = \mathrm{CumulativeSet.lang}\ n$. -/
theorem sentenceLang_phi (n : ℕ) :
    sentenceLang (phi n) = CumulativeSet.lang n := by
  ext w
  exact realize_phi_iff_mem_lang n w

/-! ### Theorem 4.2 (`\label{cor:gap}`): Non-elementary succinctness gap -/

/-- **Theorem 4.2 (`\label{cor:gap}`)** of Vilander (2021):
$\mathrm{FO}(<, P)$ is non-elementarily more succinct than $\mathrm{RE}$ on words.

There exist constants $C, c \in \mathbb{N}$ with $0 < c$ such that for every $n \ge 1$, the
first-order sentence $\varphi_n$ (`WordFO.phi n`) defines the finite language $L_n$ with
formula size at most $C \cdot c^n$, while every regular expression $R$ defining the same
language satisfies $\mathrm{twr}(n - 1) \le \mathrm{size}(R)$. -/
theorem fo_nonElementarily_more_succinct_than_re :
    ∃ C c : ℕ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      sentenceLang (phi n) = CumulativeSet.lang n ∧
      sentenceSize (phi n) ≤ C * c ^ n ∧
      ∀ R : RegularExpression Paren,
        R.matches' = sentenceLang (phi n) →
        tower (n - 1) ≤ reSize R := by
  rcases exists_exp_bound_phi with ⟨C, c, hc_pos, hsize⟩
  refine ⟨C, c, hc_pos, fun n hn => ⟨sentenceLang_phi n, hsize n, fun R hR => ?_⟩⟩
  rw [sentenceLang_phi] at hR
  have hfin : Set.Finite (CumulativeSet.lang n : Set (List Paren)) := CumulativeSet.finite_lang n
  have htwr : tower n ≤ Set.ncard (CumulativeSet.lang n : Set (List Paren)) :=
    CumulativeSet.tower_le_ncard_lang n
  have hlt : Set.ncard (CumulativeSet.lang n : Set (List Paren)) < 2 ^ reSize R :=
    ncard_lt_two_pow_reSize hfin R hR
  cases n with
  | zero => omega
  | succ m =>
    have hpow_lt : 2 ^ tower m < 2 ^ reSize R := by
      have hts : tower (m + 1) = 2 ^ tower m := tower_succ m
      omega
    have hlt_m : tower m < reSize R := (Nat.pow_lt_pow_iff_right (by omega)).mp hpow_lt
    simp only [Nat.add_sub_cancel]
    omega

end WordFO

end Papers.arxiv_2109_08324
