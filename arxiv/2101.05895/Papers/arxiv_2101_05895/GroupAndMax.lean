module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05895.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic

/-!
# Ramsey Function for Groups and Max Monoids

Formalization of Sections 3.1 and 3.2 of Ismaël Jecker's *A Ramsey Theorem for Finite Monoids*
(`arXiv:2101.05895`):

- Section 3.1: `group_prefix_prod_eq_iff` (`lemma::pref`) and `ramseyFun_group`
  (`proposition:group_valram`), proving `R_G(k) = k |G|` for every finite group `G`.
- Section 3.2: `ramseyFun_maxMonoid` (`proposition:maxsemigroup_valram`), proving
  `R_{H_n}(k) = k^n` for every max monoid `H_n` (`n ≥ 1`), together with the witness words
  `maxWitnessWord` and the concrete example for `k = 2, 3` (`Example`, `main.tex:1161`).
-/

public section

namespace Papers.arxiv_2101_05895

section GroupRamsey

/-- **Lemma `lemma::pref`** (`main.tex:901`): in a group `G`, two prefixes `u[0, i]` and `u[0, j]`
(`i ≤ j`) of a word `u : List G` reduce to the same element if and only if the intermediate factor
`u[i, j]` reduces to the neutral element `1`. -/
theorem group_prefix_prod_eq_iff {G : Type*} [Group G] (u : List G) {i j : ℕ} (hij : i ≤ j) :
    (u.take i).prod = (u.take j).prod ↔ (wordSlice u i j).prod = 1 := by
  have hmul : (u.take i).prod * (wordSlice u i j).prod = (u.take j).prod := by
    rw [← List.prod_append, take_append_wordSlice u hij]
  constructor
  · intro h
    calc
      (wordSlice u i j).prod = (u.take i).prod⁻¹ * ((u.take i).prod * (wordSlice u i j).prod) := by
        simp
      _ = (u.take i).prod⁻¹ * (u.take j).prod := by rw [hmul]
      _ = (u.take i).prod⁻¹ * (u.take i).prod := by rw [h]
      _ = 1 := inv_mul_cancel _
  · intro h
    calc
      (u.take i).prod = (u.take i).prod * 1 := (mul_one _).symm
      _ = (u.take i).prod * (wordSlice u i j).prod := by rw [h]
      _ = (u.take j).prod := hmul

/-- Algorithm `Alg_1` (`main.tex:934`): every word of length `k |G|` over a finite group `G`
admits a Ramsey `k`-decomposition. -/
theorem group_hasRamseyDecomp_of_length {G : Type*} [Group G] [Finite G] (k : ℕ)
    {u : List G} (hu : u.length = k * Nat.card G) : HasRamseyDecomp k u := by
  let f : Fin (k * Nat.card G + 1) → G := fun i ↦ (u.take i.val).prod
  obtain ⟨g, s, hs_strict, hs_le, hs_eq⟩ := exists_strictMono_fiber k f
  have hs_val : ∀ i : Fin (k + 1), (u.take (s i)).prod = g := fun i ↦ by
    obtain ⟨hi, hfi⟩ := hs_eq i
    exact hfi
  exact HasRamseyDecomp.of_decomp {
    prefixWord := u.take (s 0)
    factors := fun i ↦ wordSlice u (s i.castSucc) (s i.succ)
    suffixWord := u.drop (s (Fin.last k))
    idem := 1
    isIdempotent := IsIdempotentElem.one
    factors_ne_nil := fun i ↦ by
      apply wordSlice_ne_nil
      · exact hs_strict Fin.castSucc_lt_succ
      · rw [hu]; exact hs_le i.succ
    factors_prod := fun i ↦ by
      rw [← group_prefix_prod_eq_iff u (hs_strict.monotone (Fin.castSucc_le_succ i)),
        hs_val i.castSucc, hs_val i.succ]
    eq_append := eq_append_wordSlice_of_monotone u s hs_strict.monotone }

/-- Witness construction (`main.tex:973`): for every finite group `G` and `k ≥ 1`, there exists
a word `u_G : List G` of length `k |G| - 1` admitting no Ramsey `k`-decomposition. -/
theorem group_exists_no_ramseyDecomp {G : Type*} [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k) :
    ∃ u : List G, u.length = k * Nat.card G - 1 ∧ ¬ HasRamseyDecomp k u := by
  classical
  have := Fintype.ofFinite G
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard_eq : Nat.card G = n := Nat.card_eq_fintype_card
  obtain ⟨e₀⟩ := Fintype.truncEquivFin G
  let e : Fin n ≃ G :=
    (Equiv.swap (⟨0, hn_pos⟩ : Fin n) (e₀ 1)).trans e₀.symm
  have he0 : e ⟨0, hn_pos⟩ = 1 := by
    simp [e]
  -- Build the prefix-value word `v` of length `k * n` containing each element of `G` `k` times.
  let v : List G := (List.ofFn e).flatMap (fun g ↦ List.replicate k g)
  have hv_len : v.length = k * n := by
    have hsum : (List.ofFn (fun _ : Fin n ↦ k)).sum = n * k := by
      simp [List.ofFn_const]
    calc
      v.length = ((List.ofFn e).map (fun g ↦ (List.replicate k g).length)).sum := by
        simp [v, List.length_flatMap]
      _ = (List.ofFn (fun _ : Fin n ↦ k)).sum := by
        simp [List.map_ofFn, Function.comp_def]
      _ = n * k := hsum
      _ = k * n := Nat.mul_comm n k
  have hv_count : ∀ g : G, v.count g = k := by
    intro g
    have hcount_flat :
        v.count g = (List.ofFn (fun i : Fin n ↦ (List.replicate k (e i)).count g)).sum := by
      simp [v, List.count_flatMap, List.map_ofFn, Function.comp_def]
    rw [hcount_flat]
    have hbij : ∀ i : Fin n,
        (List.replicate k (e i)).count g = if i = e.symm g then k else 0 := by
      intro i
      rw [List.count_replicate]
      by_cases hi : i = e.symm g
      · subst hi; simp
      · have hne : e i ≠ g := fun h ↦ hi (by simpa using congrArg e.symm h)
        simp [hi, hne]
    have hfun : (fun i : Fin n ↦ (List.replicate k (e i)).count g) =
        fun i : Fin n ↦ if i = e.symm g then k else 0 := funext hbij
    rw [hfun]
    have hsum_ite : ∀ (m : ℕ) (idx : Fin m),
        (List.ofFn (fun i : Fin m ↦ if i = idx then k else 0)).sum = k := by
      intro m
      induction m with
      | zero => intro idx; exact Fin.elim0 idx
      | succ m ih =>
        intro idx
        rw [List.ofFn_succ, List.sum_cons]
        refine Fin.cases ?_ ?_ idx
        · simp
        · intro j
          have hne0 : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
          have hsucc : (fun i : Fin m ↦ if i.succ = j.succ then k else 0) =
              fun i : Fin m ↦ if i = j then k else 0 := by
            funext i; simp
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), Nat.zero_add, hsucc, ih j]
    exact hsum_ite n (e.symm g)
  have hkn_pos : 0 < k * n := Nat.mul_pos hk hn_pos
  have hv0 : v[0]'(by omega) = 1 := by
    have hhead : (List.ofFn e).head (by simp [Nat.ne_of_gt hn_pos]) = 1 := by
      rw [List.head_eq_getElem_zero, List.getElem_ofFn]
      exact he0
    have hofFn_ne : List.ofFn e ≠ [] := by
      rw [← List.length_pos_iff, List.length_ofFn]
      exact hn_pos
    obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hofFn_ne
    have ha : a = 1 := by
      have : (a :: t).head (List.cons_ne_nil a t) = 1 := by simpa [hat] using hhead
      exact this
    have hv_eq : v = List.replicate k (1 : G) ++ t.flatMap (fun g ↦ List.replicate k g) := by
      simp only [v, hat, List.flatMap_cons, ha]
    have hrep : List.replicate k (1 : G) = 1 :: List.replicate (k - 1) (1 : G) := by
      cases k with
      | zero => omega
      | succ k' => rfl
    have hv_cons : v = 1 :: (List.replicate (k - 1) (1 : G) ++
        t.flatMap (fun g ↦ List.replicate k g)) := by
      rw [hv_eq, hrep, List.cons_append]
    simp [hv_cons]
  -- Define `u` of length `k * n - 1` with `u[i] = (v[i])⁻¹ * v[i + 1]`.
  let u : List G := List.ofFn fun i : Fin (k * n - 1) ↦
    (v[i.val]'(by omega))⁻¹ * v[i.val + 1]'(by omega)
  have hu_len : u.length = k * n - 1 := by simp [u]
  have htake_prod : ∀ m (hm : m < k * n), (u.take m).prod = v[m]'(by omega) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [hv0]
    | succ m ih =>
      intro hm
      have hm_lt_u : m < u.length := by omega
      have htake_succ : u.take (m + 1) = u.take m ++ [u[m]'hm_lt_u] := by
        rw [List.take_add_one]
        simp [List.getElem?_eq_getElem hm_lt_u]
      rw [htake_succ, List.prod_append, List.prod_singleton, ih (by omega)]
      have hum : u[m]'hm_lt_u = (v[m]'(by omega))⁻¹ * v[m + 1]'(by omega) := by
        simp [u]
      rw [hum, mul_inv_cancel_left]
  refine ⟨u, by rw [hu_len, hcard_eq], ?_⟩
  intro hdec
  obtain ⟨d⟩ := hdec.toNonempty
  have hidem : d.idem = 1 := IsIdempotentElem.iff_eq_one.mp d.isIdempotent
  -- Extract `k + 1` strictly increasing positions `prefLen 0 < ⋯ < prefLen k ≤ u.length`.
  let prefLen : Fin (k + 1) → ℕ := fun j ↦
    d.prefixWord.length + ((List.ofFn d.factors).take j.val).flatten.length
  have hpos_strict : StrictMono prefLen := by
    intro a b hab
    have hsplit_take : (List.ofFn d.factors).take b.val =
        (List.ofFn d.factors).take a.val ++
        ((List.ofFn d.factors).drop a.val).take (b.val - a.val) := by
      have hba : b.val = a.val + (b.val - a.val) := by omega
      conv_lhs => rw [hba]
      exact List.take_add
    have hne_mid : ((List.ofFn d.factors).drop a.val).take (b.val - a.val) ≠ [] := by
      rw [← List.length_pos_iff, List.length_take, List.length_drop, List.length_ofFn]
      omega
    obtain ⟨w, ws, hws⟩ := List.exists_cons_of_ne_nil hne_mid
    have hw_mem : w ∈ List.ofFn d.factors := by
      have : w ∈ ((List.ofFn d.factors).drop a.val).take (b.val - a.val) := by simp [hws]
      exact List.mem_of_mem_drop (List.mem_of_mem_take this)
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hw_mem
    have hlen_pos : 0 < (d.factors idx).length :=
      List.length_pos_iff.mpr (d.factors_ne_nil idx)
    dsimp only [prefLen]
    rw [hsplit_take, List.flatten_append, hws, List.flatten_cons, List.length_append,
      List.length_append]
    omega
  have hpos_le : ∀ j : Fin (k + 1), prefLen j ≤ u.length := by
    intro j
    have hu_len_eq : u.length = d.prefixWord.length +
        (List.ofFn d.factors).flatten.length + d.suffixWord.length := by
      have h := congrArg List.length d.eq_append
      simp only [List.length_append] at h
      omega
    have htake_le : ((List.ofFn d.factors).take j.val).flatten.length ≤
        (List.ofFn d.factors).flatten.length := by
      have hsub := List.take_append_drop j.val (List.ofFn d.factors)
      have hlen := congrArg (fun L : List (List G) ↦ L.flatten.length) hsub
      rw [List.flatten_append, List.length_append] at hlen
      omega
    dsimp only [prefLen]
    omega
  have htake_eq : ∀ j : Fin (k + 1),
      u.take (prefLen j) = d.prefixWord ++ ((List.ofFn d.factors).take j.val).flatten := by
    intro j
    have hsub := List.take_append_drop j.val (List.ofFn d.factors)
    have hflat : (List.ofFn d.factors).flatten =
        ((List.ofFn d.factors).take j.val).flatten ++
        ((List.ofFn d.factors).drop j.val).flatten := by
      rw [← List.flatten_append, hsub]
    have hu_eq : u = (d.prefixWord ++ ((List.ofFn d.factors).take j.val).flatten) ++
        (((List.ofFn d.factors).drop j.val).flatten ++ d.suffixWord) := by
      conv_lhs => rw [d.eq_append]
      rw [hflat]
      simp only [List.append_assoc]
    conv_lhs => rw [hu_eq]
    rw [List.take_left' (by simp [prefLen])]
  have htake_prod_eq : ∀ j : Fin (k + 1), (u.take (prefLen j)).prod = d.prefixWord.prod := by
    intro j
    rw [htake_eq j, List.prod_append, List.prod_flatten]
    have hall : ∀ x ∈ ((List.ofFn d.factors).take j.val).map List.prod, x = 1 := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hw)
      rw [d.factors_prod idx, hidem]
    rw [List.prod_eq_one hall, mul_one]
  set g0 := d.prefixWord.prod
  have hfin_card :
      k + 1 ≤ (Finset.univ.filter (fun idx : Fin v.length ↦ v[idx.val] = g0)).card := by
    let emb : Fin (k + 1) ↪ Fin v.length :=
      ⟨fun j ↦ ⟨prefLen j, by have := hpos_le j; omega⟩, fun a b hab ↦
        hpos_strict.injective (congrArg Fin.val hab)⟩
    have hsub : Finset.univ.map emb ⊆
        Finset.univ.filter (fun idx : Fin v.length ↦ v[idx.val] = g0) := by
      intro idx hidx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hidx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : prefLen j < k * n := by have := hpos_le j; omega
      have hp := htake_prod (prefLen j) hlt
      rw [htake_prod_eq j] at hp
      exact hp.symm
    have hle := Finset.card_le_card hsub
    simpa [Finset.card_map, Fintype.card_fin] using hle
  have hcount_eq : (Finset.univ.filter (fun idx : Fin v.length ↦ v[idx.val] = g0)).card =
      v.count g0 := by
    have hL : ∀ (L : List G),
        (Finset.univ.filter (fun idx : Fin L.length ↦ L[idx.val] = g0)).card = L.count g0 := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.count_cons]
        have hpart : (Finset.univ.filter
              (fun idx : Fin (a :: t).length ↦ (a :: t)[idx.val] = g0)).card =
            (if a = g0 then 1 else 0) +
            (Finset.univ.filter (fun idx : Fin t.length ↦ t[idx.val] = g0)).card := by
          have huniv : (Finset.univ : Finset (Fin (t.length + 1))) =
              insert 0 (Finset.univ.map (Fin.succEmb t.length)) := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
            exact Fin.cases (Or.inl rfl) (fun y ↦ Or.inr ⟨y, rfl⟩) x
          have hnotmem : (0 : Fin (t.length + 1)) ∉ Finset.univ.map (Fin.succEmb t.length) := by
            simp
          change (Finset.univ.filter
              (fun idx : Fin (t.length + 1) ↦ (a :: t)[idx.val] = g0)).card = _
          rw [huniv, Finset.filter_insert]
          have hfilt_map : (Finset.univ.map (Fin.succEmb t.length)).filter
              (fun idx : Fin (t.length + 1) ↦ (a :: t)[idx.val] = g0) =
              (Finset.univ.filter (fun idx : Fin t.length ↦ t[idx.val] = g0)).map
                (Fin.succEmb t.length) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨y, rfl⟩, hy⟩
              exact ⟨y, hy, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              exact ⟨⟨y, rfl⟩, hy⟩
          have hnotmem' :
              (0 : Fin (t.length + 1)) ∉ (Finset.univ.map (Fin.succEmb t.length)).filter
                (fun idx : Fin (t.length + 1) ↦ (a :: t)[idx.val] = g0) :=
            fun h ↦ hnotmem (Finset.mem_filter.mp h).1
          by_cases ha0 : a = g0
          · have h0 : (a :: t)[(0 : Fin (t.length + 1)).val] = g0 := ha0
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h),
              Finset.card_insert_of_notMem hnotmem', hfilt_map, Finset.card_map, Nat.add_comm]
          · have h0 : ¬ (a :: t)[(0 : Fin (t.length + 1)).val] = g0 := ha0
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), hfilt_map, Finset.card_map,
              Nat.zero_add]
        rw [hpart, ih]
        by_cases ha : a = g0
        · subst ha; simp [Nat.add_comm]
        · simp [ha, beq_false_of_ne ha]
    exact hL v
  rw [hcount_eq, hv_count g0] at hfin_card
  omega

/-- **Proposition 1 (`proposition:group_valram`, `main.tex:873`)**: for every finite group `G` and
every `k ∈ ℕ`, `R_G(k) = k |G|`. -/
theorem ramseyFun_group (G : Type*) [Group G] [Finite G] (k : ℕ) :
    ramseyFun G k = k * Nat.card G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  apply le_antisymm
  · exact ramseyFun_le (fun u hu ↦ group_hasRamseyDecomp_of_length k hu)
  · obtain ⟨u, hulen, hno⟩ := group_exists_no_ramseyDecomp (G := G) hk
    have hne : { N : ℕ | ∀ w : List G, w.length = N → HasRamseyDecomp k w }.Nonempty :=
      ⟨k * Nat.card G, fun w hw ↦ group_hasRamseyDecomp_of_length k hw⟩
    have hlt := lt_ramseyFun_of_not_hasRamseyDecomp hne hno
    rw [hulen] at hlt
    omega

end GroupRamsey

section MaxMonoidRamsey

/-- Splitting a word of length `k * m` into `k` consecutive blocks of length `m`. -/
private lemma list_eq_flatten_blocks {α : Type*} (k m : ℕ) (u : List α) (hu : u.length = k * m) :
    ∃ bs : Fin k → List α,
      (∀ i : Fin k, (bs i).length = m) ∧ u = (List.ofFn bs).flatten := by
  let s : Fin (k + 1) → ℕ := fun i ↦ i.val * m
  have hs_mono : Monotone s := fun a b hab ↦ Nat.mul_le_mul_right m hab
  refine ⟨fun i ↦ wordSlice u (s i.castSucc) (s i.succ), ?_, ?_⟩
  · intro i
    rw [wordSlice_length (hs_mono (Fin.castSucc_le_succ i))]
    · dsimp only [s]
      rw [Fin.val_succ, Fin.val_castSucc, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    · rw [hu]
      exact Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
  · have hde := eq_append_wordSlice_of_monotone u s hs_mono
    have hs0 : u.take (s 0) = [] := by simp [s]
    have hslast : u.drop (s (Fin.last k)) = [] := by
      rw [List.drop_eq_nil_iff, hu]
      simp [s]
    simpa [hs0, hslast] using hde

/-- Algorithm `Alg_2` (`main.tex:1043`): every word of length `k ^ n` over the max monoid
`MaxMonoid n` (`n ≥ 1`) admits a Ramsey `k`-decomposition. -/
theorem maxMonoid_hasRamseyDecomp_of_length :
    ∀ (n : ℕ) [NeZero n] (k : ℕ) {u : List (MaxMonoid n)},
      u.length = k ^ n → HasRamseyDecomp k u
  | 0, h0, _, _, _ => absurd rfl h0.out
  | 1, _, k, u, hu => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hasRamseyDecomp_zero u
    obtain ⟨bs, hbs_len, hu_eq⟩ := list_eq_flatten_blocks k 1 u (by simpa using hu)
    exact HasRamseyDecomp.of_decomp {
      prefixWord := []
      factors := bs
      suffixWord := []
      idem := 1
      isIdempotent := IsIdempotentElem.one
      factors_ne_nil := fun i ↦ by
        rw [← List.length_pos_iff, hbs_len i]
        omega
      factors_prod := fun i ↦ by
        apply MaxMonoid.ext
        exact Fin.ext (by omega)
      eq_append := by simpa using hu_eq }
  | n + 2, _, k, u, hu => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hasRamseyDecomp_zero u
    have hu' : u.length = k * k ^ (n + 1) := by
      rw [hu, pow_succ']
    obtain ⟨bs, hbs_len, hu_eq⟩ := list_eq_flatten_blocks k (k ^ (n + 1)) u hu'
    have hpow_pos : 0 < k ^ (n + 1) := Nat.pow_pos hk
    by_cases hall : ∀ i : Fin k, MaxMonoid.top (n + 1) ∈ bs i
    · exact HasRamseyDecomp.of_decomp {
        prefixWord := []
        factors := bs
        suffixWord := []
        idem := MaxMonoid.top (n + 1)
        isIdempotent := MaxMonoid.isIdempotentElem _
        factors_ne_nil := fun i ↦ by
          rw [← List.length_pos_iff, hbs_len i]
          exact hpow_pos
        factors_prod := fun i ↦ by
          have hne : bs i ≠ [] := by
            rw [← List.length_pos_iff, hbs_len i]
            exact hpow_pos
          exact (MaxMonoid.list_prod_eq_top_iff_of_ne_nil hne).mpr (hall i)
        eq_append := by simpa using hu_eq }
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hlt_all : ∀ a ∈ bs i, a.val.val < n + 1 := by
        intro a ha
        have hne_top : a ≠ MaxMonoid.top (n + 1) := fun heq ↦ hi (heq ▸ ha)
        have hne_val : a.val.val ≠ n + 1 := fun hv ↦ by
          apply hne_top
          apply MaxMonoid.ext
          rw [MaxMonoid.val_top]
          exact Fin.ext hv
        omega
      let liftList : ∀ (L : List (MaxMonoid (n + 2))),
          (∀ a ∈ L, a.val.val < n + 1) →
          ∃ L' : List (MaxMonoid (n + 1)),
            L'.map (MaxMonoid.castLE (Nat.le_succ (n + 1))) = L := by
        intro L
        induction L with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons a t ih =>
          intro hL
          obtain ⟨t', ht'⟩ := ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
          have ha : a.val.val < n + 1 := hL a (List.mem_cons_self ..)
          refine ⟨⟨⟨a.val.val, ha⟩⟩ :: t', ?_⟩
          simp only [List.map_cons, ht']
          congr 1
          apply MaxMonoid.ext
          rw [MaxMonoid.val_castLE]
          exact Fin.ext rfl
      obtain ⟨w, hw⟩ := liftList (bs i) hlt_all
      have hw_len : w.length = k ^ (n + 1) := by
        have := congrArg List.length hw
        rw [List.length_map, hbs_len i] at this
        exact this
      have hw_dec : HasRamseyDecomp k w :=
        maxMonoid_hasRamseyDecomp_of_length (n + 1) k hw_len
      have hbs_dec : HasRamseyDecomp k (bs i) := by
        rw [← hw]
        exact hw_dec.map (MaxMonoid.castLE (Nat.le_succ (n + 1)))
      have hsplit : u = ((List.ofFn bs).take i.val).flatten ++ bs i ++
          ((List.ofFn bs).drop (i.val + 1)).flatten := by
        have hlist : List.ofFn bs =
            (List.ofFn bs).take i.val ++ [bs i] ++ (List.ofFn bs).drop (i.val + 1) := by
          have hi_lt : i.val < (List.ofFn bs).length := by simp
          have hdrop := List.cons_getElem_drop_succ (h := hi_lt)
          have hget : (List.ofFn bs)[i.val]'hi_lt = bs i := by simp
          rw [hget] at hdrop
          calc
            List.ofFn bs = (List.ofFn bs).take i.val ++ (List.ofFn bs).drop i.val :=
              (List.take_append_drop i.val _).symm
            _ = (List.ofFn bs).take i.val ++ (bs i :: (List.ofFn bs).drop (i.val + 1)) := by
              rw [← hdrop]
            _ = (List.ofFn bs).take i.val ++ [bs i] ++ (List.ofFn bs).drop (i.val + 1) := by
              simp [List.append_assoc]
        calc
          u = (List.ofFn bs).flatten := hu_eq
          _ = ((List.ofFn bs).take i.val ++ [bs i] ++ (List.ofFn bs).drop (i.val + 1)).flatten := by
            rw [← hlist]
          _ = ((List.ofFn bs).take i.val).flatten ++ bs i ++
              ((List.ofFn bs).drop (i.val + 1)).flatten := by
            simp only [List.flatten_append, List.flatten_singleton]
      rw [hsplit]
      exact hbs_dec.append_left_right _ _

/-- Witness word `u_{n+1} ∈ H_{n+1}^*` of length `k ^ (n + 1) - 1` with no Ramsey
`k`-decomposition (Section 3.2, `main.tex:1106`):
`u_1 = 1^{k-1}`, `u_{n+2} = (u_{n+1} · top)^{k-1} · u_{n+1}`. -/
def maxWitnessWord (k : ℕ) : (n : ℕ) → List (MaxMonoid (n + 1))
  | 0 => List.replicate (k - 1) 1
  | n + 1 =>
    let prev := (maxWitnessWord k n).map (MaxMonoid.castLE (Nat.le_succ (n + 1)))
    (List.replicate (k - 1) (prev ++ [MaxMonoid.top (n + 1)])).flatten ++ prev

/-- The witness word `maxWitnessWord k n` has length `k ^ (n + 1) - 1` for `k ≥ 1`. -/
theorem maxWitnessWord_length {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, (maxWitnessWord k n).length = k ^ (n + 1) - 1
  | 0 => by simp [maxWitnessWord]
  | n + 1 => by
    have ih := maxWitnessWord_length hk n
    have hpow : 1 ≤ k ^ (n + 1) := Nat.one_le_pow (n + 1) k hk
    simp only [maxWitnessWord, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, List.length_map, List.length_singleton, ih]
    have h1 : k ^ (n + 1) - 1 + 1 = k ^ (n + 1) := Nat.sub_add_cancel hpow
    rw [h1]
    have h2 : (k - 1) * k ^ (n + 1) + k ^ (n + 1) = k ^ (n + 2) := by
      calc
        (k - 1) * k ^ (n + 1) + k ^ (n + 1) = (k - 1 + 1) * k ^ (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        _ = k * k ^ (n + 1) := by rw [Nat.sub_add_cancel hk]
        _ = k ^ (n + 2) := (pow_succ' k (n + 1)).symm
    change (k - 1) * k ^ (n + 1) + (k ^ (n + 1) - 1) = k ^ (n + 2) - 1
    omega

/-- Number of occurrences of `MaxMonoid.top (n + 1)` in `maxWitnessWord k (n + 1)` is `k - 1`. -/
private lemma maxWitnessWord_count_top (k n : ℕ) :
    (maxWitnessWord k (n + 1)).count (MaxMonoid.top (n + 1)) = k - 1 := by
  set prev := (maxWitnessWord k n).map (MaxMonoid.castLE (Nat.le_succ (n + 1)))
  have hprev_not_mem : MaxMonoid.top (n + 1) ∉ prev := by
    intro hmem
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hmem
    exact MaxMonoid.castLE_ne_top a ha
  have hprev_count : prev.count (MaxMonoid.top (n + 1)) = 0 :=
    List.count_eq_zero.mpr hprev_not_mem
  have hcount_flat :
      ((List.replicate (k - 1) (prev ++ [MaxMonoid.top (n + 1)])).flatten).count
        (MaxMonoid.top (n + 1)) = k - 1 := by
    induction (k - 1) with
    | zero => simp
    | succ m ihm =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ihm,
        List.count_append, hprev_count]
      simp [Nat.add_comm]
  change ((List.replicate (k - 1) (prev ++ [MaxMonoid.top (n + 1)])).flatten ++ prev).count
    (MaxMonoid.top (n + 1)) = k - 1
  rw [List.count_append, hcount_flat, hprev_count, Nat.add_zero]

/-- Any contiguous factor of `(replicate m (prev ++ [t])).flatten ++ prev` not containing `t`
is a contiguous factor of `prev`. -/
private lemma factor_of_separated_blocks {α : Type*} (t : α) (prev : List α) :
    ∀ (m : ℕ) (x y z : List α),
      (List.replicate m (prev ++ [t])).flatten ++ prev = x ++ y ++ z →
      t ∉ y →
      ∃ x' z' : List α, prev = x' ++ y ++ z'
  | 0, x, y, z, heq, _ => by
    exact ⟨x, z, by simpa using heq⟩
  | m + 1, x, y, z, heq, hnot => by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at heq
    have heq' : prev ++ (t :: ((List.replicate m (prev ++ [t])).flatten ++ prev)) =
        x ++ (y ++ z) := by
      simpa [List.append_assoc] using heq
    by_cases hx : x.length ≤ prev.length
    · by_cases hxy : x.length + y.length ≤ prev.length
      · have htake : prev = x ++ y ++ (prev.drop (x.length + y.length)) := by
          have h1 : (prev ++ (t :: ((List.replicate m (prev ++ [t])).flatten ++ prev))).take
              (x.length + y.length) = prev.take (x.length + y.length) :=
            List.take_append_of_le_length hxy
          have h2 : (x ++ (y ++ z)).take (x.length + y.length) = x ++ y := by
            rw [← List.append_assoc]
            exact List.take_left' (by simp)
          have h3 : prev.take (x.length + y.length) = x ++ y := by
            rw [← h1, heq', h2]
          rw [← h3, List.take_append_drop]
        exact ⟨x, prev.drop (x.length + y.length), htake⟩
      · exfalso
        have hidx_lt : prev.length - x.length < y.length := by omega
        have hlen_gt : prev.length < (x ++ (y ++ z)).length := by
          simp only [List.length_append]
          omega
        have h1 :
            (prev ++ (t :: ((List.replicate m (prev ++ [t])).flatten ++ prev)))[prev.length]'(by
              simp) = t := by
          simp
        have h2 : (x ++ (y ++ z))[prev.length]'hlen_gt = y[prev.length - x.length]'hidx_lt := by
          rw [List.getElem_append_right hx, List.getElem_append_left hidx_lt]
        have hget : y[prev.length - x.length]'hidx_lt = t := by
          rw [← h2, ← h1]
          exact List.getElem_of_eq heq'.symm hlen_gt
        exact hnot (hget ▸ List.getElem_mem hidx_lt)
    · have hgt : prev.length + 1 ≤ x.length := by omega
      have hdrop_l : (prev ++ (t :: ((List.replicate m (prev ++ [t])).flatten ++ prev))).drop
          (prev.length + 1) = (List.replicate m (prev ++ [t])).flatten ++ prev := by
        rw [List.drop_append]
        have hsub : prev.length + 1 - prev.length = 1 := by omega
        have hnil : prev.drop (prev.length + 1) = [] :=
          List.drop_eq_nil_iff.mpr (by omega)
        rw [hnil, hsub, List.nil_append, List.drop_succ_cons, List.drop_zero]
      have hdrop_r : (x ++ (y ++ z)).drop (prev.length + 1) =
          x.drop (prev.length + 1) ++ y ++ z := by
        rw [List.drop_append_of_le_length hgt, List.append_assoc]
      have heq_rec : (List.replicate m (prev ++ [t])).flatten ++ prev =
          x.drop (prev.length + 1) ++ y ++ z := by
        rw [← hdrop_l, heq', hdrop_r]
      exact factor_of_separated_blocks t prev m (x.drop (prev.length + 1)) y z heq_rec hnot

/-- The witness word `maxWitnessWord k n` admits no Ramsey `k`-decomposition for `k ≥ 1`
(`main.tex:1134–1160`). -/
theorem not_hasRamseyDecomp_maxWitnessWord {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, ¬ HasRamseyDecomp k (maxWitnessWord k n)
  | 0 => by
    intro h
    have hle := le_length_of_hasRamseyDecomp h
    rw [maxWitnessWord_length hk 0, pow_one] at hle
    omega
  | n + 1 => by
    intro hdec
    obtain ⟨d⟩ := hdec.toNonempty
    set y : List (MaxMonoid (n + 2)) := (List.ofFn d.factors).flatten
    have hy_prod : y.prod = d.idem := by
      rw [List.prod_flatten, List.map_ofFn]
      have hconst : List.prod ∘ d.factors = fun _ ↦ d.idem :=
        funext d.factors_prod
      rw [hconst, List.ofFn_const, List.prod_replicate]
      exact d.isIdempotent.pow_eq (by omega)
    by_cases htop : d.idem = MaxMonoid.top (n + 1)
    · have hcount_each : ∀ i : Fin k, 1 ≤ (d.factors i).count (MaxMonoid.top (n + 1)) := by
        intro i
        have hprod_i : (d.factors i).prod = MaxMonoid.top (n + 1) := by
          rw [d.factors_prod i, htop]
        have hmem_i : MaxMonoid.top (n + 1) ∈ d.factors i :=
          (MaxMonoid.list_prod_eq_top_iff_of_ne_nil (d.factors_ne_nil i)).mp hprod_i
        exact List.count_pos_iff.mpr hmem_i
      have hcount_y : k ≤ y.count (MaxMonoid.top (n + 1)) := by
        have hsum : ∀ (m : ℕ) (fs : Fin m → List (MaxMonoid (n + 2))),
            (∀ i, 1 ≤ (fs i).count (MaxMonoid.top (n + 1))) →
            m ≤ (List.ofFn fs).flatten.count (MaxMonoid.top (n + 1)) := by
          intro m
          induction m with
          | zero => intro _ _; simp
          | succ m ih =>
            intro fs hfs
            rw [List.ofFn_succ, List.flatten_cons, List.count_append]
            have h1 := hfs 0
            have h2 := ih (fun i ↦ fs i.succ) (fun i ↦ hfs i.succ)
            omega
        exact hsum k d.factors hcount_each
      have hcount_u := congrArg (fun L : List (MaxMonoid (n + 2)) ↦
        L.count (MaxMonoid.top (n + 1))) d.eq_append
      simp only [List.count_append] at hcount_u
      have hy_eq : (List.ofFn d.factors).flatten = y := rfl
      rw [hy_eq] at hcount_u
      have htop_u := maxWitnessWord_count_top k n
      omega
    · have hy_not_top : MaxMonoid.top (n + 1) ∉ y := by
        intro hmem
        have hne_y : y ≠ [] := by
          intro hnil
          rw [hnil] at hmem
          cases hmem
        have := (MaxMonoid.list_prod_eq_top_iff_of_ne_nil hne_y).mpr hmem
        exact htop (hy_prod.symm.trans this)
      set prev := (maxWitnessWord k n).map (MaxMonoid.castLE (Nat.le_succ (n + 1)))
      obtain ⟨x', z', hprev⟩ := factor_of_separated_blocks (MaxMonoid.top (n + 1)) prev (k - 1)
        d.prefixWord y d.suffixWord d.eq_append hy_not_top
      have hprev_dec : HasRamseyDecomp k prev :=
        HasRamseyDecomp.of_decomp {
          prefixWord := x'
          factors := d.factors
          suffixWord := z'
          idem := d.idem
          isIdempotent := d.isIdempotent
          factors_ne_nil := d.factors_ne_nil
          factors_prod := d.factors_prod
          eq_append := hprev }
      have hprev_dec' : HasRamseyDecomp k (maxWitnessWord k n) :=
        (hasRamseyDecomp_map_iff (MaxMonoid.castLE_injective (Nat.le_succ (n + 1)))).mp hprev_dec
      exact not_hasRamseyDecomp_maxWitnessWord hk n hprev_dec'

/-- **Proposition 2 (`proposition:maxsemigroup_valram`, `main.tex:1026`)**: for every max monoid
`H_n` (`n ≥ 1`) and every `k ∈ ℕ`, `R_{H_n}(k) = k ^ n`. -/
theorem ramseyFun_maxMonoid (n : ℕ) [NeZero n] (k : ℕ) :
    ramseyFun (MaxMonoid n) k = k ^ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ramseyFun_zero, zero_pow (NeZero.ne n)]
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    apply le_antisymm
    · exact ramseyFun_le (fun u hu ↦ maxMonoid_hasRamseyDecomp_of_length (m + 1) k hu)
    · have hne :
          { N : ℕ | ∀ w : List (MaxMonoid (m + 1)), w.length = N → HasRamseyDecomp k w }.Nonempty :=
        ⟨k ^ (m + 1), fun w hw ↦ maxMonoid_hasRamseyDecomp_of_length (m + 1) k hw⟩
      have hlt := lt_ramseyFun_of_not_hasRamseyDecomp hne (not_hasRamseyDecomp_maxWitnessWord hk m)
      rw [maxWitnessWord_length hk m] at hlt
      omega

/-- Concrete verification of the Example in Section 3.2 (`main.tex:1161`):
for `k = 2`, the witness words have 1-based entries `[1]`, `[1, 2, 1]`, `[1, 2, 1, 3, 1, 2, 1]`,
and for `k = 3`, `[1, 1]` and `[1, 1, 2, 1, 1, 2, 1, 1]`, with `|u_3| = 26`. -/
theorem maxWitnessWord_examples :
    (maxWitnessWord 2 0).map (fun a ↦ a.val.val + 1) = [1] ∧
    (maxWitnessWord 2 1).map (fun a ↦ a.val.val + 1) = [1, 2, 1] ∧
    (maxWitnessWord 2 2).map (fun a ↦ a.val.val + 1) = [1, 2, 1, 3, 1, 2, 1] ∧
    (maxWitnessWord 3 0).map (fun a ↦ a.val.val + 1) = [1, 1] ∧
    (maxWitnessWord 3 1).map (fun a ↦ a.val.val + 1) = [1, 1, 2, 1, 1, 2, 1, 1] ∧
    (maxWitnessWord 3 2).length = 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [maxWitnessWord]
  · simp [maxWitnessWord]
  · simp [maxWitnessWord]
  · simp [maxWitnessWord]
  · simp [maxWitnessWord]
  · rw [maxWitnessWord_length (by omega : 1 ≤ 3) 2]
    decide

end MaxMonoidRamsey

end Papers.arxiv_2101_05895
