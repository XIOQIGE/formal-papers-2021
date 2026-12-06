module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11607.IntervalExchangeStep

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

namespace Papers.arxiv_2112_11607

/-! ### Polynomial-step termination bound via epochs -/

private theorem rvPotential_pos {T : WeightedIIET} (hV : T.Valid) : 0 < rvPotential T := by
  dsimp only [rvPotential_def]
  have hgen : ∀ l : List ℕ, (∀ i ∈ l, 0 < T.lens.getD i 0) →
    0 < (l.map fun i => T.lens.getD i 0).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (hl hd List.mem_cons_self)
        (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)))
  exact hgen T.top fun i hi => (hV.2.2 i hi).2.2.1

private theorem rvPotential_perm {T₁ T₂ : WeightedIIET} (hperm : T₁.top.Perm T₂.top)
    (heq : ∀ i ∈ T₁.top, T₁.lens.getD i 0 = T₂.lens.getD i 0) :
    rvPotential T₁ = rvPotential T₂ := by
  dsimp only [rvPotential_def]
  rw [prod_map_congr heq]
  exact (hperm.map _).prod_eq

private theorem prod_map_set_mul {lens l : List ℕ} {id v : ℕ}
    (hnd : l.Nodup) (hmem : id ∈ l) (hlt : id < lens.length) :
    (l.map fun i => (lens.set id v).getD i 0).prod * lens.getD id 0 =
      (l.map fun i => lens.getD i 0).prod * v := by
  obtain ⟨pre, hl, hnot⟩ := suffixAfter_spec hmem hnd
  set suf := suffixAfter l id
  rw [hl] at hnd ⊢
  have hnd_app := List.nodup_append.mp hnd
  have hnd_cons := List.nodup_cons.mp hnd_app.2.1
  have hpre : (pre.map fun i => (lens.set id v).getD i 0).prod =
      (pre.map fun i => lens.getD i 0).prod :=
    prod_map_congr fun i hi => iet_getD_set_ne (fun h => hnot (h ▸ hi))
  have hsuf : (suf.map fun i => (lens.set id v).getD i 0).prod =
      (suf.map fun i => lens.getD i 0).prod :=
    prod_map_congr fun i hi => iet_getD_set_ne (fun h => hnd_cons.1 (h ▸ hi))
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    hpre, hsuf, iet_getD_set_eq hlt]
  ring

private theorem prod_le_of_pointwise {l : List ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h hd List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem len_ratio_le_potential {l : List ℕ} {f g : ℕ → ℕ} {x : ℕ}
    (hnd : l.Nodup) (hx : x ∈ l) (hle : ∀ i ∈ l, f i ≤ g i) :
    g x * (l.map f).prod ≤ f x * (l.map g).prod := by
  obtain ⟨pre, hl, hnot⟩ := suffixAfter_spec hx hnd
  set suf := suffixAfter l x
  rw [hl] at hle ⊢
  have h1 := prod_le_of_pointwise (l := pre) (fun i hi => hle i (List.mem_append_left _ hi))
  have h2 := prod_le_of_pointwise (l := suf)
    (fun i hi => hle i (List.mem_append_right _ (List.mem_cons_of_mem _ hi)))
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have h12 : (pre.map f).prod * (suf.map f).prod ≤ (pre.map g).prod * (suf.map g).prod :=
    Nat.mul_le_mul h1 h2
  have hmul := Nat.mul_le_mul_left (g x * f x) h12
  linarith [show g x * ((pre.map f).prod * (f x * (suf.map f).prod)) =
      g x * f x * ((pre.map f).prod * (suf.map f).prod) by ring,
    show f x * ((pre.map g).prod * (g x * (suf.map g).prod)) =
      g x * f x * ((pre.map g).prod * (suf.map g).prod) by ring]

private theorem two_mul_sub_div_le {a s : ℕ} (ha : s < a) (hs : 0 < s) :
    2 * (a - ((a - 1) / s) * s) ≤ a := by
  set q := (a - 1) / s
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hs
  have hmod : a - 1 = s * q + (a - 1) % s := (Nat.div_add_mod (a - 1) s).symm
  have hrem : (a - 1) % s < s := Nat.mod_lt _ hs
  by_cases hq : q = 1
  · rw [hq] at hmod ⊢
    rw [Nat.mul_one] at hmod
    rw [Nat.one_mul]
    omega
  · have hq2 : 2 ≤ q := by omega
    have h2s : 2 * s ≤ q * s := Nat.mul_le_mul_right s hq2
    rw [Nat.mul_comm s q] at hmod
    omega

/-- Monotonicity and case classification of a single `rvStep` when `st.done = false`. -/
private theorem rvStep_progress_class {st : RVState} (hV : st.iet.Valid)
    (hdone : st.done = false) (hx : st.x < st.iet.totalLen) :
    let st' := rvStep st
    st'.iet.top.length ≤ st.iet.top.length ∧
    rvPotential st'.iet ≤ rvPotential st.iet ∧
    (st'.done = false → st'.iet.top.length = st.iet.top.length →
      st'.iet.top.Perm st.iet.top ∧
      (∀ i ∈ st.iet.top, st'.iet.lens.getD i 0 ≤ st.iet.lens.getD i 0) ∧
      (2 * rvPotential st'.iet ≤ rvPotential st.iet ∨
        ∃ aId bId, st.iet.top.getLast? = some aId ∧ st.iet.bot.getLast? = some bId ∧ aId ≠ bId ∧
          ((st.iet.lens.getD bId 0 < st.iet.lens.getD aId 0 ∧
            st.iet.lens.getD aId 0 ≤
              ((suffixAfter st.iet.bot aId).map fun i => st.iet.lens.getD i 0).sum ∧
            st'.iet.top = st.iet.top ∧
            st'.iet.bot = insertAfter (dropLast st.iet.bot) aId bId ∧
            st'.iet.lens = st.iet.lens.set aId (st.iet.lens.getD aId 0 - st.iet.lens.getD bId 0)) ∨
           (st.iet.lens.getD aId 0 < st.iet.lens.getD bId 0 ∧
            st.iet.lens.getD bId 0 ≤
              ((suffixAfter st.iet.top bId).map fun i => st.iet.lens.getD i 0).sum ∧
            st'.iet.bot = st.iet.bot ∧
            st'.iet.top = insertAfter (dropLast st.iet.top) bId aId ∧
            st'.iet.lens =
              st.iet.lens.set bId (st.iet.lens.getD bId 0 - st.iet.lens.getD aId 0))))) := by
  set T := st.iet
  have hne_top : T.top ≠ [] := by
    intro hem; simp [T, WeightedIIET.totalLen_def, hem] at hx
  have hne_bot : T.bot ≠ [] := fun hem =>
    hne_top (List.eq_nil_of_length_eq_zero (by rw [← hV.2.1.length_eq, hem]; rfl))
  obtain ⟨aId, htop⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_top)
  obtain ⟨bId, hbot⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_bot)
  have ha_mem : aId ∈ T.top := List.mem_of_getLast? htop
  have hb_mem : bId ∈ T.top := hV.2.1.mem_iff.mp (List.mem_of_getLast? hbot)
  have ha_prop := hV.2.2 aId ha_mem
  have hb_prop := hV.2.2 bId hb_mem
  have htop_eq := eq_dropLast_append_getLast htop
  have hbot_eq := eq_dropLast_append_getLast hbot
  have hnd_bot : T.bot.Nodup := hV.2.1.nodup_iff.mpr hV.1
  have hdl_len : (dropLast T.top).length < T.top.length := by
    conv_rhs => rw [htop_eq]
    simp
  have hdl_pot : ((dropLast T.top).map fun i => T.lens.getD i 0).prod ≤ rvPotential T := by
    dsimp only [rvPotential_def]
    conv_rhs => rw [htop_eq]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    exact Nat.le_mul_of_pos_right _ ha_prop.2.2.1
  dsimp only
  simp only [rvStep_def]
  rw [hdone]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [htop, hbot]
  dsimp only
  by_cases hsame : aId = bId
  · rw [ite_eq_left hsame]
    by_cases hge : st.x ≥ T.totalLen - T.lens.getD aId 0
    · rw [ite_eq_left hge]
      exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
    · rw [ite_eq_right hge]
      exact ⟨le_of_lt hdl_len, hdl_pot, fun _ hlen => by
        change (dropLast T.top).length = T.top.length at hlen; omega⟩
  · rw [ite_eq_right hsame]
    set B := suffixAfter T.bot aId
    set S := (B.map fun i => T.lens.getD i 0).sum
    set A := suffixAfter T.top bId
    set TT := (A.map fun i => T.lens.getD i 0).sum
    have hS_pos : 0 < S := by
      have ha_bot : aId ∈ T.bot := hV.2.1.mem_iff.mpr ha_mem
      obtain ⟨preB, hbeq, _⟩ := suffixAfter_spec ha_bot hnd_bot
      have hb_in_B : bId ∈ B := by
        have hlast : (preB ++ aId :: B).getLast? = some bId := by rwa [← hbeq]
        cases hB : B with
        | nil =>
          rw [hB] at hlast
          have : (preB ++ [aId]).getLast? = some aId := by simp
          rw [this] at hlast; injection hlast with h; exact absurd h hsame
        | cons hd tl =>
          rw [hB] at hlast
          rw [List.getLast?_append_of_ne_nil preB (List.cons_ne_nil aId (hd :: tl))] at hlast
          rw [List.getLast?_cons_cons] at hlast
          exact List.mem_of_getLast? hlast
      have hge : T.lens.getD bId 0 ≤ S :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨bId, hb_in_B, rfl⟩)
      have := hb_prop.2.2.1
      omega
    have hTT_pos : 0 < TT := by
      obtain ⟨preA, hteq, _⟩ := suffixAfter_spec hb_mem hV.1
      have ha_in_A : aId ∈ A := by
        have hlast : (preA ++ bId :: A).getLast? = some aId := by rwa [← hteq]
        cases hA : A with
        | nil =>
          rw [hA] at hlast
          have : (preA ++ [bId]).getLast? = some bId := by simp
          rw [this] at hlast; injection hlast with h; exact absurd h.symm hsame
        | cons hd tl =>
          rw [hA] at hlast
          rw [List.getLast?_append_of_ne_nil preA (List.cons_ne_nil bId (hd :: tl))] at hlast
          rw [List.getLast?_cons_cons] at hlast
          exact List.mem_of_getLast? hlast
      have hge : T.lens.getD aId 0 ≤ TT :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨aId, ha_in_A, rfl⟩)
      have := ha_prop.2.2.1
      omega
    by_cases htopA : T.lens.getD aId 0 > S ∧ S > 0
    · rw [ite_eq_left htopA]
      set a := T.lens.getD aId 0
      set q := (a - 1) / S
      set Mnew := T.totalLen - q * S
      set stopNow :=
        (if st.x ≥ Mnew then
          if st.rem ≥ ((st.x - Mnew) / S + 1) * T.wts.getD aId 1 then
            (st.x - ((st.x - Mnew) / S + 1) * S,
              st.rem - ((st.x - Mnew) / S + 1) * T.wts.getD aId 1, false)
          else (st.x - (st.rem / T.wts.getD aId 1) * S, st.rem % T.wts.getD aId 1, true)
        else (st.x, st.rem, false)).2.2
      by_cases hst : stopNow = true
      · rw [ite_eq_left hst]
        exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
      · rw [ite_eq_right hst]
        have hhalf := two_mul_sub_div_le htopA.1 htopA.2
        have hpm := prod_map_set_mul (lens := T.lens) (l := T.top) (id := aId) (v := a - q * S)
          hV.1 ha_mem ha_prop.1
        have h2le : 2 * ((T.top.map fun i => (T.lens.set aId (a - q * S)).getD i 0).prod) ≤
            rvPotential T := by
          dsimp only [rvPotential_def] at hpm ⊢
          have h1 : 2 * (T.top.map fun i => (T.lens.set aId (a - q * S)).getD i 0).prod * a ≤
              (T.top.map fun i => T.lens.getD i 0).prod * a := by
            have := Nat.mul_le_mul_left (T.top.map fun i => T.lens.getD i 0).prod hhalf
            linarith [show 2 * (T.top.map fun i => (T.lens.set aId (a - q * S)).getD i 0).prod * a =
                2 * ((T.top.map fun i => (T.lens.set aId (a - q * S)).getD i 0).prod * a) by ring,
              show (T.top.map fun i => T.lens.getD i 0).prod * (2 * (a - q * S)) =
                2 * ((T.top.map fun i => T.lens.getD i 0).prod * (a - q * S)) by ring]
          exact Nat.le_of_mul_le_mul_right h1 ha_prop.2.2.1
        refine ⟨le_rfl, by
          change (T.top.map fun i => (T.lens.set aId (a - q * S)).getD i 0).prod ≤ rvPotential T
          omega, fun _ _ => ⟨List.Perm.refl _, ?_, Or.inl h2le⟩⟩
        intro i _
        by_cases hia : i = aId
        · rw [hia]; dsimp only; rw [iet_getD_set_eq ha_prop.1]; exact Nat.sub_le _ _
        · dsimp only; rw [iet_getD_set_ne (Ne.symm hia)]
    · rw [ite_eq_right htopA]
      by_cases hbotA : T.lens.getD bId 0 > TT ∧ TT > 0
      · rw [ite_eq_left hbotA]
        set b := T.lens.getD bId 0
        set q := (b - 1) / TT
        set Mnew := T.totalLen - q * TT
        set p1 :=
          if st.x ≥ Mnew ∧ st.x < T.totalLen - TT then
            if st.rem ≥ ((T.totalLen - TT - 1 - st.x) / TT + 1) * T.wts.getD bId 1 then
              (st.x + ((T.totalLen - TT - 1 - st.x) / TT + 1) * TT,
                st.rem - ((T.totalLen - TT - 1 - st.x) / TT + 1) * T.wts.getD bId 1, false)
            else (st.x + (st.rem / T.wts.getD bId 1) * TT, st.rem % T.wts.getD bId 1, true)
          else (st.x, st.rem, false)
        by_cases hs1 : p1.2.2 = true
        · rw [ite_eq_left hs1]
          exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
        · rw [ite_eq_right hs1]
          set p2 :=
            if p1.1 ≥ T.totalLen - TT then
              if p1.2.1 ≥ T.weightAt p1.1 then (T.eval p1.1, p1.2.1 - T.weightAt p1.1, false)
              else (p1.1, p1.2.1, true)
            else (p1.1, p1.2.1, false)
          by_cases hs2 : p2.2.2 = true
          · rw [ite_eq_left hs2]
            exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
          · rw [ite_eq_right hs2]
            have hhalf := two_mul_sub_div_le hbotA.1 hbotA.2
            have hpm := prod_map_set_mul (lens := T.lens) (l := T.top) (id := bId)
              (v := b - q * TT) hV.1 hb_mem hb_prop.1
            have h2le : 2 * ((T.top.map fun i => (T.lens.set bId (b - q * TT)).getD i 0).prod) ≤
                rvPotential T := by
              dsimp only [rvPotential_def] at hpm ⊢
              have h1 : 2 * (T.top.map fun i => (T.lens.set bId (b - q * TT)).getD i 0).prod * b ≤
                  (T.top.map fun i => T.lens.getD i 0).prod * b := by
                have := Nat.mul_le_mul_left (T.top.map fun i => T.lens.getD i 0).prod hhalf
                linarith [show 2 * (T.top.map fun i => (T.lens.set bId (b -
                    q * TT)).getD i 0).prod * b =
                    2 * ((T.top.map fun i => (T.lens.set bId (b -
                      q * TT)).getD i 0).prod * b) by ring,
                  show (T.top.map fun i => T.lens.getD i 0).prod * (2 * (b - q * TT)) =
                    2 * ((T.top.map fun i => T.lens.getD i 0).prod * (b - q * TT)) by ring]
              exact Nat.le_of_mul_le_mul_right h1 hb_prop.2.2.1
            refine ⟨le_rfl, by
              change (T.top.map fun i => (T.lens.set bId (b - q * TT)).getD i 0).prod ≤
                rvPotential T
              omega, fun _ _ => ⟨List.Perm.refl _, ?_, Or.inl h2le⟩⟩
            intro i _
            by_cases hib : i = bId
            · rw [hib]; dsimp only; rw [iet_getD_set_eq hb_prop.1]; exact Nat.sub_le _ _
            · dsimp only; rw [iet_getD_set_ne (Ne.symm hib)]
      · rw [ite_eq_right hbotA]
        rcases lt_trichotomy (T.lens.getD aId 0) (T.lens.getD bId 0) with halt | heq | hblt
        · have hne_ab : T.lens.getD aId 0 ≠ T.lens.getD bId 0 := by omega
          have hnot_blt : ¬ (T.lens.getD bId 0 < T.lens.getD aId 0) := by omega
          rw [ite_eq_right hne_ab, ite_eq_right hnot_blt]
          set p :=
            if st.x ≥ T.totalLen - T.lens.getD aId 0 then
              if st.rem ≥ T.wts.getD aId 1 then
                (st.x - T.topPos aId + T.botPos aId, st.rem - T.wts.getD aId 1, false)
              else (st.x, st.rem, true)
            else (st.x, st.rem, false)
          by_cases hst : p.2.2 = true
          · rw [ite_eq_left hst]
            exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
          · rw [ite_eq_right hst]
            have hnd_dlT : (dropLast T.top).Nodup := (List.nodup_append.mp (htop_eq ▸ hV.1)).1
            have hb_in_dlT : bId ∈ dropLast T.top := by
              rw [htop_eq] at hb_mem
              rcases List.mem_append.mp hb_mem with h | h
              · exact h
              · simp only [List.mem_singleton] at h; exact absurd h.symm hsame
            obtain ⟨preI, sufI, hdlT_eq, hins_eq, _⟩ := insertAfter_spec hb_in_dlT hnd_dlT
            have hperm_top : (insertAfter (dropLast T.top) bId aId).Perm T.top := by
              have h1 : (insertAfter (dropLast T.top) bId aId).Perm (aId :: dropLast T.top) := by
                rw [hins_eq, hdlT_eq]
                simpa [List.append_assoc] using
                  List.perm_middle (l₁ := preI ++ [bId]) (a := aId) (l₂ := sufI)
              exact h1.trans (by
                conv_rhs => rw [htop_eq]
                exact (List.perm_append_singleton aId _).symm)
            have hpot_le : rvPotential ({ T with
                top := insertAfter (dropLast T.top) bId aId
                lens := T.lens.set bId (T.lens.getD bId 0 - T.lens.getD aId 0)
                wts := T.wts.set aId (T.wts.getD aId 1 + T.wts.getD bId 1) } : WeightedIIET) ≤
                rvPotential T := by
              dsimp only [rvPotential_def]
              rw [(hperm_top.map _).prod_eq]
              refine prod_le_of_pointwise fun i _ => ?_
              by_cases hib : i = bId
              · rw [hib, iet_getD_set_eq hb_prop.1]; exact Nat.sub_le _ _
              · rw [iet_getD_set_ne (Ne.symm hib)]
            refine ⟨le_of_eq hperm_top.length_eq, hpot_le, fun _ _ => ⟨hperm_top, ?_, Or.inr ?_⟩⟩
            · intro i _
              by_cases hib : i = bId
              · rw [hib]; dsimp only; rw [iet_getD_set_eq hb_prop.1]; exact Nat.sub_le _ _
              · dsimp only; rw [iet_getD_set_ne (Ne.symm hib)]
            · exact ⟨aId, bId, rfl, rfl, hsame,
                Or.inr ⟨halt, show T.lens.getD bId 0 ≤ TT by omega, rfl, rfl, rfl⟩⟩
        · rw [ite_eq_left heq]
          by_cases hxge : st.x ≥ T.totalLen - T.lens.getD aId 0
          · rw [ite_eq_left hxge]
            by_cases hrge : st.rem ≥ T.wts.getD aId 1
            · rw [ite_eq_left hrge]
              exact ⟨le_of_lt hdl_len, hdl_pot, fun _ hlen => by
                change (dropLast T.top).length = T.top.length at hlen; omega⟩
            · rw [ite_eq_right hrge]
              exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
          · rw [ite_eq_right hxge]
            exact ⟨le_of_lt hdl_len, hdl_pot, fun _ hlen => by
              change (dropLast T.top).length = T.top.length at hlen; omega⟩
        · have hne_ab : T.lens.getD aId 0 ≠ T.lens.getD bId 0 := by omega
          rw [ite_eq_right hne_ab, ite_eq_left hblt]
          set p :=
            if st.x ≥ T.totalLen - T.lens.getD bId 0 then
              if st.rem ≥ T.wts.getD aId 1 then
                (st.x - T.topPos aId + T.botPos aId, st.rem - T.wts.getD aId 1, false)
              else (st.x, st.rem, true)
            else (st.x, st.rem, false)
          by_cases hst : p.2.2 = true
          · rw [ite_eq_left hst]
            exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
          · rw [ite_eq_right hst]
            have hpot_le : rvPotential ({ T with
                bot := insertAfter (dropLast T.bot) aId bId
                lens := T.lens.set aId (T.lens.getD aId 0 - T.lens.getD bId 0)
                wts := T.wts.set bId (T.wts.getD bId 1 + T.wts.getD aId 1) } : WeightedIIET) ≤
                rvPotential T := by
              dsimp only [rvPotential_def]
              refine prod_le_of_pointwise fun i _ => ?_
              by_cases hia : i = aId
              · rw [hia, iet_getD_set_eq ha_prop.1]; exact Nat.sub_le _ _
              · rw [iet_getD_set_ne (Ne.symm hia)]
            refine ⟨le_rfl, hpot_le, fun _ _ => ⟨List.Perm.refl _, ?_, Or.inr ?_⟩⟩
            · intro i _
              by_cases hia : i = aId
              · rw [hia]; dsimp only; rw [iet_getD_set_eq ha_prop.1]; exact Nat.sub_le _ _
              · dsimp only; rw [iet_getD_set_ne (Ne.symm hia)]
            · exact ⟨aId, bId, rfl, rfl, hsame,
                Or.inl ⟨hblt, show T.lens.getD aId 0 ≤ S by omega, rfl, rfl, rfl⟩⟩

private theorem suffixAfter_insertAfter_rotate {l : List ℕ} {w b : ℕ}
    (hnd : l.Nodup) (hw : w ∈ l) (hlast : l.getLast? = some b) (hne : w ≠ b) :
    ∃ mid : List ℕ, suffixAfter l w = mid ++ [b] ∧
      suffixAfter (insertAfter (dropLast l) w b) w = b :: mid := by
  have hl_eq := eq_dropLast_append_getLast hlast
  have hnd_dl : (dropLast l).Nodup := (List.nodup_append.mp (hl_eq ▸ hnd)).1
  have hw_dl : w ∈ dropLast l := by
    rw [hl_eq] at hw
    rcases List.mem_append.mp hw with h | h
    · exact h
    · simp only [List.mem_singleton] at h; exact absurd h hne
  obtain ⟨pre, mid, hdl_eq, hins_eq, hw_not_pre⟩ := insertAfter_spec hw_dl hnd_dl
  have hsuf_app : ∀ (p q : List ℕ), w ∉ p → suffixAfter (p ++ w :: q) w = q := by
    intro p q hp
    induction p with
    | nil => simp [suffixAfter_cons]
    | cons hd tl ih =>
      have hne' : hd ≠ w := fun h => hp (h ▸ List.mem_cons_self)
      simp only [List.cons_append, suffixAfter_cons, hne', ↓reduceIte]
      exact ih (fun hm => hp (List.mem_cons_of_mem _ hm))
  refine ⟨mid, ?_, ?_⟩
  · have : l = pre ++ w :: (mid ++ [b]) := by
      conv_lhs => rw [hl_eq, hdl_eq]
      simp [List.append_assoc]
    rw [this, hsuf_app pre (mid ++ [b]) hw_not_pre]
  · rw [hins_eq, hsuf_app pre (b :: mid) hw_not_pre]

/-- Epoch progress lemma: from any active state `st₀` with `k = st₀.iet.top.length`, within
`k * k + 1` steps of `rvStep`, either `done = true`, or `top.length < k`, or
`2 * rvPotential ≤ rvPotential st₀.iet`. -/
private theorem epoch_progress {I₀ : IntIntervalExchange} {x₀ n₀ : ℕ} {st₀ : RVState}
    (hinv₀ : RVInv I₀ x₀ n₀ st₀) (_hdone₀ : st₀.done = false) :
    let st₁ := rvStep^[st₀.iet.top.length * st₀.iet.top.length + 1] st₀
    st₁.done = true ∨ st₁.iet.top.length < st₀.iet.top.length ∨
      2 * rvPotential st₁.iet ≤ rvPotential st₀.iet := by
  set k := st₀.iet.top.length
  set s : ℕ → RVState := fun t => rvStep^[t] st₀
  have hinv_all : ∀ t, RVInv I₀ x₀ n₀ (s t) := fun t => rvStep_iterate_preserves_inv hinv₀ t
  have hmono_step : ∀ t, (s (t + 1)).iet.top.length ≤ (s t).iet.top.length ∧
      rvPotential (s (t + 1)).iet ≤ rvPotential (s t).iet := by
    intro t
    have hs : s (t + 1) = rvStep (s t) := Function.iterate_succ_apply' rvStep t st₀
    rw [hs]
    by_cases hd : (s t).done = true
    · simp [rvStep_def, hd]
    · have hcl := rvStep_progress_class (hinv_all t).1.1 (Bool.eq_false_iff.mpr hd)
        (hinv_all t).2.2.2.2.2.2.1
      exact ⟨hcl.1, hcl.2.1⟩
  have hmono_le : ∀ t₁ t₂, t₁ ≤ t₂ →
      (s t₂).iet.top.length ≤ (s t₁).iet.top.length ∧
      rvPotential (s t₂).iet ≤ rvPotential (s t₁).iet ∧
      ((s t₁).done = true → (s t₂).done = true) := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact ⟨le_rfl, le_rfl, id⟩
    | @step m hm ih =>
      have hst := hmono_step m
      refine ⟨le_trans hst.1 ih.1, le_trans hst.2 ih.2.1, fun hd => ?_⟩
      have hm_done := ih.2.2 hd
      have : s (m + 1) = rvStep (s m) := Function.iterate_succ_apply' rvStep m st₀
      rw [this]; simp only [rvStep_def, hm_done, ↓reduceIte]
  -- Proof by contradiction
  dsimp only
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hndone_end, hlen_end, hpot_end⟩
  have hs0 : s 0 = st₀ := rfl
  have hsend : s (k * k + 1) = rvStep^[st₀.iet.top.length * st₀.iet.top.length + 1] st₀ := rfl
  have hdone_f : ∀ t ≤ k * k + 1, (s t).done = false := by
    intro t ht
    by_contra hd
    have htrue : (s t).done = true := by cases h : (s t).done <;> simp_all
    exact hndone_end ((hmono_le t (k * k + 1) ht).2.2 htrue)
  have hlen_eq : ∀ t ≤ k * k + 1, (s t).iet.top.length = k := by
    intro t ht
    have h1 := (hmono_le 0 t (Nat.zero_le t)).1
    have h2 := (hmono_le t (k * k + 1) ht).1
    rw [hs0] at h1
    rw [hsend] at h2
    change (s t).iet.top.length ≤ k at h1
    change st₀.iet.top.length ≤
      (rvStep^[st₀.iet.top.length * st₀.iet.top.length + 1] st₀).iet.top.length at hlen_end
    dsimp only [k] at h1 h2 ⊢
    omega
  have hpot_gt : ∀ t ≤ k * k + 1, rvPotential st₀.iet < 2 * rvPotential (s t).iet := by
    intro t ht
    have h2 := (hmono_le t (k * k + 1) ht).2.1
    rw [hsend] at h2
    dsimp only [k] at hpot_end
    omega
  -- Permutation & non-increasing lengths throughout `[0, k*k + 1]`
  have hperm_len : ∀ t ≤ k * k + 1,
      (s t).iet.top.Perm st₀.iet.top ∧
      (∀ i ∈ st₀.iet.top, (s t).iet.lens.getD i 0 ≤ st₀.iet.lens.getD i 0) := by
    intro t ht
    induction t with
    | zero => exact ⟨List.Perm.refl _, fun _ _ => le_rfl⟩
    | succ t ih =>
      have iht := ih (by omega)
      have hcl := rvStep_progress_class (hinv_all t).1.1 (hdone_f t (by omega))
        (hinv_all t).2.2.2.2.2.2.1
      have hst : rvStep (s t) = s (t + 1) := (Function.iterate_succ_apply' rvStep t st₀).symm
      rw [hst] at hcl
      have hcl' := hcl.2.2 (hdone_f (t + 1) ht) (by rw [hlen_eq (t + 1) ht, hlen_eq t (by omega)])
      refine ⟨hcl'.1.trans iht.1, fun i hi => ?_⟩
      exact le_trans (hcl'.2.1 i (iht.1.mem_iff.mpr hi)) (iht.2 i hi)
  -- Every length stays strictly above half its initial value
  have hlen_half : ∀ t ≤ k * k + 1, ∀ i ∈ st₀.iet.top,
      st₀.iet.lens.getD i 0 < 2 * (s t).iet.lens.getD i 0 := by
    intro t ht i hi
    have hpl := hperm_len t ht
    have hpot_eq : rvPotential (s t).iet =
      (st₀.iet.top.map fun j => (s t).iet.lens.getD j 0).prod :=
      (hpl.1.map _).prod_eq
    have hratio := len_ratio_le_potential (l := st₀.iet.top)
      (f := fun j => (s t).iet.lens.getD j 0) (g := fun j => st₀.iet.lens.getD j 0)
      hinv₀.1.1.1 hi hpl.2
    rw [← hpot_eq] at hratio
    have hgt := hpot_gt t ht
    have hL0_pos : 0 < st₀.iet.lens.getD i 0 := (hinv₀.1.1.2.2 i hi).2.2.1
    have hmul : st₀.iet.lens.getD i 0 * rvPotential st₀.iet <
        2 * (s t).iet.lens.getD i 0 * rvPotential st₀.iet := by
      have h1 : st₀.iet.lens.getD i 0 * rvPotential st₀.iet <
          st₀.iet.lens.getD i 0 * (2 * rvPotential (s t).iet) :=
            Nat.mul_lt_mul_of_pos_left hgt hL0_pos
      have h2 : st₀.iet.lens.getD i 0 * (2 * rvPotential (s t).iet) ≤
          2 * (s t).iet.lens.getD i 0 * rvPotential st₀.iet := by
        have h2r := Nat.mul_le_mul_left 2 hratio
        have hl : st₀.iet.lens.getD i 0 * (2 * rvPotential (s t).iet) =
            2 * (st₀.iet.lens.getD i 0 * rvPotential (s t).iet) := by ring
        have hr : 2 * ((s t).iet.lens.getD i 0 * rvPotential st₀.iet) =
            2 * (s t).iet.lens.getD i 0 * rvPotential st₀.iet := by ring
        rw [hl, ← hr]; exact h2r
      exact lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Every step `t ≤ k * k` is either Case 4 (`b < a`) or Case 5 (`a < b`)
  have hstep_45 : ∀ t ≤ k * k,
      ∃ aId bId, (s t).iet.top.getLast? = some aId ∧ (s t).iet.bot.getLast? = some bId ∧
        aId ≠ bId ∧
        (((s t).iet.lens.getD bId 0 < (s t).iet.lens.getD aId 0 ∧
          (s t).iet.lens.getD aId 0 ≤
            ((suffixAfter (s t).iet.bot aId).map fun i => (s t).iet.lens.getD i 0).sum ∧
          (s (t + 1)).iet.top = (s t).iet.top ∧
          (s (t + 1)).iet.bot = insertAfter (dropLast (s t).iet.bot) aId bId ∧
          (s (t + 1)).iet.lens =
            (s t).iet.lens.set aId ((s t).iet.lens.getD aId 0 - (s t).iet.lens.getD bId 0)) ∨
         ((s t).iet.lens.getD aId 0 < (s t).iet.lens.getD bId 0 ∧
          (s t).iet.lens.getD bId 0 ≤
            ((suffixAfter (s t).iet.top bId).map fun i => (s t).iet.lens.getD i 0).sum ∧
          (s (t + 1)).iet.bot = (s t).iet.bot ∧
          (s (t + 1)).iet.top = insertAfter (dropLast (s t).iet.top) bId aId ∧
          (s (t + 1)).iet.lens =
            (s t).iet.lens.set bId ((s t).iet.lens.getD bId 0 - (s t).iet.lens.getD aId 0))) := by
    intro t ht
    have hcl := rvStep_progress_class (hinv_all t).1.1 (hdone_f t (by omega))
      (hinv_all t).2.2.2.2.2.2.1
    have hst : rvStep (s t) = s (t + 1) := (Function.iterate_succ_apply' rvStep t st₀).symm
    rw [hst] at hcl
    have hcl' := hcl.2.2 (hdone_f (t + 1) (by omega)) (by rw [hlen_eq (t +
      1) (by omega), hlen_eq t (by omega)])
    rcases hcl'.2.2 with hhalf | hex
    · exfalso
      have h1 := (hmono_le 0 t (Nat.zero_le t)).2.1
      rw [hs0] at h1
      have h2 := hpot_gt (t + 1) (by omega)
      omega
    · exact hex
  -- Define winner and side at each step `t ≤ k * k`
  let win (t : ℕ) : ℕ :=
    let aId := (s t).iet.top.getLast?.getD 0
    let bId := (s t).iet.bot.getLast?.getD 0
    if (s t).iet.lens.getD bId 0 < (s t).iet.lens.getD aId 0 then aId else bId
  let isTopWin (t : ℕ) : Bool :=
    let aId := (s t).iet.top.getLast?.getD 0
    let bId := (s t).iet.bot.getLast?.getD 0
    decide ((s t).iet.lens.getD bId 0 < (s t).iet.lens.getD aId 0)
  have hwin_eq : ∀ t aId bId,
      (s t).iet.top.getLast? = some aId → (s t).iet.bot.getLast? = some bId →
      win t = (if (s t).iet.lens.getD bId 0 < (s t).iet.lens.getD aId 0 then aId else bId) ∧
      isTopWin t = decide ((s t).iet.lens.getD bId 0 < (s t).iet.lens.getD aId 0) := by
    intro t aId bId ht hb
    dsimp only [win, isTopWin]; rw [ht, hb]; exact ⟨rfl, rfl⟩
  have hwin_mem : ∀ t ≤ k * k, win t ∈ st₀.iet.top := by
    intro t ht
    obtain ⟨aId, bId, htop, hbot, _, h45⟩ := hstep_45 t ht
    have hpl := (hperm_len t (by omega)).1
    rw [(hwin_eq t aId bId htop hbot).1]
    split_ifs
    · exact hpl.mem_iff.mp (List.mem_of_getLast? htop)
    · exact hpl.mem_iff.mp ((hinv_all t).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hbot))
  -- At every step `t < k * k`, `L_{win t}(0) ≤ L_{win (t+1)}(0)`, with strict `<` if `win t ≠ win
  -- (t+1)`
  have hwin_mono : ∀ t < k * k,
      (win t = win (t + 1) ∧ isTopWin t = isTopWin (t + 1)) ∨
      st₀.iet.lens.getD (win t) 0 < st₀.iet.lens.getD (win (t + 1)) 0 := by
    intro t ht
    obtain ⟨a1, b1, ht1, hb1, hne1, hc1⟩ := hstep_45 t (by omega)
    obtain ⟨a2, b2, ht2, hb2, hne2, hc2⟩ := hstep_45 (t + 1) (by omega)
    have hpl1 := (hperm_len t (by omega)).1
    have hpl2 := (hperm_len (t + 1) (by omega)).1
    rcases hc1 with ⟨hblt1, _, htop_eq2, _, _⟩ | ⟨halt1, _, hbot_eq2, _, _⟩
    · -- Step `t` was Case 4 (`win t = a1`, `isTopWin t = true`)
      have hw1 : win t = a1 := by rw [(hwin_eq t a1 b1 ht1 hb1).1, ite_eq_left hblt1]
      have hs1 : isTopWin t = true := by rw [(hwin_eq t a1 b1 ht1 hb1).2, decide_eq_true hblt1]
      have ha2_eq : a2 = a1 := by
        rw [htop_eq2, ht1] at ht2; exact Option.some.inj ht2.symm
      subst a2
      rcases hc2 with ⟨hblt2, _, _, _, _⟩ | ⟨halt2, _, _, _, hlen2⟩
      · left
        have hw2 : win (t + 1) = a1 := by
          rw [(hwin_eq (t + 1) a1 b2 ht2 hb2).1, ite_eq_left hblt2]
        have hs2 : isTopWin (t + 1) = true := by
          rw [(hwin_eq (t + 1) a1 b2 ht2 hb2).2, decide_eq_true hblt2]
        exact ⟨by rw [hw1, hw2], by rw [hs1, hs2]⟩
      · right
        have hnot2 : ¬ ((s (t + 1)).iet.lens.getD b2 0 < (s (t + 1)).iet.lens.getD a1 0) := by
          omega
        have hw2 : win (t + 1) = b2 := by
          rw [(hwin_eq (t + 1) a1 b2 ht2 hb2).1, ite_eq_right hnot2]
        rw [hw1, hw2]
        have ha1_mem0 : a1 ∈ st₀.iet.top := hpl1.mem_iff.mp (List.mem_of_getLast? ht1)
        have hb2_mem0 : b2 ∈ st₀.iet.top :=
          hpl2.mem_iff.mp ((hinv_all (t + 1)).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hb2))
        have hb2_prop := (hinv_all (t + 1)).1.1.2.2 b2
          ((hinv_all (t + 1)).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hb2))
        have hhalf_a := hlen_half (t + 1) (by omega) a1 ha1_mem0
        have hhalf_b := hlen_half (t + 2) (by omega) b2 hb2_mem0
        have hb2_new : (s (t + 2)).iet.lens.getD b2 0 =
            (s (t + 1)).iet.lens.getD b2 0 - (s (t + 1)).iet.lens.getD a1 0 := by
          rw [hlen2, iet_getD_set_eq hb2_prop.1]
        have hb2_le0 := (hperm_len (t + 1) (by omega)).2 b2 hb2_mem0
        omega
    · -- Step `t` was Case 5 (`win t = b1`, `isTopWin t = false`)
      have hnot1 : ¬ ((s t).iet.lens.getD b1 0 < (s t).iet.lens.getD a1 0) := by omega
      have hw1 : win t = b1 := by rw [(hwin_eq t a1 b1 ht1 hb1).1, ite_eq_right hnot1]
      have hs1 : isTopWin t = false := by
        rw [(hwin_eq t a1 b1 ht1 hb1).2, decide_eq_false hnot1]
      have hb2_eq : b2 = b1 := by
        rw [hbot_eq2, hb1] at hb2; exact Option.some.inj hb2.symm
      subst b2
      rcases hc2 with ⟨hblt2, _, _, _, hlen2⟩ | ⟨halt2, _, _, _, _⟩
      · right
        have hw2 : win (t + 1) = a2 := by
          rw [(hwin_eq (t + 1) a2 b1 ht2 hb2).1, ite_eq_left hblt2]
        rw [hw1, hw2]
        have hb1_mem0 : b1 ∈ st₀.iet.top :=
          hpl1.mem_iff.mp ((hinv_all t).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hb1))
        have ha2_mem0 : a2 ∈ st₀.iet.top := hpl2.mem_iff.mp (List.mem_of_getLast? ht2)
        have ha2_prop := (hinv_all (t + 1)).1.1.2.2 a2 (List.mem_of_getLast? ht2)
        have hhalf_b := hlen_half (t + 1) (by omega) b1 hb1_mem0
        have hhalf_a := hlen_half (t + 2) (by omega) a2 ha2_mem0
        have ha2_new : (s (t + 2)).iet.lens.getD a2 0 =
            (s (t + 1)).iet.lens.getD a2 0 - (s (t + 1)).iet.lens.getD b1 0 := by
          rw [hlen2, iet_getD_set_eq ha2_prop.1]
        have ha2_le0 := (hperm_len (t + 1) (by omega)).2 a2 ha2_mem0
        omega
      · left
        have hnot2 : ¬ ((s (t + 1)).iet.lens.getD b1 0 < (s (t + 1)).iet.lens.getD a2 0) := by
          omega
        have hw2 : win (t + 1) = b1 := by
          rw [(hwin_eq (t + 1) a2 b1 ht2 hb2).1, ite_eq_right hnot2]
        have hs2 : isTopWin (t + 1) = false := by
          rw [(hwin_eq (t + 1) a2 b1 ht2 hb2).2, decide_eq_false hnot2]
        exact ⟨by rw [hw1, hw2], by rw [hs1, hs2]⟩
  -- Constant-winner streak cannot last `k` consecutive steps
  have hno_streak : ∀ t₀, t₀ + k ≤ k * k + 1 →
      ∃ t, t₀ ≤ t ∧ t < t₀ + k ∧
        st₀.iet.lens.getD (win t) 0 < st₀.iet.lens.getD (win (t + 1)) 0 := by
    intro t₀ ht₀
    by_contra hnone
    push Not at hnone
    have hconst : ∀ d < k, win (t₀ + d) = win t₀ ∧ isTopWin (t₀ + d) = isTopWin t₀ := by
      intro d hd
      induction d with
      | zero => exact ⟨rfl, rfl⟩
      | succ d ih =>
        have ihd := ih (by omega)
        have hm := hwin_mono (t₀ + d) (by omega)
        rcases hm with ⟨heq_w, heq_s⟩ | hlt_w
        · exact ⟨heq_w.symm.trans ihd.1, heq_s.symm.trans ihd.2⟩
        · exfalso; have := hnone (t₀ + d) (by omega) (by omega); omega
    have hk_pos_s : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hne : st₀.iet.top ≠ [] := by
        intro hem; have hx := hinv₀.2.2.2.2.2.2.1; simp [WeightedIIET.totalLen_def, hem] at hx
      exact hne (List.eq_nil_of_length_eq_zero hk0)
    obtain ⟨a0, b0, ht0, hb0, hne0, hc0⟩ := hstep_45 t₀ (by omega)
    rcases hc0 with ⟨hblt0, hleS0, _, _, _⟩ | ⟨halt0, hleTT0, _, _, _⟩
    · -- All steps `t₀ .. t₀ + k - 1` are Case 4 with winner `a0`
      have hws0 : win t₀ = a0 ∧ isTopWin t₀ = true :=
        ⟨by rw [(hwin_eq t₀ a0 b0 ht0 hb0).1, ite_eq_left hblt0],
         by rw [(hwin_eq t₀ a0 b0 ht0 hb0).2, decide_eq_true hblt0]⟩
      set B₀ := suffixAfter (s t₀).iet.bot a0
      have hnd_bot0 : (s t₀).iet.bot.Nodup :=
        (hinv_all t₀).1.1.2.1.nodup_iff.mpr (hinv_all t₀).1.1.1
      have ha0_bot0 : a0 ∈ (s t₀).iet.bot :=
        (hinv_all t₀).1.1.2.1.mem_iff.mpr (List.mem_of_getLast? ht0)
      obtain ⟨preB0, hbot0_eq, _⟩ := suffixAfter_spec ha0_bot0 hnd_bot0
      have hB0_len : B₀.length < k := by
        have hbl : (s t₀).iet.bot.length = k := by
          rw [(hinv_all t₀).1.1.2.1.length_eq]; exact hlen_eq t₀ (by omega)
        rw [hbot0_eq] at hbl
        simp only [List.length_append, List.length_cons] at hbl
        change preB0.length + (B₀.length + 1) = k at hbl
        omega
      have hrot : ∀ d ≤ B₀.length,
          ∃ p₁ p₂ : List ℕ,
            B₀ = p₁ ++ p₂ ∧ p₂.length = d ∧
            suffixAfter (s (t₀ + d)).iet.bot a0 = p₂ ++ p₁ ∧
            (∀ j ∈ B₀, (s (t₀ + d)).iet.lens.getD j 0 = (s t₀).iet.lens.getD j 0) ∧
            (s (t₀ + d)).iet.lens.getD a0 0 + (p₂.map fun i => (s t₀).iet.lens.getD i 0).sum =
              (s t₀).iet.lens.getD a0 0 := by
        intro d hd
        induction d with
        | zero => exact ⟨B₀, [], by simp, rfl, by simp [B₀], fun _ _ => rfl, by simp⟩
        | succ d ih =>
          obtain ⟨p₁, p₂, hB_eq, hp2_len, hsuf_d, hlen_d, hsum_d⟩ := ih (by omega)
          have hcd := hconst d (by omega)
          obtain ⟨ad, bd, htd, hbd, hned, hcd45⟩ := hstep_45 (t₀ + d) (by omega)
          have hcase4 : (s (t₀ + d)).iet.lens.getD bd 0 < (s (t₀ + d)).iet.lens.getD ad 0 ∧
              (s (t₀ + d + 1)).iet.top = (s (t₀ + d)).iet.top ∧
              (s (t₀ + d + 1)).iet.bot = insertAfter (dropLast (s (t₀ + d)).iet.bot) ad bd ∧
              (s (t₀ + d + 1)).iet.lens = (s (t₀ + d)).iet.lens.set ad
                ((s (t₀ + d)).iet.lens.getD ad 0 - (s (t₀ + d)).iet.lens.getD bd 0) := by
            rcases hcd45 with ⟨h1, _, h3, h4, h5⟩ | ⟨h1, _, _, _, _⟩
            · exact ⟨h1, h3, h4, h5⟩
            · exfalso
              have hnotd : ¬ ((s (t₀ + d)).iet.lens.getD bd 0 < (s (t₀ + d)).iet.lens.getD ad 0) :=
                by omega
              have hf : isTopWin (t₀ + d) = false := by
                rw [(hwin_eq (t₀ + d) ad bd htd hbd).2, decide_eq_false hnotd]
              rw [hcd.2, hws0.2] at hf; cases hf
          have had_eq : ad = a0 := by
            have : win (t₀ + d) = ad := by
              rw [(hwin_eq (t₀ + d) ad bd htd hbd).1, ite_eq_left hcase4.1]
            rw [← this, hcd.1, hws0.1]
          subst ad
          have hnd_bd : (s (t₀ + d)).iet.bot.Nodup :=
            (hinv_all (t₀ + d)).1.1.2.1.nodup_iff.mpr (hinv_all (t₀ + d)).1.1.1
          have ha0_bd : a0 ∈ (s (t₀ + d)).iet.bot :=
            (hinv_all (t₀ + d)).1.1.2.1.mem_iff.mpr (List.mem_of_getLast? htd)
          obtain ⟨mid, hsuf_mid, hsuf_next⟩ :=
            suffixAfter_insertAfter_rotate hnd_bd ha0_bd hbd hned
          have hp1_ne : p₁ ≠ [] := by
            intro hem; rw [hem, List.nil_append] at hB_eq
            have hlen := congrArg List.length hB_eq; omega
          rcases List.eq_nil_or_concat p₁ with rfl | ⟨p1', xlast, hp1_eq⟩
          · exact absurd rfl hp1_ne
          rw [List.concat_eq_append] at hp1_eq
          have hmid_eq : p₂ ++ p1' = mid ∧ xlast = bd := by
            have h1 : (p₂ ++ p1') ++ [xlast] = mid ++ [bd] := by
              rw [List.append_assoc, ← hp1_eq, ← hsuf_d, hsuf_mid]
            exact List.append_inj_left' h1 rfl |> fun hl => ⟨hl, by
              have := List.append_inj_right' h1 rfl; simpa using this⟩
          have hbd_in_B0 : bd ∈ B₀ := by
            rw [hB_eq, hp1_eq, hmid_eq.2]; exact List.mem_append_left _ (by simp)
          have ha0_not_B0 : a0 ∉ B₀ :=
            (List.nodup_cons.mp (List.nodup_append.mp (hbot0_eq ▸ hnd_bot0)).2.1).1
          have ha0_prop_d := (hinv_all (t₀ + d)).1.1.2.2 a0 (List.mem_of_getLast? htd)
          refine ⟨p1', bd :: p₂, ?_, by simp [hp2_len], ?_, ?_, ?_⟩
          · rw [hB_eq, hp1_eq, hmid_eq.2]; simp [List.append_assoc]
          · rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase4.2.2.1, hsuf_next, ← hmid_eq.1]
            simp [List.cons_append]
          · intro j hj
            have hne_aj : a0 ≠ j := fun h => ha0_not_B0 (h ▸ hj)
            rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase4.2.2.2, iet_getD_set_ne hne_aj]
            exact hlen_d j hj
          · rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase4.2.2.2, iet_getD_set_eq ha0_prop_d.1]
            simp only [List.map_cons, List.sum_cons]
            have hbd_len := hlen_d bd hbd_in_B0
            have hblt_d := hcase4.1
            omega
      obtain ⟨p₁, p₂, hB_eq, hp2_len, _, _, hsum_end⟩ := hrot B₀.length le_rfl
      have hp1_nil : p₁ = [] := by
        have hlen_B : B₀.length = p₁.length + p₂.length := by rw [hB_eq, List.length_append]
        have : p₁.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      have hp2_eq : p₂ = B₀ := by rw [hB_eq, hp1_nil, List.nil_append]
      rw [hp2_eq] at hsum_end
      have ha0_mem_end : a0 ∈ (s (t₀ + B₀.length)).iet.top :=
        (hperm_len (t₀ + B₀.length) (by omega)).1.mem_iff.mpr
          ((hperm_len t₀ (by omega)).1.mem_iff.mp (List.mem_of_getLast? ht0))
      have ha0_pos := ((hinv_all (t₀ + B₀.length)).1.1.2.2 a0 ha0_mem_end).2.2.1
      omega
    · -- Symmetric: all steps `t₀ .. t₀ + k - 1` are Case 5 with winner `b0`
      have hnot0 : ¬ ((s t₀).iet.lens.getD b0 0 < (s t₀).iet.lens.getD a0 0) := by omega
      have hws0 : win t₀ = b0 ∧ isTopWin t₀ = false :=
        ⟨by rw [(hwin_eq t₀ a0 b0 ht0 hb0).1, ite_eq_right hnot0],
         by rw [(hwin_eq t₀ a0 b0 ht0 hb0).2, decide_eq_false hnot0]⟩
      set A₀ := suffixAfter (s t₀).iet.top b0
      have hnd_top0 : (s t₀).iet.top.Nodup := (hinv_all t₀).1.1.1
      have hb0_top0 : b0 ∈ (s t₀).iet.top :=
        (hinv_all t₀).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hb0)
      obtain ⟨preA0, htop0_eq, _⟩ := suffixAfter_spec hb0_top0 hnd_top0
      have hA0_len : A₀.length < k := by
        have htl : (s t₀).iet.top.length = k := hlen_eq t₀ (by omega)
        rw [htop0_eq] at htl
        simp only [List.length_append, List.length_cons] at htl
        change preA0.length + (A₀.length + 1) = k at htl
        omega
      have hrot : ∀ d ≤ A₀.length,
          ∃ p₁ p₂ : List ℕ,
            A₀ = p₁ ++ p₂ ∧ p₂.length = d ∧
            suffixAfter (s (t₀ + d)).iet.top b0 = p₂ ++ p₁ ∧
            (∀ j ∈ A₀, (s (t₀ + d)).iet.lens.getD j 0 = (s t₀).iet.lens.getD j 0) ∧
            (s (t₀ + d)).iet.lens.getD b0 0 + (p₂.map fun i => (s t₀).iet.lens.getD i 0).sum =
              (s t₀).iet.lens.getD b0 0 := by
        intro d hd
        induction d with
        | zero => exact ⟨A₀, [], by simp, rfl, by simp [A₀], fun _ _ => rfl, by simp⟩
        | succ d ih =>
          obtain ⟨p₁, p₂, hA_eq, hp2_len, hsuf_d, hlen_d, hsum_d⟩ := ih (by omega)
          have hcd := hconst d (by omega)
          obtain ⟨ad, bd, htd, hbd, hned, hcd45⟩ := hstep_45 (t₀ + d) (by omega)
          have hcase5 : (s (t₀ + d)).iet.lens.getD ad 0 < (s (t₀ + d)).iet.lens.getD bd 0 ∧
              (s (t₀ + d + 1)).iet.bot = (s (t₀ + d)).iet.bot ∧
              (s (t₀ + d + 1)).iet.top = insertAfter (dropLast (s (t₀ + d)).iet.top) bd ad ∧
              (s (t₀ + d + 1)).iet.lens = (s (t₀ + d)).iet.lens.set bd
                ((s (t₀ + d)).iet.lens.getD bd 0 - (s (t₀ + d)).iet.lens.getD ad 0) := by
            rcases hcd45 with ⟨h1, _, _, _, _⟩ | ⟨h1, _, h3, h4, h5⟩
            · exfalso
              have ht' : isTopWin (t₀ + d) = true := by
                rw [(hwin_eq (t₀ + d) ad bd htd hbd).2, decide_eq_true h1]
              rw [hcd.2, hws0.2] at ht'; cases ht'
            · exact ⟨h1, h3, h4, h5⟩
          have hbd_eq : bd = b0 := by
            have hnotd : ¬ ((s (t₀ + d)).iet.lens.getD bd 0 < (s (t₀ + d)).iet.lens.getD ad 0) :=
              by omega
            have : win (t₀ + d) = bd := by
              rw [(hwin_eq (t₀ + d) ad bd htd hbd).1, ite_eq_right hnotd]
            rw [← this, hcd.1, hws0.1]
          subst bd
          have hnd_td : (s (t₀ + d)).iet.top.Nodup := (hinv_all (t₀ + d)).1.1.1
          have hb0_td : b0 ∈ (s (t₀ + d)).iet.top :=
            (hinv_all (t₀ + d)).1.1.2.1.mem_iff.mp (List.mem_of_getLast? hbd)
          obtain ⟨mid, hsuf_mid, hsuf_next⟩ :=
            suffixAfter_insertAfter_rotate hnd_td hb0_td htd (Ne.symm hned)
          have hp1_ne : p₁ ≠ [] := by
            intro hem; rw [hem, List.nil_append] at hA_eq
            have hlen := congrArg List.length hA_eq; omega
          rcases List.eq_nil_or_concat p₁ with rfl | ⟨p1', xlast, hp1_eq⟩
          · exact absurd rfl hp1_ne
          rw [List.concat_eq_append] at hp1_eq
          have hmid_eq : p₂ ++ p1' = mid ∧ xlast = ad := by
            have h1 : (p₂ ++ p1') ++ [xlast] = mid ++ [ad] := by
              rw [List.append_assoc, ← hp1_eq, ← hsuf_d, hsuf_mid]
            exact List.append_inj_left' h1 rfl |> fun hl => ⟨hl, by
              have := List.append_inj_right' h1 rfl; simpa using this⟩
          have had_in_A0 : ad ∈ A₀ := by
            rw [hA_eq, hp1_eq, hmid_eq.2]; exact List.mem_append_left _ (by simp)
          have hb0_not_A0 : b0 ∉ A₀ :=
            (List.nodup_cons.mp (List.nodup_append.mp (htop0_eq ▸ hnd_top0)).2.1).1
          have hb0_prop_d := (hinv_all (t₀ + d)).1.1.2.2 b0 hb0_td
          refine ⟨p1', ad :: p₂, ?_, by simp [hp2_len], ?_, ?_, ?_⟩
          · rw [hA_eq, hp1_eq, hmid_eq.2]; simp [List.append_assoc]
          · rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase5.2.2.1, hsuf_next, ← hmid_eq.1]
            simp [List.cons_append]
          · intro j hj
            have hne_bj : b0 ≠ j := fun h => hb0_not_A0 (h ▸ hj)
            rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase5.2.2.2, iet_getD_set_ne hne_bj]
            exact hlen_d j hj
          · rw [show t₀ + (d + 1) = t₀ + d + 1 by omega, hcase5.2.2.2, iet_getD_set_eq hb0_prop_d.1]
            simp only [List.map_cons, List.sum_cons]
            have had_len := hlen_d ad had_in_A0
            have halt_d := hcase5.1
            omega
      obtain ⟨p₁, p₂, hA_eq, hp2_len, _, _, hsum_end⟩ := hrot A₀.length le_rfl
      have hp1_nil : p₁ = [] := by
        have hlen_A : A₀.length = p₁.length + p₂.length := by rw [hA_eq, List.length_append]
        have : p₁.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      have hp2_eq : p₂ = A₀ := by rw [hA_eq, hp1_nil, List.nil_append]
      rw [hp2_eq] at hsum_end
      have hb0_mem_end : b0 ∈ (s (t₀ + A₀.length)).iet.top :=
        (hperm_len (t₀ + A₀.length) (by omega)).1.mem_iff.mpr
          ((hperm_len t₀ (by omega)).1.mem_iff.mp hb0_top0)
      have hb0_pos := ((hinv_all (t₀ + A₀.length)).1.1.2.2 b0 hb0_mem_end).2.2.1
      omega
  -- Monotonicity of `f(t) = st₀.iet.lens.getD (win t) 0`
  have hf_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ k * k →
      st₀.iet.lens.getD (win t₁) 0 ≤ st₀.iet.lens.getD (win t₂) 0 := by
    intro t₁ t₂ hle hbound
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hm1 := hwin_mono m (by omega)
      rcases hm1 with ⟨heq, _⟩ | hlt
      · rw [← heq]; exact ih (by omega)
      · exact le_trans (ih (by omega)) (le_of_lt hlt)
  -- Strict increase every `k` steps: `f(m * k) < f((m + 1) * k)` for `m < k`
  have hf_strict : ∀ m < k,
      st₀.iet.lens.getD (win (m * k)) 0 < st₀.iet.lens.getD (win ((m + 1) * k)) 0 := by
    intro m hm
    have hbound : m * k + k ≤ k * k + 1 := by
      have : (m + 1) * k ≤ k * k := Nat.mul_le_mul_right k hm
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    obtain ⟨t, ht1, ht2, hlt⟩ := hno_streak (m * k) hbound
    have hle1 := hf_mono (m * k) t ht1 (by omega)
    have hle2 := hf_mono (t + 1) ((m + 1) * k) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      (Nat.mul_le_mul_right k hm)
    omega
  -- Hence `m ↦ win (m * k)` is injective on `Fin (k + 1)` into `st₀.iet.top.toFinset` (card ≤ k)!
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hne : st₀.iet.top ≠ [] := by
      intro hem; have hx := hinv₀.2.2.2.2.2.2.1; simp [WeightedIIET.totalLen_def, hem] at hx
    exact hne (List.eq_nil_of_length_eq_zero hk0)
  have hinj : Function.Injective (fun m : Fin (k + 1) => win (m.val * k)) := by
    intro m₁ m₂ heq
    have hstrict_pair : ∀ a b : ℕ, a < b → b ≤ k →
        st₀.iet.lens.getD (win (a * k)) 0 < st₀.iet.lens.getD (win (b * k)) 0 := by
      intro a b hab hbk
      have h1 := hf_strict a (by omega)
      have h2 := hf_mono ((a +
        1) * k) (b * k) (Nat.mul_le_mul_right k hab) (Nat.mul_le_mul_right k hbk)
      omega
    rcases lt_trichotomy m₁.val m₂.val with hlt | hval | hgt
    · have hlt' := hstrict_pair m₁.val m₂.val hlt (Nat.le_of_lt_succ m₂.isLt)
      dsimp only at heq; rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
    · exact Fin.ext hval
    · have hlt' := hstrict_pair m₂.val m₁.val hgt (Nat.le_of_lt_succ m₁.isLt)
      dsimp only at heq; rw [heq] at hlt'; exact absurd hlt' (Nat.lt_irrefl _)
  have hmaps : ∀ m : Fin (k + 1), win (m.val * k) ∈ st₀.iet.top.toFinset := fun m =>
    List.mem_toFinset.mpr (hwin_mem (m.val * k) (Nat.mul_le_mul_right k (Nat.le_of_lt_succ m.isLt)))
  have hcard : Fintype.card (Fin (k + 1)) ≤ st₀.iet.top.toFinset.card := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun m : Fin (k + 1) => win (m.val * k))
      (fun m _ => hmaps m) (fun m₁ _ m₂ _ h => hinj h)
    simpa using h
  have hcard_top : st₀.iet.top.toFinset.card ≤ k := List.toFinset_card_le st₀.iet.top
  simp only [Fintype.card_fin] at hcard
  omega

/-- Measure-based termination: `rvStep` reaches `done = true` within
`(top.length + Nat.log 2 (rvPotential T) + 1) * (kMax * kMax + 1)` steps. -/
private theorem rvStep_done_by_measure {I₀ : IntIntervalExchange} {x₀ n₀ kMax : ℕ} :
    ∀ m (st : RVState), RVInv I₀ x₀ n₀ st →
      st.iet.top.length ≤ kMax →
      st.iet.top.length + Nat.log 2 (rvPotential st.iet) ≤ m →
      (rvStep^[(m + 1) * (kMax * kMax + 1)] st).done = true := by
  intro m
  induction m with
  | zero =>
    intro st hinv _ hm
    have hne : st.iet.top ≠ [] := by
      intro hem; have hx := hinv.2.2.2.2.2.2.1; simp [WeightedIIET.totalLen_def, hem] at hx
    have hpos : 0 < st.iet.top.length := List.length_pos_iff.mpr hne
    omega
  | succ m ih =>
    intro st hinv hkle hm
    by_cases hd : st.done = true
    · have hfix : ∀ t, (rvStep^[t] st).done = true := fun t => by
        induction t with
        | zero => exact hd
        | succ t iht => rw [Function.iterate_succ_apply']; simp only [rvStep_def, iht, ↓reduceIte]
      exact hfix _
    · have hd' : st.done = false := Bool.eq_false_iff.mpr hd
      set step₁ := st.iet.top.length * st.iet.top.length + 1
      have hstep_le : step₁ ≤ kMax * kMax + 1 := by
        have := Nat.mul_le_mul hkle hkle; omega
      have hepoch := epoch_progress hinv hd'
      set st₁ := rvStep^[step₁] st
      have hinv₁ := rvStep_iterate_preserves_inv hinv step₁
      have hmono_done : ∀ a b, a ≤ b → (rvStep^[a] st).done = true →
        (rvStep^[b] st).done = true := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | @step r hr ihr =>
          rw [Function.iterate_succ_apply']; simp only [rvStep_def, ihr, ↓reduceIte]
      have hmono_pot : ∀ a (s' : RVState), RVInv I₀ x₀ n₀ s' →
          (rvStep^[a] s').iet.top.length ≤ s'.iet.top.length ∧
          rvPotential (rvStep^[a] s').iet ≤ rvPotential s'.iet := by
        intro a s' hs'
        induction a with
        | zero => exact ⟨le_rfl, le_rfl⟩
        | succ a iha =>
          rw [Function.iterate_succ_apply']
          have hinv_a := rvStep_iterate_preserves_inv hs' a
          by_cases hda : (rvStep^[a] s').done = true
          · simpa [rvStep_def, hda] using iha
          · have hcl := rvStep_progress_class hinv_a.1.1 (Bool.eq_false_iff.mpr hda)
              hinv_a.2.2.2.2.2.2.1
            exact ⟨le_trans hcl.1 iha.1, le_trans hcl.2.1 iha.2⟩
      have htotal_ge : step₁ + (m + 1) * (kMax * kMax + 1) ≤ (m + 1 + 1) * (kMax * kMax + 1) := by
        have h1 : (m + 1 + 1) * (kMax * kMax + 1) =
            (m + 1) * (kMax * kMax + 1) + (kMax * kMax + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rcases hepoch with hdone₁ | hlen_lt | hpot_half
      · exact hmono_done step₁ _ (by omega) hdone₁
      · have hmp := hmono_pot step₁ st hinv
        have hlog_le : Nat.log 2 (rvPotential st₁.iet) ≤ Nat.log 2 (rvPotential st.iet) :=
          Nat.log_mono_right hmp.2
        have hdone₂ := ih st₁ hinv₁ (le_trans hmp.1 hkle) (by omega)
        rw [← Function.iterate_add_apply] at hdone₂
        exact hmono_done _ _ (by rw [Nat.add_comm]; exact htotal_ge) hdone₂
      · have hmp := hmono_pot step₁ st hinv
        have hpot1_pos : 0 < rvPotential st₁.iet := rvPotential_pos hinv₁.1.1
        have hlog_lt : Nat.log 2 (rvPotential st₁.iet) < Nat.log 2 (rvPotential st.iet) := by
          have h1 : Nat.log 2 (2 * rvPotential st₁.iet) = Nat.log 2 (rvPotential st₁.iet) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by omega) (by omega)]
          have h2 : Nat.log 2 (2 * rvPotential st₁.iet) ≤ Nat.log 2 (rvPotential st.iet) :=
            Nat.log_mono_right hpot_half
          omega
        have hlen1_le : st₁.iet.top.length ≤ st.iet.top.length := hmp.1
        have hdone₂ := ih st₁ hinv₁ (le_trans hlen1_le hkle) (by omega)
        rw [← Function.iterate_add_apply] at hdone₂
        exact hmono_done _ _ (by rw [Nat.add_comm]; exact htotal_ge) hdone₂

/-- `rvStep` reaches `done = true` within `rvStepBudget I.lens.length I.domainSize` steps. -/
public theorem rvStep_done_at_budget (I : IntIntervalExchange) (hV : I.Valid)
    (x n : ℕ) (hx : x < I.domainSize) :
    (rvStep^[rvStepBudget I.lens.length I.domainSize]
      { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] }).done = true := by
  set k := I.lens.length
  set N := I.domainSize
  set init : RVState := { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] }
  have hinv := rvInv_init I hV x n hx
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hnil : I.lens = [] := List.eq_nil_of_length_eq_zero hk0
    have hx' : x < I.lens.sum := hx
    rw [hnil] at hx'; simp at hx'
  have htop_len : init.iet.top.length = k := by simp [init, IntIntervalExchange.toWeighted_def, k]
  set L := Nat.log 2 (N + 1) + 1
  have hL_pos : 1 ≤ L := by omega
  have hN_lt : N + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (N + 1)
  have hpot_lt : rvPotential init.iet ≤ (2 ^ L) ^ k := by
    have hle : ∀ i ∈ init.iet.top, init.iet.lens.getD i 0 ≤ 2 ^ L := by
      intro i hi
      have hmem : I.lens.getD i 0 ∈ I.lens := by
        have hlt : i < I.lens.length := by
          simpa [init, IntIntervalExchange.toWeighted_def] using hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hsingle : I.lens.getD i 0 ≤ I.lens.sum := List.le_sum_of_mem hmem
      have hN_eq : N = I.lens.sum := rfl
      change I.lens.getD i 0 ≤ 2 ^ L
      omega
    have hprod := prod_le_of_pointwise (l := init.iet.top)
      (f := fun i => init.iet.lens.getD i 0) (g := fun _ => 2 ^ L) hle
    simpa [rvPotential_def, List.map_const', List.prod_replicate, htop_len] using hprod
  have hlog_le : Nat.log 2 (rvPotential init.iet) ≤ k * L := by
    rw [← pow_mul, Nat.mul_comm] at hpot_lt
    have h1 := Nat.log_mono_right (b := 2) hpot_lt
    rwa [Nat.log_pow (by omega)] at h1
  have hdone_m := rvStep_done_by_measure (m := k + k * L) (kMax := k) init hinv
    (le_of_eq htop_len) (by omega)
  have hbud_ge : (k + k * L + 1) * (k * k + 1) ≤ rvStepBudget k N := by
    dsimp only [rvStepBudget_def, L]
    have h1 : k * k * k * (Nat.log 2 (N + 1) + 1) ≥ k * k * k :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h2 : k * (Nat.log 2 (N + 1) + 1) ≤ k * k * (Nat.log 2 (N + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_self k)
    have h3 : k * k * (Nat.log 2 (N + 1) + 1) ≤ k * k * k * (Nat.log 2 (N + 1) + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (k * k) hk_pos)
    have h4 : k ≤ k * k := Nat.le_mul_self k
    have h5 : k * (k * k) * (Nat.log 2 (N + 1) + 1) + k * (Nat.log 2 (N + 1) + 1) ≤
        2 * (k * k * k * (Nat.log 2 (N + 1) + 1)) := by
      have hmul_eq : k * (k * k) * (Nat.log 2 (N + 1) + 1) =
          k * k * k * (Nat.log 2 (N + 1) + 1) := by ring
      omega
    nlinarith
  have hmono : ∀ a b, a ≤ b → (rvStep^[a] init).done = true → (rvStep^[b] init).done = true := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | @step r hr ihr => rw [Function.iterate_succ_apply']; simp only [rvStep_def, ihr, ↓reduceIte]
  exact hmono _ _ hbud_ge hdone_m

/-- **Main correctness theorem for Section 6.4 (`solveIIET_eq_iterate`)**:
For any valid integer interval exchange transformation `I` and starting point `x < I.domainSize`,
`solveIIET I x n` computes the exact `n`-th iterate `I.eval^[n] x`. -/
public theorem solveIIET_eq_iterate (I : IntIntervalExchange) (hV : I.Valid)
    (x n : ℕ) (hx : x < I.domainSize) :
    solveIIET I x n = I.eval^[n] x := by
  dsimp only [solveIIET_def]
  set init : RVState := { iet := I.toWeighted, x := x, rem := n, done := false, stack := [] }
  set budget := rvStepBudget I.lens.length I.domainSize
  set final := rvStep^[budget] init
  have hinv := rvStep_iterate_preserves_inv (rvInv_init I hV x n hx) budget
  have hdone := rvStep_done_at_budget I hV x n hx
  have hrem_lt := hinv.2.2.2.2.2.2.2.1 hdone
  have hx_lt := hinv.2.2.2.2.2.2.1
  have hstack := hinv.2.2.2.2.2.2.2.2.1 final.x final.rem hx_lt hrem_lt
  exact hstack.2.2.trans hinv.2.2.2.2.2.2.2.2.2

end Papers.arxiv_2112_11607
