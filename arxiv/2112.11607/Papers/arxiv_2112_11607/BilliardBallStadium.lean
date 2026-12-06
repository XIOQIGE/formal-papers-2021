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

public import Papers.arxiv_2112_11607.BilliardBallLayers

/-!
# Section 5.1 (Stadium Loop): Constant-Time Multi-Lane BBM Return Loop

This module closes any `M`-lane, `L`-layer BBM circuit into a constant-time parallelogram stadium
return loop using `4 * M` static mirrors, proves exact single-revolution (`stadium_loop_spec`) and
multi-iteration (`stadium_loop_iter`) soundness, and establishes strict diagonal box confinement.
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### General `M`-Lane Constant-Time Parallelogram Stadium Return Loop -/

/-- Vertical drop steps on the right U-turn of the `M`-lane return loop (`even`). -/
@[expose] def H_right (M : ℕ) : ℕ := 128 * M + 64

/-- Vertical climb steps on the left U-turn of the `M`-lane return loop (`even`). -/
@[expose] def H_left (M : ℕ) : ℕ := 128 * M + 66

/-- Constant duration of the `M`-lane return leg for circuit length `L` layers (`even`). -/
@[expose] def T_return (M L : ℕ) : ℕ := 512 * L + 304 * M + 202

/-- Total duration of one full stadium revolution (forward circuit + return leg, `even`). -/
@[expose] def T_loop (M L : ℕ) : ℕ := L * T_tile + T_return M L

theorem T_return_even (M L : ℕ) : T_return M L % 2 = 0 := by unfold T_return; omega

theorem T_loop_even (M L : ℕ) : T_loop M L % 2 = 0 := by
  unfold T_loop T_return; simp only [T_tile_def]; omega

/-- The 4 static U-turn mirrors for lane `i` of an `M`-lane, `L`-layer stadium. -/
@[expose] def returnLaneMirrors (M L i : ℕ) : List Mirror :=
  let uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
  let uL : ℤ := -48 * ((M - i : ℕ) : ℤ)
  let v0 : ℤ := D_lane * i
  let vR : ℤ := v0 + 2 * (H_right M : ℤ) + 10
  let s1 := sigSE_uv uR v0
  let s2 := Sig.mk .SW (s1.x - 1 - (H_right M : ℤ)) (s1.y + 4 + (H_right M : ℤ))
  let s3 := Sig.mk .NW ((uL - vR) / 2) ((uL + vR) / 2)
  let s4 := Sig.mk .NE (s3.x - 1 + (H_left M : ℤ)) (s3.y - 4 - (H_left M : ℤ))
  [ ⟨s1.x + 3, s1.y, 2, 4⟩,
    ⟨s2.x - 4, s2.y + 4, 4, 2⟩,
    ⟨s3.x - 5, s3.y - 4, 2, 4⟩,
    ⟨s4.x, s4.y - 4, 4, 2⟩ ]

/-- All `4 * M` static mirrors of the `M`-lane return loop for `L` layers. -/
@[expose] def returnMirrors (M L : ℕ) : List Mirror :=
  (List.range M).flatMap (returnLaneMirrors M L)

private theorem mirror_toConfig_iff (m : Mirror) (p : ℤ × ℤ) :
    m.toConfig p = true ↔ m.x ≤ p.1 ∧ p.1 < m.x + m.w ∧ m.y ≤ p.2 ∧ p.2 < m.y + m.h := by
  simp only [Mirror.toConfig_def]; simp only [decide_eq_true_eq]

private theorem mirrorsConfig_four (m1 m2 m3 m4 : Mirror) (p : ℤ × ℤ) :
    mirrorsConfig [m1, m2, m3, m4] p = true ↔
      m1.toConfig p = true ∨ m2.toConfig p = true ∨
        m3.toConfig p = true ∨ m4.toConfig p = true := by
  simp only [mirrorsConfig_nil, mirrorsConfig_cons, bbmUnion_def, Bool.or_false, Bool.or_eq_true]

/-- The 4 mirrors of `returnLaneMirrors M L i` are valid and mutually `boxSep`. -/
theorem returnLaneMirrors_valid (M L i : ℕ) (hi : i < M) :
    checkMirrors (returnLaneMirrors M L i) = true := by
  dsimp only [returnLaneMirrors]
  simp only [checkMirrors_nil, checkMirrors_cons, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true,
    mirror_valid_iff, boxSep_iff, Mirror.bbox_def, sigSE_uv_def, U_tile_def, D_lane_def, H_right,
      H_left]
  refine ⟨⟨⟨by omega, by decide, by decide, by decide, by decide⟩,
      ⟨?_, ?_, ?_⟩⟩,
    ⟨⟨by omega, by decide, by decide, by decide, by decide⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨by omega, by decide, by decide, by decide, by decide⟩, ?_⟩,
    ⟨by omega, by decide, by decide, by decide, by decide⟩⟩
  all_goals first
    | exact Or.inl (by omega)
    | exact Or.inr (Or.inl (by omega))
    | exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Active cell region bound for lane `i` at step `j < T_return M L` of the return leg. -/
@[expose] def ReturnLaneUV (M L i : ℕ) (j : ℕ) (p : ℤ × ℤ) : Prop :=
  let u := p.1 + p.2; let v := p.2 - p.1
  let uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
  let uL : ℤ := -48 * ((M - i : ℕ) : ℤ)
  let v0 : ℤ := D_lane * i
  let vR : ℤ := v0 + 2 * (H_right M : ℤ) + 10
  let t1 := 24 * (i + 1)
  let t2 := t1 + 6 + H_right M + 6
  let t3 := t2 + (512 * L + 24 * (M + 1))
  let t4 := t3 + 6 + H_left M + 6
  -- Static mirrors of lane i:
  ((uR - 4 ≤ u ∧ u ≤ uR + 12 ∧ v0 - 10 ≤ v ∧ v ≤ v0 + 10) ∨
   (uR - 6 ≤ u ∧ u ≤ uR + 12 ∧ vR - 10 ≤ v ∧ v ≤ vR + 10) ∨
   (uL - 14 ≤ u ∧ u ≤ uL + 4 ∧ vR - 10 ≤ v ∧ v ≤ vR + 10) ∨
   (uL - 14 ≤ u ∧ u ≤ uL + 4 ∧ v0 - 10 ≤ v ∧ v ≤ v0 + 10)) ∨
  -- Active moving signal at step j:
  ((j < t1 ∧ U_tile * L + 2 * (j : ℤ) ≤ u ∧ u ≤ U_tile * L + 2 * (j : ℤ) + 4 ∧ v = v0) ∨
   (t1 ≤ j ∧ j < t2 ∧ uR - 6 ≤ u ∧ u ≤ uR + 12 ∧ v0 - 10 ≤ v ∧ v ≤ vR + 10 ∧
     v0 + 2 * ((j : ℤ) - t1) - 24 ≤ v ∧ v ≤ v0 + 2 * ((j : ℤ) - t1) + 24) ∨
   (t2 ≤ j ∧ j < t3 ∧ uR - 2 * ((j : ℤ) - t2) - 4 ≤ u ∧ u ≤ uR - 2 * ((j : ℤ) - t2) ∧ v = vR) ∨
   (t3 ≤ j ∧ j < t4 ∧ uL - 14 ≤ u ∧ u ≤ uL + 4 ∧ v0 - 10 ≤ v ∧ v ≤ vR + 10 ∧
     vR - 2 * ((j : ℤ) - t3) - 24 ≤ v ∧ v ≤ vR - 2 * ((j : ℤ) - t3) + 24) ∨
   (t4 ≤ j ∧ uL + 2 * ((j : ℤ) - t4) ≤ u ∧ u ≤ uL + 2 * ((j : ℤ) - t4) + 4 ∧ v = v0))

/-- Helper: single free-flight segment with `ms` stationary and separated. -/
private theorem return_free_seg {ms : List Mirror} {s : Sig} {dt : ℕ}
    (hms : ∀ t, bbmRun t (mirrorsConfig ms) = mirrorsConfig ms)
    (hs : s.valid = true)
    (hsep : ∀ j < dt, BlockSep (mirrorsConfig ms) (s.fly j).toConfig) :
    bbmRun dt (bbmUnion (mirrorsConfig ms) s.toConfig) =
      bbmUnion (mirrorsConfig ms) (s.fly dt).toConfig ∧
    ∀ j < dt, ∀ p, bbmRun j (bbmUnion (mirrorsConfig ms) s.toConfig) p = true →
      mirrorsConfig ms p = true ∨ (s.fly j).toConfig p = true := by
  have hsep' : ∀ j < dt, BlockSep (bbmRun j (mirrorsConfig ms)) (bbmRun j s.toConfig) := by
    intro j hj; rw [hms j, bbmRun_sig_free j s hs]; exact hsep j hj
  refine ⟨by rw [bbmRun_union_of_sep dt _ _ hsep', hms dt, bbmRun_sig_free dt s hs],
    fun j hj p hp => ?_⟩
  rw [bbmRun_union_of_sep j _ _ (fun l hl => hsep' l (lt_trans hl hj)), hms j,
    bbmRun_sig_free j s hs, bbmUnion_def, Bool.or_eq_true] at hp
  exact hp

/-- Helper: single reflection segment on one of 4 mirrors `[m1, m2, m3, m4]`. -/
private theorem return_refl_seg {m : Mirror} {rest : List Mirror} {s s' : Sig}
    {toDir : Dir} {bb : ℤ × ℤ × ℤ × ℤ}
    (hrest : ∀ t, bbmRun t (mirrorsConfig rest) = mirrorsConfig rest)
    (hs : s.valid = true) (hsp : reflSpec s toDir = some (m, s', bb))
    (hsep : rest.all (fun mi => boxSep bb mi.bbox) = true) :
    bbmRun 6 (bbmUnion (bbmUnion m.toConfig (mirrorsConfig rest)) s.toConfig) =
      bbmUnion (bbmUnion m.toConfig (mirrorsConfig rest)) s'.toConfig ∧
    ∀ j < 6, ∀ p, bbmRun j (bbmUnion (bbmUnion m.toConfig (mirrorsConfig rest)) s.toConfig) p =
        true →
      mirrorsConfig rest p = true ∨ inBox bb p := by
  have hr := reflSpec_sound s toDir m s' bb hs hsp
  have hrearr : bbmUnion (bbmUnion m.toConfig (mirrorsConfig rest)) s.toConfig =
      bbmUnion (mirrorsConfig rest) (bbmUnion s.toConfig m.toConfig) := by
    funext p; simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm]
  have hrearr' : bbmUnion (bbmUnion m.toConfig (mirrorsConfig rest)) s'.toConfig =
      bbmUnion (mirrorsConfig rest) (bbmUnion s'.toConfig m.toConfig) := by
    funext p; simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm]
  have hsep' : ∀ j < 6, BlockSep (bbmRun j (mirrorsConfig rest))
      (bbmRun j (bbmUnion s.toConfig m.toConfig)) := by
    intro j hj p q hp hq
    rw [hrest j] at hp
    rcases mirrorsConfig_mem_exists rest p hp with ⟨mi, hmi, hpmi⟩
    simp only [List.all_eq_true] at hsep
    have h2 := boxSep_sound (hsep mi hmi) (hr.2.2 j hj q hq) (mi.mem_bbox p hpmi)
    rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h2; exact h2
  refine ⟨by rw [hrearr, hrearr', bbmRun_union_of_sep 6 _ _ hsep', hrest 6, hr.1],
    fun j hj p hp => ?_⟩
  rw [hrearr, bbmRun_union_of_sep j _ _ (fun l hl => hsep' l (lt_trans hl hj)), hrest j,
    bbmUnion_def, Bool.or_eq_true] at hp
  rcases hp with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (hr.2.2 j hj p h2)

/-- Helper: mirrors of `returnLaneMirrors M L i` lie inside `ReturnLaneUV M L i j`. -/
private theorem returnLane_mirrors_uv (M L i : ℕ) (p : ℤ × ℤ)
    (hp : mirrorsConfig (returnLaneMirrors M L i) p = true) (j : ℕ) :
    ReturnLaneUV M L i j p := by
  rcases p with ⟨px, py⟩
  dsimp only [returnLaneMirrors] at hp
  rw [mirrorsConfig_four] at hp
  simp only [mirror_toConfig_iff, sigSE_uv_def, U_tile_def, D_lane_def, H_right, H_left] at hp
  left
  simp only [U_tile_def, D_lane_def, H_right]
  rcases hp with h1 | h2 | h3 | h4
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

/-- Midpoint signal after the right U-turn of lane `i`. -/
private def retS2' (M L i : ℕ) : Sig :=
  let uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
  let v0 : ℤ := D_lane * i
  let s1 := sigSE_uv uR v0
  let s2 := Sig.mk .SW (s1.x - 1 - (H_right M : ℤ)) (s1.y + 4 + (H_right M : ℤ))
  Sig.mk .NW (s2.x - 4) (s2.y + 1)

/-- Right half of lane `i` return leg: segments 0..3 (`s0 → retS2'`). -/
private theorem returnLane_rightHalf (M L i : ℕ) (hi : i < M) :
    let t2 := 24 * (i + 1) + 6 + H_right M + 6
    bbmRun t2
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (sigSE_uv (U_tile * L) (D_lane * i)).toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) (retS2' M L i).toConfig ∧
    ∀ j < t2, ∀ p,
      bbmRun j (bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (sigSE_uv (U_tile * L) (D_lane * i)).toConfig) p = true →
      ReturnLaneUV M L i j p := by
  have hcm := returnLaneMirrors_valid M L i hi
  have hfix : ∀ t, bbmRun t (mirrorsConfig (returnLaneMirrors M L i)) =
      mirrorsConfig (returnLaneMirrors M L i) :=
    fun t => bbmRun_mirrors_fixed t _ hcm
  set uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
  set uL : ℤ := -48 * ((M - i : ℕ) : ℤ)
  set v0 : ℤ := D_lane * i
  set vR : ℤ := v0 + 2 * (H_right M : ℤ) + 10
  set s0 := sigSE_uv (U_tile * L) v0
  set s1 := sigSE_uv uR v0
  set s1' := Sig.mk .SW (s1.x - 1) (s1.y + 4)
  set s2 := Sig.mk .SW (s1.x - 1 - (H_right M : ℤ)) (s1.y + 4 + (H_right M : ℤ))
  set s2' := Sig.mk .NW (s2.x - 4) (s2.y + 1)
  set s3 := Sig.mk .NW ((uL - vR) / 2) ((uL + vR) / 2)
  set s4 := Sig.mk .NE (s3.x - 1 + (H_left M : ℤ)) (s3.y - 4 - (H_left M : ℤ))
  set m1 : Mirror := ⟨s1.x + 3, s1.y, 2, 4⟩
  set m2 : Mirror := ⟨s2.x - 4, s2.y + 4, 4, 2⟩
  set m3 : Mirror := ⟨s3.x - 5, s3.y - 4, 2, 4⟩
  set m4 : Mirror := ⟨s4.x, s4.y - 4, 4, 2⟩
  have hms_eq : returnLaneMirrors M L i = [m1, m2, m3, m4] := rfl
  have hcm4 : checkMirrors [m1, m2, m3, m4] = true := hms_eq ▸ hcm
  have hsub3 : ∀ a b c : Mirror, checkMirrors [a, b, c] = true →
      ∀ t, bbmRun t (mirrorsConfig [a, b, c]) = mirrorsConfig [a, b, c] :=
    fun a b c h t => bbmRun_mirrors_fixed t _ h
  have hcm_234 : checkMirrors [m2, m3, m4] = true := by
    simp only [checkMirrors_nil, checkMirrors_cons, Bool.and_eq_true] at hcm4 ⊢; exact hcm4.2
  have hcm_134 : checkMirrors [m1, m3, m4] = true := by
    simp only [checkMirrors_nil, checkMirrors_cons, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hcm4 ⊢
    exact ⟨⟨hcm4.1.1, hcm4.1.2.2.1, hcm4.1.2.2.2⟩, hcm4.2.2⟩
  have hfly0 : s0.fly (24 * (i + 1)) = s1 := by
    simp [s0, s1, Sig.fly_def, Dir.vel_def, sigSE_uv_def, uR, v0, U_tile_def, D_lane_def]; omega
  have hfly1 : s1'.fly (H_right M) = s2 := by
    simp [s1', s2, Sig.fly_def, Dir.vel_def]; omega
  have hv0 : s0.valid = true := by
    simp [s0, Sig.valid_def, Sig.validAt_def, phaseOff_false, sigSE_uv_def,
      U_tile_def, D_lane_def, v0]; omega
  have hv1 : s1.valid = true := by
    simp [s1, Sig.valid_def, Sig.validAt_def, phaseOff_false, sigSE_uv_def, uR, v0,
      U_tile_def, D_lane_def]; omega
  have hv1' : s1'.valid = true := by
    simp [s1', s1, Sig.valid_def, Sig.validAt_def, phaseOff_false, sigSE_uv_def, uR,
      v0, U_tile_def, D_lane_def]; omega
  have hv2 : s2.valid = true := by
    simp [s2, s1, Sig.valid_def, Sig.validAt_def, phaseOff_false, sigSE_uv_def, uR,
      v0, U_tile_def, D_lane_def,
      H_right]; omega
  have hseg0 := return_free_seg hfix hv0 (dt := 24 * (i + 1)) (fun j hj p q hp hq => by
    rw [hms_eq, mirrorsConfig_four] at hp
    simp only [mirror_toConfig_iff, m1, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR,
      U_tile_def, D_lane_def, H_right, H_left] at hp
    simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s0,
      sigSE_uv_def,
      v0, U_tile_def, D_lane_def] at hq
    rcases hq with rfl | rfl <;>
      (dsimp only; simp only [abs_eq_max_neg]; rcases hp with h | h | h | h <;> omega))
  rw [hfly0] at hseg0
  have hperm1 : mirrorsConfig (returnLaneMirrors M L i) =
      bbmUnion m1.toConfig (mirrorsConfig [m2, m3, m4]) := by
    rw [hms_eq]; funext p; simp only [mirrorsConfig_nil, mirrorsConfig_cons, bbmUnion_def]
  have hperm2 : mirrorsConfig (returnLaneMirrors M L i) =
      bbmUnion m2.toConfig (mirrorsConfig [m1, m3, m4]) := by
    rw [hms_eq]; funext p; simp only [mirrorsConfig_nil, mirrorsConfig_cons, bbmUnion_def]
    cases m1.toConfig p <;> cases m2.toConfig p <;> cases m3.toConfig p <;>
      cases m4.toConfig p <;> rfl
  have hseg1 := return_refl_seg (m := m1) (rest := [m2, m3, m4]) (s := s1) (s' := s1')
    (toDir := .SW) (bb := (s1.x - 2, s1.x + 4, s1.y, s1.y + 5))
    (hsub3 _ _ _ hcm_234) hv1 (by simp [reflSpec_SE_SW,
      s1, s1', m1, sigSE_uv_def]) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, boxSep_iff,
        Mirror.bbox_def, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR, U_tile_def,
          D_lane_def,
        H_right, H_left]
      exact ⟨Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inl (by omega)),
        Or.inr (Or.inl (by omega))⟩)
  rw [← hperm1] at hseg1
  have hseg2 := return_free_seg hfix hv1' (dt := H_right M) (fun j hj p q hp hq => by
    unfold H_right at hj
    rw [hms_eq, mirrorsConfig_four] at hp
    simp only [mirror_toConfig_iff, m1, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR,
      U_tile_def, D_lane_def, H_right, H_left] at hp
    simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s1', s1,
      sigSE_uv_def,
      uR, v0, U_tile_def, D_lane_def] at hq
    rcases hq with rfl | rfl <;>
      (dsimp only; simp only [abs_eq_max_neg]; rcases hp with h | h | h | h <;> omega))
  rw [hfly1] at hseg2
  have hseg3 := return_refl_seg (m := m2) (rest := [m1, m3, m4]) (s := s2) (s' := s2')
    (toDir := .NW) (bb := (s2.x - 5, s2.x, s2.y, s2.y + 5))
    (hsub3 _ _ _ hcm_134) hv2 (by simp [reflSpec_SW_NW,
      s2, s2', m2]) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, boxSep_iff,
        Mirror.bbox_def, m1, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR, U_tile_def,
          D_lane_def,
        H_right, H_left]
      exact ⟨Or.inr (Or.inr (Or.inr (by omega))), Or.inr (Or.inl (by omega)),
        Or.inr (Or.inr (Or.inr (by omega)))⟩)
  rw [← hperm2] at hseg3
  have hrun1 : bbmRun (24 * (i + 1) + 6)
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s0.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s1'.toConfig := by
    rw [bbmRun_add_even _ _ (by omega), hseg0.1, hseg1.1]
  have hrun2 : bbmRun (24 * (i + 1) + 6 + H_right M)
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s0.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2.toConfig := by
    rw [bbmRun_add_even _ _ (by omega), hrun1, hseg2.1]
  have hrun3 : bbmRun (24 * (i + 1) + 6 + H_right M + 6)
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s0.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2'.toConfig := by
    rw [bbmRun_add_even _ _ (by unfold H_right; omega), hrun2, hseg3.1]
  refine ⟨hrun3, fun j hj p hp => ?_⟩
  set t1 := 24 * (i + 1)
  set t1b := t1 + 6
  set t2a := t1b + H_right M
  have hHr : H_right M = 128 * M + 64 := rfl
  have hm_sub : ∀ ms' : List Mirror, (∀ m ∈ ms', m ∈ returnLaneMirrors M L i) →
      mirrorsConfig ms' p = true → ReturnLaneUV M L i j p := by
    intro ms' hsub hmp
    rcases (mirrorsConfig_mem_iff ms' p).mp hmp with ⟨m, hm, hpm⟩
    exact returnLane_mirrors_uv M L i p ((mirrorsConfig_mem_iff _ p).mpr ⟨m, hsub m hm, hpm⟩) j
  by_cases h0 : j < t1
  · rcases hseg0.2 j h0 p hp with hm | hs
    · exact returnLane_mirrors_uv M L i p hm j
    · right; left
      simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s0,
        sigSE_uv_def,
        v0, U_tile_def, D_lane_def] at hs ⊢
      rcases hs with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
  · by_cases h1 : j < t1b
    · have hrew : j = t1 + (j - t1) := by omega
      rw [hrew, bbmRun_add_even t1 _ (by omega), hseg0.1] at hp
      rcases hseg1.2 (j - t1) (by omega) p hp with hm | hb
      · exact hm_sub _ (by intro m hm; simp [hms_eq] at hm ⊢; tauto) hm
      · right; right; left
        rcases hb with ⟨hb1, hb2, hb3, hb4⟩
        simp only [s1, sigSE_uv_def, uR, v0, U_tile_def, D_lane_def, H_right] at hb1 hb2 hb3 hb4 ⊢
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h2 : j < t2a
      · have hrew : j = t1b + (j - t1b) := by omega
        rw [hrew, bbmRun_add_even t1b _ (by omega), hrun1] at hp
        rcases hseg2.2 (j - t1b) (by omega) p hp with hm | hs
        · exact returnLane_mirrors_uv M L i p hm j
        · right; right; left
          simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s1',
            s1,
            sigSE_uv_def, uR, v0, U_tile_def, D_lane_def, H_right] at hs ⊢
          rcases hs with rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega⟩
      · have hrew : j = t2a + (j - t2a) := by omega
        rw [hrew, bbmRun_add_even t2a _ (by omega), hrun2] at hp
        rcases hseg3.2 (j - t2a) (by omega) p hp with hm | hb
        · exact hm_sub _ (by intro m hm; simp [hms_eq] at hm ⊢; tauto) hm
        · right; right; left
          rcases hb with ⟨hb1, hb2, hb3, hb4⟩
          simp only [s2, s1, sigSE_uv_def, uR, v0, U_tile_def, D_lane_def,
            H_right] at hb1 hb2 hb3 hb4 ⊢
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega⟩

/-- Left half of lane `i` return leg: segments 4..8 (`retS2' → sigSE_uv 0 v0`). -/
private theorem returnLane_leftHalf (M L i : ℕ) (hi : i < M) :
    let t2 := 24 * (i + 1) + 6 + H_right M + 6
    let dt := 512 * L + 24 * (M + 1) + 6 + H_left M + 6 + 24 * (M - i)
    bbmRun dt
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) (retS2' M L i).toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) (sigSE_uv 0 (D_lane * i)).toConfig ∧
    ∀ j' < dt, ∀ p,
      bbmRun j' (bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (retS2' M L i).toConfig) p = true →
      ReturnLaneUV M L i (t2 + j') p := by
  have hcm := returnLaneMirrors_valid M L i hi
  have hfix : ∀ t, bbmRun t (mirrorsConfig (returnLaneMirrors M L i)) =
      mirrorsConfig (returnLaneMirrors M L i) :=
    fun t => bbmRun_mirrors_fixed t _ hcm
  set uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
  set uL : ℤ := -48 * ((M - i : ℕ) : ℤ)
  set v0 : ℤ := D_lane * i
  set vR : ℤ := v0 + 2 * (H_right M : ℤ) + 10
  set s1 := sigSE_uv uR v0
  set s2 := Sig.mk .SW (s1.x - 1 - (H_right M : ℤ)) (s1.y + 4 + (H_right M : ℤ))
  set s2' := Sig.mk .NW (s2.x - 4) (s2.y + 1)
  set s3 := Sig.mk .NW ((uL - vR) / 2) ((uL + vR) / 2)
  set s3' := Sig.mk .NE (s3.x - 1) (s3.y - 4)
  set s4 := Sig.mk .NE (s3.x - 1 + (H_left M : ℤ)) (s3.y - 4 - (H_left M : ℤ))
  set s4' := Sig.mk .SE (s4.x + 4) (s4.y + 1)
  set m1 : Mirror := ⟨s1.x + 3, s1.y, 2, 4⟩
  set m2 : Mirror := ⟨s2.x - 4, s2.y + 4, 4, 2⟩
  set m3 : Mirror := ⟨s3.x - 5, s3.y - 4, 2, 4⟩
  set m4 : Mirror := ⟨s4.x, s4.y - 4, 4, 2⟩
  have hms_eq : returnLaneMirrors M L i = [m1, m2, m3, m4] := rfl
  have hcm4 : checkMirrors [m1, m2, m3, m4] = true := hms_eq ▸ hcm
  have hsub3 : ∀ a b c : Mirror, checkMirrors [a, b, c] = true →
      ∀ t, bbmRun t (mirrorsConfig [a, b, c]) = mirrorsConfig [a, b, c] :=
    fun a b c h t => bbmRun_mirrors_fixed t _ h
  have hcm_124 : checkMirrors [m1, m2, m4] = true := by
    simp only [checkMirrors_nil, checkMirrors_cons, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hcm4 ⊢
    exact ⟨⟨hcm4.1.1, hcm4.1.2.1, hcm4.1.2.2.2⟩,
      ⟨hcm4.2.1.1, hcm4.2.1.2.2⟩, hcm4.2.2.2⟩
  have hcm_123 : checkMirrors [m1, m2, m3] = true := by
    simp only [checkMirrors_nil, checkMirrors_cons, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hcm4 ⊢
    exact ⟨⟨hcm4.1.1, hcm4.1.2.1, hcm4.1.2.2.1⟩,
      ⟨hcm4.2.1.1, hcm4.2.1.2.1⟩, hcm4.2.2.1.1⟩
  have hfly2 : s2'.fly (512 * L + 24 * (M + 1)) = s3 := by
    simp [s2', s2, s1, s3, Sig.fly_def, Dir.vel_def, sigSE_uv_def, uR, uL, v0, vR, U_tile_def,
      D_lane_def,
      H_right]
    omega
  have hfly3 : s3'.fly (H_left M) = s4 := by
    simp [s3', s4, Sig.fly_def, Dir.vel_def]; omega
  have hfly4 : s4'.fly (24 * (M - i)) = sigSE_uv 0 v0 := by
    simp [s4', s4, s3, Sig.fly_def, Dir.vel_def, sigSE_uv_def, uL, v0, vR, D_lane_def, H_right,
      H_left]
    omega
  have hv2' : s2'.valid = true := by
    simp [s2', s2, s1, Sig.valid_def, Sig.validAt_def, phaseOff_false, sigSE_uv_def,
      uR, v0, U_tile_def, D_lane_def,
      H_right]; omega
  have hv3 : s3.valid = true := by
    simp [s3, Sig.valid_def, Sig.validAt_def, phaseOff_false, uL, vR, v0, D_lane_def,
      H_right]; omega
  have hv3' : s3'.valid = true := by
    simp [s3', s3, Sig.valid_def, Sig.validAt_def, phaseOff_false, uL, vR, v0,
      D_lane_def, H_right]; omega
  have hv4 : s4.valid = true := by
    simp [s4, s3, Sig.valid_def, Sig.validAt_def, phaseOff_false, uL, vR, v0,
      D_lane_def, H_right, H_left]; omega
  have hv4' : s4'.valid = true := by
    simp [s4', s4, s3, Sig.valid_def, Sig.validAt_def, phaseOff_false, uL, vR, v0,
      D_lane_def, H_right,
      H_left]; omega
  have hperm3 : mirrorsConfig (returnLaneMirrors M L i) =
      bbmUnion m3.toConfig (mirrorsConfig [m1, m2, m4]) := by
    rw [hms_eq]; funext p; simp only [mirrorsConfig_nil, mirrorsConfig_cons, bbmUnion_def]
    cases m1.toConfig p <;> cases m2.toConfig p <;> cases m3.toConfig p <;>
      cases m4.toConfig p <;> rfl
  have hperm4 : mirrorsConfig (returnLaneMirrors M L i) =
      bbmUnion m4.toConfig (mirrorsConfig [m1, m2, m3]) := by
    rw [hms_eq]; funext p; simp only [mirrorsConfig_nil, mirrorsConfig_cons, bbmUnion_def]
    cases m1.toConfig p <;> cases m2.toConfig p <;> cases m3.toConfig p <;>
      cases m4.toConfig p <;> rfl
  have hseg4 := return_free_seg hfix hv2' (dt := 512 * L + 24 * (M + 1)) (fun j hj p q hp hq => by
    rw [hms_eq, mirrorsConfig_four] at hp
    simp only [mirror_toConfig_iff, m1, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR,
      U_tile_def, D_lane_def, H_right, H_left] at hp
    simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s2', s2, s1,
      sigSE_uv_def,
      uR, v0, U_tile_def, D_lane_def, H_right] at hq
    rcases hq with rfl | rfl <;>
      (dsimp only; simp only [abs_eq_max_neg]; rcases hp with h | h | h | h <;> omega))
  rw [hfly2] at hseg4
  have hseg5 := return_refl_seg (m := m3) (rest := [m1, m2, m4]) (s := s3) (s' := s3')
    (toDir := .NE) (bb := (s3.x - 5, s3.x, s3.y - 5, s3.y))
    (hsub3 _ _ _ hcm_124) hv3 (by simp [reflSpec_NW_NE,
      s3, s3', m3]) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, boxSep_iff,
        Mirror.bbox_def, m1, m2, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR, U_tile_def,
          D_lane_def,
        H_right, H_left]
      exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (Or.inr (Or.inr (by omega)))⟩)
  rw [← hperm3] at hseg5
  have hseg6 := return_free_seg hfix hv3' (dt := H_left M) (fun j hj p q hp hq => by
    unfold H_left at hj
    rw [hms_eq, mirrorsConfig_four] at hp
    simp only [mirror_toConfig_iff, m1, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR,
      U_tile_def, D_lane_def, H_right, H_left] at hp
    simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s3', s3,
      uL, vR, v0, D_lane_def, H_right] at hq
    rcases hq with rfl | rfl <;>
      (dsimp only; simp only [abs_eq_max_neg]; rcases hp with h | h | h | h <;> omega))
  rw [hfly3] at hseg6
  have hseg7 := return_refl_seg (m := m4) (rest := [m1, m2, m3]) (s := s4) (s' := s4')
    (toDir := .SE) (bb := (s4.x, s4.x + 5, s4.y - 4, s4.y + 2))
    (hsub3 _ _ _ hcm_123) hv4 (by simp [reflSpec_NE_SE, s4, s4', m4]) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, boxSep_iff,
        Mirror.bbox_def, m1, m2, m3, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR, U_tile_def,
          D_lane_def,
        H_right, H_left]
      exact ⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
        Or.inr (Or.inr (Or.inl (by omega)))⟩)
  rw [← hperm4] at hseg7
  have hseg8 := return_free_seg hfix hv4' (dt := 24 * (M - i)) (fun j hj p q hp hq => by
    rw [hms_eq, mirrorsConfig_four] at hp
    simp only [mirror_toConfig_iff, m1, m2, m3, m4, s1, s2, s3, s4, sigSE_uv_def, uR, uL, v0, vR,
      U_tile_def, D_lane_def, H_right, H_left] at hp
    simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s4', s4, s3,
      uL, vR, v0, D_lane_def, H_right, H_left] at hq
    rcases hq with rfl | rfl <;>
      (dsimp only; simp only [abs_eq_max_neg]; rcases hp with h | h | h | h <;> omega))
  rw [hfly4] at hseg8
  set d0 := 512 * L + 24 * (M + 1)
  set d1 := d0 + 6
  set d2 := d1 + H_left M
  set d3 := d2 + 6
  have hrun5 : bbmRun d1 (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2'.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s3'.toConfig := by
    rw [bbmRun_add_even d0 6 (by omega), hseg4.1, hseg5.1]
  have hrun6 : bbmRun d2 (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2'.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s4.toConfig := by
    rw [bbmRun_add_even d1 (H_left M) (by omega), hrun5, hseg6.1]
  have hrun7 : bbmRun d3 (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2'.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s4'.toConfig := by
    rw [bbmRun_add_even d2 6 (by unfold d2 d1 d0 H_left; omega), hrun6, hseg7.1]
  have hrun8 : bbmRun (d3 + 24 * (M - i))
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) s2'.toConfig) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i)) (sigSE_uv 0 v0).toConfig := by
    rw [bbmRun_add_even d3 (24 * (M - i)) (by unfold d3 d2 d1 d0 H_left; omega), hrun7, hseg8.1]
  refine ⟨hrun8, fun j' hj' p hp => ?_⟩
  have hs2'_eq : retS2' M L i = s2' := rfl
  rw [hs2'_eq] at hp
  set t2 := 24 * (i + 1) + 6 + H_right M + 6
  have hHr : H_right M = 128 * M + 64 := rfl
  have hHl : H_left M = 128 * M + 66 := rfl
  have hm_sub : ∀ ms' : List Mirror, (∀ m ∈ ms', m ∈ returnLaneMirrors M L i) →
      mirrorsConfig ms' p = true → ReturnLaneUV M L i (t2 + j') p := by
    intro ms' hsub hmp
    rcases (mirrorsConfig_mem_iff ms' p).mp hmp with ⟨m, hm, hpm⟩
    exact returnLane_mirrors_uv M L i p ((mirrorsConfig_mem_iff _ p).mpr ⟨m, hsub m hm, hpm⟩) _
  by_cases h4 : j' < d0
  · rcases hseg4.2 j' h4 p hp with hm | hs
    · exact returnLane_mirrors_uv M L i p hm _
    · right; right; right; left
      simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s2', s2,
        s1, sigSE_uv_def, uR, v0, U_tile_def, D_lane_def, H_right] at hs ⊢
      rcases hs with rfl | rfl <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h5 : j' < d1
    · have hrew : j' = d0 + (j' - d0) := by omega
      rw [hrew, bbmRun_add_even d0 _ (by omega), hseg4.1] at hp
      rcases hseg5.2 (j' - d0) (by omega) p hp with hm | hb
      · exact hm_sub _ (by intro m hm; simp [hms_eq] at hm ⊢; tauto) hm
      · right; right; right; right; left
        rcases hb with ⟨hb1, hb2, hb3, hb4⟩
        simp only [s3, uL, vR, v0, D_lane_def, H_right, H_left] at hb1 hb2 hb3 hb4 ⊢
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega⟩
    · by_cases h6 : j' < d2
      · have hrew : j' = d1 + (j' - d1) := by omega
        rw [hrew, bbmRun_add_even d1 _ (by omega), hrun5] at hp
        rcases hseg6.2 (j' - d1) (by omega) p hp with hm | hs
        · exact returnLane_mirrors_uv M L i p hm _
        · right; right; right; right; left
          simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq, s3',
            s3, uL, vR, v0, D_lane_def, H_right, H_left] at hs ⊢
          rcases hs with rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega⟩
      · by_cases h7 : j' < d3
        · have hrew : j' = d2 + (j' - d2) := by omega
          rw [hrew, bbmRun_add_even d2 _ (by omega), hrun6] at hp
          rcases hseg7.2 (j' - d2) (by omega) p hp with hm | hb
          · exact hm_sub _ (by intro m hm; simp [hms_eq] at hm ⊢; tauto) hm
          · right; right; right; right; left
            rcases hb with ⟨hb1, hb2, hb3, hb4⟩
            simp only [s4, s3, uL, vR, v0, D_lane_def, H_right, H_left] at hb1 hb2 hb3 hb4 ⊢
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega⟩
        · have hrew : j' = d3 + (j' - d3) := by omega
          rw [hrew, bbmRun_add_even d3 _ (by omega), hrun7] at hp
          rcases hseg8.2 (j' - d3) (by omega) p hp with hm | hs
          · exact returnLane_mirrors_uv M L i p hm _
          · right; right; right; right; right
            simp only [Sig.fly_def, Sig.toConfig_def, Dir.vel_def, Bool.or_eq_true, beq_iff_eq,
              s4', s4, s3, uL, vR, v0, D_lane_def, H_right, H_left] at hs ⊢
            rcases hs with rfl | rfl <;>
              exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact single-lane evolution of the return leg for lane `i < M` in `T_return M L` steps. -/
theorem returnLane_spec (M L i : ℕ) (hi : i < M) (b : Bool) :
    (∀ t, bbmRun t (mirrorsConfig (returnLaneMirrors M L i)) =
      mirrorsConfig (returnLaneMirrors M L i)) ∧
    bbmRun (T_return M L)
      (bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (optSig b (sigSE_uv (U_tile * L) (D_lane * i)))) =
      bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (optSig b (sigSE_uv 0 (D_lane * i))) ∧
    ∀ j < T_return M L, ∀ p,
      bbmRun j (bbmUnion (mirrorsConfig (returnLaneMirrors M L i))
        (optSig b (sigSE_uv (U_tile * L) (D_lane * i)))) p = true →
      ReturnLaneUV M L i j p := by
  have hfix : ∀ t, bbmRun t (mirrorsConfig (returnLaneMirrors M L i)) =
      mirrorsConfig (returnLaneMirrors M L i) :=
    fun t => bbmRun_mirrors_fixed t _ (returnLaneMirrors_valid M L i hi)
  cases b
  · simp only [optSig_false, bbmUnion_empty_right]
    exact ⟨hfix, hfix (T_return M L), fun j _ p hp => by
      rw [hfix j] at hp; exact returnLane_mirrors_uv M L i p hp j⟩
  · simp only [optSig_true]
    set t2 := 24 * (i + 1) + 6 + H_right M + 6
    set dt := 512 * L + 24 * (M + 1) + 6 + H_left M + 6 + 24 * (M - i)
    have hTsum : T_return M L = t2 + dt := by
      unfold T_return t2 dt H_right H_left; omega
    have ht2_even : t2 % 2 = 0 := by unfold t2 H_right; omega
    have hR := returnLane_rightHalf M L i hi
    have hL := returnLane_leftHalf M L i hi
    refine ⟨hfix, ?_, fun j hj p hp => ?_⟩
    · rw [hTsum, bbmRun_add_even t2 dt ht2_even, hR.1, hL.1]
    · by_cases hjt : j < t2
      · exact hR.2 j hjt p hp
      · have hrew : j = t2 + (j - t2) := by omega
        rw [hrew, bbmRun_add_even t2 (j - t2) ht2_even, hR.1] at hp
        have hEq : 24 * (i + 1) + 6 + H_right M + 6 + (j - t2) = j := by
          unfold t2; omega
        exact hEq ▸ hL.2 (j - t2) (by omega) p hp

/-- Pairwise `L∞ ≥ 2` separation of any two distinct return lanes `i₁ < i₂ < M` at any `j`. -/
theorem returnLaneUV_sep {M L i₁ i₂ j : ℕ} (h12 : i₁ < i₂) (hi₂ : i₂ < M)
    {p q : ℤ × ℤ} (hp : ReturnLaneUV M L i₁ j p) (hq : ReturnLaneUV M L i₂ j q) :
    2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
  have huv : 4 ≤ |((p.1 + p.2) - (q.1 + q.2))| ∨ 4 ≤ |((p.2 - p.1) - (q.2 - q.1))| →
      2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
    intro h; simp only [abs_eq_max_neg] at h ⊢; omega
  apply huv
  simp only [ReturnLaneUV, U_tile_def, D_lane_def, H_right, H_left] at hp hq
  simp only [abs_eq_max_neg]
  rcases hp with (hp | hp | hp | hp) | (hp | hp | hp | hp | hp) <;>
    rcases hq with (hq | hq | hq | hq) | (hq | hq | hq | hq | hq) <;>
    omega

/-- Every point of `ReturnLaneUV M L i j` stays strictly outside the forward circuit mirror box
`[10, U_tile * L - 10] × [-120, D_lane * (M - 1) + 120]` (`L∞ ≥ 2` gap) and inside the global
stadium bounding box `[-48 * M - 16, U_tile * L + 48 * M + 16] × [-120, 512 * M + 160]`. -/
theorem returnLaneUV_bounds {M L i j : ℕ} (hi : i < M) (hL : 1 ≤ L) (hj : j < T_return M L)
    {p : ℤ × ℤ} (hp : ReturnLaneUV M L i j p) :
    (p.1 + p.2 ≤ 4 ∨ U_tile * L - 4 ≤ p.1 + p.2 ∨ D_lane * (M - 1 : ℤ) + 128 ≤ p.2 - p.1) ∧
    (-48 * (M : ℤ) - 16 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ U_tile * L + 48 * (M : ℤ) + 16 ∧
     -120 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 512 * (M : ℤ) + 160) := by
  simp only [ReturnLaneUV, T_return, U_tile_def, D_lane_def, H_right, H_left] at hp hj ⊢
  rcases hp with (hp | hp | hp | hp) | (hp | hp | hp | hp | hp) <;> omega

/-- Every static mirror cell of `returnMirrors M L` stays strictly outside the forward circuit
`[0, U_tile * L + 2] × [-120, D_lane * (M - 1) + 120]` (`u ≤ -32` or `u ≥ U_tile * L + 40`). -/
theorem returnMirrors_outside_forward (M L : ℕ) {p : ℤ × ℤ}
    (hp : mirrorsConfig (returnMirrors M L) p = true) :
    (p.1 + p.2 ≤ -32 ∨ U_tile * L + 40 ≤ p.1 + p.2) ∧
    (-48 * (M : ℤ) - 16 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ U_tile * L + 48 * (M : ℤ) + 16 ∧
     -120 ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 512 * (M : ℤ) + 160) := by
  rcases mirrorsConfig_mem_exists _ p hp with ⟨m, hm, hpm⟩
  simp only [returnMirrors, List.mem_flatMap, List.mem_range] at hm
  rcases hm with ⟨i, hi, hmi⟩
  simp only [returnLaneMirrors, List.mem_cons, List.not_mem_nil, or_false] at hmi
  simp only [mirror_toConfig_iff] at hpm
  rcases hmi with rfl | rfl | rfl | rfl <;>
    (simp only [sigSE_uv_def, U_tile_def, D_lane_def, H_right, H_left] at hpm ⊢; omega)

/-- Multi-lane return loop theorem: all `M` lanes return in parallel in `T_return M L` steps. -/
theorem returnMirrors_spec (M L : ℕ) (hL : 1 ≤ L) (st : List Bool) :
    (∀ t, bbmRun t (mirrorsConfig (returnMirrors M L)) = mirrorsConfig (returnMirrors M L)) ∧
    bbmRun (T_return M L)
      (bbmUnion (mirrorsConfig (returnMirrors M L)) (laneSignals M (U_tile * L) st)) =
      bbmUnion (mirrorsConfig (returnMirrors M L)) (laneSignals M 0 st) ∧
    ∀ j < T_return M L, ∀ p,
      bbmRun j (bbmUnion (mirrorsConfig (returnMirrors M L)) (laneSignals M (U_tile * L) st)) p =
        true →
      ∃ i < M, ReturnLaneUV M L i j p := by
  suffices hpref : ∀ k ≤ M,
      let mk := (List.range k).flatMap (returnLaneMirrors M L)
      (∀ t, bbmRun t (mirrorsConfig mk) = mirrorsConfig mk) ∧
      bbmRun (T_return M L) (bbmUnion (mirrorsConfig mk) (rangeSignals (U_tile * L) st 0 k)) =
        bbmUnion (mirrorsConfig mk) (rangeSignals 0 st 0 k) ∧
      ∀ j < T_return M L, ∀ p,
        bbmRun j (bbmUnion (mirrorsConfig mk) (rangeSignals (U_tile * L) st 0 k)) p = true →
        ∃ i < k, ReturnLaneUV M L i j p by
    simpa [returnMirrors, laneSignals_def] using hpref M (le_refl M)
  intro k hk
  induction k with
  | zero =>
    dsimp only
    have hm : mirrorsConfig [] = bbmEmpty := rfl
    simp only [List.range_zero, List.flatMap_nil, rangeSignals_zero,
      bbmUnion_empty_right, hm]
    exact ⟨fun t => bbmRun_empty t, bbmRun_empty _, fun j _ p hp => by
      rw [bbmRun_empty j] at hp; simp [bbmEmpty_apply] at hp⟩
  | succ k ih =>
    have hprev := ih (by omega)
    have hcur := returnLane_spec M L k (by omega) (st.getD k false)
    dsimp only at hprev ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    set m1 := (List.range k).flatMap (returnLaneMirrors M L)
    set m2 := returnLaneMirrors M L k
    have hsig_in : rangeSignals (U_tile * L) st 0 (k + 1) =
        bbmUnion (rangeSignals (U_tile * L) st 0 k)
          (optSig (st.getD k false) (sigSE_uv (U_tile * L) (D_lane * k))) := by
      rw [rangeSignals_add]; simp [rangeSignals_zero, rangeSignals_succ]
    have hsig_out : rangeSignals 0 st 0 (k + 1) =
        bbmUnion (rangeSignals 0 st 0 k)
          (optSig (st.getD k false) (sigSE_uv 0 (D_lane * k))) := by
      rw [rangeSignals_add]; simp [rangeSignals_zero, rangeSignals_succ]
    have hm1_uv : ∀ p, mirrorsConfig m1 p = true → ∃ i < k, ReturnLaneUV M L i 0 p := by
      intro p hp
      rcases mirrorsConfig_mem_exists m1 p hp with ⟨m, hm, hpm⟩
      simp only [m1, List.mem_flatMap, List.mem_range] at hm
      rcases hm with ⟨i, hi, hmi⟩
      have h0 := (returnLane_spec M L i (by omega) false).2.2 0 (by unfold T_return; omega) p
      rw [optSig_false, bbmUnion_empty_right, bbmRun_def, bbmRunFrom_zero] at h0
      exact ⟨i, hi, h0 ((mirrorsConfig_mem_iff _ p).mpr ⟨m, hmi, hpm⟩)⟩
    have hm2_uv : ∀ p, mirrorsConfig m2 p = true → ReturnLaneUV M L k 0 p := by
      intro p hp
      have h0 := (returnLane_spec M L k (by omega) false).2.2 0 (by unfold T_return; omega) p
      rw [optSig_false, bbmUnion_empty_right, bbmRun_def, bbmRunFrom_zero] at h0
      exact h0 hp
    have hm_sep : BlockSep (mirrorsConfig m1) (mirrorsConfig m2) := by
      intro p q hp hq
      rcases hm1_uv p hp with ⟨i, hi, hpi⟩
      exact returnLaneUV_sep hi (by omega) hpi (hm2_uv q hq)
    have hsep : ∀ j < T_return M L,
        BlockSep (bbmRun j (bbmUnion (mirrorsConfig m1) (rangeSignals (U_tile * L) st 0 k)))
          (bbmRun j (bbmUnion (mirrorsConfig m2)
            (optSig (st.getD k false) (sigSE_uv (U_tile * L) (D_lane * k))))) := by
      intro j hj p q hp hq
      rcases hprev.2.2 j hj p hp with ⟨i, hi, hpi⟩
      exact returnLaneUV_sep hi (by omega) hpi (hcur.2.2 j hj q hq)
    have hrearr_in : bbmUnion (mirrorsConfig (m1 ++ m2)) (rangeSignals (U_tile * L) st 0 (k + 1)) =
        bbmUnion (bbmUnion (mirrorsConfig m1) (rangeSignals (U_tile * L) st 0 k))
          (bbmUnion (mirrorsConfig m2)
            (optSig (st.getD k false) (sigSE_uv (U_tile * L) (D_lane * k)))) := by
      rw [mirrorsConfig_append, hsig_in]; funext p
      simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    have hrearr_out : bbmUnion (mirrorsConfig (m1 ++ m2)) (rangeSignals 0 st 0 (k + 1)) =
        bbmUnion (bbmUnion (mirrorsConfig m1) (rangeSignals 0 st 0 k))
          (bbmUnion (mirrorsConfig m2)
            (optSig (st.getD k false) (sigSE_uv 0 (D_lane * k)))) := by
      rw [mirrorsConfig_append, hsig_out]; funext p
      simp [bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    refine ⟨fun t => bbmRun_mirrors_append_fixed t hprev.1 hcur.1 hm_sep, ?_, fun j hj p hp => ?_⟩
    · rw [hrearr_in, hrearr_out, bbmRun_union_of_sep (T_return M L) _ _ hsep,
        hprev.2.1, hcur.2.1]
    · rw [hrearr_in, bbmRun_union_of_sep j _ _ (fun l hl => hsep l (lt_trans hl hj)),
        bbmUnion_def, Bool.or_eq_true] at hp
      rcases hp with h1 | h2
      · rcases hprev.2.2 j hj p h1 with ⟨i, hi, hpi⟩
        exact ⟨i, by omega, hpi⟩
      · exact ⟨k, by omega, hcur.2.2 j hj p h2⟩

/-! ### Complete Stadium Loop Theorem (`stadium_loop_spec`) -/

/-- All static mirrors of the closed `M`-lane BBM stadium implementing layer sequence `ls`. -/
@[expose] def stadiumMirrors (M : ℕ) (ls : List BBMLayer) : List Mirror :=
  circuitMirrors M 0 ls ++ returnMirrors M ls.length

/-- Full stadium BBM configuration for layer sequence `ls` and lane state `st` at `u = 0`. -/
@[expose] def stadiumConfig (M : ℕ) (ls : List BBMLayer) (st : List Bool) : BBMConfig :=
  bbmUnion (mirrorsConfig (stadiumMirrors M ls)) (laneSignals M 0 st)

/-- **Full Stadium Revolution Theorem**: for any valid layer sequence `ls` (`ls.length ≥ 1`) on
`M ≥ 1` lanes, one revolution of `T_loop M ls.length` BBM steps evolves `stadiumConfig M ls st`
into `stadiumConfig M ls (evalLayers M ls st)` while staying strictly inside the diagonal box
`[-48*M - 16, 1024*L + 48*M + 16] × [-120, 512*M + 160]`. -/
theorem stadium_loop_spec (M : ℕ) (hM : 1 ≤ M) (ls : List BBMLayer) (hL : 1 ≤ ls.length)
    (st : List Bool) (hv : layersValid M ls st) :
    bbmRun (T_loop M ls.length) (stadiumConfig M ls st) =
      stadiumConfig M ls (evalLayers M ls st) ∧
    ∀ j < T_loop M ls.length,
      InUVBox (-48 * (M : ℤ) - 16) (U_tile * ls.length + 48 * (M : ℤ) + 16)
        (-120) (512 * (M : ℤ) + 160)
        (bbmRun j (stadiumConfig M ls st)) := by
  have hfwd := circuit_forward_spec M 0 ls st hv
  have hret := returnMirrors_spec M ls.length hL (evalLayers M ls st)
  set mC := circuitMirrors M 0 ls
  set mR := returnMirrors M ls.length
  set L := ls.length
  simp only [Int.mul_zero, Int.zero_add] at hfwd
  -- Stage 1: forward circuit (`L * T_tile` steps), while `mR` stays fixed outside `[0, U_tile*L+2]`
  have hsep1 : ∀ j < L * T_tile,
      BlockSep (bbmRun j (bbmUnion (mirrorsConfig mC) (laneSignals M 0 st)))
        (bbmRun j (mirrorsConfig mR)) := by
    intro j hj p q hp hq
    rw [hret.1 j] at hq
    have hp' := hfwd.2.2.2 j hj p hp
    have hq' := (returnMirrors_outside_forward M L hq).1
    simp only [abs_eq_max_neg]
    rcases hq' with hqL | hqR <;> omega
  have hrearr1 : stadiumConfig M ls st =
      bbmUnion (bbmUnion (mirrorsConfig mC) (laneSignals M 0 st)) (mirrorsConfig mR) := by
    unfold stadiumConfig stadiumMirrors; rw [mirrorsConfig_append]; funext p
    simp [mC, mR, bbmUnion_def, Bool.or_assoc, Bool.or_comm]
  have hmid : bbmRun (L * T_tile) (stadiumConfig M ls st) =
      bbmUnion (mirrorsConfig mC)
        (bbmUnion (mirrorsConfig mR) (laneSignals M (U_tile * L) (evalLayers M ls st))) := by
    rw [hrearr1, bbmRun_union_of_sep (L * T_tile) _ _ hsep1, hret.1 (L * T_tile), hfwd.2.2.1]
    funext p; simp [mC, mR, bbmUnion_def, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  -- Stage 2: return loop (`T_return M L` steps), while `mC` stays fixed in `[10, U_tile*L-10]`
  have hsep2 : ∀ j < T_return M L,
      BlockSep (bbmRun j (mirrorsConfig mC))
        (bbmRun j (bbmUnion (mirrorsConfig mR)
          (laneSignals M (U_tile * L) (evalLayers M ls st)))) := by
    intro j hj p q hp hq
    rw [hfwd.1 j] at hp
    have hp' := hfwd.2.1 p hp
    rcases hret.2.2 j hj q hq with ⟨i, hi, hqi⟩
    have hq' := (returnLaneUV_bounds hi hL hj hqi).1
    simp only [abs_eq_max_neg]
    rcases hq' with h1 | h2 | h3 <;> omega
  have hend : bbmRun (T_return M L)
      (bbmUnion (mirrorsConfig mC)
        (bbmUnion (mirrorsConfig mR) (laneSignals M (U_tile * L) (evalLayers M ls st)))) =
      stadiumConfig M ls (evalLayers M ls st) := by
    rw [bbmRun_union_of_sep (T_return M L) _ _ hsep2, hfwd.1 (T_return M L), hret.2.1]
    unfold stadiumConfig stadiumMirrors; rw [mirrorsConfig_append]; funext p
    simp [mC, mR, bbmUnion_def, Bool.or_assoc]
  have hLT_even : (L * T_tile) % 2 = 0 := by simp only [T_tile_def]; omega
  refine ⟨by unfold T_loop; rw [bbmRun_add_even _ _ hLT_even, hmid, hend], fun j hj => ?_⟩
  by_cases hlt : j < L * T_tile
  · rw [hrearr1, bbmRun_union_of_sep j _ _ (fun r hr => hsep1 r (lt_trans hr hlt)), hret.1 j]
    refine inUVBox_union ?_ (fun p hp => (returnMirrors_outside_forward M L hp).2)
    exact inUVBox_mono (hfwd.2.2.2 j hlt) (by omega) (by omega) (le_refl _)
      (by simp [D_lane_def]; omega)
  · have hrew : j = L * T_tile + (j - L * T_tile) := by omega
    rw [hrew, bbmRun_add_even _ _ hLT_even, hmid,
      bbmRun_union_of_sep (j - L * T_tile) _ _
        (fun r hr => hsep2 r (by unfold T_loop at hj; omega)),
      hfwd.1 (j - L * T_tile)]
    refine inUVBox_union ?_ (fun p hp => ?_)
    · exact inUVBox_mono hfwd.2.1 (by omega) (by omega) (le_refl _) (by simp [D_lane_def]; omega)
    · rcases hret.2.2 (j - L * T_tile) (by unfold T_loop at hj; omega) p hp with ⟨i, hi, hpi⟩
      exact (returnLaneUV_bounds hi hL (by unfold T_loop at hj; omega) hpi).2

/-- Multi-iteration stadium theorem: `n` iterations of `evalLayers M ls` correspond to
`n * T_loop M ls.length` BBM steps and stay confined inside the same stadium box at EVERY step! -/
theorem stadium_loop_iter (M : ℕ) (hM : 1 ≤ M) (ls : List BBMLayer) (hL : 1 ≤ ls.length)
    (st : List Bool) (n : ℕ)
    (hinv : ∀ k, layersValid M ls ((evalLayers M ls)^[k] st)) :
    bbmRun (n * T_loop M ls.length) (stadiumConfig M ls st) =
      stadiumConfig M ls ((evalLayers M ls)^[n] st) ∧
    ∀ j < n * T_loop M ls.length,
      InUVBox (-48 * (M : ℤ) - 16) (U_tile * ls.length + 48 * (M : ℤ) + 16)
        (-120) (512 * (M : ℤ) + 160)
        (bbmRun j (stadiumConfig M ls st)) := by
  induction n with
  | zero => exact ⟨by simp [bbmRun_def, bbmRunFrom_zero], fun j hj => by omega⟩
  | succ n ih =>
    have hstep := stadium_loop_spec M hM ls hL ((evalLayers M ls)^[n] st) (hinv n)
    have hmul : (n + 1) * T_loop M ls.length = n * T_loop M ls.length + T_loop M ls.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have heven : (n * T_loop M ls.length) % 2 = 0 := by
      rw [Nat.mul_mod, T_loop_even]; simp
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hmul, bbmRun_add_even _ _ heven, ih.1, hstep.1, Function.iterate_succ_apply']
    · by_cases hlt : j < n * T_loop M ls.length
      · exact ih.2 j hlt
      · have hrew : j = n * T_loop M ls.length + (j - n * T_loop M ls.length) := by omega
        rw [hrew, bbmRun_add_even _ _ heven, ih.1]
        exact hstep.2 (j - n * T_loop M ls.length) (by omega)

theorem H_right_def (M : ℕ) : H_right M = 128 * M + 64 := rfl

theorem H_left_def (M : ℕ) : H_left M = 128 * M + 66 := rfl

theorem T_return_def (M L : ℕ) : T_return M L = 512 * L + 304 * M + 202 := rfl

theorem T_loop_def (M L : ℕ) : T_loop M L = L * T_tile + T_return M L := rfl

theorem returnLaneMirrors_def (M L i : ℕ) :
    returnLaneMirrors M L i =
      let uR : ℤ := U_tile * L + 48 * (i + 1 : ℕ)
      let uL : ℤ := -48 * ((M - i : ℕ) : ℤ)
      let v0 : ℤ := D_lane * i
      let vR : ℤ := v0 + 2 * (H_right M : ℤ) + 10
      let s1 := sigSE_uv uR v0
      let s2 := Sig.mk .SW (s1.x - 1 - (H_right M : ℤ)) (s1.y + 4 + (H_right M : ℤ))
      let s3 := Sig.mk .NW ((uL - vR) / 2) ((uL + vR) / 2)
      let s4 := Sig.mk .NE (s3.x - 1 + (H_left M : ℤ)) (s3.y - 4 - (H_left M : ℤ))
      [ ⟨s1.x + 3, s1.y, 2, 4⟩,
        ⟨s2.x - 4, s2.y + 4, 4, 2⟩,
        ⟨s3.x - 5, s3.y - 4, 2, 4⟩,
        ⟨s4.x, s4.y - 4, 4, 2⟩ ] := rfl

theorem returnMirrors_def (M L : ℕ) :
    returnMirrors M L = (List.range M).flatMap (returnLaneMirrors M L) := rfl

theorem stadiumMirrors_def (M : ℕ) (ls : List BBMLayer) :
    stadiumMirrors M ls = circuitMirrors M 0 ls ++ returnMirrors M ls.length := rfl

theorem stadiumConfig_def (M : ℕ) (ls : List BBMLayer) (st : List Bool) :
    stadiumConfig M ls st = bbmUnion (mirrorsConfig (stadiumMirrors M ls)) (laneSignals M 0 st) :=
  rfl

end Papers.arxiv_2112_11607
