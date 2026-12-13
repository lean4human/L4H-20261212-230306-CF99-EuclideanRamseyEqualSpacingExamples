import Target


private def ramseyLiftCover (p q cap : ℝ) (count : ℕ) : Prop :=
  ∀ β x : ℝ, ∃ k : Fin count, ∃ z : ℤ,
    x < -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ∧
    -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ≤ x + cap

private theorem ramseyNorm_sq {n : ℕ} (a d : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖a + k • d‖^2 =
      ‖d‖^2 * (k : ℝ)^2 + (2 * inner ℝ a d) * (k : ℝ) + ‖a‖^2 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  ring

private def ramseyPeriodicRed (p s t : ℝ) : Prop :=
  ∃ n : ℤ, 0 ≤ t - (n : ℝ)*p ∧ t - (n : ℝ)*p < s

private theorem ramseyPeriodicRed_of_lift {p s t : ℝ} {n : ℤ}
    (hlo : 0 ≤ t - (n : ℝ)*p) (hhi : t - (n : ℝ)*p < s) :
    ramseyPeriodicRed p s t := ⟨n,hlo,hhi⟩

private theorem ramseyPeriodicRed_false {p s t : ℝ} (hp : 0 < p)
    {n : ℤ} (hlo : s ≤ t - (n : ℝ)*p) (hhi : t - (n : ℝ)*p < p) :
    ¬ ramseyPeriodicRed p s t := by
  rintro ⟨m, hm₁, hm₂⟩
  rcases le_or_gt m n with hmn | hnm
  · have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hh := mul_le_mul_of_nonneg_right h hp.le
    linarith
  · have h : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    have hh := mul_le_mul_of_nonneg_right h hp.le
    linarith

private theorem ramseyEqualSpacing_of_liftCover {p q s : ℝ} (hp : 0 < p)
    {red blue : ℕ} (hred : ramseyLiftCover p q (p-s) red)
    (hblue : ramseyLiftCover p q s blue) : euclideanRamseyAvoidance red blue 1 := by
  classical
  intro n _
  let color : EuclideanSpace ℝ (Fin n) → Bool := fun v => decide (ramseyPeriodicRed p s (q*‖v‖^2))
  refine ⟨color, ?_, ?_⟩
  · intro a d hd
    let β : ℝ := q * (2 * inner ℝ a d)
    let γ : ℝ := q * ‖a‖^2
    obtain ⟨k,z,hlo,hhi⟩ := hred β (γ-p)
    refine ⟨k, ?_⟩
    dsimp only [color]
    apply decide_eq_false
    apply ramseyPeriodicRed_false hp (n := z)
    · rw [ramseyNorm_sq, hd]
      dsimp only [β,γ] at hhi
      nlinarith
    · rw [ramseyNorm_sq, hd]
      dsimp only [β,γ] at hlo
      nlinarith
  · intro a d hd
    let β : ℝ := q * (2 * inner ℝ a d)
    let γ : ℝ := q * ‖a‖^2
    obtain ⟨k,z,hlo,hhi⟩ := hblue β (γ-s)
    refine ⟨k, ?_⟩
    dsimp only [color]
    apply decide_eq_true
    apply ramseyPeriodicRed_of_lift (n := z)
    · rw [ramseyNorm_sq, hd]
      dsimp only [β,γ] at hhi
      nlinarith
    · rw [ramseyNorm_sq, hd]
      dsimp only [β,γ] at hlo
      nlinarith


private def ramseyLiftValue {count : ℕ} (p q β : ℝ) (a : Fin count × ℤ) : ℝ :=
  -q * (a.1.val : ℝ)^2 - β * a.1.val + (a.2 : ℝ) * p

private theorem ramseyLift_pathHit {count : ℕ} (f : Fin count × ℤ → ℝ) (cap x : ℝ)
    (start : Fin count × ℤ) (path : List (Fin count × ℤ))
    (hPath : (start :: path).IsChain (fun a b => f b - f a ≤ cap))
    (hStart : f start ≤ x) (hLast : x < f ((start :: path).getLast (by simp))) :
    ∃ a ∈ start :: path, x < f a ∧ f a ≤ x+cap := by
  induction path generalizing start with
  | nil => simp at hLast; linarith
  | cons next rest ih =>
    rw [List.isChain_cons_cons] at hPath
    by_cases hNext : x < f next
    · exact ⟨next, by simp, hNext, by linarith [hPath.1]⟩
    · have hLast' : x < f ((next :: rest).getLast (by simp)) := by simpa using hLast
      obtain ⟨a, ha, ha₁, ha₂⟩ := ih next hPath.2 (le_of_not_gt hNext) hLast'
      exact ⟨a, List.mem_cons_of_mem _ ha, ha₁, ha₂⟩

private theorem ramseyLift_gap_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (a b : Fin count × ℤ)
    (hL : ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap)
    (hU : ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap) :
    ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap := by
  let s : ℝ := (a.1.val : ℝ) - b.1.val
  have h_affine (z : ℝ) :
      ramseyLiftValue p q β b - ramseyLiftValue p q β a =
      ramseyLiftValue p q z b - ramseyLiftValue p q z a + (β-z)*s := by
    unfold ramseyLiftValue s
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [h_affine u]
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) hs
    linarith
  · rw [h_affine l]
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) hs.le
    linarith

private theorem ramseyLift_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (path : List (Fin count × ℤ))
    (hL : path.IsChain (fun a b => ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap))
    (hU : path.IsChain (fun a b => ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap)) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap) := by
  induction path with
  | nil => simp
  | cons a path ih =>
    cases path with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hL hU ⊢
      exact ⟨ramseyLift_gap_between hlo hhi a b hL.1 hU.1, ih hL.2 hU.2⟩


private structure RamseyCell (count : ℕ) where
  upper : ℚ
  interior : List (Fin count × ℤ)

private def ramseyCellPath {count : ℕ} (zero : Fin count) (c : RamseyCell count) :
    List (Fin count × ℤ) := (zero,0) :: (c.interior ++ [(zero,1)])

private def ramseyRatLift {count : ℕ} (p q β : ℚ) (a : Fin count × ℤ) : ℚ :=
  -q * (a.1.val : ℚ)^2 - β * a.1.val + (a.2 : ℚ) * p

private def ramseyEdgeCheck {count : ℕ} (p q cap β : ℚ) :
    List (Fin count × ℤ) → Bool
  | a :: b :: xs =>
    decide (ramseyRatLift p q β b - ramseyRatLift p q β a ≤ cap) &&
      ramseyEdgeCheck p q cap β (b :: xs)
  | _ => true

private theorem ramseyEdgeCheck_sound {count : ℕ} {p q cap β : ℚ}
    {path : List (Fin count × ℤ)} (h : ramseyEdgeCheck p q cap β path = true) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction path with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons]
      simp only [ramseyEdgeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have hgap := h.1
      have hcast : ((ramseyRatLift p q β b - ramseyRatLift p q β a : ℚ) : ℝ) ≤
          (cap : ℝ) := by exact_mod_cast hgap
      refine ⟨?_, ih h.2⟩
      simpa only [ramseyRatLift, ramseyLiftValue, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_add] using hcast

private def ramseyCellCheck {count : ℕ} (p q cap upper : ℚ) (zero : Fin count) :
    ℚ → List (RamseyCell count) → Bool
  | lower, [] => decide (lower = upper)
  | lower, c :: cs =>
    ramseyEdgeCheck p q cap lower (ramseyCellPath zero c) &&
      ramseyEdgeCheck p q cap c.upper (ramseyCellPath zero c) &&
      ramseyCellCheck p q cap upper zero c.upper cs

private theorem ramseyCellCheck_append {count : ℕ} {p q cap lower middle upper : ℚ}
    {zero : Fin count} {left right : List (RamseyCell count)}
    (hL : ramseyCellCheck p q cap middle zero lower left = true)
    (hR : ramseyCellCheck p q cap upper zero middle right = true) :
    ramseyCellCheck p q cap upper zero lower (left ++ right) = true := by
  induction left generalizing lower with
  | nil =>
    have h : lower = middle := by simpa [ramseyCellCheck] using hL
    subst lower
    exact hR
  | cons c cs ih =>
    simp only [List.cons_append, ramseyCellCheck, Bool.and_eq_true] at hL ⊢
    exact ⟨hL.1, ih hL.2⟩

private theorem ramseyCellAt {count : ℕ} {p q cap lower : ℚ} (zero : Fin count)
    {cs : List (RamseyCell count)} (hc : ramseyCellCheck p q cap p zero lower cs = true)
    {β : ℝ} (hblo : (lower : ℝ) ≤ β) (hbhi : β < (p : ℝ)) :
    ∃ c : RamseyCell count,
      (ramseyCellPath zero c).IsChain
        (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction cs generalizing lower with
  | nil =>
    have he : lower = p := by simpa [ramseyCellCheck] using hc
    subst lower
    exact (not_lt_of_ge hblo hbhi).elim
  | cons c cs ih =>
    simp only [ramseyCellCheck, Bool.and_eq_true] at hc
    by_cases h : β ≤ (c.upper : ℝ)
    · refine ⟨c, ramseyLift_between hblo h _ ?_ ?_⟩
      · exact ramseyEdgeCheck_sound hc.1.1
      · exact ramseyEdgeCheck_sound hc.1.2
    · exact ih hc.2 (le_of_not_ge h)

private theorem ramseyLiftCover_of_cells {count : ℕ} {p q cap : ℚ} (hp : (0:ℚ) < p)
    (zero : Fin count) (hz : zero.val = 0) {cs : List (RamseyCell count)}
    (hcert : ramseyCellCheck p q cap p zero 0 cs = true) :
    ramseyLiftCover p q cap count := by
  intro β x
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let v : ℤ := ⌊β / (p : ℝ)⌋
  let b : ℝ := β - (v : ℝ)*p
  let w : ℤ := ⌊x / (p : ℝ)⌋
  let r : ℝ := x - (w : ℝ)*p
  have hb₀ : (0 : ℝ) ≤ b := Int.sub_floor_div_mul_nonneg _ hpR
  have hbp : b < p := Int.sub_floor_div_mul_lt _ hpR
  have hr₀ : (0 : ℝ) ≤ r := Int.sub_floor_div_mul_nonneg _ hpR
  have hrp : r < p := Int.sub_floor_div_mul_lt _ hpR
  obtain ⟨cell,hcell⟩ := ramseyCellAt zero hcert (by simpa using hb₀) hbp
  have hlo : ramseyLiftValue p q b (zero, 0) ≤ r := by
    simpa [ramseyLiftValue, hz] using hr₀
  have hhi : r < ramseyLiftValue p q b
      (((zero,0) :: (cell.interior ++ [(zero,1)])).getLast (by simp)) := by
    simpa [ramseyLiftValue, hz] using hrp
  obtain ⟨⟨k,z⟩,_,h₁,h₂⟩ :=
    ramseyLift_pathHit (ramseyLiftValue p q b) cap r (zero,0) _ hcell hlo hhi
  refine ⟨k,z+v*(k.val : ℤ)+w, ?_, ?_⟩
  · dsimp [ramseyLiftValue, r, b] at h₁
    push_cast
    nlinarith
  · dsimp [ramseyLiftValue, r, b] at h₂
    push_cast
    nlinarith


private def ramseyCells3Part0 : List (RamseyCell 3) := [
  ⟨(1/2), [(⟨2, by decide⟩,1), (⟨1, by decide⟩,1)]⟩,
  ⟨8, [(⟨1, by decide⟩,1), (⟨2, by decide⟩,2)]⟩,
  ⟨15, [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨22, [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3)]⟩,
  ⟨29, [(⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells3Part0_checked :
    ramseyCellCheck 29 7 22 29 (⟨0, by decide⟩ : Fin 3) 0
      ramseyCells3Part0 = true := by decide +kernel

private theorem ramseyCover3 : ramseyLiftCover 29 7 22 3 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 3) rfl ramseyCells3Part0_checked

private def ramseyCells20Part0 : List (RamseyCell 20) := [
  ⟨(1/17), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨1, by decide⟩,1), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨3, by decide⟩,3), (⟨19, by decide⟩,88), (⟨10, by decide⟩,25), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/16), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨1, by decide⟩,1), (⟨11, by decide⟩,30), (⟨3, by decide⟩,3), (⟨19, by decide⟩,88), (⟨10, by decide⟩,25), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/10), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨1, by decide⟩,1), (⟨11, by decide⟩,30), (⟨19, by decide⟩,88), (⟨3, by decide⟩,3), (⟨10, by decide⟩,25), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/9), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨1, by decide⟩,1), (⟨19, by decide⟩,88), (⟨3, by decide⟩,3), (⟨10, by decide⟩,25), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/7), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨16, by decide⟩,62), (⟨7, by decide⟩,12), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨1, by decide⟩,1), (⟨19, by decide⟩,88), (⟨3, by decide⟩,3), (⟨10, by decide⟩,25), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/6), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,4), (⟨16, by decide⟩,62), (⟨7, by decide⟩,12), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨1, by decide⟩,1), (⟨19, by decide⟩,88), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/5), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨4, by decide⟩,4), (⟨13, by decide⟩,41), (⟨7, by decide⟩,12), (⟨17, by decide⟩,70), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨19, by decide⟩,88), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(2/9), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨4, by decide⟩,4), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨19, by decide⟩,88), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(3/13), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨4, by decide⟩,4), (⟨17, by decide⟩,70), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨19, by decide⟩,88), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(1/4), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨13, by decide⟩,41), (⟨17, by decide⟩,70), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨11, by decide⟩,30), (⟨19, by decide⟩,88), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩
]
private theorem ramseyCells20Part0_checked :
    ramseyCellCheck 29 7 7 (1/4) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0 = true := by decide +kernel

private def ramseyCells20Part1 : List (RamseyCell 20) := [
  ⟨(1/3), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨17, by decide⟩,70), (⟨13, by decide⟩,41), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(5/14), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨17, by decide⟩,70), (⟨13, by decide⟩,41), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(3/8), [(⟨16, by decide⟩,62), (⟨2, by decide⟩,1), (⟨17, by decide⟩,70), (⟨13, by decide⟩,41), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(2/5), [(⟨2, by decide⟩,1), (⟨17, by decide⟩,70), (⟨13, by decide⟩,41), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63)]⟩,
  ⟨(7/17), [(⟨17, by decide⟩,70), (⟨2, by decide⟩,1), (⟨13, by decide⟩,41), (⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63)]⟩,
  ⟨(5/11), [(⟨2, by decide⟩,1), (⟨13, by decide⟩,41), (⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71)]⟩,
  ⟨(6/13), [(⟨13, by decide⟩,41), (⟨2, by decide⟩,1), (⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71)]⟩,
  ⟨(1/2), [(⟨2, by decide⟩,1), (⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42)]⟩,
  ⟨(4/7), [(⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42), (⟨2, by decide⟩,2)]⟩,
  ⟨(7/12), [(⟨12, by decide⟩,35), (⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨8, by decide⟩,16), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42), (⟨2, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part1_checked :
    ramseyCellCheck 29 7 7 (7/12) (⟨0, by decide⟩ : Fin 20) (1/4)
      ramseyCells20Part1 = true := by decide +kernel

private def ramseyCells20Part2 : List (RamseyCell 20) := [
  ⟨(3/5), [(⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨8, by decide⟩,16), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42), (⟨2, by decide⟩,2), (⟨12, by decide⟩,36)]⟩,
  ⟨(7/11), [(⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨8, by decide⟩,16), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2)]⟩,
  ⟨(2/3), [(⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨8, by decide⟩,16), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨5, by decide⟩,7), (⟨17, by decide⟩,71), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2)]⟩,
  ⟨(7/10), [(⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2)]⟩,
  ⟨(5/7), [(⟨7, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨8, by decide⟩,16), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2)]⟩,
  ⟨(3/4), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨8, by decide⟩,16), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2), (⟨7, by decide⟩,13)]⟩,
  ⟨(4/5), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨2, by decide⟩,2), (⟨7, by decide⟩,13)]⟩,
  ⟨(9/11), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(11/13), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(6/7), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨16, by decide⟩,63), (⟨3, by decide⟩,3), (⟨17, by decide⟩,71), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part2_checked :
    ramseyCellCheck 29 7 7 (6/7) (⟨0, by decide⟩ : Fin 20) (7/12)
      ramseyCells20Part2 = true := by decide +kernel

private def ramseyCells20Part3 : List (RamseyCell 20) := [
  ⟨(13/15), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨1, by decide⟩,1), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(7/8), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨1, by decide⟩,1), (⟨17, by decide⟩,71), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨1, [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨17, by decide⟩,71), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨13, by decide⟩,42), (⟨5, by decide⟩,7), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(13/12), [(⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨18, by decide⟩,79), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,42), (⟨5, by decide⟩,7), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(11/10), [(⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨18, by decide⟩,79), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨3, by decide⟩,3), (⟨13, by decide⟩,42), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(10/9), [(⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨18, by decide⟩,79), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(8/7), [(⟨6, by decide⟩,9), (⟨18, by decide⟩,79), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨12, by decide⟩,36), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(7/6), [(⟨6, by decide⟩,9), (⟨18, by decide⟩,79), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(6/5), [(⟨18, by decide⟩,79), (⟨6, by decide⟩,9), (⟨15, by decide⟩,55), (⟨9, by decide⟩,20), (⟨19, by decide⟩,88), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(11/9), [(⟨18, by decide⟩,79), (⟨6, by decide⟩,9), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩
]
private theorem ramseyCells20Part3_checked :
    ramseyCellCheck 29 7 7 (11/9) (⟨0, by decide⟩ : Fin 20) (6/7)
      ramseyCells20Part3 = true := by decide +kernel

private def ramseyCells20Part4 : List (RamseyCell 20) := [
  ⟨(16/13), [(⟨18, by decide⟩,79), (⟨15, by decide⟩,55), (⟨6, by decide⟩,9), (⟨19, by decide⟩,88), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(5/4), [(⟨18, by decide⟩,79), (⟨15, by decide⟩,55), (⟨19, by decide⟩,88), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(14/11), [(⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨15, by decide⟩,55), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,36), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(23/18), [(⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨15, by decide⟩,55), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨12, by decide⟩,36), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5)]⟩,
  ⟨(25/19), [(⟨19, by decide⟩,88), (⟨15, by decide⟩,55), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨12, by decide⟩,36), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨18, by decide⟩,80)]⟩,
  ⟨(4/3), [(⟨15, by decide⟩,55), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨3, by decide⟩,3), (⟨12, by decide⟩,36), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89)]⟩,
  ⟨(19/14), [(⟨9, by decide⟩,20), (⟨6, by decide⟩,9), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56)]⟩,
  ⟨(11/8), [(⟨9, by decide⟩,20), (⟨6, by decide⟩,9), (⟨14, by decide⟩,48), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2), (⟨18, by decide⟩,80), (⟨4, by decide⟩,5), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56)]⟩,
  ⟨(7/5), [(⟨9, by decide⟩,20), (⟨14, by decide⟩,48), (⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56)]⟩,
  ⟨(24/17), [(⟨14, by decide⟩,48), (⟨9, by decide⟩,20), (⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨2, by decide⟩,2), (⟨19, by decide⟩,89), (⟨4, by decide⟩,5), (⟨15, by decide⟩,56)]⟩
]
private theorem ramseyCells20Part4_checked :
    ramseyCellCheck 29 7 7 (24/17) (⟨0, by decide⟩ : Fin 20) (11/9)
      ramseyCells20Part4 = true := by decide +kernel

private def ramseyCells20Part5 : List (RamseyCell 20) := [
  ⟨(10/7), [(⟨14, by decide⟩,48), (⟨9, by decide⟩,20), (⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨15, by decide⟩,56)]⟩,
  ⟨(13/9), [(⟨9, by decide⟩,20), (⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49)]⟩,
  ⟨(16/11), [(⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21)]⟩,
  ⟨(19/13), [(⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨2, by decide⟩,2), (⟨15, by decide⟩,56), (⟨4, by decide⟩,5), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21)]⟩,
  ⟨(3/2), [(⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21)]⟩,
  ⟨(11/7), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩,
  ⟨(19/12), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩,
  ⟨(8/5), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨4, by decide⟩,5), (⟨14, by decide⟩,49), (⟨2, by decide⟩,2), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩,
  ⟨(18/11), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩,
  ⟨(5/3), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨18, by decide⟩,80), (⟨7, by decide⟩,13), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩
]
private theorem ramseyCells20Part5_checked :
    ramseyCellCheck 29 7 7 (5/3) (⟨0, by decide⟩ : Fin 20) (24/17)
      ramseyCells20Part5 = true := by decide +kernel

private def ramseyCells20Part6 : List (RamseyCell 20) := [
  ⟨(12/7), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨9, by decide⟩,21), (⟨6, by decide⟩,10)]⟩,
  ⟨(30/17), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨9, by decide⟩,21), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(16/9), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨18, by decide⟩,80), (⟨1, by decide⟩,1), (⟨19, by decide⟩,89), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨9, by decide⟩,21), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(9/5), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨4, by decide⟩,5), (⟨9, by decide⟩,21), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(24/13), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(13/7), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨18, by decide⟩,80), (⟨5, by decide⟩,7), (⟨19, by decide⟩,89), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(28/15), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(15/8), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨3, by decide⟩,3), (⟨19, by decide⟩,89), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨(27/14), [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,56), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩,
  ⟨2, [(⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨15, by decide⟩,56), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10)]⟩
]
private theorem ramseyCells20Part6_checked :
    ramseyCellCheck 29 7 7 2 (⟨0, by decide⟩ : Fin 20) (5/3)
      ramseyCells20Part6 = true := by decide +kernel

private def ramseyCells20Part7 : List (RamseyCell 20) := [
  ⟨(27/13), [(⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨15, by decide⟩,56), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(25/12), [(⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨15, by decide⟩,56), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(23/11), [(⟨11, by decide⟩,30), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨5, by decide⟩,7), (⟨15, by decide⟩,56), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(21/10), [(⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨5, by decide⟩,7), (⟨15, by decide⟩,56), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31)]⟩,
  ⟨(36/17), [(⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31)]⟩,
  ⟨(15/7), [(⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31), (⟨17, by decide⟩,72)]⟩,
  ⟨(13/6), [(⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31), (⟨17, by decide⟩,72)]⟩,
  ⟨(35/16), [(⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨17, by decide⟩,72), (⟨11, by decide⟩,31)]⟩,
  ⟨(20/9), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨17, by decide⟩,72), (⟨11, by decide⟩,31), (⟨16, by decide⟩,64)]⟩,
  ⟨(25/11), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨17, by decide⟩,72), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31), (⟨16, by decide⟩,64)]⟩
]
private theorem ramseyCells20Part7_checked :
    ramseyCellCheck 29 7 7 (25/11) (⟨0, by decide⟩ : Fin 20) 2
      ramseyCells20Part7 = true := by decide +kernel

private def ramseyCells20Part8 : List (RamseyCell 20) := [
  ⟨(7/3), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨14, by decide⟩,49), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨17, by decide⟩,72), (⟨8, by decide⟩,17), (⟨11, by decide⟩,31), (⟨16, by decide⟩,64)]⟩,
  ⟨(19/8), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨17, by decide⟩,72), (⟨2, by decide⟩,2), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨16, by decide⟩,64)]⟩,
  ⟨(12/5), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨17, by decide⟩,72), (⟨2, by decide⟩,2), (⟨11, by decide⟩,31), (⟨16, by decide⟩,64), (⟨8, by decide⟩,17)]⟩,
  ⟨(17/7), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨17, by decide⟩,72), (⟨2, by decide⟩,2), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17)]⟩,
  ⟨(22/9), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨2, by decide⟩,2), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17)]⟩,
  ⟨(27/11), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(32/13), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨17, by decide⟩,72), (⟨6, by decide⟩,10), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(5/2), [(⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17)]⟩,
  ⟨(18/7), [(⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨17, by decide⟩,72), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(31/12), [(⟨13, by decide⟩,42), (⟨19, by decide⟩,89), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨17, by decide⟩,72), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩
]
private theorem ramseyCells20Part8_checked :
    ramseyCellCheck 29 7 7 (31/12) (⟨0, by decide⟩ : Fin 20) (25/11)
      ramseyCells20Part8 = true := by decide +kernel

private def ramseyCells20Part9 : List (RamseyCell 20) := [
  ⟨(13/5), [(⟨13, by decide⟩,42), (⟨19, by decide⟩,89), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨17, by decide⟩,72), (⟨6, by decide⟩,10), (⟨16, by decide⟩,64), (⟨4, by decide⟩,5), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(8/3), [(⟨13, by decide⟩,42), (⟨19, by decide⟩,89), (⟨12, by decide⟩,36), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(43/16), [(⟨13, by decide⟩,42), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(35/13), [(⟨13, by decide⟩,42), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨1, by decide⟩,1), (⟨16, by decide⟩,64), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(19/7), [(⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨1, by decide⟩,1), (⟨16, by decide⟩,64), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43)]⟩,
  ⟨(14/5), [(⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨1, by decide⟩,1), (⟨16, by decide⟩,64), (⟨6, by decide⟩,10), (⟨11, by decide⟩,31), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43)]⟩,
  ⟨(54/19), [(⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨1, by decide⟩,1), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43)]⟩,
  ⟨(23/8), [(⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨1, by decide⟩,1), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90)]⟩,
  ⟨(26/9), [(⟨18, by decide⟩,80), (⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨17, by decide⟩,72), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨1, by decide⟩,1), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90)]⟩,
  ⟨(41/14), [(⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨17, by decide⟩,72), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨1, by decide⟩,1), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81)]⟩
]
private theorem ramseyCells20Part9_checked :
    ramseyCellCheck 29 7 7 (41/14) (⟨0, by decide⟩ : Fin 20) (31/12)
      ramseyCells20Part9 = true := by decide +kernel

private def ramseyCells20Part10 : List (RamseyCell 20) := [
  ⟨3, [(⟨12, by decide⟩,36), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨17, by decide⟩,72), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨1, by decide⟩,1), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81)]⟩,
  ⟨(40/13), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨17, by decide⟩,72), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(37/12), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨17, by decide⟩,72), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(34/11), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨17, by decide⟩,72), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(31/10), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨7, by decide⟩,13), (⟨17, by decide⟩,72), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨2, by decide⟩,2), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(53/17), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨2, by decide⟩,2), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(22/7), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨2, by decide⟩,2), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(19/6), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨19, by decide⟩,90), (⟨2, by decide⟩,2), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(51/16), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨19, by decide⟩,90), (⟨13, by decide⟩,43), (⟨2, by decide⟩,2), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(16/5), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨19, by decide⟩,90), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37)]⟩
]
private theorem ramseyCells20Part10_checked :
    ramseyCellCheck 29 7 7 (16/5) (⟨0, by decide⟩ : Fin 20) (41/14)
      ramseyCells20Part10 = true := by decide +kernel

private def ramseyCells20Part11 : List (RamseyCell 20) := [
  ⟨(29/9), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨19, by decide⟩,90), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37)]⟩,
  ⟨(49/15), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨19, by decide⟩,90), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37)]⟩,
  ⟨(36/11), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨16, by decide⟩,64), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨19, by decide⟩,90), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(23/7), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨16, by decide⟩,64), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨19, by decide⟩,90), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(10/3), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨16, by decide⟩,64), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨19, by decide⟩,90), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(27/8), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨19, by decide⟩,90), (⟨4, by decide⟩,5), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨18, by decide⟩,81), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(61/18), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨19, by decide⟩,90), (⟨4, by decide⟩,5), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(17/5), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨19, by decide⟩,90), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨13, by decide⟩,43), (⟨18, by decide⟩,81), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(24/7), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨19, by decide⟩,90), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(31/9), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨19, by decide⟩,90), (⟨1, by decide⟩,1), (⟨18, by decide⟩,81), (⟨4, by decide⟩,5), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩
]
private theorem ramseyCells20Part11_checked :
    ramseyCellCheck 29 7 7 (31/9) (⟨0, by decide⟩ : Fin 20) (16/5)
      ramseyCells20Part11 = true := by decide +kernel

private def ramseyCells20Part12 : List (RamseyCell 20) := [
  ⟨(38/11), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨19, by decide⟩,90), (⟨1, by decide⟩,1), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(45/13), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨6, by decide⟩,10), (⟨19, by decide⟩,90), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(59/17), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(7/2), [(⟨14, by decide⟩,49), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨18, by decide⟩,81), (⟨1, by decide⟩,1), (⟨13, by decide⟩,43), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57)]⟩,
  ⟨(32/9), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨1, by decide⟩,1), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨(43/12), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨(18/5), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨8, by decide⟩,17), (⟨18, by decide⟩,81), (⟨6, by decide⟩,10), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨(11/3), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨(59/16), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨(48/13), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨3, by decide⟩,3), (⟨18, by decide⟩,81), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩
]
private theorem ramseyCells20Part12_checked :
    ramseyCellCheck 29 7 7 (48/13) (⟨0, by decide⟩ : Fin 20) (31/9)
      ramseyCells20Part12 = true := by decide +kernel

private def ramseyCells20Part13 : List (RamseyCell 20) := [
  ⟨(26/7), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨3, by decide⟩,3), (⟨18, by decide⟩,81), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨13, by decide⟩,43), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50)]⟩,
  ⟨(19/5), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨3, by decide⟩,3), (⟨18, by decide⟩,81), (⟨8, by decide⟩,17), (⟨13, by decide⟩,43), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50)]⟩,
  ⟨(65/17), [(⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50)]⟩,
  ⟨(31/8), [(⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73)]⟩,
  ⟨(43/11), [(⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨19, by decide⟩,90), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73)]⟩,
  ⟨(55/14), [(⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨19, by decide⟩,90), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨1, by decide⟩,1), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73)]⟩,
  ⟨4, [(⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨19, by decide⟩,90), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨1, by decide⟩,1), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73)]⟩,
  ⟨(53/13), [(⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨19, by decide⟩,90), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨15, by decide⟩,57), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(49/12), [(⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨19, by decide⟩,90), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨15, by decide⟩,57), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(45/11), [(⟨9, by decide⟩,21), (⟨19, by decide⟩,90), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨15, by decide⟩,57), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩
]
private theorem ramseyCells20Part13_checked :
    ramseyCellCheck 29 7 7 (45/11) (⟨0, by decide⟩ : Fin 20) (48/13)
      ramseyCells20Part13 = true := by decide +kernel

private def ramseyCells20Part14 : List (RamseyCell 20) := [
  ⟨(41/10), [(⟨9, by decide⟩,21), (⟨19, by decide⟩,90), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(29/7), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨18, by decide⟩,81), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(21/5), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨18, by decide⟩,81), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(64/15), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨18, by decide⟩,81), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨3, by decide⟩,3), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(47/11), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨18, by decide⟩,81), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨3, by decide⟩,3), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65)]⟩,
  ⟨(30/7), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨18, by decide⟩,81), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨3, by decide⟩,3), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65)]⟩,
  ⟨(56/13), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨18, by decide⟩,81), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65)]⟩,
  ⟨(13/3), [(⟨19, by decide⟩,90), (⟨9, by decide⟩,21), (⟨18, by decide⟩,81), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨4, by decide⟩,5), (⟨14, by decide⟩,50), (⟨1, by decide⟩,1), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65)]⟩,
  ⟨(83/19), [(⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨6, by decide⟩,10), (⟨15, by decide⟩,57), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨14, by decide⟩,50), (⟨1, by decide⟩,1), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65)]⟩,
  ⟨(40/9), [(⟨18, by decide⟩,81), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨6, by decide⟩,10), (⟨15, by decide⟩,57), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨14, by decide⟩,50), (⟨1, by decide⟩,1), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91)]⟩
]
private theorem ramseyCells20Part14_checked :
    ramseyCellCheck 29 7 7 (40/9) (⟨0, by decide⟩ : Fin 20) (45/11)
      ramseyCells20Part14 = true := by decide +kernel

private def ramseyCells20Part15 : List (RamseyCell 20) := [
  ⟨(9/2), [(⟨18, by decide⟩,81), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨15, by decide⟩,57), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨14, by decide⟩,50), (⟨1, by decide⟩,1), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91)]⟩,
  ⟨(41/9), [(⟨9, by decide⟩,21), (⟨11, by decide⟩,31), (⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨15, by decide⟩,57), (⟨3, by decide⟩,3), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨14, by decide⟩,50), (⟨4, by decide⟩,5), (⟨17, by decide⟩,73), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82)]⟩,
  ⟨(14/3), [(⟨9, by decide⟩,21), (⟨11, by decide⟩,31), (⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨15, by decide⟩,57), (⟨12, by decide⟩,37), (⟨3, by decide⟩,3), (⟨6, by decide⟩,10), (⟨14, by decide⟩,50), (⟨4, by decide⟩,5), (⟨17, by decide⟩,73), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82)]⟩,
  ⟨(61/13), [(⟨11, by decide⟩,31), (⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨15, by decide⟩,57), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨4, by decide⟩,5), (⟨17, by decide⟩,73), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22)]⟩,
  ⟨(33/7), [(⟨11, by decide⟩,31), (⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨15, by decide⟩,57), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22)]⟩,
  ⟨(52/11), [(⟨11, by decide⟩,31), (⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨15, by decide⟩,57), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22)]⟩,
  ⟨(71/15), [(⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨15, by decide⟩,57), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,65), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32)]⟩,
  ⟨(24/5), [(⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨15, by decide⟩,57), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32)]⟩,
  ⟨(82/17), [(⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨15, by decide⟩,57), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32)]⟩,
  ⟨(34/7), [(⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨15, by decide⟩,57), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨19, by decide⟩,91), (⟨2, by decide⟩,2), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32)]⟩
]
private theorem ramseyCells20Part15_checked :
    ramseyCellCheck 29 7 7 (34/7) (⟨0, by decide⟩ : Fin 20) (40/9)
      ramseyCells20Part15 = true := by decide +kernel

private def ramseyCells20Part16 : List (RamseyCell 20) := [
  ⟨(54/11), [(⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨15, by decide⟩,57), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨19, by decide⟩,91), (⟨2, by decide⟩,2), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32), (⟨7, by decide⟩,14)]⟩,
  ⟨(64/13), [(⟨13, by decide⟩,43), (⟨5, by decide⟩,7), (⟨15, by decide⟩,57), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨14, by decide⟩,50), (⟨3, by decide⟩,3), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨19, by decide⟩,91), (⟨2, by decide⟩,2), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32), (⟨7, by decide⟩,14)]⟩,
  ⟨5, [(⟨5, by decide⟩,7), (⟨15, by decide⟩,57), (⟨10, by decide⟩,26), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨14, by decide⟩,50), (⟨3, by decide⟩,3), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨19, by decide⟩,91), (⟨2, by decide⟩,2), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32), (⟨7, by decide⟩,14), (⟨13, by decide⟩,44)]⟩,
  ⟨(56/11), [(⟨15, by decide⟩,57), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨17, by decide⟩,73), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨4, by decide⟩,5), (⟨19, by decide⟩,91), (⟨1, by decide⟩,1), (⟨18, by decide⟩,82), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14)]⟩,
  ⟨(88/17), [(⟨15, by decide⟩,57), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨4, by decide⟩,5), (⟨19, by decide⟩,91), (⟨1, by decide⟩,1), (⟨18, by decide⟩,82), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14)]⟩,
  ⟨(26/5), [(⟨15, by decide⟩,57), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨4, by decide⟩,5), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14)]⟩,
  ⟨(79/15), [(⟨10, by decide⟩,26), (⟨5, by decide⟩,7), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨4, by decide⟩,5), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩,
  ⟨(37/7), [(⟨10, by decide⟩,26), (⟨5, by decide⟩,7), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩,
  ⟨(69/13), [(⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩,
  ⟨(16/3), [(⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨16, by decide⟩,65), (⟨3, by decide⟩,3), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩
]
private theorem ramseyCells20Part16_checked :
    ramseyCellCheck 29 7 7 (16/3) (⟨0, by decide⟩ : Fin 20) (34/7)
      ramseyCells20Part16 = true := by decide +kernel

private def ramseyCells20Part17 : List (RamseyCell 20) := [
  ⟨(27/5), [(⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨17, by decide⟩,73), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨16, by decide⟩,65), (⟨3, by decide⟩,3), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩,
  ⟨(65/12), [(⟨12, by decide⟩,37), (⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨17, by decide⟩,73), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨16, by decide⟩,65), (⟨3, by decide⟩,3), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58), (⟨10, by decide⟩,27)]⟩,
  ⟨(49/9), [(⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨17, by decide⟩,73), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨16, by decide⟩,65), (⟨3, by decide⟩,3), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58), (⟨10, by decide⟩,27), (⟨12, by decide⟩,38)]⟩,
  ⟨(11/2), [(⟨5, by decide⟩,7), (⟨17, by decide⟩,73), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨16, by decide⟩,65), (⟨3, by decide⟩,3), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58), (⟨10, by decide⟩,27), (⟨12, by decide⟩,38)]⟩,
  ⟨(94/17), [(⟨17, by decide⟩,73), (⟨5, by decide⟩,7), (⟨14, by decide⟩,50), (⟨8, by decide⟩,17), (⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27)]⟩,
  ⟨(50/9), [(⟨5, by decide⟩,7), (⟨14, by decide⟩,50), (⟨8, by decide⟩,17), (⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74)]⟩,
  ⟨(39/7), [(⟨14, by decide⟩,50), (⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74)]⟩,
  ⟨(28/5), [(⟨5, by decide⟩,7), (⟨8, by decide⟩,17), (⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74), (⟨14, by decide⟩,51)]⟩,
  ⟨(45/8), [(⟨8, by decide⟩,17), (⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74), (⟨14, by decide⟩,51), (⟨5, by decide⟩,8)]⟩,
  ⟨(17/3), [(⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74), (⟨14, by decide⟩,51), (⟨5, by decide⟩,8), (⟨8, by decide⟩,18)]⟩
]
private theorem ramseyCells20Part17_checked :
    ramseyCellCheck 29 7 7 (17/3) (⟨0, by decide⟩ : Fin 20) (16/3)
      ramseyCells20Part17 = true := by decide +kernel

private def ramseyCells20Part18 : List (RamseyCell 20) := [
  ⟨(74/13), [(⟨16, by decide⟩,65), (⟨6, by decide⟩,10), (⟨19, by decide⟩,91), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨2, by decide⟩,2), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(40/7), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨2, by decide⟩,2), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨17, by decide⟩,74), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(63/11), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨2, by decide⟩,2), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨17, by decide⟩,74), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(86/15), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨18, by decide⟩,82), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨2, by decide⟩,2), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨17, by decide⟩,74), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(29/5), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨2, by decide⟩,2), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨17, by decide⟩,74), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(93/16), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨2, by decide⟩,2), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(41/7), [(⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨2, by decide⟩,2), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨16, by decide⟩,66)]⟩,
  ⟨(112/19), [(⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨16, by decide⟩,66)]⟩,
  ⟨(59/10), [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92)]⟩,
  ⟨(65/11), [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨1, by decide⟩,1), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92)]⟩
]
private theorem ramseyCells20Part18_checked :
    ramseyCellCheck 29 7 7 (65/11) (⟨0, by decide⟩ : Fin 20) (17/3)
      ramseyCells20Part18 = true := by decide +kernel

private def ramseyCells20Part19 : List (RamseyCell 20) := [
  ⟨(71/12), [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨1, by decide⟩,1), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨16, by decide⟩,66), (⟨5, by decide⟩,8), (⟨19, by decide⟩,92)]⟩,
  ⟨(77/13), [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨1, by decide⟩,1), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨16, by decide⟩,66), (⟨5, by decide⟩,8), (⟨19, by decide⟩,92)]⟩,
  ⟨6, [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨1, by decide⟩,1), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨16, by decide⟩,66), (⟨5, by decide⟩,8), (⟨19, by decide⟩,92)]⟩,
  ⟨(85/14), [(⟨18, by decide⟩,82), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨1, by decide⟩,1), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨19, by decide⟩,92), (⟨5, by decide⟩,8)]⟩,
  ⟨(67/11), [(⟨18, by decide⟩,82), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨1, by decide⟩,1), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨19, by decide⟩,92), (⟨5, by decide⟩,8)]⟩,
  ⟨(55/9), [(⟨18, by decide⟩,82), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨1, by decide⟩,1), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨(49/8), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨1, by decide⟩,1), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨18, by decide⟩,83)]⟩,
  ⟨(31/5), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨18, by decide⟩,83)]⟩,
  ⟨(44/7), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨17, by decide⟩,74), (⟨2, by decide⟩,2), (⟨12, by decide⟩,38), (⟨7, by decide⟩,14), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨18, by decide⟩,83)]⟩,
  ⟨(82/13), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨17, by decide⟩,74), (⟨2, by decide⟩,2), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨18, by decide⟩,83)]⟩
]
private theorem ramseyCells20Part19_checked :
    ramseyCellCheck 29 7 7 (82/13) (⟨0, by decide⟩ : Fin 20) (65/11)
      ramseyCells20Part19 = true := by decide +kernel

private def ramseyCells20Part20 : List (RamseyCell 20) := [
  ⟨(101/16), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨17, by decide⟩,74), (⟨2, by decide⟩,2), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8)]⟩,
  ⟨(19/3), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨17, by decide⟩,74), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8)]⟩,
  ⟨(32/5), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨17, by decide⟩,74), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(77/12), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨17, by decide⟩,74), (⟨1, by decide⟩,1), (⟨12, by decide⟩,38), (⟨2, by decide⟩,2), (⟨14, by decide⟩,51), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(58/9), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨17, by decide⟩,74), (⟨1, by decide⟩,1), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(13/2), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨17, by decide⟩,74), (⟨1, by decide⟩,1), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨19, by decide⟩,92), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨8, by decide⟩,18), (⟨18, by decide⟩,83), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(111/17), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨2, by decide⟩,2), (⟨19, by decide⟩,92), (⟨7, by decide⟩,14), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(85/13), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(72/11), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨1, by decide⟩,1), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(59/9), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨1, by decide⟩,1), (⟨19, by decide⟩,92), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩
]
private theorem ramseyCells20Part20_checked :
    ramseyCellCheck 29 7 7 (59/9) (⟨0, by decide⟩ : Fin 20) (82/13)
      ramseyCells20Part20 = true := by decide +kernel

private def ramseyCells20Part21 : List (RamseyCell 20) := [
  ⟨(46/7), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨1, by decide⟩,1), (⟨19, by decide⟩,92), (⟨2, by decide⟩,2), (⟨16, by decide⟩,66), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(33/5), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨1, by decide⟩,1), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨2, by decide⟩,2), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(119/18), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨1, by decide⟩,1), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(53/8), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨1, by decide⟩,1), (⟨16, by decide⟩,66), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(20/3), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨1, by decide⟩,1), (⟨16, by decide⟩,66), (⟨7, by decide⟩,14), (⟨10, by decide⟩,27), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(47/7), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨4, by decide⟩,5), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨1, by decide⟩,1), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(74/11), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨4, by decide⟩,5), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨19, by decide⟩,92), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨1, by decide⟩,1), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(61/9), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨19, by decide⟩,92), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨1, by decide⟩,1), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(34/5), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨19, by decide⟩,92), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨1, by decide⟩,1), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(109/16), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨1, by decide⟩,1), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩
]
private theorem ramseyCells20Part21_checked :
    ramseyCellCheck 29 7 7 (109/16) (⟨0, by decide⟩ : Fin 20) (59/9)
      ramseyCells20Part21 = true := by decide +kernel

private def ramseyCells20Part22 : List (RamseyCell 20) := [
  ⟨(41/6), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨1, by decide⟩,1), (⟨7, by decide⟩,14), (⟨18, by decide⟩,83), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(48/7), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨4, by decide⟩,5), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨18, by decide⟩,83), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(117/17), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨18, by decide⟩,83), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(69/10), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨18, by decide⟩,83), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(76/11), [(⟨13, by decide⟩,44), (⟨3, by decide⟩,3), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨18, by decide⟩,83), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(83/12), [(⟨13, by decide⟩,44), (⟨3, by decide⟩,3), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(90/13), [(⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨3, by decide⟩,3), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨7, [(⟨13, by decide⟩,44), (⟨15, by decide⟩,58), (⟨3, by decide⟩,3), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨19, by decide⟩,92), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨16, by decide⟩,66), (⟨10, by decide⟩,27), (⟨18, by decide⟩,83), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(99/14), [(⟨15, by decide⟩,58), (⟨13, by decide⟩,44), (⟨3, by decide⟩,3), (⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(57/8), [(⟨15, by decide⟩,58), (⟨13, by decide⟩,44), (⟨17, by decide⟩,74), (⟨3, by decide⟩,3), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩
]
private theorem ramseyCells20Part22_checked :
    ramseyCellCheck 29 7 7 (57/8) (⟨0, by decide⟩ : Fin 20) (109/16)
      ramseyCells20Part22 = true := by decide +kernel

private def ramseyCells20Part23 : List (RamseyCell 20) := [
  ⟨(107/15), [(⟨15, by decide⟩,58), (⟨13, by decide⟩,44), (⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(93/13), [(⟨13, by decide⟩,44), (⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59)]⟩,
  ⟨(36/5), [(⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45)]⟩,
  ⟨(123/17), [(⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨19, by decide⟩,92), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨9, by decide⟩,22), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45)]⟩,
  ⟨(51/7), [(⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨19, by decide⟩,92), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨9, by decide⟩,22), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75)]⟩,
  ⟨(117/16), [(⟨11, by decide⟩,32), (⟨3, by decide⟩,3), (⟨19, by decide⟩,92), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75)]⟩,
  ⟨(22/3), [(⟨11, by decide⟩,32), (⟨19, by decide⟩,92), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75)]⟩,
  ⟨(81/11), [(⟨11, by decide⟩,32), (⟨19, by decide⟩,92), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75)]⟩,
  ⟨(37/5), [(⟨19, by decide⟩,92), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75), (⟨11, by decide⟩,33)]⟩,
  ⟨(89/12), [(⟨19, by decide⟩,92), (⟨3, by decide⟩,3), (⟨14, by decide⟩,51), (⟨4, by decide⟩,5), (⟨16, by decide⟩,66), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75), (⟨11, by decide⟩,33)]⟩
]
private theorem ramseyCells20Part23_checked :
    ramseyCellCheck 29 7 7 (89/12) (⟨0, by decide⟩ : Fin 20) (57/8)
      ramseyCells20Part23 = true := by decide +kernel

private def ramseyCells20Part24 : List (RamseyCell 20) := [
  ⟨(141/19), [(⟨19, by decide⟩,92), (⟨3, by decide⟩,3), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75), (⟨11, by decide⟩,33)]⟩,
  ⟨(52/7), [(⟨3, by decide⟩,3), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75), (⟨11, by decide⟩,33), (⟨19, by decide⟩,93)]⟩,
  ⟨(15/2), [(⟨3, by decide⟩,3), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨17, by decide⟩,75), (⟨11, by decide⟩,33), (⟨19, by decide⟩,93)]⟩,
  ⟨(98/13), [(⟨3, by decide⟩,3), (⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨18, by decide⟩,83), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(83/11), [(⟨16, by decide⟩,66), (⟨3, by decide⟩,3), (⟨14, by decide⟩,51), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨18, by decide⟩,83), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(68/9), [(⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨18, by decide⟩,83), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(53/7), [(⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨18, by decide⟩,83), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(38/5), [(⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨3, by decide⟩,3), (⟨18, by decide⟩,83), (⟨4, by decide⟩,5), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(61/8), [(⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨3, by decide⟩,3), (⟨18, by decide⟩,83), (⟨9, by decide⟩,22), (⟨4, by decide⟩,5), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(107/14), [(⟨14, by decide⟩,51), (⟨3, by decide⟩,3), (⟨18, by decide⟩,83), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67)]⟩
]
private theorem ramseyCells20Part24_checked :
    ramseyCellCheck 29 7 7 (107/14) (⟨0, by decide⟩ : Fin 20) (89/12)
      ramseyCells20Part24 = true := by decide +kernel

private def ramseyCells20Part25 : List (RamseyCell 20) := [
  ⟨(23/3), [(⟨3, by decide⟩,3), (⟨18, by decide⟩,83), (⟨9, by decide⟩,22), (⟨12, by decide⟩,38), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52)]⟩,
  ⟨(139/18), [(⟨18, by decide⟩,83), (⟨3, by decide⟩,3), (⟨12, by decide⟩,38), (⟨9, by decide⟩,22), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨6, by decide⟩,11), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52)]⟩,
  ⟨(85/11), [(⟨3, by decide⟩,3), (⟨12, by decide⟩,38), (⟨9, by decide⟩,22), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨6, by decide⟩,11), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84)]⟩,
  ⟨(70/9), [(⟨3, by decide⟩,3), (⟨12, by decide⟩,38), (⟨9, by decide⟩,22), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨6, by decide⟩,11), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84)]⟩,
  ⟨(47/6), [(⟨12, by decide⟩,38), (⟨3, by decide⟩,3), (⟨9, by decide⟩,22), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨6, by decide⟩,11), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84)]⟩,
  ⟨(55/7), [(⟨9, by decide⟩,22), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨6, by decide⟩,11), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39)]⟩,
  ⟨(71/9), [(⟨9, by decide⟩,22), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39)]⟩,
  ⟨(79/10), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23)]⟩,
  ⟨(95/12), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨15, by decide⟩,59), (⟨5, by decide⟩,8), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23)]⟩,
  ⟨(103/13), [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨5, by decide⟩,8), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23)]⟩
]
private theorem ramseyCells20Part25_checked :
    ramseyCellCheck 29 7 7 (103/13) (⟨0, by decide⟩ : Fin 20) (107/14)
      ramseyCells20Part25 = true := by decide +kernel

private def ramseyCells20Part26 : List (RamseyCell 20) := [
  ⟨8, [(⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨5, by decide⟩,8), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨18, by decide⟩,84), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23)]⟩,
  ⟨(113/14), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨5, by decide⟩,8), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(65/8), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨5, by decide⟩,8), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(122/15), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨17, by decide⟩,75), (⟨1, by decide⟩,1), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(57/7), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(106/13), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨2, by decide⟩,2), (⟨15, by decide⟩,59), (⟨1, by decide⟩,1), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(41/5), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(74/9), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨11, by decide⟩,33), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(140/17), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨2, by decide⟩,2), (⟨19, by decide⟩,93), (⟨1, by decide⟩,1), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨11, by decide⟩,33), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(33/4), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨11, by decide⟩,33), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩
]
private theorem ramseyCells20Part26_checked :
    ramseyCellCheck 29 7 7 (33/4) (⟨0, by decide⟩ : Fin 20) (103/13)
      ramseyCells20Part26 = true := by decide +kernel

private def ramseyCells20Part27 : List (RamseyCell 20) := [
  ⟨(58/7), [(⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨11, by decide⟩,33), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(83/10), [(⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(25/3), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,45), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨10, by decide⟩,28)]⟩,
  ⟨(92/11), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨2, by decide⟩,2), (⟨13, by decide⟩,45), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6)]⟩,
  ⟨(42/5), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6)]⟩,
  ⟨(101/12), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨16, by decide⟩,67), (⟨6, by decide⟩,11), (⟨18, by decide⟩,84), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6)]⟩,
  ⟨(59/7), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6)]⟩,
  ⟨(17/2), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(111/13), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(94/11), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,84), (⟨5, by decide⟩,8), (⟨16, by decide⟩,67), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩
]
private theorem ramseyCells20Part27_checked :
    ramseyCellCheck 29 7 7 (94/11) (⟨0, by decide⟩ : Fin 20) (33/4)
      ramseyCells20Part27 = true := by decide +kernel

private def ramseyCells20Part28 : List (RamseyCell 20) := [
  ⟨(146/17), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(43/5), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨18, by decide⟩,84), (⟨1, by decide⟩,1), (⟨16, by decide⟩,67), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(69/8), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨2, by decide⟩,2), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨14, by decide⟩,52), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(121/14), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨2, by decide⟩,2), (⟨16, by decide⟩,67), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(26/3), [(⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨11, by decide⟩,33), (⟨14, by decide⟩,52), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(96/11), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨8, by decide⟩,18), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(35/4), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(114/13), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(79/9), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨14, by decide⟩,52), (⟨1, by decide⟩,1), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(44/5), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨14, by decide⟩,52), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨11, by decide⟩,33), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩
]
private theorem ramseyCells20Part28_checked :
    ramseyCellCheck 29 7 7 (44/5) (⟨0, by decide⟩ : Fin 20) (94/11)
      ramseyCells20Part28 = true := by decide +kernel

private def ramseyCells20Part29 : List (RamseyCell 20) := [
  ⟨(53/6), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨2, by decide⟩,2), (⟨14, by decide⟩,52), (⟨5, by decide⟩,8), (⟨11, by decide⟩,33), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(62/7), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(80/9), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(89/10), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(107/12), [(⟨17, by decide⟩,75), (⟨7, by decide⟩,14), (⟨19, by decide⟩,93), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(152/17), [(⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨7, by decide⟩,14), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(170/19), [(⟨19, by decide⟩,93), (⟨7, by decide⟩,14), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨17, by decide⟩,76)]⟩,
  ⟨9, [(⟨7, by decide⟩,14), (⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨17, by decide⟩,76), (⟨19, by decide⟩,94)]⟩,
  ⟨(136/15), [(⟨15, by decide⟩,59), (⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨7, by decide⟩,15)]⟩,
  ⟨(73/8), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨7, by decide⟩,15), (⟨15, by decide⟩,60)]⟩
]
private theorem ramseyCells20Part29_checked :
    ramseyCellCheck 29 7 7 (73/8) (⟨0, by decide⟩ : Fin 20) (44/5)
      ramseyCells20Part29 = true := by decide +kernel

private def ramseyCells20Part30 : List (RamseyCell 20) := [
  ⟨(137/15), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨4, by decide⟩,6), (⟨19, by decide⟩,94), (⟨3, by decide⟩,4), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(64/7), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(119/13), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨4, by decide⟩,6), (⟨17, by decide⟩,76), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(101/11), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(46/5), [(⟨8, by decide⟩,18), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(37/4), [(⟨8, by decide⟩,18), (⟨18, by decide⟩,84), (⟨13, by decide⟩,45), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15)]⟩,
  ⟨(93/10), [(⟨18, by decide⟩,84), (⟨13, by decide⟩,45), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨12, by decide⟩,39), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19)]⟩,
  ⟨(28/3), [(⟨18, by decide⟩,84), (⟨13, by decide⟩,45), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,60), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19)]⟩,
  ⟨(103/11), [(⟨13, by decide⟩,45), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨4, by decide⟩,6), (⟨15, by decide⟩,60), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨18, by decide⟩,85)]⟩,
  ⟨(122/13), [(⟨13, by decide⟩,45), (⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨18, by decide⟩,85)]⟩
]
private theorem ramseyCells20Part30_checked :
    ramseyCellCheck 29 7 7 (122/13) (⟨0, by decide⟩ : Fin 20) (73/8)
      ramseyCells20Part30 = true := by decide +kernel

private def ramseyCells20Part31 : List (RamseyCell 20) := [
  ⟨(47/5), [(⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨18, by decide⟩,85), (⟨13, by decide⟩,46)]⟩,
  ⟨(66/7), [(⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨18, by decide⟩,85), (⟨8, by decide⟩,19), (⟨13, by decide⟩,46)]⟩,
  ⟨(151/16), [(⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨18, by decide⟩,85), (⟨8, by decide⟩,19), (⟨13, by decide⟩,46)]⟩,
  ⟨(105/11), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨18, by decide⟩,85), (⟨8, by decide⟩,19), (⟨13, by decide⟩,46), (⟨16, by decide⟩,68)]⟩,
  ⟨(48/5), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨18, by decide⟩,85), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨13, by decide⟩,46), (⟨16, by decide⟩,68)]⟩,
  ⟨(77/8), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨18, by decide⟩,85), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19), (⟨16, by decide⟩,68)]⟩,
  ⟨(135/14), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨18, by decide⟩,85), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨13, by decide⟩,46), (⟨16, by decide⟩,68), (⟨8, by decide⟩,19)]⟩,
  ⟨(29/3), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨13, by decide⟩,46), (⟨16, by decide⟩,68), (⟨8, by decide⟩,19)]⟩,
  ⟨(68/7), [(⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19)]⟩,
  ⟨(39/4), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩
]
private theorem ramseyCells20Part31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) (122/13)
      ramseyCells20Part31 = true := by decide +kernel

private def ramseyCells20Part32 : List (RamseyCell 20) := [
  ⟨(127/13), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨1, by decide⟩,1), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(88/9), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨1, by decide⟩,1), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨16, by decide⟩,68), (⟨3, by decide⟩,4), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(49/5), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨1, by decide⟩,1), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨16, by decide⟩,68), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨13, by decide⟩,46), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(59/6), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨1, by decide⟩,1), (⟨19, by decide⟩,94), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨4, by decide⟩,6), (⟨16, by decide⟩,68), (⟨7, by decide⟩,15), (⟨13, by decide⟩,46), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(69/7), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨19, by decide⟩,94), (⟨1, by decide⟩,1), (⟨10, by decide⟩,28), (⟨17, by decide⟩,76), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨4, by decide⟩,6), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(89/9), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨19, by decide⟩,94), (⟨1, by decide⟩,1), (⟨17, by decide⟩,76), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨4, by decide⟩,6), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(99/10), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨19, by decide⟩,94), (⟨1, by decide⟩,1), (⟨17, by decide⟩,76), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(159/16), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨19, by decide⟩,94), (⟨9, by decide⟩,23), (⟨1, by decide⟩,1), (⟨17, by decide⟩,76), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨(169/17), [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨19, by decide⟩,94), (⟨9, by decide⟩,23), (⟨17, by decide⟩,76), (⟨1, by decide⟩,1), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩,
  ⟨10, [(⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨19, by decide⟩,94), (⟨2, by decide⟩,2), (⟨9, by decide⟩,23), (⟨17, by decide⟩,76), (⟨1, by decide⟩,1), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨4, by decide⟩,6), (⟨7, by decide⟩,15), (⟨3, by decide⟩,4), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53)]⟩
]
private theorem ramseyCells20Part32_checked :
    ramseyCellCheck 29 7 7 10 (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32 = true := by decide +kernel

private def ramseyCells20Part33 : List (RamseyCell 20) := [
  ⟨(151/15), [(⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨19, by decide⟩,94), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨17, by decide⟩,76), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(81/8), [(⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨19, by decide⟩,94), (⟨9, by decide⟩,23), (⟨17, by decide⟩,76), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(71/7), [(⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(132/13), [(⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨19, by decide⟩,94), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(112/11), [(⟨12, by decide⟩,39), (⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(143/14), [(⟨12, by decide⟩,39), (⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34)]⟩,
  ⟨(41/4), [(⟨12, by decide⟩,39), (⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨1, by decide⟩,1), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34)]⟩,
  ⟨(175/17), [(⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨15, by decide⟩,60), (⟨1, by decide⟩,1), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨14, by decide⟩,53), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(103/10), [(⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨14, by decide⟩,53), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(31/3), [(⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨17, by decide⟩,76), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨14, by decide⟩,53), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩
]
private theorem ramseyCells20Part33_checked :
    ramseyCellCheck 29 7 7 (31/3) (⟨0, by decide⟩ : Fin 20) 10
      ramseyCells20Part33 = true := by decide +kernel

private def ramseyCells20Part34 : List (RamseyCell 20) := [
  ⟨(114/11), [(⟨19, by decide⟩,94), (⟨6, by decide⟩,11), (⟨17, by decide⟩,76), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨14, by decide⟩,53), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(135/13), [(⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨14, by decide⟩,53), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(73/7), [(⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨2, by decide⟩,2), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨14, by decide⟩,53), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(167/16), [(⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨2, by decide⟩,2), (⟨18, by decide⟩,85), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(199/19), [(⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40)]⟩,
  ⟨(158/15), [(⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95)]⟩,
  ⟨(53/5), [(⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨2, by decide⟩,2), (⟨16, by decide⟩,68), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95)]⟩,
  ⟨(85/8), [(⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨18, by decide⟩,85), (⟨2, by decide⟩,2), (⟨16, by decide⟩,68), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95)]⟩,
  ⟨(181/17), [(⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨16, by decide⟩,68), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95)]⟩,
  ⟨(32/3), [(⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨16, by decide⟩,68), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩
]
private theorem ramseyCells20Part34_checked :
    ramseyCellCheck 29 7 7 (32/3) (⟨0, by decide⟩ : Fin 20) (31/3)
      ramseyCells20Part34 = true := by decide +kernel

private def ramseyCells20Part35 : List (RamseyCell 20) := [
  ⟨(75/7), [(⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨18, by decide⟩,85), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨2, by decide⟩,2), (⟨16, by decide⟩,68), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(43/4), [(⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨18, by decide⟩,85), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(140/13), [(⟨6, by decide⟩,11), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨18, by decide⟩,85), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(97/9), [(⟨6, by decide⟩,11), (⟨9, by decide⟩,23), (⟨18, by decide⟩,85), (⟨5, by decide⟩,8), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(54/5), [(⟨6, by decide⟩,11), (⟨18, by decide⟩,85), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨15, by decide⟩,60), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(65/6), [(⟨6, by decide⟩,11), (⟨18, by decide⟩,85), (⟨9, by decide⟩,23), (⟨15, by decide⟩,60), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(76/7), [(⟨18, by decide⟩,85), (⟨6, by decide⟩,11), (⟨15, by decide⟩,60), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨19, by decide⟩,95), (⟨17, by decide⟩,77)]⟩,
  ⟨(98/9), [(⟨18, by decide⟩,85), (⟨6, by decide⟩,11), (⟨15, by decide⟩,60), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨19, by decide⟩,95), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77)]⟩,
  ⟨(175/16), [(⟨18, by decide⟩,85), (⟨15, by decide⟩,60), (⟨6, by decide⟩,11), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨3, by decide⟩,4), (⟨19, by decide⟩,95), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77)]⟩,
  ⟨(197/18), [(⟨18, by decide⟩,85), (⟨15, by decide⟩,60), (⟨6, by decide⟩,11), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨19, by decide⟩,95), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77)]⟩
]
private theorem ramseyCells20Part35_checked :
    ramseyCellCheck 29 7 7 (197/18) (⟨0, by decide⟩ : Fin 20) (32/3)
      ramseyCells20Part35 = true := by decide +kernel

private def ramseyCells20Part36 : List (RamseyCell 20) := [
  ⟨11, [(⟨15, by decide⟩,60), (⟨6, by decide⟩,11), (⟨9, by decide⟩,23), (⟨5, by decide⟩,8), (⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨2, by decide⟩,2), (⟨13, by decide⟩,46), (⟨1, by decide⟩,1), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨11, by decide⟩,34), (⟨19, by decide⟩,95), (⟨3, by decide⟩,4), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86)]⟩,
  ⟨(166/15), [(⟨9, by decide⟩,23), (⟨6, by decide⟩,11), (⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨19, by decide⟩,95), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61)]⟩,
  ⟨(100/9), [(⟨9, by decide⟩,23), (⟨6, by decide⟩,11), (⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨19, by decide⟩,95), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61)]⟩,
  ⟨(89/8), [(⟨6, by decide⟩,11), (⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨19, by decide⟩,95), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24)]⟩,
  ⟨(67/6), [(⟨6, by decide⟩,11), (⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24)]⟩,
  ⟨(123/11), [(⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨6, by decide⟩,12)]⟩,
  ⟨(56/5), [(⟨10, by decide⟩,28), (⟨16, by decide⟩,68), (⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨6, by decide⟩,12)]⟩,
  ⟨(157/14), [(⟨16, by decide⟩,68), (⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨6, by decide⟩,12), (⟨10, by decide⟩,29)]⟩,
  ⟨(45/4), [(⟨16, by decide⟩,68), (⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨6, by decide⟩,12), (⟨10, by decide⟩,29)]⟩,
  ⟨(113/10), [(⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨17, by decide⟩,77), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨16, by decide⟩,69)]⟩
]
private theorem ramseyCells20Part36_checked :
    ramseyCellCheck 29 7 7 (113/10) (⟨0, by decide⟩ : Fin 20) (197/18)
      ramseyCells20Part36 = true := by decide +kernel

private def ramseyCells20Part37 : List (RamseyCell 20) := [
  ⟨(34/3), [(⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨19, by decide⟩,95), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨17, by decide⟩,77), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨16, by decide⟩,69), (⟨6, by decide⟩,12)]⟩,
  ⟨(125/11), [(⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨19, by decide⟩,95), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨17, by decide⟩,77), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨16, by decide⟩,69), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12)]⟩,
  ⟨(148/13), [(⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨17, by decide⟩,77), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨16, by decide⟩,69), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12)]⟩,
  ⟨(57/5), [(⟨5, by decide⟩,8), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨16, by decide⟩,69), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12)]⟩,
  ⟨(80/7), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24), (⟨16, by decide⟩,69), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩,
  ⟨(103/9), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩,
  ⟨(173/15), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨19, by decide⟩,95), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩,
  ⟨(81/7), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨19, by decide⟩,95), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩,
  ⟨(58/5), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨17, by decide⟩,77), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩,
  ⟨(151/13), [(⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9)]⟩
]
private theorem ramseyCells20Part37_checked :
    ramseyCellCheck 29 7 7 (151/13) (⟨0, by decide⟩ : Fin 20) (113/10)
      ramseyCells20Part37 = true := by decide +kernel

private def ramseyCells20Part38 : List (RamseyCell 20) := [
  ⟨(198/17), [(⟨14, by decide⟩,53), (⟨2, by decide⟩,2), (⟨19, by decide⟩,95), (⟨8, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(35/3), [(⟨14, by decide⟩,53), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(117/10), [(⟨14, by decide⟩,53), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(82/7), [(⟨14, by decide⟩,53), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨1, by decide⟩,1), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨4, by decide⟩,6), (⟨18, by decide⟩,86), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(47/4), [(⟨14, by decide⟩,53), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨1, by decide⟩,1), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(165/14), [(⟨14, by decide⟩,53), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨11, by decide⟩,34), (⟨7, by decide⟩,15), (⟨17, by decide⟩,77), (⟨1, by decide⟩,1), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9)]⟩,
  ⟨(59/5), [(⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨11, by decide⟩,34), (⟨7, by decide⟩,15), (⟨17, by decide⟩,77), (⟨1, by decide⟩,1), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9), (⟨14, by decide⟩,54)]⟩,
  ⟨(130/11), [(⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9), (⟨14, by decide⟩,54)]⟩,
  ⟨(71/6), [(⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨11, by decide⟩,34), (⟨17, by decide⟩,77), (⟨7, by decide⟩,15), (⟨12, by decide⟩,40), (⟨1, by decide⟩,1), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9), (⟨14, by decide⟩,54)]⟩,
  ⟨(107/9), [(⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨7, by decide⟩,15), (⟨12, by decide⟩,40), (⟨1, by decide⟩,1), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9), (⟨14, by decide⟩,54)]⟩
]
private theorem ramseyCells20Part38_checked :
    ramseyCellCheck 29 7 7 (107/9) (⟨0, by decide⟩ : Fin 20) (151/13)
      ramseyCells20Part38 = true := by decide +kernel

private def ramseyCells20Part39 : List (RamseyCell 20) := [
  ⟨12, [(⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨17, by decide⟩,77), (⟨8, by decide⟩,19), (⟨11, by decide⟩,34), (⟨7, by decide⟩,15), (⟨12, by decide⟩,40), (⟨1, by decide⟩,1), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨15, by decide⟩,61), (⟨3, by decide⟩,4), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨13, by decide⟩,47), (⟨5, by decide⟩,9), (⟨14, by decide⟩,54)]⟩,
  ⟨(109/9), [(⟨17, by decide⟩,77), (⟨2, by decide⟩,2), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨12, by decide⟩,40), (⟨7, by decide⟩,15), (⟨18, by decide⟩,86), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨5, by decide⟩,9), (⟨19, by decide⟩,96)]⟩,
  ⟨(73/6), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨12, by decide⟩,40), (⟨7, by decide⟩,15), (⟨18, by decide⟩,86), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨5, by decide⟩,9), (⟨19, by decide⟩,96)]⟩,
  ⟨(134/11), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨12, by decide⟩,40), (⟨7, by decide⟩,15), (⟨18, by decide⟩,86), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨5, by decide⟩,9), (⟨19, by decide⟩,96)]⟩,
  ⟨(61/5), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨5, by decide⟩,9), (⟨19, by decide⟩,96)]⟩,
  ⟨(171/14), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨12, by decide⟩,40), (⟨2, by decide⟩,2), (⟨18, by decide⟩,86), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨5, by decide⟩,9), (⟨19, by decide⟩,96)]⟩,
  ⟨(49/4), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨12, by decide⟩,40), (⟨2, by decide⟩,2), (⟨18, by decide⟩,86), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩,
  ⟨(86/7), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨18, by decide⟩,86), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩,
  ⟨(123/10), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨18, by decide⟩,86), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩,
  ⟨(37/3), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩
]
private theorem ramseyCells20Part39_checked :
    ramseyCellCheck 29 7 7 (37/3) (⟨0, by decide⟩ : Fin 20) (107/9)
      ramseyCells20Part39 = true := by decide +kernel

private def ramseyCells20Part40 : List (RamseyCell 20) := [
  ⟨(210/17), [(⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨18, by decide⟩,86), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩,
  ⟨(161/13), [(⟨11, by decide⟩,34), (⟨18, by decide⟩,86), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78)]⟩,
  ⟨(62/5), [(⟨11, by decide⟩,34), (⟨18, by decide⟩,86), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨2, by decide⟩,2), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78)]⟩,
  ⟨(87/7), [(⟨11, by decide⟩,34), (⟨18, by decide⟩,86), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78)]⟩,
  ⟨(187/15), [(⟨18, by decide⟩,86), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,69), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78)]⟩,
  ⟨(113/9), [(⟨18, by decide⟩,86), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78)]⟩,
  ⟨(88/7), [(⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87)]⟩,
  ⟨(63/5), [(⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨3, by decide⟩,4), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87)]⟩,
  ⟨(164/13), [(⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨3, by decide⟩,4), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87)]⟩,
  ⟨(139/11), [(⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨2, by decide⟩,2), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨3, by decide⟩,4), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87)]⟩
]
private theorem ramseyCells20Part40_checked :
    ramseyCellCheck 29 7 7 (139/11) (⟨0, by decide⟩ : Fin 20) (37/3)
      ramseyCells20Part40 = true := by decide +kernel

private def ramseyCells20Part41 : List (RamseyCell 20) := [
  ⟨(38/3), [(⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨2, by decide⟩,2), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨3, by decide⟩,4), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35)]⟩,
  ⟨(127/10), [(⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨2, by decide⟩,2), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(51/4), [(⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨15, by decide⟩,61), (⟨2, by decide⟩,2), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨3, by decide⟩,4), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(179/14), [(⟨8, by decide⟩,19), (⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨19, by decide⟩,96), (⟨3, by decide⟩,4), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(64/5), [(⟨8, by decide⟩,19), (⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨19, by decide⟩,96), (⟨3, by decide⟩,4), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(141/11), [(⟨8, by decide⟩,19), (⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(77/6), [(⟨8, by decide⟩,19), (⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨9, by decide⟩,24), (⟨14, by decide⟩,54), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(103/8), [(⟨8, by decide⟩,19), (⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨14, by decide⟩,54), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41)]⟩,
  ⟨(116/9), [(⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨14, by decide⟩,54), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41), (⟨8, by decide⟩,20)]⟩,
  ⟨(194/15), [(⟨15, by decide⟩,61), (⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨19, by decide⟩,96), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨14, by decide⟩,54), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41), (⟨8, by decide⟩,20)]⟩
]
private theorem ramseyCells20Part41_checked :
    ramseyCellCheck 29 7 7 (194/15) (⟨0, by decide⟩ : Fin 20) (139/11)
      ramseyCells20Part41 = true := by decide +kernel

private def ramseyCells20Part42 : List (RamseyCell 20) := [
  ⟨13, [(⟨7, by decide⟩,15), (⟨16, by decide⟩,69), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨19, by decide⟩,96), (⟨10, by decide⟩,29), (⟨13, by decide⟩,47), (⟨9, by decide⟩,24), (⟨14, by decide⟩,54), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨17, by decide⟩,78), (⟨5, by decide⟩,9), (⟨18, by decide⟩,87), (⟨11, by decide⟩,35), (⟨12, by decide⟩,41), (⟨8, by decide⟩,20), (⟨15, by decide⟩,62)]⟩,
  ⟨(235/18), [(⟨16, by decide⟩,69), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,96), (⟨4, by decide⟩,6), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20)]⟩,
  ⟨(209/16), [(⟨16, by decide⟩,69), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20)]⟩,
  ⟨(118/9), [(⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70)]⟩,
  ⟨(92/7), [(⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨1, by decide⟩,1), (⟨13, by decide⟩,47), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70)]⟩,
  ⟨(79/6), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨1, by decide⟩,1), (⟨13, by decide⟩,47), (⟨4, by decide⟩,6), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70), (⟨7, by decide⟩,16)]⟩,
  ⟨(66/5), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨1, by decide⟩,1), (⟨10, by decide⟩,29), (⟨4, by decide⟩,6), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70), (⟨7, by decide⟩,16)]⟩,
  ⟨(119/9), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨1, by decide⟩,1), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70), (⟨7, by decide⟩,16)]⟩,
  ⟨(172/13), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨1, by decide⟩,1), (⟨14, by decide⟩,54), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70), (⟨7, by decide⟩,16)]⟩,
  ⟨(53/4), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20), (⟨16, by decide⟩,70), (⟨7, by decide⟩,16)]⟩
]
private theorem ramseyCells20Part42_checked :
    ramseyCellCheck 29 7 7 (53/4) (⟨0, by decide⟩ : Fin 20) (194/15)
      ramseyCells20Part42 = true := by decide +kernel

private def ramseyCells20Part43 : List (RamseyCell 20) := [
  ⟨(93/7), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(40/3), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨3, by decide⟩,4), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(227/17), [(⟨2, by decide⟩,2), (⟨19, by decide⟩,96), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨3, by decide⟩,4), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(107/8), [(⟨19, by decide⟩,96), (⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨3, by decide⟩,4), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(67/5), [(⟨19, by decide⟩,96), (⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨4, by decide⟩,6), (⟨9, by decide⟩,24), (⟨1, by decide⟩,1), (⟨17, by decide⟩,78), (⟨3, by decide⟩,4), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(202/15), [(⟨19, by decide⟩,96), (⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,78), (⟨3, by decide⟩,4), (⟨18, by decide⟩,87), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(257/19), [(⟨19, by decide⟩,96), (⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16)]⟩,
  ⟨(217/16), [(⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(95/7), [(⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨17, by decide⟩,78), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(177/13), [(⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨17, by decide⟩,78), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨5, by decide⟩,9), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩
]
private theorem ramseyCells20Part43_checked :
    ramseyCellCheck 29 7 7 (177/13) (⟨0, by decide⟩ : Fin 20) (53/4)
      ramseyCells20Part43 = true := by decide +kernel

private def ramseyCells20Part44 : List (RamseyCell 20) := [
  ⟨(150/11), [(⟨2, by decide⟩,2), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨5, by decide⟩,9), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(41/3), [(⟨13, by decide⟩,47), (⟨2, by decide⟩,2), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨5, by decide⟩,9), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(137/10), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(233/17), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨5, by decide⟩,9), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(55/4), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨17, by decide⟩,78), (⟨4, by decide⟩,6), (⟨18, by decide⟩,87), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨5, by decide⟩,9), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(193/14), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨18, by decide⟩,87), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16)]⟩,
  ⟨(152/11), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨16, by decide⟩,70), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16)]⟩,
  ⟨(180/13), [(⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16)]⟩,
  ⟨(97/7), [(⟨14, by decide⟩,54), (⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48)]⟩,
  ⟨(111/8), [(⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨14, by decide⟩,55)]⟩
]
private theorem ramseyCells20Part44_checked :
    ramseyCellCheck 29 7 7 (111/8) (⟨0, by decide⟩ : Fin 20) (177/13)
      ramseyCells20Part44 = true := by decide +kernel

private def ramseyCells20Part45 : List (RamseyCell 20) := [
  ⟨(209/15), [(⟨10, by decide⟩,29), (⟨2, by decide⟩,2), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨14, by decide⟩,55)]⟩,
  ⟨14, [(⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨2, by decide⟩,2), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨14, by decide⟩,55)]⟩,
  ⟨(239/17), [(⟨17, by decide⟩,78), (⟨10, by decide⟩,29), (⟨2, by decide⟩,2), (⟨18, by decide⟩,87), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48)]⟩,
  ⟨(225/16), [(⟨10, by decide⟩,29), (⟨2, by decide⟩,2), (⟨18, by decide⟩,87), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79)]⟩,
  ⟨(141/10), [(⟨10, by decide⟩,29), (⟨18, by decide⟩,87), (⟨2, by decide⟩,2), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79)]⟩,
  ⟨(127/9), [(⟨18, by decide⟩,87), (⟨2, by decide⟩,2), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30)]⟩,
  ⟨(99/7), [(⟨18, by decide⟩,87), (⟨2, by decide⟩,2), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨15, by decide⟩,62), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30)]⟩,
  ⟨(85/6), [(⟨18, by decide⟩,87), (⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨15, by decide⟩,62), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30)]⟩,
  ⟨(71/5), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨3, by decide⟩,4), (⟨12, by decide⟩,41), (⟨6, by decide⟩,12), (⟨16, by decide⟩,70), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30), (⟨18, by decide⟩,88)]⟩,
  ⟨(128/9), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨3, by decide⟩,4), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30), (⟨18, by decide⟩,88)]⟩
]
private theorem ramseyCells20Part45_checked :
    ramseyCellCheck 29 7 7 (128/9) (⟨0, by decide⟩ : Fin 20) (111/8)
      ramseyCells20Part45 = true := by decide +kernel

private def ramseyCells20Part46 : List (RamseyCell 20) := [
  ⟨(185/13), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨3, by decide⟩,4), (⟨16, by decide⟩,70), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30), (⟨18, by decide⟩,88)]⟩,
  ⟨(57/4), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨12, by decide⟩,41), (⟨16, by decide⟩,70), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨10, by decide⟩,30), (⟨18, by decide⟩,88)]⟩,
  ⟨(100/7), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨5, by decide⟩,9), (⟨19, by decide⟩,97), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30)]⟩,
  ⟨(43/3), [(⟨9, by decide⟩,24), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30)]⟩,
  ⟨(201/14), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(115/8), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨1, by decide⟩,1), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(72/5), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨1, by decide⟩,1), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨6, by decide⟩,12), (⟨11, by decide⟩,35), (⟨3, by decide⟩,4), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(159/11), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨1, by decide⟩,1), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(233/16), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(102/7), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨19, by decide⟩,97), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩
]
private theorem ramseyCells20Part46_checked :
    ramseyCellCheck 29 7 7 (102/7) (⟨0, by decide⟩ : Fin 20) (128/9)
      ramseyCells20Part46 = true := by decide +kernel

private def ramseyCells20Part47 : List (RamseyCell 20) := [
  ⟨(73/5), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨19, by decide⟩,97), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(190/13), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨1, by decide⟩,1), (⟨6, by decide⟩,12), (⟨19, by decide⟩,97), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(161/11), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨1, by decide⟩,1), (⟨19, by decide⟩,97), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(44/3), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨4, by decide⟩,6), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨1, by decide⟩,1), (⟨19, by decide⟩,97), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨7, by decide⟩,16), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(147/10), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨1, by decide⟩,1), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(59/4), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨1, by decide⟩,1), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨7, by decide⟩,16), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(74/5), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨1, by decide⟩,1), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(163/11), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(193/13), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(104/7), [(⟨15, by decide⟩,62), (⟨2, by decide⟩,2), (⟨16, by decide⟩,70), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩
]
private theorem ramseyCells20Part47_checked :
    ramseyCellCheck 29 7 7 (104/7) (⟨0, by decide⟩ : Fin 20) (102/7)
      ramseyCells20Part47 = true := by decide +kernel

private def ramseyCells20Part48 : List (RamseyCell 20) := [
  ⟨(223/15), [(⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(119/8), [(⟨16, by decide⟩,70), (⟨2, by decide⟩,2), (⟨4, by decide⟩,6), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63)]⟩,
  ⟨(224/15), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,41), (⟨4, by decide⟩,6), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨16, by decide⟩,71)]⟩,
  ⟨15, [(⟨2, by decide⟩,2), (⟨12, by decide⟩,41), (⟨19, by decide⟩,97), (⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨16, by decide⟩,71)]⟩,
  ⟨(286/19), [(⟨19, by decide⟩,97), (⟨12, by decide⟩,41), (⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨2, by decide⟩,3)]⟩,
  ⟨(256/17), [(⟨12, by decide⟩,41), (⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨2, by decide⟩,3), (⟨19, by decide⟩,98)]⟩,
  ⟨(181/12), [(⟨12, by decide⟩,41), (⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨2, by decide⟩,3)]⟩,
  ⟨(151/10), [(⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨2, by decide⟩,3), (⟨12, by decide⟩,42)]⟩,
  ⟨(136/9), [(⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(106/7), [(⟨4, by decide⟩,6), (⟨11, by decide⟩,35), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨17, by decide⟩,79), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩
]
private theorem ramseyCells20Part48_checked :
    ramseyCellCheck 29 7 7 (106/7) (⟨0, by decide⟩ : Fin 20) (104/7)
      ramseyCells20Part48 = true := by decide +kernel

private def ramseyCells20Part49 : List (RamseyCell 20) := [
  ⟨(91/6), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨17, by decide⟩,79), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(76/5), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨5, by decide⟩,9), (⟨14, by decide⟩,55), (⟨8, by decide⟩,20), (⟨18, by decide⟩,88), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(137/9), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨5, by decide⟩,9), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(198/13), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨5, by decide⟩,9), (⟨18, by decide⟩,88), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(61/4), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨14, by decide⟩,55), (⟨18, by decide⟩,88), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(168/11), [(⟨11, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3)]⟩,
  ⟨(46/3), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨2, by decide⟩,3), (⟨11, by decide⟩,36)]⟩,
  ⟨(215/14), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(123/8), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,79), (⟨3, by decide⟩,4), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨13, by decide⟩,48), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(77/5), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨8, by decide⟩,20), (⟨13, by decide⟩,48), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩
]
private theorem ramseyCells20Part49_checked :
    ramseyCellCheck 29 7 7 (77/5) (⟨0, by decide⟩ : Fin 20) (106/7)
      ramseyCells20Part49 = true := by decide +kernel

private def ramseyCells20Part50 : List (RamseyCell 20) := [
  ⟨(262/17), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨1, by decide⟩,1), (⟨18, by decide⟩,88), (⟨3, by decide⟩,4), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(170/11), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(201/13), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨1, by decide⟩,1), (⟨14, by decide⟩,55), (⟨3, by decide⟩,4), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(31/2), [(⟨4, by decide⟩,6), (⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3)]⟩,
  ⟨(109/7), [(⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(187/12), [(⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(78/5), [(⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨3, by decide⟩,4), (⟨13, by decide⟩,48), (⟨1, by decide⟩,1), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(172/11), [(⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(47/3), [(⟨17, by decide⟩,79), (⟨6, by decide⟩,12), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(157/10), [(⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨19, by decide⟩,98), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩
]
private theorem ramseyCells20Part50_checked :
    ramseyCellCheck 29 7 7 (157/10) (⟨0, by decide⟩ : Fin 20) (77/5)
      ramseyCells20Part50 = true := by decide +kernel

private def ramseyCells20Part51 : List (RamseyCell 20) := [
  ⟨(110/7), [(⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,20), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(63/4), [(⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨8, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(268/17), [(⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨8, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(142/9), [(⟨18, by decide⟩,88), (⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨8, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨17, by decide⟩,80)]⟩,
  ⟨(79/5), [(⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨3, by decide⟩,4), (⟨8, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨17, by decide⟩,80), (⟨18, by decide⟩,89)]⟩,
  ⟨(206/13), [(⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨17, by decide⟩,80), (⟨18, by decide⟩,89)]⟩,
  ⟨(111/7), [(⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨17, by decide⟩,80), (⟨4, by decide⟩,7), (⟨18, by decide⟩,89)]⟩,
  ⟨(238/15), [(⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨17, by decide⟩,80), (⟨18, by decide⟩,89), (⟨4, by decide⟩,7)]⟩,
  ⟨(127/8), [(⟨6, by decide⟩,12), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨2, by decide⟩,3), (⟨18, by decide⟩,89), (⟨4, by decide⟩,7)]⟩,
  ⟨(223/14), [(⟨14, by decide⟩,55), (⟨6, by decide⟩,12), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨18, by decide⟩,89), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩
]
private theorem ramseyCells20Part51_checked :
    ramseyCellCheck 29 7 7 (223/14) (⟨0, by decide⟩ : Fin 20) (157/10)
      ramseyCells20Part51 = true := by decide +kernel

private def ramseyCells20Part52 : List (RamseyCell 20) := [
  ⟨16, [(⟨6, by decide⟩,12), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨19, by decide⟩,98), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨18, by decide⟩,89), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨14, by decide⟩,56)]⟩,
  ⟨(209/13), [(⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨14, by decide⟩,56), (⟨6, by decide⟩,13)]⟩,
  ⟨(193/12), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨14, by decide⟩,56), (⟨6, by decide⟩,13), (⟨13, by decide⟩,49)]⟩,
  ⟨(161/10), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨4, by decide⟩,7), (⟨14, by decide⟩,56), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13), (⟨13, by decide⟩,49)]⟩,
  ⟨(145/9), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13), (⟨13, by decide⟩,49)]⟩,
  ⟨(113/7), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨19, by decide⟩,98), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13), (⟨13, by decide⟩,49)]⟩,
  ⟨(97/6), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨19, by decide⟩,98), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨13, by decide⟩,49), (⟨6, by decide⟩,13)]⟩,
  ⟨(146/9), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,98), (⟨7, by decide⟩,16), (⟨16, by decide⟩,71), (⟨10, by decide⟩,30), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨13, by decide⟩,49), (⟨6, by decide⟩,13)]⟩,
  ⟨(179/11), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨13, by decide⟩,49), (⟨6, by decide⟩,13)]⟩,
  ⟨(293/18), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨13, by decide⟩,49), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩
]
private theorem ramseyCells20Part52_checked :
    ramseyCellCheck 29 7 7 (293/18) (⟨0, by decide⟩ : Fin 20) (223/14)
      ramseyCells20Part52 = true := by decide +kernel

private def ramseyCells20Part53 : List (RamseyCell 20) := [
  ⟨(49/3), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨19, by decide⟩,98), (⟨1, by decide⟩,1), (⟨16, by decide⟩,71), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨13, by decide⟩,49), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(229/14), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨1, by decide⟩,1), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(131/8), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨19, by decide⟩,98), (⟨5, by decide⟩,9), (⟨16, by decide⟩,71), (⟨1, by decide⟩,1), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(82/5), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨16, by decide⟩,71), (⟨1, by decide⟩,1), (⟨10, by decide⟩,30), (⟨15, by decide⟩,63), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(115/7), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨16, by decide⟩,71), (⟨1, by decide⟩,1), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(148/9), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨1, by decide⟩,1), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(181/11), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(214/13), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨3, by decide⟩,4), (⟨16, by decide⟩,71), (⟨5, by decide⟩,9), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(33/2), [(⟨8, by decide⟩,20), (⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨6, by decide⟩,13)]⟩,
  ⟨(116/7), [(⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21)]⟩
]
private theorem ramseyCells20Part53_checked :
    ramseyCellCheck 29 7 7 (116/7) (⟨0, by decide⟩ : Fin 20) (293/18)
      ramseyCells20Part53 = true := by decide +kernel

private def ramseyCells20Part54 : List (RamseyCell 20) := [
  ⟨(315/19), [(⟨19, by decide⟩,98), (⟨16, by decide⟩,71), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21)]⟩,
  ⟨(199/12), [(⟨16, by decide⟩,71), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨15, by decide⟩,63), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨19, by decide⟩,99)]⟩,
  ⟨(83/5), [(⟨16, by decide⟩,71), (⟨5, by decide⟩,9), (⟨15, by decide⟩,63), (⟨3, by decide⟩,4), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨19, by decide⟩,99)]⟩,
  ⟨(183/11), [(⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨19, by decide⟩,99)]⟩,
  ⟨(50/3), [(⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨11, by decide⟩,36), (⟨17, by decide⟩,80), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨19, by decide⟩,99), (⟨8, by decide⟩,21)]⟩,
  ⟨(267/16), [(⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨19, by decide⟩,99), (⟨8, by decide⟩,21)]⟩,
  ⟨(117/7), [(⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨10, by decide⟩,30), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨19, by decide⟩,99), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72)]⟩,
  ⟨(285/17), [(⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨10, by decide⟩,30), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨19, by decide⟩,99), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72)]⟩,
  ⟨(84/5), [(⟨15, by decide⟩,63), (⟨5, by decide⟩,9), (⟨10, by decide⟩,30), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨19, by decide⟩,99), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72)]⟩,
  ⟨(219/13), [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨19, by decide⟩,99), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64)]⟩
]
private theorem ramseyCells20Part54_checked :
    ramseyCellCheck 29 7 7 (219/13) (⟨0, by decide⟩ : Fin 20) (116/7)
      ramseyCells20Part54 = true := by decide +kernel

private def ramseyCells20Part55 : List (RamseyCell 20) := [
  ⟨(253/15), [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨4, by decide⟩,7), (⟨19, by decide⟩,99), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64)]⟩,
  ⟨(135/8), [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64)]⟩,
  ⟨(237/14), [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨16, by decide⟩,72), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64)]⟩,
  ⟨17, [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨4, by decide⟩,7), (⟨6, by decide⟩,13), (⟨16, by decide⟩,72), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64)]⟩,
  ⟨(222/13), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨16, by decide⟩,72), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨15, by decide⟩,64), (⟨10, by decide⟩,31)]⟩,
  ⟨(205/12), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨16, by decide⟩,72), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(188/11), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨6, by decide⟩,13), (⟨16, by decide⟩,72), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(171/10), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨1, by decide⟩,1), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨6, by decide⟩,13), (⟨16, by decide⟩,72), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(291/17), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨1, by decide⟩,1), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(120/7), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨1, by decide⟩,1), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨15, by decide⟩,64), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩
]
private theorem ramseyCells20Part55_checked :
    ramseyCellCheck 29 7 7 (120/7) (⟨0, by decide⟩ : Fin 20) (219/13)
      ramseyCells20Part55 = true := by decide +kernel

private def ramseyCells20Part56 : List (RamseyCell 20) := [
  ⟨(103/6), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨1, by decide⟩,1), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(275/16), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨18, by decide⟩,89), (⟨12, by decide⟩,42), (⟨1, by decide⟩,1), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(86/5), [(⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨18, by decide⟩,89), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31)]⟩,
  ⟨(155/9), [(⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨18, by decide⟩,89), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10)]⟩,
  ⟨(190/11), [(⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨18, by decide⟩,89), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10)]⟩,
  ⟨(121/7), [(⟨7, by decide⟩,16), (⟨3, by decide⟩,4), (⟨18, by decide⟩,89), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨15, by decide⟩,64), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10)]⟩,
  ⟨(52/3), [(⟨3, by decide⟩,4), (⟨18, by decide⟩,89), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨6, by decide⟩,13), (⟨15, by decide⟩,64), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17)]⟩,
  ⟨(139/8), [(⟨18, by decide⟩,89), (⟨3, by decide⟩,4), (⟨12, by decide⟩,42), (⟨9, by decide⟩,25), (⟨17, by decide⟩,80), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17)]⟩,
  ⟨(313/18), [(⟨18, by decide⟩,89), (⟨3, by decide⟩,4), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17)]⟩,
  ⟨(87/5), [(⟨3, by decide⟩,4), (⟨12, by decide⟩,42), (⟨17, by decide⟩,80), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨18, by decide⟩,90)]⟩
]
private theorem ramseyCells20Part56_checked :
    ramseyCellCheck 29 7 7 (87/5) (⟨0, by decide⟩ : Fin 20) (120/7)
      ramseyCells20Part56 = true := by decide +kernel

private def ramseyCells20Part57 : List (RamseyCell 20) := [
  ⟨(122/7), [(⟨3, by decide⟩,4), (⟨17, by decide⟩,80), (⟨12, by decide⟩,42), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨18, by decide⟩,90)]⟩,
  ⟨(157/9), [(⟨17, by decide⟩,80), (⟨3, by decide⟩,4), (⟨12, by decide⟩,42), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨18, by decide⟩,90)]⟩,
  ⟨(192/11), [(⟨17, by decide⟩,80), (⟨12, by decide⟩,42), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨18, by decide⟩,90)]⟩,
  ⟨(227/13), [(⟨17, by decide⟩,80), (⟨12, by decide⟩,42), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨5, by decide⟩,10), (⟨18, by decide⟩,90), (⟨7, by decide⟩,17)]⟩,
  ⟨(297/17), [(⟨17, by decide⟩,80), (⟨12, by decide⟩,42), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17)]⟩,
  ⟨(35/2), [(⟨12, by decide⟩,42), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨17, by decide⟩,81)]⟩,
  ⟨(158/9), [(⟨9, by decide⟩,25), (⟨3, by decide⟩,4), (⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,90), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨17, by decide⟩,81), (⟨12, by decide⟩,43)]⟩,
  ⟨(211/12), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,90), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨17, by decide⟩,81), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26)]⟩,
  ⟨(88/5), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,90), (⟨7, by decide⟩,17), (⟨17, by decide⟩,81), (⟨5, by decide⟩,10), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26)]⟩,
  ⟨(53/3), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26)]⟩
]
private theorem ramseyCells20Part57_checked :
    ramseyCellCheck 29 7 7 (53/3) (⟨0, by decide⟩ : Fin 20) (87/5)
      ramseyCells20Part57 = true := by decide +kernel

private def ramseyCells20Part58 : List (RamseyCell 20) := [
  ⟨(283/16), [(⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(230/13), [(⟨11, by decide⟩,36), (⟨1, by decide⟩,1), (⟨14, by decide⟩,56), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨2, by decide⟩,3), (⟨17, by decide⟩,81), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(124/7), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨1, by decide⟩,1), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨2, by decide⟩,3), (⟨17, by decide⟩,81), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨12, by decide⟩,43), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(89/5), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨1, by decide⟩,1), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨2, by decide⟩,3), (⟨17, by decide⟩,81), (⟨7, by decide⟩,17), (⟨12, by decide⟩,43), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(143/8), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨1, by decide⟩,1), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(161/9), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨1, by decide⟩,1), (⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(197/11), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨19, by decide⟩,99), (⟨1, by decide⟩,1), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(251/14), [(⟨14, by decide⟩,56), (⟨19, by decide⟩,99), (⟨1, by decide⟩,1), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,37)]⟩,
  ⟨18, [(⟨14, by decide⟩,56), (⟨19, by decide⟩,99), (⟨1, by decide⟩,1), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨18, by decide⟩,90), (⟨4, by decide⟩,7), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,37)]⟩,
  ⟨(235/13), [(⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨17, by decide⟩,81), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨14, by decide⟩,57)]⟩
]
private theorem ramseyCells20Part58_checked :
    ramseyCellCheck 29 7 7 (235/13) (⟨0, by decide⟩ : Fin 20) (53/3)
      ramseyCells20Part58 = true := by decide +kernel

private def ramseyCells20Part59 : List (RamseyCell 20) := [
  ⟨(217/12), [(⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨14, by decide⟩,57)]⟩,
  ⟨(199/11), [(⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨18, by decide⟩,90), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨14, by decide⟩,57)]⟩,
  ⟨(181/10), [(⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨8, by decide⟩,21), (⟨18, by decide⟩,90), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨3, by decide⟩,5)]⟩,
  ⟨(344/19), [(⟨19, by decide⟩,99), (⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨3, by decide⟩,5)]⟩,
  ⟨(127/7), [(⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨3, by decide⟩,5), (⟨19, by decide⟩,100)]⟩,
  ⟨(291/16), [(⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨17, by decide⟩,81), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨3, by decide⟩,5), (⟨19, by decide⟩,100)]⟩,
  ⟨(91/5), [(⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨17, by decide⟩,81), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨2, by decide⟩,3), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5)]⟩,
  ⟨(274/15), [(⟨13, by decide⟩,49), (⟨1, by decide⟩,1), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨17, by decide⟩,81), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5)]⟩,
  ⟨(201/11), [(⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨17, by decide⟩,81), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5)]⟩,
  ⟨(128/7), [(⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨17, by decide⟩,81), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,26), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5)]⟩
]
private theorem ramseyCells20Part59_checked :
    ramseyCellCheck 29 7 7 (128/7) (⟨0, by decide⟩ : Fin 20) (235/13)
      ramseyCells20Part59 = true := by decide +kernel

private def ramseyCells20Part60 : List (RamseyCell 20) := [
  ⟨(238/13), [(⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨17, by decide⟩,81), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5)]⟩,
  ⟨(55/3), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨8, by decide⟩,21), (⟨17, by decide⟩,81), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(147/8), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨19, by decide⟩,100), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(92/5), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(129/7), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(166/9), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨19, by decide⟩,100), (⟨5, by decide⟩,10), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(314/17), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(37/2), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨19, by decide⟩,100), (⟨2, by decide⟩,3), (⟨14, by decide⟩,57), (⟨5, by decide⟩,10), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨(167/9), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨2, by decide⟩,3), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨13, by decide⟩,50), (⟨3, by decide⟩,5), (⟨16, by decide⟩,73)]⟩,
  ⟨(223/12), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨13, by decide⟩,50), (⟨3, by decide⟩,5), (⟨16, by decide⟩,73)]⟩
]
private theorem ramseyCells20Part60_checked :
    ramseyCellCheck 29 7 7 (223/12) (⟨0, by decide⟩ : Fin 20) (128/7)
      ramseyCells20Part60 = true := by decide +kernel

private def ramseyCells20Part61 : List (RamseyCell 20) := [
  ⟨(93/5), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨19, by decide⟩,100), (⟨7, by decide⟩,17), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨13, by decide⟩,50), (⟨3, by decide⟩,5), (⟨16, by decide⟩,73)]⟩,
  ⟨(56/3), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨2, by decide⟩,3), (⟨5, by decide⟩,10), (⟨13, by decide⟩,50), (⟨3, by decide⟩,5), (⟨16, by decide⟩,73)]⟩,
  ⟨(243/13), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨3, by decide⟩,5), (⟨16, by decide⟩,73)]⟩,
  ⟨(131/7), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨14, by decide⟩,57), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5)]⟩,
  ⟨(281/15), [(⟨15, by decide⟩,64), (⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨14, by decide⟩,57), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5)]⟩,
  ⟨(94/5), [(⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨14, by decide⟩,57), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5), (⟨15, by decide⟩,65)]⟩,
  ⟨(320/17), [(⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨19, by decide⟩,100), (⟨4, by decide⟩,7), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5), (⟨15, by decide⟩,65)]⟩,
  ⟨(208/11), [(⟨18, by decide⟩,90), (⟨1, by decide⟩,1), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨19, by decide⟩,100), (⟨4, by decide⟩,7), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5), (⟨15, by decide⟩,65)]⟩,
  ⟨19, [(⟨18, by decide⟩,90), (⟨1, by decide⟩,1), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨19, by decide⟩,100), (⟨4, by decide⟩,7), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨13, by decide⟩,50), (⟨2, by decide⟩,3), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5), (⟨15, by decide⟩,65)]⟩,
  ⟨(248/13), [(⟨17, by decide⟩,81), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨5, by decide⟩,10), (⟨16, by decide⟩,73), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91)]⟩
]
private theorem ramseyCells20Part61_checked :
    ramseyCellCheck 29 7 7 (248/13) (⟨0, by decide⟩ : Fin 20) (223/12)
      ramseyCells20Part61 = true := by decide +kernel

private def ramseyCells20Part62 : List (RamseyCell 20) := [
  ⟨(210/11), [(⟨17, by decide⟩,81), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨19, by decide⟩,100), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨5, by decide⟩,10), (⟨16, by decide⟩,73), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91)]⟩,
  ⟨(134/7), [(⟨17, by decide⟩,81), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨19, by decide⟩,100), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91)]⟩,
  ⟨(326/17), [(⟨17, by decide⟩,81), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨19, by decide⟩,100), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91)]⟩,
  ⟨(96/5), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨19, by decide⟩,100), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91), (⟨17, by decide⟩,82)]⟩,
  ⟨(289/15), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨19, by decide⟩,100), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨4, by decide⟩,7), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91), (⟨17, by decide⟩,82)]⟩,
  ⟨(212/11), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨19, by decide⟩,100), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨4, by decide⟩,7), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(135/7), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨19, by decide⟩,100), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨4, by decide⟩,7), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(251/13), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨19, by decide⟩,100), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(58/3), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨19, by decide⟩,100), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨5, by decide⟩,10), (⟨15, by decide⟩,65), (⟨2, by decide⟩,3), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(175/9), [(⟨1, by decide⟩,1), (⟨19, by decide⟩,100), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,17), (⟨16, by decide⟩,73), (⟨13, by decide⟩,50), (⟨5, by decide⟩,10), (⟨15, by decide⟩,65), (⟨2, by decide⟩,3), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩
]
private theorem ramseyCells20Part62_checked :
    ramseyCellCheck 29 7 7 (175/9) (⟨0, by decide⟩ : Fin 20) (248/13)
      ramseyCells20Part62 = true := by decide +kernel

private def ramseyCells20Part63 : List (RamseyCell 20) := [
  ⟨(39/2), [(⟨1, by decide⟩,1), (⟨19, by decide⟩,100), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨4, by decide⟩,7), (⟨16, by decide⟩,73), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨5, by decide⟩,10), (⟨15, by decide⟩,65), (⟨2, by decide⟩,3), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(176/9), [(⟨19, by decide⟩,100), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨16, by decide⟩,73), (⟨4, by decide⟩,7), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨5, by decide⟩,10), (⟨18, by decide⟩,91), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5)]⟩,
  ⟨(373/19), [(⟨19, by decide⟩,100), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨16, by decide⟩,73), (⟨13, by decide⟩,50), (⟨4, by decide⟩,7), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨5, by decide⟩,10), (⟨18, by decide⟩,91), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5)]⟩,
  ⟨(59/3), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨16, by decide⟩,73), (⟨13, by decide⟩,50), (⟨4, by decide⟩,7), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨5, by decide⟩,10), (⟨18, by decide⟩,91), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(256/13), [(⟨10, by decide⟩,31), (⟨1, by decide⟩,1), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨16, by decide⟩,73), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨5, by decide⟩,10), (⟨18, by decide⟩,91), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(138/7), [(⟨10, by decide⟩,31), (⟨1, by decide⟩,1), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨16, by decide⟩,73), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(217/11), [(⟨10, by decide⟩,31), (⟨1, by decide⟩,1), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨16, by decide⟩,73), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(296/15), [(⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨1, by decide⟩,1), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨16, by decide⟩,73), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨17, by decide⟩,82), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(99/5), [(⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨1, by decide⟩,1), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨16, by decide⟩,73), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(139/7), [(⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨1, by decide⟩,1), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩
]
private theorem ramseyCells20Part63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (175/9)
      ramseyCells20Part63 = true := by decide +kernel

private def ramseyCells20Part64 : List (RamseyCell 20) := [
  ⟨(199/10), [(⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101)]⟩,
  ⟨(219/11), [(⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101), (⟨10, by decide⟩,32)]⟩,
  ⟨(239/12), [(⟨12, by decide⟩,43), (⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨4, by decide⟩,7), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101), (⟨10, by decide⟩,32)]⟩,
  ⟨(259/13), [(⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨4, by decide⟩,7), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101), (⟨10, by decide⟩,32), (⟨12, by decide⟩,44)]⟩,
  ⟨20, [(⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨4, by decide⟩,7), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101), (⟨10, by decide⟩,32), (⟨12, by decide⟩,44)]⟩,
  ⟨(281/14), [(⟨14, by decide⟩,57), (⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨18, by decide⟩,91), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨19, by decide⟩,101), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32)]⟩,
  ⟨(221/11), [(⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨18, by decide⟩,91), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨19, by decide⟩,101), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58)]⟩,
  ⟨(161/8), [(⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨19, by decide⟩,101), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58)]⟩,
  ⟨(343/17), [(⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨19, by decide⟩,101), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩,
  ⟨(101/5), [(⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩
]
private theorem ramseyCells20Part64_checked :
    ramseyCellCheck 29 7 7 (101/5) (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64 = true := by decide +kernel

private def ramseyCells20Part65 : List (RamseyCell 20) := [
  ⟨(142/7), [(⟨16, by decide⟩,73), (⟨1, by decide⟩,1), (⟨11, by decide⟩,37), (⟨6, by decide⟩,13), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩,
  ⟨(264/13), [(⟨16, by decide⟩,73), (⟨1, by decide⟩,1), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩,
  ⟨(325/16), [(⟨16, by decide⟩,73), (⟨1, by decide⟩,1), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩,
  ⟨(61/3), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22), (⟨16, by decide⟩,74)]⟩,
  ⟨(102/5), [(⟨1, by decide⟩,1), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨18, by decide⟩,91), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22), (⟨16, by decide⟩,74)]⟩,
  ⟨(245/12), [(⟨11, by decide⟩,37), (⟨1, by decide⟩,1), (⟨13, by decide⟩,50), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨18, by decide⟩,91), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22), (⟨16, by decide⟩,74)]⟩,
  ⟨(184/9), [(⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨18, by decide⟩,91), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22), (⟨16, by decide⟩,74)]⟩,
  ⟨(41/2), [(⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨18, by decide⟩,91), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨7, by decide⟩,17), (⟨17, by decide⟩,82), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22), (⟨16, by decide⟩,74)]⟩,
  ⟨(349/17), [(⟨13, by decide⟩,50), (⟨11, by decide⟩,37), (⟨1, by decide⟩,1), (⟨18, by decide⟩,91), (⟨6, by decide⟩,13), (⟨15, by decide⟩,65), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22)]⟩,
  ⟨(267/13), [(⟨13, by decide⟩,50), (⟨11, by decide⟩,37), (⟨18, by decide⟩,91), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨15, by decide⟩,65), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22)]⟩
]
private theorem ramseyCells20Part65_checked :
    ramseyCellCheck 29 7 7 (267/13) (⟨0, by decide⟩ : Fin 20) (101/5)
      ramseyCells20Part65 = true := by decide +kernel

private def ramseyCells20Part66 : List (RamseyCell 20) := [
  ⟨(226/11), [(⟨11, by decide⟩,37), (⟨18, by decide⟩,91), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨15, by decide⟩,65), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51)]⟩,
  ⟨(185/9), [(⟨18, by decide⟩,91), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨15, by decide⟩,65), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38)]⟩,
  ⟨(144/7), [(⟨18, by decide⟩,91), (⟨1, by decide⟩,1), (⟨15, by decide⟩,65), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38)]⟩,
  ⟨(103/5), [(⟨18, by decide⟩,91), (⟨15, by decide⟩,65), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38)]⟩,
  ⟨(371/18), [(⟨18, by decide⟩,91), (⟨15, by decide⟩,65), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38)]⟩,
  ⟨(165/8), [(⟨15, by decide⟩,65), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨18, by decide⟩,92)]⟩,
  ⟨(62/3), [(⟨15, by decide⟩,65), (⟨6, by decide⟩,13), (⟨9, by decide⟩,26), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨18, by decide⟩,92)]⟩,
  ⟨(145/7), [(⟨9, by decide⟩,26), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨3, by decide⟩,5), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨18, by decide⟩,92), (⟨15, by decide⟩,66)]⟩,
  ⟨(228/11), [(⟨9, by decide⟩,26), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨3, by decide⟩,5), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨18, by decide⟩,92), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66)]⟩,
  ⟨(311/15), [(⟨9, by decide⟩,26), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨18, by decide⟩,92), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66)]⟩
]
private theorem ramseyCells20Part66_checked :
    ramseyCellCheck 29 7 7 (311/15) (⟨0, by decide⟩ : Fin 20) (267/13)
      ramseyCells20Part66 = true := by decide +kernel

private def ramseyCells20Part67 : List (RamseyCell 20) := [
  ⟨(187/9), [(⟨9, by decide⟩,26), (⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨18, by decide⟩,92), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66)]⟩,
  ⟨(104/5), [(⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨18, by decide⟩,92), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27)]⟩,
  ⟨(333/16), [(⟨6, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27)]⟩,
  ⟨(125/6), [(⟨6, by decide⟩,13), (⟨17, by decide⟩,82), (⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27)]⟩,
  ⟨(146/7), [(⟨17, by decide⟩,82), (⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨3, by decide⟩,5), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(355/17), [(⟨17, by decide⟩,82), (⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(209/10), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨17, by decide⟩,83)]⟩,
  ⟨(230/11), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨2, by decide⟩,3), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨17, by decide⟩,83)]⟩,
  ⟨(251/12), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨2, by decide⟩,3), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨17, by decide⟩,83), (⟨6, by decide⟩,14)]⟩,
  ⟨(272/13), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨2, by decide⟩,3), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨17, by decide⟩,83), (⟨6, by decide⟩,14)]⟩
]
private theorem ramseyCells20Part67_checked :
    ramseyCellCheck 29 7 7 (272/13) (⟨0, by decide⟩ : Fin 20) (311/15)
      ramseyCells20Part67 = true := by decide +kernel

private def ramseyCells20Part68 : List (RamseyCell 20) := [
  ⟨21, [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨2, by decide⟩,3), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨17, by decide⟩,83), (⟨6, by decide⟩,14)]⟩,
  ⟨(295/14), [(⟨1, by decide⟩,1), (⟨19, by decide⟩,101), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨2, by decide⟩,3), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(190/9), [(⟨1, by decide⟩,1), (⟨19, by decide⟩,101), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨2, by decide⟩,3), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(169/8), [(⟨19, by decide⟩,101), (⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨2, by decide⟩,3), (⟨10, by decide⟩,32), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(402/19), [(⟨19, by decide⟩,101), (⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14)]⟩,
  ⟨(106/5), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨19, by decide⟩,102)]⟩,
  ⟨(149/7), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨18, by decide⟩,92), (⟨3, by decide⟩,5), (⟨13, by decide⟩,51), (⟨8, by decide⟩,22), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨19, by decide⟩,102)]⟩,
  ⟨(277/13), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨18, by decide⟩,92), (⟨3, by decide⟩,5), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨19, by decide⟩,102)]⟩,
  ⟨(341/16), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨18, by decide⟩,92), (⟨3, by decide⟩,5), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14)]⟩,
  ⟨(64/3), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨18, by decide⟩,92), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14)]⟩
]
private theorem ramseyCells20Part68_checked :
    ramseyCellCheck 29 7 7 (64/3) (⟨0, by decide⟩ : Fin 20) (272/13)
      ramseyCells20Part68 = true := by decide +kernel

private def ramseyCells20Part69 : List (RamseyCell 20) := [
  ⟨(107/5), [(⟨7, by decide⟩,17), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨18, by decide⟩,92), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14)]⟩,
  ⟨(257/12), [(⟨7, by decide⟩,17), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨18, by decide⟩,92), (⟨2, by decide⟩,3), (⟨13, by decide⟩,51), (⟨3, by decide⟩,5), (⟨15, by decide⟩,66), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14)]⟩,
  ⟨(150/7), [(⟨7, by decide⟩,17), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨18, by decide⟩,92), (⟨2, by decide⟩,3), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14)]⟩,
  ⟨(43/2), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨18, by decide⟩,92), (⟨2, by decide⟩,3), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨9, by decide⟩,27), (⟨19, by decide⟩,102), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(280/13), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(237/11), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨2, by decide⟩,3), (⟨13, by decide⟩,51), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(194/9), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(151/7), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨17, by decide⟩,83), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(108/5), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨17, by decide⟩,83), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(173/8), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨17, by decide⟩,83), (⟨8, by decide⟩,22), (⟨3, by decide⟩,5), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩
]
private theorem ramseyCells20Part69_checked :
    ramseyCellCheck 29 7 7 (173/8) (⟨0, by decide⟩ : Fin 20) (64/3)
      ramseyCells20Part69 = true := by decide +kernel

private def ramseyCells20Part70 : List (RamseyCell 20) := [
  ⟨(65/3), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨17, by decide⟩,83), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨3, by decide⟩,5), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(239/11), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨5, by decide⟩,10), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨2, by decide⟩,3), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨3, by decide⟩,5), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(196/9), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨2, by decide⟩,3), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨3, by decide⟩,5), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(349/16), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨2, by decide⟩,3), (⟨8, by decide⟩,22), (⟨3, by decide⟩,5), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(131/6), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨2, by decide⟩,3), (⟨8, by decide⟩,22), (⟨19, by decide⟩,102), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(153/7), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨5, by decide⟩,10), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨19, by decide⟩,102), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(372/17), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨19, by decide⟩,102), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(219/10), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨19, by decide⟩,102), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(241/11), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,58), (⟨4, by decide⟩,7), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨19, by decide⟩,102), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(263/12), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,58), (⟨4, by decide⟩,7), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩
]
private theorem ramseyCells20Part70_checked :
    ramseyCellCheck 29 7 7 (263/12) (⟨0, by decide⟩ : Fin 20) (173/8)
      ramseyCells20Part70 = true := by decide +kernel

private def ramseyCells20Part71 : List (RamseyCell 20) := [
  ⟨(285/13), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨4, by decide⟩,7), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨22, [(⟨1, by decide⟩,1), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨4, by decide⟩,7), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨17, by decide⟩,83), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18)]⟩,
  ⟨(309/14), [(⟨16, by decide⟩,74), (⟨14, by decide⟩,58), (⟨4, by decide⟩,7), (⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨1, by decide⟩,2)]⟩,
  ⟨(177/8), [(⟨16, by decide⟩,74), (⟨14, by decide⟩,58), (⟨18, by decide⟩,92), (⟨4, by decide⟩,7), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨1, by decide⟩,2)]⟩,
  ⟨(332/15), [(⟨14, by decide⟩,58), (⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨1, by decide⟩,2), (⟨16, by decide⟩,75)]⟩,
  ⟨(155/7), [(⟨14, by decide⟩,58), (⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨1, by decide⟩,2)]⟩,
  ⟨(288/13), [(⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨1, by decide⟩,2), (⟨14, by decide⟩,59)]⟩,
  ⟨(111/5), [(⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨1, by decide⟩,2)]⟩,
  ⟨(200/9), [(⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨10, by decide⟩,32), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨1, by decide⟩,2)]⟩,
  ⟨(378/17), [(⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨10, by decide⟩,32), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨1, by decide⟩,2), (⟨18, by decide⟩,93)]⟩
]
private theorem ramseyCells20Part71_checked :
    ramseyCellCheck 29 7 7 (378/17) (⟨0, by decide⟩ : Fin 20) (263/12)
      ramseyCells20Part71 = true := by decide +kernel

private def ramseyCells20Part72 : List (RamseyCell 20) := [
  ⟨(156/7), [(⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨10, by decide⟩,32), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨1, by decide⟩,2)]⟩,
  ⟨(67/3), [(⟨12, by decide⟩,44), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨1, by decide⟩,2)]⟩,
  ⟨(246/11), [(⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨1, by decide⟩,2), (⟨12, by decide⟩,45)]⟩,
  ⟨(112/5), [(⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(269/12), [(⟨4, by decide⟩,7), (⟨15, by decide⟩,66), (⟨5, by decide⟩,10), (⟨17, by decide⟩,83), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(157/7), [(⟨4, by decide⟩,7), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(45/2), [(⟨4, by decide⟩,7), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨18, by decide⟩,93), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(293/13), [(⟨4, by decide⟩,7), (⟨17, by decide⟩,83), (⟨15, by decide⟩,66), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨19, by decide⟩,102), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(248/11), [(⟨17, by decide⟩,83), (⟨4, by decide⟩,7), (⟨15, by decide⟩,66), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨19, by decide⟩,102), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(203/9), [(⟨17, by decide⟩,83), (⟨15, by decide⟩,66), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨19, by decide⟩,102), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part72_checked :
    ramseyCellCheck 29 7 7 (203/9) (⟨0, by decide⟩ : Fin 20) (378/17)
      ramseyCells20Part72 = true := by decide +kernel

private def ramseyCells20Part73 : List (RamseyCell 20) := [
  ⟨(158/7), [(⟨17, by decide⟩,83), (⟨15, by decide⟩,66), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨19, by decide⟩,102), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(384/17), [(⟨17, by decide⟩,83), (⟨15, by decide⟩,66), (⟨4, by decide⟩,7), (⟨19, by decide⟩,102), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(113/5), [(⟨15, by decide⟩,66), (⟨4, by decide⟩,7), (⟨19, by decide⟩,102), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2), (⟨17, by decide⟩,84)]⟩,
  ⟨(181/8), [(⟨4, by decide⟩,7), (⟨19, by decide⟩,102), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67)]⟩,
  ⟨(317/14), [(⟨4, by decide⟩,7), (⟨19, by decide⟩,102), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨1, by decide⟩,2), (⟨15, by decide⟩,67)]⟩,
  ⟨(68/3), [(⟨4, by decide⟩,7), (⟨19, by decide⟩,102), (⟨10, by decide⟩,32), (⟨13, by decide⟩,51), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨1, by decide⟩,2)]⟩,
  ⟨(431/19), [(⟨19, by decide⟩,102), (⟨4, by decide⟩,7), (⟨13, by decide⟩,51), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨7, by decide⟩,18), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨1, by decide⟩,2)]⟩,
  ⟨(409/18), [(⟨4, by decide⟩,7), (⟨13, by decide⟩,51), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨7, by decide⟩,18), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨1, by decide⟩,2), (⟨19, by decide⟩,103)]⟩,
  ⟨(250/11), [(⟨4, by decide⟩,7), (⟨13, by decide⟩,51), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨7, by decide⟩,18), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2)]⟩,
  ⟨(91/4), [(⟨4, by decide⟩,7), (⟨13, by decide⟩,51), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part73_checked :
    ramseyCellCheck 29 7 7 (91/4) (⟨0, by decide⟩ : Fin 20) (203/9)
      ramseyCells20Part73 = true := by decide +kernel

private def ramseyCells20Part74 : List (RamseyCell 20) := [
  ⟨(296/13), [(⟨13, by decide⟩,51), (⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2), (⟨4, by decide⟩,8)]⟩,
  ⟨(205/9), [(⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2), (⟨4, by decide⟩,8), (⟨13, by decide⟩,52)]⟩,
  ⟨(114/5), [(⟨10, by decide⟩,32), (⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2), (⟨13, by decide⟩,52), (⟨4, by decide⟩,8)]⟩,
  ⟨(137/6), [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨1, by decide⟩,2), (⟨13, by decide⟩,52), (⟨4, by decide⟩,8), (⟨10, by decide⟩,33)]⟩,
  ⟨(160/7), [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨7, by decide⟩,18), (⟨14, by decide⟩,59), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨13, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8)]⟩,
  ⟨(206/9), [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨13, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8)]⟩,
  ⟨(229/10), [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨1, by decide⟩,2), (⟨4, by decide⟩,8)]⟩,
  ⟨(275/12), [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨16, by decide⟩,75), (⟨6, by decide⟩,14), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨1, by decide⟩,2), (⟨4, by decide⟩,8)]⟩,
  ⟨23, [(⟨5, by decide⟩,10), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨6, by decide⟩,14), (⟨14, by decide⟩,59), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨19, by decide⟩,103), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨1, by decide⟩,2), (⟨4, by decide⟩,8)]⟩,
  ⟨(185/8), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨6, by decide⟩,14), (⟨14, by decide⟩,59), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩
]
private theorem ramseyCells20Part74_checked :
    ramseyCellCheck 29 7 7 (185/8) (⟨0, by decide⟩ : Fin 20) (91/4)
      ramseyCells20Part74 = true := by decide +kernel

private def ramseyCells20Part75 : List (RamseyCell 20) := [
  ⟨(347/15), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨18, by decide⟩,93), (⟨2, by decide⟩,3), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩,
  ⟨(162/7), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩,
  ⟨(301/13), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨3, by decide⟩,5), (⟨16, by decide⟩,75), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩,
  ⟨(255/11), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩,
  ⟨(116/5), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11), (⟨11, by decide⟩,39)]⟩,
  ⟨(93/4), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨12, by decide⟩,45), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11), (⟨11, by decide⟩,39)]⟩,
  ⟨(163/7), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨12, by decide⟩,45), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨11, by decide⟩,39)]⟩,
  ⟨(233/10), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨11, by decide⟩,39)]⟩,
  ⟨(70/3), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨11, by decide⟩,39), (⟨1, by decide⟩,2)]⟩,
  ⟨(257/11), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨3, by decide⟩,5), (⟨14, by decide⟩,59), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part75_checked :
    ramseyCellCheck 29 7 7 (257/11) (⟨0, by decide⟩ : Fin 20) (185/8)
      ramseyCells20Part75 = true := by decide +kernel

private def ramseyCells20Part76 : List (RamseyCell 20) := [
  ⟨(117/5), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(281/12), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨17, by decide⟩,84), (⟨7, by decide⟩,18), (⟨19, by decide⟩,103), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(164/7), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(47/2), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(306/13), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(259/11), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨19, by decide⟩,103), (⟨6, by decide⟩,14), (⟨17, by decide⟩,84), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(401/17), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(118/5), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨19, by decide⟩,103), (⟨2, by decide⟩,3), (⟨17, by decide⟩,84), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(189/8), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨3, by decide⟩,5), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨12, by decide⟩,45), (⟨7, by decide⟩,18), (⟨15, by decide⟩,67), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(331/14), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨3, by decide⟩,5), (⟨17, by decide⟩,84), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part76_checked :
    ramseyCellCheck 29 7 7 (331/14) (⟨0, by decide⟩ : Fin 20) (257/11)
      ramseyCells20Part76 = true := by decide +kernel

private def ramseyCells20Part77 : List (RamseyCell 20) := [
  ⟨(71/3), [(⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨18, by decide⟩,93), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨12, by decide⟩,45), (⟨15, by decide⟩,67), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(95/4), [(⟨8, by decide⟩,22), (⟨18, by decide⟩,93), (⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨6, by decide⟩,14), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2)]⟩,
  ⟨(309/13), [(⟨18, by decide⟩,93), (⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23)]⟩,
  ⟨(214/9), [(⟨18, by decide⟩,93), (⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨15, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,45), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23)]⟩,
  ⟨(119/5), [(⟨18, by decide⟩,93), (⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨15, by decide⟩,67), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨12, by decide⟩,45), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23)]⟩,
  ⟨(143/6), [(⟨18, by decide⟩,93), (⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨3, by decide⟩,5), (⟨15, by decide⟩,67), (⟨6, by decide⟩,14), (⟨12, by decide⟩,45), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23)]⟩,
  ⟨(167/7), [(⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨3, by decide⟩,5), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23), (⟨18, by decide⟩,94)]⟩,
  ⟨(215/9), [(⟨16, by decide⟩,75), (⟨9, by decide⟩,27), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨3, by decide⟩,5), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23), (⟨18, by decide⟩,94)]⟩,
  ⟨(239/10), [(⟨16, by decide⟩,75), (⟨9, by decide⟩,27), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23), (⟨18, by decide⟩,94)]⟩,
  ⟨(383/16), [(⟨16, by decide⟩,75), (⟨9, by decide⟩,27), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨18, by decide⟩,94), (⟨8, by decide⟩,23)]⟩
]
private theorem ramseyCells20Part77_checked :
    ramseyCellCheck 29 7 7 (383/16) (⟨0, by decide⟩ : Fin 20) (331/14)
      ramseyCells20Part77 = true := by decide +kernel

private def ramseyCells20Part78 : List (RamseyCell 20) := [
  ⟨(407/17), [(⟨9, by decide⟩,27), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨18, by decide⟩,94), (⟨8, by decide⟩,23), (⟨16, by decide⟩,76)]⟩,
  ⟨24, [(⟨9, by decide⟩,27), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨18, by decide⟩,94), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23), (⟨16, by decide⟩,76)]⟩,
  ⟨(361/15), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨2, by decide⟩,3), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨18, by decide⟩,94), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨16, by decide⟩,76), (⟨9, by decide⟩,28)]⟩,
  ⟨(193/8), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨2, by decide⟩,3), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨18, by decide⟩,94), (⟨8, by decide⟩,23), (⟨16, by decide⟩,76), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(169/7), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨2, by decide⟩,3), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(314/13), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨2, by decide⟩,3), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨5, by decide⟩,11), (⟨18, by decide⟩,94), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(266/11), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨2, by decide⟩,3), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(121/5), [(⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(460/19), [(⟨19, by decide⟩,103), (⟨14, by decide⟩,59), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28)]⟩,
  ⟨(339/14), [(⟨14, by decide⟩,59), (⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28), (⟨19, by decide⟩,104)]⟩
]
private theorem ramseyCells20Part78_checked :
    ramseyCellCheck 29 7 7 (339/14) (⟨0, by decide⟩ : Fin 20) (383/16)
      ramseyCells20Part78 = true := by decide +kernel

private def ramseyCells20Part79 : List (RamseyCell 20) := [
  ⟨(97/4), [(⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨3, by decide⟩,5), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨1, by decide⟩,2), (⟨9, by decide⟩,28), (⟨19, by decide⟩,104), (⟨14, by decide⟩,60)]⟩,
  ⟨(413/17), [(⟨17, by decide⟩,84), (⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨19, by decide⟩,104), (⟨14, by decide⟩,60)]⟩,
  ⟨(243/10), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨13, by decide⟩,52), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨19, by decide⟩,104), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85)]⟩,
  ⟨(73/3), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,76), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨19, by decide⟩,104), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85)]⟩,
  ⟨(268/11), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨13, by decide⟩,52), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨5, by decide⟩,11), (⟨16, by decide⟩,76), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨19, by decide⟩,104), (⟨1, by decide⟩,2), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85)]⟩,
  ⟨(317/13), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨13, by decide⟩,52), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨19, by decide⟩,104), (⟨1, by decide⟩,2), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85)]⟩,
  ⟨(122/5), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨13, by decide⟩,52), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨19, by decide⟩,104), (⟨14, by decide⟩,60), (⟨1, by decide⟩,2), (⟨17, by decide⟩,85)]⟩,
  ⟨(171/7), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨13, by decide⟩,52), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨19, by decide⟩,104), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨1, by decide⟩,2), (⟨17, by decide⟩,85)]⟩,
  ⟨(391/16), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨19, by decide⟩,104), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨1, by decide⟩,2), (⟨17, by decide⟩,85)]⟩,
  ⟨(368/15), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨19, by decide⟩,104), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part79_checked :
    ramseyCellCheck 29 7 7 (368/15) (⟨0, by decide⟩ : Fin 20) (339/14)
      ramseyCells20Part79 = true := by decide +kernel

private def ramseyCells20Part80 : List (RamseyCell 20) := [
  ⟨(270/11), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨19, by decide⟩,104), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(123/5), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨19, by decide⟩,104), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(197/8), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨19, by decide⟩,104), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨17, by decide⟩,85), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(345/14), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨19, by decide⟩,104), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(74/3), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(173/7), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨1, by decide⟩,2), (⟨15, by decide⟩,68)]⟩,
  ⟨(99/4), [(⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2)]⟩,
  ⟨(322/13), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(223/9), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨8, by decide⟩,23), (⟨17, by decide⟩,85), (⟨4, by decide⟩,8), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(124/5), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨17, by decide⟩,85), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨14, by decide⟩,60), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩
]
private theorem ramseyCells20Part80_checked :
    ramseyCellCheck 29 7 7 (124/5) (⟨0, by decide⟩ : Fin 20) (368/15)
      ramseyCells20Part80 = true := by decide +kernel

private def ramseyCells20Part81 : List (RamseyCell 20) := [
  ⟨(149/6), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨5, by decide⟩,11), (⟨17, by decide⟩,85), (⟨8, by decide⟩,23), (⟨14, by decide⟩,60), (⟨4, by decide⟩,8), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(174/7), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨5, by decide⟩,11), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(224/9), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨18, by decide⟩,94), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨5, by decide⟩,11), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(399/16), [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨2, by decide⟩,3), (⟨18, by decide⟩,94), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨5, by decide⟩,11), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨25, [(⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨10, by decide⟩,33), (⟨18, by decide⟩,94), (⟨2, by decide⟩,3), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨5, by decide⟩,11), (⟨8, by decide⟩,23), (⟨4, by decide⟩,8), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨1, by decide⟩,2), (⟨12, by decide⟩,46)]⟩,
  ⟨(376/15), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨3, by decide⟩,5), (⟨18, by decide⟩,94), (⟨11, by decide⟩,39), (⟨2, by decide⟩,3), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨4, by decide⟩,8), (⟨15, by decide⟩,68), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩,
  ⟨(201/8), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨18, by decide⟩,94), (⟨3, by decide⟩,5), (⟨11, by decide⟩,39), (⟨2, by decide⟩,3), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨4, by decide⟩,8), (⟨15, by decide⟩,68), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩,
  ⟨(277/11), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨3, by decide⟩,5), (⟨11, by decide⟩,39), (⟨2, by decide⟩,3), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨4, by decide⟩,8), (⟨15, by decide⟩,68), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩,
  ⟨(353/14), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨3, by decide⟩,5), (⟨11, by decide⟩,39), (⟨2, by decide⟩,3), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩,
  ⟨(101/4), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨3, by decide⟩,5), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨2, by decide⟩,3), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩
]
private theorem ramseyCells20Part81_checked :
    ramseyCellCheck 29 7 7 (101/4) (⟨0, by decide⟩ : Fin 20) (124/5)
      ramseyCells20Part81 = true := by decide +kernel

private def ramseyCells20Part82 : List (RamseyCell 20) := [
  ⟨(430/17), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨16, by decide⟩,76), (⟨2, by decide⟩,3), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨15, by decide⟩,68), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(253/10), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨15, by decide⟩,68), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(76/3), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨18, by decide⟩,94), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨15, by decide⟩,68), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(279/11), [(⟨7, by decide⟩,18), (⟨18, by decide⟩,94), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨15, by decide⟩,68), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(330/13), [(⟨18, by decide⟩,94), (⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨15, by decide⟩,68), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(178/7), [(⟨18, by decide⟩,94), (⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨3, by decide⟩,5), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨15, by decide⟩,68), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(407/16), [(⟨18, by decide⟩,94), (⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨3, by decide⟩,5), (⟨19, by decide⟩,104), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(229/9), [(⟨18, by decide⟩,94), (⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2)]⟩,
  ⟨(383/15), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95)]⟩,
  ⟨(179/7), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95)]⟩
]
private theorem ramseyCells20Part82_checked :
    ramseyCellCheck 29 7 7 (179/7) (⟨0, by decide⟩ : Fin 20) (101/4)
      ramseyCells20Part82 = true := by decide +kernel

private def ramseyCells20Part83 : List (RamseyCell 20) := [
  ⟨(128/5), [(⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95), (⟨7, by decide⟩,19)]⟩,
  ⟨(205/8), [(⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95), (⟨7, by decide⟩,19)]⟩,
  ⟨(436/17), [(⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95), (⟨7, by decide⟩,19)]⟩,
  ⟨(77/3), [(⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨16, by decide⟩,76), (⟨19, by decide⟩,104), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19)]⟩,
  ⟨(257/10), [(⟨10, by decide⟩,33), (⟨19, by decide⟩,104), (⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15)]⟩,
  ⟨(180/7), [(⟨19, by decide⟩,104), (⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨10, by decide⟩,34)]⟩,
  ⟨(489/19), [(⟨19, by decide⟩,104), (⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨10, by decide⟩,34)]⟩,
  ⟨(103/4), [(⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨10, by decide⟩,34), (⟨19, by decide⟩,105)]⟩,
  ⟨(335/13), [(⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77)]⟩,
  ⟨(232/9), [(⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨10, by decide⟩,34), (⟨19, by decide⟩,105), (⟨6, by decide⟩,15), (⟨16, by decide⟩,77)]⟩
]
private theorem ramseyCells20Part83_checked :
    ramseyCellCheck 29 7 7 (232/9) (⟨0, by decide⟩ : Fin 20) (179/7)
      ramseyCells20Part83 = true := by decide +kernel

private def ramseyCells20Part84 : List (RamseyCell 20) := [
  ⟨(129/5), [(⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨19, by decide⟩,105), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨16, by decide⟩,77)]⟩,
  ⟨(284/11), [(⟨11, by decide⟩,39), (⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨19, by decide⟩,105), (⟨10, by decide⟩,34), (⟨16, by decide⟩,77), (⟨6, by decide⟩,15)]⟩,
  ⟨(155/6), [(⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨19, by decide⟩,105), (⟨10, by decide⟩,34), (⟨16, by decide⟩,77), (⟨6, by decide⟩,15), (⟨11, by decide⟩,40)]⟩,
  ⟨(233/9), [(⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨19, by decide⟩,105), (⟨7, by decide⟩,19), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨11, by decide⟩,40)]⟩,
  ⟨(467/18), [(⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨1, by decide⟩,2), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨7, by decide⟩,19), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨11, by decide⟩,40)]⟩,
  ⟨26, [(⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨1, by decide⟩,2), (⟨16, by decide⟩,77), (⟨7, by decide⟩,19), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨11, by decide⟩,40)]⟩,
  ⟨(235/9), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨4, by decide⟩,8), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨1, by decide⟩,2), (⟨10, by decide⟩,34), (⟨7, by decide⟩,19), (⟨11, by decide⟩,40), (⟨6, by decide⟩,15), (⟨17, by decide⟩,86)]⟩,
  ⟨(157/6), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨4, by decide⟩,8), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨1, by decide⟩,2), (⟨7, by decide⟩,19), (⟨11, by decide⟩,40), (⟨6, by decide⟩,15), (⟨17, by decide⟩,86)]⟩,
  ⟨(288/11), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨4, by decide⟩,8), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨11, by decide⟩,40), (⟨6, by decide⟩,15), (⟨17, by decide⟩,86)]⟩,
  ⟨(131/5), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨4, by decide⟩,8), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨11, by decide⟩,40), (⟨17, by decide⟩,86), (⟨6, by decide⟩,15)]⟩
]
private theorem ramseyCells20Part84_checked :
    ramseyCellCheck 29 7 7 (131/5) (⟨0, by decide⟩ : Fin 20) (232/9)
      ramseyCells20Part84 = true := by decide +kernel

private def ramseyCells20Part85 : List (RamseyCell 20) := [
  ⟨(367/14), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨4, by decide⟩,8), (⟨18, by decide⟩,95), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨7, by decide⟩,19), (⟨11, by decide⟩,40), (⟨1, by decide⟩,2), (⟨17, by decide⟩,86), (⟨6, by decide⟩,15)]⟩,
  ⟨(105/4), [(⟨14, by decide⟩,60), (⟨3, by decide⟩,5), (⟨15, by decide⟩,68), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨5, by decide⟩,11), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨7, by decide⟩,19), (⟨11, by decide⟩,40), (⟨1, by decide⟩,2), (⟨17, by decide⟩,86), (⟨6, by decide⟩,15)]⟩,
  ⟨(184/7), [(⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨18, by decide⟩,95), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨17, by decide⟩,86), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15)]⟩,
  ⟨(263/10), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨18, by decide⟩,95), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨17, by decide⟩,86), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61)]⟩,
  ⟨(79/3), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨18, by decide⟩,95), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨17, by decide⟩,86), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61)]⟩,
  ⟨(343/13), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨18, by decide⟩,95), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨17, by decide⟩,86), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61)]⟩,
  ⟨(132/5), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨17, by decide⟩,86), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61)]⟩,
  ⟨(185/7), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨17, by decide⟩,86), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61)]⟩,
  ⟨(397/15), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61)]⟩,
  ⟨(398/15), [(⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69)]⟩
]
private theorem ramseyCells20Part85_checked :
    ramseyCellCheck 29 7 7 (398/15) (⟨0, by decide⟩ : Fin 20) (131/5)
      ramseyCells20Part85 = true := by decide +kernel

private def ramseyCells20Part86 : List (RamseyCell 20) := [
  ⟨(186/7), [(⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69)]⟩,
  ⟨(133/5), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨2, by decide⟩,3), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69)]⟩,
  ⟨(346/13), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨2, by decide⟩,3), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨18, by decide⟩,95), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69)]⟩,
  ⟨(80/3), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨2, by decide⟩,3), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨18, by decide⟩,95), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69)]⟩,
  ⟨(267/10), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨12, by decide⟩,46), (⟨18, by decide⟩,95), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69)]⟩,
  ⟨(187/7), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨2, by decide⟩,3), (⟨18, by decide⟩,95), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨19, by decide⟩,105), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69)]⟩,
  ⟨(107/4), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨12, by decide⟩,46), (⟨2, by decide⟩,3), (⟨18, by decide⟩,95), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69)]⟩,
  ⟨(375/14), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨8, by decide⟩,23), (⟨18, by decide⟩,95), (⟨2, by decide⟩,3), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69)]⟩,
  ⟨(134/5), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨8, by decide⟩,23), (⟨18, by decide⟩,95), (⟨2, by decide⟩,3), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨15, by decide⟩,69), (⟨1, by decide⟩,2)]⟩,
  ⟨(295/11), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨18, by decide⟩,95), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨15, by decide⟩,69), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells20Part86_checked :
    ramseyCellCheck 29 7 7 (295/11) (⟨0, by decide⟩ : Fin 20) (398/15)
      ramseyCells20Part86 = true := by decide +kernel

private def ramseyCells20Part87 : List (RamseyCell 20) := [
  ⟨(161/6), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨18, by decide⟩,95), (⟨8, by decide⟩,23), (⟨13, by decide⟩,53), (⟨2, by decide⟩,3), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨15, by decide⟩,69), (⟨1, by decide⟩,2)]⟩,
  ⟨(242/9), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨18, by decide⟩,95), (⟨12, by decide⟩,46), (⟨8, by decide⟩,23), (⟨13, by decide⟩,53), (⟨2, by decide⟩,3), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨15, by decide⟩,69), (⟨1, by decide⟩,2)]⟩,
  ⟨27, [(⟨3, by decide⟩,5), (⟨18, by decide⟩,95), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨8, by decide⟩,23), (⟨13, by decide⟩,53), (⟨2, by decide⟩,3), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨15, by decide⟩,69), (⟨1, by decide⟩,2)]⟩,
  ⟨(487/18), [(⟨18, by decide⟩,95), (⟨3, by decide⟩,5), (⟨12, by decide⟩,46), (⟨9, by decide⟩,28), (⟨13, by decide⟩,53), (⟨8, by decide⟩,23), (⟨19, by decide⟩,105), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2)]⟩,
  ⟨(244/9), [(⟨3, by decide⟩,5), (⟨12, by decide⟩,46), (⟨9, by decide⟩,28), (⟨13, by decide⟩,53), (⟨8, by decide⟩,23), (⟨19, by decide⟩,105), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96)]⟩,
  ⟨(163/6), [(⟨12, by decide⟩,46), (⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨13, by decide⟩,53), (⟨8, by decide⟩,23), (⟨19, by decide⟩,105), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96)]⟩,
  ⟨(299/11), [(⟨9, by decide⟩,28), (⟨3, by decide⟩,5), (⟨13, by decide⟩,53), (⟨8, by decide⟩,23), (⟨19, by decide⟩,105), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47)]⟩,
  ⟨(136/5), [(⟨9, by decide⟩,28), (⟨3, by decide⟩,5), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47)]⟩,
  ⟨(245/9), [(⟨9, by decide⟩,28), (⟨13, by decide⟩,53), (⟨3, by decide⟩,5), (⟨19, by decide⟩,105), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47)]⟩,
  ⟨(354/13), [(⟨13, by decide⟩,53), (⟨3, by decide⟩,5), (⟨19, by decide⟩,105), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨9, by decide⟩,29)]⟩
]
private theorem ramseyCells20Part87_checked :
    ramseyCellCheck 29 7 7 (354/13) (⟨0, by decide⟩ : Fin 20) (295/11)
      ramseyCells20Part87 = true := by decide +kernel

private def ramseyCells20Part88 : List (RamseyCell 20) := [
  ⟨(109/4), [(⟨3, by decide⟩,5), (⟨19, by decide⟩,105), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨9, by decide⟩,29), (⟨13, by decide⟩,54)]⟩,
  ⟨(518/19), [(⟨19, by decide⟩,105), (⟨3, by decide⟩,5), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29)]⟩,
  ⟨(191/7), [(⟨3, by decide⟩,5), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨19, by decide⟩,106)]⟩,
  ⟨(273/10), [(⟨3, by decide⟩,5), (⟨8, by decide⟩,23), (⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨19, by decide⟩,106)]⟩,
  ⟨(82/3), [(⟨3, by decide⟩,5), (⟨8, by decide⟩,23), (⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨19, by decide⟩,106), (⟨9, by decide⟩,29)]⟩,
  ⟨(465/17), [(⟨8, by decide⟩,23), (⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨19, by decide⟩,106), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨3, by decide⟩,6)]⟩,
  ⟨(219/8), [(⟨8, by decide⟩,23), (⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨19, by decide⟩,106), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨3, by decide⟩,6)]⟩,
  ⟨(137/5), [(⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨19, by decide⟩,106), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨3, by decide⟩,6), (⟨8, by decide⟩,24)]⟩,
  ⟨(192/7), [(⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨19, by decide⟩,106), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(412/15), [(⟨16, by decide⟩,77), (⟨2, by decide⟩,3), (⟨17, by decide⟩,86), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨1, by decide⟩,2), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩
]
private theorem ramseyCells20Part88_checked :
    ramseyCellCheck 29 7 7 (412/15) (⟨0, by decide⟩ : Fin 20) (354/13)
      ramseyCells20Part88 = true := by decide +kernel

private def ramseyCells20Part89 : List (RamseyCell 20) := [
  ⟨(248/9), [(⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨1, by decide⟩,2), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(441/16), [(⟨16, by decide⟩,77), (⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(193/7), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6), (⟨16, by decide⟩,78)]⟩,
  ⟨(359/13), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨4, by decide⟩,8), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6), (⟨16, by decide⟩,78)]⟩,
  ⟨(304/11), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨4, by decide⟩,8), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨1, by decide⟩,2), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6)]⟩,
  ⟨(83/3), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨4, by decide⟩,8), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨1, by decide⟩,2), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6)]⟩,
  ⟨(277/10), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6)]⟩,
  ⟨(471/17), [(⟨17, by decide⟩,86), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨4, by decide⟩,8), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6)]⟩,
  ⟨(111/4), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨4, by decide⟩,8), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6), (⟨17, by decide⟩,87)]⟩,
  ⟨(389/14), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨14, by decide⟩,61), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨18, by decide⟩,96), (⟨6, by decide⟩,15), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨16, by decide⟩,78), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6), (⟨17, by decide⟩,87)]⟩
]
private theorem ramseyCells20Part89_checked :
    ramseyCellCheck 29 7 7 (389/14) (⟨0, by decide⟩ : Fin 20) (412/15)
      ramseyCells20Part89 = true := by decide +kernel

private def ramseyCells20Part90 : List (RamseyCell 20) := [
  ⟨(306/11), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨14, by decide⟩,61), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨15, by decide⟩,69), (⟨7, by decide⟩,19), (⟨18, by decide⟩,96), (⟨6, by decide⟩,15), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨16, by decide⟩,78), (⟨8, by decide⟩,24), (⟨17, by decide⟩,87), (⟨3, by decide⟩,6)]⟩,
  ⟨(223/8), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨14, by decide⟩,61), (⟨10, by decide⟩,34), (⟨15, by decide⟩,69), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨18, by decide⟩,96), (⟨6, by decide⟩,15), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨16, by decide⟩,78), (⟨8, by decide⟩,24), (⟨17, by decide⟩,87), (⟨3, by decide⟩,6)]⟩,
  ⟨(419/15), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨14, by decide⟩,61), (⟨10, by decide⟩,34), (⟨15, by decide⟩,69), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨18, by decide⟩,96), (⟨6, by decide⟩,15), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨1, by decide⟩,2), (⟨16, by decide⟩,78), (⟨8, by decide⟩,24), (⟨17, by decide⟩,87), (⟨3, by decide⟩,6)]⟩,
  ⟨28, [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨14, by decide⟩,61), (⟨10, by decide⟩,34), (⟨15, by decide⟩,69), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨18, by decide⟩,96), (⟨6, by decide⟩,15), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨9, by decide⟩,29), (⟨16, by decide⟩,78), (⟨1, by decide⟩,2), (⟨8, by decide⟩,24), (⟨17, by decide⟩,87), (⟨3, by decide⟩,6)]⟩,
  ⟨(449/16), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨14, by decide⟩,61), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨1, by decide⟩,2), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(253/9), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨14, by decide⟩,61), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨1, by decide⟩,2), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(197/7), [(⟨2, by decide⟩,3), (⟨14, by decide⟩,61), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨1, by decide⟩,2), (⟨8, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(169/6), [(⟨2, by decide⟩,3), (⟨14, by decide⟩,61), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(141/5), [(⟨14, by decide⟩,61), (⟨2, by decide⟩,3), (⟨11, by decide⟩,40), (⟨5, by decide⟩,11), (⟨15, by decide⟩,69), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(254/9), [(⟨14, by decide⟩,61), (⟨2, by decide⟩,3), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩
]
private theorem ramseyCells20Part90_checked :
    ramseyCellCheck 29 7 7 (254/9) (⟨0, by decide⟩ : Fin 20) (389/14)
      ramseyCells20Part90 = true := by decide +kernel

private def ramseyCells20Part91 : List (RamseyCell 20) := [
  ⟨(367/13), [(⟨14, by decide⟩,61), (⟨11, by decide⟩,40), (⟨2, by decide⟩,3), (⟨15, by decide⟩,69), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(113/4), [(⟨14, by decide⟩,61), (⟨11, by decide⟩,40), (⟨15, by decide⟩,69), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨7, by decide⟩,19), (⟨19, by decide⟩,106), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨9, by decide⟩,29), (⟨17, by decide⟩,87), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(198/7), [(⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(85/3), [(⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(397/14), [(⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨10, by decide⟩,34), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6)]⟩,
  ⟨(227/8), [(⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨10, by decide⟩,34), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62)]⟩,
  ⟨(142/5), [(⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨2, by decide⟩,3), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62)]⟩,
  ⟨(313/11), [(⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70)]⟩,
  ⟨(427/15), [(⟨10, by decide⟩,34), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨18, by decide⟩,96), (⟨4, by decide⟩,8), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41)]⟩,
  ⟨(457/16), [(⟨10, by decide⟩,34), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41)]⟩
]
private theorem ramseyCells20Part91_checked :
    ramseyCellCheck 29 7 7 (457/16) (⟨0, by decide⟩ : Fin 20) (254/9)
      ramseyCells20Part91 = true := by decide +kernel

private def ramseyCells20Part92 : List (RamseyCell 20) := [
  ⟨(200/7), [(⟨10, by decide⟩,34), (⟨5, by decide⟩,11), (⟨18, by decide⟩,96), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41)]⟩,
  ⟨(143/5), [(⟨10, by decide⟩,34), (⟨5, by decide⟩,11), (⟨18, by decide⟩,96), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨6, by decide⟩,15), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41)]⟩,
  ⟨(372/13), [(⟨5, by decide⟩,11), (⟨18, by decide⟩,96), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨6, by decide⟩,15), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35)]⟩,
  ⟨(315/11), [(⟨18, by decide⟩,96), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨6, by decide⟩,15), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35)]⟩,
  ⟨(86/3), [(⟨18, by decide⟩,96), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨6, by decide⟩,15), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨3, by decide⟩,6), (⟨15, by decide⟩,70), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35)]⟩,
  ⟨(287/10), [(⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨6, by decide⟩,15), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35), (⟨18, by decide⟩,97)]⟩,
  ⟨(488/17), [(⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨19, by decide⟩,106), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35), (⟨18, by decide⟩,97)]⟩,
  ⟨(115/4), [(⟨5, by decide⟩,11), (⟨19, by decide⟩,106), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35), (⟨18, by decide⟩,97)]⟩,
  ⟨(403/14), [(⟨5, by decide⟩,11), (⟨19, by decide⟩,106), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35)]⟩,
  ⟨(547/19), [(⟨19, by decide⟩,106), (⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35)]⟩
]
private theorem ramseyCells20Part92_checked :
    ramseyCellCheck 29 7 7 (547/19) (⟨0, by decide⟩ : Fin 20) (457/16)
      ramseyCells20Part92 = true := by decide +kernel

private def ramseyCells20Part93 : List (RamseyCell 20) := [
  ⟨(144/5), [(⟨5, by decide⟩,11), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107)]⟩,
  ⟨(317/11), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩,
  ⟨(375/13), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨17, by decide⟩,87), (⟨6, by decide⟩,15), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩,
  ⟨(202/7), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨17, by decide⟩,87), (⟨6, by decide⟩,15), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨14, by decide⟩,62), (⟨1, by decide⟩,2), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩,
  ⟨(231/8), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨17, by decide⟩,87), (⟨6, by decide⟩,15), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩,
  ⟨(434/15), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨17, by decide⟩,87), (⟨6, by decide⟩,15), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,41), (⟨3, by decide⟩,6), (⟨18, by decide⟩,97), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩,
  ⟨29, [(⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨16, by decide⟩,78), (⟨12, by decide⟩,47), (⟨17, by decide⟩,87), (⟨6, by decide⟩,15), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,41), (⟨18, by decide⟩,97), (⟨3, by decide⟩,6), (⟨10, by decide⟩,35), (⟨19, by decide⟩,107), (⟨5, by decide⟩,12)]⟩
]
private theorem ramseyCells20Part93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) (547/19)
      ramseyCells20Part93 = true := by decide +kernel

private def ramseyCells20Part0Through1 := ramseyCells20Part0 ++ ramseyCells20Part1
private theorem ramseyCells20Part0Through1_checked :
    ramseyCellCheck 29 7 7 (7/12) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1 = true :=
  ramseyCellCheck_append ramseyCells20Part0_checked ramseyCells20Part1_checked

private def ramseyCells20Part2Through3 := ramseyCells20Part2 ++ ramseyCells20Part3
private theorem ramseyCells20Part2Through3_checked :
    ramseyCellCheck 29 7 7 (11/9) (⟨0, by decide⟩ : Fin 20) (7/12)
      ramseyCells20Part2Through3 = true :=
  ramseyCellCheck_append ramseyCells20Part2_checked ramseyCells20Part3_checked

private def ramseyCells20Part4Through5 := ramseyCells20Part4 ++ ramseyCells20Part5
private theorem ramseyCells20Part4Through5_checked :
    ramseyCellCheck 29 7 7 (5/3) (⟨0, by decide⟩ : Fin 20) (11/9)
      ramseyCells20Part4Through5 = true :=
  ramseyCellCheck_append ramseyCells20Part4_checked ramseyCells20Part5_checked

private def ramseyCells20Part6Through7 := ramseyCells20Part6 ++ ramseyCells20Part7
private theorem ramseyCells20Part6Through7_checked :
    ramseyCellCheck 29 7 7 (25/11) (⟨0, by decide⟩ : Fin 20) (5/3)
      ramseyCells20Part6Through7 = true :=
  ramseyCellCheck_append ramseyCells20Part6_checked ramseyCells20Part7_checked

private def ramseyCells20Part8Through9 := ramseyCells20Part8 ++ ramseyCells20Part9
private theorem ramseyCells20Part8Through9_checked :
    ramseyCellCheck 29 7 7 (41/14) (⟨0, by decide⟩ : Fin 20) (25/11)
      ramseyCells20Part8Through9 = true :=
  ramseyCellCheck_append ramseyCells20Part8_checked ramseyCells20Part9_checked

private def ramseyCells20Part10Through11 := ramseyCells20Part10 ++ ramseyCells20Part11
private theorem ramseyCells20Part10Through11_checked :
    ramseyCellCheck 29 7 7 (31/9) (⟨0, by decide⟩ : Fin 20) (41/14)
      ramseyCells20Part10Through11 = true :=
  ramseyCellCheck_append ramseyCells20Part10_checked ramseyCells20Part11_checked

private def ramseyCells20Part12Through13 := ramseyCells20Part12 ++ ramseyCells20Part13
private theorem ramseyCells20Part12Through13_checked :
    ramseyCellCheck 29 7 7 (45/11) (⟨0, by decide⟩ : Fin 20) (31/9)
      ramseyCells20Part12Through13 = true :=
  ramseyCellCheck_append ramseyCells20Part12_checked ramseyCells20Part13_checked

private def ramseyCells20Part14Through15 := ramseyCells20Part14 ++ ramseyCells20Part15
private theorem ramseyCells20Part14Through15_checked :
    ramseyCellCheck 29 7 7 (34/7) (⟨0, by decide⟩ : Fin 20) (45/11)
      ramseyCells20Part14Through15 = true :=
  ramseyCellCheck_append ramseyCells20Part14_checked ramseyCells20Part15_checked

private def ramseyCells20Part16Through17 := ramseyCells20Part16 ++ ramseyCells20Part17
private theorem ramseyCells20Part16Through17_checked :
    ramseyCellCheck 29 7 7 (17/3) (⟨0, by decide⟩ : Fin 20) (34/7)
      ramseyCells20Part16Through17 = true :=
  ramseyCellCheck_append ramseyCells20Part16_checked ramseyCells20Part17_checked

private def ramseyCells20Part18Through19 := ramseyCells20Part18 ++ ramseyCells20Part19
private theorem ramseyCells20Part18Through19_checked :
    ramseyCellCheck 29 7 7 (82/13) (⟨0, by decide⟩ : Fin 20) (17/3)
      ramseyCells20Part18Through19 = true :=
  ramseyCellCheck_append ramseyCells20Part18_checked ramseyCells20Part19_checked

private def ramseyCells20Part20Through21 := ramseyCells20Part20 ++ ramseyCells20Part21
private theorem ramseyCells20Part20Through21_checked :
    ramseyCellCheck 29 7 7 (109/16) (⟨0, by decide⟩ : Fin 20) (82/13)
      ramseyCells20Part20Through21 = true :=
  ramseyCellCheck_append ramseyCells20Part20_checked ramseyCells20Part21_checked

private def ramseyCells20Part22Through23 := ramseyCells20Part22 ++ ramseyCells20Part23
private theorem ramseyCells20Part22Through23_checked :
    ramseyCellCheck 29 7 7 (89/12) (⟨0, by decide⟩ : Fin 20) (109/16)
      ramseyCells20Part22Through23 = true :=
  ramseyCellCheck_append ramseyCells20Part22_checked ramseyCells20Part23_checked

private def ramseyCells20Part24Through25 := ramseyCells20Part24 ++ ramseyCells20Part25
private theorem ramseyCells20Part24Through25_checked :
    ramseyCellCheck 29 7 7 (103/13) (⟨0, by decide⟩ : Fin 20) (89/12)
      ramseyCells20Part24Through25 = true :=
  ramseyCellCheck_append ramseyCells20Part24_checked ramseyCells20Part25_checked

private def ramseyCells20Part26Through27 := ramseyCells20Part26 ++ ramseyCells20Part27
private theorem ramseyCells20Part26Through27_checked :
    ramseyCellCheck 29 7 7 (94/11) (⟨0, by decide⟩ : Fin 20) (103/13)
      ramseyCells20Part26Through27 = true :=
  ramseyCellCheck_append ramseyCells20Part26_checked ramseyCells20Part27_checked

private def ramseyCells20Part28Through29 := ramseyCells20Part28 ++ ramseyCells20Part29
private theorem ramseyCells20Part28Through29_checked :
    ramseyCellCheck 29 7 7 (73/8) (⟨0, by decide⟩ : Fin 20) (94/11)
      ramseyCells20Part28Through29 = true :=
  ramseyCellCheck_append ramseyCells20Part28_checked ramseyCells20Part29_checked

private def ramseyCells20Part30Through31 := ramseyCells20Part30 ++ ramseyCells20Part31
private theorem ramseyCells20Part30Through31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) (73/8)
      ramseyCells20Part30Through31 = true :=
  ramseyCellCheck_append ramseyCells20Part30_checked ramseyCells20Part31_checked

private def ramseyCells20Part32Through33 := ramseyCells20Part32 ++ ramseyCells20Part33
private theorem ramseyCells20Part32Through33_checked :
    ramseyCellCheck 29 7 7 (31/3) (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32Through33 = true :=
  ramseyCellCheck_append ramseyCells20Part32_checked ramseyCells20Part33_checked

private def ramseyCells20Part34Through35 := ramseyCells20Part34 ++ ramseyCells20Part35
private theorem ramseyCells20Part34Through35_checked :
    ramseyCellCheck 29 7 7 (197/18) (⟨0, by decide⟩ : Fin 20) (31/3)
      ramseyCells20Part34Through35 = true :=
  ramseyCellCheck_append ramseyCells20Part34_checked ramseyCells20Part35_checked

private def ramseyCells20Part36Through37 := ramseyCells20Part36 ++ ramseyCells20Part37
private theorem ramseyCells20Part36Through37_checked :
    ramseyCellCheck 29 7 7 (151/13) (⟨0, by decide⟩ : Fin 20) (197/18)
      ramseyCells20Part36Through37 = true :=
  ramseyCellCheck_append ramseyCells20Part36_checked ramseyCells20Part37_checked

private def ramseyCells20Part38Through39 := ramseyCells20Part38 ++ ramseyCells20Part39
private theorem ramseyCells20Part38Through39_checked :
    ramseyCellCheck 29 7 7 (37/3) (⟨0, by decide⟩ : Fin 20) (151/13)
      ramseyCells20Part38Through39 = true :=
  ramseyCellCheck_append ramseyCells20Part38_checked ramseyCells20Part39_checked

private def ramseyCells20Part40Through41 := ramseyCells20Part40 ++ ramseyCells20Part41
private theorem ramseyCells20Part40Through41_checked :
    ramseyCellCheck 29 7 7 (194/15) (⟨0, by decide⟩ : Fin 20) (37/3)
      ramseyCells20Part40Through41 = true :=
  ramseyCellCheck_append ramseyCells20Part40_checked ramseyCells20Part41_checked

private def ramseyCells20Part42Through43 := ramseyCells20Part42 ++ ramseyCells20Part43
private theorem ramseyCells20Part42Through43_checked :
    ramseyCellCheck 29 7 7 (177/13) (⟨0, by decide⟩ : Fin 20) (194/15)
      ramseyCells20Part42Through43 = true :=
  ramseyCellCheck_append ramseyCells20Part42_checked ramseyCells20Part43_checked

private def ramseyCells20Part44Through45 := ramseyCells20Part44 ++ ramseyCells20Part45
private theorem ramseyCells20Part44Through45_checked :
    ramseyCellCheck 29 7 7 (128/9) (⟨0, by decide⟩ : Fin 20) (177/13)
      ramseyCells20Part44Through45 = true :=
  ramseyCellCheck_append ramseyCells20Part44_checked ramseyCells20Part45_checked

private def ramseyCells20Part46Through47 := ramseyCells20Part46 ++ ramseyCells20Part47
private theorem ramseyCells20Part46Through47_checked :
    ramseyCellCheck 29 7 7 (104/7) (⟨0, by decide⟩ : Fin 20) (128/9)
      ramseyCells20Part46Through47 = true :=
  ramseyCellCheck_append ramseyCells20Part46_checked ramseyCells20Part47_checked

private def ramseyCells20Part48Through49 := ramseyCells20Part48 ++ ramseyCells20Part49
private theorem ramseyCells20Part48Through49_checked :
    ramseyCellCheck 29 7 7 (77/5) (⟨0, by decide⟩ : Fin 20) (104/7)
      ramseyCells20Part48Through49 = true :=
  ramseyCellCheck_append ramseyCells20Part48_checked ramseyCells20Part49_checked

private def ramseyCells20Part50Through51 := ramseyCells20Part50 ++ ramseyCells20Part51
private theorem ramseyCells20Part50Through51_checked :
    ramseyCellCheck 29 7 7 (223/14) (⟨0, by decide⟩ : Fin 20) (77/5)
      ramseyCells20Part50Through51 = true :=
  ramseyCellCheck_append ramseyCells20Part50_checked ramseyCells20Part51_checked

private def ramseyCells20Part52Through53 := ramseyCells20Part52 ++ ramseyCells20Part53
private theorem ramseyCells20Part52Through53_checked :
    ramseyCellCheck 29 7 7 (116/7) (⟨0, by decide⟩ : Fin 20) (223/14)
      ramseyCells20Part52Through53 = true :=
  ramseyCellCheck_append ramseyCells20Part52_checked ramseyCells20Part53_checked

private def ramseyCells20Part54Through55 := ramseyCells20Part54 ++ ramseyCells20Part55
private theorem ramseyCells20Part54Through55_checked :
    ramseyCellCheck 29 7 7 (120/7) (⟨0, by decide⟩ : Fin 20) (116/7)
      ramseyCells20Part54Through55 = true :=
  ramseyCellCheck_append ramseyCells20Part54_checked ramseyCells20Part55_checked

private def ramseyCells20Part56Through57 := ramseyCells20Part56 ++ ramseyCells20Part57
private theorem ramseyCells20Part56Through57_checked :
    ramseyCellCheck 29 7 7 (53/3) (⟨0, by decide⟩ : Fin 20) (120/7)
      ramseyCells20Part56Through57 = true :=
  ramseyCellCheck_append ramseyCells20Part56_checked ramseyCells20Part57_checked

private def ramseyCells20Part58Through59 := ramseyCells20Part58 ++ ramseyCells20Part59
private theorem ramseyCells20Part58Through59_checked :
    ramseyCellCheck 29 7 7 (128/7) (⟨0, by decide⟩ : Fin 20) (53/3)
      ramseyCells20Part58Through59 = true :=
  ramseyCellCheck_append ramseyCells20Part58_checked ramseyCells20Part59_checked

private def ramseyCells20Part60Through61 := ramseyCells20Part60 ++ ramseyCells20Part61
private theorem ramseyCells20Part60Through61_checked :
    ramseyCellCheck 29 7 7 (248/13) (⟨0, by decide⟩ : Fin 20) (128/7)
      ramseyCells20Part60Through61 = true :=
  ramseyCellCheck_append ramseyCells20Part60_checked ramseyCells20Part61_checked

private def ramseyCells20Part62Through63 := ramseyCells20Part62 ++ ramseyCells20Part63
private theorem ramseyCells20Part62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (248/13)
      ramseyCells20Part62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part62_checked ramseyCells20Part63_checked

private def ramseyCells20Part64Through65 := ramseyCells20Part64 ++ ramseyCells20Part65
private theorem ramseyCells20Part64Through65_checked :
    ramseyCellCheck 29 7 7 (267/13) (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64Through65 = true :=
  ramseyCellCheck_append ramseyCells20Part64_checked ramseyCells20Part65_checked

private def ramseyCells20Part66Through67 := ramseyCells20Part66 ++ ramseyCells20Part67
private theorem ramseyCells20Part66Through67_checked :
    ramseyCellCheck 29 7 7 (272/13) (⟨0, by decide⟩ : Fin 20) (267/13)
      ramseyCells20Part66Through67 = true :=
  ramseyCellCheck_append ramseyCells20Part66_checked ramseyCells20Part67_checked

private def ramseyCells20Part68Through69 := ramseyCells20Part68 ++ ramseyCells20Part69
private theorem ramseyCells20Part68Through69_checked :
    ramseyCellCheck 29 7 7 (173/8) (⟨0, by decide⟩ : Fin 20) (272/13)
      ramseyCells20Part68Through69 = true :=
  ramseyCellCheck_append ramseyCells20Part68_checked ramseyCells20Part69_checked

private def ramseyCells20Part70Through71 := ramseyCells20Part70 ++ ramseyCells20Part71
private theorem ramseyCells20Part70Through71_checked :
    ramseyCellCheck 29 7 7 (378/17) (⟨0, by decide⟩ : Fin 20) (173/8)
      ramseyCells20Part70Through71 = true :=
  ramseyCellCheck_append ramseyCells20Part70_checked ramseyCells20Part71_checked

private def ramseyCells20Part72Through73 := ramseyCells20Part72 ++ ramseyCells20Part73
private theorem ramseyCells20Part72Through73_checked :
    ramseyCellCheck 29 7 7 (91/4) (⟨0, by decide⟩ : Fin 20) (378/17)
      ramseyCells20Part72Through73 = true :=
  ramseyCellCheck_append ramseyCells20Part72_checked ramseyCells20Part73_checked

private def ramseyCells20Part74Through75 := ramseyCells20Part74 ++ ramseyCells20Part75
private theorem ramseyCells20Part74Through75_checked :
    ramseyCellCheck 29 7 7 (257/11) (⟨0, by decide⟩ : Fin 20) (91/4)
      ramseyCells20Part74Through75 = true :=
  ramseyCellCheck_append ramseyCells20Part74_checked ramseyCells20Part75_checked

private def ramseyCells20Part76Through77 := ramseyCells20Part76 ++ ramseyCells20Part77
private theorem ramseyCells20Part76Through77_checked :
    ramseyCellCheck 29 7 7 (383/16) (⟨0, by decide⟩ : Fin 20) (257/11)
      ramseyCells20Part76Through77 = true :=
  ramseyCellCheck_append ramseyCells20Part76_checked ramseyCells20Part77_checked

private def ramseyCells20Part78Through79 := ramseyCells20Part78 ++ ramseyCells20Part79
private theorem ramseyCells20Part78Through79_checked :
    ramseyCellCheck 29 7 7 (368/15) (⟨0, by decide⟩ : Fin 20) (383/16)
      ramseyCells20Part78Through79 = true :=
  ramseyCellCheck_append ramseyCells20Part78_checked ramseyCells20Part79_checked

private def ramseyCells20Part80Through81 := ramseyCells20Part80 ++ ramseyCells20Part81
private theorem ramseyCells20Part80Through81_checked :
    ramseyCellCheck 29 7 7 (101/4) (⟨0, by decide⟩ : Fin 20) (368/15)
      ramseyCells20Part80Through81 = true :=
  ramseyCellCheck_append ramseyCells20Part80_checked ramseyCells20Part81_checked

private def ramseyCells20Part82Through83 := ramseyCells20Part82 ++ ramseyCells20Part83
private theorem ramseyCells20Part82Through83_checked :
    ramseyCellCheck 29 7 7 (232/9) (⟨0, by decide⟩ : Fin 20) (101/4)
      ramseyCells20Part82Through83 = true :=
  ramseyCellCheck_append ramseyCells20Part82_checked ramseyCells20Part83_checked

private def ramseyCells20Part84Through85 := ramseyCells20Part84 ++ ramseyCells20Part85
private theorem ramseyCells20Part84Through85_checked :
    ramseyCellCheck 29 7 7 (398/15) (⟨0, by decide⟩ : Fin 20) (232/9)
      ramseyCells20Part84Through85 = true :=
  ramseyCellCheck_append ramseyCells20Part84_checked ramseyCells20Part85_checked

private def ramseyCells20Part86Through87 := ramseyCells20Part86 ++ ramseyCells20Part87
private theorem ramseyCells20Part86Through87_checked :
    ramseyCellCheck 29 7 7 (354/13) (⟨0, by decide⟩ : Fin 20) (398/15)
      ramseyCells20Part86Through87 = true :=
  ramseyCellCheck_append ramseyCells20Part86_checked ramseyCells20Part87_checked

private def ramseyCells20Part88Through89 := ramseyCells20Part88 ++ ramseyCells20Part89
private theorem ramseyCells20Part88Through89_checked :
    ramseyCellCheck 29 7 7 (389/14) (⟨0, by decide⟩ : Fin 20) (354/13)
      ramseyCells20Part88Through89 = true :=
  ramseyCellCheck_append ramseyCells20Part88_checked ramseyCells20Part89_checked

private def ramseyCells20Part90Through91 := ramseyCells20Part90 ++ ramseyCells20Part91
private theorem ramseyCells20Part90Through91_checked :
    ramseyCellCheck 29 7 7 (457/16) (⟨0, by decide⟩ : Fin 20) (389/14)
      ramseyCells20Part90Through91 = true :=
  ramseyCellCheck_append ramseyCells20Part90_checked ramseyCells20Part91_checked

private def ramseyCells20Part92Through93 := ramseyCells20Part92 ++ ramseyCells20Part93
private theorem ramseyCells20Part92Through93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) (457/16)
      ramseyCells20Part92Through93 = true :=
  ramseyCellCheck_append ramseyCells20Part92_checked ramseyCells20Part93_checked

private def ramseyCells20Part0Through1Through2Through3 := ramseyCells20Part0Through1 ++ ramseyCells20Part2Through3
private theorem ramseyCells20Part0Through1Through2Through3_checked :
    ramseyCellCheck 29 7 7 (11/9) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1_checked ramseyCells20Part2Through3_checked

private def ramseyCells20Part4Through5Through6Through7 := ramseyCells20Part4Through5 ++ ramseyCells20Part6Through7
private theorem ramseyCells20Part4Through5Through6Through7_checked :
    ramseyCellCheck 29 7 7 (25/11) (⟨0, by decide⟩ : Fin 20) (11/9)
      ramseyCells20Part4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells20Part4Through5_checked ramseyCells20Part6Through7_checked

private def ramseyCells20Part8Through9Through10Through11 := ramseyCells20Part8Through9 ++ ramseyCells20Part10Through11
private theorem ramseyCells20Part8Through9Through10Through11_checked :
    ramseyCellCheck 29 7 7 (31/9) (⟨0, by decide⟩ : Fin 20) (25/11)
      ramseyCells20Part8Through9Through10Through11 = true :=
  ramseyCellCheck_append ramseyCells20Part8Through9_checked ramseyCells20Part10Through11_checked

private def ramseyCells20Part12Through13Through14Through15 := ramseyCells20Part12Through13 ++ ramseyCells20Part14Through15
private theorem ramseyCells20Part12Through13Through14Through15_checked :
    ramseyCellCheck 29 7 7 (34/7) (⟨0, by decide⟩ : Fin 20) (31/9)
      ramseyCells20Part12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells20Part12Through13_checked ramseyCells20Part14Through15_checked

private def ramseyCells20Part16Through17Through18Through19 := ramseyCells20Part16Through17 ++ ramseyCells20Part18Through19
private theorem ramseyCells20Part16Through17Through18Through19_checked :
    ramseyCellCheck 29 7 7 (82/13) (⟨0, by decide⟩ : Fin 20) (34/7)
      ramseyCells20Part16Through17Through18Through19 = true :=
  ramseyCellCheck_append ramseyCells20Part16Through17_checked ramseyCells20Part18Through19_checked

private def ramseyCells20Part20Through21Through22Through23 := ramseyCells20Part20Through21 ++ ramseyCells20Part22Through23
private theorem ramseyCells20Part20Through21Through22Through23_checked :
    ramseyCellCheck 29 7 7 (89/12) (⟨0, by decide⟩ : Fin 20) (82/13)
      ramseyCells20Part20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells20Part20Through21_checked ramseyCells20Part22Through23_checked

private def ramseyCells20Part24Through25Through26Through27 := ramseyCells20Part24Through25 ++ ramseyCells20Part26Through27
private theorem ramseyCells20Part24Through25Through26Through27_checked :
    ramseyCellCheck 29 7 7 (94/11) (⟨0, by decide⟩ : Fin 20) (89/12)
      ramseyCells20Part24Through25Through26Through27 = true :=
  ramseyCellCheck_append ramseyCells20Part24Through25_checked ramseyCells20Part26Through27_checked

private def ramseyCells20Part28Through29Through30Through31 := ramseyCells20Part28Through29 ++ ramseyCells20Part30Through31
private theorem ramseyCells20Part28Through29Through30Through31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) (94/11)
      ramseyCells20Part28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells20Part28Through29_checked ramseyCells20Part30Through31_checked

private def ramseyCells20Part32Through33Through34Through35 := ramseyCells20Part32Through33 ++ ramseyCells20Part34Through35
private theorem ramseyCells20Part32Through33Through34Through35_checked :
    ramseyCellCheck 29 7 7 (197/18) (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32Through33Through34Through35 = true :=
  ramseyCellCheck_append ramseyCells20Part32Through33_checked ramseyCells20Part34Through35_checked

private def ramseyCells20Part36Through37Through38Through39 := ramseyCells20Part36Through37 ++ ramseyCells20Part38Through39
private theorem ramseyCells20Part36Through37Through38Through39_checked :
    ramseyCellCheck 29 7 7 (37/3) (⟨0, by decide⟩ : Fin 20) (197/18)
      ramseyCells20Part36Through37Through38Through39 = true :=
  ramseyCellCheck_append ramseyCells20Part36Through37_checked ramseyCells20Part38Through39_checked

private def ramseyCells20Part40Through41Through42Through43 := ramseyCells20Part40Through41 ++ ramseyCells20Part42Through43
private theorem ramseyCells20Part40Through41Through42Through43_checked :
    ramseyCellCheck 29 7 7 (177/13) (⟨0, by decide⟩ : Fin 20) (37/3)
      ramseyCells20Part40Through41Through42Through43 = true :=
  ramseyCellCheck_append ramseyCells20Part40Through41_checked ramseyCells20Part42Through43_checked

private def ramseyCells20Part44Through45Through46Through47 := ramseyCells20Part44Through45 ++ ramseyCells20Part46Through47
private theorem ramseyCells20Part44Through45Through46Through47_checked :
    ramseyCellCheck 29 7 7 (104/7) (⟨0, by decide⟩ : Fin 20) (177/13)
      ramseyCells20Part44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells20Part44Through45_checked ramseyCells20Part46Through47_checked

private def ramseyCells20Part48Through49Through50Through51 := ramseyCells20Part48Through49 ++ ramseyCells20Part50Through51
private theorem ramseyCells20Part48Through49Through50Through51_checked :
    ramseyCellCheck 29 7 7 (223/14) (⟨0, by decide⟩ : Fin 20) (104/7)
      ramseyCells20Part48Through49Through50Through51 = true :=
  ramseyCellCheck_append ramseyCells20Part48Through49_checked ramseyCells20Part50Through51_checked

private def ramseyCells20Part52Through53Through54Through55 := ramseyCells20Part52Through53 ++ ramseyCells20Part54Through55
private theorem ramseyCells20Part52Through53Through54Through55_checked :
    ramseyCellCheck 29 7 7 (120/7) (⟨0, by decide⟩ : Fin 20) (223/14)
      ramseyCells20Part52Through53Through54Through55 = true :=
  ramseyCellCheck_append ramseyCells20Part52Through53_checked ramseyCells20Part54Through55_checked

private def ramseyCells20Part56Through57Through58Through59 := ramseyCells20Part56Through57 ++ ramseyCells20Part58Through59
private theorem ramseyCells20Part56Through57Through58Through59_checked :
    ramseyCellCheck 29 7 7 (128/7) (⟨0, by decide⟩ : Fin 20) (120/7)
      ramseyCells20Part56Through57Through58Through59 = true :=
  ramseyCellCheck_append ramseyCells20Part56Through57_checked ramseyCells20Part58Through59_checked

private def ramseyCells20Part60Through61Through62Through63 := ramseyCells20Part60Through61 ++ ramseyCells20Part62Through63
private theorem ramseyCells20Part60Through61Through62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (128/7)
      ramseyCells20Part60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part60Through61_checked ramseyCells20Part62Through63_checked

private def ramseyCells20Part64Through65Through66Through67 := ramseyCells20Part64Through65 ++ ramseyCells20Part66Through67
private theorem ramseyCells20Part64Through65Through66Through67_checked :
    ramseyCellCheck 29 7 7 (272/13) (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64Through65Through66Through67 = true :=
  ramseyCellCheck_append ramseyCells20Part64Through65_checked ramseyCells20Part66Through67_checked

private def ramseyCells20Part68Through69Through70Through71 := ramseyCells20Part68Through69 ++ ramseyCells20Part70Through71
private theorem ramseyCells20Part68Through69Through70Through71_checked :
    ramseyCellCheck 29 7 7 (378/17) (⟨0, by decide⟩ : Fin 20) (272/13)
      ramseyCells20Part68Through69Through70Through71 = true :=
  ramseyCellCheck_append ramseyCells20Part68Through69_checked ramseyCells20Part70Through71_checked

private def ramseyCells20Part72Through73Through74Through75 := ramseyCells20Part72Through73 ++ ramseyCells20Part74Through75
private theorem ramseyCells20Part72Through73Through74Through75_checked :
    ramseyCellCheck 29 7 7 (257/11) (⟨0, by decide⟩ : Fin 20) (378/17)
      ramseyCells20Part72Through73Through74Through75 = true :=
  ramseyCellCheck_append ramseyCells20Part72Through73_checked ramseyCells20Part74Through75_checked

private def ramseyCells20Part76Through77Through78Through79 := ramseyCells20Part76Through77 ++ ramseyCells20Part78Through79
private theorem ramseyCells20Part76Through77Through78Through79_checked :
    ramseyCellCheck 29 7 7 (368/15) (⟨0, by decide⟩ : Fin 20) (257/11)
      ramseyCells20Part76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells20Part76Through77_checked ramseyCells20Part78Through79_checked

private def ramseyCells20Part80Through81Through82Through83 := ramseyCells20Part80Through81 ++ ramseyCells20Part82Through83
private theorem ramseyCells20Part80Through81Through82Through83_checked :
    ramseyCellCheck 29 7 7 (232/9) (⟨0, by decide⟩ : Fin 20) (368/15)
      ramseyCells20Part80Through81Through82Through83 = true :=
  ramseyCellCheck_append ramseyCells20Part80Through81_checked ramseyCells20Part82Through83_checked

private def ramseyCells20Part84Through85Through86Through87 := ramseyCells20Part84Through85 ++ ramseyCells20Part86Through87
private theorem ramseyCells20Part84Through85Through86Through87_checked :
    ramseyCellCheck 29 7 7 (354/13) (⟨0, by decide⟩ : Fin 20) (232/9)
      ramseyCells20Part84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells20Part84Through85_checked ramseyCells20Part86Through87_checked

private def ramseyCells20Part88Through89Through90Through91 := ramseyCells20Part88Through89 ++ ramseyCells20Part90Through91
private theorem ramseyCells20Part88Through89Through90Through91_checked :
    ramseyCellCheck 29 7 7 (457/16) (⟨0, by decide⟩ : Fin 20) (354/13)
      ramseyCells20Part88Through89Through90Through91 = true :=
  ramseyCellCheck_append ramseyCells20Part88Through89_checked ramseyCells20Part90Through91_checked

private def ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7 := ramseyCells20Part0Through1Through2Through3 ++ ramseyCells20Part4Through5Through6Through7
private theorem ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7_checked :
    ramseyCellCheck 29 7 7 (25/11) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1Through2Through3_checked ramseyCells20Part4Through5Through6Through7_checked

private def ramseyCells20Part8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells20Part8Through9Through10Through11 ++ ramseyCells20Part12Through13Through14Through15
private theorem ramseyCells20Part8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 29 7 7 (34/7) (⟨0, by decide⟩ : Fin 20) (25/11)
      ramseyCells20Part8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells20Part8Through9Through10Through11_checked ramseyCells20Part12Through13Through14Through15_checked

private def ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23 := ramseyCells20Part16Through17Through18Through19 ++ ramseyCells20Part20Through21Through22Through23
private theorem ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23_checked :
    ramseyCellCheck 29 7 7 (89/12) (⟨0, by decide⟩ : Fin 20) (34/7)
      ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells20Part16Through17Through18Through19_checked ramseyCells20Part20Through21Through22Through23_checked

private def ramseyCells20Part24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells20Part24Through25Through26Through27 ++ ramseyCells20Part28Through29Through30Through31
private theorem ramseyCells20Part24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) (89/12)
      ramseyCells20Part24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells20Part24Through25Through26Through27_checked ramseyCells20Part28Through29Through30Through31_checked

private def ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39 := ramseyCells20Part32Through33Through34Through35 ++ ramseyCells20Part36Through37Through38Through39
private theorem ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39_checked :
    ramseyCellCheck 29 7 7 (37/3) (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39 = true :=
  ramseyCellCheck_append ramseyCells20Part32Through33Through34Through35_checked ramseyCells20Part36Through37Through38Through39_checked

private def ramseyCells20Part40Through41Through42Through43Through44Through45Through46Through47 := ramseyCells20Part40Through41Through42Through43 ++ ramseyCells20Part44Through45Through46Through47
private theorem ramseyCells20Part40Through41Through42Through43Through44Through45Through46Through47_checked :
    ramseyCellCheck 29 7 7 (104/7) (⟨0, by decide⟩ : Fin 20) (37/3)
      ramseyCells20Part40Through41Through42Through43Through44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells20Part40Through41Through42Through43_checked ramseyCells20Part44Through45Through46Through47_checked

private def ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55 := ramseyCells20Part48Through49Through50Through51 ++ ramseyCells20Part52Through53Through54Through55
private theorem ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55_checked :
    ramseyCellCheck 29 7 7 (120/7) (⟨0, by decide⟩ : Fin 20) (104/7)
      ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55 = true :=
  ramseyCellCheck_append ramseyCells20Part48Through49Through50Through51_checked ramseyCells20Part52Through53Through54Through55_checked

private def ramseyCells20Part56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells20Part56Through57Through58Through59 ++ ramseyCells20Part60Through61Through62Through63
private theorem ramseyCells20Part56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (120/7)
      ramseyCells20Part56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part56Through57Through58Through59_checked ramseyCells20Part60Through61Through62Through63_checked

private def ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71 := ramseyCells20Part64Through65Through66Through67 ++ ramseyCells20Part68Through69Through70Through71
private theorem ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71_checked :
    ramseyCellCheck 29 7 7 (378/17) (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71 = true :=
  ramseyCellCheck_append ramseyCells20Part64Through65Through66Through67_checked ramseyCells20Part68Through69Through70Through71_checked

private def ramseyCells20Part72Through73Through74Through75Through76Through77Through78Through79 := ramseyCells20Part72Through73Through74Through75 ++ ramseyCells20Part76Through77Through78Through79
private theorem ramseyCells20Part72Through73Through74Through75Through76Through77Through78Through79_checked :
    ramseyCellCheck 29 7 7 (368/15) (⟨0, by decide⟩ : Fin 20) (378/17)
      ramseyCells20Part72Through73Through74Through75Through76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells20Part72Through73Through74Through75_checked ramseyCells20Part76Through77Through78Through79_checked

private def ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87 := ramseyCells20Part80Through81Through82Through83 ++ ramseyCells20Part84Through85Through86Through87
private theorem ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87_checked :
    ramseyCellCheck 29 7 7 (354/13) (⟨0, by decide⟩ : Fin 20) (368/15)
      ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87 = true :=
  ramseyCellCheck_append ramseyCells20Part80Through81Through82Through83_checked ramseyCells20Part84Through85Through86Through87_checked

private def ramseyCells20Part88Through89Through90Through91Through92Through93 := ramseyCells20Part88Through89Through90Through91 ++ ramseyCells20Part92Through93
private theorem ramseyCells20Part88Through89Through90Through91Through92Through93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) (354/13)
      ramseyCells20Part88Through89Through90Through91Through92Through93 = true :=
  ramseyCellCheck_append ramseyCells20Part88Through89Through90Through91_checked ramseyCells20Part92Through93_checked

private def ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7 ++ ramseyCells20Part8Through9Through10Through11Through12Through13Through14Through15
private theorem ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 29 7 7 (34/7) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7_checked ramseyCells20Part8Through9Through10Through11Through12Through13Through14Through15_checked

private def ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23 ++ ramseyCells20Part24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) (34/7)
      ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23_checked ramseyCells20Part24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 := ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39 ++ ramseyCells20Part40Through41Through42Through43Through44Through45Through46Through47
private theorem ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47_checked :
    ramseyCellCheck 29 7 7 (104/7) (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 = true :=
  ramseyCellCheck_append ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39_checked ramseyCells20Part40Through41Through42Through43Through44Through45Through46Through47_checked

private def ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55 ++ ramseyCells20Part56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (104/7)
      ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55_checked ramseyCells20Part56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 := ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71 ++ ramseyCells20Part72Through73Through74Through75Through76Through77Through78Through79
private theorem ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79_checked :
    ramseyCellCheck 29 7 7 (368/15) (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 = true :=
  ramseyCellCheck_append ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71_checked ramseyCells20Part72Through73Through74Through75Through76Through77Through78Through79_checked

private def ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 := ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87 ++ ramseyCells20Part88Through89Through90Through91Through92Through93
private theorem ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) (368/15)
      ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 = true :=
  ramseyCellCheck_append ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87_checked ramseyCells20Part88Through89Through90Through91Through92Through93_checked

private def ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 ++ ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 7 7 (39/4) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked ramseyCells20Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47 ++ ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) (39/4)
      ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47_checked ramseyCells20Part48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 := ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79 ++ ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93
private theorem ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) (139/7)
      ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 = true :=
  ramseyCellCheck_append ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79_checked ramseyCells20Part80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked

private def ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 := ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 ++ ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63
private theorem ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked :
    ramseyCellCheck 29 7 7 (139/7) (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked ramseyCells20Part32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked

private def ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 := ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63 ++ ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93
private theorem ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked :
    ramseyCellCheck 29 7 7 29 (⟨0, by decide⟩ : Fin 20) 0
      ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93 = true :=
  ramseyCellCheck_append ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63_checked ramseyCells20Part64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked

private theorem ramseyCover20 : ramseyLiftCover 29 7 7 20 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 20) rfl ramseyCells20Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32Through33Through34Through35Through36Through37Through38Through39Through40Through41Through42Through43Through44Through45Through46Through47Through48Through49Through50Through51Through52Through53Through54Through55Through56Through57Through58Through59Through60Through61Through62Through63Through64Through65Through66Through67Through68Through69Through70Through71Through72Through73Through74Through75Through76Through77Through78Through79Through80Through81Through82Through83Through84Through85Through86Through87Through88Through89Through90Through91Through92Through93_checked

private def ramseyCells4Part0 : List (RamseyCell 4) := [
  ⟨(7/2), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4)]⟩,
  ⟨8, [(⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(26/3), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨9, [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5)]⟩,
  ⟨18, [(⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(55/3), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3)]⟩,
  ⟨19, [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6)]⟩,
  ⟨(47/2), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨1, by decide⟩,2)]⟩,
  ⟨28, [(⟨3, by decide⟩,6), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨29, [(⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩
]
private theorem ramseyCells4Part0_checked :
    ramseyCellCheck 29 10 20 29 (⟨0, by decide⟩ : Fin 4) 0
      ramseyCells4Part0 = true := by decide +kernel

private theorem ramseyCover4 : ramseyLiftCover 29 10 20 4 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 4) rfl ramseyCells4Part0_checked

private def ramseyCells14Part0 : List (RamseyCell 14) := [
  ⟨(1/6), [(⟨9, by decide⟩,28), (⟨7, by decide⟩,17), (⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨4, by decide⟩,6), (⟨10, by decide⟩,35), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,59), (⟨3, by decide⟩,4), (⟨8, by decide⟩,23)]⟩,
  ⟨(1/5), [(⟨9, by decide⟩,28), (⟨7, by decide⟩,17), (⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨13, by decide⟩,59), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨8, by decide⟩,23)]⟩,
  ⟨(2/9), [(⟨9, by decide⟩,28), (⟨7, by decide⟩,17), (⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨13, by decide⟩,59), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(3/11), [(⟨7, by decide⟩,17), (⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨13, by decide⟩,59), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29)]⟩,
  ⟨(3/7), [(⟨7, by decide⟩,17), (⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨13, by decide⟩,59), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29)]⟩,
  ⟨(4/7), [(⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨13, by decide⟩,59), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29), (⟨7, by decide⟩,18)]⟩,
  ⟨(8/11), [(⟨11, by decide⟩,42), (⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨13, by decide⟩,59), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29), (⟨7, by decide⟩,18)]⟩,
  ⟨(7/9), [(⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨4, by decide⟩,6), (⟨13, by decide⟩,59), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29), (⟨7, by decide⟩,18), (⟨11, by decide⟩,43)]⟩,
  ⟨(4/5), [(⟨12, by decide⟩,50), (⟨5, by decide⟩,9), (⟨10, by decide⟩,35), (⟨13, by decide⟩,59), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29), (⟨7, by decide⟩,18), (⟨11, by decide⟩,43)]⟩,
  ⟨(5/6), [(⟨12, by decide⟩,50), (⟨10, by decide⟩,35), (⟨5, by decide⟩,9), (⟨13, by decide⟩,59), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,29), (⟨7, by decide⟩,18), (⟨11, by decide⟩,43)]⟩
]
private theorem ramseyCells14Part0_checked :
    ramseyCellCheck 29 10 9 (5/6) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0 = true := by decide +kernel

private def ramseyCells14Part1 : List (RamseyCell 14) := [
  ⟨(8/7), [(⟨10, by decide⟩,35), (⟨5, by decide⟩,9), (⟨13, by decide⟩,59), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨3, by decide⟩,4), (⟨7, by decide⟩,18), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51)]⟩,
  ⟨(5/4), [(⟨10, by decide⟩,35), (⟨5, by decide⟩,9), (⟨13, by decide⟩,59), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,23), (⟨1, by decide⟩,1), (⟨9, by decide⟩,29), (⟨3, by decide⟩,4), (⟨7, by decide⟩,18), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51)]⟩,
  ⟨(11/8), [(⟨10, by decide⟩,35), (⟨13, by decide⟩,59), (⟨5, by decide⟩,9), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,23), (⟨1, by decide⟩,1), (⟨9, by decide⟩,29), (⟨3, by decide⟩,4), (⟨11, by decide⟩,43), (⟨7, by decide⟩,18), (⟨12, by decide⟩,51)]⟩,
  ⟨(7/5), [(⟨10, by decide⟩,35), (⟨13, by decide⟩,59), (⟨5, by decide⟩,9), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,23), (⟨1, by decide⟩,1), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨3, by decide⟩,4), (⟨7, by decide⟩,18), (⟨12, by decide⟩,51)]⟩,
  ⟨(13/9), [(⟨10, by decide⟩,35), (⟨13, by decide⟩,59), (⟨5, by decide⟩,9), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,23), (⟨1, by decide⟩,1), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨3, by decide⟩,4), (⟨12, by decide⟩,51), (⟨7, by decide⟩,18)]⟩,
  ⟨(3/2), [(⟨10, by decide⟩,35), (⟨13, by decide⟩,59), (⟨5, by decide⟩,9), (⟨4, by decide⟩,6), (⟨6, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,23), (⟨1, by decide⟩,1), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51), (⟨3, by decide⟩,4), (⟨7, by decide⟩,18)]⟩,
  ⟨(21/13), [(⟨13, by decide⟩,59), (⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨2, by decide⟩,2), (⟨9, by decide⟩,29), (⟨1, by decide⟩,1), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36)]⟩,
  ⟨(9/5), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨2, by decide⟩,2), (⟨9, by decide⟩,29), (⟨1, by decide⟩,1), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36), (⟨13, by decide⟩,60)]⟩,
  ⟨(20/11), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨2, by decide⟩,2), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨1, by decide⟩,1), (⟨12, by decide⟩,51), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36), (⟨13, by decide⟩,60)]⟩,
  ⟨(13/7), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨2, by decide⟩,2), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51), (⟨1, by decide⟩,1), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36), (⟨13, by decide⟩,60)]⟩
]
private theorem ramseyCells14Part1_checked :
    ramseyCellCheck 29 10 9 (13/7) (⟨0, by decide⟩ : Fin 14) (5/6)
      ramseyCells14Part1 = true := by decide +kernel

private def ramseyCells14Part2 : List (RamseyCell 14) := [
  ⟨2, [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨2, by decide⟩,2), (⟨11, by decide⟩,43), (⟨12, by decide⟩,51), (⟨1, by decide⟩,1), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36), (⟨13, by decide⟩,60)]⟩,
  ⟨(21/10), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨2, by decide⟩,2), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨1, by decide⟩,1), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36)]⟩,
  ⟨(19/9), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨2, by decide⟩,2), (⟨11, by decide⟩,43), (⟨1, by decide⟩,1), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36)]⟩,
  ⟨(13/6), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,18), (⟨3, by decide⟩,4), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36)]⟩,
  ⟨(11/5), [(⟨5, by decide⟩,9), (⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36)]⟩,
  ⟨(12/5), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36), (⟨5, by decide⟩,10)]⟩,
  ⟨(18/7), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨1, by decide⟩,1), (⟨13, by decide⟩,60), (⟨3, by decide⟩,4), (⟨10, by decide⟩,36), (⟨5, by decide⟩,10)]⟩,
  ⟨(31/12), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨1, by decide⟩,1), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10)]⟩,
  ⟨(8/3), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨9, by decide⟩,29), (⟨12, by decide⟩,51), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨13, by decide⟩,60), (⟨1, by decide⟩,1), (⟨10, by decide⟩,36), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10)]⟩,
  ⟨(25/9), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨12, by decide⟩,51), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨13, by decide⟩,60), (⟨1, by decide⟩,1), (⟨10, by decide⟩,36), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10)]⟩
]
private theorem ramseyCells14Part2_checked :
    ramseyCellCheck 29 10 9 (25/9) (⟨0, by decide⟩ : Fin 14) (13/7)
      ramseyCells14Part2 = true := by decide +kernel

private def ramseyCells14Part3 : List (RamseyCell 14) := [
  ⟨(14/5), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨12, by decide⟩,51), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨2, by decide⟩,2), (⟨7, by decide⟩,18), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10)]⟩,
  ⟨(17/6), [(⟨6, by decide⟩,13), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨12, by decide⟩,51), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10)]⟩,
  ⟨(32/11), [(⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨12, by decide⟩,51), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨13, by decide⟩,60), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14)]⟩,
  ⟨3, [(⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨12, by decide⟩,51), (⟨9, by decide⟩,29), (⟨11, by decide⟩,43), (⟨7, by decide⟩,18), (⟨13, by decide⟩,60), (⟨2, by decide⟩,2), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14)]⟩,
  ⟨(25/8), [(⟨4, by decide⟩,6), (⟨12, by decide⟩,51), (⟨8, by decide⟩,23), (⟨11, by decide⟩,43), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14)]⟩,
  ⟨(13/4), [(⟨12, by decide⟩,51), (⟨4, by decide⟩,6), (⟨8, by decide⟩,23), (⟨11, by decide⟩,43), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨10, by decide⟩,36), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14)]⟩,
  ⟨(23/7), [(⟨8, by decide⟩,23), (⟨4, by decide⟩,6), (⟨11, by decide⟩,43), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52)]⟩,
  ⟨(10/3), [(⟨8, by decide⟩,23), (⟨11, by decide⟩,43), (⟨4, by decide⟩,6), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52)]⟩,
  ⟨(37/11), [(⟨11, by decide⟩,43), (⟨8, by decide⟩,23), (⟨4, by decide⟩,6), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52)]⟩,
  ⟨(27/8), [(⟨8, by decide⟩,23), (⟨4, by decide⟩,6), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44)]⟩
]
private theorem ramseyCells14Part3_checked :
    ramseyCellCheck 29 10 9 (27/8) (⟨0, by decide⟩ : Fin 14) (25/9)
      ramseyCells14Part3 = true := by decide +kernel

private def ramseyCells14Part4 : List (RamseyCell 14) := [
  ⟨(17/5), [(⟨4, by decide⟩,6), (⟨9, by decide⟩,29), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24)]⟩,
  ⟨(31/9), [(⟨9, by decide⟩,29), (⟨4, by decide⟩,6), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24)]⟩,
  ⟨(7/2), [(⟨4, by decide⟩,6), (⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24), (⟨9, by decide⟩,30)]⟩,
  ⟨(11/3), [(⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24), (⟨9, by decide⟩,30), (⟨4, by decide⟩,7)]⟩,
  ⟨(50/13), [(⟨13, by decide⟩,60), (⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨12, by decide⟩,52), (⟨6, by decide⟩,14), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24), (⟨9, by decide⟩,30), (⟨4, by decide⟩,7)]⟩,
  ⟨4, [(⟨7, by decide⟩,18), (⟨10, by decide⟩,36), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨12, by decide⟩,52), (⟨6, by decide⟩,14), (⟨11, by decide⟩,44), (⟨8, by decide⟩,24), (⟨9, by decide⟩,30), (⟨4, by decide⟩,7), (⟨13, by decide⟩,61)]⟩,
  ⟨(13/3), [(⟨10, by decide⟩,36), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,52), (⟨5, by decide⟩,10), (⟨11, by decide⟩,44), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨13, by decide⟩,61), (⟨4, by decide⟩,7)]⟩,
  ⟨(22/5), [(⟨10, by decide⟩,36), (⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨13, by decide⟩,61), (⟨4, by decide⟩,7)]⟩,
  ⟨(49/11), [(⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨13, by decide⟩,61), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37)]⟩,
  ⟨(32/7), [(⟨7, by decide⟩,18), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,52), (⟨1, by decide⟩,1), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨13, by decide⟩,61), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37)]⟩
]
private theorem ramseyCells14Part4_checked :
    ramseyCellCheck 29 10 9 (32/7) (⟨0, by decide⟩ : Fin 14) (27/8)
      ramseyCells14Part4 = true := by decide +kernel

private def ramseyCells14Part5 : List (RamseyCell 14) := [
  ⟨(23/5), [(⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,52), (⟨1, by decide⟩,1), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨13, by decide⟩,61), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(14/3), [(⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,52), (⟨1, by decide⟩,1), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨9, by decide⟩,30), (⟨13, by decide⟩,61), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(47/10), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,52), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨11, by decide⟩,44), (⟨5, by decide⟩,10), (⟨9, by decide⟩,30), (⟨6, by decide⟩,14), (⟨13, by decide⟩,61), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(33/7), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,52), (⟨3, by decide⟩,4), (⟨11, by decide⟩,44), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨9, by decide⟩,30), (⟨6, by decide⟩,14), (⟨13, by decide⟩,61), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(19/4), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,52), (⟨3, by decide⟩,4), (⟨11, by decide⟩,44), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨9, by decide⟩,30), (⟨13, by decide⟩,61), (⟨6, by decide⟩,14), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(39/8), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,52), (⟨3, by decide⟩,4), (⟨11, by decide⟩,44), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨13, by decide⟩,61), (⟨9, by decide⟩,30), (⟨6, by decide⟩,14), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨5, [(⟨2, by decide⟩,2), (⟨12, by decide⟩,52), (⟨3, by decide⟩,4), (⟨11, by decide⟩,44), (⟨1, by decide⟩,1), (⟨13, by decide⟩,61), (⟨5, by decide⟩,10), (⟨9, by decide⟩,30), (⟨6, by decide⟩,14), (⟨8, by decide⟩,24), (⟨4, by decide⟩,7), (⟨10, by decide⟩,37), (⟨7, by decide⟩,19)]⟩,
  ⟨(41/8), [(⟨12, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,44), (⟨3, by decide⟩,4), (⟨13, by decide⟩,61), (⟨1, by decide⟩,1), (⟨9, by decide⟩,30), (⟨5, by decide⟩,10), (⟨8, by decide⟩,24), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(21/4), [(⟨12, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,44), (⟨3, by decide⟩,4), (⟨13, by decide⟩,61), (⟨9, by decide⟩,30), (⟨1, by decide⟩,1), (⟨5, by decide⟩,10), (⟨8, by decide⟩,24), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(37/7), [(⟨12, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,44), (⟨3, by decide⟩,4), (⟨13, by decide⟩,61), (⟨9, by decide⟩,30), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,24), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩
]
private theorem ramseyCells14Part5_checked :
    ramseyCellCheck 29 10 9 (37/7) (⟨0, by decide⟩ : Fin 14) (32/7)
      ramseyCells14Part5 = true := by decide +kernel

private def ramseyCells14Part6 : List (RamseyCell 14) := [
  ⟨(53/10), [(⟨12, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,44), (⟨3, by decide⟩,4), (⟨13, by decide⟩,61), (⟨9, by decide⟩,30), (⟨5, by decide⟩,10), (⟨8, by decide⟩,24), (⟨1, by decide⟩,1), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(16/3), [(⟨12, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,44), (⟨13, by decide⟩,61), (⟨3, by decide⟩,4), (⟨9, by decide⟩,30), (⟨5, by decide⟩,10), (⟨8, by decide⟩,24), (⟨1, by decide⟩,1), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(27/5), [(⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨2, by decide⟩,2), (⟨13, by decide⟩,61), (⟨3, by decide⟩,4), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(61/11), [(⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨2, by decide⟩,2), (⟨13, by decide⟩,61), (⟨3, by decide⟩,4), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨1, by decide⟩,1), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨(17/3), [(⟨12, by decide⟩,52), (⟨11, by decide⟩,44), (⟨13, by decide⟩,61), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨1, by decide⟩,1), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19)]⟩,
  ⟨6, [(⟨11, by decide⟩,44), (⟨13, by decide⟩,61), (⟨2, by decide⟩,2), (⟨9, by decide⟩,30), (⟨3, by decide⟩,4), (⟨8, by decide⟩,24), (⟨5, by decide⟩,10), (⟨6, by decide⟩,14), (⟨1, by decide⟩,1), (⟨10, by decide⟩,37), (⟨4, by decide⟩,7), (⟨7, by decide⟩,19), (⟨12, by decide⟩,53)]⟩,
  ⟨(79/13), [(⟨13, by decide⟩,61), (⟨9, by decide⟩,30), (⟨2, by decide⟩,2), (⟨8, by decide⟩,24), (⟨3, by decide⟩,4), (⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨10, by decide⟩,37), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨11, by decide⟩,45)]⟩,
  ⟨(19/3), [(⟨9, by decide⟩,30), (⟨2, by decide⟩,2), (⟨8, by decide⟩,24), (⟨3, by decide⟩,4), (⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨10, by decide⟩,37), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨11, by decide⟩,45), (⟨13, by decide⟩,62)]⟩,
  ⟨(13/2), [(⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨10, by decide⟩,37), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨11, by decide⟩,45), (⟨13, by decide⟩,62)]⟩,
  ⟨(33/5), [(⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨10, by decide⟩,37), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45)]⟩
]
private theorem ramseyCells14Part6_checked :
    ramseyCellCheck 29 10 9 (33/5) (⟨0, by decide⟩ : Fin 14) (37/7)
      ramseyCells14Part6 = true := by decide +kernel

private def ramseyCells14Part7 : List (RamseyCell 14) := [
  ⟨(20/3), [(⟨9, by decide⟩,30), (⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45)]⟩,
  ⟨(47/7), [(⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨6, by decide⟩,14), (⟨3, by decide⟩,4), (⟨10, by decide⟩,37), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31)]⟩,
  ⟨(27/4), [(⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨6, by decide⟩,14), (⟨10, by decide⟩,37), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨12, by decide⟩,53), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31)]⟩,
  ⟨(55/8), [(⟨8, by decide⟩,24), (⟨2, by decide⟩,2), (⟨10, by decide⟩,37), (⟨6, by decide⟩,14), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨12, by decide⟩,53), (⟨4, by decide⟩,7), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31)]⟩,
  ⟨7, [(⟨8, by decide⟩,24), (⟨10, by decide⟩,37), (⟨2, by decide⟩,2), (⟨6, by decide⟩,14), (⟨3, by decide⟩,4), (⟨5, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,19), (⟨12, by decide⟩,53), (⟨4, by decide⟩,7), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31)]⟩,
  ⟨(78/11), [(⟨10, by decide⟩,37), (⟨6, by decide⟩,14), (⟨2, by decide⟩,2), (⟨5, by decide⟩,10), (⟨3, by decide⟩,4), (⟨7, by decide⟩,19), (⟨1, by decide⟩,1), (⟨12, by decide⟩,53), (⟨4, by decide⟩,7), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25)]⟩,
  ⟨(36/5), [(⟨10, by decide⟩,37), (⟨6, by decide⟩,14), (⟨2, by decide⟩,2), (⟨5, by decide⟩,10), (⟨3, by decide⟩,4), (⟨7, by decide⟩,19), (⟨12, by decide⟩,53), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25)]⟩,
  ⟨(65/9), [(⟨10, by decide⟩,37), (⟨6, by decide⟩,14), (⟨2, by decide⟩,2), (⟨5, by decide⟩,10), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25)]⟩,
  ⟨(73/10), [(⟨10, by decide⟩,37), (⟨6, by decide⟩,14), (⟨2, by decide⟩,2), (⟨5, by decide⟩,10), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨1, by decide⟩,1), (⟨13, by decide⟩,62), (⟨4, by decide⟩,7), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25)]⟩,
  ⟨(22/3), [(⟨6, by decide⟩,14), (⟨2, by decide⟩,2), (⟨5, by decide⟩,10), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨1, by decide⟩,1), (⟨13, by decide⟩,62), (⟨4, by decide⟩,7), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38)]⟩
]
private theorem ramseyCells14Part7_checked :
    ramseyCellCheck 29 10 9 (22/3) (⟨0, by decide⟩ : Fin 14) (33/5)
      ramseyCells14Part7 = true := by decide +kernel

private def ramseyCells14Part8 : List (RamseyCell 14) := [
  ⟨(89/12), [(⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨1, by decide⟩,1), (⟨13, by decide⟩,62), (⟨4, by decide⟩,7), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38)]⟩,
  ⟨(52/7), [(⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨13, by decide⟩,62), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨11, by decide⟩,45), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38)]⟩,
  ⟨(38/5), [(⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨13, by decide⟩,62), (⟨1, by decide⟩,1), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38)]⟩,
  ⟨(23/3), [(⟨6, by decide⟩,14), (⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38)]⟩,
  ⟨(47/6), [(⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨7, by decide⟩,19), (⟨13, by decide⟩,62), (⟨11, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15)]⟩,
  ⟨(71/9), [(⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨12, by decide⟩,53), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15)]⟩,
  ⟨(79/10), [(⟨5, by decide⟩,10), (⟨2, by decide⟩,2), (⟨12, by decide⟩,53), (⟨3, by decide⟩,4), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15)]⟩,
  ⟨8, [(⟨5, by decide⟩,10), (⟨12, by decide⟩,53), (⟨2, by decide⟩,2), (⟨3, by decide⟩,4), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15)]⟩,
  ⟨(97/12), [(⟨12, by decide⟩,53), (⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11)]⟩,
  ⟨(57/7), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨12, by decide⟩,54)]⟩
]
private theorem ramseyCells14Part8_checked :
    ramseyCellCheck 29 10 9 (57/7) (⟨0, by decide⟩ : Fin 14) (22/3)
      ramseyCells14Part8 = true := by decide +kernel

private def ramseyCells14Part9 : List (RamseyCell 14) := [
  ⟨(90/11), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨13, by decide⟩,62), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨12, by decide⟩,54), (⟨5, by decide⟩,11)]⟩,
  ⟨(41/5), [(⟨3, by decide⟩,4), (⟨13, by decide⟩,62), (⟨2, by decide⟩,2), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨12, by decide⟩,54), (⟨5, by decide⟩,11)]⟩,
  ⟨(108/13), [(⟨13, by decide⟩,62), (⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨12, by decide⟩,54), (⟨5, by decide⟩,11)]⟩,
  ⟨(17/2), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨7, by decide⟩,19), (⟨11, by decide⟩,45), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨8, by decide⟩,25), (⟨10, by decide⟩,38), (⟨6, by decide⟩,15), (⟨12, by decide⟩,54), (⟨5, by decide⟩,11), (⟨13, by decide⟩,63)]⟩,
  ⟨(77/9), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨11, by decide⟩,45), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11)]⟩,
  ⟨(43/5), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,45), (⟨2, by decide⟩,2), (⟨7, by decide⟩,19), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11)]⟩,
  ⟨(69/8), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,45), (⟨7, by decide⟩,19), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11)]⟩,
  ⟨(95/11), [(⟨11, by decide⟩,45), (⟨3, by decide⟩,4), (⟨7, by decide⟩,19), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11)]⟩,
  ⟨(26/3), [(⟨3, by decide⟩,4), (⟨7, by decide⟩,19), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46)]⟩,
  ⟨(61/7), [(⟨7, by decide⟩,19), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46), (⟨3, by decide⟩,5)]⟩
]
private theorem ramseyCells14Part9_checked :
    ramseyCellCheck 29 10 9 (61/7) (⟨0, by decide⟩ : Fin 14) (57/7)
      ramseyCells14Part9 = true := by decide +kernel

private def ramseyCells14Part10 : List (RamseyCell 14) := [
  ⟨(35/4), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46), (⟨3, by decide⟩,5), (⟨7, by decide⟩,20)]⟩,
  ⟨(62/7), [(⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨1, by decide⟩,1), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨6, by decide⟩,15), (⟨13, by decide⟩,63), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5)]⟩,
  ⟨9, [(⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨1, by decide⟩,1), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5)]⟩,
  ⟨(55/6), [(⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨1, by decide⟩,1), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨11, by decide⟩,46), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(46/5), [(⟨4, by decide⟩,7), (⟨9, by decide⟩,31), (⟨1, by decide⟩,1), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨11, by decide⟩,46), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(83/9), [(⟨9, by decide⟩,31), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨11, by decide⟩,46), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(66/7), [(⟨9, by decide⟩,31), (⟨4, by decide⟩,7), (⟨10, by decide⟩,38), (⟨1, by decide⟩,1), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨11, by decide⟩,46), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(107/11), [(⟨9, by decide⟩,31), (⟨4, by decide⟩,7), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨1, by decide⟩,1), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨11, by decide⟩,46), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(49/5), [(⟨9, by decide⟩,31), (⟨4, by decide⟩,7), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨1, by decide⟩,1), (⟨13, by decide⟩,63), (⟨6, by decide⟩,15), (⟨11, by decide⟩,46), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(59/6), [(⟨9, by decide⟩,31), (⟨4, by decide⟩,7), (⟨10, by decide⟩,38), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨1, by decide⟩,1), (⟨13, by decide⟩,63), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩
]
private theorem ramseyCells14Part10_checked :
    ramseyCellCheck 29 10 9 (59/6) (⟨0, by decide⟩ : Fin 14) (61/7)
      ramseyCells14Part10 = true := by decide +kernel

private def ramseyCells14Part11 : List (RamseyCell 14) := [
  ⟨(89/9), [(⟨9, by decide⟩,31), (⟨10, by decide⟩,38), (⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(71/7), [(⟨10, by decide⟩,38), (⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,32)]⟩,
  ⟨(51/5), [(⟨10, by decide⟩,38), (⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3)]⟩,
  ⟨(41/4), [(⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3), (⟨10, by decide⟩,39)]⟩,
  ⟨(83/8), [(⟨4, by decide⟩,7), (⟨12, by decide⟩,54), (⟨8, by decide⟩,25), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3), (⟨10, by decide⟩,39)]⟩,
  ⟨(52/5), [(⟨12, by decide⟩,54), (⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨13, by decide⟩,63), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3), (⟨10, by decide⟩,39)]⟩,
  ⟨(94/9), [(⟨12, by decide⟩,54), (⟨4, by decide⟩,7), (⟨13, by decide⟩,63), (⟨8, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3), (⟨10, by decide⟩,39)]⟩,
  ⟨(21/2), [(⟨12, by decide⟩,54), (⟨13, by decide⟩,63), (⟨4, by decide⟩,7), (⟨8, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨5, by decide⟩,11), (⟨7, by decide⟩,20), (⟨3, by decide⟩,5), (⟨9, by decide⟩,32), (⟨2, by decide⟩,3), (⟨10, by decide⟩,39)]⟩,
  ⟨(137/13), [(⟨13, by decide⟩,63), (⟨8, by decide⟩,25), (⟨4, by decide⟩,7), (⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨2, by decide⟩,3), (⟨12, by decide⟩,55)]⟩,
  ⟨(85/8), [(⟨8, by decide⟩,25), (⟨4, by decide⟩,7), (⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨2, by decide⟩,3), (⟨12, by decide⟩,55), (⟨13, by decide⟩,64)]⟩
]
private theorem ramseyCells14Part11_checked :
    ramseyCellCheck 29 10 9 (85/8) (⟨0, by decide⟩ : Fin 14) (59/6)
      ramseyCells14Part11 = true := by decide +kernel

private def ramseyCells14Part12 : List (RamseyCell 14) := [
  ⟨(43/4), [(⟨4, by decide⟩,7), (⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨2, by decide⟩,3), (⟨12, by decide⟩,55), (⟨13, by decide⟩,64), (⟨8, by decide⟩,26)]⟩,
  ⟨(54/5), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨2, by decide⟩,3), (⟨12, by decide⟩,55), (⟨13, by decide⟩,64), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(119/11), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨2, by decide⟩,3), (⟨13, by decide⟩,64), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(76/7), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨3, by decide⟩,5), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨13, by decide⟩,64), (⟨2, by decide⟩,3), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨11, [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨3, by decide⟩,5), (⟨12, by decide⟩,55), (⟨13, by decide⟩,64), (⟨2, by decide⟩,3), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(111/10), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨3, by decide⟩,5), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨2, by decide⟩,3), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(100/9), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨3, by decide⟩,5), (⟨12, by decide⟩,55), (⟨2, by decide⟩,3), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(67/6), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨8, by decide⟩,26), (⟨4, by decide⟩,8)]⟩,
  ⟨(56/5), [(⟨11, by decide⟩,46), (⟨1, by decide⟩,1), (⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(124/11), [(⟨11, by decide⟩,46), (⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩
]
private theorem ramseyCells14Part12_checked :
    ramseyCellCheck 29 10 9 (124/11) (⟨0, by decide⟩ : Fin 14) (85/8)
      ramseyCells14Part12 = true := by decide +kernel

private def ramseyCells14Part13 : List (RamseyCell 14) := [
  ⟨(81/7), [(⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨11, by decide⟩,47)]⟩,
  ⟨(35/3), [(⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨2, by decide⟩,3), (⟨11, by decide⟩,47), (⟨4, by decide⟩,8)]⟩,
  ⟨(106/9), [(⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨13, by decide⟩,64), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨2, by decide⟩,3), (⟨11, by decide⟩,47), (⟨4, by decide⟩,8)]⟩,
  ⟨(59/5), [(⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨13, by decide⟩,64), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨3, by decide⟩,5), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(71/6), [(⟨6, by decide⟩,15), (⟨1, by decide⟩,1), (⟨7, by decide⟩,20), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨13, by decide⟩,64), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,47), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨12, [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨13, by decide⟩,64), (⟨10, by decide⟩,39), (⟨12, by decide⟩,55), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,47), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(97/8), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨13, by decide⟩,64), (⟨9, by decide⟩,32), (⟨12, by decide⟩,55), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,47), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(49/4), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨1, by decide⟩,1), (⟨13, by decide⟩,64), (⟨5, by decide⟩,11), (⟨9, by decide⟩,32), (⟨12, by decide⟩,55), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨11, by decide⟩,47), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(86/7), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨1, by decide⟩,1), (⟨9, by decide⟩,32), (⟨5, by decide⟩,11), (⟨12, by decide⟩,55), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(37/3), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨1, by decide⟩,1), (⟨9, by decide⟩,32), (⟨12, by decide⟩,55), (⟨5, by decide⟩,11), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩
]
private theorem ramseyCells14Part13_checked :
    ramseyCellCheck 29 10 9 (37/3) (⟨0, by decide⟩ : Fin 14) (124/11)
      ramseyCells14Part13 = true := by decide +kernel

private def ramseyCells14Part14 : List (RamseyCell 14) := [
  ⟨(136/11), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨1, by decide⟩,1), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨5, by decide⟩,11), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(99/8), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨1, by decide⟩,1), (⟨9, by decide⟩,32), (⟨5, by decide⟩,11), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(62/5), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨10, by decide⟩,39), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(112/9), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨1, by decide⟩,1), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(25/2), [(⟨6, by decide⟩,15), (⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8)]⟩,
  ⟨(38/3), [(⟨7, by decide⟩,20), (⟨13, by decide⟩,64), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16)]⟩,
  ⟨(166/13), [(⟨13, by decide⟩,64), (⟨7, by decide⟩,20), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16)]⟩,
  ⟨(90/7), [(⟨7, by decide⟩,20), (⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨13, by decide⟩,65)]⟩,
  ⟨(155/12), [(⟨12, by decide⟩,55), (⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨13, by decide⟩,65), (⟨7, by decide⟩,21)]⟩,
  ⟨13, [(⟨9, by decide⟩,32), (⟨10, by decide⟩,39), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨11, by decide⟩,47), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨13, by decide⟩,65), (⟨7, by decide⟩,21), (⟨12, by decide⟩,56)]⟩
]
private theorem ramseyCells14Part14_checked :
    ramseyCellCheck 29 10 9 13 (⟨0, by decide⟩ : Fin 14) (37/3)
      ramseyCells14Part14 = true := by decide +kernel

private def ramseyCells14Part15 : List (RamseyCell 14) := [
  ⟨(131/10), [(⟨10, by decide⟩,39), (⟨9, by decide⟩,32), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,65), (⟨6, by decide⟩,16), (⟨12, by decide⟩,56), (⟨7, by decide⟩,21)]⟩,
  ⟨(118/9), [(⟨9, by decide⟩,32), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,65), (⟨6, by decide⟩,16), (⟨12, by decide⟩,56), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40)]⟩,
  ⟨(40/3), [(⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,65), (⟨6, by decide⟩,16), (⟨12, by decide⟩,56), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33)]⟩,
  ⟨(67/5), [(⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,65), (⟨12, by decide⟩,56), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33)]⟩,
  ⟨(148/11), [(⟨5, by decide⟩,11), (⟨11, by decide⟩,47), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,65), (⟨12, by decide⟩,56), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33)]⟩,
  ⟨(95/7), [(⟨5, by decide⟩,11), (⟨11, by decide⟩,47), (⟨1, by decide⟩,1), (⟨8, by decide⟩,26), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,65), (⟨2, by decide⟩,3), (⟨12, by decide⟩,56), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33)]⟩,
  ⟨(41/3), [(⟨5, by decide⟩,11), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,65), (⟨2, by decide⟩,3), (⟨12, by decide⟩,56), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33)]⟩,
  ⟨(137/10), [(⟨5, by decide⟩,11), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨13, by decide⟩,65), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨12, by decide⟩,56), (⟨6, by decide⟩,16), (⟨10, by decide⟩,40), (⟨7, by decide⟩,21), (⟨9, by decide⟩,33)]⟩,
  ⟨(69/5), [(⟨5, by decide⟩,11), (⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨13, by decide⟩,65), (⟨4, by decide⟩,8), (⟨12, by decide⟩,56), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨10, by decide⟩,40), (⟨7, by decide⟩,21), (⟨9, by decide⟩,33)]⟩,
  ⟨(153/11), [(⟨11, by decide⟩,47), (⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨13, by decide⟩,65), (⟨4, by decide⟩,8), (⟨12, by decide⟩,56), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨10, by decide⟩,40), (⟨7, by decide⟩,21), (⟨9, by decide⟩,33), (⟨5, by decide⟩,12)]⟩
]
private theorem ramseyCells14Part15_checked :
    ramseyCellCheck 29 10 9 (153/11) (⟨0, by decide⟩ : Fin 14) 13
      ramseyCells14Part15 = true := by decide +kernel

private def ramseyCells14Part16 : List (RamseyCell 14) := [
  ⟨14, [(⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨13, by decide⟩,65), (⟨4, by decide⟩,8), (⟨12, by decide⟩,56), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨10, by decide⟩,40), (⟨7, by decide⟩,21), (⟨9, by decide⟩,33), (⟨5, by decide⟩,12), (⟨11, by decide⟩,48)]⟩,
  ⟨(113/8), [(⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨3, by decide⟩,5), (⟨12, by decide⟩,56), (⟨4, by decide⟩,8), (⟨2, by decide⟩,3), (⟨10, by decide⟩,40), (⟨6, by decide⟩,16), (⟨9, by decide⟩,33), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12)]⟩,
  ⟨(57/4), [(⟨8, by decide⟩,26), (⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨3, by decide⟩,5), (⟨12, by decide⟩,56), (⟨4, by decide⟩,8), (⟨10, by decide⟩,40), (⟨2, by decide⟩,3), (⟨6, by decide⟩,16), (⟨9, by decide⟩,33), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12)]⟩,
  ⟨(100/7), [(⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨3, by decide⟩,5), (⟨12, by decide⟩,56), (⟨4, by decide⟩,8), (⟨10, by decide⟩,40), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨9, by decide⟩,33), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12), (⟨8, by decide⟩,27)]⟩,
  ⟨(43/3), [(⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨3, by decide⟩,5), (⟨12, by decide⟩,56), (⟨4, by decide⟩,8), (⟨10, by decide⟩,40), (⟨6, by decide⟩,16), (⟨9, by decide⟩,33), (⟨2, by decide⟩,3), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12), (⟨8, by decide⟩,27)]⟩,
  ⟨(72/5), [(⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨12, by decide⟩,56), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12), (⟨8, by decide⟩,27)]⟩,
  ⟨(44/3), [(⟨1, by decide⟩,1), (⟨13, by decide⟩,65), (⟨12, by decide⟩,56), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨2, by decide⟩,3), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12), (⟨8, by decide⟩,27)]⟩,
  ⟨15, [(⟨13, by decide⟩,65), (⟨1, by decide⟩,1), (⟨12, by decide⟩,56), (⟨3, by decide⟩,5), (⟨10, by decide⟩,40), (⟨4, by decide⟩,8), (⟨9, by decide⟩,33), (⟨6, by decide⟩,16), (⟨7, by decide⟩,21), (⟨2, by decide⟩,3), (⟨11, by decide⟩,48), (⟨5, by decide⟩,12), (⟨8, by decide⟩,27)]⟩,
  ⟨(46/3), [(⟨12, by decide⟩,56), (⟨1, by decide⟩,1), (⟨10, by decide⟩,40), (⟨3, by decide⟩,5), (⟨9, by decide⟩,33), (⟨4, by decide⟩,8), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨11, by decide⟩,48), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨13, by decide⟩,66)]⟩,
  ⟨(78/5), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨11, by decide⟩,48), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨13, by decide⟩,66), (⟨12, by decide⟩,57)]⟩
]
private theorem ramseyCells14Part16_checked :
    ramseyCellCheck 29 10 9 (78/5) (⟨0, by decide⟩ : Fin 14) (153/11)
      ramseyCells14Part16 = true := by decide +kernel

private def ramseyCells14Part17 : List (RamseyCell 14) := [
  ⟨(47/3), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,40), (⟨9, by decide⟩,33), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨13, by decide⟩,66), (⟨12, by decide⟩,57)]⟩,
  ⟨(110/7), [(⟨10, by decide⟩,40), (⟨1, by decide⟩,1), (⟨9, by decide⟩,33), (⟨3, by decide⟩,5), (⟨7, by decide⟩,21), (⟨4, by decide⟩,8), (⟨11, by decide⟩,48), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨13, by decide⟩,66), (⟨12, by decide⟩,57)]⟩,
  ⟨(63/4), [(⟨10, by decide⟩,40), (⟨1, by decide⟩,1), (⟨9, by decide⟩,33), (⟨3, by decide⟩,5), (⟨7, by decide⟩,21), (⟨11, by decide⟩,48), (⟨4, by decide⟩,8), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨13, by decide⟩,66), (⟨12, by decide⟩,57)]⟩,
  ⟨(127/8), [(⟨10, by decide⟩,40), (⟨1, by decide⟩,1), (⟨9, by decide⟩,33), (⟨3, by decide⟩,5), (⟨11, by decide⟩,48), (⟨7, by decide⟩,21), (⟨4, by decide⟩,8), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨13, by decide⟩,66), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57)]⟩,
  ⟨16, [(⟨10, by decide⟩,40), (⟨1, by decide⟩,1), (⟨9, by decide⟩,33), (⟨11, by decide⟩,48), (⟨3, by decide⟩,5), (⟨7, by decide⟩,21), (⟨4, by decide⟩,8), (⟨6, by decide⟩,16), (⟨2, by decide⟩,3), (⟨8, by decide⟩,27), (⟨13, by decide⟩,66), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57)]⟩,
  ⟨(177/11), [(⟨9, by decide⟩,33), (⟨1, by decide⟩,1), (⟨11, by decide⟩,48), (⟨7, by decide⟩,21), (⟨3, by decide⟩,5), (⟨6, by decide⟩,16), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨13, by decide⟩,66), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57), (⟨10, by decide⟩,41)]⟩,
  ⟨(81/5), [(⟨9, by decide⟩,33), (⟨1, by decide⟩,1), (⟨11, by decide⟩,48), (⟨7, by decide⟩,21), (⟨3, by decide⟩,5), (⟨6, by decide⟩,16), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨13, by decide⟩,66), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57), (⟨10, by decide⟩,41)]⟩,
  ⟨(163/10), [(⟨9, by decide⟩,33), (⟨1, by decide⟩,1), (⟨11, by decide⟩,48), (⟨7, by decide⟩,21), (⟨3, by decide⟩,5), (⟨6, by decide⟩,16), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57), (⟨10, by decide⟩,41)]⟩,
  ⟨(49/3), [(⟨9, by decide⟩,33), (⟨11, by decide⟩,48), (⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨3, by decide⟩,5), (⟨6, by decide⟩,16), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57), (⟨10, by decide⟩,41)]⟩,
  ⟨(115/7), [(⟨11, by decide⟩,48), (⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨12, by decide⟩,57), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34)]⟩
]
private theorem ramseyCells14Part17_checked :
    ramseyCellCheck 29 10 9 (115/7) (⟨0, by decide⟩ : Fin 14) (78/5)
      ramseyCells14Part17 = true := by decide +kernel

private def ramseyCells14Part18 : List (RamseyCell 14) := [
  ⟨(182/11), [(⟨11, by decide⟩,48), (⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34)]⟩,
  ⟨(83/5), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨2, by decide⟩,3), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49)]⟩,
  ⟨(50/3), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49)]⟩,
  ⟨(152/9), [(⟨7, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨13, by decide⟩,66), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49)]⟩,
  ⟨(169/10), [(⟨7, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨13, by decide⟩,66), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49)]⟩,
  ⟨17, [(⟨7, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,16), (⟨13, by decide⟩,66), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨2, by decide⟩,3), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49)]⟩,
  ⟨(205/12), [(⟨6, by decide⟩,16), (⟨1, by decide⟩,1), (⟨13, by decide⟩,66), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49), (⟨7, by decide⟩,22)]⟩,
  ⟨(120/7), [(⟨6, by decide⟩,16), (⟨13, by decide⟩,66), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49), (⟨7, by decide⟩,22)]⟩,
  ⟨(224/13), [(⟨13, by decide⟩,66), (⟨6, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49), (⟨7, by decide⟩,22)]⟩,
  ⟨(52/3), [(⟨6, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49), (⟨7, by decide⟩,22), (⟨13, by decide⟩,67)]⟩
]
private theorem ramseyCells14Part18_checked :
    ramseyCellCheck 29 10 9 (52/3) (⟨0, by decide⟩ : Fin 14) (115/7)
      ramseyCells14Part18 = true := by decide +kernel

private def ramseyCells14Part19 : List (RamseyCell 14) := [
  ⟨(35/2), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨12, by decide⟩,57), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨9, by decide⟩,34), (⟨11, by decide⟩,49), (⟨7, by decide⟩,22), (⟨13, by decide⟩,67), (⟨6, by decide⟩,17)]⟩,
  ⟨(158/9), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨12, by decide⟩,57), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(88/5), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨12, by decide⟩,57), (⟨3, by decide⟩,5), (⟨8, by decide⟩,27), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(141/8), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨12, by decide⟩,57), (⟨8, by decide⟩,27), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(194/11), [(⟨1, by decide⟩,1), (⟨12, by decide⟩,57), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(53/3), [(⟨12, by decide⟩,57), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(124/7), [(⟨12, by decide⟩,57), (⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨8, by decide⟩,27), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(71/4), [(⟨12, by decide⟩,57), (⟨4, by decide⟩,8), (⟨8, by decide⟩,27), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17)]⟩,
  ⟨(143/8), [(⟨8, by decide⟩,27), (⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨2, by decide⟩,3), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨12, by decide⟩,58)]⟩,
  ⟨18, [(⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨2, by decide⟩,3), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨12, by decide⟩,58), (⟨8, by decide⟩,28)]⟩
]
private theorem ramseyCells14Part19_checked :
    ramseyCellCheck 29 10 9 18 (⟨0, by decide⟩ : Fin 14) (52/3)
      ramseyCells14Part19 = true := by decide +kernel

private def ramseyCells14Part20 : List (RamseyCell 14) := [
  ⟨(109/6), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨2, by decide⟩,3), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨12, by decide⟩,58), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9)]⟩,
  ⟨(91/5), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,12), (⟨10, by decide⟩,41), (⟨2, by decide⟩,3), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9)]⟩,
  ⟨(164/9), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9)]⟩,
  ⟨(55/3), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨11, by decide⟩,49), (⟨2, by decide⟩,3), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9)]⟩,
  ⟨(129/7), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨11, by decide⟩,49), (⟨2, by decide⟩,3), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(206/11), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨2, by decide⟩,3), (⟨13, by decide⟩,67), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(94/5), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨12, by decide⟩,58), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(113/6), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨5, by decide⟩,12), (⟨11, by decide⟩,49), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(170/9), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,41), (⟨11, by decide⟩,49), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(189/10), [(⟨10, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,49), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩
]
private theorem ramseyCells14Part20_checked :
    ramseyCellCheck 29 10 9 (189/10) (⟨0, by decide⟩ : Fin 14) 18
      ramseyCells14Part20 = true := by decide +kernel

private def ramseyCells14Part21 : List (RamseyCell 14) := [
  ⟨19, [(⟨1, by decide⟩,1), (⟨11, by decide⟩,49), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨10, by decide⟩,42)]⟩,
  ⟨(134/7), [(⟨11, by decide⟩,49), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨10, by decide⟩,42), (⟨1, by decide⟩,2)]⟩,
  ⟨(211/11), [(⟨11, by decide⟩,49), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨1, by decide⟩,2)]⟩,
  ⟨(96/5), [(⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨1, by decide⟩,2), (⟨11, by decide⟩,50)]⟩,
  ⟨(77/4), [(⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨13, by decide⟩,67), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨11, by decide⟩,50), (⟨1, by decide⟩,2)]⟩,
  ⟨(155/8), [(⟨5, by decide⟩,12), (⟨13, by decide⟩,67), (⟨9, by decide⟩,34), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨11, by decide⟩,50), (⟨1, by decide⟩,2)]⟩,
  ⟨(253/13), [(⟨13, by decide⟩,67), (⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨11, by decide⟩,50), (⟨1, by decide⟩,2)]⟩,
  ⟨(39/2), [(⟨5, by decide⟩,12), (⟨9, by decide⟩,34), (⟨2, by decide⟩,3), (⟨12, by decide⟩,58), (⟨7, by decide⟩,22), (⟨6, by decide⟩,17), (⟨8, by decide⟩,28), (⟨4, by decide⟩,9), (⟨10, by decide⟩,42), (⟨3, by decide⟩,6), (⟨11, by decide⟩,50), (⟨1, by decide⟩,2), (⟨13, by decide⟩,68)]⟩,
  ⟨(176/9), [(⟨9, by decide⟩,34), (⟨5, by decide⟩,12), (⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨3, by decide⟩,6), (⟨13, by decide⟩,68), (⟨1, by decide⟩,2)]⟩,
  ⟨(98/5), [(⟨5, by decide⟩,12), (⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨3, by decide⟩,6), (⟨13, by decide⟩,68), (⟨1, by decide⟩,2), (⟨9, by decide⟩,35)]⟩
]
private theorem ramseyCells14Part21_checked :
    ramseyCellCheck 29 10 9 (98/5) (⟨0, by decide⟩ : Fin 14) (189/10)
      ramseyCells14Part21 = true := by decide +kernel

private def ramseyCells14Part22 : List (RamseyCell 14) := [
  ⟨(157/8), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨3, by decide⟩,6), (⟨13, by decide⟩,68), (⟨1, by decide⟩,2), (⟨9, by decide⟩,35), (⟨5, by decide⟩,13)]⟩,
  ⟨(79/4), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨3, by decide⟩,6), (⟨13, by decide⟩,68), (⟨9, by decide⟩,35), (⟨1, by decide⟩,2), (⟨5, by decide⟩,13)]⟩,
  ⟨(99/5), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨3, by decide⟩,6), (⟨13, by decide⟩,68), (⟨9, by decide⟩,35), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(139/7), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨4, by decide⟩,9), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨3, by decide⟩,6), (⟨9, by decide⟩,35), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(181/9), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨4, by decide⟩,9), (⟨13, by decide⟩,68), (⟨3, by decide⟩,6), (⟨9, by decide⟩,35), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(121/6), [(⟨12, by decide⟩,58), (⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨9, by decide⟩,35), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(101/5), [(⟨2, by decide⟩,3), (⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨9, by decide⟩,35), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨12, by decide⟩,59)]⟩,
  ⟨(223/11), [(⟨7, by decide⟩,22), (⟨2, by decide⟩,3), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨9, by decide⟩,35), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨12, by decide⟩,59)]⟩,
  ⟨(144/7), [(⟨7, by decide⟩,22), (⟨2, by decide⟩,3), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨9, by decide⟩,35), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨12, by decide⟩,59), (⟨1, by decide⟩,2)]⟩,
  ⟨(187/9), [(⟨7, by decide⟩,22), (⟨2, by decide⟩,3), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨9, by decide⟩,35), (⟨3, by decide⟩,6), (⟨12, by decide⟩,59), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩
]
private theorem ramseyCells14Part22_checked :
    ramseyCellCheck 29 10 9 (187/9) (⟨0, by decide⟩ : Fin 14) (98/5)
      ramseyCells14Part22 = true := by decide +kernel

private def ramseyCells14Part23 : List (RamseyCell 14) := [
  ⟨(104/5), [(⟨7, by decide⟩,22), (⟨2, by decide⟩,3), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨4, by decide⟩,9), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(125/6), [(⟨7, by decide⟩,22), (⟨2, by decide⟩,3), (⟨8, by decide⟩,28), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨12, by decide⟩,59), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨21, [(⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨13, by decide⟩,68), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨12, by decide⟩,59), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(148/7), [(⟨7, by decide⟩,22), (⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨13, by decide⟩,68), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨12, by decide⟩,59), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(85/4), [(⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17), (⟨10, by decide⟩,42), (⟨13, by decide⟩,68), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨12, by decide⟩,59), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(149/7), [(⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨10, by decide⟩,42), (⟨6, by decide⟩,17), (⟨13, by decide⟩,68), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(64/3), [(⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨10, by decide⟩,42), (⟨13, by decide⟩,68), (⟨6, by decide⟩,17), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(235/11), [(⟨8, by decide⟩,28), (⟨2, by decide⟩,3), (⟨13, by decide⟩,68), (⟨10, by decide⟩,42), (⟨6, by decide⟩,17), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(171/8), [(⟨8, by decide⟩,28), (⟨13, by decide⟩,68), (⟨2, by decide⟩,3), (⟨10, by decide⟩,42), (⟨6, by decide⟩,17), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(107/5), [(⟨8, by decide⟩,28), (⟨13, by decide⟩,68), (⟨10, by decide⟩,42), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17), (⟨11, by decide⟩,50), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩
]
private theorem ramseyCells14Part23_checked :
    ramseyCellCheck 29 10 9 (107/5) (⟨0, by decide⟩ : Fin 14) (187/9)
      ramseyCells14Part23 = true := by decide +kernel

private def ramseyCells14Part24 : List (RamseyCell 14) := [
  ⟨(193/9), [(⟨8, by decide⟩,28), (⟨13, by decide⟩,68), (⟨10, by decide⟩,42), (⟨2, by decide⟩,3), (⟨11, by decide⟩,50), (⟨6, by decide⟩,17), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(43/2), [(⟨8, by decide⟩,28), (⟨13, by decide⟩,68), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6), (⟨5, by decide⟩,13), (⟨1, by decide⟩,2), (⟨7, by decide⟩,23)]⟩,
  ⟨(282/13), [(⟨13, by decide⟩,68), (⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨1, by decide⟩,2), (⟨8, by decide⟩,29)]⟩,
  ⟨(109/5), [(⟨10, by decide⟩,42), (⟨11, by decide⟩,50), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨1, by decide⟩,2), (⟨8, by decide⟩,29), (⟨13, by decide⟩,69)]⟩,
  ⟨(240/11), [(⟨11, by decide⟩,50), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨1, by decide⟩,2), (⟨8, by decide⟩,29), (⟨13, by decide⟩,69), (⟨10, by decide⟩,43)]⟩,
  ⟨(153/7), [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨1, by decide⟩,2), (⟨8, by decide⟩,29), (⟨13, by decide⟩,69), (⟨10, by decide⟩,43), (⟨11, by decide⟩,51)]⟩,
  ⟨(263/12), [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨1, by decide⟩,2), (⟨13, by decide⟩,69), (⟨10, by decide⟩,43), (⟨11, by decide⟩,51)]⟩,
  ⟨22, [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨12, by decide⟩,59), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨13, by decide⟩,69), (⟨1, by decide⟩,2), (⟨10, by decide⟩,43), (⟨11, by decide⟩,51)]⟩,
  ⟨(221/10), [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨13, by decide⟩,69), (⟨8, by decide⟩,29), (⟨1, by decide⟩,2), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43)]⟩,
  ⟨(199/9), [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨13, by decide⟩,69), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨1, by decide⟩,2), (⟨10, by decide⟩,43)]⟩
]
private theorem ramseyCells14Part24_checked :
    ramseyCellCheck 29 10 9 (199/9) (⟨0, by decide⟩ : Fin 14) (107/5)
      ramseyCells14Part24 = true := by decide +kernel

private def ramseyCells14Part25 : List (RamseyCell 14) := [
  ⟨(133/6), [(⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨13, by decide⟩,69), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2)]⟩,
  ⟨(67/3), [(⟨2, by decide⟩,3), (⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨13, by decide⟩,69), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18)]⟩,
  ⟨(112/5), [(⟨2, by decide⟩,3), (⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨13, by decide⟩,69), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18)]⟩,
  ⟨(158/7), [(⟨12, by decide⟩,59), (⟨2, by decide⟩,3), (⟨9, by decide⟩,35), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨13, by decide⟩,69), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18)]⟩,
  ⟨(271/12), [(⟨12, by decide⟩,59), (⟨9, by decide⟩,35), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨13, by decide⟩,69), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18)]⟩,
  ⟨(68/3), [(⟨9, by decide⟩,35), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨13, by decide⟩,69), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18), (⟨12, by decide⟩,60)]⟩,
  ⟨(227/10), [(⟨9, by decide⟩,35), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨13, by decide⟩,69), (⟨7, by decide⟩,23), (⟨11, by decide⟩,51), (⟨8, by decide⟩,29), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18), (⟨12, by decide⟩,60)]⟩,
  ⟨(205/9), [(⟨9, by decide⟩,35), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨13, by decide⟩,69), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨11, by decide⟩,51), (⟨8, by decide⟩,29), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18), (⟨12, by decide⟩,60)]⟩,
  ⟨(114/5), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨13, by decide⟩,69), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨11, by decide⟩,51), (⟨8, by decide⟩,29), (⟨10, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,18), (⟨12, by decide⟩,60), (⟨9, by decide⟩,36)]⟩,
  ⟨(252/11), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨13, by decide⟩,69), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨11, by decide⟩,51), (⟨8, by decide⟩,29), (⟨10, by decide⟩,43), (⟨6, by decide⟩,18), (⟨1, by decide⟩,2), (⟨12, by decide⟩,60), (⟨9, by decide⟩,36)]⟩
]
private theorem ramseyCells14Part25_checked :
    ramseyCellCheck 29 10 9 (252/11) (⟨0, by decide⟩ : Fin 14) (199/9)
      ramseyCells14Part25 = true := by decide +kernel

private def ramseyCells14Part26 : List (RamseyCell 14) := [
  ⟨23, [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨13, by decide⟩,69), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨11, by decide⟩,51), (⟨8, by decide⟩,29), (⟨10, by decide⟩,43), (⟨6, by decide⟩,18), (⟨12, by decide⟩,60), (⟨1, by decide⟩,2), (⟨9, by decide⟩,36)]⟩,
  ⟨(185/8), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨13, by decide⟩,69), (⟨5, by decide⟩,13), (⟨3, by decide⟩,6), (⟨11, by decide⟩,51), (⟨7, by decide⟩,23), (⟨10, by decide⟩,43), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨1, by decide⟩,2), (⟨9, by decide⟩,36)]⟩,
  ⟨(93/4), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨13, by decide⟩,69), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨3, by decide⟩,6), (⟨7, by decide⟩,23), (⟨10, by decide⟩,43), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨1, by decide⟩,2), (⟨9, by decide⟩,36)]⟩,
  ⟨(163/7), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨13, by decide⟩,69), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨10, by decide⟩,43), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2)]⟩,
  ⟨(70/3), [(⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨13, by decide⟩,69), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨7, by decide⟩,23), (⟨10, by decide⟩,43), (⟨3, by decide⟩,6), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2)]⟩,
  ⟨(117/5), [(⟨2, by decide⟩,3), (⟨13, by decide⟩,69), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2)]⟩,
  ⟨(47/2), [(⟨2, by decide⟩,3), (⟨13, by decide⟩,69), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨3, by decide⟩,6), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2)]⟩,
  ⟨(71/3), [(⟨13, by decide⟩,69), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨3, by decide⟩,6), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(311/13), [(⟨13, by decide⟩,69), (⟨4, by decide⟩,9), (⟨11, by decide⟩,51), (⟨5, by decide⟩,13), (⟨10, by decide⟩,43), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨3, by decide⟩,6), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨24, [(⟨4, by decide⟩,9), (⟨11, by decide⟩,51), (⟨5, by decide⟩,13), (⟨10, by decide⟩,43), (⟨7, by decide⟩,23), (⟨8, by decide⟩,29), (⟨3, by decide⟩,6), (⟨12, by decide⟩,60), (⟨6, by decide⟩,18), (⟨9, by decide⟩,36), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨13, by decide⟩,70)]⟩
]
private theorem ramseyCells14Part26_checked :
    ramseyCellCheck 29 10 9 24 (⟨0, by decide⟩ : Fin 14) (252/11)
      ramseyCells14Part26 = true := by decide +kernel

private def ramseyCells14Part27 : List (RamseyCell 14) := [
  ⟨(73/3), [(⟨11, by decide⟩,51), (⟨4, by decide⟩,9), (⟨10, by decide⟩,43), (⟨5, by decide⟩,13), (⟨8, by decide⟩,29), (⟨7, by decide⟩,23), (⟨12, by decide⟩,60), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨1, by decide⟩,2), (⟨13, by decide⟩,70), (⟨2, by decide⟩,4)]⟩,
  ⟨(269/11), [(⟨11, by decide⟩,51), (⟨10, by decide⟩,43), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨8, by decide⟩,29), (⟨7, by decide⟩,23), (⟨12, by decide⟩,60), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(123/5), [(⟨10, by decide⟩,43), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨8, by decide⟩,29), (⟨7, by decide⟩,23), (⟨12, by decide⟩,60), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,52)]⟩,
  ⟨(74/3), [(⟨10, by decide⟩,43), (⟨4, by decide⟩,9), (⟨5, by decide⟩,13), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,52)]⟩,
  ⟨(247/10), [(⟨10, by decide⟩,43), (⟨4, by decide⟩,9), (⟨8, by decide⟩,29), (⟨5, by decide⟩,13), (⟨12, by decide⟩,60), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,52), (⟨2, by decide⟩,4)]⟩,
  ⟨(173/7), [(⟨4, by decide⟩,9), (⟨8, by decide⟩,29), (⟨5, by decide⟩,13), (⟨12, by decide⟩,60), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,52), (⟨2, by decide⟩,4), (⟨10, by decide⟩,44)]⟩,
  ⟨(99/4), [(⟨4, by decide⟩,9), (⟨8, by decide⟩,29), (⟨12, by decide⟩,60), (⟨5, by decide⟩,13), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,52), (⟨2, by decide⟩,4), (⟨10, by decide⟩,44)]⟩,
  ⟨(199/8), [(⟨4, by decide⟩,9), (⟨12, by decide⟩,60), (⟨8, by decide⟩,29), (⟨5, by decide⟩,13), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,52), (⟨2, by decide⟩,4), (⟨10, by decide⟩,44)]⟩,
  ⟨25, [(⟨12, by decide⟩,60), (⟨4, by decide⟩,9), (⟨8, by decide⟩,29), (⟨5, by decide⟩,13), (⟨7, by decide⟩,23), (⟨3, by decide⟩,6), (⟨9, by decide⟩,36), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨1, by decide⟩,2), (⟨11, by decide⟩,52), (⟨2, by decide⟩,4), (⟨10, by decide⟩,44)]⟩,
  ⟨(201/8), [(⟨8, by decide⟩,29), (⟨4, by decide⟩,9), (⟨7, by decide⟩,23), (⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,44), (⟨2, by decide⟩,4), (⟨12, by decide⟩,61)]⟩
]
private theorem ramseyCells14Part27_checked :
    ramseyCellCheck 29 10 9 (201/8) (⟨0, by decide⟩ : Fin 14) 24
      ramseyCells14Part27 = true := by decide +kernel

private def ramseyCells14Part28 : List (RamseyCell 14) := [
  ⟨(101/4), [(⟨4, by decide⟩,9), (⟨7, by decide⟩,23), (⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,44), (⟨2, by decide⟩,4), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30)]⟩,
  ⟨(177/7), [(⟨7, by decide⟩,23), (⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,44), (⟨2, by decide⟩,4), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30), (⟨4, by decide⟩,10)]⟩,
  ⟨(253/10), [(⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,44), (⟨2, by decide⟩,4), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30), (⟨4, by decide⟩,10), (⟨7, by decide⟩,24)]⟩,
  ⟨(76/3), [(⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨1, by decide⟩,2), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨4, by decide⟩,10), (⟨7, by decide⟩,24)]⟩,
  ⟨(127/5), [(⟨5, by decide⟩,13), (⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨1, by decide⟩,2), (⟨12, by decide⟩,61), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10)]⟩,
  ⟨(178/7), [(⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨13, by decide⟩,70), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨1, by decide⟩,2), (⟨12, by decide⟩,61), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10), (⟨5, by decide⟩,14)]⟩,
  ⟨(281/11), [(⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨13, by decide⟩,70), (⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨1, by decide⟩,2), (⟨12, by decide⟩,61), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10), (⟨5, by decide⟩,14)]⟩,
  ⟨(128/5), [(⟨9, by decide⟩,36), (⟨3, by decide⟩,6), (⟨13, by decide⟩,70), (⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10), (⟨5, by decide⟩,14)]⟩,
  ⟨(77/3), [(⟨9, by decide⟩,36), (⟨13, by decide⟩,70), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10), (⟨5, by decide⟩,14)]⟩,
  ⟨26, [(⟨9, by decide⟩,36), (⟨13, by decide⟩,70), (⟨3, by decide⟩,6), (⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨1, by decide⟩,2), (⟨8, by decide⟩,30), (⟨2, by decide⟩,4), (⟨7, by decide⟩,24), (⟨4, by decide⟩,10), (⟨5, by decide⟩,14)]⟩
]
private theorem ramseyCells14Part28_checked :
    ramseyCellCheck 29 10 9 26 (⟨0, by decide⟩ : Fin 14) (201/8)
      ramseyCells14Part28 = true := by decide +kernel

private def ramseyCells14Part29 : List (RamseyCell 14) := [
  ⟨(340/13), [(⟨13, by decide⟩,70), (⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30), (⟨1, by decide⟩,2), (⟨7, by decide⟩,24), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨9, by decide⟩,37)]⟩,
  ⟨(79/3), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30), (⟨1, by decide⟩,2), (⟨7, by decide⟩,24), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨9, by decide⟩,37), (⟨13, by decide⟩,71)]⟩,
  ⟨(53/2), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨10, by decide⟩,44), (⟨12, by decide⟩,61), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨9, by decide⟩,37), (⟨13, by decide⟩,71)]⟩,
  ⟨(239/9), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨13, by decide⟩,71), (⟨9, by decide⟩,37)]⟩,
  ⟨(133/5), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨13, by decide⟩,71), (⟨4, by decide⟩,10), (⟨9, by decide⟩,37)]⟩,
  ⟨(213/8), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨13, by decide⟩,71), (⟨9, by decide⟩,37), (⟨4, by decide⟩,10)]⟩,
  ⟨(293/11), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨13, by decide⟩,71), (⟨5, by decide⟩,14), (⟨9, by decide⟩,37), (⟨4, by decide⟩,10)]⟩,
  ⟨(80/3), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨13, by decide⟩,71), (⟨2, by decide⟩,4), (⟨5, by decide⟩,14), (⟨9, by decide⟩,37), (⟨4, by decide⟩,10)]⟩,
  ⟨(187/7), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨13, by decide⟩,71), (⟨5, by decide⟩,14), (⟨2, by decide⟩,4), (⟨9, by decide⟩,37), (⟨4, by decide⟩,10)]⟩,
  ⟨(107/4), [(⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨11, by decide⟩,52), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨1, by decide⟩,2), (⟨13, by decide⟩,71), (⟨5, by decide⟩,14), (⟨9, by decide⟩,37), (⟨2, by decide⟩,4), (⟨4, by decide⟩,10)]⟩
]
private theorem ramseyCells14Part29_checked :
    ramseyCellCheck 29 10 9 (107/4) (⟨0, by decide⟩ : Fin 14) 26
      ramseyCells14Part29 = true := by decide +kernel

private def ramseyCells14Part30 : List (RamseyCell 14) := [
  ⟨(215/8), [(⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨13, by decide⟩,71), (⟨1, by decide⟩,2), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨2, by decide⟩,4), (⟨4, by decide⟩,10)]⟩,
  ⟨27, [(⟨6, by decide⟩,18), (⟨11, by decide⟩,52), (⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨13, by decide⟩,71), (⟨9, by decide⟩,37), (⟨1, by decide⟩,2), (⟨5, by decide⟩,14), (⟨2, by decide⟩,4), (⟨4, by decide⟩,10)]⟩,
  ⟨(298/11), [(⟨11, by decide⟩,52), (⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨13, by decide⟩,71), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨6, by decide⟩,19)]⟩,
  ⟨(163/6), [(⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨13, by decide⟩,71), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨6, by decide⟩,19), (⟨11, by decide⟩,53)]⟩,
  ⟨(136/5), [(⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨6, by decide⟩,19), (⟨11, by decide⟩,53)]⟩,
  ⟨(245/9), [(⟨3, by decide⟩,6), (⟨12, by decide⟩,61), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19)]⟩,
  ⟨(82/3), [(⟨12, by decide⟩,61), (⟨3, by decide⟩,6), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19)]⟩,
  ⟨(329/12), [(⟨12, by decide⟩,61), (⟨3, by decide⟩,6), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19)]⟩,
  ⟨(192/7), [(⟨3, by decide⟩,6), (⟨10, by decide⟩,44), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19), (⟨12, by decide⟩,62)]⟩,
  ⟨(138/5), [(⟨10, by decide⟩,44), (⟨3, by decide⟩,6), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19), (⟨12, by decide⟩,62)]⟩
]
private theorem ramseyCells14Part30_checked :
    ramseyCellCheck 29 10 9 (138/5) (⟨0, by decide⟩ : Fin 14) (107/4)
      ramseyCells14Part30 = true := by decide +kernel

private def ramseyCells14Part31 : List (RamseyCell 14) := [
  ⟨(139/5), [(⟨3, by decide⟩,6), (⟨8, by decide⟩,30), (⟨13, by decide⟩,71), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19), (⟨12, by decide⟩,62), (⟨10, by decide⟩,45)]⟩,
  ⟨(167/6), [(⟨3, by decide⟩,6), (⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨6, by decide⟩,19), (⟨12, by decide⟩,62), (⟨10, by decide⟩,45)]⟩,
  ⟨(251/9), [(⟨3, by decide⟩,6), (⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨11, by decide⟩,53), (⟨12, by decide⟩,62), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45)]⟩,
  ⟨(279/10), [(⟨3, by decide⟩,6), (⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨11, by decide⟩,53), (⟨2, by decide⟩,4), (⟨12, by decide⟩,62), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45)]⟩,
  ⟨28, [(⟨3, by decide⟩,6), (⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨11, by decide⟩,53), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨12, by decide⟩,62), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45)]⟩,
  ⟨(197/7), [(⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨11, by decide⟩,53), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨12, by decide⟩,62), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45), (⟨3, by decide⟩,7)]⟩,
  ⟨(310/11), [(⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨11, by decide⟩,53), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨12, by decide⟩,62), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45), (⟨3, by decide⟩,7)]⟩,
  ⟨(141/5), [(⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨11, by decide⟩,53), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨12, by decide⟩,62), (⟨1, by decide⟩,2), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45), (⟨3, by decide⟩,7)]⟩,
  ⟨(369/13), [(⟨13, by decide⟩,71), (⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨11, by decide⟩,53), (⟨4, by decide⟩,10), (⟨12, by decide⟩,62), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45), (⟨3, by decide⟩,7)]⟩,
  ⟨(57/2), [(⟨8, by decide⟩,30), (⟨7, by decide⟩,24), (⟨9, by decide⟩,37), (⟨5, by decide⟩,14), (⟨11, by decide⟩,53), (⟨4, by decide⟩,10), (⟨12, by decide⟩,62), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨6, by decide⟩,19), (⟨10, by decide⟩,45), (⟨3, by decide⟩,7), (⟨13, by decide⟩,72)]⟩
]
private theorem ramseyCells14Part31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) (138/5)
      ramseyCells14Part31 = true := by decide +kernel

private def ramseyCells14Part32 : List (RamseyCell 14) := [
  ⟨(257/9), [(⟨8, by decide⟩,30), (⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨5, by decide⟩,14), (⟨12, by decide⟩,62), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨10, by decide⟩,45), (⟨6, by decide⟩,19), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7)]⟩,
  ⟨(143/5), [(⟨8, by decide⟩,30), (⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨5, by decide⟩,14), (⟨12, by decide⟩,62), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨10, by decide⟩,45), (⟨1, by decide⟩,2), (⟨6, by decide⟩,19), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7)]⟩,
  ⟨(229/8), [(⟨8, by decide⟩,30), (⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨5, by decide⟩,14), (⟨12, by decide⟩,62), (⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨10, by decide⟩,45), (⟨6, by decide⟩,19), (⟨1, by decide⟩,2), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7)]⟩,
  ⟨(115/4), [(⟨8, by decide⟩,30), (⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨5, by decide⟩,14), (⟨12, by decide⟩,62), (⟨4, by decide⟩,10), (⟨10, by decide⟩,45), (⟨2, by decide⟩,4), (⟨6, by decide⟩,19), (⟨1, by decide⟩,2), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7)]⟩,
  ⟨(202/7), [(⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨5, by decide⟩,14), (⟨12, by decide⟩,62), (⟨4, by decide⟩,10), (⟨10, by decide⟩,45), (⟨6, by decide⟩,19), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7), (⟨8, by decide⟩,31)]⟩,
  ⟨29, [(⟨9, by decide⟩,37), (⟨7, by decide⟩,24), (⟨11, by decide⟩,53), (⟨12, by decide⟩,62), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨10, by decide⟩,45), (⟨6, by decide⟩,19), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨13, by decide⟩,72), (⟨3, by decide⟩,7), (⟨8, by decide⟩,31)]⟩
]
private theorem ramseyCells14Part32_checked :
    ramseyCellCheck 29 10 9 29 (⟨0, by decide⟩ : Fin 14) (57/2)
      ramseyCells14Part32 = true := by decide +kernel

private def ramseyCells14Part0Through1 := ramseyCells14Part0 ++ ramseyCells14Part1
private theorem ramseyCells14Part0Through1_checked :
    ramseyCellCheck 29 10 9 (13/7) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1 = true :=
  ramseyCellCheck_append ramseyCells14Part0_checked ramseyCells14Part1_checked

private def ramseyCells14Part2Through3 := ramseyCells14Part2 ++ ramseyCells14Part3
private theorem ramseyCells14Part2Through3_checked :
    ramseyCellCheck 29 10 9 (27/8) (⟨0, by decide⟩ : Fin 14) (13/7)
      ramseyCells14Part2Through3 = true :=
  ramseyCellCheck_append ramseyCells14Part2_checked ramseyCells14Part3_checked

private def ramseyCells14Part4Through5 := ramseyCells14Part4 ++ ramseyCells14Part5
private theorem ramseyCells14Part4Through5_checked :
    ramseyCellCheck 29 10 9 (37/7) (⟨0, by decide⟩ : Fin 14) (27/8)
      ramseyCells14Part4Through5 = true :=
  ramseyCellCheck_append ramseyCells14Part4_checked ramseyCells14Part5_checked

private def ramseyCells14Part6Through7 := ramseyCells14Part6 ++ ramseyCells14Part7
private theorem ramseyCells14Part6Through7_checked :
    ramseyCellCheck 29 10 9 (22/3) (⟨0, by decide⟩ : Fin 14) (37/7)
      ramseyCells14Part6Through7 = true :=
  ramseyCellCheck_append ramseyCells14Part6_checked ramseyCells14Part7_checked

private def ramseyCells14Part8Through9 := ramseyCells14Part8 ++ ramseyCells14Part9
private theorem ramseyCells14Part8Through9_checked :
    ramseyCellCheck 29 10 9 (61/7) (⟨0, by decide⟩ : Fin 14) (22/3)
      ramseyCells14Part8Through9 = true :=
  ramseyCellCheck_append ramseyCells14Part8_checked ramseyCells14Part9_checked

private def ramseyCells14Part10Through11 := ramseyCells14Part10 ++ ramseyCells14Part11
private theorem ramseyCells14Part10Through11_checked :
    ramseyCellCheck 29 10 9 (85/8) (⟨0, by decide⟩ : Fin 14) (61/7)
      ramseyCells14Part10Through11 = true :=
  ramseyCellCheck_append ramseyCells14Part10_checked ramseyCells14Part11_checked

private def ramseyCells14Part12Through13 := ramseyCells14Part12 ++ ramseyCells14Part13
private theorem ramseyCells14Part12Through13_checked :
    ramseyCellCheck 29 10 9 (37/3) (⟨0, by decide⟩ : Fin 14) (85/8)
      ramseyCells14Part12Through13 = true :=
  ramseyCellCheck_append ramseyCells14Part12_checked ramseyCells14Part13_checked

private def ramseyCells14Part14Through15 := ramseyCells14Part14 ++ ramseyCells14Part15
private theorem ramseyCells14Part14Through15_checked :
    ramseyCellCheck 29 10 9 (153/11) (⟨0, by decide⟩ : Fin 14) (37/3)
      ramseyCells14Part14Through15 = true :=
  ramseyCellCheck_append ramseyCells14Part14_checked ramseyCells14Part15_checked

private def ramseyCells14Part16Through17 := ramseyCells14Part16 ++ ramseyCells14Part17
private theorem ramseyCells14Part16Through17_checked :
    ramseyCellCheck 29 10 9 (115/7) (⟨0, by decide⟩ : Fin 14) (153/11)
      ramseyCells14Part16Through17 = true :=
  ramseyCellCheck_append ramseyCells14Part16_checked ramseyCells14Part17_checked

private def ramseyCells14Part18Through19 := ramseyCells14Part18 ++ ramseyCells14Part19
private theorem ramseyCells14Part18Through19_checked :
    ramseyCellCheck 29 10 9 18 (⟨0, by decide⟩ : Fin 14) (115/7)
      ramseyCells14Part18Through19 = true :=
  ramseyCellCheck_append ramseyCells14Part18_checked ramseyCells14Part19_checked

private def ramseyCells14Part20Through21 := ramseyCells14Part20 ++ ramseyCells14Part21
private theorem ramseyCells14Part20Through21_checked :
    ramseyCellCheck 29 10 9 (98/5) (⟨0, by decide⟩ : Fin 14) 18
      ramseyCells14Part20Through21 = true :=
  ramseyCellCheck_append ramseyCells14Part20_checked ramseyCells14Part21_checked

private def ramseyCells14Part22Through23 := ramseyCells14Part22 ++ ramseyCells14Part23
private theorem ramseyCells14Part22Through23_checked :
    ramseyCellCheck 29 10 9 (107/5) (⟨0, by decide⟩ : Fin 14) (98/5)
      ramseyCells14Part22Through23 = true :=
  ramseyCellCheck_append ramseyCells14Part22_checked ramseyCells14Part23_checked

private def ramseyCells14Part24Through25 := ramseyCells14Part24 ++ ramseyCells14Part25
private theorem ramseyCells14Part24Through25_checked :
    ramseyCellCheck 29 10 9 (252/11) (⟨0, by decide⟩ : Fin 14) (107/5)
      ramseyCells14Part24Through25 = true :=
  ramseyCellCheck_append ramseyCells14Part24_checked ramseyCells14Part25_checked

private def ramseyCells14Part26Through27 := ramseyCells14Part26 ++ ramseyCells14Part27
private theorem ramseyCells14Part26Through27_checked :
    ramseyCellCheck 29 10 9 (201/8) (⟨0, by decide⟩ : Fin 14) (252/11)
      ramseyCells14Part26Through27 = true :=
  ramseyCellCheck_append ramseyCells14Part26_checked ramseyCells14Part27_checked

private def ramseyCells14Part28Through29 := ramseyCells14Part28 ++ ramseyCells14Part29
private theorem ramseyCells14Part28Through29_checked :
    ramseyCellCheck 29 10 9 (107/4) (⟨0, by decide⟩ : Fin 14) (201/8)
      ramseyCells14Part28Through29 = true :=
  ramseyCellCheck_append ramseyCells14Part28_checked ramseyCells14Part29_checked

private def ramseyCells14Part30Through31 := ramseyCells14Part30 ++ ramseyCells14Part31
private theorem ramseyCells14Part30Through31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) (107/4)
      ramseyCells14Part30Through31 = true :=
  ramseyCellCheck_append ramseyCells14Part30_checked ramseyCells14Part31_checked

private def ramseyCells14Part0Through1Through2Through3 := ramseyCells14Part0Through1 ++ ramseyCells14Part2Through3
private theorem ramseyCells14Part0Through1Through2Through3_checked :
    ramseyCellCheck 29 10 9 (27/8) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1Through2Through3 = true :=
  ramseyCellCheck_append ramseyCells14Part0Through1_checked ramseyCells14Part2Through3_checked

private def ramseyCells14Part4Through5Through6Through7 := ramseyCells14Part4Through5 ++ ramseyCells14Part6Through7
private theorem ramseyCells14Part4Through5Through6Through7_checked :
    ramseyCellCheck 29 10 9 (22/3) (⟨0, by decide⟩ : Fin 14) (27/8)
      ramseyCells14Part4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells14Part4Through5_checked ramseyCells14Part6Through7_checked

private def ramseyCells14Part8Through9Through10Through11 := ramseyCells14Part8Through9 ++ ramseyCells14Part10Through11
private theorem ramseyCells14Part8Through9Through10Through11_checked :
    ramseyCellCheck 29 10 9 (85/8) (⟨0, by decide⟩ : Fin 14) (22/3)
      ramseyCells14Part8Through9Through10Through11 = true :=
  ramseyCellCheck_append ramseyCells14Part8Through9_checked ramseyCells14Part10Through11_checked

private def ramseyCells14Part12Through13Through14Through15 := ramseyCells14Part12Through13 ++ ramseyCells14Part14Through15
private theorem ramseyCells14Part12Through13Through14Through15_checked :
    ramseyCellCheck 29 10 9 (153/11) (⟨0, by decide⟩ : Fin 14) (85/8)
      ramseyCells14Part12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells14Part12Through13_checked ramseyCells14Part14Through15_checked

private def ramseyCells14Part16Through17Through18Through19 := ramseyCells14Part16Through17 ++ ramseyCells14Part18Through19
private theorem ramseyCells14Part16Through17Through18Through19_checked :
    ramseyCellCheck 29 10 9 18 (⟨0, by decide⟩ : Fin 14) (153/11)
      ramseyCells14Part16Through17Through18Through19 = true :=
  ramseyCellCheck_append ramseyCells14Part16Through17_checked ramseyCells14Part18Through19_checked

private def ramseyCells14Part20Through21Through22Through23 := ramseyCells14Part20Through21 ++ ramseyCells14Part22Through23
private theorem ramseyCells14Part20Through21Through22Through23_checked :
    ramseyCellCheck 29 10 9 (107/5) (⟨0, by decide⟩ : Fin 14) 18
      ramseyCells14Part20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells14Part20Through21_checked ramseyCells14Part22Through23_checked

private def ramseyCells14Part24Through25Through26Through27 := ramseyCells14Part24Through25 ++ ramseyCells14Part26Through27
private theorem ramseyCells14Part24Through25Through26Through27_checked :
    ramseyCellCheck 29 10 9 (201/8) (⟨0, by decide⟩ : Fin 14) (107/5)
      ramseyCells14Part24Through25Through26Through27 = true :=
  ramseyCellCheck_append ramseyCells14Part24Through25_checked ramseyCells14Part26Through27_checked

private def ramseyCells14Part28Through29Through30Through31 := ramseyCells14Part28Through29 ++ ramseyCells14Part30Through31
private theorem ramseyCells14Part28Through29Through30Through31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) (201/8)
      ramseyCells14Part28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells14Part28Through29_checked ramseyCells14Part30Through31_checked

private def ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7 := ramseyCells14Part0Through1Through2Through3 ++ ramseyCells14Part4Through5Through6Through7
private theorem ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7_checked :
    ramseyCellCheck 29 10 9 (22/3) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7 = true :=
  ramseyCellCheck_append ramseyCells14Part0Through1Through2Through3_checked ramseyCells14Part4Through5Through6Through7_checked

private def ramseyCells14Part8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells14Part8Through9Through10Through11 ++ ramseyCells14Part12Through13Through14Through15
private theorem ramseyCells14Part8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 29 10 9 (153/11) (⟨0, by decide⟩ : Fin 14) (22/3)
      ramseyCells14Part8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells14Part8Through9Through10Through11_checked ramseyCells14Part12Through13Through14Through15_checked

private def ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23 := ramseyCells14Part16Through17Through18Through19 ++ ramseyCells14Part20Through21Through22Through23
private theorem ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23_checked :
    ramseyCellCheck 29 10 9 (107/5) (⟨0, by decide⟩ : Fin 14) (153/11)
      ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23 = true :=
  ramseyCellCheck_append ramseyCells14Part16Through17Through18Through19_checked ramseyCells14Part20Through21Through22Through23_checked

private def ramseyCells14Part24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells14Part24Through25Through26Through27 ++ ramseyCells14Part28Through29Through30Through31
private theorem ramseyCells14Part24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) (107/5)
      ramseyCells14Part24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells14Part24Through25Through26Through27_checked ramseyCells14Part28Through29Through30Through31_checked

private def ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 := ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7 ++ ramseyCells14Part8Through9Through10Through11Through12Through13Through14Through15
private theorem ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked :
    ramseyCellCheck 29 10 9 (153/11) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 = true :=
  ramseyCellCheck_append ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7_checked ramseyCells14Part8Through9Through10Through11Through12Through13Through14Through15_checked

private def ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23 ++ ramseyCells14Part24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) (153/11)
      ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23_checked ramseyCells14Part24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 := ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15 ++ ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31
private theorem ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked :
    ramseyCellCheck 29 10 9 (57/2) (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 = true :=
  ramseyCellCheck_append ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15_checked ramseyCells14Part16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked

private def ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32 := ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31 ++ ramseyCells14Part32
private theorem ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32_checked :
    ramseyCellCheck 29 10 9 29 (⟨0, by decide⟩ : Fin 14) 0
      ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32 = true :=
  ramseyCellCheck_append ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31_checked ramseyCells14Part32_checked

private theorem ramseyCover14 : ramseyLiftCover 29 10 9 14 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 14) rfl ramseyCells14Part0Through1Through2Through3Through4Through5Through6Through7Through8Through9Through10Through11Through12Through13Through14Through15Through16Through17Through18Through19Through20Through21Through22Through23Through24Through25Through26Through27Through28Through29Through30Through31Through32_checked

private def ramseyCells5Part0 : List (RamseyCell 5) := [
  ⟨(1/2), [(⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1)]⟩,
  ⟨(2/3), [(⟨3, by decide⟩,4), (⟨4, by decide⟩,7), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(3/4), [(⟨4, by decide⟩,7), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5)]⟩,
  ⟨1, [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8)]⟩,
  ⟨(5/3), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨2, [(⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3)]⟩,
  ⟨(7/3), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9)]⟩,
  ⟨3, [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨3, by decide⟩,6)]⟩,
  ⟨(13/4), [(⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨1, by decide⟩,2)]⟩,
  ⟨(10/3), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10)]⟩
]
private theorem ramseyCells5Part0_checked :
    ramseyCellCheck 5 2 3 (10/3) (⟨0, by decide⟩ : Fin 5) 0
      ramseyCells5Part0 = true := by decide +kernel

private def ramseyCells5Part1 : List (RamseyCell 5) := [
  ⟨(7/2), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2)]⟩,
  ⟨4, [(⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(9/2), [(⟨4, by decide⟩,10), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨5, [(⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨1, by decide⟩,2), (⟨4, by decide⟩,11)]⟩
]
private theorem ramseyCells5Part1_checked :
    ramseyCellCheck 5 2 3 5 (⟨0, by decide⟩ : Fin 5) (10/3)
      ramseyCells5Part1 = true := by decide +kernel

private def ramseyCells5Part0Through1 := ramseyCells5Part0 ++ ramseyCells5Part1
private theorem ramseyCells5Part0Through1_checked :
    ramseyCellCheck 5 2 3 5 (⟨0, by decide⟩ : Fin 5) 0
      ramseyCells5Part0Through1 = true :=
  ramseyCellCheck_append ramseyCells5Part0_checked ramseyCells5Part1_checked

private theorem ramseyCover5 : ramseyLiftCover 5 2 3 5 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 5) rfl ramseyCells5Part0Through1_checked

private def ramseyCells8Part0 : List (RamseyCell 8) := [
  ⟨(1/4), [(⟨7, by decide⟩,20), (⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨6, by decide⟩,15), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11)]⟩,
  ⟨(2/7), [(⟨7, by decide⟩,20), (⟨3, by decide⟩,4), (⟨6, by decide⟩,15), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11)]⟩,
  ⟨(1/3), [(⟨3, by decide⟩,4), (⟨6, by decide⟩,15), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨7, by decide⟩,21)]⟩,
  ⟨(1/2), [(⟨6, by decide⟩,15), (⟨3, by decide⟩,4), (⟨2, by decide⟩,2), (⟨4, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,11), (⟨7, by decide⟩,21)]⟩,
  ⟨(2/3), [(⟨3, by decide⟩,4), (⟨4, by decide⟩,7), (⟨2, by decide⟩,2), (⟨5, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,21), (⟨6, by decide⟩,16)]⟩,
  ⟨(3/4), [(⟨4, by decide⟩,7), (⟨2, by decide⟩,2), (⟨5, by decide⟩,11), (⟨7, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5)]⟩,
  ⟨1, [(⟨2, by decide⟩,2), (⟨5, by decide⟩,11), (⟨7, by decide⟩,21), (⟨1, by decide⟩,1), (⟨6, by decide⟩,16), (⟨3, by decide⟩,5), (⟨4, by decide⟩,8)]⟩,
  ⟨(5/4), [(⟨6, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨7, by decide⟩,22), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3)]⟩,
  ⟨(4/3), [(⟨6, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨7, by decide⟩,22), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3)]⟩,
  ⟨(3/2), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,22), (⟨4, by decide⟩,8), (⟨3, by decide⟩,5), (⟨5, by decide⟩,12), (⟨2, by decide⟩,3), (⟨6, by decide⟩,17)]⟩
]
private theorem ramseyCells8Part0_checked :
    ramseyCellCheck 5 2 2 (3/2) (⟨0, by decide⟩ : Fin 8) 0
      ramseyCells8Part0 = true := by decide +kernel

private def ramseyCells8Part1 : List (RamseyCell 8) := [
  ⟨(5/3), [(⟨7, by decide⟩,22), (⟨1, by decide⟩,1), (⟨4, by decide⟩,8), (⟨5, by decide⟩,12), (⟨3, by decide⟩,5), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3)]⟩,
  ⟨(12/7), [(⟨7, by decide⟩,22), (⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,12), (⟨3, by decide⟩,5), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3)]⟩,
  ⟨(7/4), [(⟨4, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,12), (⟨3, by decide⟩,5), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨7, by decide⟩,23)]⟩,
  ⟨2, [(⟨4, by decide⟩,8), (⟨5, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨6, by decide⟩,17), (⟨2, by decide⟩,3), (⟨7, by decide⟩,23)]⟩,
  ⟨(13/6), [(⟨6, by decide⟩,17), (⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,23), (⟨2, by decide⟩,3), (⟨5, by decide⟩,13), (⟨4, by decide⟩,9)]⟩,
  ⟨(7/3), [(⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,23), (⟨2, by decide⟩,3), (⟨5, by decide⟩,13), (⟨4, by decide⟩,9), (⟨6, by decide⟩,18)]⟩,
  ⟨(17/7), [(⟨7, by decide⟩,23), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨5, by decide⟩,13), (⟨4, by decide⟩,9), (⟨6, by decide⟩,18), (⟨3, by decide⟩,6)]⟩,
  ⟨(5/2), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨5, by decide⟩,13), (⟨4, by decide⟩,9), (⟨6, by decide⟩,18), (⟨3, by decide⟩,6), (⟨7, by decide⟩,24)]⟩,
  ⟨(8/3), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨5, by decide⟩,13), (⟨6, by decide⟩,18), (⟨4, by decide⟩,9), (⟨7, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(11/4), [(⟨1, by decide⟩,1), (⟨5, by decide⟩,13), (⟨2, by decide⟩,3), (⟨6, by decide⟩,18), (⟨4, by decide⟩,9), (⟨7, by decide⟩,24), (⟨3, by decide⟩,6)]⟩
]
private theorem ramseyCells8Part1_checked :
    ramseyCellCheck 5 2 2 (11/4) (⟨0, by decide⟩ : Fin 8) (3/2)
      ramseyCells8Part1 = true := by decide +kernel

private def ramseyCells8Part2 : List (RamseyCell 8) := [
  ⟨3, [(⟨1, by decide⟩,1), (⟨5, by decide⟩,13), (⟨6, by decide⟩,18), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨7, by decide⟩,24), (⟨3, by decide⟩,6)]⟩,
  ⟨(22/7), [(⟨7, by decide⟩,24), (⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2)]⟩,
  ⟨(19/6), [(⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨5, by decide⟩,14), (⟨1, by decide⟩,2), (⟨7, by decide⟩,25)]⟩,
  ⟨(13/4), [(⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨5, by decide⟩,14), (⟨7, by decide⟩,25), (⟨1, by decide⟩,2)]⟩,
  ⟨(10/3), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨5, by decide⟩,14), (⟨7, by decide⟩,25), (⟨1, by decide⟩,2), (⟨4, by decide⟩,10)]⟩,
  ⟨(7/2), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨5, by decide⟩,14), (⟨7, by decide⟩,25), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2)]⟩,
  ⟨(11/3), [(⟨3, by decide⟩,6), (⟨6, by decide⟩,19), (⟨7, by decide⟩,25), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(15/4), [(⟨6, by decide⟩,19), (⟨3, by decide⟩,6), (⟨7, by decide⟩,25), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(23/6), [(⟨6, by decide⟩,19), (⟨7, by decide⟩,25), (⟨3, by decide⟩,6), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4)]⟩,
  ⟨(27/7), [(⟨7, by decide⟩,25), (⟨3, by decide⟩,6), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨6, by decide⟩,20)]⟩
]
private theorem ramseyCells8Part2_checked :
    ramseyCellCheck 5 2 2 (27/7) (⟨0, by decide⟩ : Fin 8) (11/4)
      ramseyCells8Part2 = true := by decide +kernel

private def ramseyCells8Part3 : List (RamseyCell 8) := [
  ⟨4, [(⟨3, by decide⟩,6), (⟨5, by decide⟩,14), (⟨4, by decide⟩,10), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨6, by decide⟩,20), (⟨7, by decide⟩,26)]⟩,
  ⟨(17/4), [(⟨4, by decide⟩,10), (⟨7, by decide⟩,26), (⟨6, by decide⟩,20), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨5, by decide⟩,15), (⟨3, by decide⟩,7)]⟩,
  ⟨(13/3), [(⟨4, by decide⟩,10), (⟨7, by decide⟩,26), (⟨6, by decide⟩,20), (⟨2, by decide⟩,4), (⟨5, by decide⟩,15), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨(9/2), [(⟨4, by decide⟩,10), (⟨7, by decide⟩,26), (⟨6, by decide⟩,20), (⟨5, by decide⟩,15), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨(32/7), [(⟨7, by decide⟩,26), (⟨6, by decide⟩,20), (⟨5, by decide⟩,15), (⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨1, by decide⟩,2), (⟨4, by decide⟩,11)]⟩,
  ⟨(14/3), [(⟨6, by decide⟩,20), (⟨5, by decide⟩,15), (⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨1, by decide⟩,2), (⟨4, by decide⟩,11), (⟨7, by decide⟩,27)]⟩,
  ⟨(29/6), [(⟨5, by decide⟩,15), (⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨1, by decide⟩,2), (⟨7, by decide⟩,27), (⟨4, by decide⟩,11), (⟨6, by decide⟩,21)]⟩,
  ⟨5, [(⟨5, by decide⟩,15), (⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨7, by decide⟩,27), (⟨1, by decide⟩,2), (⟨4, by decide⟩,11), (⟨6, by decide⟩,21)]⟩
]
private theorem ramseyCells8Part3_checked :
    ramseyCellCheck 5 2 2 5 (⟨0, by decide⟩ : Fin 8) (27/7)
      ramseyCells8Part3 = true := by decide +kernel

private def ramseyCells8Part0Through1 := ramseyCells8Part0 ++ ramseyCells8Part1
private theorem ramseyCells8Part0Through1_checked :
    ramseyCellCheck 5 2 2 (11/4) (⟨0, by decide⟩ : Fin 8) 0
      ramseyCells8Part0Through1 = true :=
  ramseyCellCheck_append ramseyCells8Part0_checked ramseyCells8Part1_checked

private def ramseyCells8Part2Through3 := ramseyCells8Part2 ++ ramseyCells8Part3
private theorem ramseyCells8Part2Through3_checked :
    ramseyCellCheck 5 2 2 5 (⟨0, by decide⟩ : Fin 8) (11/4)
      ramseyCells8Part2Through3 = true :=
  ramseyCellCheck_append ramseyCells8Part2_checked ramseyCells8Part3_checked

private def ramseyCells8Part0Through1Through2Through3 := ramseyCells8Part0Through1 ++ ramseyCells8Part2Through3
private theorem ramseyCells8Part0Through1Through2Through3_checked :
    ramseyCellCheck 5 2 2 5 (⟨0, by decide⟩ : Fin 8) 0
      ramseyCells8Part0Through1Through2Through3 = true :=
  ramseyCellCheck_append ramseyCells8Part0Through1_checked ramseyCells8Part2Through3_checked

private theorem ramseyCover8 : ramseyLiftCover 5 2 2 8 :=
  ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 8) rfl ramseyCells8Part0Through1Through2Through3_checked

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_⟩
  · apply ramseyEqualSpacing_of_liftCover (p := 29) (q := 7) (s := 7) (by norm_num) ?_ ramseyCover20
    convert ramseyCover3 using 1 <;> norm_num
  · apply ramseyEqualSpacing_of_liftCover (p := 29) (q := 10) (s := 9) (by norm_num) ?_ ramseyCover14
    convert ramseyCover4 using 1 <;> norm_num
  · apply ramseyEqualSpacing_of_liftCover (p := 5) (q := 2) (s := 2) (by norm_num) ?_ ramseyCover8
    convert ramseyCover5 using 1 <;> norm_num
