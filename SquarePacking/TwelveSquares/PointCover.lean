import SquarePacking.TwelveSquares.Basic

/-! # Weighted points cannot prove `s(12) ≥ 4`

For any finite set of points there are twelve unit squares in `[0, 4]²`, four of them tilted, such that no point lies
in two of them (`no_finite_points_four`). So nonnegative point weights that give every unit square in `[0, 4]²` at
least 1 have total at least 12 (`closed_points_ge_twelve`), and the pigeonhole argument, which needs a total below 12,
is not available at side 4.

The helper lemmas describe squares by a corner (`cornerSquare`). The theorems `points_not_shared` and `point_cover_weight_ge_twelve` are stated with the shared,
centre-based definitions of `SquarePacking.Defs`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePacking.Twelve

theorem us_tilt_sub (a b s c θ : ℝ) (hc : Real.cos θ = c) (hs : Real.sin θ = -s) (c0 : 0 < c) (s0 : 0 < s) (cs : c + s ≤ 5/4) (ha : 1 ≤ a) (ha' : a ≤ 3) (hb : 1 ≤ b) (hb' : b ≤ 3) : cornerSquare (a-(c+s)/2) (b-(c-s)/2) θ ⊆ Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (0:ℝ) 4 := by
  rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩
  simp only [hc, hs] at hu0 hu1 hv0 hv1 ⊢
  have e1 := mul_nonneg hu0 c0.le
  have e2 := mul_nonneg hv0 c0.le
  have e3 := mul_nonneg hu0 s0.le
  have e4 := mul_nonneg hv0 s0.le
  have f1 := mul_le_mul_of_nonneg_right hu1 c0.le
  have f2 := mul_le_mul_of_nonneg_right hv1 c0.le
  have f3 := mul_le_mul_of_nonneg_right hu1 s0.le
  have f4 := mul_le_mul_of_nonneg_right hv1 s0.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

theorem fake_disj (s X Y : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (R : Fin 12 → Prop)
    (hR : R = ![X ≤ 1 ∧ Y ≤ 1, 3 ≤ X ∧ Y ≤ 1, 3 ≤ X ∧ 3 ≤ Y, X ≤ 1 ∧ 3 ≤ Y,
      2-4*s ≤ X ∧ X ≤ 3-4*s ∧ Y ≤ 1, 3 ≤ X ∧ 2-4*s ≤ Y ∧ Y ≤ 3-4*s, 1+4*s ≤ X ∧ X ≤ 2+4*s ∧ 3 ≤ Y, X ≤ 1 ∧ 1+4*s ≤ Y ∧ Y ≤ 2+4*s,
      1+8*s ≤ X ∧ X ≤ 2 ∧ 1 ≤ Y ∧ Y ≤ 2-8*s ∧ (X ≤ 2-8*s ∨ 1+8*s ≤ Y),
      1+8*s ≤ Y ∧ Y ≤ 2 ∧ 1 ≤ 4-X ∧ 4-X ≤ 2-8*s ∧ (Y ≤ 2-8*s ∨ 1+8*s ≤ 4-X),
      1+8*s ≤ 4-X ∧ 4-X ≤ 2 ∧ 1 ≤ 4-Y ∧ 4-Y ≤ 2-8*s ∧ (4-X ≤ 2-8*s ∨ 1+8*s ≤ 4-Y),
      1+8*s ≤ 4-Y ∧ 4-Y ≤ 2 ∧ 1 ≤ X ∧ X ≤ 2-8*s ∧ (4-Y ≤ 2-8*s ∨ 1+8*s ≤ X)]) :
    ∀ i j, i < j → R i → R j → False := by
  subst hR
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (clear hij
       simp only [Fin.isValue, Matrix.cons_val]
       rintro h1 h2
       first
         | (obtain ⟨a1, a2, a3, a4, a5 | a5⟩ := h1 <;> obtain ⟨b1, b2, b3, b4, b5 | b5⟩ := h2 <;> linarith)
         | (obtain ⟨b1, b2, b3, b4, b5 | b5⟩ := h2 <;> obtain ⟨a1, a2⟩ := h1 <;> first | linarith | (obtain ⟨a2, a3⟩ := a2; linarith))
         | (obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2; first | linarith | (obtain ⟨b2, b3⟩ := b2; linarith) | (obtain ⟨a2, a3⟩ := a2; linarith) | (obtain ⟨a2, a3⟩ := a2; obtain ⟨b2, b3⟩ := b2; linarith)))

theorem fk_corner (s c k : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (c2 : 1 - s^2 ≤ c) (hk : k = s/2-4*s^2) : 1/2 < (1/2-k)*c + (1/2-k)*s ∧ 1/2 < (1/2+k)*s + (1/2-k)*c := by
  have ss : 0 < s^2 := by positivity
  have s3 : 0 < s^3 := by positivity
  have s4 : s^4 ≤ s^2 / 256 := by nlinarith
  have s5 : s^3 ≤ s^2 / 16 := by nlinarith
  have k2 : k ≤ 1/4 := by nlinarith
  have e : (1/2-k)*(1-s^2) ≤ (1/2-k)*c := mul_le_mul_of_nonneg_left c2 (by linarith)
  have e1 : (1/2-k)*(1-s^2) + (1/2-k)*s = 1/2 + 3*s^2 + 9/2*s^3 - 4*s^4 := by rw [hk]; ring
  have e2 : (1/2+k)*s + (1/2-k)*(1-s^2) = 1/2 + 4*s^2 - 7/2*s^3 - 4*s^4 := by rw [hk]; ring
  constructor <;> linarith

theorem fk_bounds (s c k X Y : ℝ) (hs : 0 < s) (hc : 0 < c) (c1 : c ≤ 1) (h1 : c^2+s^2=1) (a1 : |(X-(3/2+k))*c-(Y-(3/2-k))*s| ≤ 1/2) (a2 : |(X-(3/2+k))*s+(Y-(3/2-k))*c| ≤ 1/2) : |X-(3/2+k)| ≤ 1/2+s/2 ∧ |Y-(3/2-k)| ≤ 1/2+s/2 := by
  have ex : X-(3/2+k) = ((X-(3/2+k))*c-(Y-(3/2-k))*s)*c + ((X-(3/2+k))*s+(Y-(3/2-k))*c)*s := by
    linear_combination (-(X-(3/2+k))) * h1
  have ey : Y-(3/2-k) = ((X-(3/2+k))*s+(Y-(3/2-k))*c)*c - ((X-(3/2+k))*c-(Y-(3/2-k))*s)*s := by
    linear_combination (-(Y-(3/2-k))) * h1
  have g : ∀ A B : ℝ, |A| ≤ 1/2 → |B| ≤ 1/2 → |A*c+B*s| ≤ 1/2+s/2 ∧ |B*c-A*s| ≤ 1/2+s/2 := by
    intro A B hA hB
    have m1 : |A*c| ≤ 1/2 := by rw [abs_mul, abs_of_pos hc]; nlinarith [abs_nonneg A]
    have m2 : |B*c| ≤ 1/2 := by rw [abs_mul, abs_of_pos hc]; nlinarith [abs_nonneg B]
    have m3 : |A*s| ≤ s/2 := by rw [abs_mul, abs_of_pos hs]; nlinarith [abs_nonneg A]
    have m4 : |B*s| ≤ s/2 := by rw [abs_mul, abs_of_pos hs]; nlinarith [abs_nonneg B]
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  obtain ⟨g1, g2⟩ := g _ _ a1 a2
  rw [← ex] at g1
  rw [← ey] at g2
  exact ⟨g1, g2⟩

theorem fk_edge (s c k d : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (c2 : 1 - s^2 ≤ c) (hk : k = s/2-4*s^2) (hd : 8*s-1/2-k ≤ d) : 1/2 < (1/2+k)*c + d*s := by
  have ss : 0 < s^2 := by positivity
  have s3 : 0 < s^3 := by positivity
  have s4 : 0 < s^4 := by positivity
  have s5 : s^3 ≤ s^2 / 16 := by nlinarith
  have k2 : 0 ≤ k := by nlinarith
  have e : (1/2+k)*(1-s^2) ≤ (1/2+k)*c := mul_le_mul_of_nonneg_left c2 (by linarith)
  have e0 : (8*s-1/2-k)*s ≤ d*s := mul_le_mul_of_nonneg_right hd hs.le
  have e1 : (1/2+k)*(1-s^2) + (8*s-1/2-k)*s = 1/2 + 3*s^2 + 7/2*s^3 + 4*s^4 := by rw [hk]; ring
  linarith

theorem fake_core (s c X Y : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (hc : 0 < c) (h1 : c^2+s^2=1)
    (gX1 : X = 1 ∨ X ≤ 1-8*s ∨ 1+8*s ≤ X) (gX2 : X = 2 ∨ X ≤ 2-8*s ∨ 2+8*s ≤ X)
    (gY1 : Y = 1 ∨ Y ≤ 1-8*s ∨ 1+8*s ≤ Y) (gY2 : Y = 2 ∨ Y ≤ 2-8*s ∨ 2+8*s ≤ Y)
    (a1 : |(X-(3/2+(s/2-4*s^2)))*c-(Y-(3/2-(s/2-4*s^2)))*s| ≤ 1/2)
    (a2 : |(X-(3/2+(s/2-4*s^2)))*s+(Y-(3/2-(s/2-4*s^2)))*c| ≤ 1/2) :
    1 < X ∧ X ≤ 2 ∧ 1 ≤ Y ∧ Y < 2 ∧ ¬ (X = 2 ∧ Y = 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = s/2-4*s^2 := ⟨_, rfl⟩
  rw [← hk] at a1 a2
  have c1 : c ≤ 1 := by nlinarith
  have c2 : 1 - s^2 ≤ c := by nlinarith
  have k0 : 0 < k := by rw [hk]; nlinarith
  have k1 : k ≤ s/2 := by rw [hk]; nlinarith [sq_nonneg s]
  obtain ⟨b1, b2⟩ := fk_bounds s c k X Y hs hc c1 h1 a1 a2
  obtain ⟨q1, q2⟩ := fk_corner s c k hs hs1 c2 hk
  have E := fun d hd => fk_edge s c k d hs hs1 c2 hk hd
  rw [abs_le] at a1 a2 b1 b2
  obtain ⟨a1l, a1r⟩ := a1
  obtain ⟨a2l, a2r⟩ := a2
  obtain ⟨b1l, b1r⟩ := b1
  obtain ⟨b2l, b2r⟩ := b2
  have X2 : X ≤ 2 := by rcases gX2 with h | h | h <;> linarith
  have Y1 : 1 ≤ Y := by rcases gY1 with h | h | h <;> linarith
  have X1 : 1+8*s ≤ X := by
    rcases gX1 with h | h | h
    · exfalso
      subst h
      rcases gY1 with g | g | g
      · subst g; linarith
      · linarith
      · have := E (Y-(3/2-k)) (by linarith); linarith
    · linarith
    · exact h
  have Y2 : Y < 2 := by
    rcases gY2 with h | h | h
    · exfalso
      subst h
      have := E (X-(3/2+k)) (by linarith); linarith
    · linarith
    · linarith
  refine ⟨by linarith, X2, Y1, Y2, ?_⟩
  rintro ⟨rfl, rfl⟩
  linarith

theorem fake_region (s c X Y : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (hc : 0 < c) (h1 : c^2+s^2=1)
    (gX1 : X = 1 ∨ X ≤ 1-8*s ∨ 1+8*s ≤ X) (gX2 : X = 2 ∨ X ≤ 2-8*s ∨ 2+8*s ≤ X)
    (gY1 : Y = 1 ∨ Y ≤ 1-8*s ∨ 1+8*s ≤ Y) (gY2 : Y = 2 ∨ Y ≤ 2-8*s ∨ 2+8*s ≤ Y)
    (a1 : |(X-(3/2+(s/2-4*s^2)))*c-(Y-(3/2-(s/2-4*s^2)))*s| ≤ 1/2)
    (a2 : |(X-(3/2+(s/2-4*s^2)))*s+(Y-(3/2-(s/2-4*s^2)))*c| ≤ 1/2) :
    1+8*s ≤ X ∧ X ≤ 2 ∧ 1 ≤ Y ∧ Y ≤ 2-8*s ∧ (X ≤ 2-8*s ∨ 1+8*s ≤ Y) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fake_core s c X Y hs hs1 hc h1 gX1 gX2 gY1 gY2 a1 a2
  refine ⟨by rcases gX1 with h | h | h <;> linarith, h2, h3, by rcases gY2 with h | h | h <;> linarith, ?_⟩
  rcases gX2 with h | h | h
  · rcases gY1 with g | g | g
    · exact (h5 ⟨h, g⟩).elim
    · linarith
    · exact Or.inr g
  · exact Or.inl h
  · linarith

theorem fake_pt (s c k X Y : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/16) (hc : 0 < c) (h1 : c^2+s^2=1) (hk : k = s/2-4*s^2)
   (gX : ∀ m ∈ ({1,2,3} : Set ℝ), X = m ∨ X ≤ m - 8*s ∨ m + 8*s ≤ X)
   (gY : ∀ m ∈ ({1,2,3} : Set ℝ), Y = m ∨ Y ≤ m - 8*s ∨ m + 8*s ≤ Y)
   (gX' : ∀ m ∈ ({1,2,3} : Set ℝ), 4-X = m ∨ 4-X ≤ m - 8*s ∨ m + 8*s ≤ 4-X)
   (gY' : ∀ m ∈ ({1,2,3} : Set ℝ), 4-Y = m ∨ 4-Y ≤ m - 8*s ∨ m + 8*s ≤ 4-Y)
   (A : Fin 12 → Prop)
   (a0 : A 0 → X ≤ 1 ∧ Y ≤ 1) (a1 : A 1 → 3 ≤ X ∧ Y ≤ 1) (a2 : A 2 → 3 ≤ X ∧ 3 ≤ Y) (a3 : A 3 → X ≤ 1 ∧ 3 ≤ Y)
   (a4 : A 4 → 2-4*s ≤ X ∧ X ≤ 3-4*s ∧ Y ≤ 1) (a5 : A 5 → 3 ≤ X ∧ 2-4*s ≤ Y ∧ Y ≤ 3-4*s)
   (a6 : A 6 → 1+4*s ≤ X ∧ X ≤ 2+4*s ∧ 3 ≤ Y) (a7 : A 7 → X ≤ 1 ∧ 1+4*s ≤ Y ∧ Y ≤ 2+4*s)
   (a8 : A 8 → |(X-(3/2+k))*c-(Y-(3/2-k))*s| ≤ 1/2 ∧ |(X-(3/2+k))*s+(Y-(3/2-k))*c| ≤ 1/2)
   (a9 : A 9 → |(Y-(3/2+k))*c-((4-X)-(3/2-k))*s| ≤ 1/2 ∧ |(Y-(3/2+k))*s+((4-X)-(3/2-k))*c| ≤ 1/2)
   (a10 : A 10 → |((4-X)-(3/2+k))*c-((4-Y)-(3/2-k))*s| ≤ 1/2 ∧ |((4-X)-(3/2+k))*s+((4-Y)-(3/2-k))*c| ≤ 1/2)
   (a11 : A 11 → |((4-Y)-(3/2+k))*c-(X-(3/2-k))*s| ≤ 1/2 ∧ |((4-Y)-(3/2+k))*s+(X-(3/2-k))*c| ≤ 1/2) :
   ∀ i j, A i → A j → i = j := by
  have m1 : (1:ℝ) ∈ ({1,2,3} : Set ℝ) := by simp
  have m2 : (2:ℝ) ∈ ({1,2,3} : Set ℝ) := by simp
  have reg := fun U V b1 b2 b3 b4 d1 d2 => fake_region s c U V hs hs1 hc h1 b1 b2 b3 b4 d1 d2
  rw [← hk] at reg
  have r8 := fun h => reg X Y (gX 1 m1) (gX 2 m2) (gY 1 m1) (gY 2 m2) (a8 h).1 (a8 h).2
  have r9 := fun h => reg Y (4-X) (gY 1 m1) (gY 2 m2) (gX' 1 m1) (gX' 2 m2) (a9 h).1 (a9 h).2
  have r10 := fun h => reg (4-X) (4-Y) (gX' 1 m1) (gX' 2 m2) (gY' 1 m1) (gY' 2 m2) (a10 h).1 (a10 h).2
  have r11 := fun h => reg (4-Y) X (gY' 1 m1) (gY' 2 m2) (gX 1 m1) (gX 2 m2) (a11 h).1 (a11 h).2
  clear reg a8 a9 a10 a11 gX gY gX' gY'
  have D := fun R hR => fake_disj s X Y hs hs1 R hR
  have key : ∃ R : Fin 12 → Prop, (∀ i j, i < j → R i → R j → False) ∧ ∀ i, A i → R i := by
    refine ⟨_, D _ rfl, ?_⟩
    clear D
    intro i
    refine Fin.cases a0 (fun i => ?_) i
    refine Fin.cases a1 (fun i => ?_) i
    refine Fin.cases a2 (fun i => ?_) i
    refine Fin.cases a3 (fun i => ?_) i
    refine Fin.cases a4 (fun i => ?_) i
    refine Fin.cases a5 (fun i => ?_) i
    refine Fin.cases a6 (fun i => ?_) i
    refine Fin.cases a7 (fun i => ?_) i
    refine Fin.cases r8 (fun i => ?_) i
    refine Fin.cases r9 (fun i => ?_) i
    refine Fin.cases r10 (fun i => ?_) i
    refine Fin.cases r11 (fun i => i.elim0) i
  obtain ⟨R, d, key⟩ := key
  intro i j hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (d i j h (key i hi) (key j hj)).elim
  · exact h
  · exact (d j i h (key j hj) (key i hi)).elim

theorem fake_sep {ι : Type} [Fintype ι] (v : ι → ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → ∀ k, ∀ m ∈ ({1,2,3} : Set ℝ), v k = m ∨ v k ≤ m - 8*s ∨ m + 8*s ≤ v k := by
  have key : ∀ k, ∀ m : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ → v k = m ∨ v k ≤ m - 8*s ∨ m + 8*s ≤ v k := by
    intro k m
    rcases lt_trichotomy (v k) m with h | h | h
    · exact ⟨(m - v k)/8, by linarith, fun s _ h2 => Or.inr (Or.inl (by linarith))⟩
    · exact ⟨1, one_pos, fun s _ _ => Or.inl h⟩
    · exact ⟨(v k - m)/8, by linarith, fun s _ h2 => Or.inr (Or.inr (by linarith))⟩
  choose d hd hs using key
  have fin : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ min (d k 1) (min (d k 2) (d k 3)) := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun k => (h.false k).elim⟩
    · obtain ⟨k0, hk0⟩ := Finite.exists_min (fun k => min (d k 1) (min (d k 2) (d k 3)))
      exact ⟨_, lt_min (hd k0 1) (lt_min (hd k0 2) (hd k0 3)), hk0⟩
  obtain ⟨δ, h0, h1⟩ := fin
  refine ⟨δ, h0, ?_⟩
  intro s s0 s1 k m hm
  have h2 := h1 k
  rw [le_min_iff, le_min_iff] at h2
  rcases hm with rfl | rfl | rfl
  · exact hs k _ s s0 (s1.trans h2.1)
  · exact hs k _ s s0 (s1.trans h2.2.1)
  · exact hs k _ s s0 (s1.trans h2.2.2)

theorem us_axis' (x y X Y : ℝ) (h : (X,Y) ∈ cornerSquare x y 0) : x ≤ X ∧ X ≤ x+1 ∧ y ≤ Y ∧ Y ≤ y+1 := by
  obtain ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, he⟩ := h
  simp only [Prod.mk.injEq, Real.cos_zero, Real.sin_zero] at he hu0 hu1 hv0 hv1
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem us_tilt (a b s c θ X Y : ℝ) (hc : Real.cos θ = c) (hs : Real.sin θ = -s) (h : (X,Y) ∈ cornerSquare (a-(c+s)/2) (b-(c-s)/2) θ) : |(X-a)*c-(Y-b)*s| ≤ 1/2 ∧ |(X-a)*s+(Y-b)*c| ≤ 1/2 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  obtain ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, he⟩ := h
  simp only [Prod.mk.injEq, hc, hs] at he hu0 hu1 hv0 hv1 h1
  obtain ⟨rfl, rfl⟩ := he
  constructor
  · rw [show (a-(c+s)/2 + u * c - v * (-s)-a)*c-(b-(c-s)/2 + u * (-s) + v * c-b)*s = u - 1/2 by linear_combination (u-1/2)*h1, abs_le]
    constructor <;> linarith
  · rw [show (a-(c+s)/2 + u * c - v * (-s)-a)*s+(b-(c-s)/2 + u * (-s) + v * c-b)*c = v - 1/2 by linear_combination (v-1/2)*h1, abs_le]
    constructor <;> linarith

theorem us_axis_sub (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3) : cornerSquare x y 0 ⊆ Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (0:ℝ) 4 := by
  rintro ⟨X, Y⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := us_axis' x y X Y h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

theorem no_finite_points_four {ι : Type} [Fintype ι] (P : ι → ℝ × ℝ) : ∃ S : Fin 12 → Set (ℝ × ℝ), (∀ i, ∃ x y θ : ℝ, S i = cornerSquare x y θ) ∧ (∀ i, S i ⊆ Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (0:ℝ) 4) ∧ ∀ n i j, P n ∈ S i → P n ∈ S j → i = j := by
  obtain ⟨d1, p1, g1⟩ := fake_sep (fun n => (P n).1)
  obtain ⟨d2, p2, g2⟩ := fake_sep (fun n => (P n).2)
  obtain ⟨d3, p3, g3⟩ := fake_sep (fun n => 4 - (P n).1)
  obtain ⟨d4, p4, g4⟩ := fake_sep (fun n => 4 - (P n).2)
  obtain ⟨s, s0, s1, l1, l2, l3, l4⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1/16 ∧ s ≤ d1 ∧ s ≤ d2 ∧ s ≤ d3 ∧ s ≤ d4 := by
    refine ⟨min (1/16) (min d1 (min d2 (min d3 d4))), by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩ <;> simp [min_le_iff]
  have G1 := g1 s s0 l1
  have G2 := g2 s s0 l2
  have G3 := g3 s s0 l3
  have G4 := g4 s s0 l4
  clear g1 g2 g3 g4
  obtain ⟨θ, hθs, hθc⟩ : ∃ θ : ℝ, Real.sin θ = -s ∧ 0 < Real.cos θ := by
    refine ⟨Real.arcsin (-s), Real.sin_arcsin (by linarith) (by linarith), ?_⟩
    rw [Real.cos_arcsin]
    apply Real.sqrt_pos.mpr
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, Real.cos θ = c := ⟨_, rfl⟩
  rw [hc] at hθc
  have h1 : c^2+s^2=1 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hc, hθs] at this
    linarith
  have c1 : c ≤ 1 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = s/2-4*s^2 := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by rw [hk]; nlinarith
  have k1 : k ≤ 1/2 := by rw [hk]; nlinarith
  obtain ⟨S, hS⟩ : ∃ S : Fin 12 → Set (ℝ × ℝ), S = ![cornerSquare 0 0 0, cornerSquare 3 0 0, cornerSquare 3 3 0, cornerSquare 0 3 0,
    cornerSquare (2-4*s) 0 0, cornerSquare 3 (2-4*s) 0, cornerSquare (1+4*s) 3 0, cornerSquare 0 (1+4*s) 0,
    cornerSquare ((3/2+k)-(c+s)/2) ((3/2-k)-(c-s)/2) θ, cornerSquare ((5/2+k)-(c+s)/2) ((3/2+k)-(c-s)/2) θ,
    cornerSquare ((5/2-k)-(c+s)/2) ((5/2+k)-(c-s)/2) θ, cornerSquare ((3/2-k)-(c+s)/2) ((5/2-k)-(c-s)/2) θ] := ⟨_, rfl⟩
  have e0 : S 0 = cornerSquare 0 0 0 := by rw [hS]; rfl
  have e1 : S 1 = cornerSquare 3 0 0 := by rw [hS]; rfl
  have e2 : S 2 = cornerSquare 3 3 0 := by rw [hS]; rfl
  have e3 : S 3 = cornerSquare 0 3 0 := by rw [hS]; rfl
  have e4 : S 4 = cornerSquare (2-4*s) 0 0 := by rw [hS]; rfl
  have e5 : S 5 = cornerSquare 3 (2-4*s) 0 := by rw [hS]; rfl
  have e6 : S 6 = cornerSquare (1+4*s) 3 0 := by rw [hS]; rfl
  have e7 : S 7 = cornerSquare 0 (1+4*s) 0 := by rw [hS]; rfl
  have e8 : S 8 = cornerSquare ((3/2+k)-(c+s)/2) ((3/2-k)-(c-s)/2) θ := by rw [hS]; rfl
  have e9 : S 9 = cornerSquare ((5/2+k)-(c+s)/2) ((3/2+k)-(c-s)/2) θ := by rw [hS]; rfl
  have e10 : S 10 = cornerSquare ((5/2-k)-(c+s)/2) ((5/2+k)-(c-s)/2) θ := by rw [hS]; rfl
  have e11 : S 11 = cornerSquare ((3/2-k)-(c+s)/2) ((5/2-k)-(c-s)/2) θ := by rw [hS]; rfl
  clear hS
  have all : ∀ Q : Fin 12 → Prop, Q 0 → Q 1 → Q 2 → Q 3 → Q 4 → Q 5 → Q 6 → Q 7 → Q 8 → Q 9 → Q 10 → Q 11 → ∀ i, Q i := by
    intro Q q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 i
    fin_cases i <;> assumption
  refine ⟨S, ?_, ?_, ?_⟩
  · exact all _ ⟨_, _, _, e0⟩ ⟨_, _, _, e1⟩ ⟨_, _, _, e2⟩ ⟨_, _, _, e3⟩ ⟨_, _, _, e4⟩ ⟨_, _, _, e5⟩ ⟨_, _, _, e6⟩ ⟨_, _, _, e7⟩ ⟨_, _, _, e8⟩ ⟨_, _, _, e9⟩ ⟨_, _, _, e10⟩ ⟨_, _, _, e11⟩
  · apply all
    · rw [e0]; apply us_axis_sub <;> linarith
    · rw [e1]; apply us_axis_sub <;> linarith
    · rw [e2]; apply us_axis_sub <;> linarith
    · rw [e3]; apply us_axis_sub <;> linarith
    · rw [e4]; apply us_axis_sub <;> linarith
    · rw [e5]; apply us_axis_sub <;> linarith
    · rw [e6]; apply us_axis_sub <;> linarith
    · rw [e7]; apply us_axis_sub <;> linarith
    · rw [e8]; exact us_tilt_sub _ _ s c θ hc hθs hθc s0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [e9]; exact us_tilt_sub _ _ s c θ hc hθs hθc s0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [e10]; exact us_tilt_sub _ _ s c θ hc hθs hθc s0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [e11]; exact us_tilt_sub _ _ s c θ hc hθs hθc s0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro n
    have G1 := G1 n
    have G2 := G2 n
    have G3 := G3 n
    have G4 := G4 n
    obtain ⟨X, Y, hP⟩ : ∃ X Y, P n = (X,Y) := ⟨_, _, rfl⟩
    simp only [hP] at G1 G2 G3 G4
    rw [hP]
    refine fake_pt s c k X Y s0 s1 hθc h1 hk G1 G2 G3 G4 (fun i => (X,Y) ∈ S i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro h
    all_goals clear G1 G2 G3 G4 all
    · rw [e0] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; constructor <;> linarith
    · rw [e1] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; constructor <;> linarith
    · rw [e2] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; constructor <;> linarith
    · rw [e3] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; constructor <;> linarith
    · rw [e4] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [e5] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [e6] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [e7] at h; obtain ⟨a, b, d, e⟩ := us_axis' _ _ _ _ h; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rw [e8] at h; exact us_tilt _ _ s c θ X Y hc hθs h
    · rw [e9] at h
      obtain ⟨a, b⟩ := us_tilt _ _ s c θ X Y hc hθs h
      rw [abs_le] at a b ⊢
      rw [abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2]
    · rw [e10] at h
      obtain ⟨a, b⟩ := us_tilt _ _ s c θ X Y hc hθs h
      rw [abs_le] at a b ⊢
      rw [abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2]
    · rw [e11] at h
      obtain ⟨a, b⟩ := us_tilt _ _ s c θ X Y hc hθs h
      rw [abs_le] at a b ⊢
      rw [abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2]

theorem closed_points_ge_twelve {ι : Type} [Fintype ι] (P : ι → ℝ × ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (cov : ∀ x y θ : ℝ, cornerSquare x y θ ⊆ Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (0:ℝ) 4 → 1 ≤ ∑ n, (cornerSquare x y θ).indicator (fun _ => w n) (P n)) : 12 ≤ ∑ n, w n := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := no_finite_points_four P
  have a : ∀ i, 1 ≤ ∑ n, (S i).indicator (fun _ => w n) (P n) := by
    intro i
    obtain ⟨x, y, θ, e⟩ := h1 i
    have := h2 i
    rw [e] at this ⊢
    exact cov x y θ this
  have b : ∀ n, ∑ i, (S i).indicator (fun _ => w n) (P n) ≤ w n := by
    intro n
    by_cases h : ∃ i, P n ∈ S i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi]
      · intro j _ hj
        exact Set.indicator_of_notMem (fun hh => hj (h3 n j i hh hi)) _
      · intro hh; exact (hh (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_zero]
      · exact hw n
      · intro i _
        exact Set.indicator_of_notMem (fun hh => h ⟨i, hh⟩) _
  calc (12:ℝ) = ∑ i : Fin 12, (1:ℝ) := by simp
    _ ≤ ∑ i, ∑ n, (S i).indicator (fun _ => w n) (P n) := Finset.sum_le_sum (fun i _ => a i)
    _ = ∑ n, ∑ i, (S i).indicator (fun _ => w n) (P n) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun n _ => b n)

/-- A square given by its corner is the same set as one given by the matching centre. -/
theorem cornerSquare_eq_unitSquare (x y θ : ℝ) :
    cornerSquare x y θ =
      unitSquare (x + (Real.cos θ - Real.sin θ) / 2, y + (Real.sin θ + Real.cos θ) / 2) θ := by
  rw [unitSquare_eq_cornerSquare]
  simp only [add_sub_cancel_right]

/-- At side 4, any finite set of points is avoided by twelve unit squares in the sense that no point is shared. The
squares may overlap elsewhere, so this is not a packing. -/
theorem points_not_shared {ι : Type} [Fintype ι] (P : ι → ℝ × ℝ) :
    ∃ (c : Fin 12 → ℝ × ℝ) (θ : Fin 12 → ℝ),
      (∀ i, unitSquare (c i) (θ i) ⊆ container 4) ∧
      ∀ n i j, P n ∈ unitSquare (c i) (θ i) → P n ∈ unitSquare (c j) (θ j) → i = j := by
  obtain ⟨S, h1, h2, h3⟩ := no_finite_points_four P
  choose x y θ e using h1
  have key : ∀ i, unitSquare (x i + (Real.cos (θ i) - Real.sin (θ i)) / 2,
      y i + (Real.sin (θ i) + Real.cos (θ i)) / 2) (θ i) = S i := fun i => by
    rw [← cornerSquare_eq_unitSquare, ← e i]
  refine ⟨fun i => (x i + (Real.cos (θ i) - Real.sin (θ i)) / 2,
      y i + (Real.sin (θ i) + Real.cos (θ i)) / 2), θ, fun i => ?_, fun n i j hi hj => ?_⟩
  · rw [key i]; exact h2 i
  · rw [key i] at hi
    rw [key j] at hj
    exact h3 n i j hi hj

/-- Nonnegative point weights that give every unit square in `[0, 4]²` at least 1 have total at least 12. -/
theorem point_cover_weight_ge_twelve {ι : Type} [Fintype ι] (P : ι → ℝ × ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (cov : ∀ (c : ℝ × ℝ) (θ : ℝ), unitSquare c θ ⊆ container 4 →
      1 ≤ ∑ n, (unitSquare c θ).indicator (fun _ => w n) (P n)) :
    12 ≤ ∑ n, w n := by
  refine closed_points_ge_twelve P w hw fun x y θ h => ?_
  rw [cornerSquare_eq_unitSquare] at h ⊢
  exact cov _ θ h

end SquarePacking.Twelve
