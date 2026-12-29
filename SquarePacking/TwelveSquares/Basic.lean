import SquarePacking.Defs
import Mathlib

/-! # 12 unit squares need a container of side greater than 39/10

The proof describes each square by a corner. The last two declarations translate it to the shared,
centre-based definitions of `SquarePacking.Defs`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SquarePacking.Twelve

/-- The unit square with corner `(x, y)`, rotated by `θ` about it. -/
noncomputable def cornerSquare (x y θ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (x + p.1 * Real.cos θ - p.2 * Real.sin θ,
    y + p.1 * Real.sin θ + p.2 * Real.cos θ)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def IsCornerPacking (n : ℕ) (t : ℝ) (S : Fin n → Set (ℝ × ℝ)) : Prop :=
  (∀ i, ∃ x y θ : ℝ, S i = cornerSquare x y θ) ∧
  (∀ i j, i ≠ j → Disjoint (interior (S i)) (interior (S j))) ∧
  (∀ i, S i ⊆ Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t)

theorem frame (x y θ T : ℝ) (hsub : cornerSquare x y θ ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :
    ∃ a b c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧ (c+s)/2 ≤ a ∧ (c+s)/2 ≤ T-a ∧ (c+s)/2 ≤ b ∧ (c+s)/2 ≤ T-b ∧
      ∀ X Y : ℝ, |(X-a)*c+(Y-b)*s| < 1/2 → |-(X-a)*s+(Y-b)*c| < 1/2 → (X, Y) ∈ interior (cornerSquare x y θ) := by
  have hcs := Real.sin_sq_add_cos_sq θ
  unfold cornerSquare at *
  generalize Real.cos θ = C at *
  generalize Real.sin θ = S at *
  have hi : ∀ X Y : ℝ, |(X-(x+(C-S)/2))*C+(Y-(y+(C+S)/2))*S| < 1/2 → |-(X-(x+(C-S)/2))*S+(Y-(y+(C+S)/2))*C| < 1/2 →
      (X, Y) ∈ interior ((fun p : ℝ × ℝ => (x + p.1 * C - p.2 * S, y + p.1 * S + p.2 * C)) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    intro X Y h1 h2
    have hU : IsOpen ({p : ℝ × ℝ | |(p.1-(x+(C-S)/2))*C+(p.2-(y+(C+S)/2))*S| < 1/2} ∩ {p : ℝ × ℝ | |-(p.1-(x+(C-S)/2))*S+(p.2-(y+(C+S)/2))*C| < 1/2}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    refine interior_maximal ?_ hU ⟨h1, h2⟩
    rintro ⟨p, q⟩ ⟨g1, g2⟩
    simp only [Set.mem_setOf_eq, abs_lt] at g1 g2
    refine ⟨((p-(x+(C-S)/2))*C+(q-(y+(C+S)/2))*S+1/2, -(p-(x+(C-S)/2))*S+(q-(y+(C+S)/2))*C+1/2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    ext
    · simp only
      linear_combination (p-(x+(C-S)/2))*hcs
    · simp only
      linear_combination (q-(y+(C+S)/2))*hcs
  have m : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → (0 ≤ x+p*C-q*S ∧ x+p*C-q*S ≤ T) ∧ (0 ≤ y+p*S+q*C ∧ y+p*S+q*C ≤ T) := by
    intro p q a1 a2 a3 a4
    exact hsub ⟨(p, q), ⟨⟨a1, a2⟩, a3, a4⟩, rfl⟩
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m 0 0 le_rfl zero_le_one le_rfl zero_le_one
  obtain ⟨⟨m5, m6⟩, m7, m8⟩ := m 0 1 le_rfl zero_le_one zero_le_one le_rfl
  obtain ⟨⟨m9, m10⟩, m11, m12⟩ := m 1 0 zero_le_one le_rfl le_rfl zero_le_one
  obtain ⟨⟨m13, m14⟩, m15, m16⟩ := m 1 1 zero_le_one le_rfl zero_le_one le_rfl
  clear m hsub
  rcases le_total 0 C with hC | hC <;> rcases le_total 0 S with hS | hS
  · exact ⟨x+(C-S)/2, y+(C+S)/2, C, S, hC, hS, by linarith, by linarith, by linarith, by linarith, by linarith, hi⟩
  · refine ⟨x+(C-S)/2, y+(C+S)/2, -S, C, by linarith, hC, by linarith [neg_sq S], by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro X Y h1 h2
    rw [abs_lt] at h1 h2
    exact hi X Y (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  · refine ⟨x+(C-S)/2, y+(C+S)/2, S, -C, hS, by linarith, by linarith [neg_sq C], by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro X Y h1 h2
    rw [abs_lt] at h1 h2
    exact hi X Y (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  · refine ⟨x+(C-S)/2, y+(C+S)/2, -C, -S, by linarith, by linarith, by linarith [neg_sq S, neg_sq C], by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro X Y h1 h2
    rw [abs_lt] at h1 h2
    exact hi X Y (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem bern_neg (α β γ t1 t2 t : ℝ) (h1 : t1 ≤ t) (h2 : t ≤ t2) (e1 : α+β*(t1+t1)+γ*(t1*t1) < 0) (e2 : α+β*(t2+t2)+γ*(t2*t2) < 0) (e3 : α+β*(t1+t2)+γ*(t1*t2) < 0) : α+β*(t+t)+γ*(t*t) < 0 := by
  have lin_neg : ∀ (p q t1 t2 t : ℝ) (h1 : t1 ≤ t) (h2 : t ≤ t2) (e1 : p+q*t1 < 0) (e2 : p+q*t2 < 0), p+q*t < 0 := by
    intro p q t1 t2 t h1 h2 e1 e2
    rcases le_total 0 q with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h2 h]
    · nlinarith [mul_le_mul_of_nonpos_left h1 h]
  have a := lin_neg (α+β*t1) (β+γ*t1) t1 t2 t h1 h2 (by linarith) (by linarith)
  have b := lin_neg (α+β*t2) (β+γ*t2) t1 t2 t h1 h2 (by linarith) (by linarith)
  have := lin_neg (α+β*t) (β+γ*t) t1 t2 t h1 h2 (by linarith) (by linarith)
  linarith

theorem weight_pigeon (n W : ℕ) (L : List (ℕ×ℕ×ℕ)) (P : Fin n → ℕ×ℕ×ℕ → Prop) [∀ i, DecidablePred (P i)]
    (hd : ∀ i j p, P i p → P j p → i = j)
    (h : ∀ i, W ≤ L.foldr (fun p n => if P i p then p.2.2 + n else n) 0) : n*W ≤ L.foldr (fun p n => p.2.2 + n) 0 := by
  have key : ∑ i, L.foldr (fun p n => if P i p then p.2.2 + n else n) 0 ≤ L.foldr (fun p n => p.2.2 + n) 0 := by
    clear h
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.foldr_cons]
      have e : ∀ i, (if P i a then a.2.2 + L.foldr (fun p n => if P i p then p.2.2 + n else n) 0 else L.foldr (fun p n => if P i p then p.2.2 + n else n) 0) = (if P i a then a.2.2 else 0) + L.foldr (fun p n => if P i p then p.2.2 + n else n) 0 := by
        intro i; split_ifs <;> simp
      simp only [e, Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ih
      by_cases hx : ∃ i, P i a
      · obtain ⟨i, hi⟩ := hx
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj; exact if_neg fun hj' => hj (hd _ _ _ hj' hi)
        · simp
      · push Not at hx
        simp [hx]
  refine le_trans ?_ key
  calc n*W = ∑ _i : Fin n, W := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem foldr_map_perm (L : List (ℕ×ℕ×ℕ)) (f : ℕ×ℕ×ℕ → ℕ×ℕ×ℕ) (hf : ∀ p, (f p).2.2 = p.2.2) (hp : (L.map f).Perm L) (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P] :
    L.foldr (fun p n => if P (f p) then p.2.2 + n else n) 0 = L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
  have perm : ∀ L L' : List (ℕ×ℕ×ℕ), L.Perm L' → L.foldr (fun p n => if P p then p.2.2 + n else n) 0 = L'.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    intro L L' hp
    induction hp with
    | nil => rfl
    | cons a _ ih => simp only [List.foldr_cons, ih]
    | swap a b l => simp only [List.foldr_cons]; split_ifs <;> omega
    | trans _ _ h1 h2 => exact h1.trans h2
  rw [← perm _ _ hp]
  clear hp
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.foldr_cons, List.map_cons, ih, hf]

theorem tree_sound (K Q W M : ℕ) (E : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (G : ℕ → ℕ → ℕ → Bool)
    (F : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ×ℕ×ℕ) → Bool)
    (hE : ∀ u v a1 a2 b1 b2 x y, E u v a1 a2 b1 b2 x y = true →
      (2*(M*M-u*v)*x+2*M*(u+v)*y < K*(M*M+u*v)+2*(M*M-u*v)*a1+2*M*(u+v)*b1 ∧
      2*(M*M-u*v)*a2+2*M*(u+v)*b2 < K*(M*M+u*v)+2*(M*M-u*v)*x+2*M*(u+v)*y) ∧
      (2*(M*M-u*v)*y+2*M*(u+v)*a2 < K*(M*M+u*v)+2*(M*M-u*v)*b1+2*M*(u+v)*x ∧
      2*(M*M-u*v)*b2+2*M*(u+v)*x < K*(M*M+u*v)+2*M*(u+v)*a1+2*(M*M-u*v)*y))
    (hG : ∀ a1 u v, G a1 u v = true → Q*(M*M+u*v)+K*(u*v) < K*(M*M+M*(u+v))+2*a1*(M*M+u*v))
    (hF0 : ∀ a1 a2 b1 b2 t1 t2 acc L, F [] a1 a2 b1 b2 t1 t2 acc L = false)
    (hF : ∀ d ds a1 a2 b1 b2 t1 t2 acc L, F (d::ds) a1 a2 b1 b2 t1 t2 acc L =
      bif Nat.ble b1 a2 then
       (bif (bif G a1 t1 t1 then (bif G a1 t2 t2 then G a1 t1 t2 else false) else false) then true else
        @List.rec (ℕ×ℕ×ℕ) (fun _ => ℕ → List (ℕ×ℕ×ℕ) → Bool)
          (fun acc N => bif Nat.ble W acc then true else
            @Nat.rec (fun _ => Bool)
              (bif F ds a1 a2 b1 b2 t1 (Nat.div (Nat.add t1 t2) 2) acc N then F ds a1 a2 b1 b2 (Nat.div (Nat.add t1 t2) 2) t2 acc N else false)
              (fun e _ => @Nat.rec (fun _ => Bool)
                (bif F ds a1 (Nat.div (Nat.add a1 a2) 2) b1 b2 t1 t2 acc N then F ds (Nat.div (Nat.add a1 a2) 2) a2 b1 b2 t1 t2 acc N else false)
                (fun _ _ => bif F ds a1 a2 b1 (Nat.div (Nat.add b1 b2) 2) t1 t2 acc N then F ds a1 a2 (Nat.div (Nat.add b1 b2) 2) b2 t1 t2 acc N else false) e) d)
          (fun p _ ih acc N => bif J a1 a2 b1 b2 t1 t2 p.1 p.2.1 then
             (bif (bif E t1 t2 a1 a2 b1 b2 p.1 p.2.1 then (bif E t1 t1 a1 a2 b1 b2 p.1 p.2.1 then E t2 t2 a1 a2 b1 b2 p.1 p.2.1 else false) else false)
               then ih (Nat.add acc p.2.2) N else ih acc (p::N)) else ih acc N) L acc [])
      else true)
    (a b t : ℝ) (hba : b ≤ a) (hfe : (K:ℝ)*((M:ℝ)^2+2*M*t-t^2) ≤ (Q-2*a)*((M:ℝ)^2+t^2))
    (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P]
    (hP : ∀ p : ℕ×ℕ×ℕ, |2*((p.1:ℝ)-a)*((M:ℝ)^2-t^2)+4*((p.2.1:ℝ)-b)*M*t| < K*((M:ℝ)^2+t^2) → |2*((p.2.1:ℝ)-b)*((M:ℝ)^2-t^2)-4*((p.1:ℝ)-a)*M*t| < K*((M:ℝ)^2+t^2) → P p) :
    ∀ (pat : List ℕ) (a1 a2 b1 b2 t1 t2 acc : ℕ) (L : List (ℕ×ℕ×ℕ)), F pat a1 a2 b1 b2 t1 t2 acc L = true → t1 ≤ M → t2 ≤ M →
      (a1:ℝ) ≤ a → a ≤ a2 → (b1:ℝ) ≤ b → b ≤ b2 → (t1:ℝ) ≤ t → t ≤ t2 →
      W ≤ acc + L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
  have bern : ∀ (A B C t1 t2 t : ℝ), t1 ≤ t → t ≤ t2 → A+2*B*t1+C*t1^2<0 → A+2*B*t2+C*t2^2<0 → A+B*(t1+t2)+C*(t1*t2)<0 → A+2*B*t+C*t^2<0 := by
    intro A B C t1 t2 t h1 h2 e1 e2 e3
    have := bern_neg A B C t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
    linarith
  have inn : ∀ (K M a a1 a2 b b1 b2 t t1 t2 x y : ℝ) (E : ℝ → ℝ → Prop),
    (∀ u v, E u v → (2*(M*M-u*v)*x+2*M*(u+v)*y < K*(M*M+u*v)+2*(M*M-u*v)*a1+2*M*(u+v)*b1 ∧
      2*(M*M-u*v)*a2+2*M*(u+v)*b2 < K*(M*M+u*v)+2*(M*M-u*v)*x+2*M*(u+v)*y) ∧
      (2*(M*M-u*v)*y+2*M*(u+v)*a2 < K*(M*M+u*v)+2*(M*M-u*v)*b1+2*M*(u+v)*x ∧
      2*(M*M-u*v)*b2+2*M*(u+v)*x < K*(M*M+u*v)+2*M*(u+v)*a1+2*(M*M-u*v)*y)) →
    0 ≤ t1 → t1 ≤ t → t ≤ t2 → t2 ≤ M → a1 ≤ a → a ≤ a2 → b1 ≤ b → b ≤ b2 → E t1 t1 → E t2 t2 → E t1 t2 →
    |2*(x-a)*(M^2-t^2)+4*(y-b)*M*t| < K*(M^2+t^2) ∧ |2*(y-b)*(M^2-t^2)-4*(x-a)*M*t| < K*(M^2+t^2) := by
    intro K M a a1 a2 b b1 b2 t t1 t2 x y E hE h0 h1 h2 h3 ha1 ha2 hb1 hb2 e1 e2 e3
    obtain ⟨⟨p1,p2⟩,p3,p4⟩ := hE _ _ e1
    obtain ⟨⟨q1,q2⟩,q3,q4⟩ := hE _ _ e2
    obtain ⟨⟨r1,r2⟩,r3,r4⟩ := hE _ _ e3
    have k1 := bern (2*M*M*(x-a1)-K*M*M) (2*M*(y-b1)) (-2*(x-a1)-K) t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
    have k2 := bern (2*M*M*(a2-x)-K*M*M) (2*M*(b2-y)) (-2*(a2-x)-K) t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
    have k3 := bern (2*M*M*(y-b1)-K*M*M) (2*M*(a2-x)) (-2*(y-b1)-K) t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
    have k4 := bern (2*M*M*(b2-y)-K*M*M) (2*M*(x-a1)) (-2*(b2-y)-K) t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
    have ht : 0 ≤ t := h0.trans h1
    have hM : 0 ≤ M := ht.trans (h2.trans h3)
    have c0 : 0 ≤ M^2-t^2 := by nlinarith
    have s0 : 0 ≤ M*t := mul_nonneg hM ht
    have c1 := mul_nonneg c0 (sub_nonneg.2 ha1)
    have c2 := mul_nonneg c0 (sub_nonneg.2 ha2)
    have c3 := mul_nonneg c0 (sub_nonneg.2 hb1)
    have c4 := mul_nonneg c0 (sub_nonneg.2 hb2)
    have s1 := mul_nonneg s0 (sub_nonneg.2 ha1)
    have s2 := mul_nonneg s0 (sub_nonneg.2 ha2)
    have s3 := mul_nonneg s0 (sub_nonneg.2 hb1)
    have s4 := mul_nonneg s0 (sub_nonneg.2 hb2)
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  have ite2 : ∀ x y : Bool, (bif x then y else false) = true → x = true ∧ y = true := by decide
  have ecast : ∀ u v a1 a2 b1 b2 x y : ℕ, u ≤ M → v ≤ M → E u v a1 a2 b1 b2 x y = true →
      (2*((M:ℝ)*M-u*v)*x+2*M*((u:ℝ)+v)*y < K*((M:ℝ)*M+u*v)+2*((M:ℝ)*M-u*v)*a1+2*M*((u:ℝ)+v)*b1 ∧
      2*((M:ℝ)*M-u*v)*a2+2*M*((u:ℝ)+v)*b2 < K*((M:ℝ)*M+u*v)+2*((M:ℝ)*M-u*v)*x+2*M*((u:ℝ)+v)*y) ∧
      (2*((M:ℝ)*M-u*v)*y+2*M*((u:ℝ)+v)*a2 < K*((M:ℝ)*M+u*v)+2*((M:ℝ)*M-u*v)*b1+2*M*((u:ℝ)+v)*x ∧
      2*((M:ℝ)*M-u*v)*b2+2*M*((u:ℝ)+v)*x < K*((M:ℝ)*M+u*v)+2*M*((u:ℝ)+v)*a1+2*((M:ℝ)*M-u*v)*y) := by
    intro u v a1 a2 b1 b2 x y hu hv h
    have := hE _ _ _ _ _ _ _ _ h
    have e : ((M*M-u*v : ℕ):ℝ) = (M:ℝ)*M-u*v := by
      rw [Nat.cast_sub (Nat.mul_le_mul hu hv)]; push_cast; ring
    rw [← e]
    exact_mod_cast this
  intro pat
  induction pat with
  | nil => intro a1 a2 b1 b2 t1 t2 acc L h; rw [hF0] at h; cases h
  | cons d ds IH =>
    intro a1 a2 b1 b2 t1 t2 acc L h ht1 ht2 ha1 ha2 hb1 hb2 h1 h2
    rw [hF] at h
    have hb : Nat.ble b1 a2 = true := by
      rw [Nat.ble_eq]
      have : (b1:ℝ) ≤ a2 := by linarith
      exact_mod_cast this
    rw [hb, Bool.cond_true] at h
    have hGf : (bif G a1 t1 t1 then (bif G a1 t2 t2 then G a1 t1 t2 else false) else false) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨g1, hc⟩ := ite2 _ _ hc
      obtain ⟨g2, g3⟩ := ite2 _ _ hc
      have g1 := hG _ _ _ g1
      have g2 := hG _ _ _ g2
      have g3 := hG _ _ _ g3
      have e1 : (Q:ℝ)*(M*M+t1*t1)+K*((t1:ℝ)*t1) < K*((M:ℝ)*M+M*((t1:ℝ)+t1))+2*a1*((M:ℝ)*M+t1*t1) := by exact_mod_cast g1
      have e2 : (Q:ℝ)*(M*M+t2*t2)+K*((t2:ℝ)*t2) < K*((M:ℝ)*M+M*((t2:ℝ)+t2))+2*a1*((M:ℝ)*M+t2*t2) := by exact_mod_cast g2
      have e3 : (Q:ℝ)*(M*M+t1*t2)+K*((t1:ℝ)*t2) < K*((M:ℝ)*M+M*((t1:ℝ)+t2))+2*a1*((M:ℝ)*M+t1*t2) := by exact_mod_cast g3
      have k := bern (((Q:ℝ)-2*a1)*M*M-K*M*M) (-(K*M)) (Q-2*a1+K) t1 t2 t h1 h2 (by linarith) (by linarith) (by linarith)
      have : 0 ≤ (a-a1)*((M:ℝ)^2+t^2) := mul_nonneg (sub_nonneg.2 ha1) (by positivity)
      linarith
    rw [hGf, Bool.cond_false] at h
    have key : ∀ (KK : ℕ → List (ℕ×ℕ×ℕ) → Bool), (∀ acc N, KK acc N = true → W ≤ acc + N.foldr (fun p n => if P p then p.2.2 + n else n) 0) →
        ∀ (L : List (ℕ×ℕ×ℕ)) acc N, @List.rec (ℕ×ℕ×ℕ) (fun _ => ℕ → List (ℕ×ℕ×ℕ) → Bool) KK
          (fun p _ ih acc N => bif J a1 a2 b1 b2 t1 t2 p.1 p.2.1 then
             (bif (bif E t1 t2 a1 a2 b1 b2 p.1 p.2.1 then (bif E t1 t1 a1 a2 b1 b2 p.1 p.2.1 then E t2 t2 a1 a2 b1 b2 p.1 p.2.1 else false) else false)
               then ih (Nat.add acc p.2.2) N else ih acc (p::N)) else ih acc N) L acc N = true →
          W ≤ acc + L.foldr (fun p n => if P p then p.2.2 + n else n) 0 + N.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
      intro KK hK L
      induction L with
      | nil => intro acc N h; simpa using hK acc N h
      | cons p L ih =>
        intro acc N h
        simp only [List.foldr_cons]
        dsimp only at h
        cases hj : J a1 a2 b1 b2 t1 t2 p.1 p.2.1 with
        | false =>
          rw [hj, Bool.cond_false] at h
          have := ih _ _ h
          split_ifs <;> omega
        | true =>
          rw [hj, Bool.cond_true] at h
          cases hi : (bif E t1 t2 a1 a2 b1 b2 p.1 p.2.1 then (bif E t1 t1 a1 a2 b1 b2 p.1 p.2.1 then E t2 t2 a1 a2 b1 b2 p.1 p.2.1 else false) else false) with
          | false =>
            rw [hi, Bool.cond_false] at h
            have := ih _ _ h
            simp only [List.foldr_cons] at this
            split_ifs at this ⊢ <;> omega
          | true =>
            rw [hi, Bool.cond_true] at h
            obtain ⟨i3, hi⟩ := ite2 _ _ hi
            obtain ⟨i1, i2⟩ := ite2 _ _ hi
            have hp : P p := by
              have := inn K M a a1 a2 b b1 b2 t t1 t2 p.1 p.2.1 (fun u v => (u = t1 ∧ v = t1) ∨ (u = t2 ∧ v = t2) ∨ (u = t1 ∧ v = t2)) (by
                rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
                · exact ecast _ _ _ _ _ _ _ _ ht1 ht1 i1
                · exact ecast _ _ _ _ _ _ _ _ ht2 ht2 i2
                · exact ecast _ _ _ _ _ _ _ _ ht1 ht2 i3) (Nat.cast_nonneg _) h1 h2 (by exact_mod_cast ht2) ha1 ha2 hb1 hb2 (by simp) (by simp) (by simp)
              exact hP p this.1 this.2
            have := ih _ _ h
            rw [if_pos hp]
            simp only [Nat.add_eq] at this
            omega
    have mid : ∀ u v : ℕ, u ≤ M → v ≤ M → Nat.div (Nat.add u v) 2 ≤ M := by
      intro u v hu hv
      show (u+v)/2 ≤ M
      omega
    have fin := key _ (by
      intro acc N h
      cases hw : Nat.ble W acc with
      | true => rw [Nat.ble_eq] at hw; omega
      | false =>
        rw [hw, Bool.cond_false] at h
        rcases d with _ | _ | d
        · obtain ⟨f1, f2⟩ := ite2 _ _ h
          rcases le_total t (Nat.div (Nat.add t1 t2) 2 : ℕ) with q | q
          · exact IH _ _ _ _ _ _ _ _ f1 ht1 (mid _ _ ht1 ht2) ha1 ha2 hb1 hb2 h1 q
          · exact IH _ _ _ _ _ _ _ _ f2 (mid _ _ ht1 ht2) ht2 ha1 ha2 hb1 hb2 q h2
        · obtain ⟨f1, f2⟩ := ite2 _ _ h
          rcases le_total a (Nat.div (Nat.add a1 a2) 2 : ℕ) with q | q
          · exact IH _ _ _ _ _ _ _ _ f1 ht1 ht2 ha1 q hb1 hb2 h1 h2
          · exact IH _ _ _ _ _ _ _ _ f2 ht1 ht2 q ha2 hb1 hb2 h1 h2
        · obtain ⟨f1, f2⟩ := ite2 _ _ h
          rcases le_total b (Nat.div (Nat.add b1 b2) 2 : ℕ) with q | q
          · exact IH _ _ _ _ _ _ _ _ f1 ht1 ht2 ha1 ha2 hb1 q h1 h2
          · exact IH _ _ _ _ _ _ _ _ f2 ht1 ht2 ha1 ha2 q hb2 h1 h2) L acc [] h
    simpa using fin

theorem inHelp (c s r a1 a2 b1 b2 x y : ℕ) (h : (bif Nat.ble (r+(c*a1+s*b1)) (c*x+s*y) then false else bif Nat.ble (r+(c*x+s*y)) (c*a2+s*b2) then false else
   bif Nat.ble (r+c*b1+s*x) (c*y+s*a2) then false else bif Nat.ble (r+s*a1+c*y) (c*b2+s*x) then false else true) = true) :
   (c*x+s*y < r+c*a1+s*b1 ∧ c*a2+s*b2 < r+c*x+s*y) ∧ (c*y+s*a2 < r+c*b1+s*x ∧ c*b2+s*x < r+s*a1+c*y) := by
  simp only [Bool.cond_eq_ite] at h
  split_ifs at h with h1 h2 h3 h4
  simp only [Nat.ble_eq, not_le] at h1 h2 h3 h4
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem tree_check (K Q W a1 a2 b1 b2 t1 t2 : ℕ) (pat : List ℕ) (L : List (ℕ×ℕ×ℕ))
  (h : (let force : ℕ → (ℕ → Bool) → Bool := (fun e k => @Nat.rec (fun _ => Bool) false (fun n _ => k n) (Nat.add e 1))
   let tst : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := fun c s r u1 u2 v1 v2 w1 w2 x y => (fun p => bif Nat.ble u1 p then false else bif Nat.ble (Nat.add r p) u2 then false else
      (fun q z => bif Nat.ble (Nat.add v1 z) (Nat.add q w1) then false else bif Nat.ble (Nat.add w2 q) (Nat.add v2 z) then false else true) (Nat.mul c y) (Nat.mul s x)) (Nat.add (Nat.mul c x) (Nat.mul s y))
   let prep : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ((ℕ → ℕ → Bool) → Bool) → Bool := fun ta tb sl a1 a2 b1 b2 k =>
    force (Nat.mul 2 (Nat.sub 65536 (Nat.mul ta tb))) fun c => force (Nat.mul 512 (Nat.add ta tb)) fun s =>
    force (Nat.add (Nat.mul K (Nat.add 65536 (Nat.mul ta tb))) sl) fun r =>
    force (Nat.add r (Nat.add (Nat.mul c a1) (Nat.mul s b1))) fun u1 => force (Nat.add (Nat.mul c a2) (Nat.mul s b2)) fun u2 =>
    force (Nat.add r (Nat.mul c b1)) fun v1 => force (Nat.mul c b2) fun v2 => force (Nat.mul s a2) fun w1 => force (Nat.add r (Nat.mul s a1)) fun w2 =>
    k (tst c s r u1 u2 v1 v2 w1 w2)
   let g : ℕ → ℕ → ℕ → Bool := (fun a1 u v => bif Nat.ble (Nat.add (Nat.mul K (Nat.add 65536 (Nat.mul 256 (Nat.add u v)))) (Nat.mul (Nat.mul 2 a1) (Nat.add 65536 (Nat.mul u v)))) (Nat.add (Nat.mul Q (Nat.add 65536 (Nat.mul u v))) (Nat.mul K (Nat.mul u v))) then false else true)
   @List.rec ℕ (fun _ => ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→List (ℕ×ℕ×ℕ)→Bool) (fun _ _ _ _ _ _ _ _ => false)
   (fun d _ F a1 a2 b1 b2 t1 t2 acc L =>
     bif Nat.ble b1 a2 then
      (bif (bif g a1 t1 t1 then (bif g a1 t2 t2 then g a1 t1 t2 else false) else false) then true else
       prep t1 t2 (Nat.mul K (Nat.mul (Nat.sub t2 t1) (Nat.sub t2 t1))) a2 a1 b2 b1 fun J =>
       prep t1 t2 0 a1 a2 b1 b2 fun E12 => prep t1 t1 0 a1 a2 b1 b2 fun E11 => prep t2 t2 0 a1 a2 b1 b2 fun E22 =>
        @List.rec (ℕ×ℕ×ℕ) (fun _ => ℕ → List (ℕ×ℕ×ℕ) → Bool)
          (fun acc N => bif Nat.ble W acc then true else
            @Nat.rec (fun _ => Bool)
              (force (Nat.div (Nat.add t1 t2) 2) (fun m => bif F a1 a2 b1 b2 t1 m acc N then F a1 a2 b1 b2 m t2 acc N else false))
              (fun e _ => @Nat.rec (fun _ => Bool)
                (force (Nat.div (Nat.add a1 a2) 2) (fun m => bif F a1 m b1 b2 t1 t2 acc N then F m a2 b1 b2 t1 t2 acc N else false))
                (fun _ _ => force (Nat.div (Nat.add b1 b2) 2) (fun m => bif F a1 a2 b1 m t1 t2 acc N then F a1 a2 m b2 t1 t2 acc N else false)) e) d)
          (fun p _ ih acc N => bif J p.1 p.2.1 then
             (bif (bif E12 p.1 p.2.1 then (bif E11 p.1 p.2.1 then E22 p.1 p.2.1 else false) else false)
               then force (Nat.add acc p.2.2) (fun q => ih q N) else ih acc (p::N)) else ih acc N) L acc [])
      else true) pat a1 a2 b1 b2 t1 t2 0 L) = true)
  (h1 : t1 ≤ 256) (h2 : t2 ≤ 256) (a b t : ℝ) (hba : b ≤ a) (hfe : (K:ℝ)*((256:ℝ)^2+2*256*t-t^2) ≤ (Q-2*a)*((256:ℝ)^2+t^2))
  (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P]
  (hP : ∀ p : ℕ×ℕ×ℕ, |2*((p.1:ℝ)-a)*((256:ℝ)^2-t^2)+4*((p.2.1:ℝ)-b)*256*t| < K*((256:ℝ)^2+t^2) → |2*((p.2.1:ℝ)-b)*((256:ℝ)^2-t^2)-4*((p.1:ℝ)-a)*256*t| < K*((256:ℝ)^2+t^2) → P p)
  (ha1 : (a1:ℝ) ≤ a) (ha2 : a ≤ a2) (hb1 : (b1:ℝ) ≤ b) (hb2 : b ≤ b2) (ht1 : (t1:ℝ) ≤ t) (ht2 : t ≤ t2) :
  W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
  extract_lets force tst prep g at h
  have key := tree_sound K Q W 256 (fun u v a1 a2 b1 b2 x y => prep u v 0 a1 a2 b1 b2 (fun E => E x y))
    (fun a1 a2 b1 b2 t1 t2 x y => prep t1 t2 (Nat.mul K (Nat.mul (Nat.sub t2 t1) (Nat.sub t2 t1))) a2 a1 b2 b1 (fun J => J x y)) g _
    (fun u v a1 a2 b1 b2 x y h => inHelp (2*(65536-u*v)) (512*(u+v)) (K*(65536+u*v)) a1 a2 b1 b2 x y h)
    (by
      intro a1 u v h
      have h' : (bif Nat.ble (K*(65536+256*(u+v))+2*a1*(65536+u*v)) (Q*(65536+u*v)+K*(u*v)) then false else true) = true := h
      simp only [Bool.cond_eq_ite] at h'
      split_ifs at h' with h1
      simp only [Nat.ble_eq, not_le] at h1
      exact h1)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) a b t hba (by exact_mod_cast hfe) P (by exact_mod_cast hP)
    pat a1 a2 b1 b2 t1 t2 0 L h h1 h2 ha1 ha2 hb1 hb2 ht1 ht2
  simpa using key

theorem sector39 (L : List (ℕ×ℕ×ℕ)) (W : ℕ)
  (core : ∀ (a b t : ℝ), b ≤ a → (21440:ℝ)*((256:ℝ)^2+2*256*t-t^2) ≤ (167232-2*a)*((256:ℝ)^2+t^2) → ∀ (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P],
   (∀ p : ℕ×ℕ×ℕ, |2*((p.1:ℝ)-a)*((256:ℝ)^2-t^2)+4*((p.2.1:ℝ)-b)*256*t| < 21440*((256:ℝ)^2+t^2) → |2*((p.2.1:ℝ)-b)*((256:ℝ)^2-t^2)-4*((p.1:ℝ)-a)*256*t| < 21440*((256:ℝ)^2+t^2) → P p) →
   41808 ≤ a → a ≤ 72896 → 41808 ≤ b → b ≤ 72896 → 0 ≤ t → t ≤ 256 → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0) :
  ∀ (a b c s : ℝ), 0 ≤ c → 0 ≤ s → c^2+s^2=1 → 41808 ≤ a → 41808 ≤ b → b ≤ a → (c+s)/2*21440 ≤ 83616-a → ∀ (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P],
   (∀ p : ℕ×ℕ×ℕ, |((p.1:ℝ)-a)*c+((p.2.1:ℝ)-b)*s| < 10720 → |-((p.1:ℝ)-a)*s+((p.2.1:ℝ)-b)*c| < 10720 → P p) → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
  intro a b c s hc hs' h ha hb hba hw P _ hP
  have h1c : (0:ℝ) < 1+c := by linarith
  have hcs : 1 ≤ c + s := by nlinarith [mul_nonneg hc hs']
  have hs1 : s ≤ 1 + c := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = s/(1+c) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one h1c]; exact hs1
  have e0 : u*(1+c) = s := by rw [hu]; field_simp
  have e1 : (1+u^2)*(1+c) = 2 := by
    have : (1+u^2)*(1+c)*(1+c) = 2*(1+c) := by
      calc _ = (1+c)^2 + (u*(1+c))^2 := by ring
        _ = _ := by rw [e0]; nlinarith
    exact mul_right_cancel₀ h1c.ne' this
  have e2 : (1+u^2)*c = 1-u^2 := by linarith
  have e3 : (1+u^2)*s = 2*u := by rw [← e0]; linear_combination u*e1
  have hup : 0 < 1+u^2 := by positivity
  have conv : ∀ z w : ℝ, w = 131072*(1+u^2)*z → |w| < 21440*(256^2+(256*u)^2) → |z| < 10720 := by
    intro z w hw h
    rw [hw, abs_mul, abs_of_pos (by positivity)] at h
    by_contra hh
    push Not at hh
    nlinarith [mul_le_mul_of_nonneg_left hh hup.le]
  refine core a b (256*u) hba ?_ P ?_ ha ?_ hb ?_ (by linarith) (by linarith)
  · have := mul_le_mul_of_nonneg_left hw hup.le
    nlinarith [this, e2, e3]
  · intro p h1 h2
    refine hP p (conv _ _ ?_ h1) (conv _ _ ?_ h2)
    · linear_combination (-131072)*((p.1:ℝ)-a)*e2 - 131072*((p.2.1:ℝ)-b)*e3
    · linear_combination (-131072)*((p.2.1:ℝ)-b)*e2 + 131072*((p.1:ℝ)-a)*e3
  · linarith
  · linarith

theorem reduce39 (L : List (ℕ×ℕ×ℕ)) (W : ℕ) (hperm1 : (L.map (fun p => (83616-p.1,p.2.1,p.2.2))).Perm L) (hperm2 : (L.map (fun p => (p.1,83616-p.2.1,p.2.2))).Perm L) (hperm3 : (L.map (fun p => (p.2.1,p.1,p.2.2))).Perm L)
  (hr : ∀ p ∈ L, p.1 ≤ 83616 ∧ p.2.1 ≤ 83616)
  (hs : L.foldr (fun p n => p.2.2 + n) 0 < 12*W)
  (sec : ∀ (a b c s : ℝ), 0 ≤ c → 0 ≤ s → c^2+s^2=1 → 41808 ≤ a → 41808 ≤ b → b ≤ a → (c+s)/2*21440 ≤ 83616-a → ∀ (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P],
   (∀ p : ℕ×ℕ×ℕ, |((p.1:ℝ)-a)*c+((p.2.1:ℝ)-b)*s| < 10720 → |-((p.1:ℝ)-a)*s+((p.2.1:ℝ)-b)*c| < 10720 → P p) → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0)
  (t : ℝ) (ht : t ≤ 39/10) (S : Fin 12 → Set (ℝ × ℝ)) (h : IsCornerPacking 12 t S) : False := by
  classical
  have congr : ∀ (M : List (ℕ×ℕ×ℕ)) (P R : ℕ×ℕ×ℕ → Prop), (∀ p ∈ M, P p → R p) →
      M.foldr (fun p n => if P p then p.2.2 + n else n) 0 ≤ M.foldr (fun p n => if R p then p.2.2 + n else n) 0 := by
    intro M P R
    induction M with
    | nil => intro _; simp
    | cons q M ih =>
      intro H
      have h1 := ih (fun p hp => H p (List.mem_cons_of_mem _ hp))
      have h2 := H q (by simp)
      simp only [List.foldr_cons]
      by_cases hq : P q
      · rw [if_pos hq, if_pos (h2 hq)]; omega
      · rw [if_neg hq]; split_ifs <;> omega
  have s1 : ∀ (a b c s : ℝ), 0 ≤ c → 0 ≤ s → c^2+s^2=1 → 41808 ≤ a → 41808 ≤ b → (c+s)/2*21440 ≤ 83616-a → (c+s)/2*21440 ≤ 83616-b → ∀ (P : ℕ×ℕ×ℕ → Prop),
      (∀ p : ℕ×ℕ×ℕ, |((p.1:ℝ)-a)*c+((p.2.1:ℝ)-b)*s| < 10720 → |-((p.1:ℝ)-a)*s+((p.2.1:ℝ)-b)*c| < 10720 → P p) → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    intro a b c s hc hs' hcs ha hb hA hB P hP
    rcases le_total b a with hab | hab
    · exact sec a b c s hc hs' hcs ha hb hab hA P hP
    · rw [← foldr_map_perm L (fun p => (p.2.1,p.1,p.2.2)) (fun _ => rfl) hperm3 P]
      refine sec b a s c hs' hc (by linarith) hb ha hab (by linarith) (fun p => P (p.2.1,p.1,p.2.2)) ?_
      intro p h1 h2
      apply hP
      · convert h1 using 2; ring
      · rw [← abs_neg]; convert h2 using 2; ring
  have s2 : ∀ (a b c s : ℝ), 0 ≤ c → 0 ≤ s → c^2+s^2=1 → 41808 ≤ b → (c+s)/2*21440 ≤ a → (c+s)/2*21440 ≤ 83616-a → (c+s)/2*21440 ≤ 83616-b → ∀ (P : ℕ×ℕ×ℕ → Prop),
      (∀ p : ℕ×ℕ×ℕ, |((p.1:ℝ)-a)*c+((p.2.1:ℝ)-b)*s| < 10720 → |-((p.1:ℝ)-a)*s+((p.2.1:ℝ)-b)*c| < 10720 → P p) → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    intro a b c s hc hs' hcs hb hA0 hA hB P hP
    rcases le_total 41808 a with hab | hab
    · exact s1 a b c s hc hs' hcs hab hb hA hB P hP
    · rw [← foldr_map_perm L (fun p => (83616-p.1,p.2.1,p.2.2)) (fun _ => rfl) hperm1 P]
      refine (s1 (83616-a) b s c hs' hc (by linarith) (by linarith) hb (by linarith) (by linarith) (fun p => p.1 ≤ 83616 → P (83616-p.1,p.2.1,p.2.2)) ?_).trans (congr L _ _ (fun p hp hh => hh (hr p hp).1))
      intro p h1 h2 hp
      apply hP
      · push_cast [Nat.cast_sub hp]; convert h2 using 2; ring
      · push_cast [Nat.cast_sub hp]; convert h1 using 2; ring
  have s3 : ∀ (a b c s : ℝ), 0 ≤ c → 0 ≤ s → c^2+s^2=1 → (c+s)/2*21440 ≤ b → (c+s)/2*21440 ≤ a → (c+s)/2*21440 ≤ 83616-a → (c+s)/2*21440 ≤ 83616-b → ∀ (P : ℕ×ℕ×ℕ → Prop),
      (∀ p : ℕ×ℕ×ℕ, |((p.1:ℝ)-a)*c+((p.2.1:ℝ)-b)*s| < 10720 → |-((p.1:ℝ)-a)*s+((p.2.1:ℝ)-b)*c| < 10720 → P p) → W ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    intro a b c s hc hs' hcs hB0 hA0 hA hB P hP
    rcases le_total 41808 b with hab | hab
    · exact s2 a b c s hc hs' hcs hab hA0 hA hB P hP
    · rw [← foldr_map_perm L (fun p => (p.1,83616-p.2.1,p.2.2)) (fun _ => rfl) hperm2 P]
      refine (s2 a (83616-b) s c hs' hc (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun p => p.2.1 ≤ 83616 → P (p.1,83616-p.2.1,p.2.2)) ?_).trans (congr L _ _ (fun p hp hh => hh (hr p hp).2))
      intro p h1 h2 hp
      apply hP
      · rw [← abs_neg]; push_cast [Nat.cast_sub hp]; convert h2 using 2; ring
      · rw [← abs_neg]; push_cast [Nat.cast_sub hp]; convert h1 using 2; ring
  obtain ⟨hS1, hS2, hS3⟩ := h
  have := weight_pigeon 12 W L (fun i p => ((p.1:ℝ)/21440, (p.2.1:ℝ)/21440) ∈ interior (S i))
    (by
      intro i j p hi hj
      by_contra hij
      exact Set.disjoint_left.mp (hS2 i j hij) hi hj)
    (by
      intro i
      obtain ⟨x, y, θ, he⟩ := hS1 i
      have hsub : cornerSquare x y θ ⊆ Set.Icc (0:ℝ) (39/10) ×ˢ Set.Icc (0:ℝ) (39/10) := by
        rw [← he]
        exact (hS3 i).trans (Set.prod_mono (Set.Icc_subset_Icc_right ht) (Set.Icc_subset_Icc_right ht))
      obtain ⟨a, b, c, s, hc, hs', hcs, g1, g2, g3, g4, g5⟩ := frame x y θ _ hsub
      refine s3 (21440*a) (21440*b) c s hc hs' hcs (by linarith) (by linarith) (by linarith) (by linarith) _ ?_
      intro p h1 h2
      show _ ∈ interior (S i)
      rw [he]
      rw [abs_lt] at h1 h2
      apply g5 <;> rw [abs_lt] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  omega

theorem pack39_of_slabs (L : List (ℕ×ℕ×ℕ))
  (hd : (L.map (fun p => (83616-p.1,p.2.1,p.2.2))).Perm L ∧ (L.map (fun p => (p.1,83616-p.2.1,p.2.2))).Perm L ∧ (L.map (fun p => (p.2.1,p.1,p.2.2))).Perm L ∧ (∀ p ∈ L, p.1 ≤ 83616 ∧ p.2.1 ≤ 83616) ∧ L.foldr (fun p n => p.2.2 + n) 0 < 12*200)
  (H : ∀ (a b t : ℝ), b ≤ a → (21440:ℝ)*((256:ℝ)^2+2*256*t-t^2) ≤ (167232-2*a)*((256:ℝ)^2+t^2) → ∀ (P : ℕ×ℕ×ℕ → Prop) [DecidablePred P],
    (∀ p : ℕ×ℕ×ℕ, |2*((p.1:ℝ)-a)*((256:ℝ)^2-t^2)+4*((p.2.1:ℝ)-b)*256*t| < 21440*((256:ℝ)^2+t^2) → |2*((p.2.1:ℝ)-b)*((256:ℝ)^2-t^2)-4*((p.1:ℝ)-a)*256*t| < 21440*((256:ℝ)^2+t^2) → P p) →
    41808 ≤ a → a ≤ 72896 → 41808 ≤ b → b ≤ 72896 → 0 ≤ t → t ≤ 256 → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0)
  (t : ℝ) (h : ∃ S : Fin 12 → Set (ℝ × ℝ), IsCornerPacking 12 t S) : 39/10 < t := by
  by_contra hcon
  obtain ⟨S, h⟩ := h
  exact reduce39 L 200 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 (sector39 L 200 H) t (not_lt.mp hcon) S h

theorem corner_packing_gt_39_10 (t : ℝ) (h : ∃ S : Fin 12 → Set (ℝ × ℝ), IsCornerPacking 12 t S) : 39/10 < t := by
  set_option maxHeartbeats 4000000 in
  have hd : ∃ L : List (ℕ×ℕ×ℕ), L = eval% (([(16029,21319,15),(21405,29678,8),(21079,41440,15),(16601,41787,35),(21301,36764,11),(21286,34539,17),(17799,21181,15),(30011,41574,8),(19654,21175,21),(17480,41338,14),(27454,41410,16),(20603,20816,14),(31440,39293,16),(21375,31295,16),(41303,41303,5),(18674,41715,10),(21326,21326,70),(33995,36036,31)] : List (ℕ×ℕ×ℕ)).flatMap (fun p => (fun x y w => [(x,y,w),(83616-x,y,w),(x,83616-y,w),(83616-x,83616-y,w)] ++ bif Nat.beq x y then [] else [(y,x,w),(83616-y,x,w),(y,83616-x,w),(83616-y,83616-x,w)]) p.1 p.2.1 p.2.2)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hd
  refine pack39_of_slabs L ?_ ?_ t h
  · subst hL
    clear * -
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 4000000 in
    decide +kernel
  intro a b t hba hfe P _ hP ha1 ha2 hb1 hb2 ht1 ht2
  have hfe' : ((21440:ℕ):ℝ)*((256:ℝ)^2+2*256*t-t^2) ≤ (((167232:ℕ):ℝ)-2*a)*((256:ℝ)^2+t^2) := by exact_mod_cast hfe
  have hP' : ∀ p : ℕ×ℕ×ℕ, |2*((p.1:ℝ)-a)*((256:ℝ)^2-t^2)+4*((p.2.1:ℝ)-b)*256*t| < ((21440:ℕ):ℝ)*((256:ℝ)^2+t^2) → |2*((p.2.1:ℝ)-b)*((256:ℝ)^2-t^2)-4*((p.1:ℝ)-a)*256*t| < ((21440:ℕ):ℝ)*((256:ℝ)^2+t^2) → P p := by exact_mod_cast hP
  have a1' : ((41808:ℕ):ℝ) ≤ a := by exact_mod_cast ha1
  have a2' : a ≤ ((72896:ℕ):ℝ) := by exact_mod_cast ha2
  have b1' : ((41808:ℕ):ℝ) ≤ b := by exact_mod_cast hb1
  have b2' : b ≤ ((72896:ℕ):ℝ) := by exact_mod_cast hb2
  have key : ∀ (x y : ℕ) (pat : List ℕ), x ≤ 256 → y ≤ 256 → _ → ((x:ℕ):ℝ) ≤ t → t ≤ ((y:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 :=
    fun x y pat hx hy hc h1 h2 => tree_check 21440 167232 200 41808 72896 41808 72896 x y pat L hc hx hy a b t hba hfe' P hP' a1' a2' b1' b2' h1 h2
  clear hP hP' hfe hfe' h
  set_option maxHeartbeats 4000000 in
  have k0 : ((0:ℕ):ℝ) ≤ t → t ≤ ((8:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 0 8 [1,2,2,2,1,2,1,1,1,2,2,1,0,0,1,1,0,2,0,2,1,0,2,2,0,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k1 : ((8:ℕ):ℝ) ≤ t → t ≤ ((16:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 8 16 [1,1,2,2,2,2,1,1,1,2,2,1,0,1,1,0,0,0,2,1,1,1,2,2,2,2,1,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k2 : ((16:ℕ):ℝ) ≤ t → t ≤ ((32:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 16 32 [2,1,2,1,1,2,1,2,2,1,2,1,0,0,2,1,2,0,0,2,0,1,1,2,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k3 : ((32:ℕ):ℝ) ≤ t → t ≤ ((64:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 32 64 [1,2,2,2,1,1,1,2,2,1,0,1,2,0,1,2,1,0,1,2,2,2,2,1,0,2,2,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k4 : ((64:ℕ):ℝ) ≤ t → t ≤ ((96:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 64 96 [1,2,2,1,2,1,2,1,2,1,0,2,0,1,1,2,0,2,1,1,0,1,2,2,1,0,0,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k5 : ((96:ℕ):ℝ) ≤ t → t ≤ ((128:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 96 128 [1,2,1,2,1,2,2,1,2,1,0,2,1,0,1,2,2,2,1,2,2,2,0,2,0,1,2,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k6 : ((128:ℕ):ℝ) ≤ t → t ≤ ((160:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 128 160 [1,1,2,2,2,1,1,2,1,2,0,2,1,0,2,1,1,2,0,0,0,1,1,0,2,2,0,1,2,1,2,1,2,1,2,1,2,1,2,1] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k7 : ((160:ℕ):ℝ) ≤ t → t ≤ ((192:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 160 192 [1,2,1,2,1,1,2,2,2,1,0,2,1,0,0,2,1,0,1,1,2,2,0,1,1,1,1,0,1,2,1,2,1,2,1,2,1,2,1,2] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k8 : ((192:ℕ):ℝ) ≤ t → t ≤ ((224:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 192 224 [2,1,2,1,2,1,1,2,2,1,2,0,0,1,1,2,0,0,1,0,2,0,1,0,2,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  set_option maxHeartbeats 4000000 in
  have k9 : ((224:ℕ):ℝ) ≤ t → t ≤ ((256:ℕ):ℝ) → 200 ≤ L.foldr (fun p n => if P p then p.2.2 + n else n) 0 := by
    refine key 224 256 [1,1,2,1,2,2,2,1,2,1,0,2,0,1,0,1,0,2,1,0,2,1,1,1,0,0,0,2,1,2,1,2,1,2,1,2,1,2,1,2] (by norm_num) (by norm_num) ?_
    subst hL
    clear * -
    decide +kernel
  clear key a1' a2' b1' b2'
  push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
  rcases le_total t 96 with q5 | q5
  · rcases le_total t 16 with q2 | q2
    · rcases le_total t 8 with q1 | q1
      · exact k0 ht1 q1
      · exact k1 q1 q2
    · rcases le_total t 32 with q3 | q3
      · exact k2 q2 q3
      · rcases le_total t 64 with q4 | q4
        · exact k3 q3 q4
        · exact k4 q4 q5
  · rcases le_total t 160 with q7 | q7
    · rcases le_total t 128 with q6 | q6
      · exact k5 q5 q6
      · exact k6 q6 q7
    · rcases le_total t 192 with q8 | q8
      · exact k7 q7 q8
      · rcases le_total t 224 with q9 | q9
        · exact k8 q8 q9
        · exact k9 q9 ht2

/-- A square given by its centre is the same set as one given by the matching corner. -/
theorem unitSquare_eq_cornerSquare (c : ℝ × ℝ) (θ : ℝ) :
    unitSquare c θ = cornerSquare (c.1 - (Real.cos θ - Real.sin θ) / 2)
      (c.2 - (Real.sin θ + Real.cos θ) / 2) θ := by
  unfold unitSquare cornerSquare
  ext q
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    refine ⟨(p.1 + 1/2, p.2 + 1/2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    apply Prod.ext <;> simp only <;> ring
  · rintro ⟨p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    refine ⟨(p.1 - 1/2, p.2 - 1/2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    apply Prod.ext <;> simp only <;> ring

theorem twelve_squares_gt_39_10 (t : ℝ) (c : Fin 12 → ℝ × ℝ) (θ : Fin 12 → ℝ)
    (h : IsUnitSquarePacking 12 t c θ) : 39/10 < t := by
  obtain ⟨hsub, hdis⟩ := h
  refine corner_packing_gt_39_10 t ⟨fun i => unitSquare (c i) (θ i), fun i => ?_, hdis, hsub⟩
  exact ⟨_, _, θ i, unitSquare_eq_cornerSquare (c i) (θ i)⟩

end SquarePacking.Twelve
