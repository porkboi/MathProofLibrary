import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
set_option relaxedAutoImplicit false


noncomputable def unitSquare (c : ℝ × ℝ) (θ : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ =>
    (c.1 + (p.1 * Real.cos θ - p.2 * Real.sin θ),
     c.2 + (p.1 * Real.sin θ + p.2 * Real.cos θ))) ''
    (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Set.Icc (-(1 / 2) : ℝ) (1 / 2))

def container (t : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t

def IsUnitSquarePacking (n : ℕ) (t : ℝ) (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ) : Prop :=
  (∀ i, unitSquare (c i) (θ i) ⊆ container t) ∧
    ∀ i j, i ≠ j →
      Disjoint (interior (unitSquare (c i) (θ i))) (interior (unitSquare (c j) (θ j)))


theorem sq_corner (c s u v : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c^2+s^2=1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1-(c+s)/2) (hv' : v ≤ 1-(c+s)/2) : |u*c+v*s| ≤ 1/2 ∧ |v*c-u*s| ≤ 1/2 := by
  have e1 := mul_le_mul_of_nonneg_right hu' hc
  have e2 := mul_le_mul_of_nonneg_right hu' hs
  have e3 := mul_le_mul_of_nonneg_right hv' hc
  have e4 := mul_le_mul_of_nonneg_right hv' hs
  have p1 := mul_nonneg hu hc
  have p2 := mul_nonneg hu hs
  have p3 := mul_nonneg hv hc
  have p4 := mul_nonneg hv hs
  have q := sq_nonneg (c + s - 1)
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

theorem sq_band (c s a b d : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c^2+s^2=1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 4/5) (hd : 0 ≤ d) (hd' : d ≤ 1-(c+s)/2) : (|(-a)*c+d*s| ≤ 1/2 ∧ |d*c-(-a)*s| ≤ 1/2) ∨ (|b*c+d*s| ≤ 1/2 ∧ |d*c-b*s| ≤ 1/2) := by
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hcs := mul_nonneg hc hs
  have hu1 : 1 ≤ c + s := by nlinarith
  have hu2 : c + s ≤ 3/2 := by nlinarith [sq_nonneg (c - s)]
  have key : 4/5*(c*s) + 1 ≤ c + s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu2)]
  have p1 := mul_nonneg ha hc
  have p2 := mul_nonneg ha hs
  have p3 := mul_nonneg hb hc
  have p4 := mul_nonneg hb hs
  have p5 := mul_nonneg hd hc
  have p6 := mul_nonneg hd hs
  have q1 : a*c ≤ a := mul_le_of_le_one_right ha hc1
  have q2 : a*s ≤ a := mul_le_of_le_one_right ha hs1
  have q3 : b*c ≤ b := mul_le_of_le_one_right hb hc1
  have q4 : b*s ≤ b := mul_le_of_le_one_right hb hs1
  have q5 : d*c ≤ d := mul_le_of_le_one_right hd hc1
  have q6 : d*s ≤ d := mul_le_of_le_one_right hd hs1
  have cross : ¬ (1/2 < d*c + a*s ∧ 1/2 < b*c + d*s) := by
    rintro ⟨h2, h3⟩
    have e1 : 0 ≤ c * (d*c + a*s - 1/2) := mul_nonneg hc (by linarith)
    have e2 : 0 ≤ s * (b*c + d*s - 1/2) := mul_nonneg hs (by linarith)
    have e3 : 0 < c * (d*c + a*s - 1/2) + s * (b*c + d*s - 1/2) := by
      rcases hc.lt_or_eq with h | h
      · have := mul_pos h (show 0 < d*c + a*s - 1/2 by linarith)
        linarith
      · have hs0 : 0 < s := by linarith
        have := mul_pos hs0 (show 0 < b*c + d*s - 1/2 by linarith)
        linarith
    have e4 : c * (d*c + a*s - 1/2) + s * (b*c + d*s - 1/2)
        = d*(c^2+s^2) + (a+b)*(c*s) - (c+s)/2 := by ring
    rw [e4, h1] at e3
    have e5 : (a+b)*(c*s) ≤ 4/5*(c*s) := mul_le_mul_of_nonneg_right hab hcs
    linarith
  by_cases hA : a*c - d*s ≤ 1/2
  · by_cases hB : d*c + a*s ≤ 1/2
    · left
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · right
      have hB' := not_le.1 hB
      have hC : b*c + d*s ≤ 1/2 := by
        by_contra h
        exact cross ⟨hB', not_le.1 h⟩
      constructor <;> rw [abs_le] <;> constructor <;> linarith
  · right
    have hA' := not_le.1 hA
    constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem sq_rect (c s a a' b b' : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c^2+s^2=1) (ha : 0 ≤ a) (ha' : 0 ≤ a') (haa : a+a'=1) (hb : 0 ≤ b) (hb' : 0 ≤ b') (hbb : b+b' ≤ 2/5) : (|(-a)*c+(-b)*s| ≤ 1/2 ∧ |(-b)*c-(-a)*s| ≤ 1/2) ∨ (|(-a)*c+b'*s| ≤ 1/2 ∧ |b'*c-(-a)*s| ≤ 1/2) ∨ (|a'*c+(-b)*s| ≤ 1/2 ∧ |(-b)*c-a'*s| ≤ 1/2) ∨ (|a'*c+b'*s| ≤ 1/2 ∧ |b'*c-a'*s| ≤ 1/2) := by
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hu1 : 1 ≤ c + s := by nlinarith [mul_nonneg hc hs]
  have hu2 : c + s ≤ 3/2 := by nlinarith [sq_nonneg (c - s)]
  have key : 4/5*(c*s) + 1 ≤ c + s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu2)]
  have hcs : 0 ≤ c * s := mul_nonneg hc hs
  have rect1 : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1/2 → 0 ≤ y → 0 ≤ z → y + z ≤ 2/5 →
      (x*c + y*s ≤ 1/2 ∨ z*c + x*s ≤ 1/2) := by
    intro x y z hx hx2 hy hz hyz
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨h3, h4⟩ := hcon
    have e1 : 0 ≤ c * (x*c + y*s - 1/2) := mul_nonneg hc (by linarith)
    have e2 : 0 ≤ s * (z*c + x*s - 1/2) := mul_nonneg hs (by linarith)
    have e3 : (y+z)*(c*s) ≤ 2/5*(c*s) := mul_le_mul_of_nonneg_right hyz hcs
    have e4 : c * (x*c + y*s - 1/2) + s * (z*c + x*s - 1/2)
        = x*(c^2+s^2) + (y+z)*(c*s) - (c+s)/2 := by ring
    rw [h1] at e4
    have e5 : 0 < c * (x*c + y*s - 1/2) + s * (z*c + x*s - 1/2) := by
      rcases hc.eq_or_lt with h0 | h0
      · have hs0 : 0 < s := by linarith
        have := mul_pos hs0 (sub_pos.2 h4)
        linarith
      · have := mul_pos h0 (sub_pos.2 h3)
        linarith
    linarith
  have bd : ∀ x t : ℝ, 0 ≤ x → x ≤ 1/2 → 0 ≤ t → t ≤ 1 → 0 ≤ x*t ∧ x*t ≤ 1/2 := by
    intro x t hx hx2 ht ht1
    exact ⟨mul_nonneg hx ht, by nlinarith⟩
  obtain ⟨b1, b2⟩ := bd b c hb (by linarith) hc hc1
  obtain ⟨b3, b4⟩ := bd b s hb (by linarith) hs hs1
  obtain ⟨b5, b6⟩ := bd b' c hb' (by linarith) hc hc1
  obtain ⟨b7, b8⟩ := bd b' s hb' (by linarith) hs hs1
  rcases le_total a (1/2) with h | h
  · obtain ⟨a1, a2⟩ := bd a c ha h hc hc1
    obtain ⟨a3, a4⟩ := bd a s ha h hs hs1
    rcases rect1 a b b' ha h hb hb' hbb with h5 | h5
    · left
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · right; left
      constructor <;> rw [abs_le] <;> constructor <;> linarith
  · have h' : a' ≤ 1/2 := by linarith
    obtain ⟨a1, a2⟩ := bd a' c ha' h' hc hc1
    obtain ⟨a3, a4⟩ := bd a' s ha' h' hs hs1
    rcases rect1 a' b' b ha' h' hb' hb (by linarith) with h5 | h5
    · right; right; right
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · right; right; left
      constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem sq_triangle (c s a1 b1 a2 b2 a3 b3 p q r : ℝ) (h1 : c^2+s^2=1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : p+q+r=1) (ha : p*a1+q*a2+r*a3=0) (hb : p*b1+q*b2+r*b3=0) (d1 : (a1-a2)^2+(b1-b2)^2 ≤ 1) (d2 : (a1-a3)^2+(b1-b3)^2 ≤ 1) (d3 : (a2-a3)^2+(b2-b3)^2 ≤ 1) : (|a1*c+b1*s| ≤ 1/2 ∧ |b1*c-a1*s| ≤ 1/2) ∨ (|a2*c+b2*s| ≤ 1/2 ∧ |b2*c-a2*s| ≤ 1/2) ∨ (|a3*c+b3*s| ≤ 1/2 ∧ |b3*c-a3*s| ≤ 1/2) := by
  have pos : ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → p*u+q*v+r*w = 0 → False := by
    intro u v w hu hv hw h
    have e1 := mul_nonneg hp hu.le
    have e2 := mul_nonneg hq hv.le
    have e3 := mul_nonneg hr hw.le
    have p0 : p = 0 := by
      have : p*u = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    have q0 : q = 0 := by
      have : q*v = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    have r0 : r = 0 := by
      have : r*w = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    linarith
  have D : ∀ a b a' b' : ℝ, (a-a')^2+(b-b')^2 ≤ 1 →
      (-1 ≤ (a*c+b*s)-(a'*c+b'*s) ∧ (a*c+b*s)-(a'*c+b'*s) ≤ 1) ∧
      (-1 ≤ (b*c-a*s)-(b'*c-a'*s) ∧ (b*c-a*s)-(b'*c-a'*s) ≤ 1) := by
    intro a b a' b' h
    have e : ((a*c+b*s)-(a'*c+b'*s))^2 + ((b*c-a*s)-(b'*c-a'*s))^2 = (a-a')^2+(b-b')^2 := by
      linear_combination ((a-a')^2+(b-b')^2)*h1
    have n1 := sq_nonneg ((a*c+b*s)-(a'*c+b'*s))
    have n2 := sq_nonneg ((b*c-a*s)-(b'*c-a'*s))
    exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by linarith) (by norm_num)),
      abs_le.mp (abs_le_of_sq_le_sq (by linarith) (by norm_num))⟩
  have hX : p*(a1*c+b1*s)+q*(a2*c+b2*s)+r*(a3*c+b3*s) = 0 := by
    linear_combination c*ha+s*hb
  have hY : p*(b1*c-a1*s)+q*(b2*c-a2*s)+r*(b3*c-a3*s) = 0 := by
    linear_combination c*hb-s*ha
  have D1 := D _ _ _ _ d1
  have D2 := D _ _ _ _ d2
  have D3 := D _ _ _ _ d3
  clear D d1 d2 d3 ha hb h1
  generalize a1*c+b1*s = X1 at *
  generalize a2*c+b2*s = X2 at *
  generalize a3*c+b3*s = X3 at *
  generalize b1*c-a1*s = Y1 at *
  generalize b2*c-a2*s = Y2 at *
  generalize b3*c-a3*s = Y3 at *
  have pos2 : ∀ α β : ℝ, 0 < α*X1+β*Y1 → 0 < α*X2+β*Y2 → 0 < α*X3+β*Y3 → False := by
    intro α β h1 h2 h3
    exact pos _ _ _ h1 h2 h3 (by linear_combination α*hX+β*hY)
  clear pos hX hY hp hq hr hs
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := D1
  obtain ⟨⟨x3, x4⟩, y3, y4⟩ := D2
  obtain ⟨⟨x5, x6⟩, y5, y6⟩ := D3
  have side : ∀ X Y : ℝ, ¬(|X| ≤ 1/2 ∧ |Y| ≤ 1/2) →
      (X < -(1/2) ∨ 1/2 < X) ∨ (Y < -(1/2) ∨ 1/2 < Y) := by
    intro X Y h
    by_contra hc
    push Not at hc
    exact h ⟨abs_le.mpr hc.1, abs_le.mpr hc.2⟩
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have m1 := side _ _ n1
  have m2 := side _ _ n2
  have m3 := side _ _ n3
  clear side n1 n2 n3
  rcases m1 with (m1 | m1) | (m1 | m1) <;> rcases m2 with (m2 | m2) | (m2 | m2) <;>
    rcases m3 with (m3 | m3) | (m3 | m3) <;>
    first
    | linarith
    | exact pos2 1 0 (by linarith) (by linarith) (by linarith)
    | exact pos2 (-1) 0 (by linarith) (by linarith) (by linarith)
    | exact pos2 0 1 (by linarith) (by linarith) (by linarith)
    | exact pos2 0 (-1) (by linarith) (by linarith) (by linarith)
    | exact pos2 1 1 (by linarith) (by linarith) (by linarith)
    | exact pos2 1 (-1) (by linarith) (by linarith) (by linarith)
    | exact pos2 (-1) 1 (by linarith) (by linarith) (by linarith)
    | exact pos2 (-1) (-1) (by linarith) (by linarith) (by linarith)

theorem sq_quadrant (c s x y : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (h1 : c^2+s^2=1) (hx : (c+s)/2 ≤ x) (hx' : x ≤ 2) (hy : (c+s)/2 ≤ y) (hy' : y ≤ 2) : (|(1-x)*c+(1-y)*s| ≤ 1/2 ∧ |(1-y)*c-(1-x)*s| ≤ 1/2) ∨ (|(8/5-x)*c+(1-y)*s| ≤ 1/2 ∧ |(1-y)*c-(8/5-x)*s| ≤ 1/2) ∨ (|(12/5-x)*c+(1-y)*s| ≤ 1/2 ∧ |(1-y)*c-(12/5-x)*s| ≤ 1/2) ∨ (|(1-x)*c+(9/5-y)*s| ≤ 1/2 ∧ |(9/5-y)*c-(1-x)*s| ≤ 1/2) ∨ (|(2-x)*c+(9/5-y)*s| ≤ 1/2 ∧ |(9/5-y)*c-(2-x)*s| ≤ 1/2) ∨ (|(1-x)*c+(11/5-y)*s| ≤ 1/2 ∧ |(11/5-y)*c-(1-x)*s| ≤ 1/2) ∨ (|(2-x)*c+(11/5-y)*s| ≤ 1/2 ∧ |(11/5-y)*c-(2-x)*s| ≤ 1/2) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → Prop, ∀ a b, (|a*c+b*s| ≤ 1/2 ∧ |b*c-a*s| ≤ 1/2) ↔ H a b :=
    ⟨fun a b => (|a*c+b*s| ≤ 1/2 ∧ |b*c-a*s| ≤ 1/2), fun a b => Iff.rfl⟩
  have band : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 4/5 → 0 ≤ d → d ≤ 1-(c+s)/2 → H (-a) d ∨ H b d := by
    intro a b d h2 h3 h4 h5 h6
    have h := sq_band c s a b d hc hs h1 h2 h3 h4 h5 h6
    rwa [hH, hH] at h
  have band' : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 4/5 → 0 ≤ d → d ≤ 1-(c+s)/2 → H d (-a) ∨ H d b := by
    intro a b d h2 h3 h4 h5 h6
    have h := sq_band s c a b d hs hc (by linarith) h2 h3 h4 h5 (by linarith)
    rw [← hH, ← hH]
    rcases h with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [add_comm]; exact h7
      · rw [abs_sub_comm]; exact h8
    · right
      refine ⟨?_, ?_⟩
      · rw [add_comm]; exact h7
      · rw [abs_sub_comm]; exact h8
  have tri : ∀ a1 b1 a2 b2 a3 b3 p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p+q+r=1 → p*a1+q*a2+r*a3=0 → p*b1+q*b2+r*b3=0 → (a1-a2)^2+(b1-b2)^2 ≤ 1 → (a1-a3)^2+(b1-b3)^2 ≤ 1 → (a2-a3)^2+(b2-b3)^2 ≤ 1 → H a1 b1 ∨ H a2 b2 ∨ H a3 b3 := by
    intro a1 b1 a2 b2 a3 b3 p q r g1 g2 g3 g4 g5 g6 g7 g8 g9
    have h := sq_triangle c s a1 b1 a2 b2 a3 b3 p q r h1 g1 g2 g3 g4 g5 g6 g7 g8 g9
    rwa [hH, hH, hH] at h
  have corner : 0 ≤ 1-x → 0 ≤ 1-y → H (1-x) (1-y) := by
    intro h2 h3
    rw [← hH]
    exact sq_corner c s (1-x) (1-y) hc hs h1 h2 h3 (by linarith) (by linarith)
  have rect : ∀ a a' b b' : ℝ, 0 ≤ a → 0 ≤ a' → a+a'=1 → 0 ≤ b → 0 ≤ b' → b+b' ≤ 2/5 → H (-a) (-b) ∨ H (-a) b' ∨ H a' (-b) ∨ H a' b' := by
    intro a a' b b' g1 g2 g3 g4 g5 g6
    have h := sq_rect c s a a' b b' hc hs h1 g1 g2 g3 g4 g5 g6
    rwa [hH, hH, hH, hH] at h
  simp only [hH]
  rcases le_total x 1 with hx1 | hx1
  · rcases le_total y 1 with hy1 | hy1
    · exact Or.inl (corner (by linarith) (by linarith))
    · rcases le_total y (9/5) with hy2 | hy2
      · have h := band' (y-1) (9/5-y) (1-x) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [neg_sub] at h
        tauto
      · have h := band' (y-9/5) (11/5-y) (1-x) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [neg_sub] at h
        tauto
  · rcases le_total y 1 with hy1 | hy1
    · rcases le_total x (8/5) with hx2 | hx2
      · have h := band (x-1) (8/5-x) (1-y) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [neg_sub] at h
        tauto
      · have h := band (x-8/5) (12/5-x) (1-y) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rw [neg_sub] at h
        tauto
    · rcases le_total y (9/5) with hy2 | hy2
      · obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (y-1)*(5/4) := ⟨_, rfl⟩
        have hyv : y = 1 + 4/5*v := by linarith
        have hv0 : 0 ≤ v := by linarith
        have hv1 : v ≤ 1 := by linarith
        rcases le_total x (8/5-3/5*v) with hx2 | hx2
        · have h := tri (1-x) (1-y) (8/5-x) (1-y) (1-x) (9/5-y) (1-(x-1)*(5/3)-v) ((x-1)*(5/3)) v
            (by linarith) (by linarith) hv0 (by ring) (by ring) (by rw [hyv]; ring)
            (by ring_nf; norm_num) (by ring_nf; norm_num) (by ring_nf; norm_num)
          tauto
        · rcases le_total x (8/5+2/5*v) with hx3 | hx3
          · have h := tri (8/5-x) (1-y) (1-x) (9/5-y) (2-x) (9/5-y) (1-v) (2*v+8/5*(1-v)-x) (x-8/5*(1-v)-v)
              (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by rw [hyv]; ring)
              (by ring_nf; norm_num) (by ring_nf; norm_num) (by ring_nf; norm_num)
            tauto
          · have h := tri (8/5-x) (1-y) (12/5-x) (1-y) (2-x) (9/5-y) ((12/5*(1-v)+2*v-x)*(5/4)) ((x-2*v-8/5*(1-v))*(5/4)) v
              (by linarith) (by linarith) hv0 (by ring) (by ring) (by rw [hyv]; ring)
              (by ring_nf; norm_num) (by ring_nf; norm_num) (by ring_nf; norm_num)
            tauto
      · have h := rect (x-1) (2-x) (y-9/5) (11/5-y) (by linarith) (by linarith) (by ring) (by linarith) (by linarith) (by linarith)
        rw [neg_sub, neg_sub] at h
        tauto

theorem unavoidable_points : ∃ P : Fin 14 → ℝ × ℝ, ∀ c s x y : ℝ, c^2+s^2=1 → (|c|+|s|)/2 ≤ x → (|c|+|s|)/2 ≤ 4-x → (|c|+|s|)/2 ≤ y → (|c|+|s|)/2 ≤ 4-y → ∃ i, |((P i).1-x)*c+((P i).2-y)*s| ≤ 1/2 ∧ |((P i).2-y)*c-((P i).1-x)*s| ≤ 1/2 := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → ℝ → ℝ → Prop, ∀ c s a b : ℝ,
      H c s a b ↔ (|a*c+b*s| ≤ 1/2 ∧ |b*c-a*s| ≤ 1/2) :=
    ⟨fun c s a b => (|a*c+b*s| ≤ 1/2 ∧ |b*c-a*s| ≤ 1/2), fun _ _ _ _ => Iff.rfl⟩
  have r1 : ∀ c s a b : ℝ, H (-s) c a b → H c s a b := by
    intro c s a b h
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have r2 : ∀ c s a b : ℝ, H s (-c) a b → H c s a b := by
    intro c s a b h
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have r3 : ∀ c s a b : ℝ, H (-c) (-s) a b → H c s a b := by
    intro c s a b h
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have fx : ∀ c s a a' b : ℝ, a' = -a → H c (-s) a' b → H c s a b := by
    intro c s a a' b e h
    subst e
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have fy : ∀ c s a b b' : ℝ, b' = -b → H c (-s) a b' → H c s a b := by
    intro c s a b b' e h
    subst e
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have fxy : ∀ c s a a' b b' : ℝ, a' = -a → b' = -b → H c s a' b' → H c s a b := by
    intro c s a a' b b' e e' h
    subst e
    subst e'
    rw [hH, abs_le, abs_le] at *
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have base : ∀ c s x y : ℝ, 0 ≤ c → 0 ≤ s → c^2+s^2=1 → (c+s)/2 ≤ x → x ≤ 2 →
      (c+s)/2 ≤ y → y ≤ 2 →
      H c s (1-x) (1-y) ∨ H c s (8/5-x) (1-y) ∨ H c s (12/5-x) (1-y) ∨
      H c s (1-x) (9/5-y) ∨ H c s (2-x) (9/5-y) ∨ H c s (1-x) (11/5-y) ∨
      H c s (2-x) (11/5-y) := by
    intro c s x y hc hs h1 hx hx' hy hy'
    simp only [hH]
    exact sq_quadrant c s x y hc hs h1 hx hx' hy hy'
  have key : ∀ c s x y : ℝ, c^2+s^2=1 → (|c|+|s|)/2 ≤ x → x ≤ 2 →
      (|c|+|s|)/2 ≤ y → y ≤ 2 →
      H c s (1-x) (1-y) ∨ H c s (8/5-x) (1-y) ∨ H c s (12/5-x) (1-y) ∨
      H c s (1-x) (9/5-y) ∨ H c s (2-x) (9/5-y) ∨ H c s (1-x) (11/5-y) ∨
      H c s (2-x) (11/5-y) := by
    intro c s x y h1 hx hx' hy hy'
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hc, abs_of_nonneg hs] at hx hy
      exact base c s x y hc hs h1 hx hx' hy hy'
    · rw [abs_of_nonneg hc, abs_of_nonpos hs] at hx hy
      have h := base (-s) c x y (by linarith) hc (by linarith [neg_sq s]) (by linarith) hx'
        (by linarith) hy'
      exact h.imp (r1 _ _ _ _) (Or.imp (r1 _ _ _ _) (Or.imp (r1 _ _ _ _)
        (Or.imp (r1 _ _ _ _) (Or.imp (r1 _ _ _ _) (Or.imp (r1 _ _ _ _) (r1 _ _ _ _))))))
    · rw [abs_of_nonpos hc, abs_of_nonneg hs] at hx hy
      have h := base s (-c) x y hs (by linarith) (by linarith [neg_sq c]) (by linarith) hx'
        (by linarith) hy'
      exact h.imp (r2 _ _ _ _) (Or.imp (r2 _ _ _ _) (Or.imp (r2 _ _ _ _)
        (Or.imp (r2 _ _ _ _) (Or.imp (r2 _ _ _ _) (Or.imp (r2 _ _ _ _) (r2 _ _ _ _))))))
    · rw [abs_of_nonpos hc, abs_of_nonpos hs] at hx hy
      have h := base (-c) (-s) x y (by linarith) (by linarith)
        (by linarith [neg_sq c, neg_sq s]) (by linarith) hx' (by linarith) hy'
      exact h.imp (r3 _ _ _ _) (Or.imp (r3 _ _ _ _) (Or.imp (r3 _ _ _ _)
        (Or.imp (r3 _ _ _ _) (Or.imp (r3 _ _ _ _) (Or.imp (r3 _ _ _ _) (r3 _ _ _ _))))))
  obtain ⟨P, hP⟩ : ∃ P : Fin 14 → ℝ × ℝ, P = ![(1,1),(8/5,1),(12/5,1),(3,1),(1,9/5),(2,9/5),
      (3,9/5),(1,11/5),(2,11/5),(3,11/5),(1,3),(8/5,3),(12/5,3),(3,3)] := ⟨_, rfl⟩
  refine ⟨P, ?_⟩
  intro c s x y h1 hx hx' hy hy'
  have K : ∀ (i : Fin 14) (p q : ℝ), P i = (p, q) → H c s (p-x) (q-y) →
      ∃ i, |((P i).1-x)*c+((P i).2-y)*s| ≤ 1/2 ∧ |((P i).2-y)*c-((P i).1-x)*s| ≤ 1/2 := by
    intro i p q e h
    refine ⟨i, ?_⟩
    rw [e]
    exact (hH _ _ _ _).1 h
  have h1' : c^2+(-s)^2=1 := by rw [neg_sq]; exact h1
  rcases le_total x 2 with x2 | x2 <;> rcases le_total y 2 with y2 | y2
  · rcases key c s x y h1 hx x2 hy y2 with h | h | h | h | h | h | h
    · exact K 0 1 1 (by rw [hP]; rfl) h
    · exact K 1 (8/5) 1 (by rw [hP]; rfl) h
    · exact K 2 (12/5) 1 (by rw [hP]; rfl) h
    · exact K 4 1 (9/5) (by rw [hP]; rfl) h
    · exact K 5 2 (9/5) (by rw [hP]; rfl) h
    · exact K 7 1 (11/5) (by rw [hP]; rfl) h
    · exact K 8 2 (11/5) (by rw [hP]; rfl) h
  · rcases key c (-s) x (4-y) h1' (by rw [abs_neg]; exact hx) x2 (by rw [abs_neg]; exact hy')
      (by linarith) with h | h | h | h | h | h | h
    · exact K 10 1 3 (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 11 (8/5) 3 (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 12 (12/5) 3 (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 7 1 (11/5) (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 8 2 (11/5) (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 4 1 (9/5) (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
    · exact K 5 2 (9/5) (by rw [hP]; rfl) (fy _ _ _ _ _ (by ring) h)
  · rcases key c (-s) (4-x) y h1' (by rw [abs_neg]; exact hx') (by linarith)
      (by rw [abs_neg]; exact hy) y2 with h | h | h | h | h | h | h
    · exact K 3 3 1 (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 2 (12/5) 1 (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 1 (8/5) 1 (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 6 3 (9/5) (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 5 2 (9/5) (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 9 3 (11/5) (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
    · exact K 8 2 (11/5) (by rw [hP]; rfl) (fx _ _ _ _ _ (by ring) h)
  · rcases key c s (4-x) (4-y) h1 hx' (by linarith) hy' (by linarith)
      with h | h | h | h | h | h | h
    · exact K 13 3 3 (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 12 (12/5) 3 (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 11 (8/5) 3 (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 9 3 (11/5) (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 8 2 (11/5) (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 6 3 (9/5) (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)
    · exact K 5 2 (9/5) (by rw [hP]; rfl) (fxy _ _ _ _ _ _ (by ring) (by ring) h)

theorem fifteen_squares_lower_bound (t : ℝ) (c : Fin 15 → ℝ × ℝ) (θ : Fin 15 → ℝ)
    (h : IsUnitSquarePacking 15 t c θ) : 4 ≤ t := by
  obtain ⟨P, full⟩ := unavoidable_points
  by_contra hlt
  push Not at hlt
  obtain ⟨hsub, hdis⟩ := h
  have ins : ∀ i, (|Real.cos (θ i)|+|Real.sin (θ i)|)/2 ≤ (c i).1 ∧
      (|Real.cos (θ i)|+|Real.sin (θ i)|)/2 ≤ t-(c i).1 ∧
      (|Real.cos (θ i)|+|Real.sin (θ i)|)/2 ≤ (c i).2 ∧
      (|Real.cos (θ i)|+|Real.sin (θ i)|)/2 ≤ t-(c i).2 := by
    intro i
    have hm : ∀ p q : ℝ, -(1/2) ≤ p → p ≤ 1/2 → -(1/2) ≤ q → q ≤ 1/2 →
        (0 ≤ (c i).1 + (p * Real.cos (θ i) - q * Real.sin (θ i)) ∧
          (c i).1 + (p * Real.cos (θ i) - q * Real.sin (θ i)) ≤ t) ∧
        (0 ≤ (c i).2 + (p * Real.sin (θ i) + q * Real.cos (θ i)) ∧
          (c i).2 + (p * Real.sin (θ i) + q * Real.cos (θ i)) ≤ t) := by
      intro p q h1 h2 h3 h4
      exact hsub i ⟨(p, q), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hm (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hm (1/2) (-(1/2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hm (-(1/2)) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hm (-(1/2)) (-(1/2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases abs_cases (Real.cos (θ i)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases (Real.sin (θ i)) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have ht : 0 < t := by
    obtain ⟨a1, a2, -, -⟩ := ins 0
    by_contra h0
    have u1 := abs_nonneg (Real.cos (θ 0))
    have u2 := abs_nonneg (Real.sin (θ 0))
    have v1 : Real.cos (θ 0) = 0 := abs_eq_zero.1 (by linarith)
    have v2 : Real.sin (θ 0) = 0 := abs_eq_zero.1 (by linarith)
    have := Real.sin_sq_add_cos_sq (θ 0)
    rw [v1, v2] at this
    norm_num at this
  obtain ⟨k, hk⟩ : ∃ k, k = t/4 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; linarith
  have k1 : k < 1 := by rw [hk]; linarith
  have scale : ∀ w z : ℝ, 0 ≤ w → w ≤ z → w ≤ z/k := by
    intro w z hw hz
    rw [le_div_iff₀ k0]
    nlinarith
  have main : ∀ i, ∃ j, (k*(P j).1, k*(P j).2) ∈ interior (unitSquare (c i) (θ i)) := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := ins i
    have w0 : 0 ≤ (|Real.cos (θ i)|+|Real.sin (θ i)|)/2 := by positivity
    have g : ∀ z, 4 - z/k = (t-z)/k := by
      intro z
      have : t = 4*k := by rw [hk]; ring
      rw [this, sub_div, mul_div_assoc, div_self k0.ne', mul_one]
    obtain ⟨j, hj⟩ := full (Real.cos (θ i)) (Real.sin (θ i)) ((c i).1/k) ((c i).2/k)
      (Real.cos_sq_add_sin_sq _) (scale _ _ w0 a1) (by rw [g]; exact scale _ _ w0 a2)
      (scale _ _ w0 a3) (by rw [g]; exact scale _ _ w0 a4)
    refine ⟨j, ?_⟩
    have o1 : IsOpen {q : ℝ × ℝ |
        |(q.1-(c i).1)*Real.cos (θ i)+(q.2-(c i).2)*Real.sin (θ i)| < 1/2} :=
      isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {q : ℝ × ℝ |
        |(q.2-(c i).2)*Real.cos (θ i)-(q.1-(c i).1)*Real.sin (θ i)| < 1/2} :=
      isOpen_lt (by fun_prop) continuous_const
    rw [mem_interior]
    refine ⟨{q : ℝ × ℝ | |(q.1-(c i).1)*Real.cos (θ i)+(q.2-(c i).2)*Real.sin (θ i)| < 1/2 ∧
      |(q.2-(c i).2)*Real.cos (θ i)-(q.1-(c i).1)*Real.sin (θ i)| < 1/2}, ?_, ?_, ?_⟩
    · rintro q ⟨h1, h2⟩
      rw [abs_lt] at h1 h2
      have hu := Real.sin_sq_add_cos_sq (θ i)
      refine ⟨((q.1-(c i).1)*Real.cos (θ i)+(q.2-(c i).2)*Real.sin (θ i),
        (q.2-(c i).2)*Real.cos (θ i)-(q.1-(c i).1)*Real.sin (θ i)),
        ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩, ?_⟩
      apply Prod.ext
      · simp only
        linear_combination (q.1-(c i).1)*hu
      · simp only
        linear_combination (q.2-(c i).2)*hu
    · exact o1.inter o2
    · have e1 : ∀ z w : ℝ, k*z-w = k*(z-w/k) := by
        intro z w
        rw [mul_sub, mul_div_cancel₀ _ k0.ne']
      constructor
      · show |(k*(P j).1-(c i).1)*Real.cos (θ i)+(k*(P j).2-(c i).2)*Real.sin (θ i)| < 1/2
        rw [e1, e1, mul_assoc, mul_assoc, ← mul_add, abs_mul, abs_of_pos k0]
        nlinarith [hj.1]
      · show |(k*(P j).2-(c i).2)*Real.cos (θ i)-(k*(P j).1-(c i).1)*Real.sin (θ i)| < 1/2
        rw [e1, e1, mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_pos k0]
        nlinarith [hj.2]
  choose f hf using main
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h2 := hf j
  rw [← he] at h2
  exact Set.disjoint_left.1 (hdis i j hij) (hf i) h2
