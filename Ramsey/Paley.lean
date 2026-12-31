import Mathlib

/-!
# Partial results on R(6,6) > 102

`paley99_not_induced`: a graph on 102 vertices with no 6-clique and no independent 6-set cannot contain
Paley(101) with the vertices 0 and 1 removed as an induced subgraph.
`paley99_any_two` extends this to any two removed vertices. This does not decide whether such a graph exists.

The adjacency `(a - b) ^ 50 = 1` in `Fin 101` says that `a - b` is a nonzero square mod 101.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Ramsey

/-- If the `noK` check fails, there is a `k`-element pairwise `r`-related sublist. -/
theorem noK_complete (r : ℕ → ℕ → Bool) (k : ℕ) : ∀ (l : List ℕ), (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) k : List ℕ → Bool) l = false → ∃ t : List ℕ, t.Sublist l ∧ t.Pairwise (fun a b => r a b = true) ∧ t.length = k := by
  induction k with
  | zero => intro l _; exact ⟨[], List.nil_sublist _, List.Pairwise.nil, rfl⟩
  | succ k ih =>
    intro l
    induction l with
    | nil => intro h; exact absurd h (by simp)
    | cons x xs ihl =>
      intro h
      have h' := (Bool.and_eq_false_iff).mp h
      rcases h' with h1 | h2
      · obtain ⟨t, ht, hp, hl⟩ := ih _ h1
        refine ⟨x :: t, (ht.trans List.filter_sublist).cons_cons x, List.pairwise_cons.2 ⟨?_, hp⟩, by simp [hl]⟩
        intro a ha
        exact (List.mem_filter.1 (ht.subset ha)).2
      · obtain ⟨t, ht, hp, hl⟩ := ihl h2
        exact ⟨t, ht.cons x, hp, hl⟩

/-- Soundness of DPLL-style tree checker: certificate (branch variable list) refutes any 2-colouring s with no red K5 inside s / no blue K5 outside s -/
theorem tree_sound (R B : ℕ → ℕ → Bool) (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => R a b = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => B a b = true) → (∀ x ∈ t, ¬ s x) → False)
    (chk : (ℕ → ℕ → Bool) → List ℕ → Bool)
    (hchk : ∀ r l, chk r l = false → ∃ t : List ℕ, t.Sublist l ∧ t.Pairwise (fun a b => r a b = true) ∧ t.length = 4)
    (n : ℕ) : ∀ (I O c c' : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif chk R (I.filter (R v)) then ih (v :: I) O c else some c).bind (fun c' => bif chk B (O.filter (B v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) I O c = some c' → (∀ x ∈ I, s x) → (∀ x ∈ O, ¬ s x) → False := by
  induction n with
  | zero => intro I O c c' h; exact absurd h (by simp)
  | succ n ih =>
    intro I O c c' h hI hO
    cases c with
    | nil => exact absurd h (by simp)
    | cons v c =>
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      by_cases hv : s v
      · cases hc : chk R (I.filter (R v)) with
        | true =>
          rw [hc] at h1
          exact ih (v :: I) O c d h1 (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [hv, hI x hx]) hO
        | false =>
          obtain ⟨t, ht, hp, hl⟩ := hchk _ _ hc
          refine hR (v :: t) (by simp [hl]) (List.pairwise_cons.2 ⟨fun a ha => (List.mem_filter.1 (ht.subset ha)).2, hp⟩) ?_
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [hv, hI x (List.mem_filter.1 (ht.subset hx)).1]
      · cases hc : chk B (O.filter (B v)) with
        | true =>
          simp only [hc] at h2
          exact ih I (v :: O) d c' h2 hI (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [hv, hO x hx])
        | false =>
          obtain ⟨t, ht, hp, hl⟩ := hchk _ _ hc
          refine hB (v :: t) (by simp [hl]) (List.pairwise_cons.2 ⟨fun a ha => (List.mem_filter.1 (ht.subset ha)).2, hp⟩) ?_
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [hv, hO x (List.mem_filter.1 (ht.subset hx)).1]

/-- The same certificate check, with fuel and certificate hidden behind `∃` so the elaborator never evaluates it -/
theorem tree_ex : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101)) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101)) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => !Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => !Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [] [] c = some [] := ⟨101, [0,1,6,71,22,77,85,88,37,50,70,95,49,14,5,22,25,82,85,10,32,75,97,81,88,19,92,37,23,20,25,37,85,88,22,35,78,100,65,55,99,23,22,37,77,88,49,29,48,85,62,94,54,8,12,31,64,37,85,87,55,45,89,82,77,17,96,31,71,82,97,23,42,79,100,14,46,48,75,81,23,82,85,97,25,34,5,38,48,50,98,4,58,21,22,37,85,97,10,11,30,34,88,24,33,69,78,47,48,9,13,56,24,80,37,71,100,4,76,44,57,89,67,16,65,95,45,92,52,78,78,95,33,54,3,16,12,10,15,55,57,89,2,25,39,45,20,8,58,70,78,20,82,92,45,47,72,55,69,59,8,61,9,13,89,93,56,97,8,46,32,46,77,23,32,46,52,68,51,77,5,25,14,79,23,78,85,96,30,34,50,9,59,35,52,68,72,51,91,32,52,56,65,9,43,7,51,69,35,68,72,49,16,4,68,47,23,25,84,92,33,52,57,82,31,58,49,25,82,85,92,23,32,53,100,29,75,36,81,23,25,82,85,13,67,92,97,17,56,83,91,37,21,23,82,84,31,95,50,74,8,9,39,88,58,92,3,30,100,13,81,9,56,58,8,29,36,19,22,30,37,56,58,70,76,95,5,21,24,81,84,9,31,74,96,80,14,87,18,91,6,36,22,80,24,81,84,96,2,39,6,86,22,20,53,21,84,96,29,69,58,9,13,25,80,88,40,53,54,73,33,59,11,27,41,60,8,47,74,36,40,56,60,61,36,39,65,77,41,10,24,19,43,52,56,68,95,97,28,29,6,53,20,23,49,64,33,36,5,64,6,95,97,38,44,57,63,11,54,67,90,76,91,16,30,36,49,36,100,5,13,20,23,31,55,64,80,87,95,12,33,14,5,13,20,23,31,55,64,80,30,87,12,52,56,97,6,49,49,6,13,24,54,59,63,79,96,17,81,40,16,76,42,11,41,60,17,45,61,40,41,33,54,70,87,54,45,70,21,23,49,76,16,30,61,94,78,84,47,58,11,30,63,67,11,16,30,63,7,79,12,16,61,94,7,36,70,80,30,95,17,2,3,8,73,24,79,87,90,39,52,72,97,86,51,89,48,39,22,25,33,84,7,24,27,84,87,12,99,34,90,10,41,46,66,47,62,18,34,35,55,100,91,59,51,98,99,19,22,79,82,7,29,72,94,23,83,16,85,67,73,67,22,73,81,84,12,33,91,55,10,26,40,59,7,46,73,35,83,50,59,7,34,36,46,74,75,80,97,15,48,69,91,11,85,100,18,61,74,97,15,35,48,91,11,39,61,57,12,26,35,48,91,12,27,39,71,78,18,86,72,1,39,49,67,41,99,22,4,63,95,12,36,45,61,66,32,1,49,41,37,63,65,5,10,75,92,97,51,56,75,76,26,81,52,70,39,22,70,82,66,99,82,21,80,67,73,89,15,98,90,93,94,73,74,98,89,94,24,70,72,98,9,26,31,32,10,13,11,35,44,60,15,72,30,65,29,38,51,60,8,15,47,81,74,11,60,15,6,24,35,79,17,50,81,97,27,73,75,44,53,66,75,23,30,89,96,41,62,57,74,10,69,10,53,62,75,4,32,66,98,89,95,29,53,62,66,8,10,49,83,69,50,26,20,56,12,34,48,28,3,11,29,64,18,86,1,37,32,35,43,70,57,3,35,43,70,1,17,81,46,55,69,91,60,68,100,18,1,17,59,55,3,35,64,92,1,53,10,50,40,63,83,64,92,53,46,90,94,43,9,18,26,77,85,11,93,16,92,17,37,16,21,41,74,99,20,4,50,78,90,40,15,16,39,9,13,30,77,8,51,88,55,3,64,92,30,18,89,7,66,13,77,33,29,32,89,83,90,3,55,91,61,42,37,48,55,66,40,7,94,9,96,3,18,11,44,69,74,93,20,22,60,75,68,46,63,69,93,50,68,10,53,76,95,96,100,3,15,18,75,41,62,63,93,46,57,84,99,28,49,92,96,41,10,40,46,16,24,27,62,69,74,73,9,77,90,63,53,44,53,74,75,98,58,69,96,7,23,87,50,69,74,75,44,55,70,99,29,9,97,44,50,63,69,20,49,64,93,61,75,38,83,74,46,44,53,69,75,39,74,89,100,98,28], by decide +kernel⟩

/-- five list elements pairwise adjacent and all adjacent to w give a 6-clique -/
theorem cone_clique (n : ℕ) (G : SimpleGraph (Fin n)) (φ : ℕ → Fin n) (w : Fin n) (t : List ℕ) (hl : t.length = 5) (hp : t.Pairwise (fun a b => G.Adj (φ a) (φ b))) (hw : ∀ x ∈ t, G.Adj (φ x) w) : ¬ G.CliqueFree 6 := by
  intro h
  have hP : (w :: t.map φ).Pairwise G.Adj := by
    rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, hp⟩
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (hw x hx).symm
  have hnd : (w :: t.map φ).Nodup := hP.imp (fun h => h.ne)
  refine h (w :: t.map φ).toFinset ?_
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, by rw [List.toFinset_card_of_nodup hnd]; simp [hl]⟩
  intro a ha b hb hab
  have ha' : a ∈ w :: t.map φ := by simpa using ha
  have hb' : b ∈ w :: t.map φ := by simpa using hb
  clear ha hb hnd hw hp h
  generalize w :: t.map φ = l at *
  induction hP with
  | nil => simp at ha'
  | cons h1 _ ih =>
    rcases List.mem_cons.1 ha' with e | ha'
    · rcases List.mem_cons.1 hb' with e' | hb'
      · exact absurd (e.trans e'.symm) hab
      · rw [e]; exact h1 _ hb'
    · rcases List.mem_cons.1 hb' with e' | hb'
      · rw [e']; exact (h1 _ ha').symm
      · exact ih ha' hb'

/-- Obstruction: no 102-vertex graph whose first 101 vertices induce Paley(101) is a (6,6)-Ramsey graph. -/
theorem paley101_no_extension (G : SimpleGraph (Fin 102)) (hG : ∀ a b : Fin 101, G.Adj a.castSucc b.castSucc ↔ (a - b) ^ 50 = 1) : ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6) := by
  rintro ⟨h1, h2⟩
  rw [← SimpleGraph.cliqueFree_compl] at h2
  have key : ∀ a b : Fin 101, Nat.testBit 1550432784880709368503235994226 (((a : ℕ) + 101 - (b : ℕ)) % 101) = decide ((a - b) ^ 50 = 1) := by decide +kernel
  let φ : ℕ → Fin 102 := fun x => Fin.castSucc (⟨x % 101, Nat.mod_lt _ (by norm_num)⟩ : Fin 101)
  have key2 : ∀ a b : ℕ, Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) = true ↔ G.Adj (φ a) (φ b) := by
    intro a b
    have k := key ⟨a % 101, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 101, Nat.mod_lt _ (by norm_num)⟩
    have e : (a + 101 - b % 101) % 101 = (a % 101 + 101 - b % 101) % 101 := by omega
    rw [e]
    simp only [φ]
    rw [hG]
    rw [k, decide_eq_true_iff]
  obtain ⟨n, c, h⟩ := tree_ex
  refine tree_sound (fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101)) (fun a b => !Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) (fun x => G.Adj (φ x) (Fin.last 101)) ?_ ?_ (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun r l h => noK_complete r 4 l h) n [] [] c [] h (by simp) (by simp)
  · intro t hl hp hw
    exact cone_clique 102 G φ (Fin.last 101) t hl (hp.imp (fun {a b} h => (key2 a b).1 h)) hw h1
  · intro t hl hp hw
    refine cone_clique 102 Gᶜ φ (Fin.last 101) t hl (hp.imp (fun {a b} h => ?_)) (fun x hx => ?_) h2
    · rw [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
      rw [SimpleGraph.compl_adj]
      refine ⟨fun e => h.2 ?_, fun e => ?_⟩
      · have := congrArg Fin.val e
        simpa [φ] using this
      · rw [(key2 a b).2 e] at h
        exact absurd h.1 (by simp)
    · rw [SimpleGraph.compl_adj]
      exact ⟨(Fin.castSucc_lt_last _).ne, hw x hx⟩

/-- No (6,6)-Ramsey graph on 102 vertices contains Paley(101) as an induced subgraph, in any vertex position. -/
theorem paley101_not_induced (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102) (hf : Function.Injective f) (hG : ∀ a b : Fin 101, G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1) : ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6) := by
  rintro ⟨h1, h2⟩
  have hw : ∃ w : Fin 102, ∀ a, f a ≠ w := by
    by_contra hcon
    have hs : Function.Surjective f := by
      intro w
      by_contra h
      exact hcon ⟨w, fun a ha => h ⟨a, ha⟩⟩
    have := Fintype.card_le_of_surjective f hs
    simp at this
  obtain ⟨w, hw⟩ := hw
  let g : Fin 102 → Fin 102 := Fin.lastCases (motive := fun _ => Fin 102) w f
  have gc : ∀ a : Fin 101, g a.castSucc = f a := fun a => Fin.lastCases_castSucc (motive := fun _ => Fin 102) a
  have gl : g (Fin.last 101) = w := Fin.lastCases_last (motive := fun _ => Fin 102)
  have hg : Function.Injective g := by
    intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => intro _; rfl
      | cast b => rw [gl, gc]; intro h; exact absurd h.symm (hw b)
    | cast a =>
      induction y using Fin.lastCases with
      | last => rw [gl, gc]; intro h; exact absurd h (hw a)
      | cast b => rw [gc, gc]; intro h; rw [hf h]
  have e1 : G.comap g ↪g G := ⟨⟨g, hg⟩, Iff.rfl⟩
  have e2 : (G.comap g)ᶜ ↪g Gᶜ := ⟨⟨g, hg⟩, by
    intro a b
    simp [SimpleGraph.compl_adj, hg.eq_iff]⟩
  refine paley101_no_extension (G.comap g) (fun a b => ?_) ⟨?_, ?_⟩
  · rw [SimpleGraph.comap_adj, gc, gc]; exact hG a b
  · exact h1.comap ⟨e1.toCopy⟩
  · rw [← SimpleGraph.cliqueFree_compl] at h2 ⊢
    exact h2.comap ⟨e2.toCopy⟩

/-- Cone lemma over Paley(101) minus vertex 0: any admissible neighbourhood omits the non-residue 2 and contains the residue 1. By scaling with squares it equals the residues. -/
theorem paley100_cone (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) = true) → (∀ x ∈ t, ¬ s x) → False) : ¬ s 2 ∧ s 1 := by
  have T1 : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) (I.filter ((fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun a b => (!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) (O.filter ((fun a b => (!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [2] [] c = some [] :=
    ⟨101, [78,82,73,24,26,87,98,36,52,58,72,8,35,56,94,83,97,53,3,23,46,59,68,33,24,58,87,98,12,26,32,90,1,45,13,11,16,99,35,45,83,1,24,26,83,98,72,86,6,18,81,61,35,26,58,87,30,60,24,45,62,84,54,7,35,79,97,22,47,53,69,47,26,83,72,56,94,8,22,27,28,44,28,44,65,98,11,22,49,61,51,8,7,79,19,97,39,98,5,36,57,81,100,15,19,20,36,6,14,40,100,50,56,22,99,35,45,47,98,7,86,21,56,94,1,98,72,7,97,55,31,59,69,77,41,42,47,53,70,90,69,25,66,38,21,9,10,31,74,14,53,55,87,9,10,31,40,46,55,15,23,87,8,35,42,65,67,9,27,36,92,5,58,16,70,94,49,16,70,40,49,92,27,49,58,6,35,45,33,79,94,72,7,47,58,73,18,55,76,100,23,12,10,15,34,40,9,16,24,64,62,66,75,71,17,25,34,50,56,20,70,81,54,73,79,19,18,38,24,32,39,83,21,42,85,5,17,43,49,24,32,35,98,70,83,89,27,86,23,24,32,39,99,87,3,6,66,11,67,89,90,98,35,83,3,90,25,73,84,99,33,66,39,87,49,89,80,16,22,33,81,84,15,21,92,40,28,44,50,75,21,30,46,52,16,51,66,77,5,28,50,75,66,21,89,1,35,70,42,43,62,86,1,8,70,99,36,42,58,67,11,43,62,38,51,60,8,15,47,81,6,11,60,15,27,90,30,75,17,50,6,11,15,93,58,60,92,69,67,80,86,15,22,66,81,7,54,63,84,3,89,30,47,22,24,66,84,56,81,26,60,58,58,15,22,81,89,49,54,45,79,12,29,76,93,6,97,57,89,11,27,81,32,58,60,98,87,54,24,58,87,90,97,98,6,33,79,18,47,60,90,51,26,70,72,23,22,70,72,8,12,88,93,6,57,89,17,30,34,88,21,46,51,70,27,45,37,100,52,30,16,70,21,25,86,27,51,11,12,17,93,12,17,93,88,71,1,8,11,94,60,93,39,25,33,84,86,23,6,56,14,32,49,96,12,53,63,65,4,17,60,85,8,40,69,1,6,26,82,4,27,60,85,8,40,81,91,26,47,63,43], by decide +kernel⟩
  have T2 : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) (I.filter ((fun a b => Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun a b => (!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) (O.filter ((fun a b => (!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [] [1] c = some [] :=
    ⟨101, [3,4,9,74,25,80,88,91,40,73,98,52,17,40,23,26,34,85,8,25,28,85,88,13,100,35,91,11,42,47,67,63,19,35,36,56,25,13,23,52,99,100,20,23,80,83,8,30,73,95,24,17,55,51,68,23,74,82,85,13,34,92,56,27,41,60,8,40,47,74,84,51,60,8,35,37,47,75,62,76,95,81,16,49,70,92,12,40,62,75,13,28,68,16,36,49,92,12,40,62,58,13,27,36,49,92,13,28,40,72,79,61,52,16,7,36,39,46,33,95,48,28,39,57,85,83,36,74,9,28,39,74,85,36,57,83,19,99,28,68,95,36,60,40,56,27,51,60,64,6,76,27,51,82,57,31,12,55,25,36,80,91,18,65,98,40,70,94,16,45,57,11,54,67,87,44,2,63,11,42,63,67,20,47,58,87,54,63,67,87,9,50,2,79,98,27,84,90,73,19,36,68,95,33,54,63,87,9,11,54,63,76,33,60,67,99,11,33,63,76,27,54,19,95,99,33,63,64,87,42,16,39,52,35,41,54,11,5,58,60,99,87,31,40,18,21,60,10,29,53,62,78,84,5,60,71,78,32,49,12,16,68,29,43,52,74,38,65,97,6,49,51,56,4,26,34,60,72,19,87,100,5,31,52,31,57,65,72,2,15,21,12,42,64,94,6,89,47,64,94,6,15,42,70,13,30,60,44,14,44,66,96,8,19,30,45,61,13,43,62,92,38,49,56,67,11,8,95,10,5,17,29,30,13,49,100,51,52,51,70,75,76,52,60,100,45,56,70,76,92,75,13,43,49,12,27,62,56,70,75,92,61,69,76,79,30,14,31,10,63,62,43,42,26,38,67,79,6,28,64,12,19,51,58,45,76,92,8,40,99,45,70,75,94,51,11,41,54,58,47,64,94,42,69,77,45,70,75,92,21,61,69,76,47,94,90,10,14], by decide +kernel⟩
  generalize 1550432784880709368503235994226 = N at *
  constructor
  · obtain ⟨n, c, T1⟩ := T1
    intro h
    exact tree_sound (fun a b => Nat.testBit N ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) (fun a b => (!Nat.testBit N ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) s hR hB (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun r l h => noK_complete r 4 l h) n [2] [] c [] T1 (by simpa using h) (by simp)
  · obtain ⟨n, c, T2⟩ := T2
    by_contra h
    exact tree_sound (fun a b => Nat.testBit N ((a + 101 - b % 101) % 101) && (a % 101 != 0 && b % 101 != 0)) (fun a b => (!Nat.testBit N ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && (a % 101 != 0 && b % 101 != 0)) s hR hB (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun r l h => noK_complete r 4 l h) n [] [1] c [] T2 (by simp) (by simpa using h)

/-- In a (6,6)-good graph, any vertex outside an induced Paley(101) minus a vertex has exactly the deleted vertex's neighbourhood there. -/
theorem paley100_cone_unique (G : SimpleGraph (Fin 102)) (h1 : G.CliqueFree 6) (h2 : G.IndepSetFree 6) (f : Fin 101 → Fin 102) (hf : ∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → f a = f b → a = b) (hG : ∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) (w : Fin 102) (hw : ∀ a : Fin 101, a ≠ 0 → f a ≠ w) : ∀ a : Fin 101, a ≠ 0 → (G.Adj (f a) w ↔ a ^ 50 = 1) := by
  have h2' := h2
  rw [← SimpleGraph.cliqueFree_compl] at h2'
  let φ : ℕ → Fin 101 := fun x => ⟨x % 101, Nat.mod_lt _ (by norm_num)⟩
  have tb : ∀ d : Fin 101, Nat.testBit 1550432784880709368503235994226 (d : ℕ) = true ↔ d ^ 50 = 1 := by decide +kernel
  have e5 : ∀ a b : ℕ, ((φ a - φ b : Fin 101) : ℕ) = (a + 101 - b % 101) % 101 := by
    intro a b
    simp only [φ, Fin.sub_def]
    omega
  have nz : ∀ a : ℕ, a % 101 ≠ 0 → φ a ≠ 0 := by
    intro a h e
    exact h (congrArg Fin.val e)
  have base : ∀ (g : Fin 101 → Fin 102), (∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → g a = g b → a = b) → (∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → (G.Adj (g a) (g b) ↔ (a - b) ^ 50 = 1)) → ∀ w : Fin 102, (∀ a, a ≠ 0 → g a ≠ w) → ¬ G.Adj (g 2) w ∧ G.Adj (g 1) w := by
    intro g gi gG w gw
    refine paley100_cone (fun x => G.Adj (g (φ x)) w) ?_ ?_
    · intro t hl hp hs
      refine cone_clique 102 G (fun x => g (φ x)) w t hl (hp.imp (fun {a b} h => ?_)) hs h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [← e5, tb] at h
      exact (gG _ _ (nz a h.2.1) (nz b h.2.2)).2 h.1
    · intro t hl hp hs
      have hz : ∀ x ∈ t, x % 101 ≠ 0 := by
        match t, hl with
        | [a, b, c, d, e], _ =>
          simp only [List.pairwise_cons, List.mem_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
          intro x hx
          have A := hp.1 b (by simp)
          have B := hp.1 c (by simp)
          have D := hp.1 d (by simp)
          have E := hp.1 e (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact A.2.1
          · exact A.2.2
          · exact B.2.2
          · exact D.2.2
          · exact E.2.2
      refine cone_clique 102 Gᶜ (fun x => g (φ x)) w t hl (hp.imp (fun {a b} h => ?_)) (fun x hx => ?_) h2'
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
        rw [← e5] at h
        have na := nz a h.2.1
        have nb := nz b h.2.2
        rw [SimpleGraph.compl_adj]
        refine ⟨fun e => h.1.2 (congrArg Fin.val (gi _ _ na nb e)), fun e => ?_⟩
        have := (tb _).2 ((gG _ _ na nb).1 e)
        rw [h.1.1] at this
        exact absurd this (by decide)
      · rw [SimpleGraph.compl_adj]
        exact ⟨gw _ (nz x (hz x hx)), hs x hx⟩
  intro a ha
  have inv : ∀ u : Fin 101, u ^ 50 = 1 → ∃ v : Fin 101, v * u = 1 := by decide +kernel
  have sc : ∀ u : Fin 101, u ^ 50 = 1 → ¬ G.Adj (f (u * 2)) w ∧ G.Adj (f (u * 1)) w := by
    intro u hu
    obtain ⟨v, hv⟩ := inv u hu
    have cn : ∀ x y : Fin 101, u * x = u * y → x = y := by
      intro x y h
      have := congrArg (fun z => v * z) h
      simpa only [← mul_assoc, hv, one_mul] using this
    have n0 : ∀ x : Fin 101, x ≠ 0 → u * x ≠ 0 := by
      intro x hx h
      exact hx (cn x 0 (by rw [h, mul_zero]))
    refine base (fun x => f (u * x)) (fun x y hx hy h => cn x y (hf _ _ (n0 x hx) (n0 y hy) h)) (fun x y hx hy => ?_) w (fun x hx => hw _ (n0 x hx))
    rw [hG _ _ (n0 x hx) (n0 y hy), ← mul_sub, mul_pow, hu, one_mul]
  by_cases h : a ^ 50 = 1
  · have := (sc a h).2
    rw [mul_one] at this
    exact ⟨fun _ => h, fun _ => this⟩
  · have q : ∀ a : Fin 101, a ≠ 0 → ¬ a ^ 50 = 1 → ∃ u : Fin 101, u ^ 50 = 1 ∧ u * 2 = a := by decide +kernel
    obtain ⟨u, hu, hua⟩ := q a ha h
    have := (sc u hu).1
    rw [hua] at this
    exact ⟨fun e => absurd e this, fun e => absurd e h⟩

/-- No (6,6)-good graph on 102 vertices contains Paley(101) minus a vertex as induced subgraph. Strengthens paley101_not_induced. -/
theorem paley100_not_induced (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102) (hf : ∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → f a = f b → a = b) (hG : ∀ a b : Fin 101, a ≠ 0 → b ≠ 0 → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) : ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6) := by
  rintro ⟨h1, h2⟩
  have ex : ∃ w : Fin 102, ∀ a : Fin 101, a ≠ 0 → f a ≠ w := by
    by_contra hc
    push Not at hc
    choose g hg0 hg using hc
    have gi : Function.Injective g := fun x y h => by rw [← hg x, ← hg y, h]
    have := Fintype.card_le_of_injective g gi
    simp at this
  obtain ⟨w, hw⟩ := ex
  have U := paley100_cone_unique G h1 h2 f hf hG w hw
  have neg : ∀ a : Fin 101, (0 - a) ^ 50 = a ^ 50 := by decide +kernel
  have z50 : ¬ ((0 : Fin 101) - 0) ^ 50 = 1 := by decide +kernel
  refine paley101_not_induced G (fun a => if a = 0 then w else f a) ?_ ?_ ⟨h1, h2⟩
  · intro a b h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ite_true, ite_false] at h ⊢
    · exact absurd h.symm (hw b hb)
    · exact absurd h (hw a ha)
    · exact hf a b ha hb h
  · intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ite_true, ite_false]
    · exact ⟨fun h => absurd h (G.loopless.irrefl w), fun h => absurd h z50⟩
    · rw [G.adj_comm, U b hb, neg]
    · rw [U a ha, sub_zero]
    · exact hG a b ha hb

/-- A branching list `c` that the kernel evaluates to `some []` refutes any 2-colouring s extending I/O without mono 5-sets. -/
theorem tree_refute (R B : ℕ → ℕ → Bool) (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => R a b = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => B a b = true) → (∀ x ∈ t, ¬ s x) → False)
    (n : ℕ) (I O c : List ℕ)
    (h : (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (R x)) && h) l) 4 : List ℕ → Bool) (I.filter (R v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (B x)) && h) l) 4 : List ℕ → Bool) (O.filter (B v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) I O c = some [])
    (hI : ∀ x ∈ I, s x) (hO : ∀ x ∈ O, ¬ s x) : False := by
  exact tree_sound R B s hR hB (fun (r : ℕ → ℕ → Bool) => (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter (r x)) && h) l) 4 : List ℕ → Bool)) (fun r l h => noK_complete r 4 l h) n I O c [] h hI hO

/-- Step 1 for the Paley(101) minus {0,1} cone lemma. -/
theorem paley99_not53 (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) : ¬ s 53 := by
  intro h53
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [4, 53] [] c = some [] :=
    ⟨101, [96,49,28,40,72,74,13,100,8,20,75,83,35,68,84,82,20,40,72,74,100,11,28,33,82,75,12,24,65,8,17,28,72,100,10,43,74,90,83,57,75,17,28,74,100,2,56,72,89,7,25,10,47,83,29,34,10,20,28,83,17,54,40,30,33,48,68,74,90,99,62,8,10,49,83,20,37,56,17,51,23,10,28,72,100,38,54,60,74,5,52,69,89,73,33,16,30,69,86,49,100,56,92,99,39,22,70,55,13,81,34,60,89,89,13,5,10,24,27,32,36,41,57,90,22,32,70,73,17,88,47,75,82,31,36,40,89,75,83,68,85,88,98,73,52,67,64,93,16,22,35,41,10,21,84,36,20,36,40,57,3,27,36,57,40,52,79,13,17,26,84,37,20,28,62,89,30,54,60,41,67,2,3,27,98,19,22,79,21,27,57,58,41,44,52,79,3,12,26,82], by decide +kernel⟩
  obtain ⟨n, c, hc⟩ := T
  exact key n _ _ c hc (by simp [h4, h53]) (by simp)

/-- Every cone over Paley(101) minus {0,1} contains 4 or 98. -/
theorem paley99_4or98 (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) : s 4 ∨ s 98 := by
  by_contra hn
  rw [not_or] at hn
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [] [4, 98] c = some [] :=
    ⟨101, [39,63,59,64,40,43,58,84,50,55,69,33,44,86,36,72,38,14,16,43,54,55,71,77,76,72,14,16,76,9,26,40,82,84,87,57,33,38,70,66,15,31,48,64,95,15,31,32,36,52,44,93,30,31,61,67,6,15,71,94,51,58,85,93,10,19,62,15,31,64,44,8,40,50,43,58,6,10,51,83,85,32,52,97,9,16,19,48,51,7,54,11,50,78,38,15,32,48,52,28,69,97,35,95,70,48,95,18,25,64,91,36,52,53,57,32,12,36,45,66,21,49,61,88,36,45,66,90,2,12,14,65,15,31,36,52,32,35,83,85,8,24,73,95,3,30,78,57,12,90,32,36,77,7,54,65,71,87,38,40,50,91,88,66,43,70,7,31,50,87,44,54,56,83,36,16,17,37,50,54,71,87,7,67,70,19,66,7,31,50,54,30,37,87,99,36,27,72,49], by decide +kernel⟩
  obtain ⟨n, c, hc⟩ := T
  exact key n _ _ c hc (by simp) (by simp [hn.1, hn.2])

/-- Step 3 for the Paley(101) minus {0,1} cone lemma: 4 in cone forces 92 in. -/
theorem paley99_92 (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) : s 92 := by
  have h53 := paley99_not53 s hR hB h4
  by_contra h92
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [4] [92, 53] c = some [] :=
    ⟨101, [35,18,82,5,49,51,99,13,91,9,34,89,26,100,60,41,5,40,72,99,13,37,17,89,100,74,9,80,85,94,3,89,15,13,49,26,80,10,49,56,84,21,44,58,22,25,21,5,40,51,91,11,82,5,51,91,19,41,42,5,20,47,58,55,60,64,81,85,17,27,29,80,65,6,19,25,77,90,85,3,9,8,40,80,91,5,52,33,29,86,88,23,74,50,64,81,95,17,27,25,86,42,63,64,94,25,46,50,95,3,30,41,70,2,15,38,94,51], by decide +kernel⟩
  obtain ⟨n, c, hc⟩ := T
  exact key n _ _ c hc (by simp [h4]) (by simp [h53, h92])

/-- Step 4 for the Paley(101) minus {0,1} cone lemma. -/
theorem paley99_68 (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) : s 68 := by
  have h53 := paley99_not53 s hR hB h4
  have h92 := paley99_92 s hR hB h4
  by_contra h68
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [92, 4] [68, 53] c = some [] :=
    ⟨101, [5,27,10,21,28,83,72,76,8,11,70,97,24,10,28,69,18,82,89,100,38,54,21,25,75,86,29,9,42,56,65,79,13,26,13,56,34,62,7,78,60,66,80,96,37,44,60,74,80,96,71,94,95,7,17,58,2,15,79,80,58,60,99,16,94], by decide +kernel⟩
  obtain ⟨n, c, hc⟩ := T
  exact key n _ _ c hc (by simp [h4, h92]) (by simp [h53, h68])

/-- Step 5 for the Paley(101) minus {0,1} cone lemma. -/
theorem paley99_21 (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) : s 21 := by
  have h53 := paley99_not53 s hR hB h4
  have h92 := paley99_92 s hR hB h4
  have h68 := paley99_68 s hR hB h4
  by_contra h21
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (c : List ℕ), (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) [68, 92, 4] [21, 53] c = some [] :=
    ⟨101, [88,10,69,72,3,84,49,62,69,72,3,9,28,80,47,10,69,72,3,28,61,84,80,7,34,41,59,76,81,95,72,75,82,90,31,56,61,80,40,62,60,9], by decide +kernel⟩
  obtain ⟨n, c, hc⟩ := T
  exact key n _ _ c hc (by simp [h4, h92, h68]) (by simp [h53, h21])

/-- Step 6 for the Paley(101) minus {0,1} cone lemma. -/
theorem paley99_five (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) : ¬ s 12 ∧ ¬ s 69 ∧ s 43 ∧ ¬ s 89 ∧ s 79 := by
  have h53 := paley99_not53 s hR hB h4
  have h92 := paley99_92 s hR hB h4
  have h68 := paley99_68 s hR hB h4
  have h21 := paley99_21 s hR hB h4
  have key := fun n I O c => tree_refute _ _ s hR hB n I O c
  have T : ∃ (n : ℕ) (F : ℕ → List ℕ → List ℕ → List ℕ → Option (List ℕ)), (∀ n I O c, F n I O c = some [] → (∀ x ∈ I, s x) → (∀ x ∈ O, ¬ s x) → False) ∧
      F n [12, 21, 68, 92, 4] [53] [91,16,43,45,5,89,25,35,85] = some [] ∧
      F n [69, 21, 68, 92, 4] [12, 53] [91,47,49,88,5,27,75,86,24] = some [] ∧
      F n [21, 68, 92, 4] [43, 69, 12, 53] [91,51,35,37,98,46,61,81,85,94,8,9,25,96,5,25,41] = some [] ∧
      F n [89, 43, 21, 68, 92, 4] [69, 12, 53] [25,35,37,27,97] = some [] ∧
      F n [43, 21, 68, 92, 4] [79, 89, 69, 12, 53] [91,38,41,50,28,45,64] = some [] :=
    ⟨101, fun n I O c => (Nat.rec (fun _ _ _ => none) (fun _ ih I O c => List.rec none (fun v c _ => (bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (I.filter ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih (v :: I) O c else some c).bind (fun c' => bif (Nat.rec (fun _ => false) (fun _ ih l => List.rec true (fun x xs h => ih (xs.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x)) && h) l) 4 : List ℕ → Bool) (O.filter ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) v)) then ih I (v :: O) c' else some c')) c) n : List ℕ → List ℕ → List ℕ → Option (List ℕ)) I O c, key, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨n, F, hF, t1, t2, t3, t4, t5⟩ := T
  have a1 : ¬ s 12 := fun h => hF _ _ _ _ t1 (by simp [h4, h92, h68, h21, h]) (by simp [h53])
  have a2 : ¬ s 69 := fun h => hF _ _ _ _ t2 (by simp [h4, h92, h68, h21, h]) (by simp [h53, a1])
  have a3 : s 43 := by
    by_contra h
    exact hF _ _ _ _ t3 (by simp [h4, h92, h68, h21]) (by simp [h53, a1, a2, h])
  have a4 : ¬ s 89 := fun h => hF _ _ _ _ t4 (by simp [h4, h92, h68, h21, h, a3]) (by simp [h53, a1, a2])
  have a5 : s 79 := by
    by_contra h
    exact hF _ _ _ _ t5 (by simp [h4, h92, h68, h21, a3]) (by simp [h53, a1, a2, a4, h])
  exact ⟨a1, a2, a3, a4, a5⟩

/-- Forcing step for four vertices, with `Bool` checks that are cheap for the kernel. -/
theorem quad_force2 (R B : ℕ → ℕ → Bool) (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => R a b = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => B a b = true) → (∀ x ∈ t, ¬ s x) → False)
    (ch : List (ℕ × Bool × List ℕ)) : ∀ (I O : List ℕ),
    (List.rec (fun _ _ => true) (fun p _ ih I O => bif p.2.1 then (p.2.2.length == 4 && (List.rec true (fun x xs h => xs.all (B x) && h) (p.1 :: p.2.2) : Bool) && p.2.2.all (fun x => O.any (Nat.beq x))) && ih (p.1 :: I) O else (p.2.2.length == 4 && (List.rec true (fun x xs h => xs.all (R x) && h) (p.1 :: p.2.2) : Bool) && p.2.2.all (fun x => I.any (Nat.beq x))) && ih I (p.1 :: O)) ch : List ℕ → List ℕ → Bool) I O = true →
    (∀ x ∈ I, s x) → (∀ x ∈ O, ¬ s x) → ∀ p ∈ ch, (s p.1 ↔ p.2.1 = true) := by
  have pw : ∀ (r : ℕ → ℕ → Bool) (l : List ℕ), (List.rec true (fun x xs h => xs.all (r x) && h) l : Bool) = true → l.Pairwise (fun a b => r a b = true) := by
    intro r l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons a l ih =>
      intro h
      have h' : (l.all (r a) && (List.rec true (fun x xs h => xs.all (r x) && h) l : Bool)) = true := h
      rw [Bool.and_eq_true, List.all_eq_true] at h'
      exact List.Pairwise.cons h'.1 (ih h'.2)
  have mm : ∀ (x : ℕ) (l : List ℕ), l.any (Nat.beq x) = true → x ∈ l := by
    intro x l h
    rw [List.any_eq_true] at h
    obtain ⟨y, hy, e⟩ := h
    rw [Nat.eq_of_beq_eq_true e]
    exact hy
  induction ch with
  | nil => intro I O _ _ _ p hp; simp at hp
  | cons q ch ih =>
    intro I O h hI hO p hp
    obtain ⟨x, b, t⟩ := q
    cases b with
    | true =>
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨h, hr⟩ := h
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨h, hm⟩ := h
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨hl, hp1⟩ := h
      have hl := beq_iff_eq.1 hl
      have hp1 := pw B (x :: t) hp1
      rw [List.all_eq_true] at hm
      have hx : s x := by
        by_contra hx
        refine hB (x :: t) (congrArg (· + 1) hl) hp1 ?_
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hO y (mm _ _ (hm y hy))
      rcases List.mem_cons.1 hp with rfl | hp
      · simpa using hx
      · refine ih _ _ hr ?_ hO p hp
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hI y hy
    | false =>
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨h, hr⟩ := h
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨h, hm⟩ := h
      have h := (Bool.and_eq_true _ _).mp h
      obtain ⟨hl, hp1⟩ := h
      have hl := beq_iff_eq.1 hl
      have hp1 := pw R (x :: t) hp1
      rw [List.all_eq_true] at hm
      have hx : ¬ s x := by
        intro hx
        refine hR (x :: t) (congrArg (· + 1) hl) hp1 ?_
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hI y (mm _ _ (hm y hy))
      rcases List.mem_cons.1 hp with rfl | hp
      · simpa using hx
      · refine ih _ _ hr hI ?_ p hp
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hO y hy

/-- Final forced chain for the cone over Paley(101) minus {0,1}. -/
theorem paley99_cone (s : ℕ → Prop)
    (hR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, s x) → False)
    (hB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ s x) → False) (h4 : s 4) (h53 : ¬ s 53) (h92 : s 92) (h68 : s 68) (h21 : s 21) (h12 : ¬ s 12) (h69 : ¬ s 69) (h43 : s 43) (h89 : ¬ s 89) (h79 : s 79) : ∀ x < 101, 2 ≤ x → (s x ↔ Nat.testBit 1550432784880709368503235994226 x = true) := by
  have key := fun ch I O => quad_force2 _ _ s hR hB ch I O
  have T : ∃ (F : List (ℕ × Bool × List ℕ) → List ℕ → List ℕ → Bool) (ch : List (ℕ × Bool × List ℕ)), (∀ ch I O, F ch I O = true → (∀ x ∈ I, s x) → (∀ x ∈ O, ¬ s x) → ∀ p ∈ ch, (s p.1 ↔ p.2.1 = true)) ∧ F ch [79, 43, 21, 68, 92, 4] [89, 69, 12, 53] = true ∧ ((List.range 101).all (fun x => (x < 2 : Bool) || (([4,92,68,21,43,79] : List ℕ).contains x && Nat.testBit 1550432784880709368503235994226 x) || (([53,12,69,89] : List ℕ).contains x && !Nat.testBit 1550432784880709368503235994226 x) || ch.any (fun p => p.1 == x && p.2.1 == Nat.testBit 1550432784880709368503235994226 x)) = true) :=
    ⟨fun ch I O => (List.rec (fun _ _ => true) (fun p _ ih I O => bif p.2.1 then (p.2.2.length == 4 && (List.rec true (fun x xs h => xs.all ((fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x) && h) (p.1 :: p.2.2) : Bool) && p.2.2.all (fun x => O.any (Nat.beq x))) && ih (p.1 :: I) O else (p.2.2.length == 4 && (List.rec true (fun x xs h => xs.all ((fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1)))) x) && h) (p.1 :: p.2.2) : Bool) && p.2.2.all (fun x => I.any (Nat.beq x))) && ih I (p.1 :: O)) ch : List ℕ → List ℕ → Bool) I O,
     [(27,false,[92,21,43,79]),(34,false,[92,21,43,79]),(38,false,[92,68,21,43]),(9,true,[53,12,27,38]),(56,true,[53,12,27,38]),(62,false,[92,43,79,56]),(16,true,[69,27,34,62]),(30,true,[12,69,27,62]),(54,true,[12,69,27,62]),(63,false,[79,9,30,54]),(65,true,[53,12,27,38]),(32,false,[79,9,56,65]),(42,false,[43,79,56,65]),(60,false,[43,79,56,65]),(19,true,[53,12,63,60]),(22,true,[89,34,62,60]),(45,true,[89,34,63,60]),(8,false,[92,21,22,45]),(28,false,[9,65,22,45]),(20,true,[89,62,60,28]),(7,false,[43,56,65,20]),(5,true,[34,62,60,7]),(14,true,[53,42,60,7]),(10,false,[9,30,5,14]),(25,true,[63,60,28,10]),(26,false,[4,21,20,25]),(29,false,[4,9,5,25]),(35,false,[21,30,54,5]),(24,true,[53,27,42,35]),(3,false,[4,20,25,24]),(11,false,[30,54,5,24]),(36,true,[89,38,28,26]),(15,false,[92,79,14,36]),(13,true,[53,63,3,15]),(18,false,[43,65,22,13]),(33,true,[62,60,7,18]),(39,false,[43,56,19,20]),(40,false,[56,19,20,36]),(41,false,[4,21,20,25]),(6,true,[89,38,3,41]),(23,true,[89,34,26,41]),(2,false,[54,45,24,23]),(17,true,[63,28,10,2]),(31,true,[69,34,42,2]),(37,true,[69,29,40,2]),(44,false,[68,21,45,25]),(46,false,[68,21,16,25]),(47,true,[89,32,29,3]),(48,false,[68,43,23,47]),(49,true,[89,38,3,41]),(50,false,[56,19,20,25]),(51,false,[4,68,21,37]),(52,true,[12,62,60,50]),(55,false,[92,79,56,36]),(57,false,[21,43,20,37]),(58,true,[12,69,10,51]),(59,false,[92,68,45,14]),(61,false,[92,45,14,36]),(64,true,[53,38,26,11]),(66,false,[21,43,79,30]),(67,false,[92,68,43,47]),(70,true,[38,28,10,67]),(71,true,[53,12,63,60]),(72,false,[4,92,68,47]),(73,false,[92,68,21,43]),(74,false,[4,68,25,49]),(75,false,[4,92,21,5]),(76,true,[69,34,42,7]),(77,true,[69,27,62,35]),(78,true,[12,27,38,67]),(80,true,[53,38,11,46]),(81,true,[53,12,63,15]),(82,true,[53,27,42,15]),(83,false,[19,5,25,6]),(84,true,[12,69,10,72]),(85,true,[53,12,41,2]),(86,false,[4,92,21,5]),(87,true,[53,12,27,15]),(88,true,[53,27,38,35]),(90,false,[68,54,84,85]),(91,false,[4,92,68,21]),(93,false,[92,68,16,87]),(94,false,[9,30,14,13]),(95,true,[53,12,63,60]),(96,true,[69,27,34,62]),(97,true,[53,38,35,3]),(98,false,[92,68,21,16]),(99,false,[4,68,21,85]),(100,true,[89,27,34,62])], key, by decide +kernel, by decide +kernel⟩
  obtain ⟨F, ch, h0, h3, h1⟩ := T
  have h2 := h0 ch _ _ h3 (by simp [h4, h92, h68, h21, h43, h79]) (by simp [h53, h12, h69, h89])
  intro x hx hx2
  rw [List.all_eq_true] at h1
  have h := h1 x (List.mem_range.2 hx)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have := of_decide_eq_true h
    omega
  · rw [Bool.and_eq_true] at h
    refine ⟨fun _ => h.2, fun _ => ?_⟩
    have hm := List.contains_iff_mem.1 h.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    have hm := List.contains_iff_mem.1 h.1
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> contradiction
    · rw [h.2] at h'
      exact absurd h' (by decide)
  · rw [List.any_eq_true] at h
    obtain ⟨p, hp, h⟩ := h
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rw [← h.2, ← h2 p hp, h.1]

/-- No (6,6)-good graph on 102 vertices contains Paley(101) minus the two vertices 0,1 as an induced subgraph. -/
theorem paley99_not_induced (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102) (hf : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → f a = f b → a = b) (hG : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) : ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6) := by
  rintro ⟨h1, h2⟩
  have h2' := h2
  rw [← SimpleGraph.cliqueFree_compl] at h2'
  let φ : ℕ → Fin 101 := fun x => ⟨x % 101, Nat.mod_lt _ (by norm_num)⟩
  have tb : ∀ d : Fin 101, Nat.testBit 1550432784880709368503235994226 (d : ℕ) = true ↔ d ^ 50 = 1 := by decide +kernel
  have e5 : ∀ a b : ℕ, ((φ a - φ b : Fin 101) : ℕ) = (a + 101 - b % 101) % 101 := by
    intro a b
    simp only [φ, Fin.sub_def]
    omega
  have nz : ∀ a : ℕ, a % 101 ≠ 0 → φ a ≠ 0 := fun a h e => h (congrArg Fin.val e)
  have no : ∀ a : ℕ, a % 101 ≠ 1 → φ a ≠ 1 := fun a h e => h (congrArg Fin.val e)
  have neg : ∀ d : Fin 101, (0 - d) ^ 50 = 1 ↔ d ^ 50 = 1 := by decide +kernel
  have refl1 : ∀ a b : Fin 101, ((1 - a) - (1 - b)) ^ 50 = 1 ↔ (a - b) ^ 50 = 1 := by
    intro a b
    have e : (1 - a) - (1 - b) = 0 - (a - b) := by
      apply Fin.ext
      have h1 : ((1 : Fin 101) : ℕ) = 1 := rfl
      simp only [Fin.sub_def, h1, Fin.val_zero]
      omega
    rw [e, neg]
  have s0 : ∀ a : Fin 101, 1 - a = 0 → a = 1 := by decide +kernel
  have s1 : ∀ a : Fin 101, 1 - a = 1 → a = 0 := by decide +kernel
  have sinj : ∀ a b : Fin 101, 1 - a = 1 - b → a = b := fun a b h => sub_right_injective h
  have base : ∀ (g : Fin 101 → Fin 102), (∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → g a = g b → a = b) → (∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 → (G.Adj (g a) (g b) ↔ (a - b) ^ 50 = 1)) → ∀ w : Fin 102, (∀ a, a ≠ 0 → a ≠ 1 → g a ≠ w) → (G.Adj (g 4) w → False) ∧ (G.Adj (g 4) w ∨ G.Adj (g 98) w) := by
    intro g gi gG w gw
    have HR : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => (Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, G.Adj (g (φ x)) w) → False := by
      intro t hl hp hs
      refine cone_clique 102 G (fun x => g (φ x)) w t hl (hp.imp (fun {a b} h => ?_)) hs h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [← e5, tb] at h
      exact (gG _ _ (nz a h.2.1.1) (no a h.2.1.2) (nz b h.2.2.1) (no b h.2.2.2)).2 h.1
    have HB : ∀ t : List ℕ, t.length = 5 → t.Pairwise (fun a b => ((!Nat.testBit 1550432784880709368503235994226 ((a + 101 - b % 101) % 101) && (a % 101 != b % 101)) && ((a % 101 != 0 && a % 101 != 1) && (b % 101 != 0 && b % 101 != 1))) = true) → (∀ x ∈ t, ¬ G.Adj (g (φ x)) w) → False := by
      intro t hl hp hs
      have hz : ∀ x ∈ t, x % 101 ≠ 0 ∧ x % 101 ≠ 1 := by
        match t, hl with
        | [a, b, c, d, e], _ =>
          simp only [List.pairwise_cons, List.mem_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
          have A := hp.1 b (by simp)
          have B := hp.1 c (by simp)
          have C := hp.1 d (by simp)
          have D := hp.1 e (by simp)
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact A.2.1
          · exact A.2.2
          · exact B.2.2
          · exact C.2.2
          · exact D.2.2
      refine cone_clique 102 Gᶜ (fun x => g (φ x)) w t hl (hp.imp (fun {a b} h => ?_)) (fun x hx => ?_) h2'
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
        have na := nz a h.2.1.1
        have na' := no a h.2.1.2
        have nb := nz b h.2.2.1
        have nb' := no b h.2.2.2
        rw [SimpleGraph.compl_adj]
        refine ⟨fun e => h.1.2 (congrArg Fin.val (gi _ _ na na' nb nb' e)), fun e => ?_⟩
        have k := (gG _ _ na na' nb nb').1 e
        rw [← tb, e5, h.1.1] at k
        exact absurd k (by decide)
      · rw [SimpleGraph.compl_adj]
        exact ⟨gw _ (nz x (hz x hx).1) (no x (hz x hx).2), hs x hx⟩
    refine ⟨fun h4 => ?_, paley99_4or98 (fun x => G.Adj (g (φ x)) w) HR HB⟩
    have h53 := paley99_not53 (fun x => G.Adj (g (φ x)) w) HR HB h4
    have h92 := paley99_92 (fun x => G.Adj (g (φ x)) w) HR HB h4
    have h68 := paley99_68 (fun x => G.Adj (g (φ x)) w) HR HB h4
    have h21 := paley99_21 (fun x => G.Adj (g (φ x)) w) HR HB h4
    obtain ⟨h12, h69, h43, h89, h79⟩ := paley99_five (fun x => G.Adj (g (φ x)) w) HR HB h4
    have C := paley99_cone (fun x => G.Adj (g (φ x)) w) HR HB h4 h53 h92 h68 h21 h12 h69 h43 h89 h79
    have C' : ∀ x : Fin 101, x ≠ 0 → x ≠ 1 → (G.Adj (g x) w ↔ x ^ 50 = 1) := by
      intro x n0 n1
      have a0 : (x : ℕ) ≠ 0 := fun h => n0 (Fin.ext h)
      have a1 : (x : ℕ) ≠ 1 := fun h => n1 (Fin.ext h)
      have r := C x x.2 (by omega)
      have ex : φ (x : ℕ) = x := Fin.ext (Nat.mod_eq_of_lt x.2)
      beta_reduce at r
      rw [ex, tb] at r
      exact r
    let k : Fin 101 → Fin 102 := fun a => if a = 1 then w else g (1 - a)
    refine paley100_not_induced G k ?_ ?_ ⟨h1, h2⟩
    · intro a b ha hb h
      simp only [k] at h
      split_ifs at h with p q q
      · rw [p, q]
      · exact absurd h.symm (gw _ (fun e => q (s0 _ e)) (fun e => hb (s1 _ e)))
      · exact absurd h (gw _ (fun e => p (s0 _ e)) (fun e => ha (s1 _ e)))
      · exact sinj _ _ (gi _ _ (fun e => p (s0 _ e)) (fun e => ha (s1 _ e)) (fun e => q (s0 _ e)) (fun e => hb (s1 _ e)) h)
    · intro a b ha hb
      simp only [k]
      split_ifs with p q q
      · subst p; subst q
        constructor
        · intro h; exact absurd h (G.loopless.irrefl w)
        · intro h; exact absurd h (by decide +kernel)
      · rw [G.adj_comm, C' _ (fun e => q (s0 _ e)) (fun e => hb (s1 _ e)), p]
      · rw [C' _ (fun e => p (s0 _ e)) (fun e => ha (s1 _ e)), q, ← neg]
        have e : 0 - (1 - a) = a - 1 := by rw [zero_sub, neg_sub]
        rw [e]
      · rw [gG _ _ (fun e => p (s0 _ e)) (fun e => ha (s1 _ e)) (fun e => q (s0 _ e)) (fun e => hb (s1 _ e)), refl1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 102, ∀ a, f a ≠ w := by
    by_contra h
    push_neg at h
    have := Fintype.card_le_of_surjective f h
    simp at this
  have b1 := base f hf hG w (fun a _ _ => hw a)
  have b2 := base (fun a => f (1 - a)) (fun a b a0 a1 b0 b1 h => sinj _ _ (hf _ _ (fun e => a1 (s0 _ e)) (fun e => a0 (s1 _ e)) (fun e => b1 (s0 _ e)) (fun e => b0 (s1 _ e)) h)) (fun a b a0 a1 b0 b1 => (hG _ _ (fun e => a1 (s0 _ e)) (fun e => a0 (s1 _ e)) (fun e => b1 (s0 _ e)) (fun e => b0 (s1 _ e))).trans (refl1 a b)) w (fun a _ _ => hw _)
  rcases b1.2 with h | h
  · exact b1.1 h
  · refine b2.1 ?_
    have e : (1 : Fin 101) - 4 = 98 := by decide +kernel
    beta_reduce
    rw [e]
    exact h

/-- `paley99_not_induced` for any two deleted vertices: the map `x ↦ u + (v - u) * x` sends 0, 1 to `u`, `v`
and either preserves adjacency in the Paley graph or complements it. -/
theorem paley99_any_two (u v : Fin 101) (huv : u ≠ v) (G : SimpleGraph (Fin 102)) (f : Fin 101 → Fin 102)
    (hf : ∀ a b : Fin 101, a ≠ u → a ≠ v → b ≠ u → b ≠ v → f a = f b → a = b)
    (hG : ∀ a b : Fin 101, a ≠ u → a ≠ v → b ≠ u → b ≠ v → (G.Adj (f a) (f b) ↔ (a - b) ^ 50 = 1)) :
    ¬ (G.CliqueFree 6 ∧ G.IndepSetFree 6) := by
  rintro ⟨h1, h2⟩
  have lin : ∀ u d a b : Fin 101, (u + d * a) - (u + d * b) = d * (a - b) :=
    (fun u d a b => (add_sub_add_left_eq_sub _ _ _).trans (mul_sub d a b).symm : ∀ u d a b : ZMod 101, (u + d * a) - (u + d * b) = d * (a - b))
  have k0 : ∀ u d : Fin 101, u + d * 0 = u :=
    (fun u d => (congrArg (u + ·) (mul_zero d)).trans (add_zero u) : ∀ u d : ZMod 101, u + d * 0 = u)
  have k1 : ∀ u v : Fin 101, u + (v - u) * 1 = v :=
    (fun u v => (congrArg (u + ·) (mul_one (v - u))).trans (add_sub_cancel u v) : ∀ u v : ZMod 101, u + (v - u) * 1 = v)
  have mp : ∀ d c : Fin 101, (d * c) ^ 50 = d ^ 50 * c ^ 50 :=
    (fun d c => mul_pow d c 50 : ∀ d c : ZMod 101, (d * c) ^ 50 = d ^ 50 * c ^ 50)
  have om : ∀ a : Fin 101, 1 * a = a := by decide +kernel
  have pm : ∀ d : Fin 101, d ≠ 0 → d ^ 50 = 1 ∨ d ^ 50 = 100 := by decide +kernel
  have z50 : (0 : Fin 101) ^ 50 = 0 := by decide +kernel
  have sq : ∀ d c : Fin 101, d ^ 50 = 1 → ((d * c) ^ 50 = 1 ↔ c ^ 50 = 1) := by
    intro d c h
    rw [mp, h, om]
  have ns : ∀ d c : Fin 101, d ≠ 0 → d ^ 50 ≠ 1 → c ≠ 0 → ((d * c) ^ 50 = 1 ↔ ¬ c ^ 50 = 1) := by
    intro d c hd h hc
    rw [mp, (pm d hd).resolve_left h]
    rcases pm c hc with e | e <;> rw [e] <;> decide +kernel
  have can : ∀ d c : Fin 101, d ≠ 0 → d * c = 0 → c = 0 := by
    intro d c hd h
    by_contra hc
    have k := mp d c
    rw [h, z50] at k
    rcases pm d hd with e | e <;> rcases pm c hc with e' | e' <;> rw [e, e'] at k <;>
      exact absurd k (by decide +kernel)
  have sub0 : ∀ a b : Fin 101, a - b = 0 → a = b := fun a b h => sub_eq_zero.1 h
  have self0 : ∀ a : Fin 101, a - a = 0 := fun a => sub_self a
  have hd : v - u ≠ 0 := fun h => huv (sub0 _ _ h).symm
  have inj : ∀ a b : Fin 101, u + (v - u) * a = u + (v - u) * b → a = b := by
    intro a b h
    apply sub0
    apply can _ _ hd
    rw [← lin u, h, self0]
  have nu : ∀ a : Fin 101, a ≠ 0 → u + (v - u) * a ≠ u := fun a h e =>
    h (inj a 0 (e.trans (k0 u (v - u)).symm))
  have nv : ∀ a : Fin 101, a ≠ 1 → u + (v - u) * a ≠ v := fun a h e =>
    h (inj a 1 (e.trans (k1 u v).symm))
  have gi : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      f (u + (v - u) * a) = f (u + (v - u) * b) → a = b := fun a b a0 a1 b0 b1 h =>
    inj _ _ (hf _ _ (nu a a0) (nv a a1) (nu b b0) (nv b b1) h)
  have gG : ∀ a b : Fin 101, a ≠ 0 → a ≠ 1 → b ≠ 0 → b ≠ 1 →
      (G.Adj (f (u + (v - u) * a)) (f (u + (v - u) * b)) ↔ ((v - u) * (a - b)) ^ 50 = 1) := by
    intro a b a0 a1 b0 b1
    rw [hG _ _ (nu a a0) (nv a a1) (nu b b0) (nv b b1), lin]
  by_cases hs : (v - u) ^ 50 = 1
  · exact paley99_not_induced G (fun a => f (u + (v - u) * a)) gi
      (fun a b a0 a1 b0 b1 => (gG a b a0 a1 b0 b1).trans (sq _ _ hs)) ⟨h1, h2⟩
  · refine paley99_not_induced Gᶜ (fun a => f (u + (v - u) * a)) gi ?_
      ⟨(SimpleGraph.cliqueFree_compl G).2 h2, ?_⟩
    · intro a b a0 a1 b0 b1
      rw [SimpleGraph.compl_adj, gG a b a0 a1 b0 b1]
      by_cases hab : a = b
      · subst hab
        rw [self0]
        exact ⟨fun h => absurd rfl h.1, fun h => absurd h (by decide +kernel)⟩
      · rw [ns _ _ hd hs (fun h => hab (sub0 _ _ h)), not_not]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hab (gi a b a0 a1 b0 b1 e), h⟩⟩
    · rw [← SimpleGraph.cliqueFree_compl, compl_compl]
      exact h1

end Ramsey
