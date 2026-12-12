import Model

/-!
Two fixed profiles with opposite outer roles. false selects agent 0,
true selects agent 2. No identity symmetry is imposed on the rule.
-/
namespace Credit
namespace Five
noncomputable section

def p (s : Bool) : Fin 3 := if s then 2 else 0
def q (s : Bool) : Fin 3 := if s then 0 else 2
def row (s : Bool) (a b c : ℕ) : Demand 3 :=
  if s then ![c,b,a] else ![a,b,c]

def bids (s : Bool) (d : ℕ) : Reports 3 5 :=
  ![row s d 3 0, row s 2 0 2, row s 0 1 2, row s 0 1 2, row s 3 2 0]

def unit : Row 3 := fun _ => 1

lemma role (s : Bool) (a b c : ℕ) :
    row s a b c (p s) = a ∧ row s a b c 1 = b ∧ row s a b c (q s) = c := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

lemma total (s : Bool) (f : Row 3) : (∑ i, f i) = f (p s) + f 1 + f (q s) := by
  rw [Fin.sum_univ_three]
  cases s <;> simp [p, q]
  linarith

lemma single (s : Bool) : Unilateral (bids s 1) (bids s 0) (p s) := by
  cases s <;> unfold Unilateral <;> decide

lemma common : ∀ (u : Fin 5), u ≤ 1 → ∀ i, bids false 0 u i = bids true 0 u i := by decide

/-- A projection retaining only the inequalities that the proof needs. -/
structure Stage (s : Bool) (a b k : ℕ) (x c z : Row 3) : Prop where
  mass : x (p s) + x 1 + x (q s) = 3
  posA : 0 ≤ x (p s)
  posB : 0 ≤ x 1
  posC : 0 ≤ x (q s)
  capA : x (p s) ≤ (a : ℝ)
  capB : x 1 ≤ (b : ℝ)
  capC : x (q s) ≤ (k : ℝ)
  updA : z (p s) = c (p s) + 1 - x (p s)
  updB : z 1 = c 1 + 1 - x 1
  updC : z (q s) = c (q s) + 1 - x (q s)
  floorA : min (a : ℝ) (1 + min 0 (c (p s))) ≤ x (p s)
  floorB : min (b : ℝ) (1 + min 0 (c 1)) ≤ x 1
  shareAC : max 0 (1 + c (p s)) < x (p s) → (k : ℝ) ≤ x (q s) ∨ 1 + c (q s) ≤ x (q s)
  shareBA : max 0 (1 + c 1) < x 1 → (a : ℝ) ≤ x (p s) ∨ 1 + c (p s) ≤ x (p s)

lemma project {s : Bool} {a b k : ℕ} {x c z : Row 3}
    (h : Round unit (row s a b k) x c z) (hload : 3 ≤ a + b + k) :
    Stage s a b k x c z := by
  obtain ⟨ra, rb, rc⟩ := role s a b k
  have e : (∑ i, unit i) = 3 := by norm_num [Fin.sum_univ_three, unit]
  have over : (∑ i, unit i) ≤ ∑ i, (row s a b k i : ℝ) := by
    rw [e, total s (fun i => (row s a b k i : ℝ)), ra, rb, rc]
    exact_mod_cast hload
  obtain ⟨m, cap⟩ := saturation h over
  have u := update h over
  refine ⟨(total s x).symm.trans (m.trans e), h.nonneg _, h.nonneg _, h.nonneg _,
     ?_, ?_, ?_, u _, u _, u _, ?_, ?_, ?_, ?_⟩
  · rw [← ra]; exact cap _
  · rw [← rb]; exact cap _
  · rw [← rc]; exact cap _
  · rw [← ra]; exact h.cf4 _
  · rw [← rb]; exact h.cf4 _
  · intro w; rw [← rc]; exact h.cf5 (p s) w (q s)
  · intro w; rw [← ra]; exact h.cf5 1 w (p s)

structure Trace (s : Bool) (d : ℕ) (x : Fin 5 → Row 3) (c : Fin 6 → Row 3) : Prop where
  start : ∀ i, c 0 i = 0
  one : Stage s d 3 0 (x 0) (c 0) (c 1)
  two : Stage s 2 0 2 (x 1) (c 1) (c 2)
  three : Stage s 0 1 2 (x 2) (c 2) (c 3)
  four : Stage s 0 1 2 (x 3) (c 3) (c 4)
  five : Stage s 3 2 0 (x 4) (c 4) (c 5)

lemma generated {M : Rule 3 5} (ok : Admissible M unit) (s : Bool) (d : ℕ) :
    ∃ c, Trace s d (M (bids s d)) c := by
  obtain ⟨c, h0, run⟩ := ok (bids s d)
  refine ⟨c, h0, ?_, ?_, ?_, ?_, ?_⟩
  · apply project (run 0); omega
  · apply project (run 1); decide
  · apply project (run 2); decide
  · apply project (run 3); decide
  · apply project (run 4); decide

#print axioms role
#print axioms total
#print axioms single
#print axioms common
#print axioms project
#print axioms generated
end
end Five
end Credit
