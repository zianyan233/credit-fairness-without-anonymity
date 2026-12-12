import Impossibility

/-!
Four blocks of lengths a, a, h, a. The size of the third block can be tuned
without changing either fixed pair's initial reports.
-/
namespace Credit.Block
open Credit.Five Finset
noncomputable section

abbrev Stream := ℕ → Row 3

def extend {T : ℕ} (f : Fin T → Row 3) : Stream :=
  fun j => if hj : j < T then f ⟨j,hj⟩ else 0

def step (a h : ℕ) (s : Bool) (d t : ℕ) : Demand 3 :=
  if t < a then row s d 3 0
  else if t < a+a then row s 2 0 2
  else if t < a+a+h then row s 0 1 2
  else row s 3 2 0

def input (T a h : ℕ) (s : Bool) (d : ℕ) : Reports 3 T := fun t => step a h s d t

variable {T a h d : ℕ} {s : Bool} {M : Rule 3 T}

lemma unilateral (T a h : ℕ) (s : Bool) :
    Unilateral (input T a h s 1) (input T a h s 0) (p s) := by
  intro t i hi
  by_cases w : t.val < a
  · simp only [input,step,if_pos w]
    exact Five.single s 0 i hi
  · simp only [input,step,if_neg w]

lemma under (hd : d ≤ 1) (t : ℕ) :
    step a h s d t (p s) ≤ step a h s 1 t (p s) := by
  by_cases w : t < a
  · simp only [step,if_pos w,(role s d 3 0).1,(role s 1 3 0).1,hd]
  · simp only [step,if_neg w,le_refl]

lemma loaded (t : ℕ) :
    (∑ i, unit i) ≤ ∑ i, (step a h s d t i : ℝ) := by
  have ok (u v w : ℕ) (hu : 3 ≤ u+v+w) :
      (∑ i, unit i) ≤ ∑ i, (row s u v w i : ℝ) := by
    obtain ⟨ra, rb, rc⟩ := role s u v w
    have e : (∑ i, unit i) = 3 := by norm_num [Fin.sum_univ_three,unit]
    rw [e, total s (fun i => (row s u v w i : ℝ)), ra, rb, rc]
    exact_mod_cast hu
  unfold step
  split_ifs <;> apply ok <;> omega

lemma shared (on : Online M) (j : ℕ) (hj : j < a+a) :
    extend (M (input T a h false 0)) j = extend (M (input T a h true 0)) j := by
  by_cases v : j < T
  · simp only [extend,dif_pos v]
    apply online_rows on
    intro u hu i
    have w : u.val < a+a := lt_of_le_of_lt hu hj
    by_cases z : u.val < a
    · simp only [input,step,if_pos z]
      exact common 0 (by decide) i
    · simp only [input,step,if_neg z,if_pos w]
      exact common 1 (by decide) i
  · simp only [extend,dif_neg v]

structure Run (a h : ℕ) (s : Bool) (d : ℕ) (x c : Stream) : Prop where
  start : ∀ i, c 0 i = 0
  first : ∀ j < a, Stage s d 3 0 (x j) (c j) (c (j+1))
  second : ∀ j < a, Stage s 2 0 2 (x (a+j)) (c (a+j)) (c (a+j+1))
  third : ∀ j < h, Stage s 0 1 2 (x (a+a+j)) (c (a+a+j)) (c (a+a+j+1))
  last : ∀ j < a, Stage s 3 2 0 (x (a+a+h+j)) (c (a+a+h+j)) (c (a+a+h+j+1))

lemma generate (size : T = a+a+h+a) (ok : Admissible M unit)
    (s : Bool) (hd : d ≤ 1) :
    ∃ c, Run a h s d (extend (M (input T a h s d))) c ∧
      payoff M (input T a h s 1) (input T a h s d) (p s) = (T : ℝ) - c T (p s) := by
  obtain ⟨v,start,r⟩ := ok (input T a h s d)
  let x := extend (M (input T a h s d))
  let c := extend v
  have zero : ∀ i, c 0 i = 0 := by
    intro i
    have nz : 0 < T+1 := by omega
    have eq : (⟨0,nz⟩ : Fin (T+1)) = 0 := by ext; simp
    rw [show c 0 = v ⟨0,nz⟩ by simp [c,extend],eq,start]
  have live (j : ℕ) (hj : j < T) :
      Round unit (step a h s d j) (x j) (c j) (c (j+1)) := by
    simp only [x,c,extend,dif_pos hj,dif_pos (show j<T+1 by omega),
      dif_pos (show j+1<T+1 by omega)]
    exact r ⟨j,hj⟩
  refine ⟨c,⟨zero,?_,?_,?_,?_⟩,?_⟩
  · intro j hj
    have f := live j (by omega)
    rw [step,if_pos hj] at f
    exact project f (by omega)
  · intro j hj
    have f := live (a+j) (by omega)
    rw [step,if_neg (by omega),if_pos (by omega)] at f
    exact project f (by decide)
  · intro j hj
    have f := live (a+a+j) (by omega)
    rw [step,if_neg (by omega),if_neg (by omega),if_pos (by omega)] at f
    exact project f (by decide)
  · intro j hj
    have f := live (a+a+h+j) (by omega)
    rw [step,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at f
    exact project f (by decide)
  · have per (t : Fin T) :
        utility (input T a h s 1 t) (M (input T a h s d) t) (p s) =
          1 - (c (t.val+1) (p s) - c t.val (p s)) := by
      have f := live t.val t.isLt
      have cap := (saturation f (loaded _)).2 (p s)
      have u := update f (loaded _) (p s)
      have lim : x t.val (p s) ≤ (step a h s 1 t (p s) : ℝ) :=
        cap.trans (by exact_mod_cast under hd t.val)
      change c (t.val+1) (p s) = c t.val (p s) + 1 - x t.val (p s) at u
      have ex : M (input T a h s d) t = x t.val := by simp [x,extend]
      rw [ex,utility,input,min_eq_right lim]
      linarith only [u]
    simp only [payoff,per]
    rw [Fin.sum_univ_eq_sum_range (fun j => 1 - (c (j+1) (p s) - c j (p s))),
      sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
      sum_range_sub (fun j => c j (p s)),zero,sub_zero]

#print axioms unilateral
#print axioms under
#print axioms loaded
#print axioms shared
#print axioms generate
end
end Credit.Block
