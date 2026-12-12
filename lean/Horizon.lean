import Dynamics

namespace Credit.Block
open Credit.Five
noncomputable section

variable {T a h j : ℕ} {M : Rule 3 T} {s : Bool} {x c : Stream}

lemma paired {u v : Stream} (on : Online M)
    (l : Run a h false 0 (extend (M (input T a h false 0))) u)
    (r : Run a h true 0 (extend (M (input T a h true 0))) v) (hj : j ≤ a) :
    u (a+j) (p false) + v (a+j) (p true) = 2*(a:ℝ) - j := by
  induction j with
  | zero =>
    have first := (first_lie l (j:=a) le_rfl).1
    have other := (first_lie r (j:=a) le_rfl).1
    simp only [Nat.add_zero,first,other,Nat.cast_zero]
    linarith
  | succ j ih =>
    have left := l.second j hj
    have right := (r.second j hj).updA
    rw [← shared (a:=a) (h:=h) on (a+j) (by omega)] at right
    rw [show p true = q false by rfl] at right
    have b := left.capB
    norm_num at b
    push_cast
    simp only [← Nat.add_assoc]
    rw [show p true = q false by rfl]
    have prev := ih (by omega)
    rw [show p true = q false by rfl] at prev
    linarith only [left.updA,right,left.mass,b,left.posB,prev]

lemma honest (size : T = a+a+h+a) (enough : 3*a ≤ 2*h) (ok : Admissible M unit) (s : Bool) :
    payoff M (input T a h s 1) (input T a h s 1) (p s) = 4*(a:ℝ) := by
  obtain ⟨u,l,eq⟩ := generate size ok s (d:=1) le_rfl
  have v := (final_truth l enough (j:=a) le_rfl).1
  rw [eq,size]
  push_cast
  linarith only [v]

lemma worth (size : T = a+a+h+a) (enough : 3*a ≤ 2*h)
    (run : Run a h s 0 x c) (good : 2*c (a+a) (p s) ≤ a) :
    9*(a:ℝ)/2 ≤ (T:ℝ) - c T (p s) := by
  have len : 3*(a:ℝ) ≤ 2*(h:ℝ) := by exact_mod_cast enough
  have up := (final_lie run (j:=a) le_rfl).2
  rw [size]
  push_cast
  rcases le_max_iff.mp up with u|u <;> linarith only [len,u,good]

/-- The gain cannot be avoided by assigning identities different priorities.
Exactly the same two predetermined report tests work for every online rule. -/
theorem menu (size : T = a+a+h+a) (enough : 3*a ≤ 2*h)
    (on : Online M) (ok : Admissible M unit) :
    ∃ s : Bool, Unilateral (input T a h s 1) (input T a h s 0) (p s) ∧
      payoff M (input T a h s 1) (input T a h s 1) (p s) = 4*(a:ℝ) ∧
      9*(a:ℝ)/2 ≤ payoff M (input T a h s 1) (input T a h s 0) (p s) := by
  obtain ⟨u,l,el⟩ := generate size ok false (d:=0) (by decide)
  obtain ⟨v,r,er⟩ := generate size ok true (d:=0) (by decide)
  have pair := paired (j:=a) on l r le_rfl
  by_cases g : 2*u (a+a) (p false) ≤ (a:ℝ)
  · refine ⟨false,unilateral _ _ _ _,honest size enough ok _,?_⟩
    rw [el]
    exact worth size enough l g
  · refine ⟨true,unilateral _ _ _ _,honest size enough ok _,?_⟩
    rw [er]
    exact worth size enough r (by linarith only [pair,g])

def span (T : ℕ) : ℕ := 2*T/9
def idleLength (T : ℕ) : ℕ := T - 3*span T
def fixed (T : ℕ) (s : Bool) (d : ℕ) : Reports 3 T :=
  input T (span T) (idleLength T) s d

/-- The additive guarantee is half the integer part of 2T/9.
Both sides of the simultaneous multiplicative comparison are true payoffs. -/
theorem linear_gain (on : Online M) (ok : Admissible M unit) :
    ∃ s : Bool, Unilateral (fixed T s 1) (fixed T s 0) (p s) ∧
      payoff M (fixed T s 1) (fixed T s 1) (p s) + ((2*T/9:ℕ) : ℝ)/2 ≤
        payoff M (fixed T s 1) (fixed T s 0) (p s) ∧
      9 * payoff M (fixed T s 1) (fixed T s 1) (p s) ≤
        8 * payoff M (fixed T s 1) (fixed T s 0) (p s) := by
  have size : T = span T + span T + idleLength T + span T := by
    unfold idleLength span
    omega
  have enough : 3*span T ≤ 2*idleLength T := by unfold idleLength span; omega
  obtain ⟨s,one,hon,lie⟩ := menu size enough on ok
  refine ⟨s,one,?_⟩
  change payoff M (fixed T s 1) (fixed T s 1) (p s) = 4*((2*T/9:ℕ):ℝ) at hon
  change 9*((2*T/9:ℕ):ℝ)/2 ≤ payoff M (fixed T s 1) (fixed T s 0) (p s) at lie
  constructor <;> linarith only [hon,lie]

theorem impossible (ht : 5 ≤ T) (on : Online M) (ok : Admissible M unit) :
    ¬ Strategyproof M := by
  intro sp
  obtain ⟨s,u,g,_⟩ := linear_gain on ok
  have pos : 0 < ((2*T/9:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*T/9 by omega)
  linarith only [g,pos,sp _ _ _ u]

#print axioms paired
#print axioms honest
#print axioms worth
#print axioms menu
#print axioms linear_gain
#print axioms impossible
end
end Credit.Block
