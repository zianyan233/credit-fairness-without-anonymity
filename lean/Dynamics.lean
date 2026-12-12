import Block
namespace Credit.Block
open Credit.Five
noncomputable section
variable {a h d j : ℕ} {s : Bool} {x c : Stream}

/-- Ledger along the initial truthful block. -/
lemma initial (run : Run a h s 1 x c) (hj : j ≤ a) :
    c j (p s) = 0 ∧ c j 1 = -(j:ℝ) ∧ c j (q s) = j := by
  induction j with
  | zero => simp [run.start]
  | succ j ih =>
    obtain ⟨u,v,w⟩ := ih (by omega)
    have r := run.first j hj
    have f := r.floorA
    have l := r.capA
    have z := r.capC
    rw [u] at f
    norm_num at f l z
    have y := le_antisymm l f
    have b : x j 1 = 2 := by linarith only [r.mass,y,r.posC,z]
    push_cast
    exact ⟨by linarith only [r.updA,u,y],by linarith only [r.updB,v,b],
           by linarith only [r.updC,w,z,r.posC]⟩

/-- On truth, in each second-block round the other outer agent still has
at least one unit of credit. Both outer credit balances reach zero. -/
lemma repay (run : Run a h s 1 x c) (hj : j ≤ a) :
    c (a+j) (p s) = 0 ∧ c (a+j) 1 = -(a:ℝ) + j ∧
    c (a+j) (q s) = (a:ℝ) - j := by
  induction j with
  | zero => simpa using initial run le_rfl
  | succ j ih =>
    obtain ⟨u,v,w⟩ := ih (by omega)
    have r := run.second j hj
    have b := r.capB
    have f := r.floorA
    rw [u] at f
    norm_num at b f
    have qw : 1 ≤ c (a+j) (q s) := by
      have j1 : (j:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast hj
      linarith only [w,j1]
    have y : x (a+j) (p s) = 1 := by
      refine le_antisymm ?_ f
      by_contra! big
      have pbig : max 0 (1+c (a+j) (p s)) < x (a+j) (p s) := by simpa [u] using big
      have k := r.shareAC pbig
      norm_num at k
      rcases k with k | k <;> linarith only [big,qw,k,r.mass,r.posB]
    have qy : x (a+j) (q s) = 2 := by linarith only [r.mass,y,b,r.posB]
    push_cast
    simp only [← Nat.add_assoc]
    exact ⟨by linarith only [r.updA,u,y],by linarith only [r.updB,v,b,r.posB],
           by linarith only [r.updC,w,qy]⟩

/-- The third block has exact demand equal to supply on both reports. -/
lemma idle (run : Run a h s d x c) (hj : j ≤ h) :
    c (a+a+j) (p s) = c (a+a) (p s) + j ∧ c (a+a+j) 1 = c (a+a) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have r := run.third j hj
    obtain ⟨y,b,_⟩ := exact_row r
    push_cast
    simp only [← Nat.add_assoc]
    exact ⟨by linarith only [r.updA,u,y],by linarith only [r.updB,v,b]⟩

/-- With 2h at least 3a, the focal agent has adjusted share at least
three before each final truthful step. The middle agent gets exactly one. -/
lemma final_truth (run : Run a h s 1 x c) (enough : 3*a ≤ 2*h) (hj : j ≤ a) :
    c (a+a+h+j) (p s) = (h:ℝ)-j ∧ c (a+a+h+j) 1 = 0 := by
  induction j with
  | zero =>
    have g := idle run (j:=h) le_rfl
    have r := repay run (j:=a) le_rfl
    simp only [Nat.add_zero,g.1,g.2,r.1,r.2.1]
    norm_num
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have r := run.last j hj
    have f := r.floorB
    rw [v] at f
    have q0 := r.capC
    norm_num at f q0
    have j2 : (j:ℝ)+2 ≤ (h:ℝ) := by exact_mod_cast (show j+2 ≤ h by omega)
    have b1 : x (a+a+h+j) 1 = 1 := by
      refine le_antisymm ?_ f
      by_contra! big
      have test : max 0 (1+c (a+a+h+j) 1) < x (a+a+h+j) 1 := by simpa [v] using big
      have k := r.shareBA test
      norm_num at k
      rcases k with k | k <;> linarith only [big,r.mass,r.posC,k,u,j2]
    push_cast
    simp only [← Nat.add_assoc]
    exact ⟨by linarith only [u,r.updA,r.mass,q0,r.posC,b1],
           by linarith only [v,r.updB,b1]⟩

/-- Before a deviation's shared split its focal and middle balances are
exactly a and -2a. -/
lemma first_lie (run : Run a h s 0 x c) (hj : j ≤ a) :
    c j (p s) = j ∧ c j 1 = -2*(j:ℝ) := by
  induction j with
  | zero => simp [run.start]
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have r := run.first j hj
    have y := r.capA
    have z := r.capC
    norm_num at y z
    have b : x j 1 = 3 := by linarith only [r.mass,y,z,r.posA,r.posC]
    push_cast
    exact ⟨by linarith only [r.updA,u,y,r.posA],by linarith only [r.updB,v,b]⟩

lemma debt (run : Run a h s 0 x c) (hj : j ≤ a) :
    c (a+j) 1 = -2*(a:ℝ)+j := by
  induction j with
  | zero => simpa using (first_lie run le_rfl).2
  | succ j ih =>
    have r := run.second j hj
    have b := r.capB
    norm_num at b
    push_cast
    simp only [← Nat.add_assoc]
    linarith only [r.updB,ih (by omega),b,r.posB]

/-- Either the middle agent receives nothing and the focal agent gets
all three, or a positive share triggers the credit priority rule. -/
lemma final_lie (run : Run a h s 0 x c) (hj : j ≤ a) :
    c (a+a+h+j) 1 ≤ -(a:ℝ)+j ∧
    c (a+a+h+j) (p s) ≤ max 0 (c (a+a) (p s)+(h:ℝ) - 2*j) := by
  induction j with
  | zero =>
    have g := idle run (j:=h) le_rfl
    have r := debt run (j:=a) le_rfl
    simp only [Nat.add_zero,g.1,g.2,r]
    norm_num
    linarith
  | succ j ih =>
    obtain ⟨b,p0⟩ := ih (by omega)
    have r := run.last j hj
    have j1 : (j:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast hj
    have bound : c (a+a+h+j+1) (p s) ≤ 0 ∨
        c (a+a+h+j+1) (p s) ≤ c (a+a+h+j) (p s) - 2 := by
      by_cases big : 0 < x (a+a+h+j) 1
      · have test : max 0 (1+c (a+a+h+j) 1) < x (a+a+h+j) 1 :=
          max_lt big (by linarith only [b,j1,big])
        have k := r.shareBA test
        norm_num at k
        rcases k with k|k
        · exact Or.inr (by linarith only [k,r.updA])
        · exact Or.inl (by linarith only [k,r.updA])
      · have w := r.capC
        norm_num at w
        exact Or.inr (by linarith only [w,big,r.mass,r.updA])
    push_cast
    simp only [← Nat.add_assoc]
    refine ⟨by linarith only [b,r.updB,r.posB],?_⟩
    rcases bound with u|u
    · exact le_max_of_le_left u
    · rcases le_max_iff.mp p0 with t|t
      · exact le_max_of_le_left (by linarith only [u,t])
      · exact le_max_of_le_right (by linarith only [u,t])

#print axioms initial
#print axioms repay
#print axioms idle
#print axioms final_truth
#print axioms first_lie
#print axioms debt
#print axioms final_lie
end
end Credit.Block
