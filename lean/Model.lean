import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
A finite-horizon model. The impossibility uses integer reports and real
allocations. Credit balances may be chosen separately on every trace.
Only the allocation rule is required to respect equal prefixes.
-/
namespace Credit
open Finset
noncomputable section

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Demand (n : ℕ) := Fin n → ℕ
abbrev Reports (n T : ℕ) := Fin T → Demand n
abbrev Rule (n T : ℕ) := Reports n T → Fin T → Row n

variable {n T : ℕ}

def Online (M : Rule n T) : Prop :=
  ∀ (r s : Reports n T) (t : Fin T), (∀ u ≤ t, r u = s u) → M r t = M s t

def Unilateral (d r : Reports n T) (i : Fin n) : Prop :=
  ∀ (t : Fin T) (j : Fin n), j ≠ i → d t j = r t j

def utility (d : Demand n) (x : Row n) (i : Fin n) : ℝ := min (d i : ℝ) (x i)

def payoff (M : Rule n T) (d r : Reports n T) (i : Fin n) : ℝ :=
  ∑ t, utility (d t) (M r t) i

/-- Only the final prefix of Definition 3; this is weaker than requiring
the same inequality for every earlier stopping time as well. -/
def Strategyproof (M : Rule n T) : Prop :=
  ∀ d r i, Unilateral d r i → payoff M d r i ≤ payoff M d d i

structure Round (e : Row n) (d : Demand n) (x c z : Row n) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  capacity : (∑ i, x i) ≤ ∑ i, e i
  pareto : (∃ i, x i < (d i : ℝ)) → (∑ i, utility d x i) = ∑ i, e i
  cf1 : ∀ i, min 0 (e i - utility d x i) ≤ z i - c i ∧
             z i - c i ≤ max 0 (e i - utility d x i)
  cf2 : ∀ i, (∑ j ∈ univ.erase i, e j) < ∑ j ∈ univ.erase i, utility d x j →
             (∑ j ∈ univ.erase i, utility d x j) - (∑ j ∈ univ.erase i, e j) ≤ z i - c i
  cf3 : (∑ i, (z i - c i)) ≤ 0
  cf4 : ∀ i, min (d i : ℝ) (e i + min 0 (c i)) ≤ x i
  cf5 : ∀ j, max 0 (e j + c j) < x j → ∀ i, (d i : ℝ) ≤ x i ∨ e i + c i ≤ x i

def Admissible (M : Rule n T) (e : Row n) : Prop :=
  ∀ r, ∃ c : Fin (T+1) → Row n, (∀ i, c 0 i = 0) ∧
    ∀ t : Fin T, Round e (r t) (M r t) (c t.castSucc) (c t.succ)

/-- Full demand implies both full allocation and no allocation above report. -/
lemma saturation {e x c z : Row n} {d : Demand n}
    (h : Round e d x c z) (over : (∑ i, e i) ≤ ∑ i, (d i : ℝ)) :
    (∑ i, x i) = ∑ i, e i ∧ ∀ i, x i ≤ (d i : ℝ) := by
  have u : (∑ i, e i) ≤ ∑ i, utility d x i := by
    by_cases p : ∃ i, x i < (d i : ℝ)
    · exact (h.pareto p).ge
    have q : ∀ i, utility d x i = (d i : ℝ) :=
      fun i => min_eq_left (le_of_not_gt (fun f => p ⟨i, f⟩))
    simp only [q]
    exact over
  have lu : ∀ i ∈ univ, utility d x i ≤ x i := fun _ _ => min_le_right _ _
  have eq : (∑ i, utility d x i) = ∑ i, x i :=
    le_antisymm (sum_le_sum lu) (h.capacity.trans u)
  refine ⟨le_antisymm h.capacity (u.trans eq.le), ?_⟩
  intro i
  exact min_eq_right_iff.mp ((sum_eq_sum_iff_of_le lu).mp eq i (mem_univ i))

/-- Reproves the full-demand credit update, including equality at total supply.
No sharing-incentive theorem or anonymity hypothesis is used. -/
lemma update {e x c z : Row n} {d : Demand n}
    (h : Round e d x c z) (over : (∑ i, e i) ≤ ∑ i, (d i : ℝ)) :
    ∀ i, z i = c i + e i - x i := by
  obtain ⟨total, le⟩ := saturation h over
  have u : ∀ i, utility d x i = x i := fun i => min_eq_right (le i)
  have lower : ∀ i ∈ univ, e i - x i ≤ z i - c i := by
    intro i _
    by_cases hi : x i < e i
    · have sx := sum_erase_add univ x (mem_univ i)
      have se := sum_erase_add univ e (mem_univ i)
      have a := h.cf2 i
      simp only [u] at a
      have hgt : (∑ j ∈ univ.erase i, e j) < ∑ j ∈ univ.erase i, x j := by
        linarith
      linarith [a hgt]
    · have a := (h.cf1 i).1
      rw [u, min_eq_right (by linarith : e i - x i ≤ 0)] at a
      exact a
  have eq : (∑ i, (e i - x i)) = ∑ i, (z i - c i) := by
    refine le_antisymm (sum_le_sum lower) (h.cf3.trans ?_)
    rw [sum_sub_distrib, total, sub_self]
  intro i
  have q := (sum_eq_sum_iff_of_le lower).mp eq i (mem_univ i)
  linarith

#print axioms saturation
#print axioms update
end
end Credit
