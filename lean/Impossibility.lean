import Forcing

namespace Credit
noncomputable section

lemma online_rows {n T : ℕ} {M : Rule n T} (on : Online M)
    (r v : Reports n T) (t : Fin T) (h : ∀ u ≤ t, ∀ i, r u i = v u i) :
    M r t = M v t := on r v t (fun u hu => funext (h u hu))

#print axioms online_rows

namespace Five
variable {M : Rule 3 5}

lemma evaluate {s : Bool} {d : ℕ} {c : Fin 6 → Row 3} (hd : d ≤ 1)
    (h : Trace s d (M (bids s d)) c) :
    payoff M (bids s 1) (bids s d) (p s) =
    M (bids s d) 0 (p s) + M (bids s d) 1 (p s) + M (bids s d) 4 (p s) := by
  let x := M (bids s d)
  have a : x 0 (p s) ≤ ((1 : ℕ) : ℝ) := h.one.capA.trans (by exact_mod_cast hd)
  rw [payoff, Fin.sum_univ_five]
  change min (row s 1 3 0 (p s) : ℝ) (x 0 (p s)) +
    min (row s 2 0 2 (p s) : ℝ) (x 1 (p s)) +
    min (row s 0 1 2 (p s) : ℝ) (x 2 (p s)) +
    min (row s 0 1 2 (p s) : ℝ) (x 3 (p s)) +
    min (row s 3 2 0 (p s) : ℝ) (x 4 (p s)) = _
  rw [(role s 1 3 0).1, (role s 2 0 2).1, (role s 0 1 2).1, (role s 3 2 0).1,
    min_eq_right a, min_eq_right h.two.capA, min_eq_right h.three.capA,
    min_eq_right h.four.capA, min_eq_right h.five.capA,
    (exact_row h.three).1, (exact_row h.four).1, add_zero, add_zero]

def gain (M : Rule 3 5) (s : Bool) : ℝ :=
  payoff M (bids s 1) (bids s 0) (p s) - payoff M (bids s 1) (bids s 1) (p s)

/-- For each fixed pair, its gain is exactly the excess over one in
the second-round allocation measured on the common misreport prefix. -/
lemma individual (ok : Admissible M unit) (s : Bool) :
    gain M s = M (bids s 0) 1 (p s) - 1 := by
  obtain ⟨c, h⟩ := generated ok s 1
  obtain ⟨v, u⟩ := generated ok s 0
  rw [gain, evaluate (by decide) u, evaluate (by decide) h]
  have a := u.one.capA
  norm_num at a
  linarith only [a, (truth_prefix h).1, (truth_prefix h).2.2, truth_last h,
    report_last u, u.one.posA]

/-- Only allocations on a common two-round prefix must coincide.
This equality compares two entire fixed nonadaptive inputs to one rule. -/
lemma both (on : Online M) (ok : Admissible M unit) :
    gain M false + gain M true = 1 := by
  obtain ⟨c, h⟩ := generated ok false 0
  have o := online_rows on (bids false 0) (bids true 0) 1 common
  have b := individual ok true
  rw [← o] at b
  change gain M true = M (bids false 0) 1 (q false) - 1 at b
  linarith only [b, individual ok false, (zero_middle h).2]

/-- A fixed finite menu of two unilateral deviations works against
every rule, with additive advantage at least one half for one pair. -/
theorem unavoidable (on : Online M) (ok : Admissible M unit) :
    ∃ s : Bool, Unilateral (bids s 1) (bids s 0) (p s) ∧
      payoff M (bids s 1) (bids s 1) (p s) + 1 / 2 ≤
        payoff M (bids s 1) (bids s 0) (p s) := by
  have w := both on ok
  by_cases f : 1 / 2 ≤ gain M false
  · refine ⟨false, single false, ?_⟩
    unfold gain at f
    linarith only [f]
  · refine ⟨true, single true, ?_⟩
    unfold gain at f w
    linarith only [w, f]

theorem impossible (on : Online M) (ok : Admissible M unit) : ¬ Strategyproof M := by
  intro sp
  obtain ⟨s, one, better⟩ := unavoidable on ok
  linarith only [better, sp _ _ _ one]

#print axioms evaluate
#print axioms individual
#print axioms both
#print axioms unavoidable
#print axioms impossible
end Five
end
end Credit
