import Five

namespace Credit.Five
noncomputable section

variable {s : Bool} {x : Fin 5 → Row 3} {c : Fin 6 → Row 3}

/-- Exact total demand forces equality with each cap. -/
lemma exact_row {y u v : Row 3} (h : Stage s 0 1 2 y u v) :
    y (p s) = 0 ∧ y 1 = 1 ∧ y (q s) = 2 := by
  have a := h.capA
  have b := h.capB
  have f := h.capC
  norm_num at a b f
  exact ⟨by linarith only [a, b, f, h.mass], by linarith only [a, b, f, h.mass],
    by linarith only [a, b, f, h.mass]⟩

lemma zero_middle {d : ℕ} (h : Trace s d x c) :
    x 1 1 = 0 ∧ x 1 (p s) + x 1 (q s) = 3 := by
  have w := h.two.capB
  norm_num at w
  have b := le_antisymm w h.two.posB
  exact ⟨b, by linarith only [h.two.mass, b]⟩

/-- The first two truthful allocations in the focal role are both one. -/
lemma truth_prefix (h : Trace s 1 x c) :
    x 0 (p s) = 1 ∧ x 0 1 = 2 ∧ x 1 (p s) = 1 := by
  have la := h.one.floorA
  have ua := h.one.capA
  have uq := h.one.capC
  rw [h.start] at la
  norm_num at la ua uq
  have a := le_antisymm ua la
  have b : x 0 1 = 2 := by linarith only [h.one.mass, a, uq, h.one.posC]
  have cp : c 1 (p s) = 0 := by linarith only [h.one.updA, h.start (p s), a]
  have cq : c 1 (q s) = 1 := by
    linarith only [h.one.updC, h.start (q s), uq, h.one.posC]
  have lo := h.two.floorA
  rw [cp] at lo
  norm_num at lo
  refine ⟨a, b, le_antisymm ?_ lo⟩
  by_contra! big
  have over : max 0 (1 + c 1 (p s)) < x 1 (p s) := by simpa [cp] using big
  have w := h.two.shareAC over
  rw [cq] at w
  norm_num at w
  linarith only [w, big, (zero_middle h).2]

/-- Truth fixes the final allocation, irrespective of tie-breaking. -/
lemma truth_last (h : Trace s 1 x c) : x 4 (p s) = 2 := by
  have b : c 4 1 = 0 := by
    linarith only [h.start 1, h.one.updB, h.two.updB, h.three.updB, h.four.updB,
      (truth_prefix h).2.1, (zero_middle h).1, (exact_row h.three).2.1, (exact_row h.four).2.1]
  have bw := h.five.floorB
  rw [b] at bw
  norm_num at bw
  have cp : c 4 (p s) = 2 := by
    linarith only [h.start (p s), h.one.updA, h.two.updA, h.three.updA, h.four.updA,
      (truth_prefix h).1, (truth_prefix h).2.2, (exact_row h.three).1, (exact_row h.four).1]
  have up : x 4 1 ≤ 1 := by
    by_contra! big
    have over : max 0 (1 + c 4 1) < x 4 1 := by simpa [b] using big
    have w := h.five.shareBA over
    rw [cp] at w
    norm_num at w
    linarith only [w, big, h.five.mass, h.five.posC]
  have qcap := h.five.capC
  norm_num at qcap
  linarith only [h.five.mass, bw, up, qcap, h.five.posC]

/-- With the initial under-report, the middle agent has zero adjusted
endowment in the last round and the focal agent has at least three. -/
lemma report_last (h : Trace s 0 x c) : x 4 (p s) = 3 := by
  have ua := h.one.capA
  have uq := h.one.capC
  have va := h.two.capA
  have fq := h.five.capC
  have fa := h.five.capA
  norm_num at ua uq va fq fa
  have b : x 0 1 = 3 := by
    linarith only [h.one.mass, ua, uq, h.one.posA, h.one.posC]
  have cb : c 4 1 = -1 := by
    linarith only [h.start 1, h.one.updB, h.two.updB, h.three.updB, h.four.updB,
      b, (zero_middle h).1, (exact_row h.three).2.1, (exact_row h.four).2.1]
  have cp : 3 ≤ 1 + c 4 (p s) := by
    linarith only [h.start (p s), h.one.updA, h.two.updA, h.three.updA, h.four.updA,
      ua, va, (exact_row h.three).1, (exact_row h.four).1]
  refine le_antisymm fa ?_
  by_cases big : 0 < x 4 1
  · have over : max 0 (1 + c 4 1) < x 4 1 := by simpa [cb] using big
    have w := h.five.shareBA over
    norm_num at w
    exact w.elim id (fun z => cp.trans z)
  · linarith only [h.five.mass, big, fq]

#print axioms exact_row
#print axioms zero_middle
#print axioms truth_prefix
#print axioms truth_last
#print axioms report_last
end
end Credit.Five
