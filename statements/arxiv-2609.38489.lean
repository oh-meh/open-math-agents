import Mathlib

/-!
# Is 328 the maximum population for eleven adaptive quantitative tests?

Source: https://arxiv.org/abs/2609.38489, Sections 2, 3 and 5.
Credit: @oh-meh

Karpelevitch determines the exact maxima for zero through ten tests.
This file addresses the eleven-test question in Section 3.4. The paper
gives a computer-checked strategy for 328 items and leaves open whether
a larger population is possible, without predicting either answer.

We state the affirmative answer so that the known construction supplies
the lower bound and a strategy for 329 items would refute the upper bound.
-/

namespace OMA.S_arxiv_2609_38489

/-- With no tests left there must be at most one possible defective set.
With another test available, choose one subset before learning the count.
Each count then has its own remaining strategy. An impossible answer leaves
no candidates, and an empty test can pad a strategy that finishes early. -/
def resolvable {n : ℕ} : ℕ → (Finset (Fin n) → Prop) → Prop
  | 0, possible =>
      ∀ a b, possible a → possible b → a = b
  | k + 1, possible =>
      ∃ test : Finset (Fin n), ∀ count : Fin 3,
        resolvable k (fun d => possible d ∧ (d ∩ test).card = count.val)

/-- Initially every unordered pair of distinct items is possible. -/
def identifiable (n k : ℕ) : Prop :=
  resolvable (n := n) k (fun d => d.card = 2)

theorem main : identifiable 328 11 ∧ ∀ n : ℕ, identifiable n 11 → n ≤ 328 := by
  sorry

end OMA.S_arxiv_2609_38489
