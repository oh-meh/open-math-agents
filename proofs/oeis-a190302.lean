import OMAStatements.S_oeis_a190302
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

open OMA.S_oeis_a190302

-- If n already begins with 1, use n. Otherwise the first multiple reaching
-- the next power of ten overshoots it by less than n and takes at most five steps.
theorem OMA.solution : type_of% @OMA.S_oeis_a190302.main := by
  classical
  intro n hn
  let k := Nat.log 10 n
  let b := 10 ^ k
  have hlo : b ≤ n := Nat.pow_log_le_self 10 (by omega)
  have hnext : 10 ^ (k + 1) = 10 * b := by simp [b, pow_succ, Nat.mul_comm]
  have hhi : n < 10 * b := hnext ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  let Good := fun m : ℕ => 0 < m ∧ BeginsWithOne (m * n)
  have hsmall : ∃ m, Good m ∧ m < 6 := by
    by_cases h : n < 2 * b
    · refine ⟨1, ⟨by decide, k, ?_, ?_⟩, by decide⟩
      · simpa using hlo
      · simpa using h
    · have hcross : ∃ m : ℕ, 10 * b ≤ m * n := ⟨5, by omega⟩
      let m := Nat.find hcross
      have hhit : 10 * b ≤ m * n := Nat.find_spec hcross
      have hm5 : m ≤ 5 := Nat.find_min' hcross (show 10 * b ≤ 5 * n by omega)
      have hb : 0 < b := pow_pos (by decide) _
      have hm : 0 < m := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hhit
        omega
      have hprev := Nat.find_min hcross (show m - 1 < m by omega)
      change ¬ 10 * b ≤ (m - 1) * n at hprev
      have hstep : m * n = (m - 1) * n + n := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.succ_mul]
      exact ⟨m, ⟨hm, k + 1, hnext ▸ hhit, by rw [hnext]; omega⟩, by omega⟩
  obtain ⟨m, hm, hlt⟩ := hsmall
  have hex : ∃ j, Good j := ⟨m, hm⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, lt_of_le_of_lt (Nat.find_min' hex hm) hlt⟩
  exact fun _ hj => Nat.find_min' hex hj
