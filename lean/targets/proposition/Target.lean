import Mathlib

/-- The full-size component of a fixed inductive strategy sends items to new positions. -/
abbrev HiveleyWeakLegalTop (n : ℕ) := {p : Equiv.Perm (Fin n) // ∀ i, p i ≠ i}

/-- CSL uses the leftward rotation at full size. -/
def hiveleyWeakCSL (n : ℕ) (hn : 4 ≤ n) : HiveleyWeakLegalTop n :=
  ⟨(finRotate n).symm, by
    let : NeZero n := ⟨by omega⟩
    intro i h
    have hfix : finRotate n i = i := (Equiv.symm_apply_eq _).mp h |>.symm
    have hadd : i + 1 = i := (finRotate_apply i).symm.trans hfix
    have hzero : (1 : Fin n) = 0 := add_left_cancel (by simpa only [add_zero] using hadd)
    have hval := congrArg Fin.val hzero
    change 1 % n = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    exact Nat.one_ne_zero hval⟩

def hiveleyWeakWrong {n : ℕ} (secret current : Equiv.Perm (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => current i ≠ secret i

/-- Use the given component at full size and rightward rotation at every smaller size. -/
def hiveleyWeakComponent {n : ℕ} (top : HiveleyWeakLegalTop n) (k : ℕ) : Equiv.Perm (Fin k) :=
  if h : k = n then (finCongr h.symm).permCongr top.val else finRotate k

/-- New entries read from the inverse component on the ranked wrong positions.
Correct positions keep their current entries. -/
def hiveleyWeakNext {n : ℕ} (top : HiveleyWeakLegalTop n)
    (secret current : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let positions := hiveleyWeakWrong secret current
  let ranks := (List.nodup_finRange n).filter _ |>.getEquiv positions
  let sources := ranks.permCongr (hiveleyWeakComponent top positions.length).symm
  (sources.subtypeCongr (Equiv.refl _)).trans current

/-- Time zero is the identity guess. -/
def hiveleyWeakGuess {n : ℕ} (top : HiveleyWeakLegalTop n) (secret : Equiv.Perm (Fin n)) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | t + 1 => hiveleyWeakNext top secret (hiveleyWeakGuess top secret t)

def hiveleyWeakOffending {n : ℕ} (top : HiveleyWeakLegalTop n)
    (secret : Equiv.Perm (Fin n)) : Prop :=
  ∃ s t : ℕ, s < t ∧ ∃ i : Fin n,
    hiveleyWeakGuess top secret s i ≠ secret i ∧
    hiveleyWeakGuess top secret s i = hiveleyWeakGuess top secret t i

noncomputable def hiveleyWeakOffendingCount {n : ℕ} (top : HiveleyWeakLegalTop n) : ℕ :=
  Nat.card {secret : Equiv.Perm (Fin n) // hiveleyWeakOffending top secret}

/-- CSL attains a maximum offending-permutation count, with ties allowed. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (top : HiveleyWeakLegalTop n),
    hiveleyWeakOffendingCount top ≤ hiveleyWeakOffendingCount (hiveleyWeakCSL n hn)
