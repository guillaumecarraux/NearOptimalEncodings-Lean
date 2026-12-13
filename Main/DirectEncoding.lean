import Main.Main
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

-- Direct (pairwise) encoding of AMO.
def directEncoding {n} : CNF (Fin n ⊕ Empty) :=
  (List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j =>
          if i < j then
              some [Lit.neg (Sum.inl i), Lit.neg (Sum.inl j)]
          else none

theorem directEncodingEncodes (n : Nat) : Encodes directEncoding (AMO n) := by
    unfold Encodes
    intros tau
    unfold CNF.eval AMO directEncoding
    constructor
    · intros H
      exists (fun x => nomatch x)
      simp
      intros x y
      by_cases h: (x<y)
      all_goals simp[h, Clause.eval, Lit.eval]
      grind
    · intros H i j Hij
      obtain ⟨sigma, H⟩ := H
      simp at H
      rcases lt_trichotomy i.val j.val with h | h | h
      · have h : i < j := h
        specialize H i j
        simp[h, Clause.eval, Lit.eval] at H
        grind
      · grind
      · have h : j < i := h
        specialize H j i
        simp[h, Clause.eval, Lit.eval] at H
        grind

def directAMO (n : Nat) : Encoding (AMO n) :=
    ⟨Empty, directEncoding, directEncodingEncodes n⟩

-- this below checks that the number of clauses in DirectEncoding is n choose 2. (This is straightforward on paper. not here)

theorem length_filterMap {α β} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → β) :
    (l.filterMap fun j => if p j then some (g j) else none).length
      = (l.filter (fun j => decide (p j))).length := by
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : p a <;> simp [h, ih]

-- 2. row i has n-1-i clauses
theorem count_i (n : Nat) (i : Fin n) :
    ((List.finRange n).filter (fun j => decide (i < j))).length = n - 1 - i := by
  induction n with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.finRange_succ]
    cases i using Fin.cases with
    | zero =>
      rw [List.filter_cons_of_neg (by simp)]
      rw [List.filter_map]
      change (List.map Fin.succ (List.filter (fun j => decide ((0 : Fin (n + 1)) < Fin.succ j))
        (List.finRange n))).length = n + 1 - 1 - ↑(0 : Fin (n + 1))
      rw [List.length_map]
      simp
    | succ i =>
      rw [List.filter_cons_of_neg (by simp)]
      rw [List.filter_map]
      change (List.map Fin.succ (List.filter (fun j => decide (i.succ < Fin.succ j))
        (List.finRange n))).length = n + 1 - 1 - ↑i.succ
      rw [List.length_map]
      simp only [Fin.succ_lt_succ_iff]
      rw [ih]
      simp only [Fin.val_succ]
      omega


theorem sum_sub (n : Nat) : (Finset.range n).sum (fun i => n - 1 - i) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : ∀ i ∈ Finset.range k, k + 1 - 1 - i = (k - 1 - i) + 1 := by
      intro i hi; simp at hi; omega
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h, Finset.sum_add_distrib,
        Nat.choose_succ_succ, ← ih]
    simp
    omega

-- size of Direct encoding = n choose 2 = or combinations of choice of i<j ≤ n, (= triangle)
theorem DirectEncodingSize n : (directAMO n).formula.size = n.choose 2 := by
  simp only [directAMO, directEncoding, CNF.size]
  rw [List.length_flatMap]
  simp only [length_filterMap, count_i]
  rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  exact sum_sub n
