
import Main.DirectEncoding
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify

import Main.Main
import Main.DirectEncoding

open Sum (inl inr)

def chenRow (hpq : n <= q*p) (i : Fin n) : Fin p :=
  ⟨i.val/q, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le i.isLt hpq)⟩

def chenCol (hq : 0 < q) (i : Fin n) : Fin q :=
  ⟨i.val % q, Nat.mod_lt _ hq⟩

--injectivity of row and col
theorem chenRowCol_inj (hpq : n <= q*p) (hq : 0 < q) (Ha: chenRow hpq i = chenRow hpq j) (Hb: chenCol hq i = chenCol hq j) : i = j := by
  unfold chenRow chenCol at *
  simp at *
  apply Fin.ext
  have h1 := Nat.div_add_mod i.val q
  have h2 := Nat.div_add_mod j.val q
  rw[Ha, Hb] at h1
  omega

def chenH (hpq : n <= q*p) (hq : 0 < q) : Fin n -> List (Fin p⊕Fin q) := fun x => [inl (chenRow hpq x), inr (chenCol hq x)]
def chenG p q  : ((Fin p ⊕ Fin q) -> Bool) -> Prop := fun v => AMO p (v ∘ inl) ∧ AMO q (v ∘ inr)

def combineFormulas (f1 : CNF (V ⊕ Aux1)) (f2 : CNF (W ⊕ Aux2)) : CNF ((V⊕W)⊕(Aux1⊕Aux2)) :=
  (f1.rename ((Sum.elim (inl∘inl) (inr∘inl))) ++ (f2.rename (Sum.elim (inl∘inr) (inr∘inr))))

def chenFormula {Aux1 Aux2} n p q (hpq : n <= q*p) (hq : 0 < q) (f1 : CNF (Fin p ⊕ Aux1)) (f2 : CNF (Fin q ⊕ Aux2))
  : CNF (Fin n ⊕ ((Fin p ⊕ Fin q) ⊕ (Aux1 ⊕ Aux2))) := linkAuxiliaries (combineFormulas f1 f2) (chenH hpq hq)

theorem combinedFormulasEncodesChenG {p q} (f1 : CNF (Fin p ⊕ Aux1)) (f2 : CNF (Fin q ⊕ Aux2)) (f1Encodes : Encodes f1 (AMO p)) (f2Encodes : Encodes f2 (AMO q)) : Encodes (combineFormulas f1 f2) (chenG p q) := by
  unfold combineFormulas chenG Encodes at *
  intros tau
  constructor
  · intro ⟨Hamo1, Hamo2⟩
    specialize f1Encodes (tau ∘ inl)
    have ⟨sigma1, Hsigma1⟩ := f1Encodes.mp Hamo1
    specialize f2Encodes (tau ∘ inr)
    have ⟨sigma2, Hsigma2⟩ := f2Encodes.mp Hamo2
    refine ⟨Sum.elim sigma1 sigma2, ?_⟩
    rw [evalAppend, evalRename, evalRename, Bool.and_eq_true_iff]
    constructor
    · have h : (Sum.elim tau (Sum.elim sigma1 sigma2)) ∘
          (Sum.elim (inl ∘ inl) (inr ∘ inl) : Fin p ⊕ Aux1 → (Fin p ⊕ Fin q) ⊕ (Aux1 ⊕ Aux2))
          = Sum.elim (tau ∘ inl) sigma1 := by
        funext x; cases x with
        | inl i => rfl
        | inr a => rfl
      rw [h]; exact Hsigma1
    · have h : (Sum.elim tau (Sum.elim sigma1 sigma2)) ∘
          (Sum.elim (inl ∘ inr) (inr ∘ inr) : Fin q ⊕ Aux2 → (Fin p ⊕ Fin q) ⊕ (Aux1 ⊕ Aux2))
          = Sum.elim (tau ∘ inr) sigma2 := by
        funext x; cases x with
        | inl j => rfl
        | inr a => rfl
      rw [h]; exact Hsigma2
  · rintro ⟨sigma, Hsigma⟩
    rw [evalAppend, evalRename, evalRename, Bool.and_eq_true_iff] at Hsigma
    constructor
    · apply f1Encodes (tau ∘ inl) |>.mpr
      refine ⟨sigma ∘ inl, ?_⟩
      have h : Sum.elim (tau ∘ inl) (sigma ∘ inl) =
          (Sum.elim tau sigma) ∘
            (Sum.elim (inl ∘ inl) (inr ∘ inl) : Fin p ⊕ Aux1 → (Fin p ⊕ Fin q) ⊕ (Aux1 ⊕ Aux2)) := by
        funext x; cases x with
        | inl i => rfl
        | inr a => rfl
      rw [h]; exact Hsigma.1
    · apply f2Encodes (tau ∘ inr) |>.mpr
      refine ⟨sigma ∘ inr, ?_⟩
      have h : Sum.elim (tau ∘ inr) (sigma ∘ inr) =
          (Sum.elim tau sigma) ∘
            (Sum.elim (inl ∘ inr) (inr ∘ inr) : Fin q ⊕ Aux2 → (Fin p ⊕ Fin q) ⊕ (Aux1 ⊕ Aux2)) := by
        funext x; cases x with
        | inl j => rfl
        | inr a => rfl
      rw [h]; exact Hsigma.2



theorem ChenGDownwardClosed {p q : Nat} : DownwardClosed (chenG p q) := by
  simp[DownwardClosed, chenG]
  intros S S' Hamo1 Hamo2 Hsubset1 Hsubset2
  constructor
  · intros i j Hij
    rcases Hamo1 i j Hij with h | h; all_goals grind
  · intros i j Hij
    rcases Hamo2 i j Hij with h | h; all_goals grind


-- (Himage : ∀ tau Img, (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ h i) → (f tau ↔ g Img))
theorem ChenHimage : ∀ (tau : Fin n → Bool) (Img : Fin p ⊕ Fin q → Bool),
(∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ chenH hpq hq i) → (AMO n tau ↔ chenG p q Img) := by
  -- tau: some assignment
  -- Img is the image of vars set by true, through h
  -- then applying g on Img is the same as applying f on tau.
  intros tau Img H
  constructor
  · simp[AMO, chenH, chenG] at *; grind
    -- if i have AMO n tau, then we prove AMO in rows and AMO in cols

  · intros Hg
    -- if AMO row and AMO col (in image of tau), then AMO tau. using injectivity of H
    -- this is mostly contrapositions and moving i,j around
    simp[chenG, chenH, AMO] at *
    intros i j Hij
    by_contra! Hcontra
    simp at Hcontra
    have ⟨H1, H2⟩ := Hg
    have ⟨Hrow, Hcol⟩ := H
    have hirow : Img (inl (chenRow hpq i)) = true := by
      apply (Hrow (chenRow hpq i)).mpr
      exact ⟨i, Hcontra.1, by simp⟩
    have hjrow : Img (inl (chenRow hpq j)) = true := by
      apply (Hrow (chenRow hpq j)).mpr
      exact ⟨j, Hcontra.2, by simp⟩
    have hicol : Img (inr (chenCol hq i)) = true := by
      apply (Hcol (chenCol hq i)).mpr
      exact ⟨i, Hcontra.1, by simp⟩
    have hjcol : Img (inr (chenCol hq j)) = true := by
      apply (Hcol (chenCol hq j)).mpr
      exact ⟨j, Hcontra.2, by simp⟩
    by_cases hrow : chenRow hpq i = chenRow hpq j
    · by_cases hcol : chenCol hq i = chenCol hq j
      · exact Hij (chenRowCol_inj hpq hq hrow hcol)
      · have Hcol := H2 (chenCol hq i) (chenCol hq j) hcol
        rcases Hcol with hn | hn
        · rw [hicol] at hn
          contradiction
        · rw [hjcol] at hn
          contradiction
    · have Hrow := H1 (chenRow hpq i) (chenRow hpq j) hrow
      rcases Hrow with hn | hn
      · rw [hirow] at hn
        contradiction
      · rw [hjrow] at hn
        contradiction


theorem chenStepCorrect  (hpq : n <= q*p) (hq : 0 < q) (phi: CNF ((Fin p⊕Fin q) ⊕ Y)) (Hphi : Encodes phi (chenG p q)) :
  Encodes (linkAuxiliaries phi (chenH hpq hq)) (AMO n) :=
  projectionLemma (AMO n) (chenH hpq hq) (chenG p q) phi ChenGDownwardClosed Hphi ChenHimage


-- it might apply to others too. in any way, we should make it general
def chenCombinator n p q (hpq : n <= q*p) (hq : 0 < q)
    (E1 : Encoding (AMO p)) (E2 : Encoding (AMO q)) : Encoding (AMO n) :=
    letI := E1.auxFintype
    letI := E2.auxFintype
  ⟨(Fin p ⊕ Fin q) ⊕ (E1.Aux ⊕ E2.Aux),
   chenFormula n p q hpq hq E1.formula E2.formula,
   chenStepCorrect hpq hq (combineFormulas E1.formula E2.formula) (combinedFormulasEncodesChenG E1.formula E2.formula E1.encodes E2.encodes)⟩


def sqrtP n := Nat.sqrt (n-1) + 1

def sqrtQ n := (n + (sqrtP n) - 1) / (sqrtP n)

theorem sqrtP_lt n (h : 4 <= n) : sqrtP n < n := by
  unfold sqrtP
  have hsqrt := Nat.sqrt_lt_self (n := n-1)
  omega

theorem sqrtP_sq n : n <= sqrtP n * sqrtP n := by
  unfold sqrtP
  have h := Nat.lt_succ_sqrt (n-1)
  simp at h
  omega

theorem sqrtQ_pos n (h : 4 <= n) : 0 < sqrtQ n := by
  unfold sqrtQ sqrtP
  simp
  omega


theorem sqrtPQ_enough n : n <= sqrtQ n * sqrtP n := by
  have hp0 : 0 < sqrtP n := by unfold sqrtP; omega
  have h1 : sqrtP n * sqrtQ n + (n + sqrtP n - 1) % sqrtP n = n + sqrtP n - 1 :=
    Nat.div_add_mod (n + sqrtP n - 1) (sqrtP n)
  have h2 := Nat.mod_lt (n + sqrtP n - 1) hp0
  have h3 := Nat.mul_comm (sqrtQ n) (sqrtP n)
  omega

theorem sqrtQ_le_sqrtP n (h : 4 <= n) : sqrtQ n <= sqrtP n := by
  have hp0 : 0 < sqrtP n := by unfold sqrtP; omega
  have hsq := sqrtP_sq n
  have h1 : sqrtQ n * sqrtP n <= n + sqrtP n - 1 :=
    Nat.div_mul_le_self (n + sqrtP n - 1) (sqrtP n)
  by_contra hcon
  have hcon' : sqrtP n + 1 <= sqrtQ n := by omega
  have h2 : (sqrtP n + 1) * sqrtP n <= sqrtQ n * sqrtP n := Nat.mul_le_mul_right _ hcon'
  have h3 : (sqrtP n + 1) * sqrtP n = sqrtP n * sqrtP n + sqrtP n := by ring
  omega

theorem sqrtQ_lt n (h : 4 <= n) : sqrtQ n < n :=
  lt_of_le_of_lt (sqrtQ_le_sqrtP n h) (sqrtP_lt n h)

theorem sqrtP_le n : sqrtP n <= n.sqrt + 1 := by
  unfold sqrtP
  have := Nat.sqrt_le_sqrt (Nat.sub_le n 1)
  omega


def chenEncoding n : Encoding (AMO n) :=
  if h : n ≤ 64 then -- 64 is better for proof. paper mentions 4
    ⟨Empty, directEncoding, directEncodingEncodes n⟩
  else
    let p := sqrtP n
    let q := sqrtQ n
    have h : 4 <= n := by omega
    have hp : p < n := sqrtP_lt n h
    have hq : q < n := sqrtQ_lt n h
    chenCombinator n p q (sqrtPQ_enough n) (sqrtQ_pos n h)
      (chenEncoding p) (chenEncoding q)


theorem chenFormulaSize {Aux1 Aux2} n p q (hpq : n <= q*p) (hq : 0 < q) (f1 : CNF (Fin p ⊕ Aux1)) (f2 : CNF (Fin q ⊕ Aux2)) :
  (chenFormula n p q hpq hq f1 f2).size = 2*n + f1.size + f2.size := by
  simp[chenFormula, linkAuxiliaries, CNF.size, combineFormulas, CNF.rename, chenH]
  grind


-- below 64, it falls to directEncoding. works. (case by case)
-- above 64, the added fourth root has no impact.

-- this is not the real bound from the paper, but is good enough for Thm1. a tighter bound would be hard
theorem chenEncodingBound : ∃c d, ∀n, (chenEncoding n).formula.size ≤ 2*n + c*n.sqrt ∧ (chenEncoding n).auxiliaries ≤ d*n.sqrt := by
  refine ⟨300, 300, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases Hn : n ≤ 64
    · rw[chenEncoding.eq_1]
      rw[dite_eq_left Hn]
      have hDE := DirectEncodingSize n
      simp[directAMO] at hDE
      rw[hDE]
      interval_cases n
      all_goals simp[Encoding.auxiliaries, Nat.sqrt, Nat.sqrt.iter, Nat.choose]
    · rw[chenEncoding.eq_1]
      rw[dite_eq_right Hn]
      simp only [chenCombinator]
      rw[chenFormulaSize]
      set p := sqrtP n
      set q := sqrtQ n
      have h4 : 4 <= n := by omega
      have Hp := ih p (sqrtP_lt n h4)
      have Hq := ih q (sqrtQ_lt n h4)
      have HpSize : (chenEncoding (sqrtP n)).formula.size ≤
          2 * sqrtP n + 300 * (sqrtP n).sqrt := by
        simpa [p] using Hp.1
      have HqSize : (chenEncoding (sqrtQ n)).formula.size ≤
          2 * sqrtQ n + 300 * (sqrtQ n).sqrt := by
        simpa [q] using Hq.1
      letI : Fintype (chenEncoding (sqrtP n)).Aux :=
        (chenEncoding (sqrtP n)).auxFintype
      letI : Fintype (chenEncoding (sqrtQ n)).Aux :=
        (chenEncoding (sqrtQ n)).auxFintype
      have HpAux : Fintype.card (chenEncoding (sqrtP n)).Aux ≤
          300 * (sqrtP n).sqrt := by
        simpa [Encoding.auxiliaries, p] using Hp.2
      have HqAux : Fintype.card (chenEncoding (sqrtQ n)).Aux ≤
          300 * (sqrtQ n).sqrt := by
        simpa [Encoding.auxiliaries, q] using Hq.2
      have hqp : q <= p := sqrtQ_le_sqrtP n h4
      have hp1 : p <= n.sqrt + 1 := sqrtP_le n
      have hs : 8 <= n.sqrt := Nat.le_sqrt.mpr (by omega)
      have hts : (n.sqrt + 1).sqrt * (n.sqrt + 1).sqrt <= n.sqrt + 1 := Nat.sqrt_le _
      have hsp : (sqrtP n).sqrt <= (n.sqrt + 1).sqrt :=
        Nat.sqrt_le_sqrt (sqrtP_le n)
      have hsq : (sqrtQ n).sqrt <= (n.sqrt + 1).sqrt :=
        Nat.sqrt_le_sqrt (le_trans (sqrtQ_le_sqrtP n h4) (sqrtP_le n))
      have ht3 : 3 * (n.sqrt + 1).sqrt ≤ n.sqrt + 1 := by
        have ht : 3 ≤ (n.sqrt + 1).sqrt := Nat.le_sqrt.mpr (by omega)
        have ht3' := Nat.mul_le_mul_right (n.sqrt + 1).sqrt ht
        omega
      -- The recursive formula and auxiliary overheads are absorbed by 300 * sqrt n.
      have key : 4 * (n.sqrt + 1) + 600 * (n.sqrt + 1).sqrt <= 300 * n.sqrt := by nlinarith
      have auxKey : 2 * (n.sqrt + 1) + 600 * (n.sqrt + 1).sqrt ≤ 300 * n.sqrt := by
        nlinarith
      constructor
      · omega
      · simp only [Encoding.auxiliaries, Fintype.card_sum, Fintype.card_fin]
        omega


-- the lemma actually mentions propagation completeness. we wont have it here because its too hard
