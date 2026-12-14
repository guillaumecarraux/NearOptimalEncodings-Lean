import Main.Main
import Main.ChenEncoding

-- we have to create a custom encoding, derived from chen:
-- formula is Chen ∧ (¬r ∧ z, for all rows r)

 open Sum (inr inl)

def directEncoding' n : CNF ((Fin n ⊕ Unit) ⊕ Empty) :=
  directEncoding.rename (Sum.elim (inl ∘ inl) inr) ++
    (List.finRange n).map (fun i =>
      [Lit.neg (inl (inl i)), Lit.pos (inl (inr ()))])

theorem directEncoding'Encodes n : Encodes (directEncoding' n) (AMO' n) := by
  intro tau
  constructor
  · intro Hamo
    unfold AMO' at Hamo
    obtain ⟨Hamo1, Hamo2⟩ := Hamo
    obtain ⟨sigma, Hsigma⟩ := (directEncodingEncodes n (tau∘inl)).mp Hamo1
    refine ⟨sigma, ?_⟩
    unfold directEncoding' at *
    rw [evalAppend, Bool.and_eq_true_iff]
    constructor
    · rw [evalRename]
      have h : (Sum.elim tau sigma) ∘
          (Sum.elim (inl ∘ inl) inr :
            Fin n ⊕ Empty → (Fin n ⊕ Unit) ⊕ Empty) =
          Sum.elim (tau∘inl) sigma := by
        funext x
        cases x <;> rfl
      rw [h]
      exact Hsigma
    · simp [CNF.eval]
      intro i
      cases Hamo2 i with
      | inl Hnot =>
        simp [Clause.eval, Lit.eval]
        cases h : tau (inl i) with
        | false => exact Or.inl rfl
        | true => exact (Hnot (by simpa [Function.comp_apply] using h)).elim
      | inr Hz =>
        simp [Clause.eval, Lit.eval]
        exact Or.inr Hz
  · rintro ⟨sigma, Hsigma⟩
    unfold directEncoding' at Hsigma
    rw [evalAppend, Bool.and_eq_true_iff] at Hsigma
    have Hbase := Hsigma.1
    rw [evalRename] at Hbase
    have h : (Sum.elim tau sigma) ∘
        (Sum.elim (inl ∘ inl) inr :
          Fin n ⊕ Empty → (Fin n ⊕ Unit) ⊕ Empty) =
        Sum.elim (tau∘inl) sigma := by
      funext x
      cases x <;> rfl
    rw [h] at Hbase
    unfold AMO'
    constructor
    · exact (directEncodingEncodes n (tau∘inl)).mpr ⟨sigma, Hbase⟩
    · intro i
      by_cases Hi : (tau∘inl) i = true
      · right
        have Hextra : ∀ x ∈
            (List.finRange n).map
              (fun j => [Lit.neg (inl (inl j)), Lit.pos (inl (inr ()))]),
            Clause.eval (Sum.elim tau sigma) x = true := by
          simpa [CNF.eval, List.all_eq_true] using Hsigma.2
        let clause : Clause ((Fin n ⊕ Unit) ⊕ Empty) :=
          [Lit.neg (inl (inl i)), Lit.pos (inl (inr ()))]
        have Hmem : clause ∈
            (List.finRange n).map
              (fun j => [Lit.neg (inl (inl j)), Lit.pos (inl (inr ()))]) := by
          apply List.mem_map.mpr
          exact ⟨i, List.mem_finRange i, rfl⟩
        specialize Hextra clause Hmem
        simp [clause, Clause.eval, Lit.eval] at Hextra
        cases Hextra with
        | inl Hfalse =>
          have Htrue : tau (inl i) = true := by
            simpa [Function.comp_apply] using Hi
          rw [Htrue] at Hfalse
          cases Hfalse
        | inr Hz => exact Hz
      · left
        simpa [Function.comp_apply] using Hi

theorem directEncoding'Size n :
    (directEncoding' n).size = n.choose 2 + n := by
  simp only [directEncoding', CNF.size, List.length_append, List.length_map]
  change (directEncoding.rename (Sum.elim (inl ∘ inl) inr)).size +
      (List.finRange n).length = n.choose 2 + n
  rw [sizeRename]
  rw [← DirectEncodingSize n]
  simp [directAMO, CNF.size]

-- main: n+unit, aux: (V+W)+(Aux1+Aux2)
def chenEncoding' n (Hn : n > 64) : Encoding (AMO' n) :=
  let p := sqrtP n
  let q := sqrtQ n

  let hq := sqrtQ_pos n (by omega)
  let hpq := sqrtPQ_enough n

  let E1 := chenEncoding p
  let E2 := chenEncoding q

  letI := E1.auxFintype
  letI := E2.auxFintype

  -- let chen := chenCombinator n p q (sqrtPQ_enough n) (sqrtQ_pos n (by omega)) E1 E2

  let f := chenFormula n p q (sqrtPQ_enough n) (sqrtQ_pos n (by omega)) E1.formula E2.formula

  -- what are the subformulas ? can I simply use an encoding? I think I could!
  -- if I do, they would give me a sigma. but i dont care about their sigma, i care about chen's sigma! good. i think

  let base := f.rename (Sum.elim (inl ∘ inl) inr)

  let extra := (List.finRange p).map (fun r =>
    [ Lit.neg ((inr ∘ inl ∘ inl) r),
      Lit.pos ((inl ∘ inr) ()) ])

  have Hf : Encodes f (AMO n) :=
    chenStepCorrect hpq hq (combineFormulas E1.formula E2.formula)
      (combinedFormulasEncodesChenG E1.formula E2.formula E1.encodes E2.encodes)

  -- I need a real witness x for the rows, so i cant just use a random sigma linking aux variables. i need a specific sigma.
  -- lesson: i cant use chenCombinator

  ⟨
  (Fin p⊕Fin q)⊕(E1.Aux⊕E2.Aux),
  base ++ extra,
  by
    intros tau
    set Img := fun x => decide (∃ i, (tau∘inl) i = true ∧ x ∈ chenH hpq hq i)
    have Himg : ∀ x, Img x = true ↔ ∃ i, (tau∘inl) i = true ∧ x ∈ chenH hpq hq i := by intro x; simp [Img]

    constructor
    -- I need to build the img
    · intros Hamo
      -- I need chenG Img
      unfold AMO' at Hamo
      have ⟨Hamo1, Hamo2⟩ := Hamo
      have Hg := (ChenHimage (tau∘inl) Img Himg).mp Hamo1
      obtain ⟨sigma, HsigmaV, HsigmaF⟩ :=
        LA_complete (combineFormulas E1.formula E2.formula) (chenH hpq hq)
          (chenG p q) (combinedFormulasEncodesChenG E1.formula E2.formula E1.encodes E2.encodes)
          (tau∘inl) Img Himg Hg
      refine ⟨sigma, ?_⟩
      rw [evalAppend, Bool.and_eq_true_iff]
      constructor
      · rw [evalRename]
        have h : (Sum.elim tau sigma) ∘
            (Sum.elim (inl ∘ inl) inr :
              Fin n ⊕ ((Fin p ⊕ Fin q) ⊕ (E1.Aux ⊕ E2.Aux)) →
              (Fin n ⊕ Unit) ⊕ ((Fin p ⊕ Fin q) ⊕ (E1.Aux ⊕ E2.Aux))) =
            Sum.elim (tau∘inl) sigma := by
          funext x
          cases x <;> rfl
        rw [h]
        exact HsigmaF
      · simp [extra, CNF.eval]
        intro r
        by_cases Hrow : sigma (inl (inl r)) = true
        · have HimgRow : Img (inl r) = true := by
            rw [← HsigmaV]
            exact Hrow
          obtain ⟨i, Hi, -⟩ := (Himg (inl r)).mp HimgRow
          cases Hamo2 i with
          | inl Hnot => exact (Hnot Hi).elim
          | inr Hz =>
            simpa [Clause.eval, Lit.eval, Hrow, Function.comp_apply] using Hz
        · simp [Clause.eval, Lit.eval, Hrow]

    · rintro ⟨sigma, Hsigma⟩
      rw [evalAppend, Bool.and_eq_true_iff] at Hsigma
      have Hbase := Hsigma.1
      rw [evalRename] at Hbase
      have h : (Sum.elim tau sigma) ∘
          (Sum.elim (inl ∘ inl) inr :
            Fin n ⊕ ((Fin p ⊕ Fin q) ⊕ (E1.Aux ⊕ E2.Aux)) →
            (Fin n ⊕ Unit) ⊕ ((Fin p ⊕ Fin q) ⊕ (E1.Aux ⊕ E2.Aux))) =
          Sum.elim (tau∘inl) sigma := by
        funext x
        cases x <;> rfl
      rw [h] at Hbase
      have Hamo1 := (Hf (tau∘inl)).mpr ⟨sigma, Hbase⟩
      unfold AMO'
      constructor
      · exact Hamo1
      · intro i
        by_cases Hi : (tau∘inl) i = true
        · right
          have Hrow := LA_sound (combineFormulas E1.formula E2.formula)
            (chenH hpq hq) Hbase i Hi (inl (chenRow hpq i)) (by simp [chenH])
          have HextraAll : extra.all (Clause.eval (Sum.elim tau sigma)) = true := by
            simpa [CNF.eval] using Hsigma.2
          simp [extra, List.all_map] at HextraAll
          specialize HextraAll (chenRow hpq i)
          simp [Clause.eval, Lit.eval, Hrow] at HextraAll
          exact HextraAll
        · left
          simpa [Function.comp_apply] using Hi
  ⟩

theorem chenEncoding'Auxiliaries (n : Nat) (Hn : n > 64) :
    (chenEncoding' n Hn).auxiliaries =
      sqrtP n + sqrtQ n + (chenEncoding (sqrtP n)).auxiliaries +
        (chenEncoding (sqrtQ n)).auxiliaries := by
  let E1 := chenEncoding (sqrtP n)
  let E2 := chenEncoding (sqrtQ n)
  letI := E1.auxFintype
  letI := E2.auxFintype
  change Fintype.card ((Fin (sqrtP n) ⊕ Fin (sqrtQ n)) ⊕ (E1.Aux ⊕ E2.Aux)) = _
  simp [Encoding.auxiliaries, E1, E2, Fintype.card_sum, Fintype.card_fin]
  omega



-- there exists a c, s.t. forall n,
theorem Lemma1 : ∃c d, ∀ n, ∃ (enc: Encoding (AMO' n)),
    enc.formula.size ≤ 2*n + c*n.sqrt ∧ enc.auxiliaries ≤ d*n.sqrt := by
  obtain ⟨cChen, dChen, hChen⟩ := chenEncodingBound
  refine ⟨cChen + 306, dChen + 3, ?_⟩
  intro n
  by_cases Hn : n ≤ 64
  · let enc : Encoding (AMO' n) :=
      ⟨Empty, directEncoding' n, directEncoding'Encodes n⟩
    refine ⟨enc, ?_⟩
    constructor
    · change (directEncoding' n).size ≤ _
      rw [directEncoding'Size]
      have hDirect : n.choose 2 + n ≤ 2 * n + 300 * n.sqrt := by
        interval_cases n
        all_goals simp [Nat.sqrt, Nat.sqrt.iter, Nat.choose]
      nlinarith
    · simp [enc, Encoding.auxiliaries]
  · refine ⟨chenEncoding' n (by omega), ?_⟩
    constructor
    · simp only [chenEncoding', CNF.size, List.length_append, List.length_map]
      change ((chenFormula n (sqrtP n) (sqrtQ n) (sqrtPQ_enough n)
        (sqrtQ_pos n (by omega)) (chenEncoding (sqrtP n)).formula
        (chenEncoding (sqrtQ n)).formula).rename
          (Sum.elim (inl ∘ inl) inr)).size +
        (List.finRange (sqrtP n)).length ≤ _
      rw [sizeRename, chenFormulaSize]
      simp [List.length_finRange]
      set p := sqrtP n
      set q := sqrtQ n
      set s := n.sqrt
      have h4 : 4 ≤ n := by omega
      have hp : p ≤ s + 1 := sqrtP_le n
      have hq : q ≤ p := sqrtQ_le_sqrtP n h4
      have hpChen := hChen p
      have hqChen := hChen q
      have hs : 8 ≤ s := Nat.le_sqrt.mpr (by omega)
      have ht : (s + 1).sqrt * (s + 1).sqrt ≤ s + 1 := Nat.sqrt_le _
      have h2t : 2 * (s + 1).sqrt ≤ s := by nlinarith
      have hpSqrt : p.sqrt ≤ (s + 1).sqrt := Nat.sqrt_le_sqrt hp
      have hqSqrt : q.sqrt ≤ (s + 1).sqrt := Nat.sqrt_le_sqrt (by omega)
      have hRecursive :
          cChen * (p.sqrt + q.sqrt) ≤ cChen * s := by nlinarith
      have hRows : 3 * p + 2 * q ≤ 306 * s := by omega
      nlinarith [hpChen.1, hqChen.1]
    · change (chenEncoding' n (by omega)).auxiliaries ≤ _
      rw [chenEncoding'Auxiliaries]
      have h4 : 4 ≤ n := by omega
      have hs : 8 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      have ht : (n.sqrt + 1).sqrt * (n.sqrt + 1).sqrt ≤ n.sqrt + 1 :=
        Nat.sqrt_le _
      have h2t : 2 * (n.sqrt + 1).sqrt ≤ n.sqrt := by nlinarith
      have hp : sqrtP n ≤ n.sqrt + 1 := sqrtP_le n
      have hq : sqrtQ n ≤ sqrtP n := sqrtQ_le_sqrtP n h4
      have hsp : (sqrtP n).sqrt ≤ (n.sqrt + 1).sqrt :=
        Nat.sqrt_le_sqrt hp
      have hsq : (sqrtQ n).sqrt ≤ (n.sqrt + 1).sqrt :=
        Nat.sqrt_le_sqrt (le_trans hq hp)
      have hChenP := (hChen (sqrtP n)).2
      have hChenQ := (hChen (sqrtQ n)).2
      have hRecursive :
          dChen * ((sqrtP n).sqrt + (sqrtQ n).sqrt) ≤ dChen * n.sqrt := by
        nlinarith
      have hRows : sqrtP n + sqrtQ n ≤ 3 * n.sqrt := by omega
      nlinarith
