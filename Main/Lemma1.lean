import Main.Main
import Main.ChenEncoding

-- we have to create a custom encoding, derived from chen:
-- formula is Chen ∧ (¬r ∧ z, for all rows r)

 open Sum (inr inl)

-- this is wrong. I cant use chenEncoding as a black box..
-- that might be a lot of work TODO
-- -> check proof of lemma1 in appendix
-- I might need to redo all of chen's work.

-- todo also add a direct encoding for n ≤ 64.


-- rebuild this completely: define it from chenFormula. and reprove it as we did for Chen. this will make Aux type easier too.
-- this below is ugly af




-- main: n+unit, aux: (V+W)+(Aux1+Aux2)
def chenEncoding' n (Hn : n > 64) : Encoding (AMO' n) :=
  let p := sqrtP n
  let q := sqrtQ n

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

  -- I need a real witness x for the rows, so i cant just use a random sigma linking aux variables. i need a specific sigma.
  -- lesson: i cant use chenCombinator

  ⟨
  (Fin p⊕Fin q)⊕(E1.Aux⊕E2.Aux),
  base ++ extra,
  by sorry
    -- first prove projection. then this is similar
  ⟩



-- there exists a c, s.t. forall n,
theorem Lemma1 : ∃c, ∀ n, ∃ (enc: Encoding (AMO' n)), enc.formula.size ≤ 2*n + c*n.sqrt /-∧ enc.auxiliaries ≤ d*n.sqrt-/ :=  by sorry
  -- refine ⟨chenEncoding' n (by omega), ?_⟩
  -- simp[chenEncoding']
  -- constructor
  -- · refine ⟨301, ?_⟩
  --   simp[CNF.size, CNF.rename]
  --   have h := chenEncodingBound n
  --   rw[chenEncoding.eq_1] at h
  --   rw[dite_eq_right] at h
  --   simp[CNF.size] at h
  --   set p := sqrtP n
  --   have hp : p <= n.sqrt := sorry -- unfortunately this is wrong. but not far. we could also add a constant to the statement. (=> big O)

  --   omega
  --   omega
  -- · simp[Encoding.auxiliaries, chenCombinator]
  --   -- this is the same stuff as in chen Bound.
  --   sorry
