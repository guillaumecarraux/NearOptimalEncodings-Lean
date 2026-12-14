import Main.Main
import Main.ChenEncoding
import Main.Lemma1
import Main.Combinators

-- G is THE complete p-partite graph (p ≈ sixth root of n), each part containing q (cube root of n)
-- this means vertices from each part are only connected to all vertices from other parts

-- key insight: at most one edge is selected ↔ (a) AMO vertex from each part is selected and (b) AtMost2 parts contain a selected vertex

-- we can define our encoding using the projection lemma:

-- ME (Multipart Enc.) is not recursive! but uses generalized product encoding  (section 4)



-- we need a h, g,
-- def chenH (hpq : n <= q*p) (hq : 0 < q) : Fin n -> List (Fin p⊕Fin q) := fun x => [inl (chenRow hpq x), inr (chenCol hq x)]
-- h: what helpers are implied by x (=> 2 vertices touching an edge)


-- def chenG p q  : ((Fin p ⊕ Fin q) -> Bool) -> Prop := fun v => AMO p (v ∘ inl) ∧ AMO q (v ∘ inr)
-- g: define a condition on helpers (=> for all parts, AMO'(elements of parts, z_k), and AtMost2 of all z)
-- -> z_k are switches for parts. z is on if an element in the part is true

-- z_k can be anything, but the AM2 forces the smallest amount of z that work (only 1 when parts contain a true)

-- encoding for parts: needs to retrieve elements from a part easily. a function ? Fin p -> Fin q (first select part, then select element). seems good.

-- lets not define encoding directly, rather prove it exists and use some E as parameter

@[reducible] def Vertex (p q : Nat) := Fin p × Fin q
  deriving Fintype, DecidableEq

@[reducible] def Edge (p q : Nat) := Vertex p q × Vertex p q

open Sum (inr inl)


def indexEdges {p q n : Nat} (e : Fin n -> Edge p q) : Prop :=
  Function.Injective e ∧ (∀ i, (e i).1.1 < (e i).2.1)

-- 1. pairs of parts a < b
theorem card_lt_pairs (p : ℕ) :
    Fintype.card {x : Fin p × Fin p // x.1 < x.2} = p.choose 2 := by
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ a : Fin p, (∑ b : Fin p, if a < b then 1 else 0) = p - 1 - a := by
    intro a
    rw [← Finset.card_filter]
    rw [show Finset.univ.filter (fun b : Fin p => a < b) = Finset.Ioi a by ext b; simp,
        Fin.card_Ioi]
  simp_rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i => p - 1 - i) p).trans (sum_sub p)

-- 2. split an edge into (parts) × (indices inside parts)
def edgeEquiv (p q : ℕ) :
    {e : Edge p q // e.1.1 < e.2.1}
      ≃ {x : Fin p × Fin p // x.1 < x.2} × (Fin q × Fin q) where
  toFun e := (⟨(e.1.1.1, e.1.2.1), e.2⟩, (e.1.1.2, e.1.2.2))
  invFun x := ⟨((x.1.1.1, x.2.1), (x.1.1.2, x.2.2)), x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- 3. number of edges
theorem card_edges (p q : ℕ) :
    Fintype.card {e : Edge p q // e.1.1 < e.2.1}
      = p.choose 2 * q * q := by
  rw [Fintype.card_congr (edgeEquiv p q), Fintype.card_prod, card_lt_pairs,
      Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

-- since we have enough edges in the graph, we can build an injective function from variables to edges, where edges don't connect inside parts
theorem existsEdges {p q n : Nat} (Hn : n ≤ p.choose 2 * q * q) :
    ∃ e : Fin n -> Edge p q, indexEdges e := by
  have hcard : Fintype.card (Fin n) ≤
      Fintype.card {e : Edge p q // e.1.1 < e.2.1} := by
    rw [Fintype.card_fin, card_edges]; exact Hn
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => (g i).1, ?_, fun i => (g i).2⟩
  intro i j hij
  exact g.injective (Subtype.ext hij)

def ME_H {p q n : Nat} (e : Fin n -> Edge p q) :
    Fin n -> List (Vertex p q) := fun i => [(e i).1, (e i).2]

-- forall parts (indexed by k), check AMO with the following assignment. when asking for a vertex, assignment (part k, vertex v). when asking for z, return assignment of z_k. This is all very confusing, recall that its all functions.

-- determine which part were touched
def touched {p q : Nat} (α : Vertex p q → Bool) : Fin p → Bool :=
  fun k => (∃j, α (k,j) = true)

-- map (index in part + current z) into (vertex + z)
def partMap {p q : Nat} (k : Fin p) :
    Fin q ⊕ Unit → Vertex p q ⊕ Fin p :=
  Sum.elim (fun j => inl (k,j)) (fun _ => inr k)

-- give G1 for a given part.
-- a tricky part is to convert from 'current k', marked as Unit, to real index (Fin p). partMap helps doing this
def ME_Gk {p q : Nat} (k: Fin p)
    (α : Vertex p q ⊕ Fin p → Bool) : Prop :=
  AMO' q (α ∘ partMap k)

-- first part of g: all parts have AMO, and z_k flags it
def ME_G1 {p q : Nat} (α : (Vertex p q ⊕ Fin p) -> Bool) : Prop :=
  ∀ k, ME_Gk k α

/-when passing i to assignment∘inr, we pass (inr i) to assignment, which will compute what we want: the assignment for z-/
def ME_G2 {p q : Nat} (α : (Vertex p q ⊕ Fin p) -> Bool) : Prop :=
  AtMost2 p (α ∘ inr)

-- conjunct of G1 and G2
def ME_Gz {p q : Nat} (α : (Vertex p q ⊕ Fin p) -> Bool) : Prop :=
  (fConj ME_G1 ME_G2) α

-- real g we want, without g. it doesnt need AMO', but is equivalent to ME_gz
def ME_G {p q : Nat} (α : Vertex p q -> Bool) : Prop :=
  (∀k, AMO q fun j => α (k,j)) ∧ AtMost2 p (touched α)

--to match ME_Gz into ME_G, we need to move the z from the main variables to being aux variables:
def ShiftMainAux [Fintype Z] (E : Encoding (X := (V⊕Z)) f) :
  Encoding (X:=V) (fun tau => ∃ z, f (Sum.elim tau z)) :=
  letI := E.auxFintype
  ⟨Z⊕E.Aux,
  E.formula.rename (Sum.elim (Sum.elim inl (inr∘inl)) (inr∘inr)),
  by
    intros tau
    have HE := E.encodes
    simp[Encodes, evalRename] at *
    constructor
    · intros Hz
      have ⟨z, Hz⟩ := Hz
      specialize HE (Sum.elim tau z)
      have ⟨sigma, HE⟩  := HE.mp Hz
      refine ⟨Sum.elim z sigma, ?_⟩
      have key : Sum.elim tau (Sum.elim z sigma) ∘ Sum.elim (Sum.elim inl (inr ∘ inl)) (inr ∘ inr)
        = Sum.elim (Sum.elim tau z) sigma := by
        funext x
        rcases x with (a | a) | a <;> rfl
      rw [key]
      apply HE
    · rintro ⟨sigma,Hsigma⟩
      refine ⟨sigma∘inl, ?_⟩
      apply (HE _).mpr
      refine ⟨sigma∘inr, ?_⟩
      have key : Sum.elim (Sum.elim tau (sigma ∘ inl)) (sigma ∘ inr) =
        (Sum.elim tau sigma ∘ Sum.elim (Sum.elim inl (inr ∘ inl)) (inr ∘ inr)) := by
          funext x
          rcases x with (a | a) | a <;> rfl
      rw[key]
      apply Hsigma
  ⟩

-- is this trivial by setting z = touched k?
theorem ME_G_Equivalence {p q : Nat} (α : Vertex p q → Bool) :
    ME_G α ↔ ∃z, ME_Gz (Sum.elim α z) := by
  unfold ME_G ME_Gz
  constructor
  · rintro ⟨H1, H2⟩
    refine ⟨touched α, ?_⟩
    simp only[fConj, ME_G1, ME_G2, ME_Gk]
    constructor
    · intros k
      simp[AMO', partMap, touched]
      constructor
      · simp [Function.comp_def, Sum.elim_inl]
        apply H1
      · grind[touched, AtMost2]
    · simp only[Sum.elim_comp_inr]
      exact H2
  · rintro ⟨z, ⟨H1, H2⟩⟩
    simp only[partMap, ME_G1, ME_G2, ME_Gk] at *
    constructor
    unfold AMO' at H1
    simp [Function.comp_def, Sum.elim_inl] at H1
    · intros k
      specialize H1 k
      grind
    · simp only [Sum.elim_comp_inr] at H2
      simp[AMO', Function.comp_def, Sum.elim_inl] at H1
      simp [AtMost2, touched, AMO] at *
      grind

--> AM2 will not be done. We assume its existence (and bound)

-- we need q > 4 to have chenEncoding' to be valid

-- I want a formula that combines p different AMO, with different Aux variables. this is actually tricky, because i cannot really write its type. so i really need some combinator: comb (prev: CNF (Fin q⊕Aux)). main vars from
-- actually this should maybe be an encoding? yes an encoding of ME_G, with increasing p!

-- lets split encoding of each part:
def encG1 {p q : Nat} (E : Encoding (AMO' q)) :
    Encoding (X := (Vertex p q ⊕ Fin p)) ME_G1 :=
  letI := E.auxFintype
  ⟨Fin p × E.Aux,
   (List.finRange p).flatMap (fun k => E.formula.rename (Sum.elim (inl∘partMap k) (fun j => inr (k, j)))),
   by
    have Hencodes := E.encodes
    unfold ME_G1
    simp only [ME_Gk]
    unfold Encodes
    intro tau
    constructor
    · intro H
      classical
      let witness (k : Fin p) : E.Aux -> Bool :=
        Classical.choose ((Hencodes (tau ∘ partMap k)).mp (H k))
      refine ⟨fun x => witness x.1 x.2, ?_⟩
      rw [CNF.eval, List.all_flatMap, List.all_eq_true]
      intro k hk
      change (E.formula.rename
        (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)))).eval
        (Sum.elim tau (fun x => witness x.1 x.2)) = true
      rw [evalRename]
      have h : (Sum.elim tau (fun x => witness x.1 x.2)) ∘
          (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)) :
            (Fin q ⊕ Unit) ⊕ E.Aux →
              (Vertex p q ⊕ Fin p) ⊕ (Fin p × E.Aux)) =
          Sum.elim (tau ∘ partMap k) (witness k) := by
        funext x
        rcases x with y | j
        · rcases y with j | _
          · rfl
          · rfl
        · rfl
      rw [h]
      exact Classical.choose_spec ((Hencodes (tau ∘ partMap k)).mp (H k))
    · rintro ⟨sigma, Hsigma⟩
      intro k
      apply (Hencodes (tau ∘ partMap k)).mpr
      refine ⟨fun j => sigma (k, j), ?_⟩
      rw [CNF.eval, List.all_flatMap, List.all_eq_true] at Hsigma
      have Hk := Hsigma k (List.mem_finRange k)
      change (E.formula.rename
        (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)))).eval
        (Sum.elim tau sigma) = true at Hk
      rw [evalRename] at Hk
      have h : (Sum.elim tau sigma) ∘
          (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)) :
            (Fin q ⊕ Unit) ⊕ E.Aux →
              (Vertex p q ⊕ Fin p) ⊕ (Fin p × E.Aux)) =
          Sum.elim (tau ∘ partMap k) (fun j => sigma (k, j)) := by
        funext x
        rcases x with y | j
        · rcases y with j | _
          · rfl
          · rfl
        · rfl
      rw [h] at Hk
      exact Hk
   ⟩

def encG2 {p q : Nat} (E : Encoding (AtMost2 p)) :
    Encoding (X := (Vertex p q ⊕ Fin p)) ME_G2 :=
  letI := E.auxFintype
  ⟨E.Aux,
  E.formula.rename (Sum.map inr id),
  by
    have Hencode := E.encodes
    unfold ME_G2
    grind[encodesRename]
  ⟩

def encGz {p q : Nat} (E' : Encoding (AMO' q)) (E2 : Encoding (AtMost2 p)) :
    Encoding (X := (Vertex p q ⊕ Fin p)) ME_Gz :=
  ConjunctionCombinator (encG1 E') (encG2 E2)

def encG {p q : Nat} (Ez : Encoding (X := (Vertex p q ⊕ Fin p)) ME_Gz) :
    Encoding (X := Vertex p q) ME_G :=
  Encoding.congruent (fun tau => (ME_G_Equivalence tau).symm) (ShiftMainAux Ez)



-- what we want iencoding p times the same thing, each time with different Aux. so we need to put Aux somehow together
-- the only way I see is recursive ⊕.

-- theorem combineFormulasEncodesME_G (AM2Encoding : Encoding (AtMost2 n)): combineFormulas (...) AM2Encoding.formula

-- this is mostly intuitive: if I have AMO and AM2 in set S, then it also works for a subset of S'.
-- proof simply breaks it into cases
theorem ME_G_DownwardClosed {p q : Nat} :
    DownwardClosed (V := Vertex p q) ME_G := by
  unfold DownwardClosed ME_G
  intros S S' Hg
  have ⟨⟨Hamo1, Hamo2⟩, Hsubs⟩ := Hg
  clear Hg
  constructor
  · intros k i j Hij
    rcases Hamo1 k i j Hij with h | h <;> grind
  · intros i j k Hijk
    rcases Hamo2 i j k Hijk with h | h | h <;> grind[touched]


theorem ME_G_Himage {p q n : Nat} (e : Fin n -> Edge p q)
    (He : indexEdges e) :
    ∀ (tau : Fin n -> Bool) (Img : Vertex p q -> Bool),
      (∀ x, Img x = true ↔ ∃ i, tau i = true ∧ x ∈ (ME_H e) i) →
        (AMO n tau ↔ ME_G Img) := by
  intros tau img Himg
  constructor
  · grind[AMO, ME_G ,touched, indexEdges, AtMost2, ME_H]
  ·
    unfold ME_G at *
    simp only [ME_H] at Himg
    rintro ⟨H1, H2⟩ i j Hij
    simp only [AMO, AtMost2, touched] at H1 H2
    by_contra! Hcontra
    have Hinj := He.1
    have Horderi := He.2 i
    have Horderj := He.2 j
    have hi1 : img (e i).1 = true := by
      apply (Himg (e i).1).mpr
      refine ⟨i, Hcontra.1, ?_⟩
      simp
    have hi2 : img (e i).2 = true := by
      apply (Himg (e i).2).mpr
      refine ⟨i, Hcontra.1, ?_⟩
      simp
    have hj1 : img (e j).1 = true := by
      apply (Himg (e j).1).mpr
      refine ⟨j, Hcontra.2, ?_⟩
      simp
    have hj2 : img (e j).2 = true := by
      apply (Himg (e j).2).mpr
      refine ⟨j, Hcontra.2, ?_⟩
      simp
    have ti1 : decide (∃ j : Fin q, img ((e i).1.1, j) = true) = true := by
      exact decide_eq_true ⟨(e i).1.2, hi1⟩
    have ti2 : decide (∃ j : Fin q, img ((e i).2.1, j) = true) = true := by
      exact decide_eq_true ⟨(e i).2.2, hi2⟩
    have tj1 : decide (∃ k : Fin q, img ((e j).1.1, k) = true) = true := by
      exact decide_eq_true ⟨(e j).1.2, hj1⟩
    have tj2 : decide (∃ k : Fin q, img ((e j).2.1, k) = true) = true := by
      exact decide_eq_true ⟨(e j).2.2, hj2⟩
    let a := (e i).1.1
    let b := (e i).2.1
    let c := (e j).1.1
    let d := (e j).2.1
    have hab : a ≠ b := ne_of_lt (by simpa [a, b] using Horderi)
    have hc : c = a ∨ c = b := by
      by_contra! h
      have h2 := H2 a b c
        ⟨hab, Ne.symm h.1, Ne.symm h.2⟩
      simp [a, b, c, ti1, ti2, tj1] at h2
    have hd : d = a ∨ d = b := by
      by_contra! h
      have h2 := H2 a b d
        ⟨hab, Ne.symm h.1, Ne.symm h.2⟩
      simp [a, b, d, ti1, ti2, tj2] at h2
    have hca : c = a := by
      rcases hc with hca | hcb
      · exact hca
      · rcases hd with hda | hdb
        · omega
        · omega
    have hdb : d = b := by
      rcases hd with hda | hdb
      · omega
      · exact hdb
    have hca' : (e j).1.1 = (e i).1.1 := by
      simpa [a, c] using hca
    have hdb' : (e j).2.1 = (e i).2.1 := by
      simpa [b, d] using hdb
    change img ((e j).1.1, (e j).1.2) = true at hj1
    change img ((e j).2.1, (e j).2.2) = true at hj2
    have hfirst : (e i).1.2 = (e j).1.2 := by
      by_contra hneq
      rcases H1 a (e i).1.2 (e j).1.2 hneq with h | h
      · exact h (by simpa [a] using hi1)
      · exact h (by simpa [a, hca'] using hj1)
    have hsecond : (e i).2.2 = (e j).2.2 := by
      by_contra hneq
      rcases H1 b (e i).2.2 (e j).2.2 hneq with h | h
      · exact h (by simpa [b] using hi2)
      · exact h (by simpa [b, hdb'] using hj2)
    have heq : e i = e j := by
      apply Prod.ext
      · apply Prod.ext
        · exact hca.symm
        · exact hfirst
      · apply Prod.ext
        · exact hdb.symm
        · exact hsecond
    exact Hij (Hinj heq)








def multipartiteEncoding {p q n : Nat} (E' : Encoding (AMO' q))
    (E2 : Encoding (AtMost2 p)) (e : Fin n -> Edge p q)
    (He : indexEdges e) : Encoding (AMO n) :=
  let phiEnc := (encG (encGz E' E2))
  letI := phiEnc.auxFintype
  ⟨Vertex p q ⊕ phiEnc.Aux,
  linkAuxiliaries phiEnc.formula (ME_H e),
  projectionLemma (AMO n) (ME_H e) ME_G phiEnc.formula ME_G_DownwardClosed phiEnc.encodes (ME_G_Himage e He)⟩

-- open Classical in


-- we have s =: √(2n) vertices in the graph. split in: p parts of q elements
-- q := ³√n
-- p := s/q +2

-- if we can prove there exists a cube larger than l, then Nat.find can provide the smallest one


theorem encG1Size (p q : Nat) (E : Encoding (AMO' q)) :
    (@encG1 p q E).formula.size = p * E.formula.size := by
  change List.length ((List.finRange p).flatMap
      (fun k => E.formula.rename
        (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j))))) =
      p * E.formula.size
  rw [List.length_flatMap]
  have hlen : ∀ k : Fin p,
      List.length (E.formula.rename
        (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)))) =
      E.formula.size := by
    intro k
    change List.length (E.formula.rename
        (Sum.elim (inl ∘ partMap k) (fun j => inr (k, j)))) =
      List.length E.formula
    exact sizeRename _ _
  simp_rw [hlen]
  simp [List.length_finRange]

theorem encG2Size {p q : Nat} (E : Encoding (AtMost2 p)) :
    (@encG2 p q E).formula.size = E.formula.size := by
  change (E.formula.rename (Sum.map inr id)).size = E.formula.size
  exact sizeRename _ _

theorem encGzSize {p q : Nat}
    (E' : Encoding (AMO' q)) (E2 : Encoding (AtMost2 p)) :
    (encGz E' E2).formula.size =
      p * E'.formula.size + E2.formula.size := by
  change ((@encG1 p q E').formula.rename (Sum.elim inl (inr ∘ inl)) ++
    (@encG2 p q E2).formula.rename (Sum.elim inl (inr ∘ inr))).size =
      p * E'.formula.size + E2.formula.size
  rw [CNF.size, List.length_append]
  let f1 : ((Vertex p q ⊕ Fin p) ⊕ (@encG1 p q E').Aux) →
      ((Vertex p q ⊕ Fin p) ⊕
        ((@encG1 p q E').Aux ⊕ (@encG2 p q E2).Aux)) :=
    Sum.elim inl (inr ∘ inl)
  let f2 : ((Vertex p q ⊕ Fin p) ⊕ (@encG2 p q E2).Aux) →
      ((Vertex p q ⊕ Fin p) ⊕
        ((@encG1 p q E').Aux ⊕ (@encG2 p q E2).Aux)) :=
    Sum.elim inl (inr ∘ inr)
  have h1 : List.length ((@encG1 p q E').formula.rename f1) =
      (@encG1 p q E').formula.size := by
    change ((@encG1 p q E').formula.rename f1).size =
      (@encG1 p q E').formula.size
    exact @sizeRename
      ((Vertex p q ⊕ Fin p) ⊕ (@encG1 p q E').Aux)
      ((Vertex p q ⊕ Fin p) ⊕
        ((@encG1 p q E').Aux ⊕ (@encG2 p q E2).Aux))
      f1 (@encG1 p q E').formula
  have h2 : List.length ((@encG2 p q E2).formula.rename f2) =
      (@encG2 p q E2).formula.size := by
    change ((@encG2 p q E2).formula.rename f2).size =
      (@encG2 p q E2).formula.size
    exact @sizeRename
      ((Vertex p q ⊕ Fin p) ⊕ (@encG2 p q E2).Aux)
      ((Vertex p q ⊕ Fin p) ⊕
        ((@encG1 p q E').Aux ⊕ (@encG2 p q E2).Aux))
      f2 (@encG2 p q E2).formula
  rw [h1, h2]
  rw [encG1Size p q E', encG2Size (p := p) (q := q) E2]

theorem encGSize {p q : Nat}
    (Ez : Encoding (X := (Vertex p q ⊕ Fin p)) ME_Gz) :
    (encG Ez).formula.size = Ez.formula.size := by
  exact sizeRename _ _

theorem multipartiteEncodingAuxiliaries {p q n : Nat}
    (E' : Encoding (AMO' q)) (E2 : Encoding (AtMost2 p))
    (e : Fin n -> Edge p q) (He : indexEdges e) :
    (multipartiteEncoding E' E2 e He).auxiliaries =
      p * q + p * E'.auxiliaries + p + E2.auxiliaries := by
  letI := E'.auxFintype
  letI := E2.auxFintype
  change Fintype.card (Vertex p q ⊕
    (Fin p ⊕ ((Fin p × E'.Aux) ⊕ E2.Aux))) = _
  simp [Encoding.auxiliaries, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega


-- we dont choose p, q here. this will be too annoying, we simply pick 2 valid p and q
theorem Theorem1_param :
  ∃ (c d : Nat), ∀ {p q n: Nat} (Hpq: n ≤ (p.choose 2) * q*q)
    (E2 : Encoding (AtMost2 p)), ∃enc : Encoding (AMO n),
  enc.formula.size ≤ 2*n + p*(2*q + c*Nat.sqrt q) + E2.formula.size ∧
    enc.auxiliaries ≤ p*q + p*d*Nat.sqrt q + p + E2.auxiliaries := by
  obtain ⟨c, d, hprime⟩ := Lemma1
  refine ⟨c, d, ?_⟩
  intro p q n Hpq E2
  obtain ⟨Eprime, hEprime⟩ := hprime q
  obtain ⟨e, He⟩ := existsEdges Hpq
  let enc := multipartiteEncoding Eprime E2 e He
  refine ⟨enc, ?_⟩
  constructor
  · change (linkAuxiliaries (encG (encGz Eprime E2)).formula (ME_H e)).size ≤
      2 * n + p * (2 * q + c * Nat.sqrt q) + E2.formula.size
    rw [linkAuxiliariesSize]
    have hsum : ((List.finRange n).map (fun x => (ME_H e x).length)).sum = 2 * n := by
      simp [ME_H, List.length_cons, List.length_nil, List.length_finRange]
      omega
    rw [hsum]
    rw [encGSize (p := p) (q := q) (encGz Eprime E2)]
    rw [encGzSize Eprime E2]
    have hsizes : Eprime.formula.size ≤ 2 * q + c * Nat.sqrt q :=
      hEprime.1
    have hpart : p * Eprime.formula.size ≤
        p * (2 * q + c * Nat.sqrt q) :=
      Nat.mul_le_mul_left p hsizes
    omega
  · rw [multipartiteEncodingAuxiliaries]
    have hpart : p * Eprime.auxiliaries ≤ p * d * Nat.sqrt q := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left p hEprime.2
    omega


theorem Theorem1 :
  exists (c d: Nat), ∀ {n}, ∃enc : Encoding (AMO n),
  enc.formula.size ≤ 2*n + 2*(2*n).sqrt + c * cbrt n ∧
    enc.auxiliaries ≤ (2*n).sqrt + d * cbrt n := sorry
  -- simply apply q := cbrt n, s := (2n).sqrt + 1 and p := s/q + 2 from previous version
