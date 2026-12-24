module

public import DCH.Kinetic.EpochHistory

/-! Historical-size epoch operations over stable handles. Capacities and
rank bounds follow from the history count in the public state invariant. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Cslib.Algorithms.Lean

structure EpochState (K H : Type) {D} (A : Instance H D) (j : ℕ) (t : ℝ) where
  layer : Layer K A t (epochHeight j)
  directory : Directory (epochHeight j)

def EpochState.OK {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) (n : ℕ) :=
  s.layer.OK P ∧ EpochHistory P (degree j) n s.layer ∧
    s.directory.OK (fun r => P.lines (s.layer.blocks.get r)) (fun r => P.weight (s.layer.blocks.get r))

def EpochState.credit {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) :=
  handleCredit P s.layer (degreeLog j) (rankBudget j) (blockCap j)

def EpochState.empty {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ) : EpochState K H A j t :=
  ⟨emptyLayer P A t _,emptyDirectory _⟩

theorem EpochState.empty_valid {K H D} (P : Primary K) (A : Instance H D) (j : ℕ) (t : ℝ) :
    (EpochState.empty P A j t).OK P 0 ∧ (EpochState.empty P A j t).credit P = 0 := by
  obtain ⟨s,_,d⟩ := empty_layer_ok P A t (epochHeight j)
  exact ⟨⟨s,empty_history ..,d⟩,empty_credits ..⟩

def EpochState.insert {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t) (a : Point) :
    TimeM ℕ (Option (EpochState K H A j t × Address)) :=
  let z := insertLine P s.layer s.directory (degree j) a
  ⟨z.ret.map (fun (l,d,i) => (⟨l,d⟩,i)),z.time⟩

theorem EpochState.insert_ok {K H D j t} {A : Instance H D} (P : Primary K) (s : EpochState K H A j t)
    {n} (ok : s.OK P n) (a : Point) (fresh : a ∉ s.layer.live P) (large : 256 ≤ j) (cap : n+1 ≤ 2^(j+1)) :
    let out := s.insert P a
    ∃ v i, out.ret = some (v,i) ∧ v.OK P (n+1) ∧ v.layer.live P = Insert.insert a (s.layer.live P) ∧
      (∃ c, v.directory.cells i = some c ∧ c.line = a ∧ c.live = true) ∧
      out.time+v.credit P ≤ s.credit P + 3000*(A.factor+P.factor+1)*j := by
  let g := degree j
  let p := degreeLog j
  let B := blockCap j
  let h := epochHeight j
  obtain ⟨sc,room,alloc,fit,height⟩ := epoch_fit P s.layer ok.1 n ok.2.1 large cap a
  have hv := (epoch_scales large).1
  obtain ⟨v,d,i,run,valid,live,dir,id⟩ := insert_directory P s.layer s.directory ok.1 ok.2.2 a fresh g B sc room alloc
  obtain ⟨v',d',i',run',cost⟩ := insertLine_credit P s.layer s.directory ok.1 ok.2.2 a fresh p (rankBudget j) B hv
    sc room alloc fit height
  change (insertLine P s.layer s.directory g a).ret = some (v',d',i') at run'
  obtain ⟨eq₁,eq₂'⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans run'))
  obtain ⟨eq₂,eq₃⟩ := Prod.mk.inj eq₂'
  subst v'; subst d'; subst i'
  have okLayer : (s.layer.insert P g a).ret = some v := by
    cases src : (s.layer.insert P g a).ret with
    | none => simp [insertLine,src] at run
    | some l =>
      cases chosen : (plan g s.layer.ranks).retired++s.layer.free with
      | nil => simp [insertLine,src,chosen] at run
      | cons r free =>
        simp only [insertLine,src,chosen,Option.some.injEq,Prod.mk.injEq] at run
        rw [run.1]
  let state : EpochState K H A j t := ⟨v,d⟩
  refine ⟨state,i,by simp [EpochState.insert,run,g,state],⟨valid,inserted_history P g n s.layer v a ok.1 ok.2.1 okLayer,dir⟩,
    live,id,?_⟩
  have core := epoch_insert_budget P A large
  have extra : handleUnit h*(rankBudget j+1) ≤ 250*j := by
    have ⟨_,ht,_,hr,_⟩ := epoch_scales large
    change h ≤ 4*(p+1) at ht
    change (p+1)*(rankBudget j+1) ≤ 6*j at hr
    have hunit : handleUnit h ≤ 41*(p+1) := by unfold handleUnit; omega
    nlinarith [Nat.mul_le_mul_right (rankBudget j+1) hunit]
  have deg := (epoch_scales large).2.2.2.2
  change g ≤ j at deg
  let W := joinUnit P p+issue P A h B
  change W*(rankBudget j+1)+g+P.factor+2 ≤ 2500*(A.factor+P.factor+1)*j at core
  change (insertLine P s.layer s.directory g a).time+handleCredit P v p (rankBudget j) B ≤
    handleCredit P s.layer p (rankBudget j) B+(W+handleUnit h)*(rankBudget j+1)+2*g+P.factor+2 at cost
  change (insertLine P s.layer s.directory g a).time+handleCredit P v p (rankBudget j) B ≤
    handleCredit P s.layer p (rankBudget j) B + _
  nlinarith

end DCH.Kinetic
