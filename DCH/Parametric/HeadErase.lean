module

public import DCH.Parametric.HeadBudget

/-! External deletion reads the owner through the stable address. It
performs a checked primary deletion once and writes the updated block
back to the same rank. The report carries the actual exposed interval. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic BlockState JoinDelete Merger Tournament Cslib.Algorithms.Lean Finset
open scoped Classical

structure Deletion {σ} (rep : σ → Inputs → LocatorTable → Prop) (h : ℕ) where
  head : Head rep h
  slot : Route h
  point : Point
  old : Block rep
  hit : Bool
  exposed : List Point

def Head.Owned {σ rep h} (s : Head (σ := σ) rep h) :=
  s.directory.OK (fun j => (s.blocks.get j).lines) (fun j => (s.blocks.get j).weight)

def Head.erase {σ ops rep φ C h} (hs : Spec (σ := σ) ops rep φ C) (s : Head rep h) (ok : s.Owned)
    (i : Address) : TimeM ℕ (Option (Deletion rep h)) :=
  match cell : s.directory.cells i with
  | none => ⟨none,1⟩
  | some c =>
    if live : c.live then
      let b := s.blocks.get c.slot
      let mem := (ok.points c.slot c.line).2 ⟨i,c,cell,rfl,live,rfl⟩
      let out := Outer.erase hs b c.line mem
      let changed := s.blocks.put c.slot out.block
      ⟨some ⟨{s with blocks := changed.ret,directory := s.directory.kill i},c.slot,c.line,b,out.hit,out.exposed⟩,
        (h+1)+out.time+changed.time+3⟩
    else ⟨none,1⟩

theorem erase_detailed {σ ops rep φ C H D j t} (hs : Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (n : ℕ) (ok : s.OK (primary hs) n) (mon : Monotone D)
    (i : Address) (c : Cell (epochHeight j)) (cell : s.directory.cells i = some c) (live : c.live = true)
    (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) :
    let P := primary hs
    let b := s.layer.blocks.get c.slot
    let out := (Head.project s).erase hs ok.2.2 i
    ∃ (v : EpochState (Block rep) H A j t) (hit : Bool) (fresh : List Point),
      out.ret = some ⟨Head.project v,c.slot,c.line,b,hit,fresh⟩ ∧ v.OK P n ∧
      v.layer.live P = (s.layer.live P).erase c.line ∧
      (hit = true ↔ c.line ∈ UpperChain b.lines) ∧ fresh = newlyVisible b.lines (b.lines.erase c.line) ∧
      v.layer.ranks = s.layer.ranks ∧
      (∀ r, (v.layer.blocks.get r).lines = if r=c.slot then b.lines.erase c.line else (s.layer.blocks.get r).lines) ∧
      (∀ r, P.weight (v.layer.blocks.get r) = P.weight (s.layer.blocks.get r)) ∧
      out.time+outerCredit P v ≤ outerCredit P s + 500*(A.factor+P.factor+1)*(j+1)+A.factor*(D (2*blockCap j)+1) := by
  let P := primary hs
  let b := s.layer.blocks.get c.slot
  let z := s.layer.eraseAt P c.slot c.line
  let v : EpochState (Block rep) H A j t := ⟨z.ret,s.directory.kill i⟩
  let mem : c.line ∈ b.lines := (ok.2.2.points c.slot c.line).2 ⟨i,c,cell,rfl,live,rfl⟩
  let edit := Outer.erase hs b c.line mem
  have geometry := erase_ok hs b c.line mem
  have result : (s.erase P i).ret = some v := by simp [EpochState.erase,deleteHandle,cell,live,v,z]
  obtain ⟨v',ran,good,live',cost⟩ := s.erase_ok P ok mon i c cell live large cap
  have eq := Option.some.inj (ran.symm.trans result)
  subst v'
  have weights (r) : P.weight (v.layer.blocks.get r) = P.weight (s.layer.blocks.get r) := by
    rw [show v.layer.blocks.get r = _ from s.layer.blocks.get_put c.slot r (P.erase b c.line).ret]
    split
    next same => exact same ▸ P.erase_weight b c.line mem
    next => rfl
  have reserveEq := rank_reserve_congr P.weight v.layer.blocks.get s.layer.blocks.get weights s.layer.ranks (rankBudget j)
  have fields (r) : (v.layer.blocks.get r).lines = if r=c.slot then b.lines.erase c.line else (s.layer.blocks.get r).lines := by
    rw [show v.layer.blocks.get r = _ from s.layer.blocks.get_put c.slot r (P.erase b c.line).ret]
    split
    next => exact P.erase_set b c.line mem
    next => rfl
  refine ⟨v,edit.hit,edit.exposed,?_,good,live',geometry.1,geometry.2.1,rfl,fields,weights,?_⟩
  · simp only [Head.erase,Head.project]
    split
    next hn => simp [cell] at hn
    next ci he =>
      obtain rfl := Option.some.inj (he.symm.trans cell)
      simp only [live,↓reduceDIte]
      rfl
  · have pay : ((Head.project s).erase hs ok.2.2 i).time ≤ (s.erase P i).time := by
      simp only [Head.erase,Head.project,EpochState.erase,deleteHandle,cell,live,↓reduceIte]
      split
      next hn => simp [cell] at hn
      next ci he =>
        obtain rfl := Option.some.inj (he.symm.trans cell)
        simp only [live,↓reduceDIte]
        simp only [Outer.erase,Layer.eraseAt,Cache.put_time,P]
        omega
    change _+(v.credit P+18*reserve P.weight (rankBudget j) (rankData v.layer.blocks.get s.layer.ranks)) ≤
      (s.credit P+18*reserve P.weight (rankBudget j) (rankData s.layer.blocks.get s.layer.ranks))+_+_
    rw [reserveEq]
    dsimp only [P] at pay cost ⊢
    omega

theorem erase_budget {σ ops rep φ C H D j t} (hs : Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (n : ℕ) (ok : s.OK (primary hs) n) (mon : Monotone D)
    (i : Address) (c : Cell (epochHeight j)) (cell : s.directory.cells i = some c) (live : c.live = true)
    (large : 256 ≤ j) (cap : n ≤ 2^(j+1)) :
    let P := primary hs
    let b := s.layer.blocks.get c.slot
    let out := (Head.project s).erase hs ok.2.2 i
    ∃ (v : EpochState (Block rep) H A j t) (hit : Bool) (fresh : List Point),
      out.ret = some ⟨Head.project v,c.slot,c.line,b,hit,fresh⟩ ∧ v.OK P n ∧
      v.layer.live P = (s.layer.live P).erase c.line ∧
      (hit = true ↔ c.line ∈ UpperChain b.lines) ∧ fresh = newlyVisible b.lines (b.lines.erase c.line) ∧
      v.layer.ranks = s.layer.ranks ∧
      (∀ r, (v.layer.blocks.get r).lines = if r=c.slot then b.lines.erase c.line else (s.layer.blocks.get r).lines) ∧
      out.time+outerCredit P v ≤ outerCredit P s + 500*(A.factor+P.factor+1)*(j+1)+A.factor*(D (2*blockCap j)+1) := by
  obtain ⟨v,hit,exposed,run,valid,lines,on,report,ranks,fields,_,work⟩ :=
    erase_detailed hs s n ok mon i c cell live large cap
  exact ⟨v,hit,exposed,run,valid,lines,on,report,ranks,fields,work⟩

end DCH.Parametric.Outer
