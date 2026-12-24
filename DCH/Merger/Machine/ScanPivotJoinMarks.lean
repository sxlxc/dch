module

public import DCH.Merger.Machine.ScanPivotJoinRoom
public import DCH.Merger.Machine.ScanPivotStoredCall
import Mathlib.Tactic

/-! Align the activated splitters with the existing search slots. Each marker carries only the two block boundaries and the phase of the cached cursor. This order is the one used by the actual station pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Schedule
open TreeSplitter Exchange

structure Ticket where
  a : ℕ
  b : ℕ
  opening : Bool

abbrev Mark := Option Ticket

inductive Fit : SearchSlot → Mark → ℕ → Prop
  | idle (q : SearchSlot) : Fit q none 0
  | due {p q : Point} {left right : Signal} {i : Ticket} {tok : SearchToken}
      (closed : left.crossing=false ∧ right.crossing=false)
      (ready : good i.a i.b i.opening tok) :
      Fit (p,q,tok,left,right) (some i)
        (if i.opening then 64*(i.b-i.a) else balance i.a i.b false tok)

inductive Marked : List SearchSlot → List Mark → ℕ → Prop
  | nil : Marked [] [] 0
  | cons {q qs i is_ n m} (seen : Fit q i n) (tail : Marked qs is_ m) :
      Marked (q::qs) (i::is_) (n+m)

variable {S T : Finset Point} {K : Finset Shortcut} {table : CandidateTable S}
  {heap : Storage} {loc : Point → ℕ} {xs : List ℕ}
  {rs qs : List (Exchange.Record table T K)}
  {marks : List Mark} {slots left right : List SearchSlot} {n m : ℕ}

def slot (r : Exchange.Record table T K) : SearchSlot :=
  (r.lo.point,r.hi.point,numericToken r.handle.active.saved,signal r.lo,signal r.hi)

theorem inside_slots {a b : SiteEnd S T K} (s : Sites table a b) :
    (inside s).map slot=s.slots := by
  induction s with
  | done => rfl
  | step c _ ih =>
    cases c <;> simp only [inside,Sites.slots,Historical.Cell.save,List.map_cons,ih]
    rfl

def mark {a b : SiteEnd S T K} : HeldCell table a b → Mark
  | .payload .. => none
  | .joined _ _ _ s .. => match s.splitter with
    | .joined j => some ⟨j.blocks.left.size,j.stop,true⟩
    | _ => none

def initial (r : Exchange.Record table T K) := mark r.handle

theorem ready {r : Exchange.Record table T K} (attached : Attached heap loc xs r.handle n) :
    Fit (slot r.active) (initial r) n := by
  obtain ⟨p,q,h⟩ := r
  change Attached heap loc xs h n at attached
  cases attached with
  | payload => exact .idle _
  | @fresh p q read s sep full rows frame keys _ no =>
    unfold initial
    dsimp only
    rw [mark]
    cases eq : s.splitter with
    | empty | tree => exact .idle _
    | joined j => exact (no _ eq).elim
  | gap j mode _ ok =>
    unfold initial
    dsimp only
    rw [mark,mode]
    exact .due ⟨rfl,rfl⟩ ok

theorem marked (posted : Posting heap loc xs table rs qs n) :
    Marked (qs.map slot) (rs.map initial) n := by
  induction posted with
  | nil => exact .nil
  | cons h _ ih => exact .cons (ready h) ih

theorem unchanged (slots : List SearchSlot) :
    Marked slots (slots.map fun _ => none) 0 := by
  induction slots with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.idle _) ih

theorem separate (ok : Marked (left++right) marks n) :
    ∃l r i j,Marked left l i ∧ Marked right r j ∧ marks=l++r ∧ n=i+j := by
  induction left generalizing marks n with
  | nil => exact ⟨[],marks,0,n,.nil,ok,rfl,(Nat.zero_add _).symm⟩
  | cons _ _ ih =>
    cases ok with
    | cons seen tail =>
      obtain ⟨l,r,i,j,front,back,rfl,rfl⟩ := ih tail
      exact ⟨_,_,_,_,.cons seen front,back,rfl,(Nat.add_assoc ..).symm⟩

end Schedule

end DCH.Merger.Physical.PaperReplace.Direct.Junction
