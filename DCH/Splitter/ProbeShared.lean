module

public import DCH.Splitter.ProbeWindows
import Mathlib.Tactic

/-! A level-linked splitter over a persistent sequence of candidates. A successful search recovers the actual leaf and produces two fresh, immediately usable handles into the original tree. The clock includes the second search, the payload read and both handles. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col later : ProtectedColoring w.size} {i : ℕ}

def bank (n : ℕ) := 2*SplitArray.potential n+4*n+5

def Closed.credit (s : Closed w col) := bank w.size-s.position.moves

theorem Closed.credit_add (s : Closed w col) : s.credit+s.position.moves=bank w.size := by
  have := s.position.moves_le
  unfold credit bank
  omega

@[simp] theorem close_credit (e : Ends w) : (close e).credit=bank w.size := rfl

structure Children (hit : (w.pad col).Uncolored i) where
  pivot : ι
  level : L.height pivot=0
  ordinal : L.start pivot=i-1
  left : Closed (Span.left hit) (Slice.all (Span.left hit).size)
  right : Closed (Span.right hit) (Slice.all (Span.right hit).size)
  visits : ℕ
  bound : visits≤2*allowance w i+5
  shared : left.ends.last=pivot ∧ right.ends.first=pivot

def branch (keys : Ranked L) (e : Ends w) (hit : (w.pad col).Uncolored i) : Children hit :=
  let r := find t (i-1) L.rootHeight e.first e.last
  have within := Span.within hit
  have hs := find_spec e (keys.key hit) within.1 within.2.1
  have width : L.stop r.1=i := by
    rw [L.leafWidth _ hs.2.1,hs.1]
    omega
  let left : Ends (Span.left hit) := ⟨e.first,r.1,e.hfirst,hs.2.1,e.low,width⟩
  let right : Ends (Span.right hit) := ⟨r.1,e.last,hs.2.1,e.hlast,hs.1,e.high⟩
  ⟨r.1,hs.2.1,hs.1,close left,close right,r.2+3,
    by have fee : r.2≤2*allowance w i+2 := hs.2.2;omega,rfl,rfl⟩

inductive Answer (w : Span L) (col : ProtectedColoring w.size) where
  | split {i : ℕ} (hit : (w.pad col).Uncolored i) (result : Children hit)
  | pause (state : Closed w col) (covered : ∀i,¬col.Uncolored i)

def Answer.credit : Answer w col → ℕ
  | .split _ result => result.left.credit+result.right.credit
  | .pause s _ => s.credit

/-- Each search round inspects at most four adjacent pairs. The extra
work at a successful cut consists of the finger search visits and three
constant-size operations. -/
def query (keys : Ranked L) (s : Closed w col) (hm : col.Shrinks later) :
    Answer w later × ℕ :=
  let r := run (s.position.shrink (Span.pad_changes hm))
  match r.reply with
  | .pause st all =>
    (.pause ⟨s.ends,st⟩ (fun j free => all _ ((w.offset later j).mpr free)),r.rounds)
  | .found _ hit =>
    let result := branch keys s.ends hit
    (.split hit result,r.rounds+result.visits)

theorem branch_paid (s : Closed w col) (hit : (w.pad later).Uncolored i)
    (b : Children hit) (rounds : ℕ) (ok : s.position.moves+rounds≤2*allowance w i+2) :
    rounds+b.visits+(b.left.credit+b.right.credit) ≤ s.credit+32 := by
  have within := Span.within hit
  have le : 0< i-w.base ∧ i-w.base ≤ w.size := within.2.2.real
  have sizes : (Span.left hit).size=i-w.base ∧
      (Span.right hit).size=w.size+1-(i-w.base) := by
    exact ⟨rfl,show w.past-(i-1)=w.past-w.base+1-(i-w.base) by omega⟩
  have childL := b.left.credit_add.trans (congrArg bank sizes.1)
  have childR := b.right.credit_add.trans (congrArg bank sizes.2)
  have hs := s.credit_add
  have split := SplitArray.split_credit (i-w.base) (w.size+1-(i-w.base))
  rw [show i-w.base+(w.size+1-(i-w.base))=w.size+1 by omega] at split
  have ext := sizeCredit_extend w.size
  have cost := b.bound
  dsimp only [sizeCredit,allowance,SplitterTree.limit,bank] at ext hs cost ok childL childR
  omega

/-- The same split potential pays the exact response and continuation,
including the concrete second leaf search. Neither child needs a build. -/
theorem paid (keys : Ranked L) (s : Closed w col) (hm : col.Shrinks later) :
    let z := query keys s hm
    z.2+z.1.credit ≤ s.credit+32 := by
  let r := run (s.position.shrink (Span.pad_changes hm))
  have cost := r.contract
  unfold query
  dsimp only
  rw [show run (s.position.shrink (Span.pad_changes hm))=r from rfl]
  cases e : r.reply with
  | pause st all =>
    rw [e] at cost
    simp only [Position.shrink_moves] at cost
    let next : Closed w later := ⟨s.ends,st⟩
    change r.rounds+next.credit≤s.credit+32
    have h := next.credit_add
    change next.credit+st.moves=_ at h
    have := s.credit_add
    omega
  | found j hit =>
    rw [e] at cost
    simp only [Position.shrink_moves] at cost
    exact branch_paid s hit _ _ cost

end Interval
end DCH.OracleArray.ProbeTree
