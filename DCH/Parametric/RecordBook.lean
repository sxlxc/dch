module

public import DCH.Parametric.RecordKeys
public import DCH.Parametric.OnlineTickets
import Mathlib.Tactic

/-! Intern a public point and return its immutable reference with a
cached perturbation exponent. Reinsertion recovers the old reference.
Only this public operation searches the coordinate dictionary. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree.Sentinels.Symbolic IntervalTree.Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical

structure RowBook where
  directory : TicketBook
  powers : Powers
  count : powers.next=directory.next
  valid : powers.ready

def RowBook.empty : RowBook := ⟨.empty,.empty,rfl,Powers.initial⟩

def RowBook.issue (s : RowBook) (p : Point) : TimeM ℕ (RowBook × Row) :=
  let look := LineMap.lookup s.directory.index p
  match look.ret with
  | some i => ⟨(s,Row.read s.powers (p,i)),look.time+3⟩
  | none =>
    let ep := s.powers.append
    let fresh : RowBook := ⟨s.directory.push p,ep.ret,congrArg (·+1) s.count,s.powers.extend s.valid⟩
    ⟨(fresh,⟨p,s.directory.next,s.powers.fresh⟩),look.time+(LineMap.write s.directory.index p s.directory.next).time+ep.time+4⟩

theorem RowBook.issue_ok (s : RowBook) (p : Point) :
    let z := s.issue p
    z.ret.1.directory=(s.directory.intern p).ret ∧ z.ret.2=Row.ofPoint z.ret.1.directory.tag p ∧
      z.time≤(s.directory.intern p).time+6 := by
  have look := (LineMap.lookup_ok s.directory.index p).1
  cases read : s.directory.index.find? (toLex p) with
  | none =>
    simp only [issue,TicketBook.intern,look,read]
    have id : (s.directory.push p).tag p=s.directory.next := by
      simp [TicketBook.tag,TicketBook.push,LineMap.read_write]
    have exp := s.valid.1.trans (congrArg (Perturb.serialExponent 3) s.count)
    simp only [Row.ofPoint,IntervalTree.Sentinels.Symbolic.powers,id,exp,Powers.append];exact ⟨trivial,trivial,by omega⟩
  | some i =>
    have was : s.directory.tag p=i := by simp [TicketBook.tag,read]
    have old : s.directory.tag p<s.powers.next := s.count ▸ (s.directory.named ⟨_,read⟩).1
    simp only [issue,TicketBook.intern,look,read]
    rw [←was,Row.read_ticket _ s.valid _ _ old]
    exact ⟨trivial,rfl,by omega⟩

end DCH.Parametric.Outer.Catalog
