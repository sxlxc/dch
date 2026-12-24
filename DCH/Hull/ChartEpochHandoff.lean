module

public import DCH.Hull.ChartEpochNative
public import DCH.Hull.ChartEpochDirectory
public import DCH.Hull.ChartTicketPorts
import Mathlib.Tactic

/-! The registry returns a pointer in port six. Recover the two point
coordinates and the ticket handle from that very row. This works for
both a new row and the just-retired tombstone. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {K : ℕ}

def recover (K : ℕ) : Script (9+K) 6 := ops [
  .read (port 6) 0 (port 1),.read (port 6) 1 (port 2),.read (port 6) 4 (port 4)]

structure Located (p : Point) (s : Memory K 6) (h : Rows 6) : Prop where
  argument : Argument s p
  handle : ∃ i row,s.reg (port 6)=.ptr i ∧ h.lookup i=some row ∧
    row 0=.scalar p.1 ∧ row 1=.scalar p.2 ∧ s.reg (port 4)=row 4

theorem recover_runs (s : Memory K 6) {p : Point} {own frame : Rows 6}
    (union : s.heap=own ∪ frame)
    (point : ∃i,s.reg (port 6)=.ptr i ∧ ∃r,own.lookup i=some r ∧
      r 0=.scalar p.1 ∧ r 1=.scalar p.2) :
    ∃t,((recover K).code (port 0)).Runs s t 6 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      Located p t own := by
  obtain ⟨i,ptr,r,read,x,y⟩ := point
  have rd : s.heap.lookup i=some r := by
    rw [union,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read),read]
  let t := ((s.put (port 1) (.scalar p.1)).put (port 2) (.scalar p.2)).put (port 4) (r 4)
  have ev : (recover K).exec s=some t := by
    simp [recover,ops,Script.exec,Atom.exec,Store.put,port_diff,ptr,rd,x,y,t]
  refine ⟨t,((recover K).sound (port 0) ev).1,rfl,?_,⟨⟨?_,?_⟩,i,r,?_,read,x,y,?_⟩⟩
  · funext a
    change t.reg (slot a)=s.reg (slot a)
    simp [t,Store.put,Function.update_of_ne (slot_ne _ _)]
  · rfl
  · rfl
  · simpa [t,Store.put,port_diff] using ptr
  · rfl

def handoff (registry primary : Routine (9+K) 6) :=
  Routine.seq (port 0) registry (.seq (port 0) ((recover K).code (port 0)) primary)

theorem handoff_peak {s : Memory K 6} {own frame : Rows 6} {cells j : ℕ}
    (heap : s.heap=own ∪ frame) (bound : own.keys.card≤cells*(1+2^(j+1))) :
    s.size+3≤(cells+3)*(1+2^(j+1))+frame.keys.card := by
  have fit : s.size≤cells*(1+2^(j+1))+frame.keys.card := by
    unfold Store.size
    rw [heap,Finmap.keys_union]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add_right bound _)
  rw [Nat.add_mul]
  have extra : 3≤3*(1+2^(j+1)) := Nat.le_mul_of_pos_right _
    (Nat.add_pos_left (by decide) _)
  omega

theorem handoff_price {j rate cost x cr slack mul : ℕ} {plan : Plan}
    (paid : cost+x≤cr+mul*(plan.primary+plan.journal.time)+slack*(j+1)) :
    rate*(j+1)+1+(6+1+cost)+x≤cr+mul*plan.front+(slack+rate+8)*(j+1) := by
  have cover := Nat.mul_le_mul_left mul (show plan.primary+plan.journal.time≤plan.front by
    unfold Plan.front;omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
