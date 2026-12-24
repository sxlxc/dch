module

public import DCH.Hull.ChartSlotGroveBottomRegistered
import Mathlib.Tactic

/-! The rank-zero queue is readable even with the entire old primary masked. The two packet descriptors and the line cell are allocated outside the old primary. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
variable {fb : Fallback} {i : ℕ}


open Buckets.PairPage (mask mask_keep)

set_option maxRecDepth 4096 in
theorem retireTicket_masked (s : Desk) (c : Config) (fb : Fallback) (p : Point)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) (rel : Release w (s.reg 25))
    (arg : s.reg 33=incidence c p) (active : c.line (c.tag p)) {A : Finset ℕ} (subset : A ⊆ w.keys) :
    ∃t k,retireTicket.Runs s t 33 (s.size+1) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c (mask k A) fb (t.reg 19) [.erase (c.tag p)] := by
  let a := retireInput s
  have ev : retireArgs.exec s=some a := rfl
  obtain ⟨x,k,i,row,run,space,ext,ptr,rd,parts,keep⟩ :=
    Writer.protected_push (a.base (R:=16) (K:=21)) (m:=w) (frame:=frame) ⟨eq,dis,rel,subset⟩
  let u : Desk := x.extend (a.extra (R:=16) (K:=21))
  have bank := Writer.push.bank_runs (a.extra (R:=16) (K:=21)) run
  rw [Store.extend_base] at bank
  have out : retireCursor.exec u=some (retireOutput u) := rfl
  have full := Routine.seq_runs 0 (retireArgs.sound 0 ev).1
    (Routine.seq_runs 0 bank (retireCursor.sound 0 out).1)
  refine ⟨retireOutput u,k,full.mono le_rfl ?_,space.heap,space.apart,ext,space.release,
    ?_,rfl,rfl,i,row,ptr,rd,⟨parts 1,?_,parts 3,active⟩,parts 0⟩
  · have sz : u.size≤s.size+1 := run.output_size
    exact max_le (Nat.le_add_right ..) (max_le le_rfl sz)
  · funext j
    fin_cases j
    · exact keep 5 (by decide) (by decide)
    · exact keep 10 (by decide) (by decide)
    · exact keep 12 (by decide) (by decide)
    · exact keep 13 (by decide) (by decide)
    · exact keep 14 (by decide) (by decide)
    · rfl
  · exact (parts 2).trans arg

set_option maxRecDepth 4096 in
theorem prefix_masked (s : Desk)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) (rel : Release w (s.reg 25))
    {A : Finset ℕ} (subset : A ⊆ w.keys)
    (old : ReadyQueue c (mask w A) fb (s.reg 19) [.erase i]) :
    ∃t k,prefixPacket.Runs s t 57 (s.size+2) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c (mask k A) fb (t.reg 19) [.publish [i] [],.erase i] := by
  have prev := old
  obtain ⟨a,v,ptr,rd,fields,_⟩ := old
  have rd := mask_keep _ _ _ _ rd
  obtain ⟨_,handle,_,active⟩ := fields
  let u := lineInput s (v 2)
  have hit : s.heap.lookup a=some v := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have first_ : getLine.exec s=some u := by
    simp [getLine,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,ptr,hit,lineInput,u]
  obtain ⟨x,z,b,row,one,room,ext,ptr₁,read₁,line,keep₁⟩ :=
    Writer.protected_push (u.base (R:=16) (K:=21)) (m:=w) (frame:=frame) ⟨eq,dis,rel,subset⟩
  let h : Desk := x.extend (u.extra (R:=16) (K:=21))
  let y := packetInput h
  have second_ : setPacket.exec h=some y := rfl
  obtain ⟨l,k,a',packet,two,out,ext',ptr₂,read₂,part,keep₂⟩ :=
    Writer.protected_push (y.base (R:=16) (K:=21)) (m:=z) (frame:=frame)
      ⟨room.heap,room.apart,room.release,room.live⟩
  let t : Desk := l.extend (y.extra (R:=16) (K:=21))
  have last : retireCursor.exec t=some (retireOutput t) := rfl
  have bank₁ := Writer.push.bank_runs (u.extra (R:=16) (K:=21)) one
  have bank₂ := Writer.push.bank_runs (y.extra (R:=16) (K:=21)) two
  rw [Store.extend_base] at bank₁ bank₂
  have run := Routine.seq_runs 0 (getLine.sound 0 first_).1 (Routine.seq_runs 0 bank₁
    (Routine.seq_runs 0 (setPacket.sound 0 second_).1
      (Routine.seq_runs 0 bank₂ (retireCursor.sound 0 last).1)))
  have more := Writer.preserve ext ext'
  refine ⟨retireOutput t,k,run.mono (by decide) ?_,out.heap,out.apart,more,out.release,?_,rfl,rfl,_,_,
    ptr₂,read₂,⟨part 1,?_,part 3⟩,?_⟩
  · have cap : h.size≤s.size+1 := one.output_size
    have cap' : t.size≤h.size+1 := two.output_size
    change max s.size (max (s.size+1) (max h.size (max (h.size+1) t.size)))≤_
    omega
  · funext j
    fin_cases j
    · exact (keep₂ 5 (by decide) (by decide)).trans (keep₁ 5 (by decide) (by decide))
    · exact (keep₂ 10 (by decide) (by decide)).trans (keep₁ 10 (by decide) (by decide))
    · exact (keep₂ 12 (by decide) (by decide)).trans (keep₁ 12 (by decide) (by decide))
    · exact (keep₂ 13 (by decide) (by decide)).trans (keep₁ 13 (by decide) (by decide))
    · exact (keep₂ 14 (by decide) (by decide)).trans (keep₁ 14 (by decide) (by decide))
    · rfl
  · exact ⟨b,row,(part 2).trans ptr₁,Writer.restrict _ ext' _ _ read₁,active,(line 1).trans handle,line 0⟩
  · rw [show packet 0=s.reg 19 from part 0]
    exact prev.more (Writer.restrict _ more)

theorem leafPackets_masked (s : Desk) (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (rel : Release w (s.reg 25)) (arg : s.reg 33=incidence c p) (active : c.line (c.tag p))
    (fb : Fallback) {A : Finset ℕ} (subset : A ⊆ w.keys) :
    ∃t k,leafPackets.Runs s t 91 (s.size+3) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Preserves w k ∧ Release k (t.reg 25) ∧
      handles (ports t)=Function.update (handles (ports s)) 5 (t.reg 25) ∧
      t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      ReadyQueue c (mask k A) fb (t.reg 19) [.publish [c.tag p] [],.erase (c.tag p)] := by
  obtain ⟨u,x,run,heap,free,ext,hold,regs,top,bot,packet⟩ :=
    retireTicket_masked s c fb p eq dis rel arg active subset
  obtain ⟨t,k,last,done_,apart,more,rel',same,a,b,out⟩ := prefix_masked u heap free hold (subset.trans (Buckets.Payload.kept ext)) packet
  rw [regs,Function.update_idem] at same
  have cap := run.output_size
  exact ⟨t,k,(Routine.seq_runs 0 run last).mono le_rfl (by omega),done_,apart,Writer.preserve ext more,
    rel',same,a.trans top,b.trans bot,out⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
