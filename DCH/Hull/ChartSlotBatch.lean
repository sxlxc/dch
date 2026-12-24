module

public import DCH.Hull.ChartSlotKeep
public import DCH.Hull.ChartRankTable
import Mathlib.Tactic

/-! Walk the rank headers up to the cut pointer, concatenating the
nonempty full ranks by their stored first and last slot pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Batch
open PointerMachine HeapFrame Kinetic Tournament
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Arena (front)
open scoped Classical

def flag : Text := .branch (.equal 5 6) (assign (.constant 1 8)) (assign (.clear 8))
def prepare : Text := .seq (ops [.assignment (.clear 3),.assignment (.clear 4),.assignment (.clear 7)]) flag
def advance : Text := .seq (.atom (.read 5 0 8))
  (.seq (.branch (.equal 3 7) (assign (.copy 8 3)) (.atom (.write 4 0 8)))
    (.seq (ops [.read 5 1 4,.read 5 3 5]) flag))
def active : Comparison 9 := .equal 8 7
def walk : Code := .repeatWhile active 7 (advance.code 7)
def program : Code := .seq 7 (prepare.code 7) walk
def bit (w stop : Word) : Word := if w=stop then .scalar 1 else .nil

variable {h : ℕ} {addr : Route h → ℕ} {s t : Mem} {m frame : Rows 6}
  {acc b : List (Route h)} {ids : List ℕ} {stop : Word} {i : ℕ}

structure Cursor (s : Mem) (addr : Route h → ℕ) (acc : List (Route h))
    (ids : List ℕ) (stop : Word) : Prop where
  head : s.reg 3=first addr acc
  tail : s.reg 4=last addr acc
  here : s.reg 5=front ids .nil
  end_ : s.reg 6=stop
  zero : s.reg 7=.nil
  mask : s.reg 8=bit (front ids .nil) stop

def Held (s t : Mem) := t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 2=s.reg 2

theorem Held.trans {u : Mem} (p : Held s t) (q : Held t u) : Held s u :=
  ⟨q.1.trans p.1,q.2.1.trans p.2.1,q.2.2.trans p.2.2⟩

theorem Cursor.guard_ (c : Cursor s addr acc ids stop) :
    active.target s=some (decide (front ids .nil≠stop)) := by
  by_cases eq : front ids .nil=stop <;>
    simp [active,Comparison.target,c.mask,c.zero,bit,eq]

theorem start (s : Mem) (addr : Route h → ℕ) (root : s.reg 5=front ids .nil)
    (end_ : s.reg 6=stop) :
    ∃t,(prepare.code 7).Runs s t 9 s.size ∧ t.heap=s.heap ∧ Held s t ∧ Cursor t addr [] ids stop := by
  let t := (((s.put 3 .nil).put 4 .nil).put 7 .nil).put 8 (bit (front ids .nil) stop)
  have ev : prepare.exec s=some t := by
    by_cases eq : front ids .nil=stop <;>
      simp [prepare,flag,assign,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
        Store.put,root,end_,t,bit,eq]
  exact ⟨t,(prepare.sound 7 ev).1,rfl,⟨rfl,rfl,rfl⟩,rfl,rfl,root,end_,rfl,rfl⟩

theorem step (s : Mem) (eq : s.heap=m ∪ frame) (c : Cursor s addr acc (i::ids) stop)
    (header : Blocks.HeaderAt addr m i b (front ids .nil)) (before : Chain addr m acc)
    (next : Chain addr m b) (nonempty : b≠[]) (apart : i∉acc.map addr)
    (distinct : ((acc++b).map addr).Nodup) :
    ∃t k,(advance.code 7).Runs s t 12 s.size ∧ t.heap=k ∪ frame ∧ Held s t ∧
      Cursor t addr (acc++b) ids stop ∧ Patch m k (last addr acc) ∧ Chain addr k (acc++b) := by
  obtain ⟨row,rd,hd,tl,_,succ⟩ := header
  have hit : s.heap.lookup i=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have pos : s.reg 5=.ptr i := c.here
  cases acc with
  | nil =>
    let t := ((((s.put 8 (first addr b)).put 3 (first addr b)).put 4 (last addr b)).put 5
      (front ids .nil)).put 8 (bit (front ids .nil) stop)
    have ev : advance.exec s=some t := by
      by_cases test : front ids .nil=stop <;>
        simp [advance,flag,assign,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          Store.put,pos,c.head,c.zero,c.end_,first,hit,hd,tl,succ,t,bit,test]
    exact ⟨t,m,(advance.sound 7 ev).1,eq,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,c.end_,c.zero,rfl⟩,.refl ..,next⟩
  | cons r xs =>
    obtain ⟨a,last_⟩ : ∃a,last addr (r::xs)=.ptr a := by
      unfold last
      cases rev : (r::xs).reverse with
      | nil => simp at rev
      | cons b _ => exact ⟨addr b,rfl⟩
    obtain ⟨v,lk⟩ := before.lookup (last_mem last_)
    have read_ : s.heap.lookup a=some v := by
      rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
    have diff : i≠a := fun h => apart (h.symm ▸ last_mem last_)
    let k := link m a v (first addr b)
    let u : Mem := ⟨(s.put 8 (first addr b)).reg,k ∪ frame⟩
    let t := ((u.put 4 (last addr b)).put 5 (front ids .nil)).put 8 (bit (front ids .nil) stop)
    have ev : advance.exec s=some t := by
      by_cases test : front ids .nil=stop <;>
        simp [advance,flag,assign,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,
          Store.put,pos,c.head,c.zero,c.end_,c.tail,last_,first,hit,hd,tl,succ,t,u,bit,test,
          read_,k,link,←Finmap.insert_union,←eq,Finmap.lookup_insert_of_ne _ diff]
    refine ⟨t,k,(advance.sound 7 ev).1,rfl,⟨rfl,rfl,rfl⟩,
      ⟨c.head,?_,rfl,c.end_,c.zero,rfl⟩,?_,before.append next distinct last_ lk⟩
    · rw [last_append nonempty];rfl
    · rw [last_];exact patch_link lk _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Batch
