module

public import DCH.Hull.ChartGroupNativeNotice
import Mathlib.Tactic

/-! Process a saved descriptor. A publish record goes on the outgoing list before the next descriptor is read. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

variable {cs : List Change} {c : Change} {after_ : Word}

def popReport : Fragment := ops [.read 23 2 8,.read 23 4 3,.read 23 3 5,.read 23 0 23,
    .assignment (.clear 2),.assignment (.clear 20)]
def opening : Controller := .seq 11 (popReport.code 11) retire

theorem opening_runs (s : Registers) (rec_ : ItemAt hs d s.heap event history (s.reg 23)) :
    let n := event.retired.flatten.length
    ∃t,opening.Runs s t (38*n+23*event.inputs.length+43) (s.size+2*n) ∧
      Extends s.heap t.heap ∧ t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧ t.reg 6=s.reg 6 ∧
      t.reg 23=history ∧ t.reg 20=.nil ∧
      Stream d t.heap (t.reg 2) event.retired.flatten ∧ Counted d t.heap (t.reg 5) event.chain := by
  obtain ⟨a,hdr,src,dest,first,x,ys,ptr,hit,sides,left,right,out⟩ := rec_.stored
  let u := (((((s.put 8 src).put 3 first).put 5 dest).put 23 history).put 2 .nil).put 20 .nil
  have ev : popReport.exec s=some u := by
    simp [popReport,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,hit,entry,u]
  obtain ⟨t,run,ext,held,data⟩ := retire_runs u rfl left right rfl
  have full := Routine.seq_runs 11 (popReport.sound 11 ev).1 run
  have eq : event.retired.flatten=vertices (x::ys) := by
    rw [rec_.proper.2.2.1,sides];rfl
  dsimp only
  rw [eq,sides,List.length_cons]
  refine ⟨t,full.mono ?_ (max_le (Nat.le_add_right ..) le_rfl),ext,
    held.result,held.leaf,held.out,held.log,held.limit,data,?_⟩
  · rw [show popReport.cost=12 from rfl];omega
  · rw [held.save,rec_.proper.2.2.2.1]
    exact out.counted.more ext

def bill (b : Birth rep) := b.retired.flatten.length+b.inputs.length+1

def closeReport : Controller := .seq 11 submit ((flagAt 23).code 11)
def issueOne : Controller := .seq 11 opening closeReport
def issuing : Controller := .repeatWhile active 11 issueOne

theorem issueOne_runs (s : Registers) (rec_ : ItemAt hs d s.heap event history (s.reg 23))
    (tail : Commands d s.heap (s.reg 6) cs) :
    ∃t,issueOne.Runs s t (62*bill event) (s.size+2*bill event) ∧
      Extends s.heap t.heap ∧ t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧ t.reg 23=history ∧
      active.target t=some (decide (history≠.nil)) ∧
      Commands d t.heap (t.reg 6) (changeOf event::cs) := by
  obtain ⟨u,run,ext,root,leaf,head_,prev,limit,old,cur⟩ := opening_runs s rec_
  have q : Commands d u.heap (u.reg 6) cs := by rw [head_];exact tail.more ext
  obtain ⟨post,growth,data⟩ := submit_runs (c:=changeOf event) u old cur q
  obtain ⟨mark,_,_,test⟩ := flagAt_runs (issued u) 23 limit
  have full := Routine.seq_runs 11 run (Routine.seq_runs 11 post mark)
  have saved : (issued u).reg 23=history := prev
  rw [saved] at test
  have := run.output_size
  have := post.output_size
  unfold bill
  exact ⟨_,full.mono (by omega) (by omega),ext.trans growth,root,leaf,prev,test,data⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
