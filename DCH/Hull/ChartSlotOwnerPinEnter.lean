module

public import DCH.Hull.ChartSlotOwnerPinClear
import Mathlib.Tactic

/-! The visible erase branch loads exactly the three arguments of the recursive Join–Delete operation. Both references name the same point on the selected active root. -/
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

variable {r : Route (epochHeight j)}

def openOccurrence : Note := ops [.read 33 3 2,.read 2 1 2,.read 2 0 0,.read 8 2 1]

/-- The root frame uses the argument convention of JoinDelete.Physical.RootDelete.RootCall. -/
structure Entered (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9)
    (d : JoinDelete.Physical.Directory) (s : Desk) : Prop where
  slot : s.reg 8=.ptr (db.addr (Slot.target v p live))
  base : s.reg 0=.ptr (d.base p)
  cell : let r := Slot.target v p live
         ∃q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block,
           ∃x : Merger.Physical.Cell,∃pre post,q.cells=pre++x::post ∧ x.point=p ∧
             x.base=d.base p ∧ s.reg 1=.ptr q.node ∧ s.reg 2=.ptr x.addr

theorem openOccurrence_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (layout : Layout book w frame s) (pins : Pins v db g book m H d)
    (origin : Origin c g frame p) (arg : s.reg 33=incidence c p)
    (addr : s.reg 8=.ptr (db.addr (Slot.target v p live))) (seen : Visible v p live) :
    ∃t,(openOccurrence.code 0).Runs s t 8 s.size ∧ t.heap=s.heap ∧
      Held s t ∧ Entered v p live db m H d t := by
  obtain ⟨a,saved,ok⟩ := wait
  let r := Slot.target v p live
  have hr := Slot.target_active v p live
  obtain ⟨_,⟨q⟩⟩ := ok.roots _ hr
  have mem : p∈q.cells.map Merger.Physical.Cell.point := q.hull.points.symm ▸ seen
  obtain ⟨x,hx,pt⟩ := List.mem_map.mp mem
  have base := (q.hull.handles _ hx).trans (congrArg d.base pt)
  obtain ⟨node,here,ptr⟩ := origin
  obtain ⟨z,found,_,seat⟩ := pins _ hr q _ hx
  rw [pt] at found
  obtain ⟨row,rd,_⟩ := ok.state.ready.pool.table.read _ (ok.state.ready.rank.names r hr)
  obtain ⟨u,h,low⟩ := ok.rank.lookup rd
  obtain ⟨v',hit,fields⟩ := (ok.start.data.heap.at_ _ _ h).low
  have link : v' 2=(content m db r).block := by
    rw [Group.content,rd,Option.getD_some,←low]
    exact fields 2
  have alive := q.thread.cells.live x.addr (List.mem_map_of_mem hx)
  obtain ⟨shell,at_⟩ := Finmap.mem_iff.mp (show x.addr∈H from alive)
  have field : shell 0=.ptr x.base := by
    have payload := Merger.Physical.SourceSplice.Chain.hasPayload q.thread.cells hx
    simpa [FingerTree.Code.read,at_] using payload.1
  obtain ⟨tab,here_,fw⟩ := (ok.start.data.heap.at_ _ _ at_).low
  have first_ : tab 0=.ptr (d.base p) := (fw 0).trans (field.trans (congrArg Word.ptr base))
  let u := ((s.put 2 (.ptr x.addr)).put 0 (.ptr (d.base p))).put 1 (.ptr q.node)
  have addr' : s.reg 8=.ptr (db.addr r) := addr
  have root_ : v' 2=.ptr q.node := link.trans q.handle
  have ev : openOccurrence.exec s=some u := by
    simp [openOccurrence,ops,Script.exec,Atom.exec,Store.put,incidence,arg,layout.resident here,ptr,
      layout.lookup found,seat,layout.saved here_,first_,layout.saved hit,addr',root_,u]
  obtain ⟨pre,post,split_⟩ := List.append_of_mem hx
  refine ⟨u,(openOccurrence.sound 0 ev).1,rfl,?_,addr,rfl,q,x,pre,post,split_,pt,base,rfl,rfl⟩
  intro i hi
  have ne (j : Fin 37) (lt : j.val<4) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
  simp [u,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
