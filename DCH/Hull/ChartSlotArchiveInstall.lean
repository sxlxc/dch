module

public import DCH.Hull.ChartSlotArchiveEntry
import Mathlib.Tactic

/-! The first native journal item always names the singleton. Follow it to the newly allocated metadata card and install that address in the owner, even when a carry immediately hides the point. -/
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

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

namespace Owner

def latch : Note := ops [.read 19 3 33,.read 33 1 33,.read 33 0 33,.read 33 5 33,
  .read 33 3 34,.read 34 3 34,.write 34 2 33]

def Installed (d : JoinDelete.Physical.Directory) (w : Rows 6) (p : Point)
    (g : Point → ℕ) (book next : Rows 6) :=
  ∃u,w.lookup (d.base p)=some u ∧ Stamp g p (u 5) book next

theorem latch_runs {s : Desk}
    (occ : Occupied v d db ids (ports s) m w (book ∪ frame) H mate)
    (apart : book.Disjoint frame)
    (cmds : Native.Commands d H (s.reg 19) (Native.added p events))
    (paired : Paired c H w mate d p)
    (at_ : Origin c g frame p) (member : g p∈book) :
    ∃t next,(latch.code 0).Runs s t 14 s.size ∧ t.size=s.size ∧
      Occupied v d db ids (ports t) m w (next ∪ frame) H mate ∧ next.Disjoint frame ∧
      t.reg 19=s.reg 19 ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      Installed d w p g book next := by
  have lay : Layout book w frame s :=
    Layout.opened occ.start.data.union occ.start.data.disjoint apart
  obtain ⟨i,cmd,ptr,rd,_,_,⟨j,root,first,hold,⟨l,shell,head_,link,to_,_⟩,_⟩,_⟩ := cmds
  have packed_ := occ.start.data.heap
  obtain ⟨x,c₁,f₁⟩ := (packed_.at_ i _ rd).low
  obtain ⟨y,c₂,f₂⟩ := (packed_.at_ j _ hold).low
  obtain ⟨z,c₃,f₃⟩ := (packed_.at_ l _ link).low
  have f : x 3=.ptr j := (f₁ 3).trans first
  have h : y 1=.ptr l := (f₂ 1).trans head_
  have b : z 0=.ptr (d.base p) := (f₃ 0).trans to_
  obtain ⟨_,base,u,found,card,⟨_,row,hit,_,_,_,line⟩,_⟩ := paired
  obtain ⟨r,active,back⟩ := at_
  obtain ⟨o,hq⟩ := Finmap.mem_iff.mp member
  let k := book.insert (g p) (Function.update o 2 (.ptr u))
  let t : Desk := ⟨((s.put 33 (.ptr u)).put 34 (.ptr (g p))).reg,k ∪ (w ∪ frame)⟩
  have edit : Stamp g p (.ptr u) book k := ⟨_,hq,rfl⟩
  have post : Layout k w frame t := ⟨rfl,edit.rewrite.away lay.apart,lay.dis⟩
  have ev : latch.exec s=some t := by
    simp [latch,ops,Script.exec,Atom.exec,Store.put,ptr,lay.saved c₁,f,lay.saved c₂,h,lay.saved c₃,b,
      lay.saved found,card,lay.saved hit,line,lay.resident active,back,lay.lookup hq,
      t,k,←Finmap.insert_union,←lay.heap]
  obtain ⟨heap,split_,dis⟩ := post.assemble
  obtain ⟨run,size⟩ := latch.sound 0 ev
  have addr : (ports t).reg=(ports s).reg := by funext f;fin_cases f <;> rfl
  refine ⟨t,k,run,size,reframe occ heap split_ ?_ ?_,dis,rfl,rfl,rfl,
    base,found,by rw [card];exact edit⟩
  · unfold handles;rw [addr]
  · rw [addr];exact occ.start.ready

end Owner

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
