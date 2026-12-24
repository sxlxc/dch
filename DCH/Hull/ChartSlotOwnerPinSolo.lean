module

public import DCH.Hull.ChartSlotOwnerPinStart
public import DCH.Hull.ChartSlotSoloCaller
import Mathlib.Tactic

/-! A ranked singleton-side join with a directly issued owner occurrence. The selected address agrees with the original upper cache read from the same threaded header. -/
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
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}

/-- A fresh join with one singleton operand, installed as this slot's counted root. -/
structure At (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6)
    (fork : Wire.Mounted J H d S T A B l r child leaf_ root) (side : Bool) : Prop where
  stored : (content m db (Slot.target v p live)).block=.ptr root
  lines : (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines=S∪T
  src : Join.Children J d S T l r A B
  lhs : Paths J l A
  rhs : Paths J r B
  source : Wire.Solo J d A B l r p side
  single : (if side then T else S)={p}
  outside : p∉(if side then S else T)

theorem At.selected (ok : At v p live db m fork side)
    (entry : Entered v p live db m H d s) :
    s.reg 1=.ptr root ∧ ∃y∈fork.fork.upper,y.point=p ∧ s.reg 2=.ptr y.addr := by
  obtain ⟨q,x,pre,post,split_,pt,_,hdr,slot⟩ := entry.cell
  have same : q.node=root := Word.ptr.inj (q.handle.symm.trans ok.stored)
  have hx : x∈q.cells := by rw [split_];simp
  have chain := q.thread.forward
  rw [same] at chain
  have hit : x.addr∈fork.fork.upper.map Merger.Physical.Cell.addr := by
    rw [next_unique fork.parent.level.forward chain]
    exact List.mem_map_of_mem hx
  obtain ⟨y,hy,addr⟩ := List.mem_map.mp hit
  obtain ⟨old,r,rd,a,b⟩ := Merger.Physical.SourceSplice.Chain.hasPayload q.thread.cells hx
  obtain ⟨cur,u,lk,c,e⟩ := Merger.Physical.SourceSplice.Chain.hasPayload fork.parent.level.cells hy
  rw [addr] at cur
  have base : y.base=x.base := Word.ptr.inj (Option.some.inj (cur.symm.trans old))
  rw [base,rd] at lk
  cases lk
  have point : y.point=x.point :=
    Prod.ext (Word.scalar.inj (c.symm.trans a)) (Word.scalar.inj (e.symm.trans b))
  exact ⟨by rw [hdr,same],y,hy,point.trans pt,by rw [addr,slot]⟩

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
