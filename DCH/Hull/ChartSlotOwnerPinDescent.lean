module

public import DCH.Hull.ChartSlotOwnerPinDispatch
public import DCH.Hull.ChartSlotVerticalWalk
import Mathlib.Tactic

/-! The continuing branch executes the downward scan from the exact pinned occurrence obtained by the visible dispatch. Its final frame carries all the return addresses. -/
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

open Descent
variable {big : 256 ≤ j} {live : p ∈ v.data.live} {t : Desk}
  {z : Rows 6} {K : Rows 9} {n : ℕ}

structure Reached (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H K : Rows 9)
    (d : JoinDelete.Physical.Directory) (n : ℕ) (s : Desk) : Prop where
  seen : Visible v p live
  higher : ¬rankZero v p live
  checked : ∃a b result,Traversed v p big live a b result
  slot : s.reg 8=.ptr (db.addr (Slot.target v p live))
  rooted : let r := Slot.target v p live
           ∃q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block,
             ∃x : Merger.Physical.Cell,∃pre post leaf last,
               q.cells=pre++x::post ∧ x.point=p ∧ x.base=d.base p ∧
               Vertical H (d.base p) q.node x.addr n ∧
               Installed K (d.base p) q.node x.addr n leaf last ∧
               Search s K (d.base p) leaf last ∧ s.reg 3=.nil

theorem descent_runs (entry : Positive v p big live db m H d s)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) :
    ∃t z K n, Descent.program.Runs s t (15*n+11) s.size ∧ Untouched s t ∧
      Descent.Ready t K mate z frame ∧ Kept H w mate K z mate ∧ Backlinks H K n ∧
      Reached v p big live db m H K d n t := by
  obtain ⟨q,x,pre,post,split_,pt,base,root,slot⟩ := entry.entered.cell
  have hx : x∈q.cells := by rw [split_];simp
  obtain ⟨n,vertical⟩ := q.vertical x hx
  rw [base] at vertical
  have ready : Descent.Ready s H mate w frame := by
    refine ⟨eq,dis,?_,wait.release⟩
    obtain ⟨_,_,oc⟩ := wait
    exact oc.start.data.heap
  obtain ⟨t,z,K,leaf,last,run,held,done_,keep,stack,inst,search,stop,_⟩ :=
    Descent.program_runs vertical ready entry.entered.base root slot
  exact ⟨t,z,K,n,run,held,done_,keep,stack,entry.seen,entry.higher,entry.checked,
    (held 8 (by decide)).trans entry.entered.slot,q,x,pre,post,leaf,last,split_,pt,base,
    vertical,inst,search,stop⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
