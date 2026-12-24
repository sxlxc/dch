module

public import DCH.Hull.ChartSlotOwnerPinExecute
public import DCH.Hull.ChartSlotVerticalReady
import Mathlib.Tactic

/-! The live selected block now reaches its terminal cut and its first waiting parent in a single trace. All reported locations are taken from the same initial and final stores. -/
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
variable {fb : Fallback} {archive : Rows 6} {t : Desk}
  {big : 256≤j} {live : p∈v.data.live}

structure Launched (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9)
    (d : JoinDelete.Physical.Directory) (K : Rows 9) (s : Desk) : Prop where
  seen : Visible v p live
  higher : ¬rankZero v p live
  checked : ∃a b result,Traversed v p big live a b result
  slot : s.reg 8=.ptr (db.addr (Slot.target v p live))
  rooted : let r := Slot.target v p live
           ∃q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block,
             ∃x : Merger.Physical.Cell,∃pre post n,
               q.cells=pre++x::post ∧ x.point=p ∧ x.base=d.base p ∧
               Vertical H (d.base p) q.node x.addr n ∧
               s.reg 11=.ptr x.addr ∧ Descent.WaitingAt K d p q.node x.addr n s ∧
               ∃u,Descent.Sent d p H K q.node x.addr n u

theorem launch_prepaid (entry : Positive v p big live db m H d s)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame) :
    ∃t z K time, Descent.firstReturn.Runs s t time s.size ∧ (∀i : Fin 37, 33 ≤ i.val → t.reg i=s.reg i) ∧
      Descent.Ready t K mate z frame ∧ Kept H w mate K z mate ∧
      Launched v p big live db m H d K t ∧
      time+15*reserve z K d (v.erase p big live).ret.data.live ≤
        15*reserve w H d v.data.live+180 := by
  obtain ⟨q,x,pre,post,split_,pt,base,root,slot⟩ := entry.entered.cell
  have hx : x∈q.cells := by rw [split_];simp
  obtain ⟨n,vertical⟩ := q.vertical x hx
  rw [base] at vertical
  have ready : Descent.Ready s H mate w frame := by
    refine ⟨eq,dis,?_,ok.ranks.release⟩
    obtain ⟨_,_,oc⟩ := ok.ranks
    exact oc.start.data.heap
  obtain ⟨t,z,K,run,done_,keep,⟨u,sent⟩,waiting,saved,regs⟩ := Descent.firstReturn_runs ready vertical
    (ok.points _ live).1 entry.entered.base root slot
  have cap := run.output_size
  rw [private_size eq dis,private_size done_.heap done_.dis] at cap
  have bound := reserve_erase (w:=w) done_.packed_ sent.keeps vertical
    live (bases_distinct ok.points live) (k:=0) (by omega)
  refine ⟨t,z,K,_,run,fun i h => regs i (by omega),done_,keep,⟨entry.seen,entry.higher,entry.checked,
    (regs 8 (by decide)).trans entry.entered.slot,q,x,pre,post,n,split_,pt,base,vertical,saved,waiting,u,sent⟩,?_⟩
  rw [erased_live];omega

def launch : Code37 := eraseVia Descent.firstReturn

theorem launch_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag) :
    let b := (v.erase p big live).ret
    ∃t z K cost, launch.Runs s t cost (s.size+5) ∧
      cost+15*reserve z K d b.data.live ≤ 15*reserve w H d v.data.live+8*j+218 ∧
      (Returned v p big live db ids c fb d g book frame w z H K mate t ∨
       (Launched v p big live db m H d K t ∧
         Descent.Ready t K mate z (book ∪ frame) ∧ Kept H w mate K z mate ∧
         t.reg 33=incidence c p ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36)) :=
  eraseVia_runs v p big live s ok eq dis apart old origin stored reads arg tag
    Descent.firstReturn (Launched v p big live db m H d) (fun _ => launch_prepaid)

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
