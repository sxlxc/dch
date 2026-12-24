module

public import DCH.Hull.ChartSlotGroveJournal
public import DCH.Hull.ChartSlotOwnerPinSoloPlace
import Mathlib.Tactic

/-! Read the original slot through the point ticket and update the two owner fields of exactly the newly visible occurrences. -/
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

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
open Buckets.Packet (LineStack)


open Grove Upward
variable {node n work : ℕ} {x : Merger.Physical.Cell} {trees : List (Finset Point)}
  {u : Desk} {k b : Rows 6} {afterMate : ℕ → ℕ}

open Merger.Physical (head Cell)
open Merger.Physical.SourceSplice (Thread)

def slotOf : Note := ops [.read 33 3 8,.read 8 0 8,.assignment (.copy 2 11)]
def repoint : Code37 := .seq 0 (slotOf.code 0) repin

theorem stop_ne {left xs ys : List Merger.Physical.Cell}
    (thread : Thread K node (left++xs++ys)) :
    ∀u∈xs,Word.ptr u.addr≠Merger.Physical.head ys := by
  have uniq := (List.nodup_cons.mp thread.unique).2
  rw [List.map_append,List.map_append] at uniq
  intro u hu
  cases ys with
  | nil => intro e;cases e
  | cons y ys =>
    intro e
    exact (List.nodup_append.mp uniq).2.2 _
      (List.mem_append_right _ (List.mem_map_of_mem hu)) _ List.mem_cons_self (Word.ptr.inj e)

def PlacedReport (d : JoinDelete.Physical.Directory) (K : Rows 9) (node : ℕ)
    (S : Finset Point) (p : Point) (g : Point → ℕ) (slot : Word) (book next : Rows 6) :=
  ∃left xs right,Thread K node (left++xs++right) ∧
    JoinDelete.Physical.JoinVisibility.HullList d K (S.erase p) (left++xs++right) ∧
    xs.map Merger.Physical.Cell.point=packet S p ∧ Planted g xs slot book next

theorem repoint_runs {evidence : Prop}
    (route : RoutedTree v p big live c d db ids m b w H mate fb g book frame s evidence)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (ready : Descent.Ready t K nextMate z (book ∪ frame)) (kept : Kept H w mate K z nextMate)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live) :
    let S := removedLines v p live
    let slot := Word.ptr (db.addr (Slot.target v p live))
    ∃u next,repoint.Runs t u (22*(packet S p).length+25) t.size ∧
      Descent.Ready u K nextMate z (next ∪ frame) ∧ next.Disjoint frame ∧
      PlacedReport d K node S p g slot book next ∧
      Hands t u ∧ u.reg 4=t.reg 4 ∧ u.reg 2=t.reg 2 := by
  let slot := Word.ptr (db.addr (Slot.target v p live))
  let a := (t.put 8 slot).put 11 (t.reg 2)
  have lay := Layout.opened ready.heap ready.dis route.separated
  obtain ⟨_,_,state⟩ := route.ready.ranks
  obtain ⟨line,read,addr⟩ := route.origin
  obtain ⟨target,found,atSlot⟩ :=
    route.pins.position state _ (Slot.target_active v p live) _ route.path.seen
  have input : t.reg 33=incidence c p := (receipt.saved 33 (by decide)).trans route.input
  have ev : slotOf.exec t=some a := by
    simp [slotOf,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,input,incidence,
      lay.resident read,addr,lay.lookup found,atSlot,a,slot]
  obtain ⟨left,xs,right,ct,hull,points,cursor,stop⟩ := receipt.output.stored
  have labels : (left++xs++right).map Merger.Physical.Cell.point=changed v p big live :=
    hull.points.trans (after_chain v p big live).symm
  have live_ {q : Point} (hit : q∈xs.map Merger.Physical.Cell.point) :
      q∈(v.erase p big live).ret.data.live := by
    apply member (r:=Slot.target v p live)
    change q∈changed v p big live
    rw [←labels,List.map_append,List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ hit)
  have distinct : ((xs.map Merger.Physical.Cell.point).map g).Nodup := by
    have all : ((left++xs++right).map Merger.Physical.Cell.point).Nodup := by
      rw [hull.points]
      exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    rw [List.map_append,List.map_append] at all
    have nd := (List.nodup_append.mp (List.nodup_append.mp all).1).2.1
    exact nd.map_on fun _ hx _ hy same => dir.distinct (live_ hx) (live_ hy) same
  have access : ∀q∈xs,q.base=d.base q.point ∧ Writer.TaggedBase c z d q.point ∧
      Origin c g frame q.point ∧ g q.point∈book := by
    intro q hq
    have alive := live_ (List.mem_map_of_mem hq)
    have prev := alive
    rw [erased_live] at prev
    exact ⟨hull.handles _ (List.mem_append_left _ (List.mem_append_right _ hq)),
      (return_card receipt route.ready kept (Finset.mem_erase.mp prev).2).tagged,
      dir.origins _ alive,dir.allocated _ alive⟩
  have start : a.reg 0=Merger.Physical.head (xs++right) := by
    refine cursor.trans ?_
    cases xs <;> cases right <;> rfl
  have last : a.reg 1=Merger.Physical.head right := by
    refine stop.trans ?_
    cases right <;> rfl
  have chain := ct.chain.cells
  rw [List.append_assoc] at chain
  obtain ⟨u,next,step_,done_,edit,same⟩ :=
    repin_runs a ⟨lay.heap,lay.apart,lay.dis⟩ ready.packed_ start last rfl
      (drop_chain chain) access distinct (stop_ne ct.chain)
  obtain ⟨heap,apart,sep⟩ := done_.assemble
  have len := congrArg List.length points
  rw [List.length_map] at len
  have release : u.reg 25=t.reg 25 := same 25 (by decide) (by decide)
  have init : Script.cost slotOf=6 := rfl
  refine ⟨u,next,(Routine.seq_runs 0 (slotOf.sound 0 ev).1 step_).mono ?_ (max_le le_rfl le_rfl),
    ⟨heap,apart,ready.packed_,release.symm ▸ ready.release⟩,sep,
    ⟨left,xs,right,ct.chain,hull,points,edit⟩,?_,same 4 (by decide) (by decide),same 2 (by decide) (by decide)⟩
  · omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact same _ (by decide) (by decide)

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
