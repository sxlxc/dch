module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRoute
import Mathlib.Tactic

/-! Repoint newly exposed occurrence handles and recover target-root pins for the window editor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

open Solo (slotOf repoint stop_ne repin_runs drop_chain)
theorem Routed.repoint_runs {evidence : Prop}
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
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
  have labels : (left++xs++right).map Merger.Physical.Cell.point=Solo.changed v p big live :=
    hull.points.trans (after_chain v p big live).symm
  have live_ {q : Point} (hit : q∈xs.map Merger.Physical.Cell.point) :
      q∈(v.erase p big live).ret.data.live := by
    apply member (r:=Slot.target v p live)
    change q∈Solo.changed v p big live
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

theorem Routed.placed {evidence : Prop}
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (written : PlacedReport d K node (removedLines v p live) p g
      (.ptr (db.addr (Slot.target v p live))) book next)
    (chain : Thread K node X) :
    ∀y∈X,∃row,next.lookup (g y.point)=some row ∧
      row 0=.ptr (db.addr (Slot.target v p live)) ∧ row 1=.ptr y.addr := by
  obtain ⟨left,xs,right,ordered,hull,labels,set_⟩ := written
  obtain rfl := Prepare.Operand.Index.same_cells ordered chain
  have all := hull.points
  have distinct : ((left++xs++right).map Merger.Physical.Cell.point).Nodup := by
    rw [all]
    exact (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have inside {y} (mem : y∈left++xs++right) :
      y.point∈(v.erase p big live).ret.data.live := by
    apply member (r:=Slot.target v p live)
    change y.point∈Solo.changed v p big live
    rw [after_chain,←all]
    exact List.mem_map_of_mem mem
  intro y hy
  by_cases hit : g y.point∈(xs.map Merger.Physical.Cell.point).map g
  · obtain ⟨_,in_,addr⟩ := List.mem_map.mp hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp in_
    have here : z∈left++xs++right := List.mem_append_left _ (List.mem_append_right _ hz)
    have same := dir.distinct (inside here) (inside hy) addr
    obtain rfl := List.inj_on_of_nodup_map distinct here hy same
    obtain ⟨_,_,now⟩ := set_.set _ hz
    exact ⟨_,now,rfl,rfl⟩
  rw [set_.outside _ hit]
  have visible : y.point∈UpperChain ((removedLines v p live).erase p) := by
    rw [←all];exact List.mem_map_of_mem hy
  have prior : y.point∈UpperChain (removedLines v p live) := by
    by_contra no
    apply hit
    rw [labels]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨visible,decide_eq_true no⟩)
  obtain ⟨root,head⟩ := original_node route.path.entered ptr
  rw [←root.hull.points] at prior
  obtain ⟨z,hz,pt⟩ := List.mem_map.mp prior
  have diff := (Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp visible))).1
  have start : Thread H node root.cells := head ▸ root.thread
  have kept := receipt.retain _ start _ ordered _ hz (by rw [pt];exact diff)
  obtain rfl := List.inj_on_of_nodup_map distinct kept hy pt
  exact route.pins _ (Slot.target_active v p live) root _ hz

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
