module

public import DCH.Hull.ChartSlotOwnerPlace
import Mathlib.Tactic

/-! One pass installs occurrence handles directly in the visible points’ origin records. -/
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

variable {xs : List Merger.Physical.Cell} {r : Route (epochHeight j)}

theorem placeAll_runs (s : Desk) (ok : Layout book w frame s) (on_ : Guard s)
    (packed_ : Packed H w mate) (cursor : s.reg 0=Merger.Physical.head xs)
    (src : Merger.Physical.Chain H 1 xs)
    (labels : ∀q∈xs,q.base=d.base q.point ∧ Writer.TaggedBase c w d q.point ∧
      Origin c g frame q.point ∧ g q.point∈book)
    (nd : ((xs.map Merger.Physical.Cell.point).map g).Nodup) :
    ∃t k,placeAll.Runs s t (19*xs.length+1) s.size ∧ Layout k w frame t ∧
      Planted g xs (s.reg 8) book k ∧ Held s t := by
  induction xs generalizing s book with
  | nil =>
    have stop : test.target s=some false := by rw [on_.2,cursor];rfl
    exact ⟨s,book,Routine.while_done stop,ok,⟨rfl,fun _ _ => rfl,by simp⟩,fun _ _ => rfl⟩
  | cons q xs ih =>
    have go : test.target s=some true := by rw [on_.2,cursor];rfl
    obtain ⟨label,tagged,addr,here⟩ := labels _ List.mem_cons_self
    obtain ⟨u,row,run,after,rd,held,guard_,tail⟩ :=
      place_runs s ok on_ packed_ cursor src label tagged addr here
    obtain ⟨t,k,loop,done_,edited,same⟩ := ih u after guard_ tail src.tail
      (fun z m => let ⟨base,tag,loc,hit⟩ := labels z (List.mem_cons_of_mem _ m)
                  ⟨base,tag,loc,Finmap.mem_insert.mpr (.inr hit)⟩) (List.nodup_cons.mp nd).2
    rw [held 8 (by decide)] at edited
    have full := Routine.while_step (reg:=0) go run loop
    have := run.output_size
    rw [List.length_cons]
    exact ⟨t,k,full.mono (by omega) (by omega),done_,
      Planted.prepend rd (List.nodup_cons.mp nd).1 edited,held.trans same⟩

theorem locateAll_runs (s : Desk)
    (ok : Occupied v d db ids (ports s) m w (book ∪ frame) H mate)
    (apart : book.Disjoint frame) (addr : s.reg 8=.ptr (db.addr r))
    (hr : r∈v.data.frame.epoch.head.ranks.flatten)
    (cards : ∀p∈v.data.live,Paired c H w mate d p)
    (dir : Directory c g book frame v.data.live)
    (q : Root d H (v.data.frame.epoch.head.blocks.get r).lines (content m db r).block) :
    ∃t k,locateAll.Runs s t (19*(chain v r).length+11) s.size ∧ Layout k w frame t ∧
      Planted g q.cells (s.reg 8) book k ∧ Held s t := by
  have lay : Layout book w frame s := Layout.opened ok.start.data.union ok.start.data.disjoint apart
  obtain ⟨row,rd,_⟩ := ok.state.ready.pool.table.read _ (ok.state.ready.rank.names r hr)
  obtain ⟨u,h,low⟩ := ok.rank.lookup rd
  obtain ⟨z,hit,fields⟩ := (ok.start.data.heap.at_ _ _ h).low
  have link : z 2=(content m db r).block := by
    rw [Group.content,rd,Option.getD_some,←low]
    exact fields 2
  have first_ := q.thread.forward.1
  unfold FingerTree.Code.read at first_
  obtain ⟨v',rd',hd⟩ := Option.map_eq_some_iff.mp first_
  obtain ⟨a,ha,lo⟩ := (ok.start.data.heap.at_ _ _ rd').low
  have front_ : a 1=Merger.Physical.head q.cells := by
    refine (lo 1).trans (hd.trans ?_)
    cases q.cells <;> rfl
  let init := (s.put 0 (a 1)).put 3 .nil
  have ev : (ops [.read 8 2 0,.read 0 1 0,.assignment (.clear 3)]).exec s=some init := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,addr,lay.saved hit,link,
      q.handle,lay.saved ha,init]
  obtain ⟨test_,guard_⟩ := marked_exec init rfl
  have start : setup.exec s=some (marked init) := by rw [setup,Script.exec,ev];exact test_
  have keep : Held s (marked init) := by
    intro j hj
    have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => Nat.not_lt_of_ge hj (eq.symm ▸ lt)
    simp [init,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),
      Function.update_of_ne (ne 3 (by decide)),Function.update_of_ne (ne 2 (by decide))]
  have points : q.cells.map Merger.Physical.Cell.point=chain v r := q.hull.points
  have nd : ((q.cells.map Merger.Physical.Cell.point).map g).Nodup := by
    rw [points]
    exact List.Nodup.map_on (fun _ hx _ hy eq => dir.distinct (member hx) (member hy) eq)
      ((upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e)))
  obtain ⟨t,k,run,done_,post,held⟩ := placeAll_runs (d:=d) (c:=c) (marked init)
    ⟨lay.heap,lay.apart,lay.dis⟩ guard_ ok.start.data.heap front_ q.thread.cells
    (fun x hx => let live := member (r:=r) (points ▸ List.mem_map_of_mem hx : x.point∈chain v r)
                 ⟨q.hull.handles _ hx,(cards _ live).tagged,dir.origins _ live,dir.allocated _ live⟩) nd
  have both := Routine.seq_runs 0 (setup.sound 0 start).1 run
  have fee : Script.cost setup=9 := rfl
  have size := congrArg List.length points
  rw [List.length_map] at size
  exact ⟨t,k,both.mono (by omega) (max_le le_rfl le_rfl),done_,post,keep.trans held⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
