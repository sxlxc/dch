module

public import DCH.Hull.ChartSlotOwnerPins
import Mathlib.Tactic

/-! A carried chain receives new owner links, all unaffected roots retain their exact old occurrences. -/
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

variable {r u : Route (epochHeight j)} {e : Slot.Table (epochHeight j)}
  {K J : Rows 9} {k z : Rows 6} {d' : JoinDelete.Physical.Directory}

theorem Pins.promote (old : Pins v db g book m H d) (p : Point) (big room fresh_)
    {t : Host 24} (ok : Occupied v d db ids t m w frame H mate) (ext : db.Extends e)
    (routed : Routed v (v.add p big room fresh_).ret db e m k H K slot)
    (new_ : r∈(v.add p big room fresh_).ret.data.frame.epoch.head.ranks.flatten)
    (carried : (plan (degree j) v.data.frame.epoch.head.ranks).retired++
      v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free)
    (q : Root d' K ((v.add p big room fresh_).ret.data.frame.epoch.head.blocks.get r).lines
      (content k e r).block)
    (write : Planted g q.cells (.ptr (e.addr r)) book next)
    (distinct : Set.InjOn g (↑(v.add p big room fresh_).ret.data.live)) :
    Pins (v.add p big room fresh_).ret e g next k K d' := by
  let b := (v.add p big room fresh_).ret
  obtain ⟨_,_,survivors⟩ := added_shape v p big room fresh_ ok.state carried
  intro u hu y x hx
  have hit : x.point∈chain b u := by
    unfold chain b;rw [←y.hull.points];exact List.mem_map_of_mem hx
  have mem : x.point∈b.data.live := member hit
  by_cases same : u=r
  · subst u
    have match_ := same_root y q rfl rfl
    rw [match_] at hx
    obtain ⟨row,_,now⟩ := write.set x hx
    exact ⟨_,now,rfl,rfl⟩
  · obtain ⟨prev,eq⟩ := survivors u hu same
    have no : g x.point∉(q.cells.map Merger.Physical.Cell.point).map g := by
      rw [q.hull.points]
      intro h
      obtain ⟨a,pa,id⟩ := List.mem_map.mp h
      have e_ : a=x.point := distinct (member (r:=r) pa) mem id
      exact same (unique new_ hu (e_ ▸ pa) hit)
    have known := ok.state.ready.rank.names _ prev
    rw [write.outside _ no,ext.held u known]
    obtain ⟨_,⟨original⟩⟩ := ok.roots u prev
    obtain ⟨J,add,_,safe⟩ := routed.rows
    have same_ := kept_cells original y (congrArg Slot.Payload.block (routed.preserved r carried u known same).symm)
      (congrArg (fun block : Block rep => UpperChain block.lines) eq.symm) add safe
    exact old u prev original x (same_.symm ▸ hx)

def moving : Code37 := .seq 0 locateAll (reset.code 0)

set_option maxRecDepth 4096 in
theorem moving_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    {t : Host 24} {prior : Rows 6} {mate' : ℕ → ℕ}
    (original : Occupied v d db ids t m w prior H mate) (old : Pins v db g book m H d)
    (ext : db.Extends e) (s : Desk)
    (ok : Occupied (v.add p big room fresh_).ret d' e js (ports s) k z (book ∪ frame) K mate')
    (apart : book.Disjoint frame)
    (pick : Routed v (v.add p big room fresh_).ret db e m k H K (s.reg 8))
    (cards : ∀q∈(v.add p big room fresh_).ret.data.live,Paired c K z mate' d' q)
    (dir : Directory c g book frame (v.add p big room fresh_).ret.data.live) :
    let b := (v.add p big room fresh_).ret
    let cost := (Journal.emitAdd v p big room fresh_).primary
    ∃u next,moving.Runs s u (19*cost+58) s.size ∧
      Occupied b d' e js (ports u) k z (next ∪ frame) K mate' ∧ next.Disjoint frame ∧
      Pins b e g next k K d' ∧ Held s u ∧
      ∃r,r∈b.data.frame.epoch.head.ranks.flatten ∧
        ∃q : Root d' K (b.data.frame.epoch.head.blocks.get r).lines (content k e r).block,
          Planted g q.cells (.ptr (e.addr r)) book next := by
  obtain ⟨r,carried,addr⟩ := pick.picked
  obtain ⟨hr,size⟩ := price v p big room fresh_ original.state carried
  obtain ⟨_,⟨q⟩⟩ := ok.roots r hr
  obtain ⟨u,next,run,done_,edit,held⟩ := locateAll_runs s ok apart addr hr cards dir q
  rw [addr] at edit
  have new_ := old.promote p big room fresh_ original ext pick hr carried q edit dir.distinct
  have ev : reset.exec u=some (resetRegs u) := rfl
  have both := Routine.seq_runs 0 run (reset.sound 0 ev).1
  have time : Script.cost reset=8 := rfl
  obtain ⟨heap,safe,free⟩ := done_.assemble
  have kept := held.trans (reset_held u)
  refine ⟨resetRegs u,next,both.mono (by omega) (max_le le_rfl run.output_size),
    ?_,free,new_,kept,r,hr,q,edit⟩
  exact reframe ok heap safe kept.handles_eq (held.opened ok.start.ready)

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
