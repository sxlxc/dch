module

public import DCH.Hull.ChartSlotTaggedResume
import Mathlib.Tactic

/-! The target block of a hidden deletion keeps its counted root and all directory handles. The only journal entry is the external ticket retirement. -/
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

variable {v : Tagged hs hp j} {s : Host 24} {ports : Extra}

def Visible (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) : Prop :=
  p∈UpperChain (v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines

theorem target_member (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :
    p∈(v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  exact (v.data.frame.epoch.valid.2.2.points _ _).2
    ⟨k.ret.1.1,k.ret.1.2,k.ret.2.1,rfl,k.ret.2.2.1,k.ret.2.2.2⟩

theorem erased_slot (x : Head rep h) (own : x.Owned) (i : Address)
    (z : Deletion rep h) (raw : (x.erase hs own i).ret=some z) :
    z.head.blocks.get z.slot=((BlockState.primary hs).erase (x.blocks.get z.slot) z.point).ret := by
  unfold Head.erase at raw
  split at raw
  · contradiction
  · split at raw
    · obtain rfl := Option.some.inj raw
      exact (Cache.get_put ..).trans (ite_eq_left rfl)
    · contradiction

theorem erased_target (v : Tagged hs hp j) (p : Point) (big live) :
    let src := v.data.frame.epoch.head
    let dst := (v.erase p big live).ret.data.frame.epoch.head
    let r := Slot.target v p live
    dst.blocks.get r=((BlockState.primary hs).erase (src.blocks.get r) p).ret := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let f := v.data.frame
  let z := f.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨raw,ident,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned
  have eq : z.data.primary.head=z.after.epoch.head := ident.trans (congrArg Catalog.Store.head z.updated)
  have own := erased_slot f.epoch.head f.epoch.valid.2.2 k.ret.1.1 z.data.primary raw
  rw [eq,z.slot,z.line,k.ret.2.2.2] at own
  exact own

theorem erased_present (v : Tagged hs hp j) (p : Point) (big live) :
    Present ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)) := by
  rw [erased_target]
  obtain ⟨_,_,_,_,_,_,b,hb,_⟩ := erasure_report hs _ _ (target_member v p live)
  exact ⟨b,hb⟩

theorem hidden_journal (v : Tagged hs hp j) (p : Point) (big live)
    (miss : ¬ Visible v p live) :
    (Journal.emitErase v p big live).journal=⟨[.erase (v.book.tag p)],2⟩ := by
  let k := checkedRun (v.data.hit p) (v.data.LiveHit p) (v.data.actual_hit p live)
  let f := v.data.frame
  let z := f.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  obtain ⟨_,_,pat,_⟩ := remove_origin hs f.store (rankBudget j) f.epoch.valid.2.2
    k.ret.1.1 z.data z.returned
  have off : ¬ z.data.primary.hit=true := by rw [z.hit,k.ret.2.2.2];exact miss
  change z.data.emit v.book.tag=_
  simp only [Removed.emit,pat,off,Bool.false_eq_true,ite_false,z.line,k.ret.2.2.2]

theorem hidden_chain (v : Tagged hs hp j) (p : Point) (big live)
    (miss : ¬ Visible v p live) :
    let r := Slot.target v p live
    UpperChain ((v.erase p big live).ret.data.frame.epoch.head.blocks.get r).lines =
      UpperChain (v.data.frame.epoch.head.blocks.get r).lines := by
  dsimp only
  have mem := target_member v p live
  rw [erased_target]
  refine (congrArg UpperChain ((BlockState.primary hs).erase_set _ _ mem)).trans ?_
  have eq := upperClosure_erase_of_not_vertex mem (mt mem_upperChain.mpr miss)
  unfold UpperChain
  congr 2
  ext x
  simp only [mem_vertexFinset,upperVertices]
  erw [eq]

theorem Occupied.hidden (ok : Occupied v d db ids s m w frame H mate)
    (p : Point) (big live) (miss : ¬ Visible v p live) :
    Occupied (v.erase p big live).ret d db ids s m w frame H mate := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  refine ⟨ok.start,ok.state.erase p big live,ok.rank,?_,?_⟩
  · rw [ranks]
    intro r hr
    by_cases eq : r=Slot.target v p live
    · subst r
      obtain ⟨_,⟨q⟩⟩ := ok.roots _ hr
      exact ⟨erased_present v p big live,⟨q.node,q.cells,q.handle,q.thread,
        ⟨q.hull.chain,q.hull.points.trans (hidden_chain v p big live miss).symm,q.hull.handles⟩,
        q.count,q.vertical⟩⟩
    · rw [others _ eq];exact ok.roots r hr
  · rw [ranks]
    intro r hr
    by_cases eq : r=Slot.target v p live
    · subst r
      unfold Anchor
      rw [hidden_chain v p big live miss]
      exact ok.empty _ hr
    · rw [others _ eq];exact ok.empty r hr

theorem Waiting.hidden (ok : Waiting v d db ids ports m w H mate)
    (p : Point) (big live) (miss : ¬ Visible v p live) :
    Waiting (v.erase p big live).ret d db ids ports m w H mate := by
  obtain ⟨s,rfl,prev⟩ := ok
  exact ⟨s,rfl,prev.hidden p big live miss⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
