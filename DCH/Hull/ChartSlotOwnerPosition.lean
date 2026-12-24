module

public import DCH.Hull.ChartSlotOwnerWalk
import Mathlib.Tactic

/-! Visible points in distinct active slots are disjoint. One carried block is repointed while every other current address survives. -/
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

def chain (v : Tagged hs hp j) (r : Route (epochHeight j)) :=
  UpperChain (v.data.frame.epoch.head.blocks.get r).lines

theorem member (in_ : p∈chain v r) : p∈v.data.live :=
  Lifted.slot_subset v.data.frame r (upperVertices_subset _ (mem_upperChain.mp in_))

theorem unique (hr : r∈v.data.frame.epoch.head.ranks.flatten)
    (hu : u∈v.data.frame.epoch.head.ranks.flatten) (pr : p∈chain v r) (pu : p∈chain v u) : u=r := by
  let f := v.data.frame
  let view := f.store.view f.valid
  let slots := f.epoch.head.ranks.flatten
  let rest := slots.erase r
  let frame := rest.map view
  let cur := view r
  have perm : slots.Perm (r::rest) := List.perm_cons_erase hr
  have both : (f.store.views f.valid).Perm (cur::frame) := perm.map view
  have sep : separate (cur::frame) :=
    (List.Perm.pairwise_iff (fun {a b : Catalog.View (rankBudget j)} (h : Disjoint a.lines b.lines) =>
      h.symm) both).mp (frame_separate f)
  by_contra ne
  have mem : u∈rest := (List.mem_cons.mp (perm.mem_iff.mp hu)).resolve_left ne
  have dis := (List.pairwise_cons.mp sep).1 (view u) (List.mem_map_of_mem mem)
  exact Finset.disjoint_left.mp dis (upperVertices_subset _ (mem_upperChain.mp pr))
    (upperVertices_subset _ (mem_upperChain.mp pu))

theorem load (s : Desk) (ok : Occupied v d db ids (ports s) m w frame H mate)
    (ptr : s.reg 8=.ptr (db.addr r)) (hr : r∈v.data.frame.epoch.head.ranks.flatten)
    (cards : ∀p∈v.data.live,Paired c H w mate d p) :
    Loaded c w (s.reg 8) (chain v r) := by
  obtain ⟨row,rd,_⟩ := ok.state.ready.pool.table.read _ (ok.state.ready.rank.names r hr)
  obtain ⟨u,h,low⟩ := ok.rank.lookup rd
  obtain ⟨z,hit,fields⟩ := (ok.start.data.heap.at_ _ _ h).low
  have link : z 2=(content m db r).block := by
    rw [Group.content,rd,Option.getD_some,←low]
    exact fields 2
  refine ⟨_,_,ptr,hit,?_⟩
  rw [link]
  exact Writer.of_counted ok.start.data.heap (PointsTo.counted (ok.roots r hr))
    (fun p hp => (cards _ (member (r:=r) hp)).tagged)

theorem Position.at_target (old : Position v db g book) (live : p∈v.data.live)
    (seen : Visible v p live) :
    ∃row,book.lookup (g p)=some row ∧ row 0=.ptr (db.addr (Slot.target v p live)) :=
  old _ (Slot.target_active v p live) _ seen

theorem Position.promote (old : Position v db g book) (p : Point) (big room fresh_)
    {st : Blocks.Work} (state : Blocks.State v db ids st m) (ext : db.Extends e)
    (new_ : r∈(v.add p big room fresh_).ret.data.frame.epoch.head.ranks.flatten)
    (carried : (plan (degree j) v.data.frame.epoch.head.ranks).retired++
      v.data.frame.epoch.head.free=r::(v.add p big room fresh_).ret.data.frame.epoch.head.free)
    (write : Redirect g (chain (v.add p big room fresh_).ret r) (.ptr (e.addr r)) book next)
    (here : ∀q∈(v.add p big room fresh_).ret.data.live,g q∈book)
    (distinct : Set.InjOn g (↑(v.add p big room fresh_).ret.data.live)) :
    Position (v.add p big room fresh_).ret e g next := by
  let b := (v.add p big room fresh_).ret
  obtain ⟨_,_,survivors⟩ := added_shape v p big room fresh_ state carried
  intro u hu q hq
  have mem : q∈b.data.live := member (r:=u) hq
  by_cases same : u=r
  · subst u
    obtain ⟨z,hit⟩ := Finmap.mem_iff.mp (here _ mem)
    rw [write.rows,ite_eq_left (show g q∈(chain b r).map g from List.mem_map_of_mem hq),hit]
    exact ⟨_,rfl,rfl⟩
  · obtain ⟨prev,eq⟩ := survivors u hu same
    have no : g q∉(chain b r).map g := by
      intro h
      obtain ⟨a,pa,id⟩ := List.mem_map.mp h
      have e_ : a=q := distinct (member pa) mem id
      exact same (unique new_ hu (e_ ▸ pa) hq)
    rw [write.keep.outside _ no,ext.held u (state.ready.rank.names _ prev)]
    rw [eq] at hq
    exact old _ prev q hq

theorem Position.hidden (old : Position v db g book) (p : Point) (big live)
    (off : ¬ Visible v p live) : Position (v.erase p big live).ret db g book := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  intro u hu q hq
  rw [ranks] at hu
  refine old u hu q ?_
  by_cases same : u=Slot.target v p live
  · subst u;rw [hidden_chain v p big live off] at hq;exact hq
  · rw [others _ same] at hq;exact hq

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
