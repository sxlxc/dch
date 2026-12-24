module

public import DCH.Hull.ChartSlotOwnerPinDispatch
public import DCH.Hull.ChartSlotGroveBottomMass
public import DCH.Hull.ChartSlotGroveRank
public import DCH.Hull.ChartSlotGroveDeferredPacket
import Mathlib.Tactic

/-! Commit the root word of one represented replacement to the actual packed slot. All physical descendant trees survive the payload write. -/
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

variable {K : Rows 9} {z : Rows 6} {addr : Word}

open Grove

variable {past : Archived rep j}

def retireArchive (v : Tagged hs hp j) (past : Archived rep j) (p : Point) (big live) :=
  let target := Slot.target v p live
  Function.update past target ((v.erase p big live).ret.data.frame.epoch.head.blocks.get target)

theorem retire_projection (old : Postponed v past) (big : 256≤j) (live : p∈v.data.live)
    (bottom : rankZero v p live) :
    Postponed (v.erase p big live).ret (retireArchive v past p big live) := by
  have empty := bottom_empty v p big live bottom
  have prior : (removedLines v p live).erase p=∅ := by
    rw [removedLines,leaf_lines v p live bottom,Finset.erase_singleton]
  apply old.restore p big live
  · rw [empty];exact Finset.empty_subset _
  · rw [empty,prior,Finset.empty_inter]
  · rw [erased_target]
    exact (BlockState.eraseCall hs _ _).property.weight.trans (old.mass _ (Slot.target_active v p live))
  · rw [empty,prior]

theorem retired_root (prior : ArchivedForest v past d db m H)
    (big : 256≤j) {live : p∈v.data.live} (bottom : rankZero v p live) (off : a∉m) :
    Rooted hs m.keys d (H.insert a blankNode) (.ptr a)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)) := by
  obtain ⟨_,_,_,_,old⟩ := prior.2 _ (Slot.target_active v p live)
  have empty := bottom_empty v p big live bottom
  obtain ⟨present,⟨q⟩⟩ := empty_root (a:=a) (d:=d) (H:=H) (erased_present v p big live) empty
  have nil_ : q.cells=[] := by
    have points := q.hull.points.trans (congrArg UpperChain empty)
    exact List.map_eq_nil_iff.mp (points.trans (empty_rep 1).1.symm)
  refine ⟨present,q.node,q.cells,q.handle,
    .tip (at_root q) ⟨?_,?_,?_,?_,?_,?_,by simp⟩ (Finset.empty_subset _)⟩
  · rw [erased_target]
    exact (BlockState.eraseCall hs _ _).property.weight.trans ((bottom_mass v).low _ bottom)
  · simp [empty]
  · simp [nil_]
  · rw [←Word.ptr.inj q.handle];exact off
  · simp [nil_]
  · exact fun _ hi => Finmap.mem_insert.mpr (.inr (old.controller hi))

set_option maxRecDepth 4096 in
theorem submit_forest (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (prior : ArchivedForest v past d db m H) (bottom : rankZero v p live) (root : Rooted hs m.keys d H (s.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live))) :
    ∃t k z K,submitRoot.Runs s t 1 s.size ∧ t.reg=s.reg ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate ∧
      Kept H w mate K z mate ∧ Shield H K ∧
      ArchivedForest (v.erase p big live).ret (retireArchive v past p big live) d db k K ∧
      ∀u∈v.data.frame.epoch.head.ranks.flatten,u≠Slot.target v p live →
        content k db u=content m db u := by
  obtain ⟨x,ports_,ok⟩ := wait
  let r := Slot.target v p live
  let i := db.addr r
  have active := Slot.target_active v p live
  obtain ⟨row,rd,_⟩ := ok.state.ready.pool.table.read r (ok.state.ready.rank.names r active)
  obtain ⟨u,hit,rfl⟩ := ok.rank.lookup rd
  obtain ⟨b,hb,_,write⟩ := logical ok.start.data.heap hit 2
  let k := change m i u (s.reg 7)
  let K := replaceAt H i u (s.reg 7)
  let z := w.insert i (Function.update b 2 (s.reg 7))
  let t : Desk := ⟨s.reg,z ∪ frame⟩
  let y : Host 24 := ⟨x.reg,z ∪ ∅⟩
  have hb_ : w.lookup i=some b := hb
  have ptr_ : s.reg 8=.ptr i := ptr
  have get : s.heap.lookup i=some b := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hb_),hb_]
  have ev : submit.exec s=some t := by
    simp [submit,Script.exec,Atom.exec,ptr_,get,t,z,←Finmap.insert_union,←eq]
  obtain ⟨edit,stored⟩ := write (s.reg 7)
  obtain ⟨state,frame_,safe,landed,others⟩ := replace_state ok active rd hit (s.reg 7)
  have start : Start y z ∅ K mate := by
    refine ⟨replace_open ok.start.ready hit (root_live root.visible),rfl,(Finmap.disjoint_empty _).symm,
      edit.keep ok.start.data.release,stored,fun _ => rfl⟩
  obtain ⟨ranks,_,equal⟩ := erase_order v p big live
  have restored : ArchivedForest (v.erase p big live).ret
      (retireArchive v past p big live) d db k K := by
    refine ⟨retire_projection prior.1 big live bottom,?_⟩
    intro a ha
    rw [ranks] at ha
    unfold retireArchive
    by_cases same : a=r
    · subst a
      rw [show (content k db r).block=s.reg 7 from landed,Function.update_self]
      exact root.commit ok.rank frame_ safe
    rw [show content k db a=content m db a from others a ha same,Function.update_of_ne same]
    exact (prior.2 a ha).commit ok.rank frame_ safe
  refine ⟨t,k,z,K,(submit.sound 0 ev).1,rfl,rfl,edit.away dis,
    ⟨y,ports_,start,state.erase p big live,frame_.tracks,?_,?_⟩,
    Kept.write (Finmap.mem_of_lookup_eq_some hit) edit,safe,restored,others⟩
  · intro u hu
    obtain ⟨_,_,addr,_,at_,_⟩ := restored.read hu
    refine ⟨?_,⟨at_.rootAt addr⟩⟩
    by_cases he : u=r
    · subst u;exact root.1
    rw [equal u he]
    rw [ranks] at hu
    exact (ok.roots u hu).1
  intro a ha _ i ptr_
  obtain ⟨_,node,_,addr,tree⟩ := restored.2 a ha
  rw [Word.ptr.inj (ptr_.symm.trans addr)]
  exact tree.detached

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
