module

public import DCH.Hull.ChartSlotOwnerInstall
import Mathlib.Tactic

/-! A counted repaired root commits by one physical field write. Other rank rows, old point cards, and the release spine are carried through on the exact same heap. -/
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

theorem root_live {l : Block rep} (q : PointsTo d H addr l) : Lift.Live H addr := by
  obtain ⟨_,_,rfl,hit,_⟩ := q.stream
  intro k ptr
  cases ptr
  exact Finmap.mem_of_lookup_eq_some hit

def submit : Note := .atom (.write 8 2 7)
def submitRoot : Code37 := submit.code 0

set_option maxRecDepth 4096 in
theorem submit_retaining (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (root : PointsTo d H (s.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)))
    (anchor : Anchor m (s.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live))) :
    ∃t k z K,submitRoot.Runs s t 1 s.size ∧ t.reg=s.reg ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate ∧
      Kept H w mate K z mate ∧ Shield H K ∧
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
    refine ⟨replace_open ok.start.ready hit (root_live root),rfl,(Finmap.disjoint_empty _).symm,
      edit.keep ok.start.data.release,stored,fun _ => rfl⟩
  obtain ⟨ranks,_,equal⟩ := erase_order v p big live
  let dest := (v.erase p big live).ret.data.frame.epoch.head
  have all_ (a) (ha : a∈dest.ranks.flatten) :
      Group.Native.Live d K (content k db a) (dest.blocks.get a) ∧
      Anchor k (content k db a).block (dest.blocks.get a) := by
    change a∈(v.erase p big live).ret.data.frame.epoch.head.ranks.flatten at ha
    rw [ranks] at ha
    by_cases same : a=r
    · subst a
      change PointsTo d K (content k db r).block _ ∧ _
      rw [show (content k db r).block=s.reg 7 from landed]
      exact safe.root frame_ root anchor
    · rw [show content k db a=content m db a from others a ha same,
        show dest.blocks.get a=v.data.frame.epoch.head.blocks.get a from equal _ same]
      exact safe.root frame_ (ok.roots _ ha) (ok.empty _ ha)
  exact ⟨t,k,z,K,(submit.sound 0 ev).1,rfl,rfl,edit.away dis,
    ⟨y,ports_,start,state.erase p big live,frame_.tracks,fun _ h => (all_ _ h).1,
      fun _ h => (all_ _ h).2⟩,Kept.write (Finmap.mem_of_lookup_eq_some hit) edit,safe,others⟩

set_option maxRecDepth 4096 in
theorem submit_runs (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (root : PointsTo d H (s.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)))
    (anchor : Anchor m (s.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live))) :
    ∃t k z K,submitRoot.Runs s t 1 s.size ∧ t.reg=s.reg ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate ∧
      Kept H w mate K z mate ∧ Shield H K := by
  obtain ⟨t,k,z,K,run,reg,heap,away,post,keep,safe,_⟩ :=
    submit_retaining v p big live s wait eq dis ptr root anchor
  exact ⟨t,k,z,K,run,reg,heap,away,post,keep,safe⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
