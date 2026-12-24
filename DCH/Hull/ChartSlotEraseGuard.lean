module

public import DCH.Hull.ChartSlotCanonicalVisibility
public import DCH.Hull.ChartSlotPublishLoad
import Mathlib.Tactic

/-! Deletion chooses its branch by two reads through the registered line handle. The canonical lane distinguishes a live vertex from a retained secondary point. -/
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

open IntervalTree
open BucketMemory.Native.Historical (Preserves)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {s : Desk} {p : Point} {v : Tagged hs hp j}
  {archive : Rows 6}

/-- Only the incidence descriptor and its canonical row are inspected. -/
def readVisibility : Note := ops [.read 33 1 9,.read 9 2 9,.assignment (.clear 8)]
def isHidden : Comparison 37 := .equal 9 8
def unpacked (s : Desk) (owner : Word) := (s.put 9 owner).put 8 .nil

def ownerAt (c : Config) (v : Tagged hs hp j) (p : Point) : Word :=
  Incidence.Native.ownerWord (c.registry.sites .canonical) (v.data.idx.db.links.canonical.owner (v.book.tag p))

theorem owner_visible (c : Config) (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :
    ownerAt c v p≠.nil ↔ Visible v p live := by
  rw [← canonical_visible]
  unfold ownerAt Incidence.Native.ownerWord
  cases v.data.idx.db.links.canonical.owner (v.book.tag p) <;> simp

theorem readVisibility_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (s : Desk) (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (active : c.line (c.tag p)) (tag : c.tag p=v.book.tag p) :
    let t := unpacked s (ownerAt c v p)
    (readVisibility.code 0).Runs s t 6 s.size ∧
      isHidden.target t=some (decide (¬ Visible v p live)) ∧
      handles (ports t)=handles (ports s) := by
  obtain ⟨row,rd,fields⟩ := stored.descriptors _ active
  have first : row 1=.ptr (c.registry.link .canonical (.line (c.tag p))) := fields .canonical
  have second := reads _ _ (stored.lanes .canonical _ active)
  let lane := Incidence.Native.values (c.registry.sites .canonical) v.data.idx.db.links.canonical
    (c.registry.tail c.extra .canonical) (.line (c.tag p))
  have entry : lane 2=ownerAt c v p := by unfold lane;rw [tag];rfl
  change s.heap.lookup (c.registry.link .canonical (.line (c.tag p)))=some lane at second
  have ev : readVisibility.exec s=some (unpacked s (ownerAt c v p)) := by
    simp [readVisibility,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,unpacked,
      arg,incidence,reads _ _ rd,first,second,entry]
  refine ⟨(readVisibility.sound 0 ev).1,?_,?_⟩
  · simp [isHidden,unpacked,Comparison.target,Store.put,← owner_visible c v p live]
  · funext i;fin_cases i <;> rfl

def eraseEntry (miss seen : Code37) : Code37 :=
  .seq 0 (readVisibility.code 0) (.branch isHidden miss seen)

theorem eraseEntry_runs (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live)
    (s : Desk) (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (active : c.line (c.tag p)) (tag : c.tag p=v.book.tag p)
    (miss seen : Code37) {t : Desk} {time peak : ℕ}
    (run : (if Visible v p live then seen else miss).Runs
      (unpacked s (ownerAt c v p)) t time peak) :
    (eraseEntry miss seen).Runs s t (time+8) (max s.size peak) := by
  obtain ⟨start,guard_,_⟩ := readVisibility_runs v p live s stored reads arg active tag
  have branch := Routine.branch_runs (P:=miss) (Q:=seen) guard_ (by simpa using run)
  have full := Routine.seq_runs 0 start branch
  apply full.mono (by omega)
  change max s.size (max s.size peak)≤_;simp

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
