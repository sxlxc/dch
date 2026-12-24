module

public import DCH.Hull.ChartSlotOwnerPinSoloPins
import Mathlib.Tactic

/-! The actual two-level result supplies all inputs to repinning. Charge one pass over only the reported vertices and preserve both journal boundaries. -/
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
variable {xs ys left : List Merger.Physical.Cell} {q : Merger.Physical.Cell} {stop : Word}

theorem Unchanged.reuse (same : Unchanged s t)
    (old : Lift.Layout c v d db ids s m w H mate (some fb)) :
    Lift.Layout c v d db ids t m w H mate (some fb) := by
  obtain ⟨h,fixed,cuts⟩ := old.cuts
  have reg : handles (ports t)=handles (ports s) := by
    funext i
    fin_cases i
    · exact same 5 (by decide) (by decide)
    · exact same 10 (by decide) (by decide)
    · exact same 12 (by decide) (by decide)
    · exact same 13 (by decide) (by decide)
    · exact same 14 (by decide) (by decide)
    · exact same 25 (by decide) (by decide)
  exact ⟨reg.symm ▸ old.ranks,⟨h,fixed,cuts.change (same 35 (by decide) (by decide))
    (same 36 (by decide) (by decide))⟩,old.points⟩

theorem Slice.move (sl : Slice big at_ s K left xs ys q) (same : Unchanged s t) :
    Slice big at_ t K left xs ys q :=
  ⟨sl.point,sl.was,sl.now,sl.points,(same 0 (by decide) (by decide)).trans sl.first,
    (same 1 (by decide) (by decide)).trans sl.stop,(same 2 (by decide) (by decide)).trans sl.oldAddr,
    (same 8 (by decide) (by decide)).trans sl.slot,(same 11 (by decide) (by decide)).trans sl.saved,
    (same 4 (by decide) (by decide)).trans sl.root⟩

theorem Slice.repin (sl : Slice big at_ t K left xs ys q)
    (ok : Lift.Layout c (v.erase p big live).ret d db ids t m z K nextMate (some fb))
    (ready : Descent.Ready t K nextMate z (book ∪ frame)) (apart : book.Disjoint frame)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live) :
    ∃u next,repin.Runs t u (22*(report S T side p).length+18) t.size ∧
      Layout next z frame u ∧ Planted g xs (t.reg 8) book next ∧ Unchanged t u := by
  obtain ⟨current,eq⟩ := sl.now
  have src := current.thread.cells
  rw [eq,List.append_assoc] at src
  have nd : ((xs.map Merger.Physical.Cell.point).map g).Nodup := by
    have valid : (xs.map Merger.Physical.Cell.point).Nodup := by
      have orig := sl.distinct
      rw [List.map_append,List.map_append] at orig
      exact (List.nodup_append.mp (List.nodup_append.mp orig).1).2.1
    have in_ {y} (hit : y∈xs.map Merger.Physical.Cell.point) :
        y∈(v.erase p big live).ret.data.live := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
      exact member (sl.alive hx)
    exact valid.map_on fun _ hx _ hy same => dir.distinct (in_ hx) (in_ hy) same
  have len := congrArg List.length sl.points
  rw [List.length_map] at len
  rw [←len]
  apply repin_runs (d:=d) (c:=c) t (Layout.opened ready.heap ready.dis apart) ready.packed_
    sl.first sl.stop (sl.oldAddr.trans sl.saved.symm) (drop_chain src) _ nd sl.different
  intro x hx
  have live := member (sl.alive hx)
  have mem : x∈current.cells := by
    rw [eq];exact List.mem_append_left _ (List.mem_append_right _ hx)
  exact ⟨current.hull.handles x mem,(ok.points _ live).tagged,dir.origins _ live,dir.allocated _ live⟩

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
