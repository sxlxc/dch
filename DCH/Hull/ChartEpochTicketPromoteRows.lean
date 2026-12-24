module

public import DCH.Hull.ChartEpochTicketPromote
import Mathlib.Tactic

/-! Preserve historical records across ticket registration, block promotion and journal construction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

open Buckets
open BucketMemory.Native (storage)
open BucketMemory.Native.Historical (Preserves)

variable {b : Config} {B : TicketBook} {w book held z next_ old_ new_ mid inner_ : Rows 6}
  {xs : List ℕ} {A : ArchiveRows} {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow}

/-- The primary records may change even when an endpoint record lives
on the same allocation list. Its address and value are preserved. -/
theorem Protected.promote (prior : Protected A h c f w book H mate td xs fb)
    (safe : Outside c h w book td xs) (hit : i∈td.ids)
    (eq : old_=h ∪ frame) (dis : h.Disjoint frame)
    (add : Lines.Change c b old_ mid links i l p)
    (more : Lines.Extension old_ book held) (start : mid=w ∪ (held ∪ inner_))
    (last : new_=z ∪ (next_ ∪ inner_)) (apart : z.Disjoint (next_ ∪ inner_))
    (sep : next_.Disjoint inner_) (cut : new_=k ∪ frame)
    (spare : Spared H w mate M z next) (B : TicketBook) :
    Protected A k (withBook b B) f z next_ M next td xs (some (ensureRow (withBook b B) p fb)) := by
  have active : i∈td.area := Finset.mem_union_left _ hit
  obtain ⟨ret,_⟩ := Lines.return_heap add more start last apart sep (safe.away (.inl active)).1
  have live (j) (hj : j∈A.rows) : j∈h.keys ∧ j∈old_.keys := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hj
    have seen := Finmap.mem_of_lookup_eq_some (prior.read _ _ rd)
    exact ⟨seen,by rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ seen⟩
  have keep (j) (hj : j∈A.rows) :
      k.lookup j=h.lookup j ∧ j∉next_ ∧ (j∈z → Slot.Primary.Outside M next j) := by
    obtain ⟨used,present⟩ := live _ hj
    obtain ⟨_,free,_,off,unused⟩ := prior.fixed _ hj
    have ne : j≠i := fun e => free (e.symm ▸ active)
    have same : new_.lookup j=k.lookup j := by
      rw [cut,Finmap.lookup_union_left_of_not_in (dis _ used)]
    have before : old_.lookup j=h.lookup j := by rw [eq,Finmap.lookup_union_left used]
    rw [←same,←before]
    by_cases inside : j∈w
    · obtain ⟨kept,out⟩ := spare.spare j inside (unused inside)
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp inside
      have mem := Finmap.mem_of_lookup_eq_some (kept.trans rd)
      rw [last,Finmap.lookup_union_left mem,←add.same j present ne,start,Finmap.lookup_union_left inside]
      exact ⟨kept,fun hn => apart _ mem (Finmap.mem_union.mpr (.inl hn)),fun _ => out⟩
    · have off' := ret.off _ present ⟨inside,off⟩
      exact ⟨ret.rows _ present ⟨inside,off⟩ ne,off'.2,fun hz => (off'.1 hz).elim⟩
  refine ⟨?_,fun j v rd => (keep j (Finmap.mem_of_lookup_eq_some rd)).1.trans (prior.read _ _ rd),?_⟩
  · intro row cut
    rw [prior.cut _ cut]
    rfl
  · intro j hj
    obtain ⟨out,free,off,_⟩ := prior.fixed j hj
    refine ⟨?_,free,off,(keep _ hj).2⟩
    change j∉ResidentFleet.region b.pages f ∪ storage b.registry
    rw [add.pages.1]
    exact fun he => (Finset.mem_union.mp he).elim (fun hl => out (Finset.mem_union_left _ hl))
      (add.apart _ (live _ hj).2 (fun hl => out (Finset.mem_union_right _ hl)))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
