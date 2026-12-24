module

public import DCH.Hull.ChartSlotTaggedEntry
import Mathlib.Tactic

/-! Resume the primary epoch after packet allocation. Only the release head changes, and all old metadata rows remain live. -/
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

open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
variable {v : Tagged hs hp j} {s : Host 24} {k : Rows 6} {release : Word}
  {ports : Extra} {c : Config} {p : Point}

theorem Paired.more (ok : Paired c H w mate d p) (keep : Preserves w k) :
    Paired c H k mate d p := by
  obtain ⟨loc,u,i,rd,link,card,off⟩ := ok
  exact ⟨loc,u,i,keep _ _ rd,link,card.more keep,off⟩

theorem revision (ok : Occupied v d db ids s m w frame H mate)
    (keep : Preserves w k) (end_ : Release k release) :
    Waiting v d db ids (Function.update (handles s) 5 release) m k H mate := by
  let t : Host 24 := ⟨Function.update s.reg 25 release,k⟩
  have same : t.reg ∘ reg=s.reg ∘ reg := by funext i;fin_cases i <;> rfl
  have args : handles t=Function.update (handles s) 5 release := by funext i;fin_cases i <;> rfl
  have stored : Packed H k mate := by
    apply ok.start.data.heap.move
    intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (keep _ _ rd).trans rd.symm
  have start : Start t k ∅ H mate := by
    refine ⟨?_,?_,(Finmap.disjoint_empty _).symm,end_,stored,fun _ => rfl⟩
    · rw [same];exact ok.start.ready
    · simp [t]
  refine ⟨t,args,start,?_,ok.rank,ok.roots,ok.empty⟩
  apply state_heap ok.state
  change (Store.base (R:=16) (K:=8) (⟨t.reg ∘ reg,H⟩ : Raw 24)).reg=_
  rw [same];rfl

theorem Waiting.more (ok : Waiting v d db ids ports m w H mate)
    (keep : Preserves w k) (end_ : Release k release) :
    Waiting v d db ids (Function.update ports 5 release) m k H mate := by
  obtain ⟨s,rfl,old⟩ := ok
  exact revision old keep end_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
