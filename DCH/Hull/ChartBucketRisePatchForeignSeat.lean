module

public import DCH.Hull.ChartBucketRisePatchForeignView
import Mathlib.Tactic

/-! Leaf seats and splice references remain readable when the opposite marker is hidden. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open NavigationBuildMachine (Bounds)
open NavigationSpliceRepack (projected)
open Patch (Foreign)
local notation "ρ" => BTree.Addressed.DirectoryMachine.row

def ExceptMarker (h k : Rows 6) (p : ℕ) :=
  ∀i v,h.lookup i=some v → Arena.dataFields v≠ρ .nil .nil (.ptr p) .nil → k.lookup i=some v

namespace ExceptMarker
variable (keep : ExceptMarker h k p)
include keep

theorem project : Foreign (Arena.project h) (Arena.project k) p := by
  intro i v rd ne
  obtain ⟨r,hit,eq⟩ := LeafPage.Numeric.physical rd
  subst v
  exact LeafPage.data (keep _ _ hit ne)

theorem seat
    (was : Seat c h fb y j)
    (ne : c.page y.1≠p) : Seat c k fb y j := by
  obtain ⟨row,rd,tip,back⟩ := was.page
  have valid := was.use.bound (fun _ : Unit => c.page y.1) (fun _ => j) () rfl rfl
  obtain ⟨_,_,_,⟨w,seen,head⟩,_,_,_,cut,_⟩ := valid.get
  have same : Arena.dataFields row=w := Option.some.inj ((LeafPage.data rd).symm.trans seen)
  have safe : Arena.dataFields row≠ρ .nil .nil (.ptr p) .nil := by
    intro eq
    rw [←same,eq] at head
    cases head
  refine ⟨was.live,⟨row,keep _ _ rd safe,tip,back⟩,?_,keep.project.cut_field was.use.closed cut⟩
  intro α addr slots i eq key
  exact keep.project.bounds (was.use.bound addr slots _ eq key) (eq ▸ ne)

theorem aligned
    (was : List.Forall₂ (Located c h fb keys) cs es)
    (ne : ∀y j,Seat c h fb y j → c.page y.1≠p) : List.Forall₂ (Located c k fb keys) cs es := by
  induction was with
  | nil => exact .nil
  | cons here _ ih =>
    obtain ⟨y,rfl,old,ptr⟩ := here
    exact .cons ⟨y,rfl,keep.seat old (ne y _ old),keep.project.edge ptr (by intro bad;cases bad)⟩ ih

end ExceptMarker

theorem avoid {v : Fin 6→Word} (read : q.lookup p=some v) (full : v 0≠.nil)
    (sub : Preserves h q) (seat : Seat c h fb y j) : c.page y.1≠p := by
  obtain ⟨_,rd,tip,_⟩ := seat.page
  intro eq
  have origin := sub _ _ rd
  rw [eq] at origin
  obtain rfl := Option.some.inj (origin.symm.trans read)
  exact full tip

theorem entry_blank (phys : Storage h p slot a)
    (ptr : marker h a.descriptor=some (.ptr i)) :
    (Arena.project (F:=4) h).lookup i=some (ρ .nil .nil (.ptr p) .nil) := by
  obtain ⟨_,_,rd,hit,_,entry⟩ := phys.contents.tip.descriptor
  rw [Shield.marker,(exposed (a:=a) (h:=h) rd).2.2,Option.map_some] at ptr
  obtain rfl := Word.ptr.inj (hit.symm.trans (Option.some.inj ptr))
  rw [←NavigationSpliceRepack.projectedCore] at entry
  exact NavigationSpliceRepack.projected (a.subset _ _) _ _ entry

theorem except_mask
    (phys : Storage h p slot a)
    (ptr : marker h a.descriptor=some (.ptr i))
    (sub : Preserves k h) : ExceptMarker k (mask k {i}) p := by
  intro j v rd ne
  have clear : j∉({i} : Finset ℕ) := by
    intro hit
    obtain rfl := Finset.mem_singleton.mp hit
    exact ne (Option.some.inj ((LeafPage.data (sub _ _ rd)).symm.trans (entry_blank phys ptr)))
  rw [lookup_mask _ clear];exact rd

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
