module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericMove
import Mathlib.Tactic

/-! Localize an editable directory exactly to its own cells and the child operands it borrows. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

structure PageView (h : Rows 6) (fb : Row) (tag : Point→ℕ) (p : ℕ) (a : Layout)
    (st : Sentinels.Symbolic.RecordKeys.Store ℕ) : Prop where
  room : Room h fb tag p a st
  directory : MountedRoom h fb tag p a.header st ∨ Numeric.Independent (Arena.project h) p a st

theorem PageView.more
    (view_ : PageView h fb tag p a st) (keep : Preserves h k) :
    PageView k fb tag p a st :=
  ⟨view_.room.mono (NavigationSpliceRepack.projected keep),
    view_.directory.imp (fun old => old.more (NavigationSpliceRepack.projected keep))
      (fun old => old.move (.more (NavigationSpliceRepack.projected keep)))⟩

theorem PageView.move
    (view_ : PageView h fb tag p a st)
    (ptr_ : marker h a.descriptor=some (.ptr j))
    (same : ∀i∈envelope a p j,k.lookup i=h.lookup i)
    (common : Preserves k h)
    (children : ∀e∈PageCollectMachine.items st.dir,
      Bounds id (Carry.slot (Arena.project k)) fb tag (Arena.project k) e) :
    PageView k fb tag p a st := by
  obtain ⟨room,choice⟩ := view_
  rcases choice.symm with independent|mounted
  · obtain ⟨next,stable⟩ := independent.restrict room ptr_ same common children
    exact ⟨next,.inr stable⟩
  obtain ⟨f,pin,A,pg,arity,where_,side_,apart,lay⟩ := room
  obtain ⟨g,other,B,pg',_,_,active,seen⟩ := mounted
  have own_ := where_.face.certify active (pg.trans pg'.symm) lay seen
  have area := where_.covers side_
  have mark_ := Word.ptr.inj (Option.some.inj (where_.mark.symm.trans ptr_))
  rw [pg,mark_] at area
  have same' (i) (hit : i∈f.region∪A) :
      (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
    rw [Arena.project_lookup,same _ (area hit),←Arena.project_lookup]
  have transfer (i) (hit : i∈f.region) := same' i (Finset.mem_union_left _ hit)
  have new_ : Patch.Mounted (Arena.project k) f pin := by
    refine ⟨own_.toFace.move transfer,?_,?_⟩
    · rw [transfer _ (by simp [Patch.Shell.region,Patch.Shell.mutable])];exact own_.read
    · rw [transfer _ (by simp [Patch.Shell.region,Patch.Shell.mutable])];exact own_.descriptor
  have fresh : Foot id (Pin id (Carry.slot (Arena.project k)) fb tag (Arena.project k))
      (Arena.project k) st.dir pin A :=
    lay.move (fun _ hit => same' _ (Finset.mem_union_right _ hit))
      (fun e he _ _ old => old.restrict (children e he) (fun _ _ rd => rd)
        (NavigationSpliceRepack.projected common))
  exact ⟨⟨f,pin,A,pg,arity,⟨where_.desc,where_.header,new_.toFace,where_.group,where_.low,where_.high⟩,
    side_,apart,fresh⟩,.inl ⟨f,pin,A,pg,where_.header.symm,arity,new_,fresh⟩⟩

def ReadyRoot (c : Config) (h : Rows 6) (fb : Row) (n : ℕ) (t : Tier (n+1)) :=
  Bounds id (Carry.slot (Arena.project h)) fb c.tag (Arena.project h) (key c c.page (n+1) t)

theorem ReadyRoot.more {t : Tier (n+1)}
    (valid : ReadyRoot c h fb n t) (keep : Preserves h k) :
    ReadyRoot c k fb n t :=
  Carry.to_slot (Bounds.mono valid (NavigationSpliceRepack.projected keep))

theorem PageView.bounds {t : Tier (n+1)}
    (view_ : PageView h fb c.tag (c.page t.1) a (namedStore c c.page n t)) :
    ReadyRoot c h fb n t := by
  rcases view_.directory.symm with independent|mounted
  · have bound := independent.bound view_.room
    rw [namedStore,Carry.datum_eq] at bound
    exact bound
  obtain ⟨f,pin,A,pg,_,_,active,lay⟩ := mounted
  have slot_ : Carry.slot (Arena.project h) f.page=f.low :=
    Carry.low_eq ⟨_,_,⟨_,active.read,rfl⟩,active.header,⟨_,active.side,rfl⟩⟩
  have bound := active.bounds (lay.binding (fun _ _ rd => rd)) slot_
  rw [pg,namedStore,Carry.datum_eq] at bound
  exact bound

theorem PageView.directoryAt {t : Tier (n+1)} {ok : Tier n→Prop}
    (view_ : PageView h fb c.tag (c.page t.1) a (namedStore c c.page n t))
    (valid : Well n ok t.2.dir) : ∃side,DirectoryAt c h fb n t a.header side := by
  rcases view_.directory with mounted|independent
  · exact mounted.directoryAt valid
  · exact independent.directoryAt view_.room valid

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
